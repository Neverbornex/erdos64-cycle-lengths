import Lean.Replay
open Lean

/- Recheck the compiled declarations in a fresh Init + Std environment.
   Invoke from the folder containing HighGirth.olean, with LEAN_PATH=. .
   This is another pass through Lean's own kernel. -/
#eval show IO Unit from do
  let base ← importModules #[{module := `Init}, {module := `Std}] {} 0
  let full ← importModules #[{module := `HighGirth}] {} 0
  let mut cs : Std.HashMap Name ConstantInfo := {}
  let mut skipped := 0
  for mod in full.header.moduleNames, data in full.header.moduleData do
    if base.header.moduleNames.contains mod then continue
    unless mod == `HighGirth do throw <| IO.userError s!"Unexpected module {mod}"
    for ci in data.constants do
      if ci.isUnsafe || ci.isPartial then
        skipped := skipped + 1
        continue
      if let .axiomInfo _ := ci then throw <| IO.userError s!"Project axiom {ci.name}"
      if (base.find? ci.name).isSome || cs.contains ci.name then
        throw <| IO.userError s!"Duplicate name {ci.name}"
      cs := cs.insert ci.name ci
  IO.println s!"Rechecking {cs.size} safe constants, skipping {skipped} unsafe/partial auxiliaries"
  let out ← Environment.replay cs base
  let targets := [`RawLog.power, `RawLog.packing, `ListForm.robust, `ListForm.family,
    `Reader.deficit_check, `Reader.family_check, `StageZero.Pack.Sophie.dichotomy]
  for n in targets do
    let some (.thmInfo _) := out.find? n | throw <| IO.userError s!"Missing theorem {n}"
    IO.println s!"Rechecked {n}"
  let mut seen : NameSet := {}
  let mut todo := targets
  while !todo.isEmpty do
    let n := todo.head!
    todo := todo.tail!
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := out.find? n | throw <| IO.userError s!"Missing {n}"
    if ci.isUnsafe || ci.isPartial then
      throw <| IO.userError s!"Unsafe or partial dependency {n}"
    if let .axiomInfo _ := ci then
      unless [`propext, `Quot.sound, `Classical.choice].contains n do
        throw <| IO.userError s!"Unexpected axiom {n}"
      IO.println s!"Uses axiom {n}"
    for d in ci.getUsedConstantsAsSet do
      if !seen.contains d then todo := d :: todo
  IO.println "PASS HighGirth"
