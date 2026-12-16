import Lean.Replay
open Lean

/- Private verification over a fresh Init + Std environment. -/
#eval show IO Unit from do
  let base ← importModules #[{module := `Init}, {module := `Std}] {} 0
  let full ← importModules #[{module := `Generators}] {} 0
  let mut cs : Std.HashMap Name ConstantInfo := {}
  let mut skipped := 0
  let mut out := base
  let mut count := 0
  for mod in full.header.moduleNames, data in full.header.moduleData do
    if base.header.moduleNames.contains mod then continue
    unless [`NormAudit, `ModTwo, `WordAudit, `Generators].contains mod do
      throw <| IO.userError s!"Unexpected module {mod}"
    let mut batch : Std.HashMap Name ConstantInfo := {}
    for ci in data.constants do
      if ci.isUnsafe || ci.isPartial then
        skipped := skipped + 1
        continue
      if let .axiomInfo _ := ci then throw <| IO.userError s!"Project axiom {ci.name}"
      if (base.find? ci.name).isSome || cs.contains ci.name then
        throw <| IO.userError s!"Duplicate name {ci.name}"
      cs := cs.insert ci.name ci
      batch := batch.insert ci.name ci
    -- Check each module against the accumulated *checked* kernel environment.
    -- Recreate only the elaborator wrapper between modules. Its async name
    -- cache normalizes distinct module-private matcher names to the same key.
    let checked ← Environment.replay batch out
    let kernel := checked.toKernelEnv
    for (name, _) in batch.toList do
      unless (kernel.find? name).isSome do
        throw <| IO.userError s!"Missing checked declaration {name}"
    out := Environment.ofKernelEnv kernel
    count := count + 1
    IO.println s!"Replayed module {mod}, {batch.size} safe constants"
  for (name, _) in cs.toList do
    unless (out.toKernelEnv.find? name).isSome do
      throw <| IO.userError s!"Missing accumulated declaration {name}"
  IO.println s!"All {count} project modules rechecked"
  IO.println s!"Checked {cs.size} safe constants, skipping {skipped} unsafe/partial auxiliaries"
  let targets := [`ConstructionAudit.NormAudit.mul_assoc,
    `ConstructionAudit.NormAudit.star_mul,
    `ConstructionAudit.NormAudit.mul_star,
    `ConstructionAudit.NormAudit.mul_scalar_comm,
    `ConstructionAudit.NormAudit.scalar_mul_scalar,
    `ConstructionAudit.NormAudit.norm_mul,
    `ConstructionAudit.NormAudit.norm_star,
    `ConstructionAudit.NormAudit.norm_gen,
    `ConstructionAudit.NormAudit.norm_factor,
    `ConstructionAudit.NormAudit.star_star,
    `ConstructionAudit.NormAudit.star_mul_self,
    `ConstructionAudit.NormAudit.mul_ident,
    `ConstructionAudit.NormAudit.ident_mul,
    `ConstructionAudit.NormAudit.gen_inverse_up_to_two,
    `ConstructionAudit.NormAudit.norm_word,
    `ConstructionAudit.NormAudit.sq_nonneg,
    `ConstructionAudit.NormAudit.enorm_double,
    `ConstructionAudit.NormAudit.enorm_nonneg,
    `ConstructionAudit.NormAudit.enorm_zero,
    `ConstructionAudit.NormAudit.norm_pos,
    `ConstructionAudit.NormAudit.trace_identity,
    `ConstructionAudit.NormAudit.trace_factorization,
    `ConstructionAudit.NormAudit.word_factorization,
    `ConstructionAudit.NormAudit.square_divides,
    `ConstructionAudit.NormAudit.remainder_pos,
    `ConstructionAudit.NormAudit.even_norm_word,
    `ConstructionAudit.NormAudit.five_cancel,
    `ConstructionAudit.NormAudit.five_pow_cancel,
    `ConstructionAudit.NormAudit.five_not_dvd_pow_two,
    `ConstructionAudit.NormAudit.positive_factors,
    `ConstructionAudit.NormAudit.power_bound,
    `ConstructionAudit.NormAudit.word_bound,
    `ConstructionAudit.NormAudit.word_bound_nat,
    `ConstructionAudit.NormAudit.word_length_gt,
    `ModTwoAudit.residue,
    `ModTwoAudit.bit_add,
    `ModTwoAudit.bit_sub,
    `ModTwoAudit.bit_mul,
    `ModTwoAudit.reduce_mul,
    `ModTwoAudit.act_factor,
    `ModTwoAudit.act_mul,
    `ModTwoAudit.act_add,
    `ModTwoAudit.act_zero,
    `ModTwoAudit.act_one,
    `ModTwoAudit.pole_inv,
    `ModTwoAudit.pole_ne,
    `ModTwoAudit.pole_distinct,
    `ModTwoAudit.op_kernel,
    `ModTwoAudit.op_range,
    `ModTwoAudit.op_other,
    `ModTwoAudit.act_cons,
    `ModTwoAudit.pole_attained,
    `ModTwoAudit.act_zero_input,
    `ModTwoAudit.line_image,
    `ModTwoAudit.word_nonzero,
    `ModTwoAudit.bit_false,
    `ModTwoAudit.reduce_eq_zero,
    `ModTwoAudit.word_not_all_even,
    `ModTwoAudit.no_even_scalar,
    `ModTwoAudit.no_signed_power,
    `ConstructionAudit.same_word,
    `ConstructionAudit.odd_word,
    `ConstructionAudit.reduced_bound,
    `ConstructionAudit.reduced_length,
    `ConstructionAudit.choose_scale,
    `ConstructionAudit.order_bound,
    `ConstructionAudit.half,
    `ConstructionAudit.generator_inverse,
    `ConstructionAudit.generator_labels,
    `ConstructionAudit.reverse_control,
    `ConstructionAudit.simultaneous_scale]
  for n in targets do
    let some (.thmInfo _) := out.toKernelEnv.find? n | throw <| IO.userError s!"Missing theorem {n}"
    IO.println s!"Rechecked {n}"
  let mut seen : NameSet := {}
  let mut todo := targets
  while !todo.isEmpty do
    let n := todo.head!
    todo := todo.tail!
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := out.toKernelEnv.find? n | throw <| IO.userError s!"Missing {n}"
    if ci.isUnsafe || ci.isPartial then
      throw <| IO.userError s!"Unsafe or partial dependency {n}"
    if let .axiomInfo _ := ci then
      unless [`propext, `Quot.sound, `Classical.choice].contains n do
        throw <| IO.userError s!"Unexpected axiom {n}"
      IO.println s!"Uses axiom {n}"
    for d in ci.getUsedConstantsAsSet do
      if !seen.contains d then todo := d :: todo
  IO.println "PASS WordAudit"
