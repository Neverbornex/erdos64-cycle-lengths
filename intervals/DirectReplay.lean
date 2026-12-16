import Lean.Replay
open Lean

/- Private verification over a fresh Init + Std environment. -/
#eval show IO Unit from do
  let base ← importModules #[{module := `Init}, {module := `Std}] {} 0
  let full ← importModules #[{module := `Selector}, {module := `Leading}, {module := `Checks}, {module := `Controls}] {} 0
  let mut cs : Std.HashMap Name ConstantInfo := {}
  let mut skipped := 0
  let mut out := base
  let mut count := 0
  for mod in full.header.moduleNames, data in full.header.moduleData do
    if base.header.moduleNames.contains mod then continue
    unless [`HighGirth, `FlexibleWindow, `Examples, `Selector, `Simultaneous, `Tunable, `IntervalLower, `FamilyReduction, `Controls, `NormAudit, `ModTwo, `WordAudit, `Generators, `Basic, `Frame, `Residues, `Boxes, `Scalars, `BoxesBound, `OrderBound, `Moves, `Closure, `FrameGraph, `Circuits, `DirectFamily, `Leading, `Checks].contains mod do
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
  unless count == 27 do throw <| IO.userError "Incomplete module set"
  IO.println s!"All {count} project modules rechecked"
  IO.println s!"Checked {cs.size} safe constants, skipping {skipped} unsafe/partial auxiliaries"
  let targets := [`RawLog.power,
    `RawLog.packing,
    `ListForm.robust,
    `ListForm.family,
    `Reader.deficit_check,
    `Reader.family_check,
    `StageZero.Pack.Sophie.dichotomy,
    `StageZero.Flexible.raw,
    `StageZero.Selector.raw,
    `StageZero.Selector.resilient,
    `StageZero.Scale.improved,
    `StageZero.Simultaneous.in_powers,
    `StageZero.Simultaneous.in_evens,
    `StageZero.Simultaneous.raw,
    `StageZero.Simultaneous.flexible,
    `StageZero.Tunable.membership,
    `StageZero.Tunable.raw_criterion,
    `StageZero.Tunable.raw,
    `StageZero.IntervalLower.forget,
    `StageZero.IntervalLower.length_le,
    `StageZero.IntervalLower.different,
    `StageZero.IntervalLower.reverse_pair,
    `StageZero.IntervalLower.at_edge,
    `StageZero.IntervalLower.wrap,
    `StageZero.IntervalLower.prev_step,
    `StageZero.IntervalLower.two_sides,
    `StageZero.IntervalLower.incident,
    `StageZero.IntervalLower.common_degree,
    `StageZero.IntervalLower.disjoint,
    `StageZero.IntervalLower.pair_iff,
    `StageZero.IntervalLower.step_prev,
    `StageZero.IntervalLower.edges_nodup,
    `StageZero.IntervalLower.meets_iff,
    `StageZero.IntervalLower.packing_sum,
    `StageZero.IntervalLower.through_first,
    `StageZero.IntervalLower.through_step,
    `StageZero.IntervalLower.sum_last,
    `StageZero.IntervalLower.through_count,
    `StageZero.IntervalLower.through_exact,
    `StageZero.IntervalLower.endpoints,
    `StageZero.IntervalLower.request,
    `StageZero.IntervalLower.exact_cost,
    `StageZero.IntervalLower.sharpened,
    `StageZero.IntervalLower.enumeration,
    `StageZero.IntervalLower.interval_order,
    `StageZero.IntervalLower.lower,
    `StageZero.IntervalLower.upper,
    `StageZero.IntervalLower.comparison,
    `StageZero.IntervalLower.floor_bound,
    `StageZero.IntervalLower.logarithmic,
    `StageZero.IntervalLower.least_exists,
    `StageZero.IntervalLower.sandwich,
    `StageZero.IntervalLower.Controls.first_interval,
    `StageZero.IntervalLower.Controls.short_walks,
    `StageZero.IntervalLower.Controls.degree_four,
    `ConstructionAudit.NormAudit.mul_assoc,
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
    `ConstructionAudit.simultaneous_scale,
    `Direct.large,
    `Direct.mod_sub,
    `Direct.mod_mul,
    `Direct.mod_add,
    `Direct.mod_diff,
    `Direct.red_iff,
    `Direct.red_red,
    `Direct.red_mul,
    `Direct.red_norm,
    `Direct.red_scalar,
    `Direct.scalar_norm,
    `Direct.scale_coords,
    `Direct.cancel_const,
    `Direct.cancel_left,
    `Direct.norm_unit,
    `Direct.cart_mem,
    `Direct.cart_length,
    `Direct.cart_nd,
    `Direct.box_list,
    `Direct.boxes,
    `Direct.vertices,
    `Direct.scales,
    `Direct.scale_side,
    `Direct.scale_unique,
    `Direct.order_of_injection,
    `Direct.image_norm,
    `Direct.image_injective,
    `Direct.vertex_order,
    `Direct.exists_vertex,
    `Direct.finite_vertices,
    `Direct.norm_side,
    `Direct.half_mod,
    `Direct.right_red,
    `Direct.left_red,
    `Direct.turn_inverse,
    `Direct.turn_norm,
    `Direct.move_flip,
    `Direct.move_val,
    `Direct.move_back,
    `Direct.forward_sep,
    `Direct.move_sep,
    `Direct.turn_factor,
    `Direct.step_factor,
    `Direct.run_product,
    `Direct.pair_cost,
    `Direct.cost_even,
    `Direct.exact_closure,
    `Direct.scalar_of_red,
    `Direct.frame_graph,
    `Direct.run_side,
    `Direct.run_even,
    `Direct.spell_length,
    `Direct.spell_reduced,
    `Direct.spell_oriented,
    `Direct.spell_close,
    `Direct.distinct_labels,
    `Direct.translate_indexed,
    `Direct.translate,
    `Direct.construct,
    `Direct.at_modulus,
    `Direct.strict_family,
    `Direct.family_at,
    `Direct.cubic_family,
    `Direct.necessary,
    `Direct.unconditional_sandwich,
    `Direct.small_bits,
    `Direct.fitted,
    `Direct.refined_upper,
    `Direct.refined_sandwich,
    `Direct.finite_coefficients,
    `Direct.sq_pow,
    `Direct.log_small,
    `Direct.eventual,
    `Direct.rational_sandwich,
    `Direct.missing_half,
    `Direct.opposite_scales,
    `Direct.sample_check]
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
  IO.println "PASS Direct"
