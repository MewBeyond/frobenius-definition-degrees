import Lean.Replay
import Lean.Util.CollectAxioms

/-! Replay the project declarations in a fresh environment with only library imports.
The command takes the empty-start build directory as its sole argument. -/

open Lean

private def localModule (n : Name) : Bool :=
  (`FrobDef).isPrefixOf n || n == `Conventions

def main (args : List String) : IO Unit := do
  let [dir] := args | throw <| IO.userError "expected a build directory"
  initSearchPath (← findSysroot)
  let mut libs : Array Import := #[]
  let mut modules : NameSet := {}
  let mut required : NameSet := {}
  let mut decls : Std.HashMap Name ConstantInfo := {}
  let mut proofs := 0
  let mut repeats := 0
  let root := System.FilePath.mk dir
  let files ← (root / "FrobDef").readDir
  let mut entries : Array (Name × System.FilePath) := #[]
  for fn in (files.qsort fun a b => a.fileName < b.fileName) do
    unless fn.path.extension == some "olean" do continue
    let mod := ("FrobDef." ++ fn.fileName.dropRight 6).toName
    entries := entries.push (mod, fn.path)
  entries := entries.push (`Conventions, root / "Conventions.olean")
  for (mod, path) in entries do
    if modules.contains mod then throw <| IO.userError s!"repeated module {mod}"
    modules := modules.insert mod
    let (data, _) ← readModuleData path
    for dep in data.imports do
      if localModule dep.module then
        required := required.insert dep.module
      else if !libs.any (fun i => i.module == dep.module) then
        libs := libs.push dep
    for c in data.constants do
      match c with
      | .thmInfo _ => proofs := proofs+1
      | .defnInfo a =>
        unless a.safety == .safe do throw <| IO.userError s!"unexpected safety flag {c.name}"
      | .inductInfo _ | .ctorInfo _ | .recInfo _ => pure ()
      | _ => throw <| IO.userError s!"unexpected declaration {c.name}"
      if let some prev := decls[c.name]? then
        let .thmInfo a := c | throw <| IO.userError s!"repeated non-theorem {c.name}"
        let .thmInfo b := prev | throw <| IO.userError s!"type conflict for {c.name}"
        unless a.type.equal b.type && a.levelParams == b.levelParams && a.value.equal b.value do
          throw <| IO.userError s!"inconsistent theorems {c.name}"
        repeats := repeats+1
        continue
      decls := decls.insert c.name c
  for m in required do
    unless modules.contains m do throw <| IO.userError s!"missing dependency {m}"
  let base ← importModules libs {} (trustLevel := 0)
  for name in base.header.moduleNames do
    if localModule name then throw <| IO.userError s!"library contains {name}"
  for (name, _) in decls do
    if base.contains name then throw <| IO.userError s!"name already present {name}"
  let verified ← Lean.Environment.replay decls base
  for (name, _) in decls do
    unless verified.contains name do throw <| IO.userError s!"missing declaration {name}"
  unless modules.toList.length == 193 do throw <| IO.userError "module count mismatch"
  for key in [`FrobDef.mem_fixes, `FrobDef.intQ, `FrobDef.orbit_full,
      `FrobDef.deg_eq, `FrobDef.width_eq, `FrobDef.width_top,
      `FrobDef.degree_pos, `FrobDef.orbit_sub, `FrobDef.orbit_finite,
      `FrobDef.mem_block, `FrobDef.mem_self, `FrobDef.card_block,
      `FrobDef.width_pos, `FrobDef.block_eq, `FrobDef.width_mul,
      `FrobDef.degree_le, `FrobDef.width_dvd, `FrobDef.width_of_primitive,
      `FrobDef.Primes.in_box, `FrobDef.Primes.in_all, `FrobDef.Primes.total_as_count,
      `FrobDef.Primes.count_mono, `FrobDef.Primes.count_nonneg, `FrobDef.Primes.log_ratio_pos,
      `FrobDef.Primes.count_sub, `FrobDef.Primes.rate_sub, `FrobDef.Rectification.arc_sole,
      `FrobDef.Rectification.some_sum, `FrobDef.Rectification.unimodular, `FrobDef.primitive,
      `FrobDef.reduce_root, `FrobDef.mem_level, `FrobDef.pow_supplies,
      `FrobDef.level_anti, `FrobDef.level_eq, `FrobDef.level_index,
      `FrobDef.pow_unique, `FrobDef.level_mul, `FrobDef.commutes_at,
      `FrobDef.full_top, `FrobDef.Full.of_dvd, `FrobDef.Full.price,
      `FrobDef.level_product, `FrobDef.joint_independent, `FrobDef.conductor,
      `FrobDef.finite_pos, `FrobDef.finite_eq, `FrobDef.finite_dvd,
      `FrobDef.finite_primitive, `FrobDef.period_pos, `FrobDef.ratio_dvd,
      `FrobDef.period_dvd, `FrobDef.period_mono, `FrobDef.prime_power_lcm,
      `FrobDef.prime_power_entry, `FrobDef.locate, `FrobDef.Primes.sqrt_top,
      `FrobDef.Primes.log_over_root, `FrobDef.Primes.shallow_bound, `FrobDef.Primes.transfer,
      `FrobDef.Rectification.reduce_rows, `FrobDef.Rectification.det_rows, `FrobDef.Rectification.det_pairs,
      `FrobDef.Rectification.inject_columns, `FrobDef.Rectification.minor_bound, `FrobDef.Rectification.choose_minor,
      `FrobDef.Rectification.minor_proper, `FrobDef.Primes.sub, `FrobDef.primes_of,
      `FrobDef.col_pow, `FrobDef.col_one, `FrobDef.col_self] do
    let some (.thmInfo _) := decls[key]? | throw <| IO.userError s!"missing proof {key}"
    pure ()
  for key in [`FrobDef.column.pos, `FrobDef.column.coprime, `FrobDef.coprime_complement,
      `FrobDef.prod_columns, `FrobDef.totient_columns, `FrobDef.enriched_columns,
      `FrobDef.step_ne, `FrobDef.step_pow, `FrobDef.step_self,
      `FrobDef.fixes_pow, `FrobDef.translation_size, `FrobDef.translation_exponent,
      `FrobDef.width_tower, `FrobDef.width_pow, `FrobDef.shift_exponent,
      `FrobDef.spin_apply, `FrobDef.spin_inj, `FrobDef.multiplier_ker,
      `FrobDef.multiplier_card, `FrobDef.splitting, `FrobDef.spin_bound,
      `FrobDef.orbit_image, `FrobDef.Rectification.prepend_zero, `FrobDef.Rectification.prepend_succ,
      `FrobDef.Rectification.expand, `FrobDef.Rectification.MaxMinor.relation, `FrobDef.Rectification.MaxMinor.complete,
      `FrobDef.Rectification.pivot_vec, `FrobDef.Rectification.MaxMinor.lift, `FrobDef.fixes_over,
      `FrobDef.budget_pos, `FrobDef.budget_bound, `FrobDef.budget_step,
      `FrobDef.step_torsion, `FrobDef.shift_of_right, `FrobDef.equal_shift,
      `FrobDef.cross_apply, `FrobDef.cross_level, `FrobDef.correction_symm,
      `FrobDef.correction_torsion, `FrobDef.unrestricted, `FrobDef.Rectification.system_minor,
      `FrobDef.Rectification.system_apply, `FrobDef.Rectification.system_ones, `FrobDef.Rectification.system_residues,
      `FrobDef.Rectification.system_unit, `FrobDef.comparable_pp, `FrobDef.pp_le_dvd,
      `FrobDef.pp_dvd, `FrobDef.pp_strip, `FrobDef.two_strip,
      `FrobDef.cyclic_nested, `FrobDef.within_cyclic, `FrobDef.Rectification.rectify,
      `FrobDef.Rectification.unique_difference, `FrobDef.motion, `FrobDef.free_unit,
      `FrobDef.free_face, `FrobDef.forced_full, `FrobDef.all_multipliers,
      `FrobDef.root_mod, `FrobDef.move_generator, `FrobDef.unit_card,
      `FrobDef.dyadic_cyclic, `FrobDef.card_mono, `FrobDef.cyclic_cap,
      `FrobDef.index_pair, `FrobDef.face_bound, `FrobDef.enriched_two,
      `FrobDef.relative_price, `FrobDef.bill_dvd, `FrobDef.split_bill] do
    let some (.thmInfo _) := decls[key]? | throw <| IO.userError s!"missing proof {key}"
    pure ()
  for key in [`FrobDef.Witness.dividend, `FrobDef.Witness.crossing, `FrobDef.Witness.cap,
      `FrobDef.Witness.small_of_cyclic, `FrobDef.Witness.cap_unequal, `FrobDef.Witness.other_right,
      `FrobDef.Witness.other_left, `FrobDef.Witness.neither, `FrobDef.Witness.dyadic,
      `FrobDef.pay, `FrobDef.pay_more, `FrobDef.Witness.paid,
      `FrobDef.Witness.single, `FrobDef.Witness.extra, `FrobDef.Witness.escape,
      `FrobDef.Witness.place, `FrobDef.level_order, `FrobDef.joint_price,
      `FrobDef.conjugate_slice, `FrobDef.suborbit_le, `FrobDef.block_reverse,
      `FrobDef.suborbit_eq, `FrobDef.enrich_move, `FrobDef.equal_width,
      `FrobDef.point_in, `FrobDef.rep_mem, `FrobDef.rep_source,
      `FrobDef.rep_sub, `FrobDef.rep_id, `FrobDef.rep_disjoint,
      `FrobDef.rep_cover, `FrobDef.split_sum, `FrobDef.split_card,
      `FrobDef.small_sum, `FrobDef.double_sum, `FrobDef.simultaneous,
      `FrobDef.alone, `FrobDef.together, `FrobDef.balance,
      `FrobDef.allocation, `FrobDef.radical_pos, `FrobDef.frame_pos,
      `FrobDef.radical_frame, `FrobDef.column_frame, `FrobDef.radical_dvd,
      `FrobDef.price_over, `FrobDef.extract, `FrobDef.mem_zeros,
      `FrobDef.zeros_size, `FrobDef.zeros_live, `FrobDef.ne_of_eval,
      `FrobDef.clean_iff, `FrobDef.clean_poly, `FrobDef.zeros_mul,
      `FrobDef.zeros_stable, `FrobDef.enriched_one, `FrobDef.admissible_flat,
      `FrobDef.Admissible.move, `FrobDef.admissible_le, `FrobDef.admissible_earn,
      `FrobDef.cost_large, `FrobDef.cost_funds, `FrobDef.cost_row,
      `FrobDef.cost_halves, `FrobDef.simultaneous_cost, `FrobDef.depth_eq,
      `FrobDef.part_eq, `FrobDef.part_dvd, `FrobDef.part_prod,
      `FrobDef.whole_dvd, `FrobDef.p_part, `FrobDef.frame_dvd] do
    let some (.thmInfo _) := decls[key]? | throw <| IO.userError s!"missing proof {key}"
    pure ()
  for key in [`FrobDef.priced_sub, `FrobDef.priced_gt, `FrobDef.priced_primes,
      `FrobDef.missed, `FrobDef.has_price, `FrobDef.cost_bound,
      `FrobDef.finite_one, `FrobDef.period_single, `FrobDef.period_empty,
      `FrobDef.two_card, `FrobDef.inverse_bound, `FrobDef.Fixed.div,
      `FrobDef.Fixed.pow, `FrobDef.Fixed.transport, `FrobDef.Fixed.degree_bound,
      `FrobDef.fixed_root, `FrobDef.Fixed.raise, `FrobDef.level_lcm,
      `FrobDef.even_price_rises, `FrobDef.no_extra, `FrobDef.no_extra_period,
      `FrobDef.fixed_mem, `FrobDef.integral_expansion, `FrobDef.as_sum,
      `FrobDef.primitive_mul, `FrobDef.primitive_minus, `FrobDef.primitive_four,
      `FrobDef.inverse_conj, `FrobDef.split_ineq, `FrobDef.same_index,
      `FrobDef.stable_block, `FrobDef.clean_block, `FrobDef.Stable.union,
      `FrobDef.Clean.union, `FrobDef.block_size, `FrobDef.piece_single,
      `FrobDef.odd_piece, `FrobDef.sign_piece, `FrobDef.real_square,
      `FrobDef.real_fixed, `FrobDef.root_two_action, `FrobDef.dyadic_actors,
      `FrobDef.contains_sqrt_two, `FrobDef.four_excludes, `FrobDef.fixed_commute,
      `FrobDef.no_quartic, `FrobDef.wave_zero, `FrobDef.wave_mul,
      `FrobDef.wave_add, `FrobDef.wave_neg, `FrobDef.wave_ne,
      `FrobDef.orthogonality, `FrobDef.inversion, `FrobDef.correlation_transform,
      `FrobDef.corr_origin, `FrobDef.flat_from_values, `FrobDef.pair_right,
      `FrobDef.pair_left, `FrobDef.pair_piece, `FrobDef.nat_int,
      `FrobDef.cast_ne, `FrobDef.mate_ne, `FrobDef.mate_mate,
      `FrobDef.mate_mul, `FrobDef.mate_map, `FrobDef.complex_mate,
      `FrobDef.mate_in, `FrobDef.inv_arch, `FrobDef.angle_map,
      `FrobDef.demand, `FrobDef.requests_cover, `FrobDef.piece_limit] do
    let some (.thmInfo _) := decls[key]? | throw <| IO.userError s!"missing proof {key}"
    pure ()
  for key in [`FrobDef.exact_large, `FrobDef.exact_set, `FrobDef.mate_eq,
      `FrobDef.angle_one, `FrobDef.real_iff_mate, `FrobDef.real_degree,
      `FrobDef.conjugates_from_trace, `FrobDef.nonreal_even, `FrobDef.large_even,
      `FrobDef.prime_nonunit, `FrobDef.eval_frobenius, `FrobDef.eval_divisible,
      `FrobDef.frobenius_multiple, `FrobDef.frequency_image, `FrobDef.complex_frequency,
      `FrobDef.remove_common, `FrobDef.expansion_flat, `FrobDef.rational_ne,
      `FrobDef.rational_size, `FrobDef.root_orbit, `FrobDef.roots_rational,
      `FrobDef.stable_over_Q, `FrobDef.rational_lower, `FrobDef.rational_attainment,
      `FrobDef.rational_minimum, `FrobDef.half_mandatory, `FrobDef.order_eight,
      `FrobDef.zero_shift, `FrobDef.energy_row, `FrobDef.parseval_gap,
      `FrobDef.ordered_gap, `FrobDef.light_row, `FrobDef.mem_occ,
      `FrobDef.gap_support, `FrobDef.finite_inv, `FrobDef.finite_div,
      `FrobDef.Marked.move, `FrobDef.mate_angle, `FrobDef.pair_mate,
      `FrobDef.pair_self, `FrobDef.angle_ratio, `FrobDef.marked_ratio,
      `FrobDef.marked_pair, `FrobDef.marked_transfer, `FrobDef.Place.red_nat,
      `FrobDef.Place.red_one, `FrobDef.Place.red_mul, `FrobDef.Place.red_pow,
      `FrobDef.Place.residue_one, `FrobDef.Place.away, `FrobDef.bucket_gap,
      `FrobDef.compress, `FrobDef.short_inj, `FrobDef.Narrow.bound,
      `FrobDef.Narrow.same, `FrobDef.field_group, `FrobDef.enlarge,
      `FrobDef.strict_row, `FrobDef.abs_sum_le_squares, `FrobDef.support_squares,
      `FrobDef.gap_id, `FrobDef.gap_nonnegative, `FrobDef.Place.unique_lift,
      `FrobDef.Place.on_roots, `FrobDef.Place.frob_root, `FrobDef.Place.local_motion,
      `FrobDef.order_positive, `FrobDef.root_congruence, `FrobDef.local_degree,
      `FrobDef.Sound.nz, `FrobDef.Sound.closed, `FrobDef.Sound.stable] do
    let some (.thmInfo _) := decls[key]? | throw <| IO.userError s!"missing proof {key}"
    pure ()
  for key in [`FrobDef.Sound.clean, `FrobDef.Sound.reciprocal, `FrobDef.Sound.count_mate,
      `FrobDef.repeated, `FrobDef.volume_le, `FrobDef.Sound.sum,
      `FrobDef.in_end, `FrobDef.in_ns, `FrobDef.span_pos,
      `FrobDef.span_dvd, `FrobDef.span_entry, `FrobDef.no_prime_multiple,
      `FrobDef.no_ramification, `FrobDef.fixed_marked_even, `FrobDef.IntegralAction.coordinates,
      `FrobDef.IntegralAction.suffices_on_generators, `FrobDef.IntegralAction.trivial_iff, `FrobDef.IntegralAction.rank_iff,
      `FrobDef.IntegralAction.common, `FrobDef.IntegralAction.degree_spec, `FrobDef.IntegralAction.degree_min,
      `FrobDef.end_dvd, `FrobDef.end_period, `FrobDef.ns_dvd,
      `FrobDef.ns_value, `FrobDef.end_value, `FrobDef.Sound.end_pair,
      `FrobDef.Sound.divides, `FrobDef.Sound.diagonal, `FrobDef.Sound.all_angles,
      `FrobDef.conjugate_maps, `FrobDef.torsion_transport, `FrobDef.torsion_independent,
      `FrobDef.saturation_sub, `FrobDef.saturation_stable, `FrobDef.saturation_clean,
      `FrobDef.saturation_bound, `FrobDef.safe_envelope, `FrobDef.free_squarefree,
      `FrobDef.Narrow.injective, `FrobDef.Narrow.hole, `FrobDef.Narrow.extreme,
      `FrobDef.residue_iff, `FrobDef.lower_order, `FrobDef.upper_order,
      `FrobDef.parity_lift, `FrobDef.width_upper, `FrobDef.fixed_gcd,
      `FrobDef.width_lower, `FrobDef.no_square, `FrobDef.quadratic_gap,
      `FrobDef.square_gap, `FrobDef.BaseField.hq, `FrobDef.BaseField.nonzero,
      `FrobDef.BaseField.exponent, `FrobDef.BaseField.val_one, `FrobDef.BaseField.val_pow,
      `FrobDef.BaseField.val_q, `FrobDef.BaseField.val_torsion, `FrobDef.BaseField.half_slope,
      `FrobDef.BaseField.no_ordinary, `FrobDef.via_third, `FrobDef.obstruction,
      `FrobDef.isolated_or_equal, `FrobDef.two_pos, `FrobDef.radical_spec,
      `FrobDef.radical_ne, `FrobDef.square_at, `FrobDef.tower_width,
      `FrobDef.killed_le, `FrobDef.killed_eq, `FrobDef.TateRanks.dimension] do
    let some (.thmInfo _) := decls[key]? | throw <| IO.userError s!"missing proof {key}"
    pure ()
  for key in [`FrobDef.TateRanks.criterion, `FrobDef.TateRanks.degree_eq, `FrobDef.Flat.unique,
      `FrobDef.off_zero, `FrobDef.short_autocorrelation, `FrobDef.rigid,
      `FrobDef.BaseField.q_two, `FrobDef.BaseField.exp_ge, `FrobDef.BaseField.square_base,
      `FrobDef.BaseField.square_threshold, `FrobDef.BaseField.threshold_le, `FrobDef.half_price,
      `FrobDef.part_cap, `FrobDef.tiny_totient, `FrobDef.Isolated.degree_bound,
      `FrobDef.angle_degree, `FrobDef.Isolated.orders, `FrobDef.marked_fixed_power,
      `FrobDef.marked_parity, `FrobDef.marked_even, `FrobDef.presented_level,
      `FrobDef.index_two, `FrobDef.index_tower, `FrobDef.presented_tower,
      `FrobDef.tower_pos, `FrobDef.scalar_iff, `FrobDef.BaseField.local_half,
      `FrobDef.BaseField.forced_even, `FrobDef.corr_vanish, `FrobDef.rigid_support,
      `FrobDef.sharp_autocorrelation, `FrobDef.Singer.linear_condition, `FrobDef.Singer.nonzero_slope,
      `FrobDef.Singer.on_circle, `FrobDef.Singer.line_frobenius, `FrobDef.Isolated.labels,
      `FrobDef.from_labels, `FrobDef.Isolated.formula, `FrobDef.discrepancy,
      `FrobDef.Exception.divisor, `FrobDef.quotient_list, `FrobDef.pure_coincidence,
      `FrobDef.Place.level_test, `FrobDef.Place.radical_test, `FrobDef.BaseField.amount_le,
      `FrobDef.BaseField.amount_even, `FrobDef.BaseField.twice_price, `FrobDef.BaseField.tight_field,
      `FrobDef.BaseField.square_forces_even, `FrobDef.BaseField.sharp_energy, `FrobDef.BaseField.sharp_rigid,
      `FrobDef.Singer.solution, `FrobDef.Singer.ratio, `FrobDef.pair_allowed,
      `FrobDef.two_label_product, `FrobDef.ns_one, `FrobDef.reciprocal_pair,
      `FrobDef.two_step, `FrobDef.tail_subset, `FrobDef.nestedTower,
      `FrobDef.layer_parity, `FrobDef.layer_test, `FrobDef.Singer.reduce_primitive,
      `FrobDef.Singer.mod_exp, `FrobDef.Singer.plus, `FrobDef.Singer.inject,
      `FrobDef.Singer.prim, `FrobDef.Singer.unique_pair, `FrobDef.Singer.away,
      `FrobDef.Singer.odd_exp, `FrobDef.Singer.order, `FrobDef.rigid_mark] do
    let some (.thmInfo _) := decls[key]? | throw <| IO.userError s!"missing proof {key}"
    pure ()
  for key in [`FrobDef.BaseField.discount_of_simple, `FrobDef.BaseField.test_price, `FrobDef.Singer.edge_energy,
      `FrobDef.Singer.bit_test, `FrobDef.Singer.edge_corr, `FrobDef.Primes.Places.lift_eq,
      `FrobDef.Primes.mark_mass, `FrobDef.Primes.beyond, `FrobDef.Primes.change_primes,
      `FrobDef.odd_side, `FrobDef.angle_contains, `FrobDef.pure_contains,
      `FrobDef.Singer.corr_zero, `FrobDef.Singer.corr_total, `FrobDef.Singer.corr_nonzero,
      `FrobDef.Singer.weight, `FrobDef.Singer.correlations, `FrobDef.BaseField.matched_move,
      `FrobDef.BaseField.covered, `FrobDef.BaseField.covered_rich, `FrobDef.BaseField.covered_plain,
      `FrobDef.Singer.support, `FrobDef.Singer.classification, `FrobDef.Singer.fixed,
      `FrobDef.Singer.integral, `FrobDef.Singer.character_norm, `FrobDef.Singer.from_perfect,
      `FrobDef.Singer.weil, `FrobDef.Primes.Landau.split, `FrobDef.Primes.Landau.pnt,
      `FrobDef.Primes.Landau.congruence, `FrobDef.Primes.bracket, `FrobDef.Primes.Density.diff,
      `FrobDef.Primes.rate_le, `FrobDef.Primes.rate_nn, `FrobDef.Singer.hits_count,
      `FrobDef.Singer.at_sum, `FrobDef.Singer.at_area, `FrobDef.Singer.at_all,
      `FrobDef.Singer.at_product, `FrobDef.Singer.area_mul_all, `FrobDef.Singer.plane_identity,
      `FrobDef.BaseField.Large.parts, `FrobDef.BaseField.initial_large, `FrobDef.BaseField.Target.support,
      `FrobDef.BaseField.large_row, `FrobDef.BaseField.spectrum_sum, `FrobDef.BaseField.large_bound,
      `FrobDef.squarefree_part, `FrobDef.BaseField.label_bound, `FrobDef.BaseField.dimension_lower,
      `FrobDef.Primes.complement_zero, `FrobDef.Primes.rest_step, `FrobDef.Primes.rest_zero,
      `FrobDef.Singer.ring_char, `FrobDef.Singer.next_area, `FrobDef.Singer.absorbs,
      `FrobDef.Singer.plane_mod, `FrobDef.BaseField.demand_le, `FrobDef.BaseField.finite_test,
      `FrobDef.BaseField.sub_matches, `FrobDef.BaseField.conjugate_matches, `FrobDef.BaseField.Motion.visible,
      `FrobDef.Primes.Landau.tower, `FrobDef.Primes.Landau.stratum, `FrobDef.Primes.Landau.truncation,
      `FrobDef.Primes.Landau.odd_tail, `FrobDef.Primes.Landau.even_order, `FrobDef.Primes.Landau.natural,
      `FrobDef.Primes.Landau.even_natural, `FrobDef.Singer.cover, `FrobDef.Singer.all_positive] do
    let some (.thmInfo _) := decls[key]? | throw <| IO.userError s!"missing proof {key}"
    pure ()
  for key in [`FrobDef.Singer.exists_dense, `FrobDef.Singer.dense_cover, `FrobDef.Geometry.RankData.ends,
      `FrobDef.Geometry.RankData.ns, `FrobDef.Geometry.common_eq, `FrobDef.Geometry.all_definitions,
      `FrobDef.Geometry.dimension_one, `FrobDef.Geometry.supersingular_equal, `FrobDef.Geometry.lower,
      `FrobDef.BaseField.motion_of_power, `FrobDef.BaseField.external_or_internal, `FrobDef.BaseField.motion_eligible,
      `FrobDef.Singer.independent, `FrobDef.Singer.hall, `FrobDef.Singer.shift_center,
      `FrobDef.Primes.log_scale, `FrobDef.Primes.Density.scale, `FrobDef.Primes.slack_eq,
      `FrobDef.Primes.mesh_range, `FrobDef.Primes.mesh_sum, `FrobDef.Singer.planar_perfect,
      `FrobDef.Singer.value_eq, `FrobDef.Singer.value_weil, `FrobDef.Singer.value_fixed,
      `FrobDef.Singer.value_move, `FrobDef.Primes.visits, `FrobDef.Primes.grid_sum,
      `FrobDef.Primes.grid_error, `FrobDef.BaseField.scale_ne, `FrobDef.BaseField.scale_fixed,
      `FrobDef.BaseField.scale_sq, `FrobDef.BaseField.scale_angle, `FrobDef.BaseField.scale_weil,
      `FrobDef.BaseField.scale_field, `FrobDef.BaseField.scale_mark, `FrobDef.BaseField.scale_orbit,
      `FrobDef.BaseField.scale_price, `FrobDef.BaseField.reduce_demand, `FrobDef.BaseField.degree_min,
      `FrobDef.BaseField.admissible_rich, `FrobDef.BaseField.shared_funds, `FrobDef.BaseField.split_demand,
      `FrobDef.BaseField.one_side, `FrobDef.BaseField.adjusted_row, `FrobDef.BaseField.demand_even,
      `FrobDef.BaseField.adjusted_lower, `FrobDef.Singer.image_mem_iff, `FrobDef.Singer.image_planar,
      `FrobDef.Singer.translate_planar, `FrobDef.Singer.translate_center, `FrobDef.Singer.dilate_planar,
      `FrobDef.Singer.dilate_center, `FrobDef.Singer.unique_translation, `FrobDef.Geometry.minimal_index,
      `FrobDef.Geometry.simple_one, `FrobDef.Geometry.product_scaled, `FrobDef.Geometry.ratio_scaled,
      `FrobDef.Primes.succ_limit, `FrobDef.Primes.Density.grid_limit, `FrobDef.Primes.Density.slack_limit,
      `FrobDef.Primes.Density.face_limit, `FrobDef.Geometry.marked_fit, `FrobDef.Geometry.discounted,
      `FrobDef.Singer.vanishing_sum, `FrobDef.Singer.sum_indicator, `FrobDef.Singer.signed_distinct,
      `FrobDef.Singer.values_injective, `FrobDef.Primes.prime_log_nn, `FrobDef.Primes.theta_hi,
      `FrobDef.Primes.theta_lo, `FrobDef.Primes.low_le, `FrobDef.Primes.Density.theta_limit] do
    let some (.thmInfo _) := decls[key]? | throw <| IO.userError s!"missing proof {key}"
    pure ()
  for key in [`FrobDef.Extremal.cap_pos, `FrobDef.Extremal.part_pos, `FrobDef.Extremal.part_ge,
      `FrobDef.Extremal.parts_le, `FrobDef.Extremal.indiv, `FrobDef.Extremal.bounded,
      `FrobDef.Extremal.sum_prime_le, `FrobDef.Geometry.elliptic_trace, `FrobDef.Geometry.trace_one_ok,
      `FrobDef.Geometry.ordinary_pair, `FrobDef.Geometry.ordinary_seed, `FrobDef.Extremal.cube_eq,
      `FrobDef.Extremal.cube_one, `FrobDef.Extremal.simple_sub, `FrobDef.Extremal.other_sub,
      `FrobDef.Extremal.other_square, `FrobDef.Extremal.few_above, `FrobDef.Extremal.few_other,
      `FrobDef.none_marked, `FrobDef.trivial_order, `FrobDef.mixed_order,
      `FrobDef.joint_ns, `FrobDef.joint_end, `FrobDef.Geometry.power_match,
      `FrobDef.Geometry.contribution_count, `FrobDef.Geometry.nested, `FrobDef.Geometry.Layer.present,
      `FrobDef.Geometry.Layer.left, `FrobDef.Extremal.sum_log_parts, `FrobDef.Extremal.cap_one,
      `FrobDef.Extremal.loss_bound, `FrobDef.Extremal.log_truncation, `FrobDef.Geometry.OverSeed.raise,
      `FrobDef.Geometry.OverSeed.bound, `FrobDef.Geometry.OverSeed.join, `FrobDef.Geometry.twist_contribution,
      `FrobDef.Geometry.Layer.twists, `FrobDef.Geometry.Layer.delivers, `FrobDef.Extremal.full_real,
      `FrobDef.Extremal.half_real, `FrobDef.Extremal.eligible_ok, `FrobDef.Extremal.Constraints.bdd,
      `FrobDef.Extremal.Constraints.maximal, `FrobDef.Geometry.seed_diagonal, `FrobDef.Geometry.scalar_seed,
      `FrobDef.Extremal.unit_bound, `FrobDef.Extremal.slack_majorant, `FrobDef.Extremal.group_bound,
      `FrobDef.Extremal.cardinal_bound, `FrobDef.Geometry.imaginary_seed, `FrobDef.Geometry.simple_seed,
      `FrobDef.Geometry.choose_seed, `FrobDef.Geometry.match_transfer, `FrobDef.Geometry.full_price,
      `FrobDef.Extremal.support_logs, `FrobDef.Extremal.Constraints.majorizes, `FrobDef.ns_increases,
      `FrobDef.Geometry.match_union, `FrobDef.Geometry.merge, `FrobDef.Geometry.vacant,
      `FrobDef.Geometry.assemble, `FrobDef.Extremal.selection_ok, `FrobDef.Extremal.no_overlap,
      `FrobDef.Extremal.selection_pay, `FrobDef.Extremal.selection_value, `FrobDef.Extremal.Constraints.minorizes,
      `FrobDef.Extremal.cast_top, `FrobDef.Extremal.log_top, `FrobDef.Extremal.scale_top,
      `FrobDef.Extremal.cut_top, `FrobDef.Extremal.cast_one, `FrobDef.Extremal.log_nat] do
    let some (.thmInfo _) := decls[key]? | throw <| IO.userError s!"missing proof {key}"
    pure ()
  for key in [`FrobDef.Extremal.scale_pos, `FrobDef.Extremal.scale_sq, `FrobDef.Extremal.log_over_self,
      `FrobDef.Extremal.log_scale_half, `FrobDef.Extremal.log_cut, `FrobDef.Extremal.integer_shift,
      `FrobDef.Geometry.one_power, `FrobDef.Geometry.attained, `FrobDef.Geometry.dimension_two,
      `FrobDef.Geometry.dimension_pos, `FrobDef.Geometry.inverse_minimum, `FrobDef.Separated.no_cross,
      `FrobDef.Separated.no_product, `FrobDef.Separated.ends, `FrobDef.Separated.classes,
      `FrobDef.away_from_six, `FrobDef.Geometry.realize_test, `FrobDef.Geometry.single_choice,
      `FrobDef.Geometry.end_between, `FrobDef.Geometry.ns_between, `FrobDef.Geometry.common_between,
      `FrobDef.Geometry.from_units, `FrobDef.Geometry.pad, `FrobDef.Extremal.loss_bigO,
      `FrobDef.Extremal.loss_limit, `FrobDef.Extremal.linear_limit, `FrobDef.Geometry.choice_sum,
      `FrobDef.Geometry.adjusted_two, `FrobDef.Geometry.adjusted_upper, `FrobDef.Geometry.all_squarefree,
      `FrobDef.Geometry.odd_support, `FrobDef.Geometry.pure_even, `FrobDef.Geometry.forced_value,
      `FrobDef.Geometry.exact_pair, `FrobDef.Geometry.forced_both, `FrobDef.Geometry.pad_example,
      `FrobDef.Geometry.example_lift, `FrobDef.Geometry.example_one, `FrobDef.integral_conjugate,
      `FrobDef.same_power_mod, `FrobDef.opposite_dvd, `FrobDef.not_opposite,
      `FrobDef.Extremal.tagged, `FrobDef.Extremal.scaled_logs, `FrobDef.Extremal.scaled_slack,
      `FrobDef.Extremal.scaled_face, `FrobDef.Extremal.scaled_linear, `FrobDef.eval_invariant,
      `FrobDef.iterate_divisible, `FrobDef.integral_step, `FrobDef.inv_order,
      `FrobDef.move_order, `FrobDef.join_order, `FrobDef.power_eq_of_order,
      `FrobDef.conjugate_period, `FrobDef.internal_period, `FrobDef.angle_relation,
      `FrobDef.third_root, `FrobDef.fourth_root, `FrobDef.sixth_root,
      `FrobDef.trace_order, `FrobDef.BaseField.eligible_discount, `FrobDef.BaseField.test_iff,
      `FrobDef.Extremal.twice_cut, `FrobDef.Extremal.Densities.budget_limit, `FrobDef.Extremal.Densities.minor_limit,
      `FrobDef.Extremal.Densities.offset_limit, `FrobDef.Extremal.Densities.major_limit, `FrobDef.Geometry.ends_of_pair,
      `FrobDef.Geometry.from_trace, `FrobDef.Geometry.choices, `FrobDef.Extremal.inside] do
    let some (.thmInfo _) := decls[key]? | throw <| IO.userError s!"missing proof {key}"
    pure ()
  for key in [`FrobDef.Extremal.optimum_value, `FrobDef.Extremal.Constraints.normalized, `FrobDef.Extremal.Constraints.sharp,
      `FrobDef.BaseField.residue_test, `FrobDef.BaseField.nonsquare_two, `FrobDef.BaseField.five_test,
      `FrobDef.BaseField.only_seven, `FrobDef.neg_in, `FrobDef.neg_out,
      `FrobDef.neg_fixes, `FrobDef.BaseField.val_neg, `FrobDef.BaseField.IndexOK.neg,
      `FrobDef.BaseField.Test.neg, `FrobDef.Isolated.trace_square, `FrobDef.Isolated.test_square,
      `FrobDef.square_third, `FrobDef.square_fourth, `FrobDef.square_sixth,
      `FrobDef.seven_quadratic, `FrobDef.seven_pair, `FrobDef.seven_fixed,
      `FrobDef.seven_move, `FrobDef.twist_weil, `FrobDef.Extremal.radical_exact,
      `FrobDef.Extremal.radical_sf, `FrobDef.Extremal.radical_big, `FrobDef.Extremal.radical_funds,
      `FrobDef.Extremal.radical_coprime, `FrobDef.Extremal.zero_density, `FrobDef.old_power,
      `FrobDef.orient, `FrobDef.from_match, `FrobDef.orient_test,
      `FrobDef.BaseField.square_valuation, `FrobDef.BaseField.prime_power_parity, `FrobDef.BaseField.trace_prime,
      `FrobDef.BaseField.trace_square_exists, `FrobDef.BaseField.val_sub, `FrobDef.BaseField.lower_value,
      `FrobDef.BaseField.integral_value, `FrobDef.Geometry.ordinary_conjugate, `FrobDef.Geometry.ordinary_index,
      `FrobDef.Oriented.move, `FrobDef.combine_orders, `FrobDef.oriented_block,
      `FrobDef.over_existing, `FrobDef.Extremal.polynomial_costs, `FrobDef.Extremal.polynomial_max,
      `FrobDef.Extremal.polynomial_limit, `FrobDef.BaseField.split_power, `FrobDef.BaseField.split_angle,
      `FrobDef.BaseField.nonsplit_angle, `FrobDef.Geometry.safe_cutoff, `FrobDef.Geometry.price_eq,
      `FrobDef.Geometry.above_cost, `FrobDef.Geometry.broad_cost, `FrobDef.Geometry.above_powers,
      `FrobDef.Geometry.factor_one, `FrobDef.Geometry.oriented_choice, `FrobDef.Geometry.preserve,
      `FrobDef.Geometry.seven_covers, `FrobDef.Geometry.seven_degree, `FrobDef.Geometry.seven_seed,
      `FrobDef.Geometry.make_seven, `FrobDef.Singer.power_letter, `FrobDef.Singer.multiplier,
      `FrobDef.Singer.shifted_root, `FrobDef.BaseField.trace_period_pos, `FrobDef.Isolated.trace_period,
      `FrobDef.Geometry.ordinary_equal, `FrobDef.Geometry.cost_seven, `FrobDef.Geometry.seven_boundary] do
    let some (.thmInfo _) := decls[key]? | throw <| IO.userError s!"missing proof {key}"
    pure ()
  for key in [`FrobDef.Geometry.seven_lower, `FrobDef.Geometry.trace_witness, `FrobDef.Geometry.elliptic_marked,
      `FrobDef.Geometry.delta_nn, `FrobDef.Geometry.discount_density, `FrobDef.Geometry.geometric_costs,
      `FrobDef.Geometry.fixed_field, `FrobDef.Geometry.odd_radical, `FrobDef.Geometry.signed_assembly,
      `FrobDef.Singer.full_conjugate, `FrobDef.Singer.singer_index, `FrobDef.Singer.prime_base_ordinary,
      `FrobDef.Isolated.low_dimension, `FrobDef.Isolated.ratio_dvd, `FrobDef.Geometry.signed_goal,
      `FrobDef.Geometry.exact_squarefree, `FrobDef.BaseField.TracePeriod.divisors, `FrobDef.BaseField.quotient_necessary,
      `FrobDef.Geometry.Restricted.occurs, `FrobDef.Geometry.Restricted.lower, `FrobDef.Geometry.ordinary_periods,
      `FrobDef.Geometry.field_two_test, `FrobDef.Geometry.field_two_cost, `FrobDef.Geometry.mixed_periods,
      `FrobDef.Geometry.Example.quotient, `FrobDef.Geometry.fixed_table, `FrobDef.Singer.boundary_test,
      `FrobDef.Singer.boundary_cost, `FrobDef.Singer.exact_boundary, `FrobDef.Singer.exact_orbit,
      `FrobDef.Singer.boundary_inverse, `FrobDef.Singer.ratio_action, `FrobDef.Singer.necessary,
      `FrobDef.Singer.enough, `FrobDef.Singer.parameter_test, `FrobDef.Singer.characterization,
      `FrobDef.Singer.minimizers, `FrobDef.Singer.labels_unique, `FrobDef.Singer.signed_move,
      `FrobDef.Singer.signed_block, `FrobDef.Singer.unit_action, `FrobDef.Singer.parameter_injective,
      `FrobDef.Singer.normal_form, `FrobDef.Singer.point_off, `FrobDef.Singer.label_exists,
      `FrobDef.Singer.parametrization, `FrobDef.Singer.exact_count, `FrobDef.Singer.positive_count,
      `FrobDef.rational_cost, `FrobDef.number_field, `FrobDef.inverse,
      `FrobDef.six_box_inverse, `FrobDef.supersingular_inverse, `FrobDef.nonsquare_forces_two,
      `FrobDef.squarefree_inverse, `FrobDef.fixed_field_limits, `FrobDef.density,
      `FrobDef.comparison, `FrobDef.fixed_quotients, `FrobDef.all_quotients,
      `FrobDef.prime_boundary] do
    let some (.thmInfo _) := decls[key]? | throw <| IO.userError s!"missing proof {key}"
    pure ()
  let task : Lean.CollectAxioms.M Unit := do
    for (name, _) in decls do
      Lean.CollectAxioms.collect name
  let (_, s) := (task.run verified).run {}
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  unless s.axioms.size == allowed.size && allowed.all s.axioms.contains do
    throw <| IO.userError s!"unexpected foundation list {s.axioms}"
  IO.println s!"Kernel replay OK for {modules.toList.length} modules, {decls.size} distinct declarations and {proofs} theorem entries. Exact repeats = {repeats}."
  IO.println "All replayed declarations together use [propext, Classical.choice, Quot.sound]."
