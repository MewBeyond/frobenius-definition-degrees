import Conventions

/-! Definitions, public statements and their complete dependency reports. -/

#print FrobDef.Ω
#print FrobDef.Γ
#print FrobDef.GroupQ
#print FrobDef.fixes
#print FrobDef.width
#print FrobDef.degree
#print FrobDef.block
#print FrobDef.Primes.box
#print FrobDef.Primes.allP
#print FrobDef.Primes.count
#print FrobDef.Primes.rate
#print FrobDef.Primes.Density
#print FrobDef.Rectification.arc
#print FrobDef.level
#print FrobDef.level_normal
#print FrobDef.Full
#print FrobDef.finiteOrder
#print FrobDef.period
#print FrobDef.Primes.mass
#print FrobDef.Rectification.RowBound
#print FrobDef.Rectification.MaxMinor
#print FrobDef.Primes
#print FrobDef.column
#print FrobDef.step
#print FrobDef.translations
#print FrobDef.spin
#print FrobDef.Rectification.prepend
#print FrobDef.Rectification.cofactor
#print FrobDef.Rectification.embed
#print FrobDef.slice
#print FrobDef.budget
#print FrobDef.cross
#print FrobDef.correction
#print FrobDef.Rectification.Relation
#print FrobDef.Rectification.system
#print FrobDef.enriched
#print FrobDef.Witness
#print FrobDef.bill
#print FrobDef.earn
#print FrobDef.splitCase
#print FrobDef.Stable
#print FrobDef.point
#print FrobDef.reps
#print FrobDef.Admissible
#print FrobDef.Funds
#print FrobDef.Row
#print FrobDef.radical
#print FrobDef.frame
#print FrobDef.Clean
#print FrobDef.zeros
#print FrobDef.torsion
#print FrobDef.depth
#print FrobDef.part
#print FrobDef.priced
#print FrobDef.cost
#print FrobDef.minimumDegree
#print FrobDef.Fixed
#print FrobDef.Piece
#print FrobDef.realPartTwice
#print FrobDef.wave
#print FrobDef.transform
#print FrobDef.corr
#print FrobDef.spectrumAt
#print FrobDef.Flat
#print FrobDef.Arch
#print FrobDef.view
#print FrobDef.conjugation
#print FrobDef.Weil
#print FrobDef.mate
#print FrobDef.angle
#print FrobDef.Marked
#print FrobDef.request
#print FrobDef.Integers
#print FrobDef.Expansion
#print FrobDef.iq
#print FrobDef.rational
#print FrobDef.ValidPoly
#print FrobDef.energy
#print FrobDef.occupied
#print FrobDef.pairValue
#print FrobDef.Place
#print FrobDef.bucket
#print FrobDef.Narrow
#print FrobDef.embedding
#print FrobDef.squares
#print FrobDef.residueOrder
#print FrobDef.Sound
#print FrobDef.volume
#print FrobDef.endLabels
#print FrobDef.nsLabels
#print FrobDef.spanOrder
#print FrobDef.dEnd
#print FrobDef.dNS
#print FrobDef.IntegralAction
#print FrobDef.IntegralAction.descends
#print FrobDef.IntegralAction.invariantRank
#print FrobDef.IntegralAction.fieldDegree
#print FrobDef.saturate
#print FrobDef.BaseField
#print FrobDef.Family
#print FrobDef.ScalarAfter
#print FrobDef.BaseField.q
#print FrobDef.BaseField.Ordinary
#print FrobDef.BaseField.Matches
#print FrobDef.BaseField.Discount
#print FrobDef.Isolated
#print FrobDef.twoPower
#print FrobDef.radicalRoot
#print FrobDef.radicalDegree
#print FrobDef.towerGroup
#print FrobDef.towerDegree
#print FrobDef.killed
#print FrobDef.TateRanks
#print FrobDef.BaseField.threshold
#print FrobDef.Exception
#print FrobDef.QuotientValue
#print FrobDef.Presented
#print FrobDef.BaseField.IndexOK
#print FrobDef.Singer.Line
#print FrobDef.BaseField.amount
#print FrobDef.BaseField.dimensionCost
#print FrobDef.oddTail
#print FrobDef.Singer.letter
#print FrobDef.BaseField.Consistent
#print FrobDef.Primes.Places
#print FrobDef.Primes.Places.lift
#print FrobDef.Primes.Places.splits
#print FrobDef.Primes.ideals
#print FrobDef.Primes.Landau
#print FrobDef.Primes.mark
#print FrobDef.Singer.word
#print FrobDef.Singer.Planar
#print FrobDef.Singer.SignedPlanar
#print FrobDef.Singer.liftSum
#print FrobDef.Singer.polyLift
#print FrobDef.Singer.Perfect
#print FrobDef.Singer.area
#print FrobDef.Singer.reverseArea
#print FrobDef.Singer.hits
#print FrobDef.BaseField.Large
#print FrobDef.BaseField.LargeTarget
#print FrobDef.BaseField.PureTarget
#print FrobDef.BaseField.Target
#print FrobDef.Primes.rest
#print FrobDef.Primes.evenConstant
#print FrobDef.Singer.PGroup
#print FrobDef.Singer.dilate
#print FrobDef.BaseField.Motion
#print FrobDef.BaseField.Test
#print FrobDef.BaseField.Eligible
#print FrobDef.BaseField.demand
#print FrobDef.BaseField.adjustedCost
#print FrobDef.Geometry
#print FrobDef.Geometry.fits
#print FrobDef.Geometry.endDegree
#print FrobDef.Geometry.nsDegree
#print FrobDef.Geometry.commonDegree
#print FrobDef.Geometry.RankData
#print FrobDef.Geometry.StructureData
#print FrobDef.Geometry.SimpleData
#print FrobDef.Geometry.TraceAllowed
#print FrobDef.Geometry.EllipticData
#print FrobDef.Geometry.ProductData
#print FrobDef.Geometry.Restricted
#print FrobDef.Geometry.RestrictionData
#print FrobDef.Singer.center
#print FrobDef.Primes.slack
#print FrobDef.Primes.face
#print FrobDef.Primes.theta
#print FrobDef.Primes.mesh
#print FrobDef.Singer.indicator
#print FrobDef.Singer.value
#print FrobDef.Primes.grid
#print FrobDef.BaseField.scale
#print FrobDef.Singer.translate
#print FrobDef.Primes.slackRate
#print FrobDef.Primes.faceRate
#print FrobDef.Primes.low
#print FrobDef.Extremal.cap
#print FrobDef.Extremal.eligible
#print FrobDef.Extremal.cubeCut
#print FrobDef.Extremal.simplePart
#print FrobDef.Extremal.other
#print FrobDef.Geometry.contribution
#print FrobDef.Geometry.Layer
#print FrobDef.Extremal.loss
#print FrobDef.Extremal.reward
#print FrobDef.Geometry.OverSeed
#print FrobDef.Extremal.price
#print FrobDef.Extremal.fullTag
#print FrobDef.Extremal.halfTag
#print FrobDef.Extremal.Allowed
#print FrobDef.Extremal.pay
#print FrobDef.Extremal.Constraints
#print FrobDef.Extremal.optimum
#print FrobDef.Geometry.factor
#print FrobDef.Geometry.Seed
#print FrobDef.Extremal.excess
#print FrobDef.Extremal.offsets
#print FrobDef.Extremal.major
#print FrobDef.Extremal.selection
#print FrobDef.Extremal.minor
#print FrobDef.Extremal.budget
#print FrobDef.Extremal.scale
#print FrobDef.Extremal.cut
#print FrobDef.Geometry.Between
#print FrobDef.Geometry.Dimensions
#print FrobDef.Separated
#print FrobDef.Extremal.errorFactor
#print FrobDef.Geometry.Example
#print FrobDef.Extremal.Densities
#print FrobDef.TestTrace
#print FrobDef.Extremal.Asymptotic
#print FrobDef.gaussSeven
#print FrobDef.Extremal.noHalf
#print FrobDef.Oriented
#print FrobDef.Extremal.polyValues
#print FrobDef.Geometry.cutoff
#print FrobDef.BaseField.TracePeriod
#print FrobDef.BaseField.QuotientTable
#print FrobDef.Geometry.values
#print FrobDef.Geometry.delta
#print FrobDef.Geometry.HasQuotient
#print FrobDef.Singer.OffCenter
#print FrobDef.Singer.signed
#print FrobDef.Singer.Normalized
#print FrobDef.Singer.Parameter
#print FrobDef.Singer.pointOf
#print FrobDef.Singer.labels
#print FrobDef.Singer.SmallSpectra
#print FrobDef.Singer.parameterMap
#print FrobDef.ClassicalGeometry
#print FrobDef.FieldModels
#print FrobDef.PNT
#print FrobDef.PrimeIdealTheorem
#print FrobDef.InverseLaw
#print FrobDef.LimitLaw
#print FrobDef.LonePair

#check FrobDef.mem_fixes
#check FrobDef.intQ
#check FrobDef.orbit_full
#check FrobDef.deg_eq
#check FrobDef.width_eq
#check FrobDef.width_top
#check FrobDef.degree_pos
#check FrobDef.orbit_sub
#check FrobDef.orbit_finite
#check FrobDef.mem_block
#check FrobDef.mem_self
#check FrobDef.card_block
#check FrobDef.width_pos
#check FrobDef.block_eq
#check FrobDef.width_mul
#check FrobDef.degree_le
#check FrobDef.width_dvd
#check FrobDef.width_of_primitive
#check FrobDef.Primes.in_box
#check FrobDef.Primes.in_all
#check FrobDef.Primes.total_as_count
#check FrobDef.Primes.count_mono
#check FrobDef.Primes.count_nonneg
#check FrobDef.Primes.log_ratio_pos
#check FrobDef.Primes.count_sub
#check FrobDef.Primes.rate_sub
#check FrobDef.Rectification.arc_sole
#check FrobDef.Rectification.some_sum
#check FrobDef.Rectification.unimodular
#check FrobDef.primitive
#check FrobDef.reduce_root
#check FrobDef.mem_level
#check FrobDef.pow_supplies
#check FrobDef.level_anti
#check FrobDef.level_eq
#check FrobDef.level_index
#check FrobDef.pow_unique
#check FrobDef.level_mul
#check FrobDef.commutes_at
#check FrobDef.full_top
#check FrobDef.Full.of_dvd
#check FrobDef.Full.price
#check FrobDef.level_product
#check FrobDef.joint_independent
#check FrobDef.conductor
#check FrobDef.finite_pos
#check FrobDef.finite_eq
#check FrobDef.finite_dvd
#check FrobDef.finite_primitive
#check FrobDef.period_pos
#check FrobDef.ratio_dvd
#check FrobDef.period_dvd
#check FrobDef.period_mono
#check FrobDef.prime_power_lcm
#check FrobDef.prime_power_entry
#check FrobDef.locate
#check FrobDef.Primes.sqrt_top
#check FrobDef.Primes.log_over_root
#check FrobDef.Primes.shallow_bound
#check FrobDef.Primes.transfer
#check FrobDef.Rectification.reduce_rows
#check FrobDef.Rectification.det_rows
#check FrobDef.Rectification.det_pairs
#check FrobDef.Rectification.inject_columns
#check FrobDef.Rectification.minor_bound
#check FrobDef.Rectification.choose_minor
#check FrobDef.Rectification.minor_proper
#check FrobDef.Primes.sub
#check FrobDef.primes_of
#check FrobDef.col_pow
#check FrobDef.col_one
#check FrobDef.col_self
#check FrobDef.column.pos
#check FrobDef.column.coprime
#check FrobDef.coprime_complement
#check FrobDef.prod_columns
#check FrobDef.totient_columns
#check FrobDef.enriched_columns
#check FrobDef.step_ne
#check FrobDef.step_pow
#check FrobDef.step_self
#check FrobDef.fixes_pow
#check FrobDef.translation_size
#check FrobDef.translation_exponent
#check FrobDef.width_tower
#check FrobDef.width_pow
#check FrobDef.shift_exponent
#check FrobDef.spin_apply
#check FrobDef.spin_inj
#check FrobDef.multiplier_ker
#check FrobDef.multiplier_card
#check FrobDef.splitting
#check FrobDef.spin_bound
#check FrobDef.orbit_image
#check FrobDef.Rectification.prepend_zero
#check FrobDef.Rectification.prepend_succ
#check FrobDef.Rectification.expand
#check FrobDef.Rectification.MaxMinor.relation
#check FrobDef.Rectification.MaxMinor.complete
#check FrobDef.Rectification.pivot_vec
#check FrobDef.Rectification.MaxMinor.lift
#check FrobDef.fixes_over
#check FrobDef.budget_pos
#check FrobDef.budget_bound
#check FrobDef.budget_step
#check FrobDef.step_torsion
#check FrobDef.shift_of_right
#check FrobDef.equal_shift
#check FrobDef.cross_apply
#check FrobDef.cross_level
#check FrobDef.correction_symm
#check FrobDef.correction_torsion
#check FrobDef.unrestricted
#check FrobDef.Rectification.system_minor
#check FrobDef.Rectification.system_apply
#check FrobDef.Rectification.system_ones
#check FrobDef.Rectification.system_residues
#check FrobDef.Rectification.system_unit
#check FrobDef.comparable_pp
#check FrobDef.pp_le_dvd
#check FrobDef.pp_dvd
#check FrobDef.pp_strip
#check FrobDef.two_strip
#check FrobDef.cyclic_nested
#check FrobDef.within_cyclic
#check FrobDef.Rectification.rectify
#check FrobDef.Rectification.unique_difference
#check FrobDef.motion
#check FrobDef.free_unit
#check FrobDef.free_face
#check FrobDef.forced_full
#check FrobDef.all_multipliers
#check FrobDef.root_mod
#check FrobDef.move_generator
#check FrobDef.unit_card
#check FrobDef.dyadic_cyclic
#check FrobDef.card_mono
#check FrobDef.cyclic_cap
#check FrobDef.index_pair
#check FrobDef.face_bound
#check FrobDef.enriched_two
#check FrobDef.relative_price
#check FrobDef.bill_dvd
#check FrobDef.split_bill
#check FrobDef.Witness.dividend
#check FrobDef.Witness.crossing
#check FrobDef.Witness.cap
#check FrobDef.Witness.small_of_cyclic
#check FrobDef.Witness.cap_unequal
#check FrobDef.Witness.other_right
#check FrobDef.Witness.other_left
#check FrobDef.Witness.neither
#check FrobDef.Witness.dyadic
#check FrobDef.pay
#check FrobDef.pay_more
#check FrobDef.Witness.paid
#check FrobDef.Witness.single
#check FrobDef.Witness.extra
#check FrobDef.Witness.escape
#check FrobDef.Witness.place
#check FrobDef.level_order
#check FrobDef.joint_price
#check FrobDef.conjugate_slice
#check FrobDef.suborbit_le
#check FrobDef.block_reverse
#check FrobDef.suborbit_eq
#check FrobDef.enrich_move
#check FrobDef.equal_width
#check FrobDef.point_in
#check FrobDef.rep_mem
#check FrobDef.rep_source
#check FrobDef.rep_sub
#check FrobDef.rep_id
#check FrobDef.rep_disjoint
#check FrobDef.rep_cover
#check FrobDef.split_sum
#check FrobDef.split_card
#check FrobDef.small_sum
#check FrobDef.double_sum
#check FrobDef.simultaneous
#check FrobDef.alone
#check FrobDef.together
#check FrobDef.balance
#check FrobDef.allocation
#check FrobDef.radical_pos
#check FrobDef.frame_pos
#check FrobDef.radical_frame
#check FrobDef.column_frame
#check FrobDef.radical_dvd
#check FrobDef.price_over
#check FrobDef.extract
#check FrobDef.mem_zeros
#check FrobDef.zeros_size
#check FrobDef.zeros_live
#check FrobDef.ne_of_eval
#check FrobDef.clean_iff
#check FrobDef.clean_poly
#check FrobDef.zeros_mul
#check FrobDef.zeros_stable
#check FrobDef.enriched_one
#check FrobDef.admissible_flat
#check FrobDef.Admissible.move
#check FrobDef.admissible_le
#check FrobDef.admissible_earn
#check FrobDef.cost_large
#check FrobDef.cost_funds
#check FrobDef.cost_row
#check FrobDef.cost_halves
#check FrobDef.simultaneous_cost
#check FrobDef.depth_eq
#check FrobDef.part_eq
#check FrobDef.part_dvd
#check FrobDef.part_prod
#check FrobDef.whole_dvd
#check FrobDef.p_part
#check FrobDef.frame_dvd
#check FrobDef.priced_sub
#check FrobDef.priced_gt
#check FrobDef.priced_primes
#check FrobDef.missed
#check FrobDef.has_price
#check FrobDef.cost_bound
#check FrobDef.finite_one
#check FrobDef.period_single
#check FrobDef.period_empty
#check FrobDef.two_card
#check FrobDef.inverse_bound
#check FrobDef.Fixed.div
#check FrobDef.Fixed.pow
#check FrobDef.Fixed.transport
#check FrobDef.Fixed.degree_bound
#check FrobDef.fixed_root
#check FrobDef.Fixed.raise
#check FrobDef.level_lcm
#check FrobDef.even_price_rises
#check FrobDef.no_extra
#check FrobDef.no_extra_period
#check FrobDef.fixed_mem
#check FrobDef.integral_expansion
#check FrobDef.as_sum
#check FrobDef.primitive_mul
#check FrobDef.primitive_minus
#check FrobDef.primitive_four
#check FrobDef.inverse_conj
#check FrobDef.split_ineq
#check FrobDef.same_index
#check FrobDef.stable_block
#check FrobDef.clean_block
#check FrobDef.Stable.union
#check FrobDef.Clean.union
#check FrobDef.block_size
#check FrobDef.piece_single
#check FrobDef.odd_piece
#check FrobDef.sign_piece
#check FrobDef.real_square
#check FrobDef.real_fixed
#check FrobDef.root_two_action
#check FrobDef.dyadic_actors
#check FrobDef.contains_sqrt_two
#check FrobDef.four_excludes
#check FrobDef.fixed_commute
#check FrobDef.no_quartic
#check FrobDef.wave_zero
#check FrobDef.wave_mul
#check FrobDef.wave_add
#check FrobDef.wave_neg
#check FrobDef.wave_ne
#check FrobDef.orthogonality
#check FrobDef.inversion
#check FrobDef.correlation_transform
#check FrobDef.corr_origin
#check FrobDef.flat_from_values
#check FrobDef.pair_right
#check FrobDef.pair_left
#check FrobDef.pair_piece
#check FrobDef.nat_int
#check FrobDef.cast_ne
#check FrobDef.mate_ne
#check FrobDef.mate_mate
#check FrobDef.mate_mul
#check FrobDef.mate_map
#check FrobDef.complex_mate
#check FrobDef.mate_in
#check FrobDef.inv_arch
#check FrobDef.angle_map
#check FrobDef.demand
#check FrobDef.requests_cover
#check FrobDef.piece_limit
#check FrobDef.exact_large
#check FrobDef.exact_set
#check FrobDef.mate_eq
#check FrobDef.angle_one
#check FrobDef.real_iff_mate
#check FrobDef.real_degree
#check FrobDef.conjugates_from_trace
#check FrobDef.nonreal_even
#check FrobDef.large_even
#check FrobDef.prime_nonunit
#check FrobDef.eval_frobenius
#check FrobDef.eval_divisible
#check FrobDef.frobenius_multiple
#check FrobDef.frequency_image
#check FrobDef.complex_frequency
#check FrobDef.remove_common
#check FrobDef.expansion_flat
#check FrobDef.rational_ne
#check FrobDef.rational_size
#check FrobDef.root_orbit
#check FrobDef.roots_rational
#check FrobDef.stable_over_Q
#check FrobDef.rational_lower
#check FrobDef.rational_attainment
#check FrobDef.rational_minimum
#check FrobDef.half_mandatory
#check FrobDef.order_eight
#check FrobDef.zero_shift
#check FrobDef.energy_row
#check FrobDef.parseval_gap
#check FrobDef.ordered_gap
#check FrobDef.light_row
#check FrobDef.mem_occ
#check FrobDef.gap_support
#check FrobDef.finite_inv
#check FrobDef.finite_div
#check FrobDef.Marked.move
#check FrobDef.mate_angle
#check FrobDef.pair_mate
#check FrobDef.pair_self
#check FrobDef.angle_ratio
#check FrobDef.marked_ratio
#check FrobDef.marked_pair
#check FrobDef.marked_transfer
#check FrobDef.Place.red_nat
#check FrobDef.Place.red_one
#check FrobDef.Place.red_mul
#check FrobDef.Place.red_pow
#check FrobDef.Place.residue_one
#check FrobDef.Place.away
#check FrobDef.bucket_gap
#check FrobDef.compress
#check FrobDef.short_inj
#check FrobDef.Narrow.bound
#check FrobDef.Narrow.same
#check FrobDef.field_group
#check FrobDef.enlarge
#check FrobDef.strict_row
#check FrobDef.abs_sum_le_squares
#check FrobDef.support_squares
#check FrobDef.gap_id
#check FrobDef.gap_nonnegative
#check FrobDef.Place.unique_lift
#check FrobDef.Place.on_roots
#check FrobDef.Place.frob_root
#check FrobDef.Place.local_motion
#check FrobDef.order_positive
#check FrobDef.root_congruence
#check FrobDef.local_degree
#check FrobDef.Sound.nz
#check FrobDef.Sound.closed
#check FrobDef.Sound.stable
#check FrobDef.Sound.clean
#check FrobDef.Sound.reciprocal
#check FrobDef.Sound.count_mate
#check FrobDef.repeated
#check FrobDef.volume_le
#check FrobDef.Sound.sum
#check FrobDef.in_end
#check FrobDef.in_ns
#check FrobDef.span_pos
#check FrobDef.span_dvd
#check FrobDef.span_entry
#check FrobDef.no_prime_multiple
#check FrobDef.no_ramification
#check FrobDef.fixed_marked_even
#check FrobDef.IntegralAction.coordinates
#check FrobDef.IntegralAction.suffices_on_generators
#check FrobDef.IntegralAction.trivial_iff
#check FrobDef.IntegralAction.rank_iff
#check FrobDef.IntegralAction.common
#check FrobDef.IntegralAction.degree_spec
#check FrobDef.IntegralAction.degree_min
#check FrobDef.end_dvd
#check FrobDef.end_period
#check FrobDef.ns_dvd
#check FrobDef.ns_value
#check FrobDef.end_value
#check FrobDef.Sound.end_pair
#check FrobDef.Sound.divides
#check FrobDef.Sound.diagonal
#check FrobDef.Sound.all_angles
#check FrobDef.conjugate_maps
#check FrobDef.torsion_transport
#check FrobDef.torsion_independent
#check FrobDef.saturation_sub
#check FrobDef.saturation_stable
#check FrobDef.saturation_clean
#check FrobDef.saturation_bound
#check FrobDef.safe_envelope
#check FrobDef.free_squarefree
#check FrobDef.Narrow.injective
#check FrobDef.Narrow.hole
#check FrobDef.Narrow.extreme
#check FrobDef.residue_iff
#check FrobDef.lower_order
#check FrobDef.upper_order
#check FrobDef.parity_lift
#check FrobDef.width_upper
#check FrobDef.fixed_gcd
#check FrobDef.width_lower
#check FrobDef.no_square
#check FrobDef.quadratic_gap
#check FrobDef.square_gap
#check FrobDef.BaseField.hq
#check FrobDef.BaseField.nonzero
#check FrobDef.BaseField.exponent
#check FrobDef.BaseField.val_one
#check FrobDef.BaseField.val_pow
#check FrobDef.BaseField.val_q
#check FrobDef.BaseField.val_torsion
#check FrobDef.BaseField.half_slope
#check FrobDef.BaseField.no_ordinary
#check FrobDef.via_third
#check FrobDef.obstruction
#check FrobDef.isolated_or_equal
#check FrobDef.two_pos
#check FrobDef.radical_spec
#check FrobDef.radical_ne
#check FrobDef.square_at
#check FrobDef.tower_width
#check FrobDef.killed_le
#check FrobDef.killed_eq
#check FrobDef.TateRanks.dimension
#check FrobDef.TateRanks.criterion
#check FrobDef.TateRanks.degree_eq
#check FrobDef.Flat.unique
#check FrobDef.off_zero
#check FrobDef.short_autocorrelation
#check FrobDef.rigid
#check FrobDef.BaseField.q_two
#check FrobDef.BaseField.exp_ge
#check FrobDef.BaseField.square_base
#check FrobDef.BaseField.square_threshold
#check FrobDef.BaseField.threshold_le
#check FrobDef.half_price
#check FrobDef.part_cap
#check FrobDef.tiny_totient
#check FrobDef.Isolated.degree_bound
#check FrobDef.angle_degree
#check FrobDef.Isolated.orders
#check FrobDef.marked_fixed_power
#check FrobDef.marked_parity
#check FrobDef.marked_even
#check FrobDef.presented_level
#check FrobDef.index_two
#check FrobDef.index_tower
#check FrobDef.presented_tower
#check FrobDef.tower_pos
#check FrobDef.scalar_iff
#check FrobDef.BaseField.local_half
#check FrobDef.BaseField.forced_even
#check FrobDef.corr_vanish
#check FrobDef.rigid_support
#check FrobDef.sharp_autocorrelation
#check FrobDef.Singer.linear_condition
#check FrobDef.Singer.nonzero_slope
#check FrobDef.Singer.on_circle
#check FrobDef.Singer.line_frobenius
#check FrobDef.Isolated.labels
#check FrobDef.from_labels
#check FrobDef.Isolated.formula
#check FrobDef.discrepancy
#check FrobDef.Exception.divisor
#check FrobDef.quotient_list
#check FrobDef.pure_coincidence
#check FrobDef.Place.level_test
#check FrobDef.Place.radical_test
#check FrobDef.BaseField.amount_le
#check FrobDef.BaseField.amount_even
#check FrobDef.BaseField.twice_price
#check FrobDef.BaseField.tight_field
#check FrobDef.BaseField.square_forces_even
#check FrobDef.BaseField.sharp_energy
#check FrobDef.BaseField.sharp_rigid
#check FrobDef.Singer.solution
#check FrobDef.Singer.ratio
#check FrobDef.pair_allowed
#check FrobDef.two_label_product
#check FrobDef.ns_one
#check FrobDef.reciprocal_pair
#check FrobDef.two_step
#check FrobDef.tail_subset
#check FrobDef.nestedTower
#check FrobDef.layer_parity
#check FrobDef.layer_test
#check FrobDef.Singer.reduce_primitive
#check FrobDef.Singer.mod_exp
#check FrobDef.Singer.plus
#check FrobDef.Singer.inject
#check FrobDef.Singer.prim
#check FrobDef.Singer.unique_pair
#check FrobDef.Singer.away
#check FrobDef.Singer.odd_exp
#check FrobDef.Singer.order
#check FrobDef.rigid_mark
#check FrobDef.BaseField.discount_of_simple
#check FrobDef.BaseField.test_price
#check FrobDef.Singer.edge_energy
#check FrobDef.Singer.bit_test
#check FrobDef.Singer.edge_corr
#check FrobDef.Primes.Places.lift_eq
#check FrobDef.Primes.mark_mass
#check FrobDef.Primes.beyond
#check FrobDef.Primes.change_primes
#check FrobDef.odd_side
#check FrobDef.angle_contains
#check FrobDef.pure_contains
#check FrobDef.Singer.corr_zero
#check FrobDef.Singer.corr_total
#check FrobDef.Singer.corr_nonzero
#check FrobDef.Singer.weight
#check FrobDef.Singer.correlations
#check FrobDef.BaseField.matched_move
#check FrobDef.BaseField.covered
#check FrobDef.BaseField.covered_rich
#check FrobDef.BaseField.covered_plain
#check FrobDef.Singer.support
#check FrobDef.Singer.classification
#check FrobDef.Singer.fixed
#check FrobDef.Singer.integral
#check FrobDef.Singer.character_norm
#check FrobDef.Singer.from_perfect
#check FrobDef.Singer.weil
#check FrobDef.Primes.Landau.split
#check FrobDef.Primes.Landau.pnt
#check FrobDef.Primes.Landau.congruence
#check FrobDef.Primes.bracket
#check FrobDef.Primes.Density.diff
#check FrobDef.Primes.rate_le
#check FrobDef.Primes.rate_nn
#check FrobDef.Singer.hits_count
#check FrobDef.Singer.at_sum
#check FrobDef.Singer.at_area
#check FrobDef.Singer.at_all
#check FrobDef.Singer.at_product
#check FrobDef.Singer.area_mul_all
#check FrobDef.Singer.plane_identity
#check FrobDef.BaseField.Large.parts
#check FrobDef.BaseField.initial_large
#check FrobDef.BaseField.Target.support
#check FrobDef.BaseField.large_row
#check FrobDef.BaseField.spectrum_sum
#check FrobDef.BaseField.large_bound
#check FrobDef.squarefree_part
#check FrobDef.BaseField.label_bound
#check FrobDef.BaseField.dimension_lower
#check FrobDef.Primes.complement_zero
#check FrobDef.Primes.rest_step
#check FrobDef.Primes.rest_zero
#check FrobDef.Singer.ring_char
#check FrobDef.Singer.next_area
#check FrobDef.Singer.absorbs
#check FrobDef.Singer.plane_mod
#check FrobDef.BaseField.demand_le
#check FrobDef.BaseField.finite_test
#check FrobDef.BaseField.sub_matches
#check FrobDef.BaseField.conjugate_matches
#check FrobDef.BaseField.Motion.visible
#check FrobDef.Primes.Landau.tower
#check FrobDef.Primes.Landau.stratum
#check FrobDef.Primes.Landau.truncation
#check FrobDef.Primes.Landau.odd_tail
#check FrobDef.Primes.Landau.even_order
#check FrobDef.Primes.Landau.natural
#check FrobDef.Primes.Landau.even_natural
#check FrobDef.Singer.cover
#check FrobDef.Singer.all_positive
#check FrobDef.Singer.exists_dense
#check FrobDef.Singer.dense_cover
#check FrobDef.Geometry.RankData.ends
#check FrobDef.Geometry.RankData.ns
#check FrobDef.Geometry.common_eq
#check FrobDef.Geometry.all_definitions
#check FrobDef.Geometry.dimension_one
#check FrobDef.Geometry.supersingular_equal
#check FrobDef.Geometry.lower
#check FrobDef.BaseField.motion_of_power
#check FrobDef.BaseField.external_or_internal
#check FrobDef.BaseField.motion_eligible
#check FrobDef.Singer.independent
#check FrobDef.Singer.hall
#check FrobDef.Singer.shift_center
#check FrobDef.Primes.log_scale
#check FrobDef.Primes.Density.scale
#check FrobDef.Primes.slack_eq
#check FrobDef.Primes.mesh_range
#check FrobDef.Primes.mesh_sum
#check FrobDef.Singer.planar_perfect
#check FrobDef.Singer.value_eq
#check FrobDef.Singer.value_weil
#check FrobDef.Singer.value_fixed
#check FrobDef.Singer.value_move
#check FrobDef.Primes.visits
#check FrobDef.Primes.grid_sum
#check FrobDef.Primes.grid_error
#check FrobDef.BaseField.scale_ne
#check FrobDef.BaseField.scale_fixed
#check FrobDef.BaseField.scale_sq
#check FrobDef.BaseField.scale_angle
#check FrobDef.BaseField.scale_weil
#check FrobDef.BaseField.scale_field
#check FrobDef.BaseField.scale_mark
#check FrobDef.BaseField.scale_orbit
#check FrobDef.BaseField.scale_price
#check FrobDef.BaseField.reduce_demand
#check FrobDef.BaseField.degree_min
#check FrobDef.BaseField.admissible_rich
#check FrobDef.BaseField.shared_funds
#check FrobDef.BaseField.split_demand
#check FrobDef.BaseField.one_side
#check FrobDef.BaseField.adjusted_row
#check FrobDef.BaseField.demand_even
#check FrobDef.BaseField.adjusted_lower
#check FrobDef.Singer.image_mem_iff
#check FrobDef.Singer.image_planar
#check FrobDef.Singer.translate_planar
#check FrobDef.Singer.translate_center
#check FrobDef.Singer.dilate_planar
#check FrobDef.Singer.dilate_center
#check FrobDef.Singer.unique_translation
#check FrobDef.Geometry.minimal_index
#check FrobDef.Geometry.simple_one
#check FrobDef.Geometry.product_scaled
#check FrobDef.Geometry.ratio_scaled
#check FrobDef.Primes.succ_limit
#check FrobDef.Primes.Density.grid_limit
#check FrobDef.Primes.Density.slack_limit
#check FrobDef.Primes.Density.face_limit
#check FrobDef.Geometry.marked_fit
#check FrobDef.Geometry.discounted
#check FrobDef.Singer.vanishing_sum
#check FrobDef.Singer.sum_indicator
#check FrobDef.Singer.signed_distinct
#check FrobDef.Singer.values_injective
#check FrobDef.Primes.prime_log_nn
#check FrobDef.Primes.theta_hi
#check FrobDef.Primes.theta_lo
#check FrobDef.Primes.low_le
#check FrobDef.Primes.Density.theta_limit
#check FrobDef.Extremal.cap_pos
#check FrobDef.Extremal.part_pos
#check FrobDef.Extremal.part_ge
#check FrobDef.Extremal.parts_le
#check FrobDef.Extremal.indiv
#check FrobDef.Extremal.bounded
#check FrobDef.Extremal.sum_prime_le
#check FrobDef.Geometry.elliptic_trace
#check FrobDef.Geometry.trace_one_ok
#check FrobDef.Geometry.ordinary_pair
#check FrobDef.Geometry.ordinary_seed
#check FrobDef.Extremal.cube_eq
#check FrobDef.Extremal.cube_one
#check FrobDef.Extremal.simple_sub
#check FrobDef.Extremal.other_sub
#check FrobDef.Extremal.other_square
#check FrobDef.Extremal.few_above
#check FrobDef.Extremal.few_other
#check FrobDef.none_marked
#check FrobDef.trivial_order
#check FrobDef.mixed_order
#check FrobDef.joint_ns
#check FrobDef.joint_end
#check FrobDef.Geometry.power_match
#check FrobDef.Geometry.contribution_count
#check FrobDef.Geometry.nested
#check FrobDef.Geometry.Layer.present
#check FrobDef.Geometry.Layer.left
#check FrobDef.Extremal.sum_log_parts
#check FrobDef.Extremal.cap_one
#check FrobDef.Extremal.loss_bound
#check FrobDef.Extremal.log_truncation
#check FrobDef.Geometry.OverSeed.raise
#check FrobDef.Geometry.OverSeed.bound
#check FrobDef.Geometry.OverSeed.join
#check FrobDef.Geometry.twist_contribution
#check FrobDef.Geometry.Layer.twists
#check FrobDef.Geometry.Layer.delivers
#check FrobDef.Extremal.full_real
#check FrobDef.Extremal.half_real
#check FrobDef.Extremal.eligible_ok
#check FrobDef.Extremal.Constraints.bdd
#check FrobDef.Extremal.Constraints.maximal
#check FrobDef.Geometry.seed_diagonal
#check FrobDef.Geometry.scalar_seed
#check FrobDef.Extremal.unit_bound
#check FrobDef.Extremal.slack_majorant
#check FrobDef.Extremal.group_bound
#check FrobDef.Extremal.cardinal_bound
#check FrobDef.Geometry.imaginary_seed
#check FrobDef.Geometry.simple_seed
#check FrobDef.Geometry.choose_seed
#check FrobDef.Geometry.match_transfer
#check FrobDef.Geometry.full_price
#check FrobDef.Extremal.support_logs
#check FrobDef.Extremal.Constraints.majorizes
#check FrobDef.ns_increases
#check FrobDef.Geometry.match_union
#check FrobDef.Geometry.merge
#check FrobDef.Geometry.vacant
#check FrobDef.Geometry.assemble
#check FrobDef.Extremal.selection_ok
#check FrobDef.Extremal.no_overlap
#check FrobDef.Extremal.selection_pay
#check FrobDef.Extremal.selection_value
#check FrobDef.Extremal.Constraints.minorizes
#check FrobDef.Extremal.cast_top
#check FrobDef.Extremal.log_top
#check FrobDef.Extremal.scale_top
#check FrobDef.Extremal.cut_top
#check FrobDef.Extremal.cast_one
#check FrobDef.Extremal.log_nat
#check FrobDef.Extremal.scale_pos
#check FrobDef.Extremal.scale_sq
#check FrobDef.Extremal.log_over_self
#check FrobDef.Extremal.log_scale_half
#check FrobDef.Extremal.log_cut
#check FrobDef.Extremal.integer_shift
#check FrobDef.Geometry.one_power
#check FrobDef.Geometry.attained
#check FrobDef.Geometry.dimension_two
#check FrobDef.Geometry.dimension_pos
#check FrobDef.Geometry.inverse_minimum
#check FrobDef.Separated.no_cross
#check FrobDef.Separated.no_product
#check FrobDef.Separated.ends
#check FrobDef.Separated.classes
#check FrobDef.away_from_six
#check FrobDef.Geometry.realize_test
#check FrobDef.Geometry.single_choice
#check FrobDef.Geometry.end_between
#check FrobDef.Geometry.ns_between
#check FrobDef.Geometry.common_between
#check FrobDef.Geometry.from_units
#check FrobDef.Geometry.pad
#check FrobDef.Extremal.loss_bigO
#check FrobDef.Extremal.loss_limit
#check FrobDef.Extremal.linear_limit
#check FrobDef.Geometry.choice_sum
#check FrobDef.Geometry.adjusted_two
#check FrobDef.Geometry.adjusted_upper
#check FrobDef.Geometry.all_squarefree
#check FrobDef.Geometry.odd_support
#check FrobDef.Geometry.pure_even
#check FrobDef.Geometry.forced_value
#check FrobDef.Geometry.exact_pair
#check FrobDef.Geometry.forced_both
#check FrobDef.Geometry.pad_example
#check FrobDef.Geometry.example_lift
#check FrobDef.Geometry.example_one
#check FrobDef.integral_conjugate
#check FrobDef.same_power_mod
#check FrobDef.opposite_dvd
#check FrobDef.not_opposite
#check FrobDef.Extremal.tagged
#check FrobDef.Extremal.scaled_logs
#check FrobDef.Extremal.scaled_slack
#check FrobDef.Extremal.scaled_face
#check FrobDef.Extremal.scaled_linear
#check FrobDef.eval_invariant
#check FrobDef.iterate_divisible
#check FrobDef.integral_step
#check FrobDef.inv_order
#check FrobDef.move_order
#check FrobDef.join_order
#check FrobDef.power_eq_of_order
#check FrobDef.conjugate_period
#check FrobDef.internal_period
#check FrobDef.angle_relation
#check FrobDef.third_root
#check FrobDef.fourth_root
#check FrobDef.sixth_root
#check FrobDef.trace_order
#check FrobDef.BaseField.eligible_discount
#check FrobDef.BaseField.test_iff
#check FrobDef.Extremal.twice_cut
#check FrobDef.Extremal.Densities.budget_limit
#check FrobDef.Extremal.Densities.minor_limit
#check FrobDef.Extremal.Densities.offset_limit
#check FrobDef.Extremal.Densities.major_limit
#check FrobDef.Geometry.ends_of_pair
#check FrobDef.Geometry.from_trace
#check FrobDef.Geometry.choices
#check FrobDef.Extremal.inside
#check FrobDef.Extremal.optimum_value
#check FrobDef.Extremal.Constraints.normalized
#check FrobDef.Extremal.Constraints.sharp
#check FrobDef.BaseField.residue_test
#check FrobDef.BaseField.nonsquare_two
#check FrobDef.BaseField.five_test
#check FrobDef.BaseField.only_seven
#check FrobDef.neg_in
#check FrobDef.neg_out
#check FrobDef.neg_fixes
#check FrobDef.BaseField.val_neg
#check FrobDef.BaseField.IndexOK.neg
#check FrobDef.BaseField.Test.neg
#check FrobDef.Isolated.trace_square
#check FrobDef.Isolated.test_square
#check FrobDef.square_third
#check FrobDef.square_fourth
#check FrobDef.square_sixth
#check FrobDef.seven_quadratic
#check FrobDef.seven_pair
#check FrobDef.seven_fixed
#check FrobDef.seven_move
#check FrobDef.twist_weil
#check FrobDef.Extremal.radical_exact
#check FrobDef.Extremal.radical_sf
#check FrobDef.Extremal.radical_big
#check FrobDef.Extremal.radical_funds
#check FrobDef.Extremal.radical_coprime
#check FrobDef.Extremal.zero_density
#check FrobDef.old_power
#check FrobDef.orient
#check FrobDef.from_match
#check FrobDef.orient_test
#check FrobDef.BaseField.square_valuation
#check FrobDef.BaseField.prime_power_parity
#check FrobDef.BaseField.trace_prime
#check FrobDef.BaseField.trace_square_exists
#check FrobDef.BaseField.val_sub
#check FrobDef.BaseField.lower_value
#check FrobDef.BaseField.integral_value
#check FrobDef.Geometry.ordinary_conjugate
#check FrobDef.Geometry.ordinary_index
#check FrobDef.Oriented.move
#check FrobDef.combine_orders
#check FrobDef.oriented_block
#check FrobDef.over_existing
#check FrobDef.Extremal.polynomial_costs
#check FrobDef.Extremal.polynomial_max
#check FrobDef.Extremal.polynomial_limit
#check FrobDef.BaseField.split_power
#check FrobDef.BaseField.split_angle
#check FrobDef.BaseField.nonsplit_angle
#check FrobDef.Geometry.safe_cutoff
#check FrobDef.Geometry.price_eq
#check FrobDef.Geometry.above_cost
#check FrobDef.Geometry.broad_cost
#check FrobDef.Geometry.above_powers
#check FrobDef.Geometry.factor_one
#check FrobDef.Geometry.oriented_choice
#check FrobDef.Geometry.preserve
#check FrobDef.Geometry.seven_covers
#check FrobDef.Geometry.seven_degree
#check FrobDef.Geometry.seven_seed
#check FrobDef.Geometry.make_seven
#check FrobDef.Singer.power_letter
#check FrobDef.Singer.multiplier
#check FrobDef.Singer.shifted_root
#check FrobDef.BaseField.trace_period_pos
#check FrobDef.Isolated.trace_period
#check FrobDef.Geometry.ordinary_equal
#check FrobDef.Geometry.cost_seven
#check FrobDef.Geometry.seven_boundary
#check FrobDef.Geometry.seven_lower
#check FrobDef.Geometry.trace_witness
#check FrobDef.Geometry.elliptic_marked
#check FrobDef.Geometry.delta_nn
#check FrobDef.Geometry.discount_density
#check FrobDef.Geometry.geometric_costs
#check FrobDef.Geometry.fixed_field
#check FrobDef.Geometry.odd_radical
#check FrobDef.Geometry.signed_assembly
#check FrobDef.Singer.full_conjugate
#check FrobDef.Singer.singer_index
#check FrobDef.Singer.prime_base_ordinary
#check FrobDef.Isolated.low_dimension
#check FrobDef.Isolated.ratio_dvd
#check FrobDef.Geometry.signed_goal
#check FrobDef.Geometry.exact_squarefree
#check FrobDef.BaseField.TracePeriod.divisors
#check FrobDef.BaseField.quotient_necessary
#check FrobDef.Geometry.Restricted.occurs
#check FrobDef.Geometry.Restricted.lower
#check FrobDef.Geometry.ordinary_periods
#check FrobDef.Geometry.field_two_test
#check FrobDef.Geometry.field_two_cost
#check FrobDef.Geometry.mixed_periods
#check FrobDef.Geometry.Example.quotient
#check FrobDef.Geometry.fixed_table
#check FrobDef.Singer.boundary_test
#check FrobDef.Singer.boundary_cost
#check FrobDef.Singer.exact_boundary
#check FrobDef.Singer.exact_orbit
#check FrobDef.Singer.boundary_inverse
#check FrobDef.Singer.ratio_action
#check FrobDef.Singer.necessary
#check FrobDef.Singer.enough
#check FrobDef.Singer.parameter_test
#check FrobDef.Singer.characterization
#check FrobDef.Singer.minimizers
#check FrobDef.Singer.labels_unique
#check FrobDef.Singer.signed_move
#check FrobDef.Singer.signed_block
#check FrobDef.Singer.unit_action
#check FrobDef.Singer.parameter_injective
#check FrobDef.Singer.normal_form
#check FrobDef.Singer.point_off
#check FrobDef.Singer.label_exists
#check FrobDef.Singer.parametrization
#check FrobDef.Singer.exact_count
#check FrobDef.Singer.positive_count
#check FrobDef.rational_cost
#check FrobDef.number_field
#check FrobDef.inverse
#check FrobDef.six_box_inverse
#check FrobDef.supersingular_inverse
#check FrobDef.nonsquare_forces_two
#check FrobDef.squarefree_inverse
#check FrobDef.fixed_field_limits
#check FrobDef.density
#check FrobDef.comparison
#check FrobDef.fixed_quotients
#check FrobDef.all_quotients
#check FrobDef.prime_boundary

#print axioms FrobDef.mem_fixes
#print axioms FrobDef.intQ
#print axioms FrobDef.orbit_full
#print axioms FrobDef.deg_eq
#print axioms FrobDef.width_eq
#print axioms FrobDef.width_top
#print axioms FrobDef.degree_pos
#print axioms FrobDef.orbit_sub
#print axioms FrobDef.orbit_finite
#print axioms FrobDef.mem_block
#print axioms FrobDef.mem_self
#print axioms FrobDef.card_block
#print axioms FrobDef.width_pos
#print axioms FrobDef.block_eq
#print axioms FrobDef.width_mul
#print axioms FrobDef.degree_le
#print axioms FrobDef.width_dvd
#print axioms FrobDef.width_of_primitive
#print axioms FrobDef.Primes.in_box
#print axioms FrobDef.Primes.in_all
#print axioms FrobDef.Primes.total_as_count
#print axioms FrobDef.Primes.count_mono
#print axioms FrobDef.Primes.count_nonneg
#print axioms FrobDef.Primes.log_ratio_pos
#print axioms FrobDef.Primes.count_sub
#print axioms FrobDef.Primes.rate_sub
#print axioms FrobDef.Rectification.arc_sole
#print axioms FrobDef.Rectification.some_sum
#print axioms FrobDef.Rectification.unimodular
#print axioms FrobDef.primitive
#print axioms FrobDef.reduce_root
#print axioms FrobDef.mem_level
#print axioms FrobDef.pow_supplies
#print axioms FrobDef.level_anti
#print axioms FrobDef.level_eq
#print axioms FrobDef.level_index
#print axioms FrobDef.pow_unique
#print axioms FrobDef.level_mul
#print axioms FrobDef.commutes_at
#print axioms FrobDef.full_top
#print axioms FrobDef.Full.of_dvd
#print axioms FrobDef.Full.price
#print axioms FrobDef.level_product
#print axioms FrobDef.joint_independent
#print axioms FrobDef.conductor
#print axioms FrobDef.finite_pos
#print axioms FrobDef.finite_eq
#print axioms FrobDef.finite_dvd
#print axioms FrobDef.finite_primitive
#print axioms FrobDef.period_pos
#print axioms FrobDef.ratio_dvd
#print axioms FrobDef.period_dvd
#print axioms FrobDef.period_mono
#print axioms FrobDef.prime_power_lcm
#print axioms FrobDef.prime_power_entry
#print axioms FrobDef.locate
#print axioms FrobDef.Primes.sqrt_top
#print axioms FrobDef.Primes.log_over_root
#print axioms FrobDef.Primes.shallow_bound
#print axioms FrobDef.Primes.transfer
#print axioms FrobDef.Rectification.reduce_rows
#print axioms FrobDef.Rectification.det_rows
#print axioms FrobDef.Rectification.det_pairs
#print axioms FrobDef.Rectification.inject_columns
#print axioms FrobDef.Rectification.minor_bound
#print axioms FrobDef.Rectification.choose_minor
#print axioms FrobDef.Rectification.minor_proper
#print axioms FrobDef.Primes.sub
#print axioms FrobDef.primes_of
#print axioms FrobDef.col_pow
#print axioms FrobDef.col_one
#print axioms FrobDef.col_self
#print axioms FrobDef.column.pos
#print axioms FrobDef.column.coprime
#print axioms FrobDef.coprime_complement
#print axioms FrobDef.prod_columns
#print axioms FrobDef.totient_columns
#print axioms FrobDef.enriched_columns
#print axioms FrobDef.step_ne
#print axioms FrobDef.step_pow
#print axioms FrobDef.step_self
#print axioms FrobDef.fixes_pow
#print axioms FrobDef.translation_size
#print axioms FrobDef.translation_exponent
#print axioms FrobDef.width_tower
#print axioms FrobDef.width_pow
#print axioms FrobDef.shift_exponent
#print axioms FrobDef.spin_apply
#print axioms FrobDef.spin_inj
#print axioms FrobDef.multiplier_ker
#print axioms FrobDef.multiplier_card
#print axioms FrobDef.splitting
#print axioms FrobDef.spin_bound
#print axioms FrobDef.orbit_image
#print axioms FrobDef.Rectification.prepend_zero
#print axioms FrobDef.Rectification.prepend_succ
#print axioms FrobDef.Rectification.expand
#print axioms FrobDef.Rectification.MaxMinor.relation
#print axioms FrobDef.Rectification.MaxMinor.complete
#print axioms FrobDef.Rectification.pivot_vec
#print axioms FrobDef.Rectification.MaxMinor.lift
#print axioms FrobDef.fixes_over
#print axioms FrobDef.budget_pos
#print axioms FrobDef.budget_bound
#print axioms FrobDef.budget_step
#print axioms FrobDef.step_torsion
#print axioms FrobDef.shift_of_right
#print axioms FrobDef.equal_shift
#print axioms FrobDef.cross_apply
#print axioms FrobDef.cross_level
#print axioms FrobDef.correction_symm
#print axioms FrobDef.correction_torsion
#print axioms FrobDef.unrestricted
#print axioms FrobDef.Rectification.system_minor
#print axioms FrobDef.Rectification.system_apply
#print axioms FrobDef.Rectification.system_ones
#print axioms FrobDef.Rectification.system_residues
#print axioms FrobDef.Rectification.system_unit
#print axioms FrobDef.comparable_pp
#print axioms FrobDef.pp_le_dvd
#print axioms FrobDef.pp_dvd
#print axioms FrobDef.pp_strip
#print axioms FrobDef.two_strip
#print axioms FrobDef.cyclic_nested
#print axioms FrobDef.within_cyclic
#print axioms FrobDef.Rectification.rectify
#print axioms FrobDef.Rectification.unique_difference
#print axioms FrobDef.motion
#print axioms FrobDef.free_unit
#print axioms FrobDef.free_face
#print axioms FrobDef.forced_full
#print axioms FrobDef.all_multipliers
#print axioms FrobDef.root_mod
#print axioms FrobDef.move_generator
#print axioms FrobDef.unit_card
#print axioms FrobDef.dyadic_cyclic
#print axioms FrobDef.card_mono
#print axioms FrobDef.cyclic_cap
#print axioms FrobDef.index_pair
#print axioms FrobDef.face_bound
#print axioms FrobDef.enriched_two
#print axioms FrobDef.relative_price
#print axioms FrobDef.bill_dvd
#print axioms FrobDef.split_bill
#print axioms FrobDef.Witness.dividend
#print axioms FrobDef.Witness.crossing
#print axioms FrobDef.Witness.cap
#print axioms FrobDef.Witness.small_of_cyclic
#print axioms FrobDef.Witness.cap_unequal
#print axioms FrobDef.Witness.other_right
#print axioms FrobDef.Witness.other_left
#print axioms FrobDef.Witness.neither
#print axioms FrobDef.Witness.dyadic
#print axioms FrobDef.pay
#print axioms FrobDef.pay_more
#print axioms FrobDef.Witness.paid
#print axioms FrobDef.Witness.single
#print axioms FrobDef.Witness.extra
#print axioms FrobDef.Witness.escape
#print axioms FrobDef.Witness.place
#print axioms FrobDef.level_order
#print axioms FrobDef.joint_price
#print axioms FrobDef.conjugate_slice
#print axioms FrobDef.suborbit_le
#print axioms FrobDef.block_reverse
#print axioms FrobDef.suborbit_eq
#print axioms FrobDef.enrich_move
#print axioms FrobDef.equal_width
#print axioms FrobDef.point_in
#print axioms FrobDef.rep_mem
#print axioms FrobDef.rep_source
#print axioms FrobDef.rep_sub
#print axioms FrobDef.rep_id
#print axioms FrobDef.rep_disjoint
#print axioms FrobDef.rep_cover
#print axioms FrobDef.split_sum
#print axioms FrobDef.split_card
#print axioms FrobDef.small_sum
#print axioms FrobDef.double_sum
#print axioms FrobDef.simultaneous
#print axioms FrobDef.alone
#print axioms FrobDef.together
#print axioms FrobDef.balance
#print axioms FrobDef.allocation
#print axioms FrobDef.radical_pos
#print axioms FrobDef.frame_pos
#print axioms FrobDef.radical_frame
#print axioms FrobDef.column_frame
#print axioms FrobDef.radical_dvd
#print axioms FrobDef.price_over
#print axioms FrobDef.extract
#print axioms FrobDef.mem_zeros
#print axioms FrobDef.zeros_size
#print axioms FrobDef.zeros_live
#print axioms FrobDef.ne_of_eval
#print axioms FrobDef.clean_iff
#print axioms FrobDef.clean_poly
#print axioms FrobDef.zeros_mul
#print axioms FrobDef.zeros_stable
#print axioms FrobDef.enriched_one
#print axioms FrobDef.admissible_flat
#print axioms FrobDef.Admissible.move
#print axioms FrobDef.admissible_le
#print axioms FrobDef.admissible_earn
#print axioms FrobDef.cost_large
#print axioms FrobDef.cost_funds
#print axioms FrobDef.cost_row
#print axioms FrobDef.cost_halves
#print axioms FrobDef.simultaneous_cost
#print axioms FrobDef.depth_eq
#print axioms FrobDef.part_eq
#print axioms FrobDef.part_dvd
#print axioms FrobDef.part_prod
#print axioms FrobDef.whole_dvd
#print axioms FrobDef.p_part
#print axioms FrobDef.frame_dvd
#print axioms FrobDef.priced_sub
#print axioms FrobDef.priced_gt
#print axioms FrobDef.priced_primes
#print axioms FrobDef.missed
#print axioms FrobDef.has_price
#print axioms FrobDef.cost_bound
#print axioms FrobDef.finite_one
#print axioms FrobDef.period_single
#print axioms FrobDef.period_empty
#print axioms FrobDef.two_card
#print axioms FrobDef.inverse_bound
#print axioms FrobDef.Fixed.div
#print axioms FrobDef.Fixed.pow
#print axioms FrobDef.Fixed.transport
#print axioms FrobDef.Fixed.degree_bound
#print axioms FrobDef.fixed_root
#print axioms FrobDef.Fixed.raise
#print axioms FrobDef.level_lcm
#print axioms FrobDef.even_price_rises
#print axioms FrobDef.no_extra
#print axioms FrobDef.no_extra_period
#print axioms FrobDef.fixed_mem
#print axioms FrobDef.integral_expansion
#print axioms FrobDef.as_sum
#print axioms FrobDef.primitive_mul
#print axioms FrobDef.primitive_minus
#print axioms FrobDef.primitive_four
#print axioms FrobDef.inverse_conj
#print axioms FrobDef.split_ineq
#print axioms FrobDef.same_index
#print axioms FrobDef.stable_block
#print axioms FrobDef.clean_block
#print axioms FrobDef.Stable.union
#print axioms FrobDef.Clean.union
#print axioms FrobDef.block_size
#print axioms FrobDef.piece_single
#print axioms FrobDef.odd_piece
#print axioms FrobDef.sign_piece
#print axioms FrobDef.real_square
#print axioms FrobDef.real_fixed
#print axioms FrobDef.root_two_action
#print axioms FrobDef.dyadic_actors
#print axioms FrobDef.contains_sqrt_two
#print axioms FrobDef.four_excludes
#print axioms FrobDef.fixed_commute
#print axioms FrobDef.no_quartic
#print axioms FrobDef.wave_zero
#print axioms FrobDef.wave_mul
#print axioms FrobDef.wave_add
#print axioms FrobDef.wave_neg
#print axioms FrobDef.wave_ne
#print axioms FrobDef.orthogonality
#print axioms FrobDef.inversion
#print axioms FrobDef.correlation_transform
#print axioms FrobDef.corr_origin
#print axioms FrobDef.flat_from_values
#print axioms FrobDef.pair_right
#print axioms FrobDef.pair_left
#print axioms FrobDef.pair_piece
#print axioms FrobDef.nat_int
#print axioms FrobDef.cast_ne
#print axioms FrobDef.mate_ne
#print axioms FrobDef.mate_mate
#print axioms FrobDef.mate_mul
#print axioms FrobDef.mate_map
#print axioms FrobDef.complex_mate
#print axioms FrobDef.mate_in
#print axioms FrobDef.inv_arch
#print axioms FrobDef.angle_map
#print axioms FrobDef.demand
#print axioms FrobDef.requests_cover
#print axioms FrobDef.piece_limit
#print axioms FrobDef.exact_large
#print axioms FrobDef.exact_set
#print axioms FrobDef.mate_eq
#print axioms FrobDef.angle_one
#print axioms FrobDef.real_iff_mate
#print axioms FrobDef.real_degree
#print axioms FrobDef.conjugates_from_trace
#print axioms FrobDef.nonreal_even
#print axioms FrobDef.large_even
#print axioms FrobDef.prime_nonunit
#print axioms FrobDef.eval_frobenius
#print axioms FrobDef.eval_divisible
#print axioms FrobDef.frobenius_multiple
#print axioms FrobDef.frequency_image
#print axioms FrobDef.complex_frequency
#print axioms FrobDef.remove_common
#print axioms FrobDef.expansion_flat
#print axioms FrobDef.rational_ne
#print axioms FrobDef.rational_size
#print axioms FrobDef.root_orbit
#print axioms FrobDef.roots_rational
#print axioms FrobDef.stable_over_Q
#print axioms FrobDef.rational_lower
#print axioms FrobDef.rational_attainment
#print axioms FrobDef.rational_minimum
#print axioms FrobDef.half_mandatory
#print axioms FrobDef.order_eight
#print axioms FrobDef.zero_shift
#print axioms FrobDef.energy_row
#print axioms FrobDef.parseval_gap
#print axioms FrobDef.ordered_gap
#print axioms FrobDef.light_row
#print axioms FrobDef.mem_occ
#print axioms FrobDef.gap_support
#print axioms FrobDef.finite_inv
#print axioms FrobDef.finite_div
#print axioms FrobDef.Marked.move
#print axioms FrobDef.mate_angle
#print axioms FrobDef.pair_mate
#print axioms FrobDef.pair_self
#print axioms FrobDef.angle_ratio
#print axioms FrobDef.marked_ratio
#print axioms FrobDef.marked_pair
#print axioms FrobDef.marked_transfer
#print axioms FrobDef.Place.red_nat
#print axioms FrobDef.Place.red_one
#print axioms FrobDef.Place.red_mul
#print axioms FrobDef.Place.red_pow
#print axioms FrobDef.Place.residue_one
#print axioms FrobDef.Place.away
#print axioms FrobDef.bucket_gap
#print axioms FrobDef.compress
#print axioms FrobDef.short_inj
#print axioms FrobDef.Narrow.bound
#print axioms FrobDef.Narrow.same
#print axioms FrobDef.field_group
#print axioms FrobDef.enlarge
#print axioms FrobDef.strict_row
#print axioms FrobDef.abs_sum_le_squares
#print axioms FrobDef.support_squares
#print axioms FrobDef.gap_id
#print axioms FrobDef.gap_nonnegative
#print axioms FrobDef.Place.unique_lift
#print axioms FrobDef.Place.on_roots
#print axioms FrobDef.Place.frob_root
#print axioms FrobDef.Place.local_motion
#print axioms FrobDef.order_positive
#print axioms FrobDef.root_congruence
#print axioms FrobDef.local_degree
#print axioms FrobDef.Sound.nz
#print axioms FrobDef.Sound.closed
#print axioms FrobDef.Sound.stable
#print axioms FrobDef.Sound.clean
#print axioms FrobDef.Sound.reciprocal
#print axioms FrobDef.Sound.count_mate
#print axioms FrobDef.repeated
#print axioms FrobDef.volume_le
#print axioms FrobDef.Sound.sum
#print axioms FrobDef.in_end
#print axioms FrobDef.in_ns
#print axioms FrobDef.span_pos
#print axioms FrobDef.span_dvd
#print axioms FrobDef.span_entry
#print axioms FrobDef.no_prime_multiple
#print axioms FrobDef.no_ramification
#print axioms FrobDef.fixed_marked_even
#print axioms FrobDef.IntegralAction.coordinates
#print axioms FrobDef.IntegralAction.suffices_on_generators
#print axioms FrobDef.IntegralAction.trivial_iff
#print axioms FrobDef.IntegralAction.rank_iff
#print axioms FrobDef.IntegralAction.common
#print axioms FrobDef.IntegralAction.degree_spec
#print axioms FrobDef.IntegralAction.degree_min
#print axioms FrobDef.end_dvd
#print axioms FrobDef.end_period
#print axioms FrobDef.ns_dvd
#print axioms FrobDef.ns_value
#print axioms FrobDef.end_value
#print axioms FrobDef.Sound.end_pair
#print axioms FrobDef.Sound.divides
#print axioms FrobDef.Sound.diagonal
#print axioms FrobDef.Sound.all_angles
#print axioms FrobDef.conjugate_maps
#print axioms FrobDef.torsion_transport
#print axioms FrobDef.torsion_independent
#print axioms FrobDef.saturation_sub
#print axioms FrobDef.saturation_stable
#print axioms FrobDef.saturation_clean
#print axioms FrobDef.saturation_bound
#print axioms FrobDef.safe_envelope
#print axioms FrobDef.free_squarefree
#print axioms FrobDef.Narrow.injective
#print axioms FrobDef.Narrow.hole
#print axioms FrobDef.Narrow.extreme
#print axioms FrobDef.residue_iff
#print axioms FrobDef.lower_order
#print axioms FrobDef.upper_order
#print axioms FrobDef.parity_lift
#print axioms FrobDef.width_upper
#print axioms FrobDef.fixed_gcd
#print axioms FrobDef.width_lower
#print axioms FrobDef.no_square
#print axioms FrobDef.quadratic_gap
#print axioms FrobDef.square_gap
#print axioms FrobDef.BaseField.hq
#print axioms FrobDef.BaseField.nonzero
#print axioms FrobDef.BaseField.exponent
#print axioms FrobDef.BaseField.val_one
#print axioms FrobDef.BaseField.val_pow
#print axioms FrobDef.BaseField.val_q
#print axioms FrobDef.BaseField.val_torsion
#print axioms FrobDef.BaseField.half_slope
#print axioms FrobDef.BaseField.no_ordinary
#print axioms FrobDef.via_third
#print axioms FrobDef.obstruction
#print axioms FrobDef.isolated_or_equal
#print axioms FrobDef.two_pos
#print axioms FrobDef.radical_spec
#print axioms FrobDef.radical_ne
#print axioms FrobDef.square_at
#print axioms FrobDef.tower_width
#print axioms FrobDef.killed_le
#print axioms FrobDef.killed_eq
#print axioms FrobDef.TateRanks.dimension
#print axioms FrobDef.TateRanks.criterion
#print axioms FrobDef.TateRanks.degree_eq
#print axioms FrobDef.Flat.unique
#print axioms FrobDef.off_zero
#print axioms FrobDef.short_autocorrelation
#print axioms FrobDef.rigid
#print axioms FrobDef.BaseField.q_two
#print axioms FrobDef.BaseField.exp_ge
#print axioms FrobDef.BaseField.square_base
#print axioms FrobDef.BaseField.square_threshold
#print axioms FrobDef.BaseField.threshold_le
#print axioms FrobDef.half_price
#print axioms FrobDef.part_cap
#print axioms FrobDef.tiny_totient
#print axioms FrobDef.Isolated.degree_bound
#print axioms FrobDef.angle_degree
#print axioms FrobDef.Isolated.orders
#print axioms FrobDef.marked_fixed_power
#print axioms FrobDef.marked_parity
#print axioms FrobDef.marked_even
#print axioms FrobDef.presented_level
#print axioms FrobDef.index_two
#print axioms FrobDef.index_tower
#print axioms FrobDef.presented_tower
#print axioms FrobDef.tower_pos
#print axioms FrobDef.scalar_iff
#print axioms FrobDef.BaseField.local_half
#print axioms FrobDef.BaseField.forced_even
#print axioms FrobDef.corr_vanish
#print axioms FrobDef.rigid_support
#print axioms FrobDef.sharp_autocorrelation
#print axioms FrobDef.Singer.linear_condition
#print axioms FrobDef.Singer.nonzero_slope
#print axioms FrobDef.Singer.on_circle
#print axioms FrobDef.Singer.line_frobenius
#print axioms FrobDef.Isolated.labels
#print axioms FrobDef.from_labels
#print axioms FrobDef.Isolated.formula
#print axioms FrobDef.discrepancy
#print axioms FrobDef.Exception.divisor
#print axioms FrobDef.quotient_list
#print axioms FrobDef.pure_coincidence
#print axioms FrobDef.Place.level_test
#print axioms FrobDef.Place.radical_test
#print axioms FrobDef.BaseField.amount_le
#print axioms FrobDef.BaseField.amount_even
#print axioms FrobDef.BaseField.twice_price
#print axioms FrobDef.BaseField.tight_field
#print axioms FrobDef.BaseField.square_forces_even
#print axioms FrobDef.BaseField.sharp_energy
#print axioms FrobDef.BaseField.sharp_rigid
#print axioms FrobDef.Singer.solution
#print axioms FrobDef.Singer.ratio
#print axioms FrobDef.pair_allowed
#print axioms FrobDef.two_label_product
#print axioms FrobDef.ns_one
#print axioms FrobDef.reciprocal_pair
#print axioms FrobDef.two_step
#print axioms FrobDef.tail_subset
#print axioms FrobDef.nestedTower
#print axioms FrobDef.layer_parity
#print axioms FrobDef.layer_test
#print axioms FrobDef.Singer.reduce_primitive
#print axioms FrobDef.Singer.mod_exp
#print axioms FrobDef.Singer.plus
#print axioms FrobDef.Singer.inject
#print axioms FrobDef.Singer.prim
#print axioms FrobDef.Singer.unique_pair
#print axioms FrobDef.Singer.away
#print axioms FrobDef.Singer.odd_exp
#print axioms FrobDef.Singer.order
#print axioms FrobDef.rigid_mark
#print axioms FrobDef.BaseField.discount_of_simple
#print axioms FrobDef.BaseField.test_price
#print axioms FrobDef.Singer.edge_energy
#print axioms FrobDef.Singer.bit_test
#print axioms FrobDef.Singer.edge_corr
#print axioms FrobDef.Primes.Places.lift_eq
#print axioms FrobDef.Primes.mark_mass
#print axioms FrobDef.Primes.beyond
#print axioms FrobDef.Primes.change_primes
#print axioms FrobDef.odd_side
#print axioms FrobDef.angle_contains
#print axioms FrobDef.pure_contains
#print axioms FrobDef.Singer.corr_zero
#print axioms FrobDef.Singer.corr_total
#print axioms FrobDef.Singer.corr_nonzero
#print axioms FrobDef.Singer.weight
#print axioms FrobDef.Singer.correlations
#print axioms FrobDef.BaseField.matched_move
#print axioms FrobDef.BaseField.covered
#print axioms FrobDef.BaseField.covered_rich
#print axioms FrobDef.BaseField.covered_plain
#print axioms FrobDef.Singer.support
#print axioms FrobDef.Singer.classification
#print axioms FrobDef.Singer.fixed
#print axioms FrobDef.Singer.integral
#print axioms FrobDef.Singer.character_norm
#print axioms FrobDef.Singer.from_perfect
#print axioms FrobDef.Singer.weil
#print axioms FrobDef.Primes.Landau.split
#print axioms FrobDef.Primes.Landau.pnt
#print axioms FrobDef.Primes.Landau.congruence
#print axioms FrobDef.Primes.bracket
#print axioms FrobDef.Primes.Density.diff
#print axioms FrobDef.Primes.rate_le
#print axioms FrobDef.Primes.rate_nn
#print axioms FrobDef.Singer.hits_count
#print axioms FrobDef.Singer.at_sum
#print axioms FrobDef.Singer.at_area
#print axioms FrobDef.Singer.at_all
#print axioms FrobDef.Singer.at_product
#print axioms FrobDef.Singer.area_mul_all
#print axioms FrobDef.Singer.plane_identity
#print axioms FrobDef.BaseField.Large.parts
#print axioms FrobDef.BaseField.initial_large
#print axioms FrobDef.BaseField.Target.support
#print axioms FrobDef.BaseField.large_row
#print axioms FrobDef.BaseField.spectrum_sum
#print axioms FrobDef.BaseField.large_bound
#print axioms FrobDef.squarefree_part
#print axioms FrobDef.BaseField.label_bound
#print axioms FrobDef.BaseField.dimension_lower
#print axioms FrobDef.Primes.complement_zero
#print axioms FrobDef.Primes.rest_step
#print axioms FrobDef.Primes.rest_zero
#print axioms FrobDef.Singer.ring_char
#print axioms FrobDef.Singer.next_area
#print axioms FrobDef.Singer.absorbs
#print axioms FrobDef.Singer.plane_mod
#print axioms FrobDef.BaseField.demand_le
#print axioms FrobDef.BaseField.finite_test
#print axioms FrobDef.BaseField.sub_matches
#print axioms FrobDef.BaseField.conjugate_matches
#print axioms FrobDef.BaseField.Motion.visible
#print axioms FrobDef.Primes.Landau.tower
#print axioms FrobDef.Primes.Landau.stratum
#print axioms FrobDef.Primes.Landau.truncation
#print axioms FrobDef.Primes.Landau.odd_tail
#print axioms FrobDef.Primes.Landau.even_order
#print axioms FrobDef.Primes.Landau.natural
#print axioms FrobDef.Primes.Landau.even_natural
#print axioms FrobDef.Singer.cover
#print axioms FrobDef.Singer.all_positive
#print axioms FrobDef.Singer.exists_dense
#print axioms FrobDef.Singer.dense_cover
#print axioms FrobDef.Geometry.RankData.ends
#print axioms FrobDef.Geometry.RankData.ns
#print axioms FrobDef.Geometry.common_eq
#print axioms FrobDef.Geometry.all_definitions
#print axioms FrobDef.Geometry.dimension_one
#print axioms FrobDef.Geometry.supersingular_equal
#print axioms FrobDef.Geometry.lower
#print axioms FrobDef.BaseField.motion_of_power
#print axioms FrobDef.BaseField.external_or_internal
#print axioms FrobDef.BaseField.motion_eligible
#print axioms FrobDef.Singer.independent
#print axioms FrobDef.Singer.hall
#print axioms FrobDef.Singer.shift_center
#print axioms FrobDef.Primes.log_scale
#print axioms FrobDef.Primes.Density.scale
#print axioms FrobDef.Primes.slack_eq
#print axioms FrobDef.Primes.mesh_range
#print axioms FrobDef.Primes.mesh_sum
#print axioms FrobDef.Singer.planar_perfect
#print axioms FrobDef.Singer.value_eq
#print axioms FrobDef.Singer.value_weil
#print axioms FrobDef.Singer.value_fixed
#print axioms FrobDef.Singer.value_move
#print axioms FrobDef.Primes.visits
#print axioms FrobDef.Primes.grid_sum
#print axioms FrobDef.Primes.grid_error
#print axioms FrobDef.BaseField.scale_ne
#print axioms FrobDef.BaseField.scale_fixed
#print axioms FrobDef.BaseField.scale_sq
#print axioms FrobDef.BaseField.scale_angle
#print axioms FrobDef.BaseField.scale_weil
#print axioms FrobDef.BaseField.scale_field
#print axioms FrobDef.BaseField.scale_mark
#print axioms FrobDef.BaseField.scale_orbit
#print axioms FrobDef.BaseField.scale_price
#print axioms FrobDef.BaseField.reduce_demand
#print axioms FrobDef.BaseField.degree_min
#print axioms FrobDef.BaseField.admissible_rich
#print axioms FrobDef.BaseField.shared_funds
#print axioms FrobDef.BaseField.split_demand
#print axioms FrobDef.BaseField.one_side
#print axioms FrobDef.BaseField.adjusted_row
#print axioms FrobDef.BaseField.demand_even
#print axioms FrobDef.BaseField.adjusted_lower
#print axioms FrobDef.Singer.image_mem_iff
#print axioms FrobDef.Singer.image_planar
#print axioms FrobDef.Singer.translate_planar
#print axioms FrobDef.Singer.translate_center
#print axioms FrobDef.Singer.dilate_planar
#print axioms FrobDef.Singer.dilate_center
#print axioms FrobDef.Singer.unique_translation
#print axioms FrobDef.Geometry.minimal_index
#print axioms FrobDef.Geometry.simple_one
#print axioms FrobDef.Geometry.product_scaled
#print axioms FrobDef.Geometry.ratio_scaled
#print axioms FrobDef.Primes.succ_limit
#print axioms FrobDef.Primes.Density.grid_limit
#print axioms FrobDef.Primes.Density.slack_limit
#print axioms FrobDef.Primes.Density.face_limit
#print axioms FrobDef.Geometry.marked_fit
#print axioms FrobDef.Geometry.discounted
#print axioms FrobDef.Singer.vanishing_sum
#print axioms FrobDef.Singer.sum_indicator
#print axioms FrobDef.Singer.signed_distinct
#print axioms FrobDef.Singer.values_injective
#print axioms FrobDef.Primes.prime_log_nn
#print axioms FrobDef.Primes.theta_hi
#print axioms FrobDef.Primes.theta_lo
#print axioms FrobDef.Primes.low_le
#print axioms FrobDef.Primes.Density.theta_limit
#print axioms FrobDef.Extremal.cap_pos
#print axioms FrobDef.Extremal.part_pos
#print axioms FrobDef.Extremal.part_ge
#print axioms FrobDef.Extremal.parts_le
#print axioms FrobDef.Extremal.indiv
#print axioms FrobDef.Extremal.bounded
#print axioms FrobDef.Extremal.sum_prime_le
#print axioms FrobDef.Geometry.elliptic_trace
#print axioms FrobDef.Geometry.trace_one_ok
#print axioms FrobDef.Geometry.ordinary_pair
#print axioms FrobDef.Geometry.ordinary_seed
#print axioms FrobDef.Extremal.cube_eq
#print axioms FrobDef.Extremal.cube_one
#print axioms FrobDef.Extremal.simple_sub
#print axioms FrobDef.Extremal.other_sub
#print axioms FrobDef.Extremal.other_square
#print axioms FrobDef.Extremal.few_above
#print axioms FrobDef.Extremal.few_other
#print axioms FrobDef.none_marked
#print axioms FrobDef.trivial_order
#print axioms FrobDef.mixed_order
#print axioms FrobDef.joint_ns
#print axioms FrobDef.joint_end
#print axioms FrobDef.Geometry.power_match
#print axioms FrobDef.Geometry.contribution_count
#print axioms FrobDef.Geometry.nested
#print axioms FrobDef.Geometry.Layer.present
#print axioms FrobDef.Geometry.Layer.left
#print axioms FrobDef.Extremal.sum_log_parts
#print axioms FrobDef.Extremal.cap_one
#print axioms FrobDef.Extremal.loss_bound
#print axioms FrobDef.Extremal.log_truncation
#print axioms FrobDef.Geometry.OverSeed.raise
#print axioms FrobDef.Geometry.OverSeed.bound
#print axioms FrobDef.Geometry.OverSeed.join
#print axioms FrobDef.Geometry.twist_contribution
#print axioms FrobDef.Geometry.Layer.twists
#print axioms FrobDef.Geometry.Layer.delivers
#print axioms FrobDef.Extremal.full_real
#print axioms FrobDef.Extremal.half_real
#print axioms FrobDef.Extremal.eligible_ok
#print axioms FrobDef.Extremal.Constraints.bdd
#print axioms FrobDef.Extremal.Constraints.maximal
#print axioms FrobDef.Geometry.seed_diagonal
#print axioms FrobDef.Geometry.scalar_seed
#print axioms FrobDef.Extremal.unit_bound
#print axioms FrobDef.Extremal.slack_majorant
#print axioms FrobDef.Extremal.group_bound
#print axioms FrobDef.Extremal.cardinal_bound
#print axioms FrobDef.Geometry.imaginary_seed
#print axioms FrobDef.Geometry.simple_seed
#print axioms FrobDef.Geometry.choose_seed
#print axioms FrobDef.Geometry.match_transfer
#print axioms FrobDef.Geometry.full_price
#print axioms FrobDef.Extremal.support_logs
#print axioms FrobDef.Extremal.Constraints.majorizes
#print axioms FrobDef.ns_increases
#print axioms FrobDef.Geometry.match_union
#print axioms FrobDef.Geometry.merge
#print axioms FrobDef.Geometry.vacant
#print axioms FrobDef.Geometry.assemble
#print axioms FrobDef.Extremal.selection_ok
#print axioms FrobDef.Extremal.no_overlap
#print axioms FrobDef.Extremal.selection_pay
#print axioms FrobDef.Extremal.selection_value
#print axioms FrobDef.Extremal.Constraints.minorizes
#print axioms FrobDef.Extremal.cast_top
#print axioms FrobDef.Extremal.log_top
#print axioms FrobDef.Extremal.scale_top
#print axioms FrobDef.Extremal.cut_top
#print axioms FrobDef.Extremal.cast_one
#print axioms FrobDef.Extremal.log_nat
#print axioms FrobDef.Extremal.scale_pos
#print axioms FrobDef.Extremal.scale_sq
#print axioms FrobDef.Extremal.log_over_self
#print axioms FrobDef.Extremal.log_scale_half
#print axioms FrobDef.Extremal.log_cut
#print axioms FrobDef.Extremal.integer_shift
#print axioms FrobDef.Geometry.one_power
#print axioms FrobDef.Geometry.attained
#print axioms FrobDef.Geometry.dimension_two
#print axioms FrobDef.Geometry.dimension_pos
#print axioms FrobDef.Geometry.inverse_minimum
#print axioms FrobDef.Separated.no_cross
#print axioms FrobDef.Separated.no_product
#print axioms FrobDef.Separated.ends
#print axioms FrobDef.Separated.classes
#print axioms FrobDef.away_from_six
#print axioms FrobDef.Geometry.realize_test
#print axioms FrobDef.Geometry.single_choice
#print axioms FrobDef.Geometry.end_between
#print axioms FrobDef.Geometry.ns_between
#print axioms FrobDef.Geometry.common_between
#print axioms FrobDef.Geometry.from_units
#print axioms FrobDef.Geometry.pad
#print axioms FrobDef.Extremal.loss_bigO
#print axioms FrobDef.Extremal.loss_limit
#print axioms FrobDef.Extremal.linear_limit
#print axioms FrobDef.Geometry.choice_sum
#print axioms FrobDef.Geometry.adjusted_two
#print axioms FrobDef.Geometry.adjusted_upper
#print axioms FrobDef.Geometry.all_squarefree
#print axioms FrobDef.Geometry.odd_support
#print axioms FrobDef.Geometry.pure_even
#print axioms FrobDef.Geometry.forced_value
#print axioms FrobDef.Geometry.exact_pair
#print axioms FrobDef.Geometry.forced_both
#print axioms FrobDef.Geometry.pad_example
#print axioms FrobDef.Geometry.example_lift
#print axioms FrobDef.Geometry.example_one
#print axioms FrobDef.integral_conjugate
#print axioms FrobDef.same_power_mod
#print axioms FrobDef.opposite_dvd
#print axioms FrobDef.not_opposite
#print axioms FrobDef.Extremal.tagged
#print axioms FrobDef.Extremal.scaled_logs
#print axioms FrobDef.Extremal.scaled_slack
#print axioms FrobDef.Extremal.scaled_face
#print axioms FrobDef.Extremal.scaled_linear
#print axioms FrobDef.eval_invariant
#print axioms FrobDef.iterate_divisible
#print axioms FrobDef.integral_step
#print axioms FrobDef.inv_order
#print axioms FrobDef.move_order
#print axioms FrobDef.join_order
#print axioms FrobDef.power_eq_of_order
#print axioms FrobDef.conjugate_period
#print axioms FrobDef.internal_period
#print axioms FrobDef.angle_relation
#print axioms FrobDef.third_root
#print axioms FrobDef.fourth_root
#print axioms FrobDef.sixth_root
#print axioms FrobDef.trace_order
#print axioms FrobDef.BaseField.eligible_discount
#print axioms FrobDef.BaseField.test_iff
#print axioms FrobDef.Extremal.twice_cut
#print axioms FrobDef.Extremal.Densities.budget_limit
#print axioms FrobDef.Extremal.Densities.minor_limit
#print axioms FrobDef.Extremal.Densities.offset_limit
#print axioms FrobDef.Extremal.Densities.major_limit
#print axioms FrobDef.Geometry.ends_of_pair
#print axioms FrobDef.Geometry.from_trace
#print axioms FrobDef.Geometry.choices
#print axioms FrobDef.Extremal.inside
#print axioms FrobDef.Extremal.optimum_value
#print axioms FrobDef.Extremal.Constraints.normalized
#print axioms FrobDef.Extremal.Constraints.sharp
#print axioms FrobDef.BaseField.residue_test
#print axioms FrobDef.BaseField.nonsquare_two
#print axioms FrobDef.BaseField.five_test
#print axioms FrobDef.BaseField.only_seven
#print axioms FrobDef.neg_in
#print axioms FrobDef.neg_out
#print axioms FrobDef.neg_fixes
#print axioms FrobDef.BaseField.val_neg
#print axioms FrobDef.BaseField.IndexOK.neg
#print axioms FrobDef.BaseField.Test.neg
#print axioms FrobDef.Isolated.trace_square
#print axioms FrobDef.Isolated.test_square
#print axioms FrobDef.square_third
#print axioms FrobDef.square_fourth
#print axioms FrobDef.square_sixth
#print axioms FrobDef.seven_quadratic
#print axioms FrobDef.seven_pair
#print axioms FrobDef.seven_fixed
#print axioms FrobDef.seven_move
#print axioms FrobDef.twist_weil
#print axioms FrobDef.Extremal.radical_exact
#print axioms FrobDef.Extremal.radical_sf
#print axioms FrobDef.Extremal.radical_big
#print axioms FrobDef.Extremal.radical_funds
#print axioms FrobDef.Extremal.radical_coprime
#print axioms FrobDef.Extremal.zero_density
#print axioms FrobDef.old_power
#print axioms FrobDef.orient
#print axioms FrobDef.from_match
#print axioms FrobDef.orient_test
#print axioms FrobDef.BaseField.square_valuation
#print axioms FrobDef.BaseField.prime_power_parity
#print axioms FrobDef.BaseField.trace_prime
#print axioms FrobDef.BaseField.trace_square_exists
#print axioms FrobDef.BaseField.val_sub
#print axioms FrobDef.BaseField.lower_value
#print axioms FrobDef.BaseField.integral_value
#print axioms FrobDef.Geometry.ordinary_conjugate
#print axioms FrobDef.Geometry.ordinary_index
#print axioms FrobDef.Oriented.move
#print axioms FrobDef.combine_orders
#print axioms FrobDef.oriented_block
#print axioms FrobDef.over_existing
#print axioms FrobDef.Extremal.polynomial_costs
#print axioms FrobDef.Extremal.polynomial_max
#print axioms FrobDef.Extremal.polynomial_limit
#print axioms FrobDef.BaseField.split_power
#print axioms FrobDef.BaseField.split_angle
#print axioms FrobDef.BaseField.nonsplit_angle
#print axioms FrobDef.Geometry.safe_cutoff
#print axioms FrobDef.Geometry.price_eq
#print axioms FrobDef.Geometry.above_cost
#print axioms FrobDef.Geometry.broad_cost
#print axioms FrobDef.Geometry.above_powers
#print axioms FrobDef.Geometry.factor_one
#print axioms FrobDef.Geometry.oriented_choice
#print axioms FrobDef.Geometry.preserve
#print axioms FrobDef.Geometry.seven_covers
#print axioms FrobDef.Geometry.seven_degree
#print axioms FrobDef.Geometry.seven_seed
#print axioms FrobDef.Geometry.make_seven
#print axioms FrobDef.Singer.power_letter
#print axioms FrobDef.Singer.multiplier
#print axioms FrobDef.Singer.shifted_root
#print axioms FrobDef.BaseField.trace_period_pos
#print axioms FrobDef.Isolated.trace_period
#print axioms FrobDef.Geometry.ordinary_equal
#print axioms FrobDef.Geometry.cost_seven
#print axioms FrobDef.Geometry.seven_boundary
#print axioms FrobDef.Geometry.seven_lower
#print axioms FrobDef.Geometry.trace_witness
#print axioms FrobDef.Geometry.elliptic_marked
#print axioms FrobDef.Geometry.delta_nn
#print axioms FrobDef.Geometry.discount_density
#print axioms FrobDef.Geometry.geometric_costs
#print axioms FrobDef.Geometry.fixed_field
#print axioms FrobDef.Geometry.odd_radical
#print axioms FrobDef.Geometry.signed_assembly
#print axioms FrobDef.Singer.full_conjugate
#print axioms FrobDef.Singer.singer_index
#print axioms FrobDef.Singer.prime_base_ordinary
#print axioms FrobDef.Isolated.low_dimension
#print axioms FrobDef.Isolated.ratio_dvd
#print axioms FrobDef.Geometry.signed_goal
#print axioms FrobDef.Geometry.exact_squarefree
#print axioms FrobDef.BaseField.TracePeriod.divisors
#print axioms FrobDef.BaseField.quotient_necessary
#print axioms FrobDef.Geometry.Restricted.occurs
#print axioms FrobDef.Geometry.Restricted.lower
#print axioms FrobDef.Geometry.ordinary_periods
#print axioms FrobDef.Geometry.field_two_test
#print axioms FrobDef.Geometry.field_two_cost
#print axioms FrobDef.Geometry.mixed_periods
#print axioms FrobDef.Geometry.Example.quotient
#print axioms FrobDef.Geometry.fixed_table
#print axioms FrobDef.Singer.boundary_test
#print axioms FrobDef.Singer.boundary_cost
#print axioms FrobDef.Singer.exact_boundary
#print axioms FrobDef.Singer.exact_orbit
#print axioms FrobDef.Singer.boundary_inverse
#print axioms FrobDef.Singer.ratio_action
#print axioms FrobDef.Singer.necessary
#print axioms FrobDef.Singer.enough
#print axioms FrobDef.Singer.parameter_test
#print axioms FrobDef.Singer.characterization
#print axioms FrobDef.Singer.minimizers
#print axioms FrobDef.Singer.labels_unique
#print axioms FrobDef.Singer.signed_move
#print axioms FrobDef.Singer.signed_block
#print axioms FrobDef.Singer.unit_action
#print axioms FrobDef.Singer.parameter_injective
#print axioms FrobDef.Singer.normal_form
#print axioms FrobDef.Singer.point_off
#print axioms FrobDef.Singer.label_exists
#print axioms FrobDef.Singer.parametrization
#print axioms FrobDef.Singer.exact_count
#print axioms FrobDef.Singer.positive_count
#print axioms FrobDef.rational_cost
#print axioms FrobDef.number_field
#print axioms FrobDef.inverse
#print axioms FrobDef.six_box_inverse
#print axioms FrobDef.supersingular_inverse
#print axioms FrobDef.nonsquare_forces_two
#print axioms FrobDef.squarefree_inverse
#print axioms FrobDef.fixed_field_limits
#print axioms FrobDef.density
#print axioms FrobDef.comparison
#print axioms FrobDef.fixed_quotients
#print axioms FrobDef.all_quotients
#print axioms FrobDef.prime_boundary
