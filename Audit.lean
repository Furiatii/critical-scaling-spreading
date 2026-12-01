import CriticalScaling

#print axioms Refute2105.disproof
#print axioms Lip2105.concentration
#print axioms Lip2105.continuous_solution
#print axioms Lip2105.jump_solution
#print axioms Lip2105.periodic_solution
#print axioms Lip2105.lipschitz_solution
#print axioms Lip2105.lipschitzRate_of_contDiffOn
#print axioms Lip2105.off_times_solution
#print axioms Lip2105.smooth_v3_solution
#print Lip2105.ContinuousStatement
#print Lip2105.Conclusion

open OMA.S_arxiv_2105_06985 in
/-- The conclusion proved is the conclusion of the original `main`. -/
theorem Lip2105.continuous_matches_main (r : Growth) (hr : Measurable (Function.uncurry r))
    (hg : GoodGrowthAt r 0) (hc : Lip2105.ContinuousRate r) :
    type_of% (OMA.S_arxiv_2105_06985.main r hr hg) :=
  Lip2105.continuous_solution r hr hc

open Set in
/-- The class contains a constant rate. -/
example : Lip2105.ContinuousRate (fun _ _ => 1) :=
  ⟨continuousOn_const, 1, 1, one_pos, fun _ _ _ => ⟨le_rfl, le_rfl⟩⟩

open OMA.S_arxiv_2105_06985 in
/-- For the periodic rate the conclusion is the one of the original `main`. -/
theorem Lip2105.periodic_matches_main (μm μp : ℝ) (h0 : 0 < μm) (h : μm ≤ μp)
    (hr : Measurable (Function.uncurry fun (_ y : ℝ) => Lip2105.periodicRate μm μp y))
    (hg : GoodGrowthAt (fun _ y => Lip2105.periodicRate μm μp y) 0) :
    type_of% (OMA.S_arxiv_2105_06985.main (fun _ y => Lip2105.periodicRate μm μp y) hr hg) :=
  Lip2105.periodic_solution μm μp h0 h

/-- The rate takes both values: it really jumps. -/
example : Lip2105.periodicRate 1 2 0 = 2 ∧ Lip2105.periodicRate 1 2 (1 / 2) = 1 := by
  unfold Lip2105.periodicRate
  constructor
  · rw [Int.fract_zero, if_pos (by norm_num)]
  · rw [Int.fract_eq_self.mpr ⟨by norm_num, by norm_num⟩, if_neg (lt_irrefl _)]

#print axioms Lip2105.continuous_matches_main
#print axioms Lip2105.periodic_matches_main

#print axioms Lip2105.action_eq_off_countable_times
#print axioms Lip2105.cutoffValue_eq_off_countable_times
#print axioms Lip2105.finite_time_modification_solution
#print axioms StationarySpike2105.rate_good
#print axioms StationarySpike2105.spike_cutoffValue
#print axioms StationarySpike2105.constant_rate_cutoffValue
#print axioms StationarySpike2105.stationary_spike_disproof
#print axioms Lip2105.moving_monotone_solution
#print axioms Lip2105.monotone_spatial_solution
#print axioms Lip2105.moving_step_solution
#print axioms Lip2105.path_sandwich_solution

#print axioms Lip2105.exists_offset_avoiding_interfaces
#print axioms Lip2105.cost_le_of_path_errors
#print axioms Lip2105.cost_le_of_bad_times
#print axioms Lip2105.energy_le_of_velocity_error
#print axioms Lip2105.path_sandwich_of_time_approx
#print axioms Lip2105.path_sandwich_of_uniform_approx
#print axioms Lip2105.crossing_steps_solution
#print axioms Lip2105.crossing_pair_solution
#print axioms Lip2105.lipschitz_envelopes
#print axioms Lip2105.trace_transport_bound
#print axioms Lip2105.exists_lipschitz_trace_direction
#print axioms Lip2105.exists_path_of_ac
#print axioms Lip2105.transfers_of_envelope_displacement
#print axioms Lip2105.exists_partition_ramp
#print axioms Lip2105.exists_ramped_path
#print axioms Lip2105.exists_separated_interface_field
#print axioms Lip2105.exists_ramped_path_avoiding_interfaces
#print axioms Lip2105.transfers_of_interface_field
#print axioms Lip2105.separated_local_envelope_comparison
#print axioms Lip2105.transfers_of_interface_field_with_exceptions
#print axioms Lip2105.chart_displacement_field
#print axioms Lip2105.finite_uniform_oscillation
#print axioms Lip2105.patch_slab_fields
#print axioms Lip2105.separated_slabs_window
#print axioms Lip2105.path_sandwich_of_separated_time_slabs
#print axioms Lip2105.piecewise_separated_interfaces_solution
#print axioms Lip2105.separated_chart_of_closed_regions
#print axioms Lip2105.path_sandwich_of_compact_null_cuts
#print axioms Lip2105.compact_null_cut_interfaces_solution
#print axioms Lip2105.contact_interfaces_solution
#print axioms Lip2105.crossingBand_solution
#print axioms Lip2105.regulated_finite_oscillation
#print axioms Lip2105.regulated_trace_preserving_approx
#print axioms Lip2105.regulated_spatial_solution
#print axioms Lip2105.closing_contact_band_solution
#print axioms Lip2105.vanishing_contact_band_solution
#print axioms Lip2105.exists_positive_boundary_band_solution

#print axioms Lip2105.rounded_gaussian_conv_point_bound
#print axioms Lip2105.rounded_gaussian_visit_sum
#print axioms Lip2105.centeredBandVisitMoment_block_bound
#print axioms Lip2105.lin_centeredBand_holder
#print axioms Lip2105.fixed_band_lower_bound
#print axioms Lip2105.cantor_band_lower_bound
#print axioms Lip2105.fixed_band_upper_bound
#print axioms Lip2105.fixed_band_solution
#print axioms Lip2105.cantor_band_solution

#print axioms AllStarts2105.line_rate_good_everywhere
#print axioms AllStarts2105.spike_rate_good_everywhere
#print axioms Refute2105.vacancy_with_scale_gap
#print axioms Refute2105.approximate_scale_counterexample
#print axioms Refute2105.eventually_infinite_logDensity_of_approximate_scale
#print axioms Refute2105.critical_vacancy_bound
#print axioms MeshSampling2105.low_edge_le
#print axioms MeshSampling2105.high_edge_ge
#print axioms MeshSampling2105.continuous_hasFrontMeshLimit
#print axioms MeshSampling2105.no_front_mesh_limit
#print axioms MeshSampling2105.no_joint_front_mesh_limit
#print axioms MeshSampling2105.sampledRate_measurable
#print axioms MeshSampling2105.sampledRate_good
#print axioms MeshSampling2105.sampled_action_eq_low
#print axioms MeshSampling2105.sampled_value_top
#print axioms MeshSampling2105.matching_high
#print axioms MeshSampling2105.matching_low
#print axioms MeshSampling2105.no_mesh_independent_limit
#print axioms MeshSampling2105.no_joint_mesh_limit
#print axioms MeshSampling2105.disproof_by_mesh_dependence
#print axioms Lip2105.rightmost_front_converges
#print axioms Lip2105.finite_profile_le_ode_add_error
#print axioms Lip2105.uncutoffValue_le_cutoffValue
#print axioms Lip2105.cutoffValue_eq_uncutoffValue
#print axioms Lip2105.cutoffValue_eq_zero_iff_uncutoffValue_eq_zero
#print axioms Lip2105.cutoff_fronts_close_to_ode
#print axioms Lip2105.occupation_tail_le
#print axioms Lip2105.far_front_eventually_vacant
