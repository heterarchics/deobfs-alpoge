module

public import Proofs.support_shift_lift_chain

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.lift_chain_limit
open path_x normed_smul_metric_space

variable {N : Type} [class_with_size_at_least_two N] [DecidableEq N] (m : mass_distribution_structure_entropy_decomposition_determinant_3 N) {ρ κ : Type} [Fintype ρ] [DecidableEq ρ]
  [Fintype κ] {I : Finset N} {s : zeta_function_structure N ρ κ}

theorem up_monotone_decrease (hs : s.good_hypotheses path_x.shift_admissible_point) (on : s.is_pull_family I) (η : ℝ≥0) :
    integrated_step_function m.F (up η I s) ≤ integrated_step_function m.F s := by
  have mean := (m.rep.F_image_has_zero_mean is_closed_entropy_decomposition_determinant_2 m.J_delta_satisfy (F_preserves_property_admissible_path_inner_product (I := I) le_rfl)).1
  have h_degree_bound_13 := height_antitone_in_scaling m.mass hs.2 mean (fun i => m.F (s.x i)) s.β (zero_le (a := η))
  simp only [normed_smul_metric_space.zero_smul_eq_zero_normed_cone_structure_2, midpoint_zero_left, ← fun i => m.lift_map_decomposition_entropy_decomposition_determinant_2 (hs.1 i) (on i)] at h_degree_bound_13
  rwa [integral_equiv_reindex, integral_equiv_reindex]

structure lift_chain_structure (j_lower_bound : ℝ) (I : Finset N) {κ : Type} (x : κ → path_x N) : Prop where
  nonneg : 0 ≤ j_lower_bound
  on : ∀ i, (x i).is_valid_path I
  chain : ∀ ϱ, j_lower_bound ≤ ϱ → ∀ i, ((x i).lift ϱ I).shift_admissible_point

theorem exists_lift_threshold {κ : Type} [Finite κ] {x : κ → path_x N} (on : ∀ i, (x i).is_valid_path I) : ∃ j_lower_bound, lift_chain_structure j_lower_bound I x :=
  let ⟨j_lower_bound, h⟩ := eventually_atTop.1
    ((eventually_ge_atTop 0).and (eventually_all.2 fun i => (on i).lift_eventually_satisfies))
  ⟨j_lower_bound, (h j_lower_bound le_rfl).1, on, fun ϱ h_kernel_cond => (h ϱ h_kernel_cond).2⟩

theorem antitone_on_lift {j_lower_bound : ℝ} (h : lift_chain_structure j_lower_bound I s.x) (boolean_component_weight : has_standard_column_property s.v) :
    AntitoneOn (fun ϱ => integrated_step_function m.F (up ϱ I s)) (Set.Ici j_lower_bound) := fun ϱ h_kernel_cond σ _ le => by
  have h_degree_bound_13 := up_monotone_decrease m (s := up ϱ I s) ⟨h.chain ϱ h_kernel_cond, boolean_component_weight⟩ (fun i => (h.on i).lift (h.nonneg.trans h_kernel_cond))
    (σ - ϱ).toNNReal
  simpa only [zeta_function_structure.map_tuples, fun i => (h.on i).lift_add_height, Real.coe_toNNReal _ (sub_nonneg.2 le), add_sub_cancel]
    using h_degree_bound_13

variable {m} {f : functional_on_states_type N}

theorem bounded_image_under_lift (hf : is_upper_bound_valuation path_x.shift_admissible_point (integrated_step_function m.F) f) {j_lower_bound : ℝ} (h : lift_chain_structure j_lower_bound I s.x) (boolean_component_weight : has_standard_column_property s.v) :
    ∃ a b, ∀ ϱ, j_lower_bound ≤ ϱ → f (up ϱ I s) ∈ Set.Icc a b := by
  choose c hc using id boolean_component_weight
  refine ⟨∑ j, s.β (c j), integrated_step_function m.F (up j_lower_bound I s), fun ϱ h_kernel_cond => ?_⟩
  have valid : (up ϱ I s).good_hypotheses path_x.shift_admissible_point := ⟨h.chain ϱ h_kernel_cond, boolean_component_weight⟩
  exact ⟨hf.f_is_additive.sum_beta_le_f _ c valid hc,
    (hf.le _ valid).trans (antitone_on_lift m h boolean_component_weight Set.self_mem_Ici h_kernel_cond h_kernel_cond)⟩

theorem cauchy_sequence_at_top (m : mass_distribution_structure_entropy_decomposition_determinant_3 N) : tendsto_limit_structure_lift_chain_limit atTop (integrated_step_function m.F) (limit_function_def atTop (integrated_step_function m.F)) := by
  refine limit_function_satisfies_tendsto le_rfl m.J_delta_satisfy.f_is_additive fun {_ _ _ _ _ s I} hs on => ?_
  obtain ⟨j_lower_bound, h⟩ := exists_lift_threshold on
  obtain ⟨a, b, lift_growth_bounds_height_bound_implication_chain⟩ := bounded_image_under_lift m.J_delta_satisfy.derivative_region h hs.2
  have anti : Antitone fun ϱ => integrated_step_function m.F (up (max ϱ j_lower_bound) I s) := fun ϱ σ le =>
    antitone_on_lift m h hs.2 (le_max_right _ _) (le_max_right _ _) (max_le_max_right _ le)
  refine ⟨_, (tendsto_atTop_ciInf anti ⟨a, Set.forall_mem_range.2 fun ϱ => ?_⟩).congr' ?_⟩
  · exact (lift_growth_bounds_height_bound_implication_chain _ (le_max_right _ _)).1
  · filter_upwards [eventually_ge_atTop j_lower_bound] with ϱ h_kernel_cond
    rw [max_eq_left h_kernel_cond]

theorem ultrafilter_limit_converges (hf : is_upper_bound_valuation path_x.shift_admissible_point (integrated_step_function m.F) f) {𝒰 : Ultrafilter ℝ} (h𝒰 : (𝒰 : Filter ℝ) ≤ atTop) :
    tendsto_limit_structure_lift_chain_limit 𝒰 f (limit_function_def 𝒰 f) := by
  refine limit_function_satisfies_tendsto h𝒰 hf.f_is_additive fun {_ _ _ _ _ s I} hs on => ?_
  obtain ⟨j_lower_bound, h⟩ := exists_lift_threshold on
  obtain ⟨a, b, lift_growth_bounds_height_bound_implication_chain⟩ := bounded_image_under_lift hf h hs.2
  exact ⟨_, ultrafilter_limit_tendsto_ultrafilter_limit_completeness 𝒰 (h𝒰 ((eventually_ge_atTop j_lower_bound).mono fun ϱ h_kernel_cond =>
    abs_le_max_abs_abs (lift_growth_bounds_height_bound_implication_chain ϱ h_kernel_cond).1 (lift_growth_bounds_height_bound_implication_chain ϱ h_kernel_cond).2))⟩

namespace tendsto_limit_structure_lift_chain_limit
variable {J J' : functional_on_states_type N} {Δ : ℕ → functional_on_states_type N} (lim : tendsto_limit_structure_lift_chain_limit atTop J J') (h : entropy_axioms_full path_x.shift_admissible_point J Δ)
include lim h

theorem loc_scale {ξ : ℝ} (hξ : 0 < ξ) (hs : s.good_hypotheses exact_normal_structure) : J' (s.loc_scale ξ) = ξ * J' s := by
  obtain ⟨I, on⟩ := implies_exists hs
  have tail_span := (lim.tendsto (s := s.loc_scale ξ) ⟨fun i => is_closed_entropy_decomposition_determinant_3.scale (hs.1 i) hξ, hs.2⟩
    fun i => (on i).loc_scale hξ).comp (tendsto_id.const_mul_atTop hξ)
  refine tendsto_nhds_unique (tail_span.congr' ((eventually_valid_after_up hs on).mono fun ϱ valid => ?_))
    ((lim.tendsto hs on).const_mul ξ)
  rw [← h.scale _ ξ hξ valid]
  simp only [Function.comp_apply, id, zeta_function_structure.loc_scale, zeta_function_structure.map_tuples, scaling_lift_commute hξ]

theorem limit_convex_on (hs : s.good_hypotheses exact_normal_structure) : ConvexOn ℝ Set.univ fun β => J' (s.replace_coefficients_basis_system_property_preservation β) := by
  obtain ⟨I, on⟩ := implies_exists hs
  have mk_valuation_data_entropy_decomposition_determinant := fun β => lim.tendsto (s := s.replace_coefficients_basis_system_property_preservation β) hs on
  refine ⟨convex_univ, fun β _ β' _ a b ha hb hab => ?_⟩
  exact le_of_tendsto_of_tendsto (mk_valuation_data_entropy_decomposition_determinant _) (((mk_valuation_data_entropy_decomposition_determinant β).const_smul a).add ((mk_valuation_data_entropy_decomposition_determinant β').const_smul b))
    ((eventually_valid_after_up hs on).mono fun _ valid => (h.convex _ valid).2 trivial trivial ha hb hab)

theorem shifted_pair {x x' : path_x N} (hc : comparable_admissible_path_inner_product I x x') (ϑ : ℝ) :
    J' (zeta_function_structure.shifted_pair x x' ϑ) = ϑ + gaussian_truncated_expectation (distance_x I x x') ϑ := by
  refine tendsto_nhds_unique ((lim.tendsto (intermediate_point_in_set ⟨I, hc.1⟩ ⟨I, hc.2.1⟩ ϑ) (supported_on_common_index_shift hc.1 hc.2.1 ϑ)).congr' ?_)
    tendsto_const_nhds
  filter_upwards [hc.1.lift_eventually_satisfies, hc.2.1.lift_eventually_satisfies, eventually_ge_atTop 0] with ϱ ch ch' h_kernel_cond
  rw [up_commutes_with_lift_chain_limit_3, h.pair I _ _ ϑ ch ch' (hc.lift h_kernel_cond).1, (hc.lift h_kernel_cond).2]
end tendsto_limit_structure_lift_chain_limit

theorem ultrafilter_limit_compatibility (m : mass_distribution_structure_entropy_decomposition_determinant_3 N) {𝒰 : Ultrafilter ℝ} (h𝒰 : (𝒰 : Filter ℝ) ≤ atTop) :
    entropy_axioms_full exact_normal_structure (limit_function_def atTop (integrated_step_function m.F)) fun ℓ => limit_function_def 𝒰 (m.Δ ℓ) :=
  have lim := cauchy_sequence_at_top m
  have h_tendsto_lift_chain : tendsto_limit_structure_lift_chain_limit 𝒰 (integrated_step_function m.F) (limit_function_def atTop (integrated_step_function m.F)) :=
    ⟨fun hs on => (lim.tendsto hs on).mono_left h𝒰⟩
  { f_is_additive := lim.f_is_additive le_rfl m.J_delta_satisfy.f_is_additive
    limit_of_primewise_limit := h_tendsto_lift_chain.limit_of_primewise_limit h𝒰 m.limit_of_primewise_limit fun _ hℓ => ultrafilter_limit_converges (m.J_delta_satisfy.prime_power_valuation_bound hℓ) h𝒰
    unit := fun _ i q hq => lim.column_update le_rfl fun s => m.J_delta_satisfy.unit s i q hq
    scale := fun _ _ hξ hs => lim.loc_scale m.J_delta_satisfy hξ hs
    convex := fun _ hs => lim.limit_convex_on m.J_delta_satisfy hs
    pair := fun _ _ _ ϑ _ _ hc => lim.shifted_pair m.J_delta_satisfy hc ϑ }

end entropy_decomposition_determinant.lift_chain_limit
