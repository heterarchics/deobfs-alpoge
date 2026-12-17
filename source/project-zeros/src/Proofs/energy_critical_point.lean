module
public import Proofs.lift_shift_support_properties

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.lift_chain_limit
open path_x normed_smul_metric_space

variable {N : Type} [class_with_size_at_least_two N] [DecidableEq N] (m : mass_distribution_structure_entropy_decomposition_determinant_3 N) {ρ κ : Type} [Fintype ρ]
  [DecidableEq ρ] [Fintype κ] {I : Finset N} {s : zeta_measure_structure N ρ κ}

theorem energy_monotone_decreasing_under_up (hs : s.is_basis_x path_x.filtration_data_field_galois_approximation) (on : s.is_pull_family I) (η : ℝ≥0) :
    integrated_step_function m.F (up η I s) ≤ integrated_step_function m.F s := by
  rw [eval_eq_integral_decomposition, eval_eq_integral_decomposition]
  simp only [up, zeta_measure_structure.map_tuples, fun i => m.lift_map_decomposition_entropy_decomposition_determinant_3 (hs.1 i) (on i) η]
  refine (weight_subadditivity_with_shift m.mass hs.2 _ _ _).trans_eq ?_
  simp [step_function_structure_entropy_decomposition_determinant.scalar_mul_mean_homogeneous, (m.rep.eq_integral_step is_entropy_decomposition_determinant_2 m.J_delta_satisfy_property (map_F_has_property (I := I) le_rfl)).1]

structure lift_chain_structure (j_lower_bound : ℝ) (I : Finset N) {κ : Type} (x : κ → path_x N) : Prop where
  nonneg : 0 ≤ j_lower_bound
  on : ∀ i, (x i).is_valid_path I
  chain : ∀ ϱ, j_lower_bound ≤ ϱ → ∀ i, ((x i).lift ϱ I).filtration_data_field_galois_approximation

theorem exists_critical_point {κ : Type} [Finite κ] {x : κ → path_x N} (on : ∀ i, (x i).is_valid_path I) :
    ∃ j_lower_bound, lift_chain_structure j_lower_bound I x := by
  obtain ⟨a, ha⟩ := eventually_atTop.1 (eventually_all.2 fun i => (on i).lift_eventually_has_property)
  exact ⟨max a 0, le_max_right _ _, on, fun ϱ h_kernel_cond => ha ϱ ((le_max_left _ _).trans h_kernel_cond)⟩

theorem energy_antitone_above_critical {j_lower_bound : ℝ} (h : lift_chain_structure j_lower_bound I s.x) (boolean_component_weight : has_standard_column_property s.v) :
    AntitoneOn (fun ϱ => integrated_step_function m.F (up ϱ I s)) (Set.Ici j_lower_bound) := by
  intro a ha b _ hab
  have hb : up b I s = up (b - a).toNNReal I (up a I s) := by
    simp only [up, zeta_measure_structure.map_tuples, (h.on _).lift_add_admissible_path_inner_product, Real.coe_toNNReal _ (sub_nonneg.2 hab),
      add_sub_cancel]
  simp only [hb]
  exact energy_monotone_decreasing_under_up m (s := up a I s) ⟨h.chain a ha, boolean_component_weight⟩
    (fun i => (h.on i).lift (h.nonneg.trans ha)) _

variable {m} {f : functional_on_states_type N}

theorem energy_bounded_above_critical (hf : is_upper_bound_valuation path_x.filtration_data_field_galois_approximation (integrated_step_function m.F) f) {j_lower_bound : ℝ} (h : lift_chain_structure j_lower_bound I s.x)
    (boolean_component_weight : has_standard_column_property s.v) :
    ∃ a b, ∀ ϱ, j_lower_bound ≤ ϱ → f (up ϱ I s) ∈ Set.Icc a b := by
  choose c hc using boolean_component_weight
  refine ⟨∑ j, s.β (c j), integrated_step_function m.F (up j_lower_bound I s), fun ϱ h_kernel_cond => ?_⟩
  have complex_sign_to_zmod2 : (up ϱ I s).is_basis_x path_x.filtration_data_field_galois_approximation := ⟨h.chain ϱ h_kernel_cond, fun j => ⟨c j, hc j⟩⟩
  exact ⟨hf.f_prime_additive.sum_beta_bounded_by_f _ c complex_sign_to_zmod2 hc, (hf.le _ complex_sign_to_zmod2).trans
    (energy_antitone_above_critical m h (fun j => ⟨c j, hc j⟩) le_rfl h_kernel_cond h_kernel_cond)⟩

theorem energy_liminf_limsup_exist (m : mass_distribution_structure_entropy_decomposition_determinant_3 N) :
    tendsto_limit_structure_lift_chain_limit atTop (integrated_step_function m.F) (limit_function_def atTop (integrated_step_function m.F)) := by
  refine limit_exists_and_well_defined le_rfl m.J_delta_satisfy_property.f_prime_additive fun {ρ κ _ _ _ s I} hs on => ?_
  obtain ⟨j_lower_bound, h⟩ := exists_critical_point (I := I) on
  obtain ⟨a, _, hab⟩ := energy_bounded_above_critical m.J_delta_satisfy_property.derivative_region h hs.2
  let g := fun ϱ => integrated_step_function m.F (up (max ϱ j_lower_bound) I s)
  refine ⟨_, (tendsto_atTop_ciInf (f := g) (fun a b hab' => energy_antitone_above_critical m h hs.2
    (le_max_right _ _) (le_max_right _ _) (max_le_max hab' le_rfl))
    ⟨a, Set.forall_mem_range.2 fun _ => (hab _ (le_max_right _ _)).1⟩).congr' ?_⟩
  filter_upwards [eventually_ge_atTop j_lower_bound] with ϱ h_kernel_cond
  simp [g, max_eq_left h_kernel_cond]

theorem energy_ultrafilter_liminf_limsup (hf : is_upper_bound_valuation path_x.filtration_data_field_galois_approximation (integrated_step_function m.F) f) {𝒰 : Ultrafilter ℝ}
    (h𝒰 : (𝒰 : Filter ℝ) ≤ atTop) :
    tendsto_limit_structure_lift_chain_limit 𝒰 f (limit_function_def 𝒰 f) := by
  refine limit_exists_and_well_defined h𝒰 hf.f_prime_additive fun {ρ κ _ _ _ s I} hs on => ?_
  obtain ⟨j_lower_bound, h⟩ := exists_critical_point (I := I) on
  obtain ⟨a, b, hab⟩ := energy_bounded_above_critical hf h hs.2
  exact (isCompact_Icc.ultrafilter_le_nhds (𝒰.map fun ϱ => f (up ϱ I s))
    (le_principal_iff.2 (((eventually_ge_atTop j_lower_bound).filter_mono h𝒰).mono hab))).imp
    fun _ => And.right

namespace tendsto_limit_structure_lift_chain_limit
variable {J J' : functional_on_states_type N} {Δ : ℕ → functional_on_states_type N} (lim : tendsto_limit_structure_lift_chain_limit atTop J J')
  (h : entropy_axioms_full path_x.filtration_data_field_galois_approximation J Δ)
include lim h

theorem scaling {ξ : ℝ} (hξ : 0 < ξ) (hs : s.is_basis_x is_admissible_path_admissible_path_inner_product) : J' (s.scaling ξ) = ξ * J' s := by
  obtain ⟨I, on⟩ := exists_index_set hs
  have hs' : (s.scaling ξ).is_basis_x is_admissible_path_admissible_path_inner_product := ⟨fun i => is_entropy_decomposition_determinant_3.scale (hs.1 i) hξ, hs.2⟩
  have e : ∀ ϱ, up (ξ * ϱ) I (s.scaling ξ) = (up ϱ I s).scaling ξ := fun ϱ => by
    simp only [up, zeta_measure_structure.map_tuples, zeta_measure_structure.scaling, lift_commute hξ]
  refine tendsto_nhds_unique ((lim.tendsto hs' fun i => (on i).scaling hξ).comp
    (tendsto_id.const_mul_atTop hξ)) (((lim.tendsto hs on).const_mul ξ).congr' ?_)
  filter_upwards [eventually_in_span hs on] with ϱ boolean_component_weight
  simp only [Function.comp_apply, id, e, h.scale _ _ hξ boolean_component_weight]

theorem J_prime_convex (hs : s.is_basis_x is_admissible_path_admissible_path_inner_product) : ConvexOn ℝ Set.univ fun β => J' (s.replace_coefficients_basis_system_property_preservation β) := by
  obtain ⟨I, on⟩ := exists_index_set hs
  refine ⟨convex_univ, fun β _ β' _ a b ha hb hab => ?_⟩
  have t := fun β => lim.tendsto (s := s.replace_coefficients_basis_system_property_preservation β) hs on
  refine le_of_tendsto_of_tendsto (t _) (((t β).const_mul a).add ((t β').const_mul b)) ?_
  filter_upwards [eventually_in_span hs on] with ϱ boolean_component_weight
  exact (h.convex (up ϱ I s) boolean_component_weight).2 trivial trivial ha hb hab

theorem shifted_pair {x x' : path_x N} (hc : comparable_admissible_path_inner_product I x x') (ϑ : ℝ) :
    J' (zeta_measure_structure.shifted_pair x x' ϑ) = ϑ + gaussian_truncated_expectation (distance_x I x x') ϑ := by
  have t := lim.tendsto (scaled_pair_preserves_Q ⟨I, hc.1⟩ ⟨I, hc.2.1⟩ ϑ) (common_kernel_support_exists hc.1 hc.2.1 ϑ)
  refine tendsto_nhds_unique t (tendsto_const_nhds.congr' ?_)
  filter_upwards [hc.1.lift_eventually_has_property, hc.2.1.lift_eventually_has_property, eventually_ge_atTop 0]
    with ϱ h1 h2 h0
  have hl := hc.lift h0
  rw [up_commutes_with_pairing_lift_chain_limit, h.pair I _ _ ϑ h1 h2 hl.1, hl.2]
end tendsto_limit_structure_lift_chain_limit

theorem energy_delta_liminf_limsup_relation (m : mass_distribution_structure_entropy_decomposition_determinant_3 N) {𝒰 : Ultrafilter ℝ} (h𝒰 : (𝒰 : Filter ℝ) ≤ atTop) :
    entropy_axioms_full is_admissible_path_admissible_path_inner_product (limit_function_def atTop (integrated_step_function m.F)) fun ℓ => limit_function_def 𝒰 (m.Δ ℓ) :=
  have lim := energy_liminf_limsup_exist m
  { f_prime_additive := lim.f_prime_additive le_rfl m.J_delta_satisfy_property.f_prime_additive
    limit_of_primewise_limit := (⟨fun hs on => (lim.tendsto hs on).mono_left h𝒰⟩ : tendsto_limit_structure_lift_chain_limit 𝒰 _ _).limit_of_primewise_limit h𝒰 m.limit_of_primewise_limit
      fun _ hℓ => energy_ultrafilter_liminf_limsup (m.J_delta_satisfy_property.relation_Q_J_Delta_prime_holds hℓ) h𝒰
    unit := fun _ i q hq => lim.column_update le_rfl fun t => m.J_delta_satisfy_property.unit t i q hq
    scale := fun _ _ => lim.scaling m.J_delta_satisfy_property
    convex := fun _ => lim.J_prime_convex m.J_delta_satisfy_property
    pair := fun _ _ _ ϑ _ _ hc => lim.shifted_pair m.J_delta_satisfy_property hc ϑ }

end entropy_decomposition_determinant.lift_chain_limit
