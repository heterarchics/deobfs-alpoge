module
public import Proofs.frame_polynomial_bounds
public import Proofs.valuation_polynomial_lift
public import Proofs.approximation_transfer_bounds_2

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module diophantine_approximation_height_bounds Polynomial IntermediateField valuation_derivation_degree.V char_p_frobenius_coefficients
open scoped Polynomial.Bivariate

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

namespace global_covering_structure

variable {s : graph_data_with_weight_condition} {d : ℕ} {la : s.σ.Γ → bounded_by_Q s.σ.g d} {X : geometric_setup_linear_recurrence_and_polynomial_bounds s.σ.g d}
  {e : Fin (quadratic_in_m_t s.σ.g d) → X.K} (C : global_covering_structure la X e) {J : ℝ} (he : X.generating_condition_with_local J e)
  {l : HeightOneSpectrum (𝓞 X.F)} (hl : l ∉ X.S)

structure reduction_data_structure_perturbed_var_map_bounds (c : s.σ.Γ) (e' : Fin (quadratic_in_m_t s.σ.g d) → (X.place l hl).reduction_type)
    (G : (X.place l hl).kernel_of_derivation_degree_bound_rational_evaluation[X][Y]) : Prop where
  coeff_mem : ∀ j i, algebraMap X.F X.L (((C.G c).coeff j).coeff i) ∈ (X.place l hl).reduction.W
  reduce_base_element_2 : ∀ j i, (X.place l hl).reduction.reduce_base_element
    (algebraMap X.F X.convex_closure (((C.G c).coeff j).coeff i)) = (G.coeff j).coeff i
  homogeneous_system_solution_existence : (X.place l hl).reduction.base_change_fiber_data (algebraMap X.K X.L (C.eval_at_gamma c))
    fun j : Fin s.σ.degree_param_map_ring_hom_group => algebraMap X.K X.L (C.eval2_at_gamma c) ^ (j : ℕ)
  isPrimitive : (X.place l hl).reduction.separating_element_data (algebraMap X.K X.L (C.eval_at_gamma c))
  eval_in_reduction_set : algebraMap X.K X.L (C.eval2_at_gamma c) ∈ (X.place l hl).reduction.W
  witte_coeff_eq : (X.place l hl).reduction.reduce_element (algebraMap X.K X.L (C.eval_at_gamma c)) = ratio_first_second (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e' (la c))
  witte_coeff_eq_ratio : (X.place l hl).reduction.reduce_element (algebraMap X.K X.L (C.eval2_at_gamma c)) = ratio_first_third (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e' (la c))
  valuation_map_eq_one : (X.place l hl).reduction.valuation_map_derivation_preserves_valuation_lt_one_group (algebraMap X.K X.L (C.derivative_aeval_at_gamma c)) = 1

include he

theorem distance_is_little_o (c : s.σ.Γ) {e' : Fin (quadratic_in_m_t s.σ.g d) → (X.place l hl).reduction_type}
    {G : (X.place l hl).kernel_of_derivation_degree_bound_rational_evaluation[X][Y]}
    (coroot_commutes_with_other_e : ∀ a, e' a = (X.place l hl).reduction.reduce_element
      (algebraMap X.K X.L (e a / dual_derivation X.F X.x (X.place l hl).coord ^ 4)))
    (hG : full_triple_polynomial_structure (((4 : ℕ) : ℤ) • finsupp_valuation (X.place l hl).kernel_of_derivation_degree_bound_rational_evaluation
      ((X.place l hl).reduction.reduce_element (algebraMap X.K X.L (X.place l hl).coord))) (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e' (la c)) G) :
    C.reduction_data_structure_perturbed_var_map_bounds hl c e' G := by
  classical
  obtain rfl : e' = _ := funext coroot_commutes_with_other_e
  have hx := X.transcendental
  have hz := (X.place l hl).isPrimitive
  have cone_satisfaction_2 := (X.place l hl).good.field_condition_implies
  obtain ⟨sp, homogeneous_submodule_as_span⟩ := cone_satisfaction_2.exists_something_from_relation
  have hD : dual_derivation X.F X.x (X.place l hl).coord ≠ 0 := extension_data_valuation_ring_integral_closure.separating_element_data.nonzero_derivation_preserves_valuation_lt_one_group hx hz
  have cone_witt_cond : ∀ a, e a ∈ X.core_K_indexed 4 := fun a => he.span_eq ▸ Submodule.subset_span ⟨a, rfl⟩
  have h_cast_ne_zero : ∀ a, e a ∈ X.closure_system_sublattice l hl 4 := fun a => by
    rw [← he.integral_span_eq l hl]
    exact ⟨Pi.single a 1, fun b => by by_cases h : b = a <;> simp [h], by
      simp [Pi.single_apply]⟩
  have euler_eval_in_span : ∀ a, algebraMap X.K X.L (e a / dual_derivation X.F X.x (X.place l hl).coord ^ 4) ∈
      (X.place l hl).reduction.W := fun a =>
    (show (X.place l hl).reduction.section_membership_condition X.F X.x (X.place l hl).coord 4 (e a) from h_cast_ne_zero a).mem
  have triple_weighted_sum_in_core : ∀ i, triple_weighted_sum_linear_recurrence_and_polynomial_bounds e (la c) i ∈ X.core_K_indexed 4 := fun i => by
    simp only [triple_weighted_sum_linear_recurrence_and_polynomial_bounds, weighted_sum_eval_linear_recurrence_and_polynomial_bounds]
    exact Submodule.sum_mem _ fun a _ => by rw [← nsmul_eq_mul]; exact nsmul_mem (cone_witt_cond a) _
  set w : Fin 3 → X.K := fun i => triple_weighted_sum_linear_recurrence_and_polynomial_bounds e (la c) i / dual_derivation X.F X.x (X.place l hl).coord ^ 4 with hw
  have h_indep_3 : ∀ i, algebraMap X.K X.L (w i) =
      weighted_sum_eval_linear_recurrence_and_polynomial_bounds (fun a => algebraMap X.K X.L (e a / dual_derivation X.F X.x (X.place l hl).coord ^ 4)) (la c i) := fun i => by
    simp only [hw, triple_weighted_sum_linear_recurrence_and_polynomial_bounds, weighted_sum_eval_linear_recurrence_and_polynomial_bounds, Finset.sum_div, mul_div_assoc, map_sum, map_mul, map_natCast]
  have h_log_sum_bound_2 : ∀ i, algebraMap X.K X.L (w i) ∈ (X.place l hl).reduction.W := fun i => by
    rw [h_indep_3]; exact (extension_data_valuation_ring_integral_closure.valuation_preserves_construction euler_eval_in_span _).1
  have hsL : ∀ i, algebraMap X.K X.L (w i) ∈
      bounded_element_submodule (((4 : ℕ) : ℤ) • finsupp_valuation X.convex_closure (algebraMap X.K X.L (X.place l hl).coord)) := fun i => by
    have h := (extension_data_valuation_ring_integral_closure.section_equiv_under_division (k := X.convex_closure) (L := X.L) hx
      (extension_data_valuation_ring_integral_closure.separating_element_data.transcendental_from_separating_element X.F hz) (n := 4)).2 (triple_weighted_sum_in_core i)
    exact h
  have hres : (fun i => (X.place l hl).reduction.reduce_element (algebraMap X.K X.L (w i))) =
      triple_weighted_sum_linear_recurrence_and_polynomial_bounds (fun a => (X.place l hl).reduction.reduce_element
        (algebraMap X.K X.L (e a / dual_derivation X.F X.x (X.place l hl).coord ^ 4))) (la c) := funext fun i => by
    rw [h_indep_3, (extension_data_valuation_ring_integral_closure.valuation_preserves_construction euler_eval_in_span _).2]
    rfl
  have hA : (((4 : ℕ) : ℤ) • finsupp_valuation X.convex_closure (algebraMap X.K X.L (X.place l hl).coord)).mapDomain sp =
      ((4 : ℕ) : ℤ) • finsupp_valuation (X.place l hl).kernel_of_derivation_degree_bound_rational_evaluation
        ((X.place l hl).reduction.reduce_element (algebraMap X.K X.L (X.place l hl).coord)) := by
    rw [Finsupp.mapDomain_smul, homogeneous_submodule_as_span.map_domain_compatibility cone_satisfaction_2 hz]
  have hc : full_triple_polynomial_structure ((((4 : ℕ) : ℤ) • finsupp_valuation X.convex_closure (algebraMap X.K X.L (X.place l hl).coord)).mapDomain sp)
      (fun i => (X.place l hl).reduction.reduce_element (algebraMap X.K X.L (w i))) G := by
    rw [hA, hres]
    exact hG
  obtain ⟨G₀, hG₀, h_deg, hfr, hy_witness, hprim, boolean_component_weight⟩ := homogeneous_submodule_as_span.three_element_lift_char_zero X.F hsL h_log_sum_bound_2 hc
  obtain ⟨-, -, hxr, hyr, -⟩ := homogeneous_submodule_as_span.lift_and_integral_basis hsL h_log_sum_bound_2 hc.totriple_valuation_structure
  have hx1 : w 1 / w 0 = C.eval_at_gamma c := div_div_div_cancel_right₀ (pow_ne_zero _ hD) _ _
  have hy1 : w 2 / w 0 = C.eval2_at_gamma c := div_div_div_cancel_right₀ (pow_ne_zero _ hD) _ _
  have hxL : ratio_first_second (fun i => algebraMap X.K X.L (w i)) = algebraMap X.K X.L (C.eval_at_gamma c) := by
    rw [← hx1, map_div₀]; rfl
  have hyL : ratio_first_third (fun i => algebraMap X.K X.L (w i)) = algebraMap X.K X.L (C.eval2_at_gamma c) := by
    rw [← hy1, map_div₀]; rfl
  have h_pairing := hG₀.half_module
  rw [hxL, hyL] at h_pairing
  have h_pairing_product := (show full_triple_polynomial_structure _ _ _ from C.affine_open_contains_evaluation_range c).half_module
  rw [show ratio_first_second (fun i => algebraMap X.K X.L (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e (la c) i)) = algebraMap X.K X.L (C.eval_at_gamma c) from
      (map_div₀ _ _ _).symm,
    show ratio_first_third (fun i => algebraMap X.K X.L (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e (la c) i)) = algebraMap X.K X.L (C.eval2_at_gamma c) from
      (map_div₀ _ _ _).symm] at h_pairing_product
  obtain rfl : G₀ = C.G c :=
    map_injective _ (map_injective _ (algebraMap X.F X.convex_closure).injective) (h_pairing.unique_2 h_pairing_product)
  have total_coeff_degree : (C.G c).natDegree = s.σ.degree_param_map_ring_hom_group := (C.affine_open_contains_evaluation_range c).nat_degree_equals_A_degree s.σ.two_le
  rw [total_coeff_degree, hx1, hy1] at hfr
  rw [hx1, hy1] at boolean_component_weight
  rw [hxL, hres] at hxr
  rw [hyL, hres] at hyr
  exact ⟨fun j i => (h_deg j i).1, fun j i => (h_deg j i).2, hfr, hx1 ▸ hprim, hy1 ▸ hy_witness, hxr, hyr, boolean_component_weight⟩

private theorem reduction_data_existence :
    ∃ (e' : Fin (quadratic_in_m_t s.σ.g d) → (X.place l hl).reduction_type) (G : (X.place l hl).kernel_of_derivation_degree_bound_rational_evaluation[X][Y]),
      C.reduction_data_structure_perturbed_var_map_bounds hl (C.pair l).1 e' G := by
  obtain ⟨e', G, -, coroot_commutes_with_other_e, hG, -, -⟩ := C.setoid_ker_on_subset l hl
  exact ⟨e', G, C.distance_is_little_o he hl _ coroot_commutes_with_other_e hG⟩

theorem valuation_membership_property_perturbed_var_map_bounds : (C.build_frame (.inl (C.pair l).1)).valuation_subring_condition_Frame l
    ((X.place l hl).reduction.W.comap (algebraMap X.K X.L)) (C.eval2_at_gamma (C.pair l).1) (C.G (C.pair l).1) := by
  obtain ⟨e', G, hr⟩ := C.reduction_data_existence he hl
  have intertwining_structured_decomposition_partition_3 : transcendental_pair_structure (C.eval_at_gamma (C.pair l).1) (C.eval2_at_gamma (C.pair l).1) (C.G (C.pair l).1) :=
    (C.affine_open_contains_evaluation_range _).poly_c_g_satisfies_condition
  have total_coeff_degree : (C.G (C.pair l).1).natDegree = s.σ.degree_param_map_ring_hom_group := (C.affine_open_contains_evaluation_range _).nat_degree_equals_A_degree s.σ.two_le
  have hfd : (C.build_frame (.inl (C.pair l).1)).intermediate_bound = s.σ.degree_param_map_ring_hom_group := intertwining_structured_decomposition_partition_3.natDegree_eq.symm.trans total_coeff_degree
  refine ⟨intertwining_structured_decomposition_partition_3, fun a ha => ?_, hr.isPrimitive.mem, hr.eval_in_reduction_set, fun A hA hW j => ?_, ?_⟩
  · rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply]
    exact ((X.place l hl).liesOver a).2 ha
  · intro i
    have hA' : A.degree < s.σ.degree_param_map_ring_hom_group :=
      degree_le_natDegree.trans_lt (by exact_mod_cast hfd ▸ hA)
    exact ((X.place l hl).liesOver _).1 ((hr.homogeneous_system_solution_existence.aeval_aeval_mem_W_algebra_map_iff hA').1 hW j i)
  · rw [ValuationSubring.mem_comap, map_inv₀, extension_data_valuation_ring_integral_closure.mem_ring_iff_val_le_one, map_inv₀]
    change ((X.place l hl).reduction.valuation_map_derivation_preserves_valuation_lt_one_group (algebraMap X.K X.L (C.derivative_aeval_at_gamma (C.pair l).1)))⁻¹ ≤ 1
    rw [hr.valuation_map_eq_one, inv_one]

omit he in
private theorem frame_preserves_aeval {F K : Type} [Field F] [Field K] [Algebra F K] {η : Frame F K} {y : K}
    (hy : η.is_integral_over_adjoin y) (P : F[X][Y]) : η.is_integral_over_adjoin (aevalAeval η.T y P) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact IsIntegral.add hp hq
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, aevalAeval_C, aevalAeval_Y]
    refine IsIntegral.mul ?_ (IsIntegral.pow hy n)
    have h : aeval η.T a ∈ Algebra.adjoin F {η.T} := by
      rw [Algebra.adjoin_singleton_eq_range_aeval]
      exact ⟨a, rfl⟩
    exact (isIntegral_algebraMap : IsIntegral _ (algebraMap (Algebra.adjoin F {η.T}) K ⟨_, h⟩))

include hl in
theorem coefficient_membership_in_set :
    C.zeta_map (.inl (C.pair l).1) ∈ (C.build_frame (.inl (C.pair l).1)).padic_integral_closure l := by
  obtain ⟨e', G, hr⟩ := C.reduction_data_existence he hl
  have hg := C.valuation_membership_property_perturbed_var_map_bounds he hl
  refine hg.element_in_set_via_relation (IsIntegral.pow (frame_preserves_aeval (Frame.integral_extension_element_satisfies_bounded_holomorphic hg.relation_implies_membership_dup)
    _) _) ?_
  refine pow_mem ?_ _
  rw [ValuationSubring.mem_comap, extension_data_valuation_ring_integral_closure.mem_ring_iff_val_le_one]
  exact hr.valuation_map_eq_one.le

theorem coordinate_evaluation_identity (hT : combined_properties_bundle_structure) (k : ℕ) : (C.build_covering_data hT).valuation_ideal_span (X.core_K_indexed k) k l = X.closure_system_sublattice l hl k := by
  obtain ⟨e', G, hr⟩ := C.reduction_data_existence he hl
  have hc : (C.build_covering_data hT).spectrum_to_set l = {.inl (C.pair l).1} := by simp [build_covering_data, hl]
  have hd := (C.frame_valuation_at_x (.inl (C.pair l).1)).2
  have ha : dual_derivation X.F (C.eval_at_gamma (C.pair l).1) X.x = (dual_derivation X.F X.x (C.eval_at_gamma (C.pair l).1))⁻¹ :=
    eq_inv_of_mul_eq_one_left hd
  have boolean_component_weight : (X.place l hl).reduction.valuation_map_derivation_preserves_valuation_lt_one_group
      (algebraMap X.K X.L (C.derivative_aeval_at_gamma (C.pair l).1 ^ (s.σ.degree_param_map_ring_hom_group * k))) = 1 := by
    rw [map_pow, map_pow, hr.valuation_map_eq_one, one_pow]
  ext u
  have hμ : (C.build_frame (.inl (C.pair l).1)).triv k u =
      u / dual_derivation X.F X.x (C.eval_at_gamma (C.pair l).1) ^ k * C.derivative_aeval_at_gamma (C.pair l).1 ^ (s.σ.degree_param_map_ring_hom_group * k) := by
    change u * (C.zeta_map (.inl (C.pair l).1) * dual_derivation X.F (C.eval_at_gamma (C.pair l).1) X.x) ^ k = _
    rw [ha, zeta_map, mul_pow, ← pow_mul, inv_pow, div_eq_mul_inv]
    ring
  rw [frame_indexing_data.mem_level_set_iff_frame_and_valuation_subring hc (C.valuation_membership_property_perturbed_var_map_bounds he hl) (C.filtration_bound hT k)]
  change u ∈ X.core_K_indexed k ∧ algebraMap X.K X.L ((C.build_frame (.inl (C.pair l).1)).triv k u) ∈ (X.place l hl).reduction.W ↔
    (X.place l hl).reduction.section_membership_condition X.F X.x (X.place l hl).coord k u
  rw [extension_data_valuation_ring_integral_closure.section_condition_independent_of_z X.transcendental (X.place l hl).isPrimitive hr.isPrimitive, hμ, extension_data_valuation_ring_integral_closure.mem_ring_iff_val_le_one, map_mul, map_mul, boolean_component_weight, mul_one,
    ← extension_data_valuation_ring_integral_closure.mem_ring_iff_val_le_one]
  exact ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩

end global_covering_structure

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
