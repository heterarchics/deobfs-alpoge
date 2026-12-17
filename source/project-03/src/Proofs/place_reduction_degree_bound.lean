module
public import Proofs.global_covering_bounds
public import Proofs.valuation_polynomial_lift
public import Proofs.separating_transcendence_section
public import Proofs.transcendence_basis_discriminant

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module diophantine_approximation_height_bounds Polynomial IntermediateField valuation_derivation_degree.V char_p_frobenius_coefficients
open scoped Polynomial.Bivariate

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

theorem geometric_setup_linear_recurrence_and_polynomial_bounds.place_reduction_degree_bound {g d c : ℕ} {X : geometric_setup_linear_recurrence_and_polynomial_bounds g d} (hX : X.coprime_to_exceptional_primes c)
    {l : HeightOneSpectrum (𝓞 X.F)} (hl : l ∉ X.S) : char_not_divides_up_to_c (X.place l hl).kernel_of_derivation_degree_bound_rational_evaluation c := by
  intro i hi hic h0
  have complex_sign_to_zmod2 : ∀ a : X.F, a ≠ 0 → l.valuation X.F a = 1 → (X.place l hl).reduction.valuation_map_derivation_preserves_valuation_lt_one_group (algebraMap X.F X.L a) = 1 := by
    intro a ha boolean_component_weight
    have hmem : algebraMap X.F X.L a ∈ (X.place l hl).reduction.W := ((X.place l hl).liesOver a).2 boolean_component_weight.le
    have hinv : algebraMap X.F X.L a⁻¹ ∈ (X.place l hl).reduction.W :=
      ((X.place l hl).liesOver a⁻¹).2 (by rw [map_inv₀, boolean_component_weight, inv_one])
    have hu : IsUnit (⟨algebraMap X.F X.L a, hmem⟩ : (X.place l hl).reduction.W) :=
      isUnit_iff_exists_inv.2 ⟨⟨_, hinv⟩, Subtype.ext (by simp; exact mul_inv_cancel₀ ((_root_.map_ne_zero _).2 ha))⟩
    exact ((X.place l hl).reduction.W.valuation_eq_one_iff _).1 hu
  have boolean_component_weight : l.valuation X.F (i : X.F) = 1 := by
    have := (HeightOneSpectrum.valuation_eq_one_iff_notMem (K := X.F) (v := l)).2 (hX l hl i hi hic)
    simpa using this
  have h1 := complex_sign_to_zmod2 (i : X.F) (Nat.cast_ne_zero.2 hi.ne') boolean_component_weight
  rw [map_natCast, ← extension_data_valuation_ring_integral_closure.residue_nonzero_iff_val_eq_one] at h1
  apply h1
  have hn : (X.place l hl).reduction.reduce_element (i : X.L) = i := by
    have h := (X.place l hl).reduction.coeff_coe_subtype (i : (X.place l hl).reduction.W)
    rw [map_natCast] at h
    simpa using h
  rw [hn, ← map_natCast (algebraMap (X.place l hl).kernel_of_derivation_degree_bound_rational_evaluation (X.place l hl).reduction_type), h0, map_zero]

theorem geometric_setup_linear_recurrence_and_polynomial_bounds.place_reduction_existence {g d : ℕ} {X : geometric_setup_linear_recurrence_and_polynomial_bounds g d} {J : ℝ}
    {e : Fin (quadratic_in_m_t g d) → X.K} (he : X.generating_condition_with_local J e) {l : HeightOneSpectrum (𝓞 X.F)} (hl : l ∉ X.S)
    {la : bounded_by_Q g d} {rank_bound_condition_rank_bound_group_action : (X.place l hl).kernel_of_derivation_degree_bound_rational_evaluation[X][Y]}
    (hG : full_triple_polynomial_structure (((4 : ℕ) : ℤ) • finsupp_valuation (X.place l hl).kernel_of_derivation_degree_bound_rational_evaluation
      ((X.place l hl).reduction.reduce_element (algebraMap X.K X.L (X.place l hl).coord)))
      (triple_weighted_sum_linear_recurrence_and_polynomial_bounds (fun a => (X.place l hl).reduction.reduce_element
        (algebraMap X.K X.L (e a / dual_derivation X.F X.x (X.place l hl).coord ^ 4))) la) rank_bound_condition_rank_bound_group_action) :
    ∃ G, X.good_polynomial_condition_diophantine_approximation_bounds_5 e la G := by
  classical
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
  have triple_weighted_sum_in_core : ∀ i, triple_weighted_sum_linear_recurrence_and_polynomial_bounds e la i ∈ X.core_K_indexed 4 := fun i => by
    simp only [triple_weighted_sum_linear_recurrence_and_polynomial_bounds, weighted_sum_eval_linear_recurrence_and_polynomial_bounds]
    exact Submodule.sum_mem _ fun a _ => by rw [← nsmul_eq_mul]; exact nsmul_mem (cone_witt_cond a) _
  set s : Fin 3 → X.K := fun i => triple_weighted_sum_linear_recurrence_and_polynomial_bounds e la i / dual_derivation X.F X.x (X.place l hl).coord ^ 4 with hs
  have h_indep_3 : ∀ i, algebraMap X.K X.L (s i) =
      weighted_sum_eval_linear_recurrence_and_polynomial_bounds (fun a => algebraMap X.K X.L (e a / dual_derivation X.F X.x (X.place l hl).coord ^ 4)) (la i) := fun i => by
    simp only [hs, triple_weighted_sum_linear_recurrence_and_polynomial_bounds, weighted_sum_eval_linear_recurrence_and_polynomial_bounds, Finset.sum_div, mul_div_assoc, map_sum, map_mul, map_natCast]
  have h_log_sum_bound_2 : ∀ i, algebraMap X.K X.L (s i) ∈ (X.place l hl).reduction.W := fun i => by
    rw [h_indep_3]; exact (extension_data_valuation_ring_integral_closure.valuation_preserves_construction euler_eval_in_span _).1
  have hsL : ∀ i, algebraMap X.K X.L (s i) ∈
      bounded_element_submodule (((4 : ℕ) : ℤ) • finsupp_valuation X.convex_closure (algebraMap X.K X.L (X.place l hl).coord)) := fun i =>
    (extension_data_valuation_ring_integral_closure.section_equiv_under_division (k := X.convex_closure) (L := X.L) hx
      (extension_data_valuation_ring_integral_closure.separating_element_data.transcendental_from_separating_element X.F hz) (n := 4)).2 (triple_weighted_sum_in_core i)
  have hres : (fun i => (X.place l hl).reduction.reduce_element (algebraMap X.K X.L (s i))) =
      triple_weighted_sum_linear_recurrence_and_polynomial_bounds (fun a => (X.place l hl).reduction.reduce_element
        (algebraMap X.K X.L (e a / dual_derivation X.F X.x (X.place l hl).coord ^ 4))) la := funext fun i => by
    rw [h_indep_3, (extension_data_valuation_ring_integral_closure.valuation_preserves_construction euler_eval_in_span _).2]
    rfl
  have hA : (((4 : ℕ) : ℤ) • finsupp_valuation X.convex_closure (algebraMap X.K X.L (X.place l hl).coord)).mapDomain sp =
      ((4 : ℕ) : ℤ) • finsupp_valuation (X.place l hl).kernel_of_derivation_degree_bound_rational_evaluation
        ((X.place l hl).reduction.reduce_element (algebraMap X.K X.L (X.place l hl).coord)) := by
    rw [Finsupp.mapDomain_smul, homogeneous_submodule_as_span.map_domain_compatibility cone_satisfaction_2 hz]
  have hc : full_triple_polynomial_structure ((((4 : ℕ) : ℤ) • finsupp_valuation X.convex_closure (algebraMap X.K X.L (X.place l hl).coord)).mapDomain sp)
      (fun i => (X.place l hl).reduction.reduce_element (algebraMap X.K X.L (s i))) rank_bound_condition_rank_bound_group_action := by
    rw [hA, hres]
    exact hG
  obtain ⟨G₀, hG₀, -⟩ := homogeneous_submodule_as_span.three_element_lift_char_zero X.F hsL h_log_sum_bound_2 hc
  have hxs := transcendental_implies_valuation_condition X.convex_closure X.L hx
  have hw : algebraMap X.K X.L (dual_derivation X.F X.x (X.place l hl).coord) ≠ 0 :=
    (_root_.map_ne_zero _).2 hD
  obtain ⟨hm, -, -⟩ := hG₀.le_mul_right_mono (pow_ne_zero 4 hw)
  have log_height_division_bound : ((4 : ℕ) : ℤ) • finsupp_valuation X.convex_closure (algebraMap X.K X.L (X.place l hl).coord) -
      monomial_weight X.convex_closure (algebraMap X.K X.L (dual_derivation X.F X.x (X.place l hl).coord) ^ 4) = X.scaled_generator_x := by
    rw [geometric_setup_linear_recurrence_and_polynomial_bounds.scaled_generator_x, additive_char_p_frobenius_coefficients_2 hxs hz.isSeparating, ← commutes_with_algebra_map_linear_recurrence_and_polynomial_bounds X.convex_closure X.L hx,
      ← zpow_natCast, valuation_pow_valuation_derivation_degree]
    simp only [smul_add, Nat.cast_ofNat]
    abel
  have h_sum_elim_eq : (fun j => algebraMap X.K X.L (s j) * algebraMap X.K X.L (dual_derivation X.F X.x (X.place l hl).coord) ^ 4) =
      triple_weighted_sum_linear_recurrence_and_polynomial_bounds (fun a => algebraMap X.K X.L (e a)) la := funext fun j => by
    rw [← geometric_setup_linear_recurrence_and_polynomial_bounds.commutes_with_algebra_map_diophantine_approximation_bounds_5_4, hs, ← map_pow (algebraMap X.K X.L), ← map_mul (algebraMap X.K X.L),
      div_mul_cancel₀ _ (pow_ne_zero 4 hD)]
  rw [log_height_division_bound, h_sum_elim_eq] at hm
  obtain ⟨G, -, hG'⟩ := geometric_setup_linear_recurrence_and_polynomial_bounds.good_polynomial_lifting hm
  exact ⟨G, hG'⟩

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
