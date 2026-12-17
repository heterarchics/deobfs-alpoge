module
public import Proofs.valuation_approximation_transcendental
public import Proofs.valuation_linear_recurrence
public import Proofs.valuation_polynomial_roots
public import Proofs.transition_function_properties

@[expose] public section

noncomputable section

open Polynomial IntermediateField Module valuation_derivation_degree.V char_p_frobenius_coefficients
open scoped Polynomial.Bivariate

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

section Closed

variable {k L : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L] [transcendental_extension_class_valuation_derivation_degree k L]

omit [IsAlgClosed k] [transcendental_extension_class_valuation_derivation_degree k L] in
theorem place_type_measure_minkowski_constructions.valuation_div_brunn_minkowski_lattice (P : place_type_measure_minkowski_constructions k L) {f g : L} (hf : f ≠ 0) (hg : g ≠ 0) : P.valuation_log_val (f / g) = P.valuation_log_val f - P.valuation_log_val g := by
  rw [div_eq_mul_inv, P.valuation_mul_brunn_minkowski_lattice hf (inv_ne_zero hg), ← zpow_neg_one, place_type_measure_minkowski_constructions.valuation_pow_additive_valuation_derivation_degree]
  ring

omit [IsAlgClosed k] [transcendental_extension_class_valuation_derivation_degree k L] in
theorem place_type_measure_minkowski_constructions.valuation_pow_linear_recurrence_and_polynomial_bounds (P : place_type_measure_minkowski_constructions k L) (f : L) (m : ℕ) : P.valuation_log_val (f ^ m) = m * P.valuation_log_val f := by
  rw [← zpow_natCast, place_type_measure_minkowski_constructions.valuation_pow_additive_valuation_derivation_degree]

omit [IsAlgClosed k] [transcendental_extension_class_valuation_derivation_degree k L] in
theorem le_finsum_of_finsupp {D : derivation_structure_standard_etale_charts k L} (hD : 0 ≤ D) (P : place_type_measure_minkowski_constructions k L) : D P ≤ D.degree := by
  classical
  rw [Finsupp.degree_apply]
  by_cases hP : P ∈ D.support
  · exact Finset.single_le_sum (fun Q _ => hD Q) hP
  · rw [Finsupp.notMem_support_iff.1 hP]
    exact Finset.sum_nonneg fun Q _ => hD Q

theorem valuation_bound_for_divisor_section {D : derivation_structure_standard_etale_charts k L} (hD : 0 ≤ D) {f : L} (hf : f ≠ 0) (h : f ∈ bounded_element_submodule D) (P : place_type_measure_minkowski_constructions k L) :
    P.valuation_log_val f ≤ D.degree := by
  have h0 := le_finsum_of_finsupp ((mem_divisor_module_iff hf).1 h) P
  rw [map_add, valuation_degree_zero, zero_add, Finsupp.add_apply, valuation_of_element] at h0
  have h1 : 0 ≤ D P := by simpa using hD P
  linarith

theorem valuation_bound_aeval_polynomial {x y : L} (hx : Transcendental k x) (hy : y ∈ bounded_element_submodule (monomial_weight k x)⁻) {m : ℕ} {q : k[X][Y]}
    (hq : poly_degree_le m q) (h0 : aevalAeval x y q ≠ 0) (P : place_type_measure_minkowski_constructions k L) :
    P.valuation_log_val (aevalAeval x y q) ≤ m * finrank k⟮x⟯ L := by
  have h := valuation_bound_for_divisor_section (smul_nonneg (Int.natCast_nonneg m) (negPart_nonneg _)) h0
    (aeval_preserves_valuation_ball hx.ne_zero hy hq) P
  rwa [map_zsmul, transcendental_negative_degree hx, smul_eq_mul] at h

theorem derivative_product_identity {A : derivation_structure_standard_etale_charts k L} {s s' : Fin 3 → L} {G G' : k[X][Y]} (h : full_triple_polynomial_structure A s G)
    (h' : full_triple_polynomial_structure A s' G') {P : place_type_measure_minkowski_constructions k L} (hP : valuation_derivative_bound_linear_recurrence_and_polynomial_bounds (ratio_first_second s) (ratio_first_third s) G P)
    (hP' : valuation_derivative_bound_linear_recurrence_and_polynomial_bounds (ratio_first_second s') (ratio_first_third s') G' P) :
    P.1 (aevalAeval (ratio_first_second s) (ratio_first_third s) (derivative G) *
      (s' 0 / s 0 * aevalAeval (ratio_first_second s) (ratio_first_third s) (derivative G)) ^ 2 * dual_derivation k (ratio_first_second s) (ratio_first_second s')) = 1 := by
  have e0 := (h.valuation_bound_iff_condition P).1 hP.1
  have h_nsmul_succ := (h'.valuation_bound_iff_condition P).1 hP'.1
  have hr : P.1 (s' 0 / s 0) = 1 := by
    rw [map_div₀, e0, h_nsmul_succ]
    exact div_self WithZero.exp_ne_zero
  have hsep := h.coordinate_field_transcendental_separable
  have h_separation_bound := h'.coordinate_field_transcendental_separable
  have one_le_I1 := hP.implies_zero_linear_recurrence_and_polynomial_bounds h.half_module.monic h.half_module.aeval_eq_zero h.half_module.adjoin_conjugate_ranges_is_top
  have three_le_two_pow_I1 := hP'.implies_zero_linear_recurrence_and_polynomial_bounds h'.half_module.monic h'.half_module.aeval_eq_zero h'.half_module.adjoin_conjugate_ranges_is_top
  have u1 := right_ne_zero_of_mul_eq_one (transition_unit_inverse hsep P)
  have primrec_snd_unpair := right_ne_zero_of_mul_eq_one (transition_unit_inverse h_separation_bound P)
  have hc := tangent_vector_chain_rule (underlying_element_is_tangent_vector P) hsep (ratio_first_second s')
  have kernel_nonzero : dual_derivation k (ratio_first_second s) (ratio_first_second s') ≠ 0 := fun h0 => primrec_snd_unpair (by rw [hc, h0, mul_zero])
  have ho := P.valuation_mul_brunn_minkowski_lattice u1 kernel_nonzero
  rw [← hc] at ho
  unfold valuation_via_derivation at one_le_I1 three_le_two_pow_I1
  have hd : P.1 (dual_derivation k (ratio_first_second s) (ratio_first_second s')) = 1 := by
    rw [P.v_as_polynomial_in_V kernel_nonzero, show P.valuation_log_val (dual_derivation k (ratio_first_second s) (ratio_first_second s')) = 0 by omega, neg_zero, WithZero.exp_zero]
  rw [map_mul, map_mul, map_pow, map_mul, hP.2, hr, hd]
  simp

end Closed

section Descent

variable {F K : Type} (k L : Type) [Field F] [Field K] [Field k] [Field L] [Algebra F K] [Algebra F k]
  [Algebra K L] [Algebra k L] [Algebra F L] [IsScalarTower F K L] [IsScalarTower F k L] [IsAlgClosed k] [transcendental_extension_class_valuation_derivation_degree k L]
  [Algebra.IsPushout F K k L] [IsGalois F k] [CharZero F]

private theorem root_of_monic_integral_is_integral_linear_recurrence_and_polynomial_bounds {R E : Type*} [CommRing R] [Field E] [Algebra R E] {p : E[X]}
    (hp : p.Monic) (hc : ∀ i, IsIntegral R (p.coeff i)) {v : E} (boolean_component_weight : p.eval₂ (RingHom.id E) v = 0) :
    IsIntegral R v := by
  obtain ⟨q, hq, -, int_to_mv_polynomial_map⟩ := lifts_and_natDegree_eq_and_monic (f := algebraMap (integralClosure R E) E)
    ((lifts_iff_coeff_lifts p).2 fun n => ⟨⟨_, hc n⟩, rfl⟩) hp
  rw [← hq, eval₂_map, RingHom.id_comp] at boolean_component_weight
  exact isIntegral_trans v ⟨q, int_to_mv_polynomial_map, boolean_component_weight⟩

theorem integral_from_valuation_comparison {z u : K} (hz : Transcendental F z)
    (h : ∀ P : place_type_measure_minkowski_constructions k L, 0 ≤ P.valuation_log_val (algebraMap K L z) → 0 ≤ P.valuation_log_val (algebraMap K L u)) :
    IsIntegral (Algebra.adjoin F {z}) u := by
  set R := Algebra.adjoin F {z}
  have hR : ∀ y ∈ Algebra.adjoin k {algebraMap K L z}, IsIntegral R y := by
    intro y hy
    induction hy using Algebra.adjoin_induction with
    | mem y hy =>
      rw [Set.mem_singleton_iff.1 hy]
      exact isIntegral_algebraMap (R := R) (x := (⟨z, Algebra.self_mem_adjoin_singleton F z⟩ : R))
    | algebraMap c =>
      exact ((Algebra.IsIntegral.isIntegral (R := F) c).map (IsScalarTower.toAlgHom F k L)).tower_top
    | add _ _ _ _ h1 h2 => exact h1.add h2
    | mul _ _ _ _ h1 h2 => exact h1.mul h2
  obtain ⟨p, pm, hp⟩ := (integral_iff_valuation_nonneg (transcendental_implies_valuation_condition k L hz) _).2 h
  have hu : IsIntegral R (algebraMap K L u) :=
    root_of_monic_integral_is_integral_linear_recurrence_and_polynomial_bounds
      (pm.map (algebraMap (Algebra.adjoin k {algebraMap K L z}) L))
      (fun i => by rw [coeff_map]; exact hR (p.coeff i : L) (p.coeff i).2)
      (by rw [eval₂_map, RingHom.id_comp]; exact hp)
  exact (isIntegral_algHom_iff (IsScalarTower.toAlgHom R K L) (algebraMap K L).injective).1 hu

end Descent

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
