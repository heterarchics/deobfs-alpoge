module
public import Proofs.iterate_size_bounds
public import Proofs.trivial_size_measure
public import Proofs.total_degree_preservation
import all Proofs.total_degree_preservation

@[expose] public section

noncomputable section

open entropy_decomposition_determinant valuation_derivation_degree.V char_p_frobenius_coefficients Polynomial IntermediateField Module bounded_height_framework.linear_recurrence_and_polynomial_bounds.witt_vector_length_two bounded_height_framework.V.algebraic_independence_bounding
open scoped WithZero Polynomial.Bivariate

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

variable {s : graph_data_with_weight_condition} {A : Type} [CommRing A] {u : coefficient_data s A} {P : pair_data_linear_recurrence_and_polynomial_bounds A} {c c' : s.σ.Γ} {e : ℕ}
  {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {i b : ℕ}
include hG

private theorem size_bound_iterated_growth_linear_recurrence_and_polynomial_bounds_5 {l : ℕ} {Q : A[X][Y]} (hQ : (trivial_size_measure A).half_module.size Q ≤ G^[l] b) :
    total_degree_bound_linear_recurrence_and_polynomial_bounds Q ≤ G^[l + 2] b := by
  have h1 : Q.natDegree ≤ G^[l] b := (trivial_size_measure A).product_ball.natDegree_bounded_by_family hG hQ
  have h2 : (Q.support.sup fun k => (Q.coeff k).natDegree) ≤ G^[l + 1] b := Finset.sup_le fun k _ => by
    have := (trivial_size_measure A).product_ball.coeff_bound_via_house hG hQ k
    rwa [trivial_poly_size_eq_natDegree] at this
  exact hG.c_plus_8_le_C (i := l + 1) (hG.up h1 (by omega)) h2

theorem pair_data_linear_recurrence_and_polynomial_bounds.validity_conditions_ring_homomorphism_compatibility.prime_existence_with_valuation_bound (h : P.validity_conditions_ring_homomorphism_compatibility u c c' e) (he₀ : 0 < e) (he : e ≤ G^[i] b)
    (hs : s.model_bounded (G^[i] b)) (hu : u.model_bounded (trivial_size_measure A) (G^[i] b)) (hP : P.model_bounded (trivial_size_measure A) (G^[i] b)) :
    ∃ k ≤ G^[i + 50] b, ∀ (p : ℕ) [Fact p.Prime] (j j' : fiber_index_type s.σ.g) (m : ℕ), j.1.1 * m + j'.1.1 = p + 1 →
      ∃ r ∈ witt_filter_submodule p (P.curry_at_pair u c e) (k * p), ∀ (x : witt_vector_ring_hom p A) (C : core_data_structure u x),
        C.core_family_coeff j j' m = r x := by
  classical
  set N : fiber_index_type s.σ.g → A[X][Y] := fun j => u.index_zero_index_type_constructors_3 c (s.basis j) %ₘ u.eqn_poly c with hN
  have hE := hu.size_bound_size_bound_group_2 hG hs c
  have h_det_nonzero : ∀ j, total_degree_bound_linear_recurrence_and_polynomial_bounds (N j) ≤ G^[i + 20] b := fun j =>
    size_bound_iterated_growth_linear_recurrence_and_polynomial_bounds_5 hG ((trivial_size_measure A).product_ball.valuation_bound_poly_mod_iterated hG (hu.size_bound_size_bound_group_3 hG hs c (s.basis j)) hE)
  have disc_formula : total_degree_bound_linear_recurrence_and_polynomial_bounds (u.eqn_poly c) ≤ G^[i + 20] b := hG.up (size_bound_iterated_growth_linear_recurrence_and_polynomial_bounds_5 hG hE) (by omega)
  have hnum : total_degree_bound_linear_recurrence_and_polynomial_bounds P.num ≤ G^[i + 20] b := hG.up (size_bound_iterated_growth_linear_recurrence_and_polynomial_bounds_5 hG hP.num) (by omega)
  have hden : total_degree_bound_linear_recurrence_and_polynomial_bounds P.den ≤ G^[i + 20] b := hG.up (size_bound_iterated_growth_linear_recurrence_and_polynomial_bounds_5 hG hP.den) (by omega)
  have hpc : total_degree_bound_linear_recurrence_and_polynomial_bounds P.poly_ring_2 ≤ G^[i + 20] b := hG.up (size_bound_iterated_growth_linear_recurrence_and_polynomial_bounds_5 hG hP.poly_ring_2) (by omega)
  have hwc : total_degree_bound_linear_recurrence_and_polynomial_bounds P.bivariate_poly ≤ G^[i + 20] b :=
    hG.up (size_bound_iterated_growth_linear_recurrence_and_polynomial_bounds_5 hG hP.bivariate_poly) (by omega)
  have hn : P.n.natDegree ≤ G^[i + 20] b := by
    have := hP.poly
    rw [trivial_poly_size_eq_natDegree] at this
    exact hG.up this (by omega)
  have ha : P.a.natDegree ≤ G^[i + 20] b := by
    have := hP.inverse
    rw [trivial_poly_size_eq_natDegree] at this
    exact hG.up this (by omega)
  have hpn : (P.def_pushforward_compose_group ^ e).natDegree ≤ G^[i + 20] b := by
    have := (trivial_size_measure A).product_ball.two_pow_q_le_C hG (hP.size_bound_polynomial_element hG) (hG.up he (by omega))
    rw [trivial_poly_size_eq_natDegree] at this
    exact hG.up this (by omega)
  have moller_column_decomposition : 1 ≤ G^[i + 20] b := hG.lam_ge_1
  have hk : 14 * (G^[i + 20] b * (G^[i + 20] b + 1) ^ 2) + 1 ≤ G^[i + 50] b := by
    have h1 : G^[i + 20] b + 1 ≤ G^[i + 21] b := hG.iterate_succ_strict_growth le_rfl
    have h2 : (G^[i + 20] b + 1) ^ 2 ≤ G^[i + 22] b := by
      rw [sq]
      exact hG.entropy_subadditive h1 h1
    have h3 : G^[i + 20] b * (G^[i + 20] b + 1) ^ 2 ≤ G^[i + 23] b :=
      hG.entropy_subadditive (i := i + 22) (hG.up le_rfl (by omega)) h2
    have h4 : 14 * (G^[i + 20] b * (G^[i + 20] b + 1) ^ 2) ≤ G^[i + 24] b :=
      hG.entropy_subadditive (i := i + 23) (hG.iterate_bound_1000 (i := i + 21) (by norm_num)) h3
    exact hG.up (hG.iterate_succ_strict_growth h4) (by omega)
  generalize G^[i + 20] b = d at h_det_nonzero disc_formula hnum hden hpc hwc hn ha hpn moller_column_decomposition hk
  refine ⟨14 * (d * (d + 1) ^ 2) + 1, hk, fun p _ j j' m hm => ?_⟩
  set Z := P.curry_at_pair u c e with z_def_3
  by_cases kernel_nonzero : IsEmpty (witt_vector_ring_hom p A)
  · exact ⟨0, zero_mem _, fun x => kernel_nonzero.elim x⟩
  have : Nonempty (witt_vector_ring_hom p A) := not_isEmpty_iff.1 kernel_nonzero
  obtain ⟨g, hg0, hg1, hgt⟩ := wit_ring_lift_exists p A
  set Φ := def_filtered_ring_structure p Z with hΦ
  have hZ2 : ∀ {Q : A[X][Y]}, bivariate_coeff_range Q ⊆ bivariate_coeff_range (u.eqn_poly c) ∪ bivariate_coeff_range P.num ∪ bivariate_coeff_range P.den ∪
      bivariate_coeff_range P.poly_ring_2 ∪ bivariate_coeff_range P.bivariate_poly ∪ coeff_range P.n ∪ coeff_range P.a ∪
        coeff_range (P.def_pushforward_compose_group ^ e) ∪ ⋃ i, bivariate_coeff_range (u.index_zero_index_type_constructors_3 c (s.basis i) %ₘ u.eqn_poly c) → bivariate_coeff_range Q ⊆ Z :=
    fun hQ => hQ.trans (Set.subset_insert _ _)
  have jac_det_field : ∀ {q : A[X]}, coeff_range q ⊆ bivariate_coeff_range (u.eqn_poly c) ∪ bivariate_coeff_range P.num ∪ bivariate_coeff_range P.den ∪
      bivariate_coeff_range P.poly_ring_2 ∪ bivariate_coeff_range P.bivariate_poly ∪ coeff_range P.n ∪ coeff_range P.a ∪
        coeff_range (P.def_pushforward_compose_group ^ e) ∪ ⋃ i, bivariate_coeff_range (u.index_zero_index_type_constructors_3 c (s.basis i) %ₘ u.eqn_poly c) → coeff_range q ⊆ Z :=
    fun hQ => hQ.trans (Set.subset_insert _ _)
  have h_z_nonneg : ∀ a ∈ Z, lift_to_power_ring p a ∈ Φ.F d 0 := fun a ha => by
    rw [hΦ, filtered_ring_F_iff]
    exact monotone_in_subset_and_degree subset_rfl (by omega) (generator_mem_filtration_one ha)
  have hZc : ∀ a ∈ Z, (witt_coeff_zero_ring_hom.comp g) a ∈ Φ.F d 0 := fun a ha => by
    rw [RingHom.comp_apply, hg0]
    exact h_z_nonneg a ha
  have h_morphism_eval_2 : ∀ a ∈ Z, g a ∈ (Φ.lifted_filtration_result p).F d 0 := fun a ha => by
    refine filtered_ring_structure_linear_recurrence_and_polynomial_bounds.mem_finite_set_iff_components.2 ⟨by rw [hg0]; exact h_z_nonneg a ha, ?_⟩
    rw [hg1, show ((p : ℤ) * d) = ((p * d : ℕ) : ℤ) by push_cast; ring, hΦ, filtered_ring_F_iff]
    exact monotone_in_subset_and_degree subset_rfl (by nlinarith) (frobenius_image_mem_filtration_p ha)
  set D := P.map_presentation u c e g with hd_def
  have measurable_g : D.G.Monic := (hyperbolic_graph_data.poly_c_is_monic u.core c).map _
  have hm' : D.m.Monic := (h.discriminant_of_polynomial.pad_with_N.pow e).map _
  have hD : D.data_structure_linear_recurrence_and_polynomial_bounds_2 Φ d := by
    refine ⟨filter_degree_preservation_bivariate h_morphism_eval_2 (hZ2 ?_) (by omega), filter_degree_preservation_bivariate h_morphism_eval_2 (hZ2 ?_) (by omega),
      filter_degree_preservation_bivariate h_morphism_eval_2 (hZ2 ?_) (by omega), filter_degree_preservation_univariate hZc (jac_det_field ?_) (by omega),
      filter_degree_preservation_univariate hZc (jac_det_field ?_) (by omega), filter_degree_preservation_univariate hZc (jac_det_field ?_) (by omega),
      filter_degree_preservation_bivariate hZc (hZ2 ?_) (by omega)⟩ <;> intro a ha <;> simp only [Set.mem_union] <;> tauto
  have h_sc_reaches : ∀ i, Φ.data_structure_linear_recurrence_and_polynomial_bounds_2 d ((N i).map (mapRingHom (lift_to_power_ring p))) := fun i =>
    filter_degree_preservation_bivariate h_z_nonneg (hZ2 fun a ha => Set.mem_union_right _ (Set.mem_iUnion.2 ⟨i, ha⟩)) (h_det_nonzero i)
  have hPb : Φ.data_structure_linear_recurrence_and_polynomial_bounds_2 d (P.poly_ring_2.map (mapRingHom (lift_to_power_ring p))) :=
    filter_degree_preservation_bivariate h_z_nonneg (hZ2 fun a ha => by simp only [Set.mem_union]; tauto) (by omega)
  set B := (P.auxiliary_polynomial_linear_recurrence_and_polynomial_bounds u c j j' m (p + 1)).map (mapRingHom (lift_to_power_ring p)) with b_def
  have hB : B ∈ (Φ.half_module d).F (m * (d * (d + 1) ^ 2) + d * (d + 1) ^ 2 + (p + 1) * (d * (d + 1) ^ 2)) 0 := by
    have h1 := (Φ.half_module d).mul_mem ((Φ.half_module d).mul_mem ((Φ.half_module d).beta_pow_bound (h_sc_reaches j).poly_in_finite_set m)
      (h_sc_reaches j').poly_in_finite_set) ((Φ.half_module d).beta_pow_bound hPb.poly_in_finite_set (p + 1))
    rw [b_def, pair_data_linear_recurrence_and_polynomial_bounds.auxiliary_polynomial_linear_recurrence_and_polynomial_bounds, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_pow]
    exact (Φ.half_module d).mem_filtration_monotone h1 (le_of_eq (by push_cast; ring)) (by simp)
  have hr := data_structure_linear_recurrence_and_polynomial_bounds_3.scaled_element_in_ring hD measurable_g hm' hB (p + 1)
  have hp2 := (Fact.out : p.Prime).two_le
  have h_j_lower_bound : 4 ≤ j.1.1 := (Finset.mem_Icc.1 j.1.2).1
  have h4_neg_u : 4 * m ≤ p + 1 := (Nat.mul_le_mul_right m h_j_lower_bound).trans (by omega)
  have hmp : (m : ℤ) + p + 2 ≤ 4 * p := by omega
  have hD0 : (0 : ℤ) ≤ (d : ℤ) * ((d : ℤ) + 1) ^ 2 := by positivity
  have hr' : D.gen_element_of_index_schanuel_main_existence B (p + 1) ∈ Φ.F ((14 * (d * (d + 1) ^ 2) * p : ℕ) : ℤ) 1 := by
    refine Φ.mem_filtration_monotone hr ?_ le_rfl
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right hmp hD0]
  rw [hΦ, filtered_ring_F_iff] at hr'
  refine ⟨D.gen_element_of_index_schanuel_main_existence B (p + 1), monotone_in_subset_and_degree subset_rfl (le_of_eq (by ring)) hr', fun x C => ?_⟩
  rw [h.coefficient_extraction_formula_linear_recurrence_and_polynomial_bounds he₀ C hm]
  set ev := Pi.evalRingHom (fun _ : witt_vector_ring_hom p A => probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) x with homogeneous_form_eval_diophantine_approximation_main_2
  have hz : ev.comp (witt_coeff_zero_ring_hom.comp g) = witt_coeff_zero_ring_hom.comp x.wit_ring_trunc_comp := by
    rw [x.wit_ring_trunc_comp_eq]
    refine RingHom.ext fun a => ?_
    simp [homogeneous_form_eval_diophantine_approximation_main_2, hg0, witt_vector_ring_hom.reduce_element, WittVector.constantCoeff_apply]
  have hgx : (map_data ev).comp g = x.wit_ring_trunc_comp := hgt x
  have rep_zero_witness : D.map_data ev = P.map_presentation u c e x.wit_ring_trunc_comp := by
    simp only [hd_def, data_structure_linear_recurrence_and_polynomial_bounds_3.map_data, pair_data_linear_recurrence_and_polynomial_bounds.map_presentation, map_poly_along_ring_hom, Polynomial.map_map, mapRingHom_comp, hgx, hz]
  have hb_ne_zero : B.map (mapRingHom ev) = (P.auxiliary_polynomial_linear_recurrence_and_polynomial_bounds u c j j' m (p + 1)).map (mapRingHom x.reduce_element) := by
    rw [b_def, Polynomial.map_map, mapRingHom_comp]
    rfl
  change _ = ev (D.gen_element_of_index_schanuel_main_existence B (p + 1))
  rw [data_structure_linear_recurrence_and_polynomial_bounds_3.eval_chart_poly_apply D measurable_g hm' ev B (p + 1), rep_zero_witness, hb_ne_zero]

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
