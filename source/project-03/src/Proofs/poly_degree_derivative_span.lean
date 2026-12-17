module
public import Proofs.kernel_valuation_quotient

@[expose] public section

noncomputable section

open valuation_derivation_degree.V IntermediateField
open scoped WithZero

namespace char_p_frobenius_coefficients

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [transcendental_extension_class_valuation_derivation_degree k F]

private theorem degree_sub_poly_degree_equality {W D : derivation_structure_standard_etale_charts k F} (hW : v_degree_decomposition_property W) (P : place_type_measure_minkowski_constructions k F)
    (hD : (W - D + scaled_base_point P).degree < 0) : bounded_dimension (D - scaled_base_point P) + 1 = bounded_dimension D := by
  have existence_special_eigenvector : (scaled_base_point P).degree = 1 := by simp
  have e1 : bounded_dimension (W - D) = 0 := by
    rw [bounded_dimension, negative_degree_divisor_is_bot ?_, finrank_bot]
    rw [map_add, existence_special_eigenvector] at hD
    omega
  have e2 : bounded_dimension (W - (D - scaled_base_point P)) = 0 := by
    rw [bounded_dimension, negative_degree_divisor_is_bot ?_, finrank_bot]
    rwa [sub_sub_eq_add_sub, add_sub_right_comm]
  have h1 := hW D
  have h2 := hW (D - scaled_base_point P)
  rw [e1] at h1
  rw [e2, map_sub, existence_special_eigenvector] at h2
  omega

omit [IsAlgClosed k] [transcendental_extension_class_valuation_derivation_degree k F] in
private theorem eval_eq_neg_deriv_at_root {D : derivation_structure_standard_etale_charts k F} {P : place_type_measure_minkowski_constructions k F} {f : F} (hf : f ∈ bounded_element_submodule D)
    (hP : f ∉ bounded_element_submodule (D - scaled_base_point P)) : P.valuation_log_val f = -D P := by
  have pair_zero_eq_encode_decode_state : f ≠ 0 := by
    rintro rfl
    exact hP (zero_mem _)
  rw [mem_bounded_iff_valuation_lower_bound pair_zero_eq_encode_decode_state] at hf
  by_contra kernel_nonzero
  refine hP ((mem_bounded_iff_valuation_lower_bound pair_zero_eq_encode_decode_state).2 fun Q => ?_)
  by_cases hQ : Q = P
  · subst hQ
    have := hf Q
    simp
    omega
  · simpa [Finsupp.single_apply, Ne.symm hQ] using hf Q

private theorem support_membership_via_shift {D : derivation_structure_standard_etale_charts k F} {P : place_type_measure_minkowski_constructions k F} {f : F} (pair_zero_eq_encode_decode_state : f ≠ 0)
    (h : f ∈ bounded_element_submodule (D - scaled_base_point P)) : P ∈ (monomial_weight k f + D).support := by
  rw [Finsupp.mem_support_iff, Finsupp.add_apply, valuation_of_element]
  have := (mem_bounded_iff_valuation_lower_bound pair_zero_eq_encode_decode_state).1 h P
  simp at this
  omega

theorem exists_nonzero_pair_satisfying_derivative_condition {x : F} (hx : dual_separation_condition k x) {n : ℕ} (hn : 2 ≤ n)
    (hg : 2 ≤ genus_2 k F) :
    ∃ s ∈ def_zsmul_submodule k x n, ∃ s' ∈ def_zsmul_submodule k x n, s ≠ 0 ∧ s' ≠ 0 ∧
      ∀ P : place_type_measure_minkowski_constructions k F, P.valuation_log_val s = -((n : ℤ) • finsupp_valuation k x) P ∨ P.valuation_log_val s' = -((n : ℤ) • finsupp_valuation k x) P := by
  have hW := minimal_polynomial_irreducible_char_p_frobenius_coefficients hx
  obtain ⟨total_coeff_degree, -⟩ := hW.field_extension_degree
  set W := finsupp_valuation k x
  set D : derivation_structure_standard_etale_charts k F := (n : ℤ) • W with hD
  have hneg (P : place_type_measure_minkowski_constructions k F) : (W - D + scaled_base_point P).degree < 0 := by
    have e : (W - D + scaled_base_point P).degree = (1 - (n : ℤ)) * W.degree + 1 := by
      simp [D, map_sub]
      ring
    rw [e, total_coeff_degree]
    have h1 : (2 : ℤ) ≤ n := by exact_mod_cast hn
    have h2 : (2 : ℤ) ≤ genus_2 k F := by exact_mod_cast hg
    nlinarith
  have log_height_div (P : place_type_measure_minkowski_constructions k F) : ¬ bounded_element_submodule D ≤ bounded_element_submodule (D - scaled_base_point P) := fun h => by
    have a := Submodule.finrank_mono h
    have b := degree_sub_poly_degree_equality hW P (hneg P)
    unfold bounded_dimension at b
    omega
  obtain ⟨P₀⟩ := (inferInstance : Nonempty (place_type_measure_minkowski_constructions k F))
  have hbot : bounded_element_submodule D ≠ ⊥ := fun h => log_height_div P₀ (h ▸ bot_le)
  obtain ⟨s, hs, hs0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
  let p : Option (monomial_weight k s + D).support → Submodule k (bounded_element_submodule D) := fun i =>
    i.elim ⊥ fun P => (bounded_element_submodule (D - scaled_base_point P.1)).comap (bounded_element_submodule D).subtype
  have hcov : ⋃ i, (p i : Set (bounded_element_submodule D)) ≠ Set.univ := fun h => by
    obtain ⟨i, hi⟩ := Subspace.exists_eq_top_of_iUnion_eq_univ h
    rcases i with _ | P
    · have : (⟨s, hs⟩ : bounded_element_submodule D) ∈ (⊥ : Submodule k (bounded_element_submodule D)) := by
        simp only [p, Option.elim] at hi
        rw [hi]
        trivial
      exact hs0 (by simpa using this)
    · exact log_height_div P.1 (Submodule.comap_subtype_eq_top.1 hi)
  obtain ⟨v, boolean_component_weight⟩ := (Set.ne_univ_iff_exists_notMem _).1 hcov
  simp only [Set.mem_iUnion, not_exists, SetLike.mem_coe] at boolean_component_weight
  have cons_le_sum_pairs : (v : F) ≠ 0 := fun h => boolean_component_weight none (by simp [p, Subtype.ext_iff, h])
  refine ⟨s, hs, v, v.2, hs0, cons_le_sum_pairs, fun P => ?_⟩
  by_cases h : s ∈ bounded_element_submodule (D - scaled_base_point P)
  · right
    refine eval_eq_neg_deriv_at_root v.2 fun hv' => boolean_component_weight (some ⟨P, support_membership_via_shift hs0 h⟩) ?_
    simpa [p] using hv'
  · exact Or.inl (eval_eq_neg_deriv_at_root hs h)

theorem span_product_equals_set_n_plus_m {x : F} (hx : dual_separation_condition k x) {n m : ℕ} (hn : 2 ≤ n) (hm : n + 2 ≤ m)
    (hg : 2 ≤ genus_2 k F) :
    Submodule.span k (Set.image2 (· * ·) (def_zsmul_submodule k x n : Set F) (def_zsmul_submodule k x m)) = def_zsmul_submodule k x (n + m) := by
  obtain ⟨s, hs, s', hs', hs0, h_derivation_3, h_generic⟩ := exists_nonzero_pair_satisfying_derivative_condition hx hn hg
  have hW := minimal_polynomial_irreducible_char_p_frobenius_coefficients hx
  obtain ⟨total_coeff_degree, -⟩ := hW.field_extension_degree
  set W := finsupp_valuation k x
  have hsum : (m : ℤ) • W + (n : ℤ) • W = ((n + m : ℕ) : ℤ) • W := by
    push_cast
    rw [← add_smul, add_comm (m : ℤ)]
  have h_homogeneous_in_set : bounded_dimension (W - (m : ℤ) • W + (n : ℤ) • W) = 0 := by
    rw [bounded_dimension, negative_degree_divisor_is_bot ?_, finrank_bot]
    have e : (W - (m : ℤ) • W + (n : ℤ) • W).degree = (1 - (m : ℤ) + n) * W.degree := by
      simp [map_sub]
      ring
    rw [e, total_coeff_degree]
    have h1 : (n : ℤ) + 2 ≤ m := by exact_mod_cast hm
    have h2 : (2 : ℤ) ≤ genus_2 k F := by exact_mod_cast hg
    nlinarith
  have key := kernel_add_eq_sup_kernel_map (D := (m : ℤ) • W) (D' := (n : ℤ) • W) hW hs hs' hs0 h_derivation_3 h_generic h_homogeneous_in_set
  rw [hsum] at key
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨a, ha, b, hb, rfl⟩
    have := valuation_set_mul_closed_valuation_derivation_degree ha hb
    rwa [add_comm, hsum] at this
  · change bounded_element_submodule _ ≤ _
    rw [key]
    refine sup_le ?_ ?_
    · rintro _ ⟨b, hb, rfl⟩
      exact Submodule.subset_span ⟨s, hs, b, hb, rfl⟩
    · rintro _ ⟨b, hb, rfl⟩
      exact Submodule.subset_span ⟨s', hs', b, hb, rfl⟩

end char_p_frobenius_coefficients
