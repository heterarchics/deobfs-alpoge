import Proofs.flat_derivation_extension
import Proofs.frame_derivative_root

namespace bounded_height_framework.reduced_basis_valuation.derivation_extension_lattice_reduction.derivation_lifts_and_valuation_bounds

open bounded_height_framework.reduced_basis_valuation

variable {k F : Type} [Field k] [Field F] [Algebra k F] [alg_closed_char_zero_with_transcendental_ext k F]

private theorem derivation_pow_mul_self (a : Derivation ℤ F F) (z : F) (m : ℕ) :
    a (z ^ m) * z = (m : F) * z ^ m * a z := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    push_cast
    linear_combination z * ih

theorem derivation_preserves_valuation_condition_derivation_lifts_and_valuation_bounds (hL : conjecture_bundle_reduced_basis_valuation) {d : Derivation ℤ k k} {a : Derivation ℤ F F}
    (hl : good_element_condition_growth_sequence_moments d a) (Q : valuation_subring_data_reduced_basis_valuation k F) (hQ : Q.upper_tail_sup 0 (a Q.frame_K_of_other_place)) {f : F} (hf : Q.upper_tail_sup 0 f) :
    Q.upper_tail_sup 0 (a f) := by
  have hz := Q.valuation_uniformizer_val hL.h_val_surjective
  have h1 := (hL.h_derivation_coeff_formula k F Q Q.frame_K_of_other_place a d hz hl).1
  have hmem : a Q.frame_K_of_other_place ∈ Q.R := (hL.valuation_ring_char k F Q _).mpr hQ
  exact (hL.valuation_ring_char k F Q _).mp (h1.mpr hmem f ((hL.valuation_ring_char k F Q f).mpr hf))

theorem derivation_valuation_degree_formula (hL : conjecture_bundle_reduced_basis_valuation) {d : Derivation ℤ k k} {a : Derivation ℤ F F}
    (hl : good_element_condition_growth_sequence_moments d a) (P : valuation_subring_data_reduced_basis_valuation k F) (hP : P.upper_tail_sup 0 (a P.frame_K_of_other_place)) {f : F} (hf : f ≠ 0) {m : ℕ}
    (hm : P.to_fin_conversion f = -m) :
    ∃ r : F, P.upper_tail_sup 0 r ∧ a f = f * (r - (m : F) * (a P.frame_K_of_other_place / P.frame_K_of_other_place)) := by
  have coordinate_satisfies_H := P.valuation_uniformizer_val hL.h_val_surjective
  have norm_nonneg_z : P.frame_K_of_other_place ≠ 0 := P.valuation_uniformizer_is_nonzero hL.h_val_surjective
  have obtain_decomp : P.frame_K_of_other_place ^ m ≠ 0 := pow_ne_zero m norm_nonneg_z
  have hu0 : f * P.frame_K_of_other_place ^ m ≠ 0 := mul_ne_zero hf obtain_decomp
  have add_order_eq_n : P.to_fin_conversion (f * P.frame_K_of_other_place ^ m) = 0 := by
    rw [hL.valuation_log_index_multiplicative_height_valuation_decompositio k F P _ _ hf obtain_decomp, P.valuation_nat_pow_scales hL.valuation_log_index_multiplicative_height_valuation_decompositio norm_nonneg_z, coordinate_satisfies_H, hm]
    ring
  have independent_on_Z : P.upper_tail_sup 0 (f * P.frame_K_of_other_place ^ m) := Or.inr add_order_eq_n.ge
  have hgi : P.upper_tail_sup 0 (f * P.frame_K_of_other_place ^ m)⁻¹ := by
    refine Or.inr ?_
    rw [P.valuation_inv_negates hL.valuation_log_index_multiplicative_height_valuation_decompositio hu0, add_order_eq_n, neg_zero]
  refine ⟨a (f * P.frame_K_of_other_place ^ m) / (f * P.frame_K_of_other_place ^ m), ?_, ?_⟩
  · rw [div_eq_mul_inv]
    have := P.field_valuation_mul hL.valuation_log_index_multiplicative_height_valuation_decompositio (derivation_preserves_valuation_condition_derivation_lifts_and_valuation_bounds hL hl P hP independent_on_Z) hgi
    simpa using this
  · have hu : a (f * P.frame_K_of_other_place ^ m) = f * a (P.frame_K_of_other_place ^ m) + P.frame_K_of_other_place ^ m * a f := by
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    have house_pow_le_pow_house := derivation_pow_mul_self a P.frame_K_of_other_place m
    have v_le_bound_expr : a (f * P.frame_K_of_other_place ^ m) / (f * P.frame_K_of_other_place ^ m) =
        (a f * P.frame_K_of_other_place + f * ((m : F) * a P.frame_K_of_other_place)) / (f * P.frame_K_of_other_place) := by
      rw [div_eq_div_iff hu0 (mul_ne_zero hf norm_nonneg_z)]
      linear_combination (f * P.frame_K_of_other_place) * hu + f ^ 2 * house_pow_le_pow_house
    rw [v_le_bound_expr]
    field_simp
    ring

theorem val_neg_degree_bound (hL : conjecture_bundle_reduced_basis_valuation) {d : Derivation ℤ k k} {a : Derivation ℤ F F}
    (hl : good_element_condition_growth_sequence_moments d a) (P : valuation_subring_data_reduced_basis_valuation k F) (hP : P.upper_tail_sup 0 (a P.frame_K_of_other_place)) {f : F} (hf : f ≠ 0) {m : ℕ}
    (hm : P.to_fin_conversion f = -m) : P.upper_tail_sup (-m - 1) (a f) := by
  obtain ⟨r, hr, he⟩ := derivation_valuation_degree_formula hL hl P hP hf hm
  have norm_nonneg_z : P.frame_K_of_other_place ≠ 0 := P.valuation_uniformizer_is_nonzero hL.h_val_surjective
  have hf' : P.upper_tail_sup (-m) f := Or.inr hm.ge
  have hzi : P.upper_tail_sup (-1) P.frame_K_of_other_place⁻¹ := by
    refine Or.inr ?_
    rw [P.valuation_inv_negates hL.valuation_log_index_multiplicative_height_valuation_decompositio norm_nonneg_z, P.valuation_uniformizer_val hL.h_val_surjective]
  have hm' : P.upper_tail_sup 0 (m : F) := by
    have := P.zero_algebraMap hL.trivial_on_base (m : k)
    simpa using this
  have hl' : P.upper_tail_sup (-1) ((m : F) * (a P.frame_K_of_other_place / P.frame_K_of_other_place)) := by
    rw [div_eq_mul_inv]
    have := P.field_valuation_mul hL.valuation_log_index_multiplicative_height_valuation_decompositio hm' (P.field_valuation_mul hL.valuation_log_index_multiplicative_height_valuation_decompositio hP hzi)
    simpa using this
  have hb : P.upper_tail_sup (-1) (r - (m : F) * (a P.frame_K_of_other_place / P.frame_K_of_other_place)) :=
    P.val_sub_valuation_algebraic_properties_3 hL.valuation_log_index_multiplicative_height_valuation_decompositio hL.multiplicative_to_additive_valuation (P.val_mono_valuation_algebraic_properties_3 (by norm_num) hr) hl'
  rw [he]
  have := P.field_valuation_mul hL.valuation_log_index_multiplicative_height_valuation_decompositio hf' hb
  simpa [sub_eq_add_neg] using this

theorem derivation_valuation_identity_derivation_lifts_and_valuation_bounds (hL : conjecture_bundle_reduced_basis_valuation) {d : Derivation ℤ k k} {a : Derivation ℤ F F}
    (hl : good_element_condition_growth_sequence_moments d a) (P : valuation_subring_data_reduced_basis_valuation k F) (hP : P.upper_tail_sup 0 (a P.frame_K_of_other_place)) {x y : F} (hx : x ≠ 0)
    (hy : y ≠ 0) {m n : ℕ} (hxm : P.to_fin_conversion x = -m) (h_y_pow_ne_zero : P.to_fin_conversion y = -n) :
    P.upper_tail_sup (-(m + n : ℤ)) ((n : F) * y * a x - (m : F) * x * a y) := by
  obtain ⟨r1, hr1, he1⟩ := derivation_valuation_degree_formula hL hl P hP hx hxm
  obtain ⟨r2, norm_inv_two_real_le_one, e2_intertwining⟩ := derivation_valuation_degree_formula hL hl P hP hy h_y_pow_ne_zero
  have fiber_product_construction : (n : F) * y * a x - (m : F) * x * a y = x * y * ((n : F) * r1 - (m : F) * r2) := by
    rw [he1, e2_intertwining]
    ring
  have hxy : P.upper_tail_sup (-(m + n : ℤ)) (x * y) := by
    refine Or.inr ?_
    rw [hL.valuation_log_index_multiplicative_height_valuation_decompositio k F P _ _ hx hy, hxm, h_y_pow_ne_zero]
    omega
  have hn' : P.upper_tail_sup 0 (n : F) := by simpa using P.zero_algebraMap hL.trivial_on_base (n : k)
  have hm' : P.upper_tail_sup 0 (m : F) := by simpa using P.zero_algebraMap hL.trivial_on_base (m : k)
  have hs : P.upper_tail_sup 0 ((n : F) * r1 - (m : F) * r2) :=
    P.val_sub_valuation_algebraic_properties_3 hL.valuation_log_index_multiplicative_height_valuation_decompositio hL.multiplicative_to_additive_valuation (by simpa using P.field_valuation_mul hL.valuation_log_index_multiplicative_height_valuation_decompositio hn' hr1)
      (by simpa using P.field_valuation_mul hL.valuation_log_index_multiplicative_height_valuation_decompositio hm' norm_inv_two_real_le_one)
  rw [fiber_product_construction]
  simpa using P.field_valuation_mul hL.valuation_log_index_multiplicative_height_valuation_decompositio hxy hs

end bounded_height_framework.reduced_basis_valuation.derivation_extension_lattice_reduction.derivation_lifts_and_valuation_bounds
