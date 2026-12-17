import Proofs.field_parametrization
import Proofs.transcendence_conjectures

noncomputable section

namespace bounded_height_framework.quartic_invariant_dependence_conjectures

open NumberField IsDedekindDomain Height Module bounded_height_framework.valuation_dichotomy_main bounded_height_framework.valuation_dichotomy_main.Field bounded_height_framework.valuation_derivation_framework bounded_height_framework.valuation_derivation_core

namespace elliptic_curve_membership

theorem combined_construction {K : Type} [Field K] [CharZero K] (F : Subfield K) (x y : K)
    (hP : y ^ 2 = x ^ 3 + x + 2) (h0 : (x ^ 2 + 3 - 2 * y) ^ 2 ∈ F)
    (h1 : (x ^ 2 + 3 + 2 * y) ^ 2 ∈ F) (h2 : -2 * (x + 1) ^ 4 ∈ F) (ht : x + 1 ≠ 0)
    (hq : x ^ 2 + 3 ≠ 0) (hA : (x + 1) ^ 2 + 4 ≠ 0) (hB : (x + 1) ^ 4 + 16 ≠ 0)
    (complexification_tensor_lift : (x - 1) ^ 4 + 8 * (x + 1) ^ 2 ≠ 0)
    (hL2 : (x - 1) ^ 4 + 8 * (x + 1) * (x - 1) ^ 2 + 32 * (x + 1) ^ 2 ≠ 0)
    (pade_approx_main : (x - 1) ^ 4 + 2 * (x + 1) * (x - 1) ^ 2 + 2 * (x + 1) ^ 2 ≠ 0) :
    x ∈ F ∧ y ∈ F := by
  have hQ : ∀ q : ℚ, (q : K) ∈ F := fun q => SubfieldClass.ratCast_mem F q
  have c2 : (2 : K) ∈ F := by exact_mod_cast hQ 2
  have four_element_fin_vector : (4 : K) ∈ F := by exact_mod_cast hQ 4
  have secondary_classification_result : (8 : K) ∈ F := by exact_mod_cast hQ 8
  have h_level7 : (16 : K) ∈ F := by exact_mod_cast hQ 16
  have hw : (x + 1) ^ 4 ∈ F := by
    have e : (x + 1) ^ 4 = -(-2 * (x + 1) ^ 4) / 2 := by ring
    rw [e]; exact F.div_mem (F.neg_mem h2) c2
  have h_factorization : (x ^ 2 + 3) * y ∈ F := by
    have e : (x ^ 2 + 3) * y = ((x ^ 2 + 3 + 2 * y) ^ 2 - (x ^ 2 + 3 - 2 * y) ^ 2) / 8 := by ring
    rw [e]; exact F.div_mem (F.sub_mem h1 h0) secondary_classification_result
  have hm : (x ^ 2 + 3 - 2 * y) ^ 2 * (x ^ 2 + 3 + 2 * y) ^ 2 = (x - 1) ^ 8 := by
    linear_combination (-4 * (2 * (x ^ 2 + 3) ^ 2 - 4 * y ^ 2 - 4 * (x ^ 3 + x + 2))) * hP
  have hz2 : ((x ^ 2 + 3) * y) ^ 2 = (x ^ 2 + 3) ^ 2 * (x ^ 3 + x + 2) := by
    linear_combination (x ^ 2 + 3) ^ 2 * hP
  obtain ⟨W, hW⟩ : ∃ W : K, W = -(x - 1) ^ 2 / (2 * (x + 1)) := ⟨_, rfl⟩
  have hr : (x ^ 2 + 3 - 2 * y) ^ 2 * (x ^ 2 + 3 + 2 * y) ^ 2 / (16 * (x + 1) ^ 4) = W ^ 4 := by
    rw [hm, hW]; field_simp; ring
  have hc : 1 - ((x ^ 2 + 3) * y) ^ 2 / (4 * (x + 1) ^ 4) = 2 * W ^ 3 - 5 * W ^ 2 + 4 * W := by
    rw [hz2, hW]; field_simp; ring
  have h_l_zero : field_lemma_trivial.Lw W ≠ 0 := by
    have e : field_lemma_trivial.Lw W = ((x - 1) ^ 4 + 8 * (x + 1) ^ 2) *
        ((x - 1) ^ 4 + 8 * (x + 1) * (x - 1) ^ 2 + 32 * (x + 1) ^ 2) *
        ((x - 1) ^ 4 + 2 * (x + 1) * (x - 1) ^ 2 + 2 * (x + 1) ^ 2) / (32 * (x + 1) ^ 6) := by
      unfold field_lemma_trivial.Lw; rw [hW]; field_simp; ring
    rw [e]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero complexification_tensor_lift hL2) pade_approx_main)
      (mul_ne_zero (by norm_num) (pow_ne_zero _ ht))
  have h_linear_comb_def : (x ^ 2 + 3 - 2 * y) ^ 2 * (x ^ 2 + 3 + 2 * y) ^ 2 / (16 * (x + 1) ^ 4) ∈ F :=
    F.div_mem (F.mul_mem h0 h1) (F.mul_mem h_level7 hw)
  have hcF : 1 - ((x ^ 2 + 3) * y) ^ 2 / (4 * (x + 1) ^ 4) ∈ F :=
    F.sub_mem F.one_mem (F.div_mem (F.pow_mem h_factorization 2) (F.mul_mem four_element_fin_vector hw))
  have h_w_le_truncation : W ∈ F := by
    rw [field_lemma_trivial.solve_for_w W _ _ hr hc h_l_zero]
    generalize (x ^ 2 + 3 - 2 * y) ^ 2 * (x ^ 2 + 3 + 2 * y) ^ 2 / (16 * (x + 1) ^ 4) = r at h_linear_comb_def
    generalize 1 - ((x ^ 2 + 3) * y) ^ 2 / (4 * (x + 1) ^ 4) = c at hcF
    have shifted_cl_index : (5 : K) ∈ F := by exact_mod_cast hQ 5
    have h_45_in_f : (45 : K) ∈ F := by exact_mod_cast hQ 45
    have h_strict_shrink : (40 : K) ∈ F := by exact_mod_cast hQ 40
    have h_cost_bound_3 : (34 : K) ∈ F := by exact_mod_cast hQ 34
    have h_slope : (64 : K) ∈ F := by exact_mod_cast hQ 64
    refine F.div_mem (F.neg_mem ?_) ?_
    · exact F.sub_mem (F.sub_mem (F.sub_mem (F.mul_mem shifted_cl_index (F.pow_mem hcF 2))
        (F.mul_mem (F.mul_mem four_element_fin_vector hcF) h_linear_comb_def)) (F.mul_mem h_level7 hcF)) (F.mul_mem h_45_in_f h_linear_comb_def)
    · exact F.add_mem (F.add_mem (F.sub_mem (F.mul_mem c2 (F.pow_mem hcF 2))
        (F.mul_mem h_strict_shrink hcF)) (F.mul_mem h_cost_bound_3 h_linear_comb_def)) h_slope
  obtain ⟨a, ha⟩ : ∃ a : K, a = 4 - 2 * W := ⟨_, rfl⟩
  have haF : a ∈ F := by rw [ha]; exact F.sub_mem four_element_fin_vector (F.mul_mem c2 h_w_le_truncation)
  have ha' : a = ((x + 1) ^ 2 + 4) / (x + 1) := by rw [ha, hW]; field_simp; ring
  have kernel_nonzero_3 : a ^ 3 - 8 * a ≠ 0 := by
    have e : a ^ 3 - 8 * a = ((x + 1) ^ 2 + 4) * ((x + 1) ^ 4 + 16) / (x + 1) ^ 3 := by
      rw [ha']; field_simp; ring
    rw [e]; exact div_ne_zero (mul_ne_zero hA hB) (pow_ne_zero _ ht)
  have hX : x + 1 = ((x + 1) ^ 4 + 4 * (a ^ 2 - 4)) / (a ^ 3 - 8 * a) := by
    rw [eq_div_iff kernel_nonzero_3, ha']; field_simp; ring
  have hxF : x ∈ F := by
    have e : x = ((x + 1) ^ 4 + 4 * (a ^ 2 - 4)) / (a ^ 3 - 8 * a) - 1 := by
      rw [← hX]; ring
    rw [e]
    refine F.sub_mem (F.div_mem (F.add_mem hw (F.mul_mem four_element_fin_vector (F.sub_mem (F.pow_mem haF 2) four_element_fin_vector))) ?_)
      F.one_mem
    exact F.sub_mem (F.pow_mem haF 3) (F.mul_mem secondary_classification_result haF)
  refine ⟨hxF, ?_⟩
  have e : y = (x ^ 2 + 3) * y / (x ^ 2 + 3) := by field_simp
  rw [e]
  have matrix_divisibility_implies_subspace_preservation : (3 : K) ∈ F := by exact_mod_cast hQ 3
  exact F.div_mem h_factorization (F.add_mem (F.pow_mem hxF 2) matrix_divisibility_implies_subspace_preservation)

def d : Polynomial ℚ :=
  (Polynomial.X + 1) * (Polynomial.X ^ 2 + 3) * ((Polynomial.X + 1) ^ 2 + 4) *
    ((Polynomial.X + 1) ^ 4 + 16) * ((Polynomial.X - 1) ^ 4 + 8 * (Polynomial.X + 1) ^ 2) *
    ((Polynomial.X - 1) ^ 4 + 8 * (Polynomial.X + 1) * (Polynomial.X - 1) ^ 2 +
      32 * (Polynomial.X + 1) ^ 2) *
    ((Polynomial.X - 1) ^ 4 + 2 * (Polynomial.X + 1) * (Polynomial.X - 1) ^ 2 +
      2 * (Polynomial.X + 1) ^ 2)

end elliptic_curve_membership

theorem elliptic_curve_membership : exists_nonzero_polynomial_d := by
  refine ⟨elliptic_curve_membership.d, ?_, ?_⟩
  · intro h
    have := congrArg (Polynomial.eval 0) h
    norm_num [elliptic_curve_membership.d] at this
  · rintro K _ _ F ⟨x, y⟩ hP hd hF
    simp only [elliptic_curve_membership.d, map_mul, map_add, map_sub, map_pow, Polynomial.aeval_X,
      map_ofNat, map_one] at hd
    simp only [mul_ne_zero_iff] at hd
    obtain ⟨⟨⟨⟨⟨⟨ht, hq⟩, hA⟩, hB⟩, complexification_tensor_lift⟩, hL2⟩, pade_approx_main⟩ := hd
    have h0 := hF 0
    have h1 := hF 1
    have h2 := hF 2
    simp only [curve_point_to_tuple, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.tail_cons] at h0 h1 h2
    exact elliptic_curve_membership.combined_construction F x y hP h0 h1 h2 ht hq hA hB complexification_tensor_lift hL2 pade_approx_main

end bounded_height_framework.quartic_invariant_dependence_conjectures
