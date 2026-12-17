module
public import Proofs.computable_height_bound_params

@[expose] public section

noncomputable section
namespace bounded_height_framework.squarefree_value_density_3.equal_sums_powers_main
open Polynomial bounded_height_framework.squarefree_value_density_3

namespace coefficient_majorant_polynomials

private def coeff_wise_le (g G : ℤ[X]) : Prop := ∀ i, |g.coeff i| ≤ G.coeff i

private def nonneg_coeffs_squarefree_value_density_3 (G : ℤ[X]) : Prop := ∀ i, 0 ≤ G.coeff i

private lemma nonneg_coeffs_mul_squarefree_value_density_3 {G H : ℤ[X]} (hG : nonneg_coeffs_squarefree_value_density_3 G) (hH : nonneg_coeffs_squarefree_value_density_3 H) : nonneg_coeffs_squarefree_value_density_3 (G * H) := by
  intro k
  rw [coeff_mul]
  exact Finset.sum_nonneg fun x _ => mul_nonneg (hG _) (hH _)

private lemma coeff_wise_le_mul {g h G H : ℤ[X]} (hg : coeff_wise_le g G) (hh : coeff_wise_le h H) :
    coeff_wise_le (g * h) (G * H) := by
  intro k
  rw [coeff_mul, coeff_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
  rw [abs_mul]
  exact mul_le_mul (hg _) (hh _) (abs_nonneg _) ((abs_nonneg _).trans (hg _))

private lemma coeff_wise_le_add {g h G H : ℤ[X]} (hg : coeff_wise_le g G) (hh : coeff_wise_le h H) :
    coeff_wise_le (g + h) (G + H) := by
  intro k
  rw [coeff_add, coeff_add]
  exact (abs_add_le _ _).trans (add_le_add (hg k) (hh k))

private lemma coeff_wise_le_smul {g G : ℤ[X]} (c : ℤ) (hg : coeff_wise_le g G) : coeff_wise_le (C c * g) (C |c| * G) := by
  intro k
  rw [coeff_C_mul, coeff_C_mul, abs_mul]
  exact mul_le_mul_of_nonneg_left (hg k) (abs_nonneg c)

private lemma coeff_wise_le_pow {g G : ℤ[X]} (hg : coeff_wise_le g G) (hG : nonneg_coeffs_squarefree_value_density_3 G) (n : ℕ) :
    coeff_wise_le (g ^ n) (G ^ n) ∧ nonneg_coeffs_squarefree_value_density_3 (G ^ n) := by
  induction n with
  | zero =>
    refine ⟨fun k => ?_, fun k => ?_⟩ <;>
    · simp only [pow_zero, coeff_one]
      split_ifs <;> simp
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact ⟨coeff_wise_le_mul ih.1 hg, nonneg_coeffs_mul_squarefree_value_density_3 ih.2 hG⟩

private lemma linear_bound_by_W {s : ℤ} {W : ℕ} (hs : |s| ≤ W) :
    coeff_wise_le (X + C s) (X + C (W : ℤ)) ∧ nonneg_coeffs_squarefree_value_density_3 (X + C (W : ℤ)) := by
  refine ⟨fun k => ?_, fun k => ?_⟩
  · simp only [coeff_add, coeff_X, coeff_C]
    split_ifs <;> simp_all
  · simp only [coeff_add, coeff_X, coeff_C]
    split_ifs <;> simp_all

private def majorant_poly (f : ℤ[X]) (W : ℕ) : ℤ[X] :=
  ∑ i ∈ Finset.range (f.natDegree + 1), C |f.coeff i| * (X + C (W : ℤ)) ^ i

private lemma comp_linear_majorant {f : ℤ[X]} {s : ℤ} {W : ℕ} (hs : |s| ≤ W) :
    coeff_wise_le (f.comp (X + C s)) (majorant_poly f W) ∧ nonneg_coeffs_squarefree_value_density_3 (majorant_poly f W) := by
  obtain ⟨hm, hn⟩ := linear_bound_by_W hs
  have hf : f.comp (X + C s) = ∑ i ∈ Finset.range (f.natDegree + 1), C (f.coeff i) * (X + C s) ^ i := by
    conv_lhs => rw [f.as_sum_range_C_mul_X_pow]
    simp [sum_comp]
  rw [hf, majorant_poly]
  induction Finset.range (f.natDegree + 1) using Finset.induction_on with
  | empty => exact ⟨fun k => by simp, fun k => by simp⟩
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    obtain ⟨hp, hq⟩ := coeff_wise_le_pow hm hn a
    refine ⟨coeff_wise_le_add (coeff_wise_le_smul _ hp) ih.1, fun k => ?_⟩
    rw [coeff_add, coeff_C_mul]
    exact add_nonneg (mul_nonneg (abs_nonneg _) (hq k)) (ih.2 k)

private lemma product_comp_majorant {f : ℤ[X]} {S : Finset ℤ} {W : ℕ} (hS : ∀ s ∈ S, |s| ≤ W) :
    coeff_wise_le (prod_nu_pow f S) (majorant_poly f W ^ S.card) := by
  unfold prod_nu_pow
  induction S using Finset.induction_on with
  | empty =>
    intro k
    simp only [Finset.prod_empty, Finset.card_empty, pow_zero, coeff_one]
    split_ifs <;> simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
    have h1 := comp_linear_majorant (f := f) (hS a (Finset.mem_insert_self a t))
    exact coeff_wise_le_mul h1.1 (ih fun s hs => hS s (Finset.mem_insert_of_mem hs))

private lemma coeff_le_eval_one_squarefree_value_density_3 {G : ℤ[X]} (hG : nonneg_coeffs_squarefree_value_density_3 G) (k : ℕ) : G.coeff k ≤ G.eval 1 := by
  rw [eval_eq_sum_range]
  simp only [one_pow, mul_one]
  by_cases hk : k ≤ G.natDegree
  · exact Finset.single_le_sum (fun i _ => hG i) (Finset.mem_range.2 (Nat.lt_succ_of_le hk))
  · rw [coeff_eq_zero_of_natDegree_lt (not_le.1 hk)]
    exact Finset.sum_nonneg fun i _ => hG i

private lemma majorant_eval_one_bound (f : ℤ[X]) (W : ℕ) :
    (majorant_poly f W).eval 1 ≤
      (∑ i ∈ Finset.range (f.natDegree + 1), |f.coeff i|) * (1 + (W : ℤ)) ^ f.natDegree := by
  rw [majorant_poly, eval_finsetSum, Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  simp only [eval_mul, eval_C, eval_pow, eval_add, eval_X]
  refine mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by omega) (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)))
    (abs_nonneg _)

private lemma product_comp_coeff_bound (f : ℤ[X]) {J : ℕ} {S : Finset ℤ} {W : ℕ} (left_kernel_of_one_minus_eps : S.card ≤ J)
    (hS : ∀ s ∈ S, |s| ≤ W) (k : ℕ) :
    |(prod_nu_pow f S).coeff k| ≤
      (max 1 (∑ i ∈ Finset.range (f.natDegree + 1), |f.coeff i|) * (1 + (W : ℤ)) ^ f.natDegree) ^ J := by
  set H := max 1 (∑ i ∈ Finset.range (f.natDegree + 1), |f.coeff i|)
  have hW : (1 : ℤ) ≤ (1 + (W : ℤ)) ^ f.natDegree := one_le_pow₀ (by omega)
  have hB : 1 ≤ H * (1 + (W : ℤ)) ^ f.natDegree := one_le_mul_of_one_le_of_one_le (le_max_left _ _) hW
  have hn := (comp_linear_majorant (f := f) (s := 0) (W := W) (by simp)).2
  have h0 : 0 ≤ (majorant_poly f W).eval 1 :=
    (hn 0).trans (coeff_le_eval_one_squarefree_value_density_3 hn 0)
  refine (product_comp_majorant hS k).trans ((coeff_le_eval_one_squarefree_value_density_3 (coeff_wise_le_pow
    (comp_linear_majorant (f := f) (s := 0) (W := W) (by simp)).1 hn S.card).2 k).trans ?_)
  rw [eval_pow]
  calc (majorant_poly f W).eval 1 ^ S.card ≤ (H * (1 + (W : ℤ)) ^ f.natDegree) ^ S.card :=
        pow_le_pow_left₀ h0 ((majorant_eval_one_bound f W).trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))) _
    _ ≤ _ := pow_le_pow_right₀ hB left_kernel_of_one_minus_eps

private lemma coeff_sum_bound_by_degree_times_height {f : ℤ[X]} {H : ℕ} (hf : ∀ i, |f.coeff i| ≤ (H : ℤ)) :
    max 1 (∑ i ∈ Finset.range (f.natDegree + 1), |f.coeff i|) ≤ (((f.natDegree + 1) * (H + 1) : ℕ) : ℤ) := by
  have hsum : ∑ i ∈ Finset.range (f.natDegree + 1), |f.coeff i| ≤ ((f.natDegree + 1 : ℕ) : ℤ) * (H : ℤ) := by
    calc ∑ i ∈ Finset.range (f.natDegree + 1), |f.coeff i|
        ≤ ∑ _i ∈ Finset.range (f.natDegree + 1), (H : ℤ) := Finset.sum_le_sum fun i _ => hf i
      _ = ((f.natDegree + 1 : ℕ) : ℤ) * (H : ℤ) := by simp
  have h0 : (0 : ℤ) ≤ (f.natDegree : ℤ) := by positivity
  have h1 : (0 : ℤ) ≤ (H : ℤ) := by positivity
  refine max_le ?_ (hsum.trans ?_) <;> push_cast <;> nlinarith

end coefficient_majorant_polynomials

open coefficient_majorant_polynomials in
theorem discriminant_coefficient_log_bound_computable_height_bound_parameters_3 : coefficient_majorant_polynomials := by
  intro f H J hf S W left_kernel_of_one_minus_eps hS k
  set B := max 1 (∑ i ∈ Finset.range (f.natDegree + 1), |f.coeff i|)
  have hk := product_comp_coeff_bound f left_kernel_of_one_minus_eps hS k
  have hB1 : (1 : ℝ) ≤ B := by exact_mod_cast le_max_left _ _
  have h_matrix_action : (B : ℝ) ≤ (((f.natDegree + 1) * (H + 1) : ℕ) : ℝ) := by
    exact_mod_cast coeff_sum_bound_by_degree_times_height hf
  have hW : (1 : ℝ) ≤ 1 + W := by simp
  have house_pow_le_pow_house : (1 : ℝ) ≤ ((B : ℝ) * (1 + W) ^ f.natDegree) ^ J :=
    one_le_pow₀ (one_le_mul_of_one_le_of_one_le hB1 (one_le_pow₀ hW))
  have hmax : max 1 |((prod_nu_pow f S).coeff k : ℝ)| ≤ ((B : ℝ) * (1 + W) ^ f.natDegree) ^ J := by
    refine max_le house_pow_le_pow_house ?_
    rw [← Int.cast_abs]
    exact_mod_cast hk
  calc Real.log (max 1 |((prod_nu_pow f S).coeff k : ℝ)|)
      ≤ Real.log (((B : ℝ) * (1 + W) ^ f.natDegree) ^ J) :=
        Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) hmax
    _ = J * Real.log B + J * f.natDegree * Real.log (1 + W) := by
        rw [Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow]
        ring
    _ ≤ J * Real.log (((f.natDegree + 1) * (H + 1) : ℕ) : ℝ) + J * f.natDegree * Real.log (1 + W) := by
        gcongr

end bounded_height_framework.squarefree_value_density_3.equal_sums_powers_main
