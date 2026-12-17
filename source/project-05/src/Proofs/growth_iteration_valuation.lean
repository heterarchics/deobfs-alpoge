module
public import Proofs.fast_growing_dependence_bounds

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main
namespace growth_iteration_valuation
open bounded_height_framework.V.algebraic_independence_bounding

variable {G : ℕ → ℕ}

theorem gt_self_of_growth (hG : good_function_structure_probabilistic_independence_bounds G) (b : ℕ) : b < G b := by
  have h1 : b + 2 ≤ (b + 2) ^ (b + 2) := Nat.le_self_pow (by omega) _
  have := hG.2 b
  omega

theorem iterate_monotone_teichmuller_lift_construction_3 (hG : good_function_structure_probabilistic_independence_bounds G) (b : ℕ) {i j : ℕ} (hij : i ≤ j) : G^[i] b ≤ G^[j] b := by
  induction hij with
  | refl => exact le_rfl
  | step _ ih => rw [Function.iterate_succ_apply']; exact ih.trans (gt_self_of_growth hG _).le

theorem iterate_monotone_in_argument (hG : good_function_structure_probabilistic_independence_bounds G) (i : ℕ) {b b' : ℕ} (h : b ≤ b') : G^[i] b ≤ G^[i] b' :=
  hG.1.iterate i h

theorem iterate_growth_bound_growing_function_iteration_bounds (hG : good_function_structure_probabilistic_independence_bounds G) (b i : ℕ) : b + i ≤ G^[i] b := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    have := gt_self_of_growth hG (G^[i] b)
    omega

theorem iterate_monotone_both_args (hG : good_function_structure_probabilistic_independence_bounds G) {i j b b' : ℕ} (hij : i ≤ j) (hb : b ≤ b') : G^[i] b ≤ G^[j] b' :=
  (iterate_monotone_teichmuller_lift_construction_3 hG b hij).trans (iterate_monotone_in_argument hG j hb)

theorem iterate_bound_sum_product (hG : good_function_structure_probabilistic_independence_bounds G) {i b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) :
    x + y ≤ G^[i + 1] b ∧ x * y ≤ G^[i + 1] b := by
  have h2 : (G^[i] b + 2) ^ 2 ≤ (G^[i] b + 2) ^ (G^[i] b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have hG' : (G^[i] b + 2) ^ (G^[i] b + 2) ≤ G^[i + 1] b := by
    rw [Function.iterate_succ_apply']; exact hG.2 _
  have hxy : x * y ≤ G^[i] b * G^[i] b := Nat.mul_le_mul hx hy
  have hsq : (G^[i] b + 2) ^ 2 = G^[i] b * G^[i] b + 4 * G^[i] b + 4 := by ring
  constructor <;> omega

theorem iterate_bound_under_domination {G' : ℕ → ℕ} (left_kernel_of_one_minus_eps : level_relation 1 G G') {i : ℕ} (hi : i ≤ 99) (b : ℕ) : G^[i] b ≤ G' b := by
  have h := left_kernel_of_one_minus_eps.2 b
  simp only [Function.iterate_one, iterated_99_composition] at h
  refine le_trans (iterate_monotone_teichmuller_lift_construction_3 left_kernel_of_one_minus_eps.1 b ?_) h
  have := iterate_growth_bound_growing_function_iteration_bounds left_kernel_of_one_minus_eps.1 b 99
  omega

theorem chain_inequality_real_bound {N C a b A B e q h β H Δ d : ℝ} (hN : 0 ≤ N) (hC : 0 ≤ C) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hh : 0 ≤ h) (hβ : 0 ≤ β) (hH : 0 ≤ H) (hΔ : 1 ≤ Δ) (hd : 0 ≤ d) (he : 0 < e) (hq : 0 < q)
    (h_log_le_transfer : N * e ≤ q) (h1 : N * a + C ≤ A) (h2 : C * d + N * b ≤ B) :
    C * (d + H) + N * (1 / q * h + a * (β + H) + b * Δ) ≤ 1 / e * h + A * (β + H) + B * Δ := by
  have fraction_surj : N * (1 / q * h) ≤ 1 / e * h := by
    rw [show N * (1 / q * h) = N * h / q by ring, show 1 / e * h = h / e by ring, div_le_div_iff₀ hq he]
    nlinarith [mul_nonneg hh (sub_nonneg.2 h_log_le_transfer)]
  have hA : (N * a + C) * (β + H) ≤ A * (β + H) := mul_le_mul_of_nonneg_right h1 (by linarith)
  have hB : (C * d + N * b) * Δ ≤ B * Δ := mul_le_mul_of_nonneg_right h2 (by linarith)
  have h_finrank_bound_5 : C * d ≤ C * d * Δ := le_mul_of_one_le_right (mul_nonneg hC hd) hΔ
  have h_const_map : 0 ≤ C * β := mul_nonneg hC hβ
  nlinarith

end growth_iteration_valuation
end valuation_height_bounds_4.derivation_height_main
