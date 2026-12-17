module
public import Proofs.conductor_height_conjectures
public import Proofs.abc_szpiro_equivalence
public import Proofs.abc_inequality_variant
public import Proofs.height_function_bounds
public import Proofs.weierstrass_discriminant_bound
public import Proofs.discriminant_radical_factorization
public import Proofs.divisor_count_bound

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds Real

private theorem implies_from_valuation_height_bounds_5_10 {ε K : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 5) (hK : 1 ≤ K)
    (h : abc_inequality ε K) : curve_coefficient_bound_via_hall ε K :=
  height_main_theorem_valuation_height_bounds_5 ε K hε hε' hK weierstrass_bounded_sixth_power_divisor
    (abc_conjecture_implies_hall_with_radical ε K hε hε' hK (main_abc_result ε K h))

private theorem monotone_in_a_valuation_height_bounds_5 {ε K : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 5) (hK : 1 ≤ K) {a b : ℕ}
    (hab : a ≤ b) :
    height_bound_expression_valuation_height_bounds_5 ε K a ≤ height_bound_expression_valuation_height_bounds_5 ε K b := by
  have he : 0 ≤ 1 / (2 * (1 - 5 * ε)) := by
    have : 0 < 2 * (1 - 5 * ε) := by linarith
    positivity
  have hab' : (a : ℝ) ≤ b := by exact_mod_cast hab
  have h_radical_pos : (0 : ℝ) ≤ 36 * (a : ℝ) := by positivity
  unfold height_bound_expression_valuation_height_bounds_5
  gcongr

private theorem positive_valuation_height_bounds_5_3 {ε K : ℝ} (hK : 1 ≤ K) {a : ℕ} (ha : 1 ≤ a) :
    0 < height_bound_expression_valuation_height_bounds_5 ε K a := by
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have : 0 < K * (36 * (a : ℝ)) ^ (1 + ε) :=
    mul_pos (by linarith) (rpow_pos_of_pos (by positivity) _)
  unfold height_bound_expression_valuation_height_bounds_5
  positivity

private theorem twelve_power_formula {ε K : ℝ} (hε' : ε < 1 / 5) (hK : 1 ≤ K) (a : ℕ) :
    height_bound_expression_valuation_height_bounds_5 ε K a ^ 12 = 6 ^ 12 * (K * (36 * (a : ℝ)) ^ (1 + ε)) ^ (6 / (1 - 5 * ε)) := by
  have hX : 0 ≤ K * (36 * (a : ℝ)) ^ (1 + ε) :=
    mul_nonneg (by linarith) (rpow_nonneg (by positivity) _)
  have kernel_nonzero : (1 - 5 * ε) ≠ 0 := by linarith
  rw [height_bound_expression_valuation_height_bounds_5, mul_pow, ← rpow_natCast (_ ^ _), ← rpow_mul hX]
  congr 2
  push_cast
  field_simp
  ring

private theorem log_formula_valuation_height_bounds_5 {ε K : ℝ} (hK : 1 ≤ K) {a : ℕ} (ha : 1 ≤ a) :
    log (height_bound_expression_valuation_height_bounds_5 ε K a) =
      log 6 + (log K + (1 + ε) * log (36 * (a : ℝ))) / (2 * (1 - 5 * ε)) := by
  have ha' : (0 : ℝ) < 36 * a := by
    have : (0 : ℝ) < a := by exact_mod_cast ha
    positivity
  have hK0 : 0 < K := by linarith
  have hX : 0 < K * (36 * (a : ℝ)) ^ (1 + ε) := mul_pos hK0 (rpow_pos_of_pos ha' _)
  rw [height_bound_expression_valuation_height_bounds_5, log_mul (by norm_num) (rpow_pos_of_pos hX _).ne', log_rpow hX,
    log_mul hK0.ne' (rpow_pos_of_pos ha' _).ne', log_rpow ha']
  ring

theorem conjecture_a_holds : conjecture_a_implies_height_bound := by
  intro hT hD ε K hε hε' hK h_abc_inequality W hΔ exists_orthogonal_nilpotent_element N hN
  obtain ⟨hN1, hdvd⟩ := hT W hΔ exists_orthogonal_nilpotent_element
  rw [← hN] at hN1 hdvd
  have applied_result : curve_radical_bound W ≤ N := Nat.le_of_dvd (by omega) hdvd
  have height_eq_one_when_in_ring : 1 ≤ curve_radical_bound W := Nat.pos_of_dvd_of_pos hdvd (by omega)
  have hmono := monotone_in_a_valuation_height_bounds_5 hε hε' hK applied_result
  have hS0 : 0 ≤ height_bound_expression_valuation_height_bounds_5 ε K (curve_radical_bound W) := (positive_valuation_height_bounds_5_3 hK height_eq_one_when_in_ring).le
  have h_intro_42 : ((max (max (|W.c₄| ^ 3) (W.c₆ ^ 2)) (1728 * |W.Δ|) : ℤ) : ℝ) ≤
      height_bound_expression_valuation_height_bounds_5 ε K N ^ 12 := by
    refine ((implies_from_valuation_height_bounds_5_10 hε hε' hK h_abc_inequality) W hΔ exists_orthogonal_nilpotent_element).trans ?_
    rw [← twelve_power_formula hε' hK]
    exact pow_le_pow_left₀ hS0 hmono 12
  refine ⟨h_intro_42, ?_, ?_⟩
  · refine (szpiro_explicit_bound_thm ε K hε hε' hK h_abc_inequality W hΔ exists_orthogonal_nilpotent_element).trans ?_
    rw [← log_formula_valuation_height_bounds_5 hK height_eq_one_when_in_ring]
    exact log_le_log (positive_valuation_height_bounds_5_3 hK height_eq_one_when_in_ring) hmono
  · intro k hk
    have h_witness_33 : 0 ≤ height_bound_expression_valuation_height_bounds_5 ε K N := hS0.trans hmono
    have poly_eval_bound : (W.Δ.natAbs : ℝ) ≤ height_bound_expression_valuation_height_bounds_5 ε K N ^ 12 := by
      refine le_trans ?_ h_intro_42
      rw [Nat.cast_natAbs]
      push_cast
      have h0 : (0 : ℝ) ≤ |(W.Δ : ℝ)| := abs_nonneg _
      exact le_trans (by linarith) (le_max_right _ _)
    calc (conductor_product W : ℝ) ≤ (W.Δ.natAbs.divisors.card : ℝ) := by
          exact_mod_cast (hD W hΔ exists_orthogonal_nilpotent_element).2
      _ ≤ ((2 * k) ^ 2 ^ k : ℕ) * (W.Δ.natAbs : ℝ) ^ (1 / (k : ℝ)) :=
          divisor_count_polynomial_bound_valuation_height_bounds_5_5 k _ hk
      _ ≤ ((2 * k) ^ 2 ^ k : ℕ) * (height_bound_expression_valuation_height_bounds_5 ε K N ^ 12) ^ (1 / (k : ℝ)) := by
          gcongr
      _ = (2 * k) ^ 2 ^ k * height_bound_expression_valuation_height_bounds_5 ε K N ^ (12 / k : ℝ) := by
          rw [← rpow_natCast (height_bound_expression_valuation_height_bounds_5 ε K N), ← rpow_mul h_witness_33]
          push_cast
          ring_nf

end valuation_height_bounds_4
