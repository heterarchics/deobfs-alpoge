module
public import Proofs.sextic_lift_chain
public import Mathlib.NumberTheory.Height.MvPolynomial

@[expose] public section

noncomputable section

namespace valuation_height_bounds_4.algebraic_height_bounds

open NumberField Module Polynomial Height diophantine_approximation_height_bounds bounded_height_framework.V.algebraic_independence_bounding valuation_log_height_conjectures

variable {F : Type} [Field F] [NumberField F]

private lemma mv_poly_coeff_height_nonpositive (n k : ℕ) (m : Fin 2 →₀ ℕ) :
    ht ((MvPolynomial.X 0 ^ k * MvPolynomial.X 1 ^ (n - k) : MvPolynomial (Fin 2) F).coeff m) ≤
      0 := by
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.monomial_mul_monomial, one_mul, MvPolynomial.coeff_monomial]
  split_ifs <;> simp

private lemma log_height_power_sequence_bound (hF : mul_height_bound_log_inequality) (n : ℕ) (w : F) :
    logHeight (fun k : Fin (n + 1) ↦ w ^ (k : ℕ)) ≤
      finrank ℚ F * ((n : ℝ) + 1) ^ 2 + n * logHeight₁ w := by
  let p : Fin (n + 1) → MvPolynomial (Fin 2) F :=
    fun k ↦ MvPolynomial.X 0 ^ (k : ℕ) * MvPolynomial.X 1 ^ (n - k)
  have hom (k : Fin (n + 1)) : (p k).IsHomogeneous n := by
    have h := ((MvPolynomial.isHomogeneous_X F (0 : Fin 2)).pow (k : ℕ)).mul
      ((MvPolynomial.isHomogeneous_X F (1 : Fin 2)).pow (n - k))
    rwa [one_mul, one_mul, Nat.add_sub_cancel' (Nat.lt_succ_iff.mp k.isLt)] at h
  have hC := hF F (Fin (n + 1)) p n 0 le_rfl (fun k ↦ (hom k).totalDegree_le)
    (fun k m ↦ mv_poly_coeff_height_nonpositive n k m)
  have h := logHeight_eval_le hom ![w, 1]
  simp only [mul_zero, add_zero, mul_one] at hC
  rw [logHeight₁_eq_logHeight]
  simp only [p, map_mul, map_pow, MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
    one_pow, mul_one] at h
  linarith

private lemma log_height_one_resultant_bound (hT : log_height_sum_bound_algebraic_height_bounds_2) (A B : F[X]) {n g : ℕ}
    (hA : A.natDegree ≤ n) (hB : B.natDegree ≤ n) (g_analytic_at : ∀ k, ht (A.coeff k) ≤ g)
    (hBg : ∀ k, ht (B.coeff k) ≤ g) (z w : F) :
    logHeight₁ (bilinear_eval_form A B z w) ≤
      logHeight₁ z + logHeight (fun k : Fin (n + 1) ↦ w ^ (k : ℕ)) +
        finrank ℚ F * (Real.log (2 * (n + 1)) + 4 * (n + 1) * g) := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  let M : Fin 2 × (Fin 2 × Fin (n + 1)) → F := fun a ↦
    if a.1 = 0 then (if a.2.1 = 0 then A.coeff a.2.2 else B.coeff a.2.2)
    else if a.2 = (1, 0) then 1 else 0
  set v : Fin 2 × Fin (n + 1) → F := fun a ↦ ![z, 1] a.1 * w ^ (a.2 : ℕ)
  have boolean_component_weight : logHeight v = logHeight₁ z + logHeight (fun k : Fin (n + 1) ↦ w ^ (k : ℕ)) := by
    rw [logHeight₁_eq_logHeight]
    exact logHeight_fun_mul_eq (x := ![z, 1]) (y := fun k : Fin (n + 1) ↦ w ^ (k : ℕ)) (by simp)
      (Function.ne_iff.mpr ⟨0, by simp⟩)
  have h_eval_property : (fun j ↦ ∑ a, M (j, a) * v a) = ![bilinear_eval_form A B z w, 1] := by
    funext j
    fin_cases j
    · simp only [bilinear_eval_form, eval_eq_sum_range' (Nat.lt_succ_of_le hA),
        eval_eq_sum_range' (Nat.lt_succ_of_le hB), Finset.mul_sum,
        ← Fin.sum_univ_eq_sum_range (fun k ↦ z * (A.coeff k * w ^ k)),
        ← Fin.sum_univ_eq_sum_range (fun k ↦ B.coeff k * w ^ k)]
      simp [M, v, Fintype.sum_prod_type, mul_left_comm]
    · simp [M, v]
  have hM : logHeight M ≤ finrank ℚ F * (4 * (n + 1) * g) := by
    refine (hT F _ M).trans ?_
    calc ∑ a, logHeight₁ (M a)
        ≤ ∑ _a : Fin 2 × (Fin 2 × Fin (n + 1)), (finrank ℚ F * g : ℝ) := by
          refine Finset.sum_le_sum fun a _ ↦ ?_
          have h : ht (M a) ≤ g := by simp only [M]; split_ifs <;> simp [g_analytic_at, hBg]
          simp only [ht] at h
          rw [div_le_iff₀ hd] at h
          linarith
      _ = finrank ℚ F * (4 * (n + 1) * g) := by simp; ring
  have h := logHeight_linearMap_apply_le M v
  rw [h_eval_property, boolean_component_weight, ← logHeight₁_eq_logHeight, totalWeight_eq_finrank] at h
  have hcard : (Nat.card (Fin 2 × Fin (n + 1)) : ℝ) = 2 * (n + 1) := by simp
  rw [hcard] at h
  linarith

private lemma lift_growth_bound_algebraic_height_bounds_2_5 {G G' : ℕ → ℕ} (hL : Lift G G') {g n : ℕ} (hn : n ≤ g) :
    ((n : ℝ) + 1) ^ 2 + Real.log (2 * (n + 1)) + 4 * (n + 1) * g ≤ G' g := by
  have hG := hL.1
  have h1 : g + 1 ≤ G^[2] g := hG.up (i := 1) (hG.lower_tail_sup g) (by norm_num)
  have h2 : 2 ≤ G^[2] g := le_trans (by norm_num) (hG.thousand_le_double_iterate g)
  have h7 : 7 ≤ G^[3] g := hG.up (le_trans (by norm_num) (hG.thousand_le_double_iterate g)) (by norm_num)
  have logHeight_nat_bound : 7 * (g + 1) ^ 2 ≤ G' g := hL.le (hG.entropy_subadditive h7 (hG.two_pow_q_le_C h1 h2)) (by norm_num)
  have finrank_eq_2 : (7 * ((g : ℝ) + 1) ^ 2) ≤ G' g := by exact_mod_cast logHeight_nat_bound
  have hng : (n : ℝ) ≤ g := by exact_mod_cast hn
  have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have nonvanishing_log_representation : Real.log (2 * (n + 1)) ≤ 2 * (n + 1) :=
    (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
  nlinarith [mul_le_mul_of_nonneg_right hng hg]

theorem resultant_height_lift_chain_main : resultant_height_lift_chain := by
  intro G G' hL hT hF g n F _ _ A B hn hA hB g_analytic_at hBg z w
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  have key := log_height_one_resultant_bound hT A B hA hB g_analytic_at.2 hBg.2 z w
  have hp := log_height_power_sequence_bound hF n w
  have hc := mul_le_mul_of_nonneg_left (lift_growth_bound_algebraic_height_bounds_2_5 hL hn) hd.le
  simp only [ht]
  rw [div_le_iff₀ hd]
  have he : (logHeight₁ z / finrank ℚ F + n * (logHeight₁ w / finrank ℚ F) + G' g) *
      finrank ℚ F = logHeight₁ z + n * logHeight₁ w + finrank ℚ F * G' g := by
    field_simp
  rw [he]
  nlinarith

end valuation_height_bounds_4.algebraic_height_bounds
