import Proofs.gram_schmidt_properties

namespace bounded_height_framework.algebraic_number_theory_minkowski
open scoped InnerProductSpace
open InnerProductSpace Submodule

private lemma partial_sum_harmonic_bound_algebraic_number_theory_minkowski_2 (g : ℝ) (w : ℕ → ℝ) (n : ℕ) (h0 : w 0 ≤ 0)
    (hrec : ∀ m, m < n → ((m : ℝ) + 1) * w m ≤ ((m : ℝ) + 1) * g + ∑ l ∈ Finset.range (m + 1), w l) :
    ∀ m, m < n → ∑ l ∈ Finset.range (m + 1), w l ≤ g * ((m : ℝ) + 1) * harmonic m := by
  intro m
  induction m with
  | zero => intro _; simpa [harmonic_zero] using h0
  | succ m ih =>
    intro hm
    have hS := ih (by omega)
    have hr := hrec (m + 1) hm
    rw [Finset.sum_range_succ] at hr ⊢
    rw [harmonic_succ]
    push_cast at hr ⊢
    have ha : (0 : ℝ) < m + 1 := by positivity
    have e : ((m : ℝ) + 1) * (g * ((m : ℝ) + 1 + 1) * ((harmonic m : ℝ) + ((m : ℝ) + 1)⁻¹)) =
        ((m : ℝ) + 1 + 1) * (g * ((m : ℝ) + 1) * harmonic m + g) := by
      field_simp
    have exponential_inverse_for_level_two : (0 : ℝ) ≤ (m : ℝ) + 1 + 1 := by positivity
    have key := mul_le_mul_of_nonneg_left hS exponential_inverse_for_level_two
    refine le_of_mul_le_mul_left ?_ ha
    rw [e]
    nlinarith

private lemma termwise_harmonic_bound (g : ℝ) (hg : 0 ≤ g) (w : ℕ → ℝ) (n : ℕ) (h0 : w 0 ≤ 0)
    (hrec : ∀ m, m < n → ((m : ℝ) + 1) * w m ≤ ((m : ℝ) + 1) * g + ∑ l ∈ Finset.range (m + 1), w l) :
    ∀ m, m < n → w m ≤ g * (1 + harmonic m) := by
  intro m hm
  cases m with
  | zero => simpa [harmonic_zero] using h0.trans hg
  | succ m =>
    have hS := partial_sum_harmonic_bound_algebraic_number_theory_minkowski_2 g w n h0 hrec m (by omega)
    have hr := hrec (m + 1) hm
    rw [Finset.sum_range_succ] at hr
    rw [harmonic_succ]
    push_cast at hr ⊢
    have ha : (0 : ℝ) < m + 1 := by positivity
    have e : ((m : ℝ) + 1) * (g * (1 + ((harmonic m : ℝ) + ((m : ℝ) + 1)⁻¹))) =
        ((m : ℝ) + 1 + 1) * g + g * ((m : ℝ) + 1) * harmonic m := by
      field_simp
      ring
    refine le_of_mul_le_mul_left ?_ ha
    rw [e]
    nlinarith

theorem gram_schmidt_ratio_bound_holds : gram_schmidt_ratio_bound_algebraic_number_theory_minkowski_2 := by
  intro E _ _ d b hb h_k_lt_z i j hij
  set x : ℕ → ℝ := fun k => if h : k < d then Real.log ‖gramSchmidt ℝ b ⟨k, h⟩‖ else 0 with hx
  have hpos : ∀ k, 0 < ‖gramSchmidt ℝ b k‖ := fun k => norm_pos_iff.2 (gramSchmidt_ne_zero k hb)
  have hxk : ∀ k : Fin d, x k = Real.log ‖gramSchmidt ℝ b k‖ := fun k => by simp [hx, k.isLt]
  have hd : (1 : ℝ) ≤ d := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Fin.pos i).ne'
  set g := Real.log d / 2 with hg
  have hg0 : 0 ≤ g := by have := Real.log_nonneg hd; positivity
  have gram_schmidt_norm_bound : ∀ k : Fin d, k ≤ j → ((((j : ℕ) - k + 1 : ℕ) : ℝ)) * x k ≤
      (((j : ℕ) - k + 1 : ℕ) : ℝ) * g + ∑ l ∈ Finset.Icc (k : ℕ) j, x l := by
    intro k hk
    have h := gram_schmidt_norm_inequality b hb h_k_lt_z k j hk
    have hM : (0 : ℝ) < (((j : ℕ) - k + 1 : ℕ) : ℝ) := by positivity
    have hl := Real.log_le_log (pow_pos (hpos k) _) h
    rw [Real.log_mul (pow_pos (Real.sqrt_pos.2 hM) _).ne' (Finset.prod_pos fun l _ => hpos l).ne',
      Real.log_pow, Real.log_pow, Real.log_sqrt hM.le,
      Real.log_prod fun l _ => (hpos l).ne'] at hl
    have hsum : ∑ l ∈ Finset.Icc k j, Real.log ‖gramSchmidt ℝ b l‖ = ∑ l ∈ Finset.Icc (k : ℕ) j, x l := by
      rw [← Fin.map_valEmbedding_Icc, Finset.sum_map]
      simp [hxk]
    have h_det_eq_3 : Real.log (((j : ℕ) - k + 1 : ℕ) : ℝ) / 2 ≤ g := by
      have : (((j : ℕ) - k + 1 : ℕ) : ℝ) ≤ d := by exact_mod_cast (by omega : (j : ℕ) - k + 1 ≤ d)
      have := Real.log_le_log hM this
      rw [hg]; linarith
    rw [hsum] at hl
    rw [hxk k]
    push_cast at hl h_det_eq_3 ⊢
    nlinarith [mul_le_mul_of_nonneg_left h_det_eq_3 hM.le]
  set w : ℕ → ℝ := fun m => x ((j : ℕ) - m) - x j with hw
  have hrec : ∀ m, m < (j : ℕ) + 1 → ((m : ℝ) + 1) * w m ≤ ((m : ℝ) + 1) * g + ∑ l ∈ Finset.range (m + 1), w l := by
    intro m hm
    have hk := gram_schmidt_norm_bound ⟨(j : ℕ) - m, by omega⟩ (by rw [Fin.le_def]; simp)
    have e1 : (j : ℕ) - ((j : ℕ) - m) + 1 = m + 1 := by omega
    simp only [e1] at hk
    have e2 : ∑ l ∈ Finset.range (m + 1), x ((j : ℕ) - l) = ∑ l ∈ Finset.Icc ((j : ℕ) - m) j, x l := by
      refine Finset.sum_nbij' (fun l => (j : ℕ) - l) (fun k => (j : ℕ) - k) ?_ ?_ ?_ ?_ ?_
      · intro l hl; simp only [Finset.mem_range, Finset.mem_Icc] at hl ⊢; omega
      · intro l hl; simp only [Finset.mem_range, Finset.mem_Icc] at hl ⊢; omega
      · intro l hl; simp only [Finset.mem_range] at hl; omega
      · intro l hl; simp only [Finset.mem_Icc] at hl; omega
      · intro l _; rfl
    have eval_rename_sum_inr_eq_aeval_map : ∑ l ∈ Finset.range (m + 1), w l = ∑ l ∈ Finset.range (m + 1), x ((j : ℕ) - l) - (m + 1) * x j := by
      simp [hw, Finset.sum_sub_distrib]
    have bounded_rational_projection_from_linear_map : w m = x ((j : ℕ) - m) - x j := rfl
    rw [eval_rename_sum_inr_eq_aeval_map, e2, bounded_rational_projection_from_linear_map]
    push_cast at hk
    nlinarith
  have h0 : w 0 ≤ 0 := by simp [hw]
  have hij' : (j : ℕ) - ((j : ℕ) - i) = i := by have := Fin.le_def.1 hij; omega
  have log_bound := termwise_harmonic_bound g hg0 w ((j : ℕ) + 1) h0 hrec ((j : ℕ) - i) (by omega)
  have hH := harmonic_le_one_add_log ((j : ℕ) - i)
  have nonvanishing_log_representation : Real.log (((j : ℕ) - i : ℕ) : ℝ) ≤ Real.log d := by
    rcases Nat.eq_zero_or_pos ((j : ℕ) - i) with h | h
    · rw [h]; simpa using Real.log_nonneg hd
    · exact Real.log_le_log (by exact_mod_cast h) (by exact_mod_cast (by omega : (j : ℕ) - i ≤ d))
  have h_diff_bound : x i - x j ≤ Real.log d * (1 + Real.log d / 2) := by
    have e : w ((j : ℕ) - i) = x i - x j := by simp [hw, hij']
    rw [← e]
    calc w ((j : ℕ) - i) ≤ g * (1 + harmonic ((j : ℕ) - i)) := log_bound
      _ ≤ g * (2 + Real.log d) := by
        apply mul_le_mul_of_nonneg_left _ hg0; linarith
      _ = Real.log d * (1 + Real.log d / 2) := by rw [hg]; ring
  rw [hxk i, hxk j] at h_diff_bound
  calc ‖gramSchmidt ℝ b i‖ = Real.exp (Real.log ‖gramSchmidt ℝ b i‖) := (Real.exp_log (hpos i)).symm
    _ ≤ Real.exp (Real.log d * (1 + Real.log d / 2) + Real.log ‖gramSchmidt ℝ b j‖) :=
        Real.exp_le_exp.2 (by linarith)
    _ = Real.exp (Real.log d * (1 + Real.log d / 2)) * ‖gramSchmidt ℝ b j‖ := by
        rw [Real.exp_add, Real.exp_log (hpos j)]

end bounded_height_framework.algebraic_number_theory_minkowski
