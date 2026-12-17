import Proofs.roth_theorem_height_bound
import Proofs.integrality_trace_bounds

noncomputable section
namespace bounded_height_framework.V.height_bound_roth_theorem
open NumberField Module
open diophantine_approximation_height_bounds (ht)

namespace height_exponential_bounds

theorem mul_height_exp_bound_height_exponential_bounds {E : Type} [Field E] [NumberField E] {N : ℕ} {h : ℝ} (hd : finrank ℚ E ≤ N)
    (h0 : 0 ≤ h) {x : E} (hx : ht x ≤ h) : Height.mulHeight₁ x ≤ Real.exp (N * h) := by
  rw [← Real.exp_log (Height.mulHeight₁_pos x), ← Height.logHeight₁_eq_log_mulHeight₁]
  apply Real.exp_le_exp.2
  rw [ht, div_le_iff₀ (by exact_mod_cast Module.finrank_pos)] at hx
  have : (finrank ℚ E : ℝ) * h ≤ N * h := mul_le_mul_of_nonneg_right (by exact_mod_cast hd) h0
  linarith

theorem exp_pow_le_exp_mul {N k : ℕ} {h : ℝ} (h0 : 0 ≤ h) (hk : k ≤ N + 1) :
    Real.exp (N * h) ^ k ≤ Real.exp ((N + 2) ^ 4 * h) := by
  rw [← Real.exp_nat_mul]
  apply Real.exp_le_exp.2
  have hn : k * N ≤ (N + 2) ^ 4 :=
    calc k * N ≤ (N + 2) * (N + 2) := Nat.mul_le_mul (by omega) (by omega)
      _ = (N + 2) ^ 2 := (sq _).symm
      _ ≤ (N + 2) ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hr : ((k * N : ℕ) : ℝ) ≤ ((N + 2) ^ 4 : ℕ) := by exact_mod_cast hn
  push_cast at hr
  calc (k : ℝ) * (N * h) = (k * N) * h := by ring
    _ ≤ (N + 2) ^ 4 * h := mul_le_mul_of_nonneg_right hr h0

end height_exponential_bounds

open height_exponential_bounds in
theorem is_height_bound_roth_theorem : height_exponential_bounds := by
  intro E _ _ N h y hd hy h1 hyh
  classical
  have h0 : (0 : ℝ) ≤ h := by linarith
  set R : ℝ := Real.exp (N * h) with r_def
  have hR1 : 1 ≤ R := Real.one_le_exp (by positivity)
  have hmul : ∀ x ∈ y, Height.mulHeight₁ x ≤ R := fun x hx => mul_height_exp_bound_height_exponential_bounds hd h0 (hyh x hx)
  have hconj : ∀ x ∈ y, ∀ τ : E →+* ℂ, ‖τ x‖ ≤ R := fun x hx τ =>
    (bounded_height_framework.V.four_distinct_indices.kaehler_trace_equivalence_heights_valuations_kahler.embedding_bounded_by_mul_height_trace_norm_and_integrality_bounds x τ).trans (hmul x hx)
  choose iterate_99 nat_mul_height h_nat_le_height h_nat_mul_height using fun x : E => NumberField.exists_nat_le_mulHeight₁ x
  set D : ℕ := ∏ x ∈ y, iterate_99 x with hd_def
  have hD0 : 0 < D := Finset.prod_pos fun x _ => Nat.pos_of_ne_zero (nat_mul_height x)
  have coproduct_pair_prop : (D : ℝ) ≤ R ^ N := by
    rw [hd_def, Nat.cast_prod]
    calc ∏ x ∈ y, (iterate_99 x : ℝ) ≤ ∏ _x ∈ y, R :=
          Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun x hx => (h_nat_le_height x).trans (hmul x hx)
      _ = R ^ y.card := Finset.prod_const R
      _ ≤ R ^ N := pow_le_pow_right₀ hR1 hy
  refine ⟨D, hD0, ?_, fun x hx => ⟨?_, fun τ => ?_⟩⟩
  ·
    have discriminant_pos : (0 : ℝ) < D := by exact_mod_cast hD0
    rw [← Real.exp_le_exp, Real.exp_log discriminant_pos]
    exact coproduct_pair_prop.trans (exp_pow_le_exp_mul h0 (by omega))
  ·
    rw [hd_def, ← Finset.mul_prod_erase y iterate_99 hx, Nat.cast_mul, mul_comm (iterate_99 x : E), mul_assoc]
    have hi : IsIntegral ℤ (((∏ x' ∈ y.erase x, iterate_99 x' : ℕ) : ℤ) : E) := isIntegral_algebraMap
    push_cast at hi ⊢
    exact hi.mul (h_nat_mul_height x)
  ·
    rw [map_mul, norm_mul, map_natCast, Complex.norm_natCast]
    calc (D : ℝ) * ‖τ x‖ ≤ R ^ N * R := mul_le_mul coproduct_pair_prop (hconj x hx τ) (norm_nonneg _) (by positivity)
      _ = R ^ (N + 1) := (pow_succ R N).symm
      _ ≤ Real.exp ((N + 2) ^ 4 * h) := exp_pow_le_exp_mul h0 le_rfl

end bounded_height_framework.V.height_bound_roth_theorem
