module
public import Proofs.germ_properties

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.height_bound_roth_theorem
open MvPolynomial
open bounded_height_framework.height_bound_implications.algebraic_height_bounds_4 (MainHypothesis mv_polynomial_l1_norm_polynomial_l1_norm_height)

namespace size_coefficient_bounds

theorem size_monotone_size_log_monotonicity {L L' : ℕ} (h : L ≤ L') : size L ≤ size L' :=
  Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) h)

theorem floor_exp_lower_bound (L : ℕ) : 2 ≤ size L := by
  unfold size
  calc 2 = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ 2 ^ L := Nat.pow_le_pow_right (by norm_num) Nat.one_le_two_pow

theorem size_succ_eq_sq (L : ℕ) : size (L + 1) = size L * size L := by
  unfold size
  rw [pow_succ, pow_mul, sq]

theorem mul_le_pow_add_two (m b : ℕ) : m * b ≤ (m + 2) ^ b := by
  induction b with
  | zero => simp
  | succ b ih =>
    have h1 : 1 ≤ (m + 2) ^ b := Nat.one_le_pow _ _ (by omega)
    rw [pow_succ]
    nlinarith

theorem mul_pow_le_pow_sq (m T : ℕ) (hT : 2 ≤ T) : m * (T * 2 ^ T) ≤ (m + 2) ^ (T * T) := by
  calc m * (T * 2 ^ T) = (m * T) * 2 ^ T := by ring
    _ ≤ (m + 2) ^ T * (m + 2) ^ T :=
        Nat.mul_le_mul (mul_le_pow_add_two m T) (Nat.pow_le_pow_left (by omega) T)
    _ = (m + 2) ^ (T + T) := (pow_add _ _ _).symm
    _ ≤ (m + 2) ^ (T * T) := Nat.pow_le_pow_right (by omega) (by nlinarith)

theorem coeff_natAbs_le_pow_height {σ : Type} (P : MvPolynomial σ ℤ) (d : σ →₀ ℕ) :
    (P.coeff d).natAbs ≤ mv_polynomial_l1_norm_polynomial_l1_norm_height P := by
  unfold mv_polynomial_l1_norm_polynomial_l1_norm_height
  by_cases h : d ∈ P.support
  · exact Finset.single_le_sum (f := fun c => (P.coeff c).natAbs) (fun _ _ => Nat.zero_le _) h
  · rw [MvPolynomial.notMem_support_iff.mp h]
    simp

theorem log_bound_on_coefficients {σ : Type} {N b : ℕ} (hN : 1 ≤ N) {P : MvPolynomial σ ℤ}
    (hP : mv_polynomial_l1_norm_polynomial_l1_norm_height P ≤ N ^ b) (d : σ →₀ ℕ) : bounded_height_framework.negation_vector (P.coeff d) ≤ b * Real.log N := by
  unfold bounded_height_framework.negation_vector
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h1 : (((P.coeff d).natAbs : ℕ) : ℝ) ≤ (N : ℝ) ^ b := by
    exact_mod_cast (coeff_natAbs_le_pow_height P d).trans hP
  have h2 : max 1 |((P.coeff d : ℤ) : ℝ)| ≤ (N : ℝ) ^ b := by
    refine max_le (one_le_pow₀ hN') ?_
    rwa [Nat.cast_natAbs, Int.cast_abs] at h1
  calc Real.log (max 1 |((P.coeff d : ℤ) : ℝ)|) ≤ Real.log ((N : ℝ) ^ b) :=
        Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) h2
    _ = b * Real.log N := Real.log_pow N b

theorem schwarz_lemma_degree_coefficient_bound {σ : Type} {X e b S m : ℕ} {J : ℝ} (hX : 1 ≤ X)
    (left_kernel_of_one_minus_eps : (((m + 2) ^ S : ℕ) : ℝ) * Real.log X ≤ J) (hb : b ≤ S) (hm : m * (b * e) ≤ (m + 2) ^ S)
    {H : MvPolynomial σ ℤ} (hH : MainHypothesis (X ^ e) b H) : bounded_height_framework.height_bound_algebraic_independence S m J H := by
  refine ⟨hH.1.trans hb, fun d => ?_⟩
  have nonvanishing_log_representation : 0 ≤ Real.log X := Real.log_nonneg (by exact_mod_cast hX)
  have h1 := log_bound_on_coefficients (Nat.one_le_pow _ _ hX) hH.2 d
  have h2 : ((m * (b * e) : ℕ) : ℝ) ≤ (((m + 2) ^ S : ℕ) : ℝ) := by exact_mod_cast hm
  calc (m : ℝ) * bounded_height_framework.negation_vector (H.coeff d) ≤ m * (b * Real.log ((X ^ e : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
    _ = ((m * (b * e) : ℕ) : ℝ) * Real.log X := by
        push_cast
        rw [Real.log_pow]
        ring
    _ ≤ (((m + 2) ^ S : ℕ) : ℝ) * Real.log X := mul_le_mul_of_nonneg_right h2 nonvanishing_log_representation
    _ ≤ J := left_kernel_of_one_minus_eps

end size_coefficient_bounds

open size_coefficient_bounds in
theorem vanishing_from_bound_condition_main : size_coefficient_bounds := by
  intro F _ 𝒢 a X L L' J hD a₁ L₁ k hs ha
  obtain ⟨-, -, -, hX, m, left_kernel_of_one_minus_eps, hH⟩ := hD
  have hX1 : 1 ≤ X := by omega
  refine ⟨fun hle => ⟨hs, ha, hX, fun H h0 hS => hH H h0 ?_⟩,
    fun hlt => ⟨hs, ha, ?_, fun H h0 hS => hH H h0 ?_⟩⟩
  · have hb := size_monotone_size_log_monotonicity hle
    refine schwarz_lemma_degree_coefficient_bound (e := 1) hX1 left_kernel_of_one_minus_eps hb ?_ (by rwa [pow_one])
    calc m * (size (L₁ + threshold_power a₁ k) * 1) ≤ m * size L' := by
          rw [mul_one]
          exact Nat.mul_le_mul_left m hb
      _ ≤ (m + 2) ^ size L' := mul_le_pow_add_two m _
  · exact hX.trans (Nat.le_self_pow (by positivity) X)
  · obtain ⟨n, rfl⟩ : ∃ n, L' = n + 1 := ⟨L' - 1, by omega⟩
    have hb : size (L₁ + threshold_power a₁ k) ≤ size n := size_monotone_size_log_monotonicity (by omega)
    have he : 2 ^ size L₁ ≤ 2 ^ size n := Nat.pow_le_pow_right (by norm_num) (size_monotone_size_log_monotonicity (by omega))
    refine schwarz_lemma_degree_coefficient_bound hX1 left_kernel_of_one_minus_eps (hb.trans ?_) ?_ hS
    · rw [size_succ_eq_sq]
      exact Nat.le_mul_of_pos_right _ (by have := floor_exp_lower_bound n; omega)
    · rw [size_succ_eq_sq]
      calc m * (size (L₁ + threshold_power a₁ k) * 2 ^ size L₁) ≤ m * (size n * 2 ^ size n) :=
            Nat.mul_le_mul_left m (Nat.mul_le_mul hb he)
        _ ≤ (m + 2) ^ (size n * size n) := mul_pow_le_pow_sq m _ (floor_exp_lower_bound n)

end bounded_height_framework.V.height_bound_roth_theorem
