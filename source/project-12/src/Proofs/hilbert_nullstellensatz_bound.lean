import Proofs.assignment_weight_existence

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.hilbert_nullstellensatz_core
open MvPolynomial

theorem nonneg_hilbert_nullstellensatz_core (c : ℤ) : 0 ≤ negation_vector c := Real.log_nonneg (le_max_left _ _)

theorem exp_bound_from_scaled {Q : ℕ} {J : ℝ} {c : ℤ} (hQ : 0 < Q) (h : (Q : ℝ) * negation_vector c ≤ J) :
    |(c : ℝ)| ≤ Real.exp (J / Q) := by
  have hQ' : (0 : ℝ) < Q := by exact_mod_cast hQ
  have h1 : negation_vector c ≤ J / Q := by
    rw [le_div_iff₀ hQ']
    linarith [mul_comm (Q : ℝ) (negation_vector c)]
  have h2 : (0 : ℝ) < max 1 |(c : ℝ)| := lt_of_lt_of_le one_pos (le_max_left _ _)
  calc |(c : ℝ)| ≤ max 1 |(c : ℝ)| := le_max_right _ _
    _ = Real.exp (negation_vector c) := (Real.exp_log h2).symm
    _ ≤ Real.exp (J / Q) := Real.exp_le_exp.mpr h1

theorem mv_poly_support_card_bound_hilbert_nullstellensatz_core {ι : Type} [Fintype ι] {k : ℕ} (F : MvPolynomial ι ℤ) (hι : Fintype.card ι ≤ k)
    (hsum : ∀ d ∈ F.support, ∑ i, d i ≤ k) : F.support.card ≤ (k + 1) ^ k := by
  classical
  calc F.support.card ≤ (Fintype.piFinset fun _ : ι => Finset.range (k + 1)).card := by
        apply Finset.card_le_card_of_injOn (fun d : ι →₀ ℕ => (⇑d : ι → ℕ))
        · intro d hd
          simp only [Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_range] at hd ⊢
          intro i
          have h1 : d i ≤ ∑ j, d j := Finset.single_le_sum (fun j _ => Nat.zero_le (d j)) (Finset.mem_univ i)
          have h2 := hsum d hd
          omega
        · intro a _ b _ h
          exact DFunLike.coe_injective h
    _ = (k + 1) ^ Fintype.card ι := by simp [Fintype.card_piFinset]
    _ ≤ (k + 1) ^ k := Nat.pow_le_pow_right (by omega) hι

theorem polynomial_evaluation_bound_instance : polynomial_evaluation_bound_hilbert_nullstellensatz_core := by
  intro ι _ k Q B J F x hι hQ hx hS
  obtain ⟨total_coeff_degree, hc⟩ := hS
  have left_kernel_of_one_minus_eps : 0 ≤ J := le_trans (mul_nonneg (Nat.cast_nonneg _) (nonneg_hilbert_nullstellensatz_core _)) (hc 0)
  have transition_matrix_existence : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hB0 : (0 : ℝ) ≤ B := Nat.cast_nonneg B
  have hsum : ∀ d ∈ F.support, ∑ i, d i ≤ k := fun d hd => by
    have h := le_totalDegree hd
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h
    omega
  have hmono : ∀ d ∈ F.support, ∏ i, ((x i : ℝ)) ^ (d i) ≤ ((B : ℝ) + 1) ^ k := by
    intro d hd
    calc ∏ i, ((x i : ℝ)) ^ (d i) ≤ ∏ i, ((B : ℝ) + 1) ^ (d i) := by
          gcongr with i
          have h := hx i
          have h' : ((x i : ℕ) : ℝ) ≤ (B : ℝ) := by exact_mod_cast h
          linarith
      _ = ((B : ℝ) + 1) ^ (∑ i, d i) := Finset.prod_pow_eq_pow_sum _ _ _
      _ ≤ ((B : ℝ) + 1) ^ k := pow_le_pow_right₀ (by linarith) (hsum d hd)
  have hcard := mv_poly_support_card_bound_hilbert_nullstellensatz_core F hι hsum
  have boolean_component_weight : |((eval (fun m => (x m : ℤ)) F : ℤ) : ℝ)| ≤ ((k : ℝ) + 1) ^ k * ((B : ℝ) + 1) ^ k * Real.exp (J / Q) := by
    rw [eval_eq']
    push_cast
    calc |∑ d ∈ F.support, (F.coeff d : ℝ) * ∏ i, ((x i : ℝ)) ^ d i|
        ≤ ∑ d ∈ F.support, |(F.coeff d : ℝ) * ∏ i, ((x i : ℝ)) ^ d i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ d ∈ F.support, Real.exp (J / Q) * ((B : ℝ) + 1) ^ k := by
          apply Finset.sum_le_sum
          intro d hd
          rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ∏ i, ((x i : ℝ)) ^ d i)]
          exact mul_le_mul (exp_bound_from_scaled hQ (hc d)) (hmono d hd) (by positivity) (Real.exp_pos _).le
      _ = (F.support.card : ℝ) * (Real.exp (J / Q) * ((B : ℝ) + 1) ^ k) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((k : ℝ) + 1) ^ k * (Real.exp (J / Q) * ((B : ℝ) + 1) ^ k) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact_mod_cast hcard
      _ = ((k : ℝ) + 1) ^ k * ((B : ℝ) + 1) ^ k * Real.exp (J / Q) := by ring
  have h1 : (1 : ℝ) ≤ ((k : ℝ) + 1) ^ k := one_le_pow₀ (by linarith)
  have h2 : (1 : ℝ) ≤ ((B : ℝ) + 1) ^ k := one_le_pow₀ (by linarith)
  have h3 : (1 : ℝ) ≤ Real.exp (J / Q) := Real.one_le_exp (div_nonneg left_kernel_of_one_minus_eps (Nat.cast_nonneg Q))
  have hM1 : 1 ≤ ((k : ℝ) + 1) ^ k * ((B : ℝ) + 1) ^ k * Real.exp (J / Q) :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 h2) h3
  have nonvanishing_log_representation : negation_vector (eval (fun m => (x m : ℤ)) F) ≤
      Real.log (((k : ℝ) + 1) ^ k * ((B : ℝ) + 1) ^ k * Real.exp (J / Q)) := by
    unfold negation_vector
    exact Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) (max_le hM1 boolean_component_weight)
  have n1 : ((k : ℝ) + 1) ^ k ≠ 0 := by positivity
  have norm_of_two_eq_half : ((B : ℝ) + 1) ^ k ≠ 0 := by positivity
  have h_pow_ne_zero_7 : ((k : ℝ) + 1) ^ k * ((B : ℝ) + 1) ^ k ≠ 0 := mul_ne_zero n1 norm_of_two_eq_half
  have degree_triple : Real.exp (J / Q) ≠ 0 := (Real.exp_pos _).ne'
  rw [Real.log_mul h_pow_ne_zero_7 degree_triple, Real.log_mul n1 norm_of_two_eq_half, Real.log_pow, Real.log_pow, Real.log_exp] at nonvanishing_log_representation
  have square_cubic_bound : ((B : ℝ) + 2) ≠ 0 := by positivity
  have triple_product_cubic_bound : ((k : ℝ) + 1) ≠ 0 := by positivity
  rw [Real.log_mul square_cubic_bound triple_product_cubic_bound]
  have la : 0 ≤ Real.log ((k : ℝ) + 1) := Real.log_nonneg (by linarith)
  have lb : 0 ≤ Real.log ((B : ℝ) + 1) := Real.log_nonneg (by linarith)
  have lc : Real.log ((B : ℝ) + 1) ≤ Real.log ((B : ℝ) + 2) := Real.log_le_log (by linarith) (by linarith)
  nlinarith [mul_nonneg transition_matrix_existence (sub_nonneg.2 lc), la, lb, lc]

end bounded_height_framework.hilbert_nullstellensatz_core
