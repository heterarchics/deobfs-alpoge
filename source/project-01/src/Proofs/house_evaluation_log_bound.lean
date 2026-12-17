import Proofs.diophantine_witt_vector

open scoped BigOperators
noncomputable section
namespace bounded_height_framework_2.algebraic_number_theory_minkowski.extended_hypotheses_spectral_sl2_analytic_3
open MvPolynomial NumberField number_field_data

namespace evaluation_log_bound

variable {F : Type} [Field F] [NumberField F]

theorem house_bound_by_exp {Q : ℕ} {J : ℝ} {c : 𝓞 F} (hQ : 0 < Q) (h : (Q : ℝ) * log_house c ≤ J) :
    house (c : F) ≤ Real.exp (J / Q) := by
  have hQ' : (0 : ℝ) < Q := by exact_mod_cast hQ
  have h1 : log_house c ≤ J / Q := by
    rw [le_div_iff₀ hQ']
    linarith [mul_comm (Q : ℝ) (log_house c)]
  have h2 : (0 : ℝ) < max 1 (house (c : F)) := lt_of_lt_of_le one_pos (le_max_left _ _)
  calc house (c : F) ≤ max 1 (house (c : F)) := le_max_right _ _
    _ = Real.exp (log_house c) := (Real.exp_log h2).symm
    _ ≤ Real.exp (J / Q) := Real.exp_le_exp.mpr h1

theorem house_of_nat_is_self (n : ℕ) : house (n : F) = n := by
  have h := house_intCast (K := F) (n : ℤ)
  rw [Int.cast_natCast] at h
  rw [h]
  simp

theorem multivariate_polynomial_support_card_bound {R ι : Type} [CommSemiring R] [Fintype ι] {k : ℕ} (ρ : MvPolynomial ι R)
    (hι : Fintype.card ι ≤ k) (hsum : ∀ d ∈ ρ.support, ∑ i, d i ≤ k) : ρ.support.card ≤ (k + 1) ^ k := by
  classical
  calc ρ.support.card ≤ (Fintype.piFinset fun _ : ι => Finset.range (k + 1)).card := by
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

end evaluation_log_bound

open evaluation_log_bound in
theorem evaluation_log_bound_assertion : evaluation_log_bound := by
  intro F _ _ ι _ k Q B J ρ x hι hQ hx hS
  obtain ⟨total_coeff_degree, hc⟩ := hS
  have left_kernel_of_one_minus_eps : 0 ≤ J := le_trans (mul_nonneg (Nat.cast_nonneg _) (number_field_data.height_nonneg_height_bounds_and_polynomial_evaluation _)) (hc 0)
  have transition_matrix_existence : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hB0 : (0 : ℝ) ≤ B := Nat.cast_nonneg B
  have hsum : ∀ d ∈ ρ.support, ∑ i, d i ≤ k := fun d hd => by
    have h := le_totalDegree hd
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h
    omega
  have hmono : ∀ d ∈ ρ.support, ((∏ i, x i ^ d i : ℕ) : ℝ) ≤ ((B : ℝ) + 1) ^ k := by
    intro d hd
    push_cast
    calc ∏ i, ((x i : ℝ)) ^ (d i) ≤ ∏ i, ((B : ℝ) + 1) ^ (d i) := by
          gcongr with i
          have h' : ((x i : ℕ) : ℝ) ≤ (B : ℝ) := by exact_mod_cast hx i
          linarith
      _ = ((B : ℝ) + 1) ^ (∑ i, d i) := Finset.prod_pow_eq_pow_sum _ _ _
      _ ≤ ((B : ℝ) + 1) ^ k := pow_le_pow_right₀ (by linarith) (hsum d hd)
  have hcard := multivariate_polynomial_support_card_bound ρ hι hsum
  have ratio_le_sum_cross : house ((eval (fun m => (x m : 𝓞 F)) ρ : 𝓞 F) : F) ≤
      ((k : ℝ) + 1) ^ k * ((B : ℝ) + 1) ^ k * Real.exp (J / Q) := by
    have he : ((eval (fun m => (x m : 𝓞 F)) ρ : 𝓞 F) : F) =
        ∑ d ∈ ρ.support, ((ρ.coeff d : 𝓞 F) : F) * (((∏ i, x i ^ d i : ℕ) : F)) := by
      rw [eval_eq']
      push_cast
      rfl
    rw [he]
    calc house (∑ d ∈ ρ.support, ((ρ.coeff d : 𝓞 F) : F) * (((∏ i, x i ^ d i : ℕ) : F)))
        ≤ ∑ d ∈ ρ.support, house (((ρ.coeff d : 𝓞 F) : F) * (((∏ i, x i ^ d i : ℕ) : F))) :=
          house_sum_le_sum_house _ _
      _ ≤ ∑ d ∈ ρ.support, Real.exp (J / Q) * ((B : ℝ) + 1) ^ k := by
          apply Finset.sum_le_sum
          intro d hd
          refine (house_mul_le _ _).trans ?_
          rw [house_of_nat_is_self]
          exact mul_le_mul (house_bound_by_exp hQ (hc d)) (hmono d hd) (Nat.cast_nonneg _) (Real.exp_pos _).le
      _ = (ρ.support.card : ℝ) * (Real.exp (J / Q) * ((B : ℝ) + 1) ^ k) := by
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
  have nonvanishing_log_representation : log_house (eval (fun m => (x m : 𝓞 F)) ρ) ≤
      Real.log (((k : ℝ) + 1) ^ k * ((B : ℝ) + 1) ^ k * Real.exp (J / Q)) := by
    unfold log_house
    exact Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) (max_le hM1 ratio_le_sum_cross)
  have n1 : ((k : ℝ) + 1) ^ k ≠ 0 := by positivity
  have real_combined_power_bound : ((B : ℝ) + 1) ^ k ≠ 0 := by positivity
  have h_pow_ne_zero_7 : ((k : ℝ) + 1) ^ k * ((B : ℝ) + 1) ^ k ≠ 0 := mul_ne_zero n1 real_combined_power_bound
  have degree_triple : Real.exp (J / Q) ≠ 0 := (Real.exp_pos _).ne'
  rw [Real.log_mul h_pow_ne_zero_7 degree_triple, Real.log_mul n1 real_combined_power_bound, Real.log_pow, Real.log_pow, Real.log_exp] at nonvanishing_log_representation
  have square_cubic_bound : ((B : ℝ) + 2) ≠ 0 := by positivity
  have triple_product_cubic_bound : ((k : ℝ) + 1) ≠ 0 := by positivity
  rw [Real.log_mul square_cubic_bound triple_product_cubic_bound]
  have la : 0 ≤ Real.log ((k : ℝ) + 1) := Real.log_nonneg (by linarith)
  have lb : 0 ≤ Real.log ((B : ℝ) + 1) := Real.log_nonneg (by linarith)
  have lc : Real.log ((B : ℝ) + 1) ≤ Real.log ((B : ℝ) + 2) := Real.log_le_log (by linarith) (by linarith)
  nlinarith [mul_nonneg transition_matrix_existence (sub_nonneg.2 lc), la, lb, lc]

end bounded_height_framework_2.algebraic_number_theory_minkowski.extended_hypotheses_spectral_sl2_analytic_3
