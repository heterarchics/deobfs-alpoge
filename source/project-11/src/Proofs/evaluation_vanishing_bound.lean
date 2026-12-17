import Proofs.separation_variable_elimination
import Proofs.evaluation_floor_separation

section

noncomputable section
namespace multivariate_polynomial_homogeneous.minimal_poly_height_bounds.tower_data_probabilistic_independence_bounds
open bounded_height_framework bounded_height_framework.V bounded_height_framework.V.padic_derivative_nondegeneracy MvPolynomial
open bounded_height_framework.V.padic_derivative_nondegeneracy (edge_point padic_derivative_bound)
open Fintype (card)

namespace main_separation_hypothesis

theorem subtraction_chain_indicator_evaluation {σ R : Type} [Fintype σ] [CommRing R] (e v v' : σ → R)
    (f : MvPolynomial σ ℤ) :
    edge_point e (v - v') f = edge_point e v f - edge_point e v' f := by
  simp [edge_point, sub_mul, Finset.sum_sub_distrib]

theorem evaluation_vanishing_under_condition {σ : Type} [Fintype σ] {M : ℕ} {e v : σ → ℚ} {f : MvPolynomial σ ℤ}
    (h : padic_derivative_bound M e v f) (h0 : aeval e f = 0) : edge_point e v f = 0 := by
  have := Fact.mk Nat.prime_two
  have h2 := h 2 Nat.prime_two
  rw [h0, padicNorm.zero, zero_mul] at h2
  exact padicNorm.zero_of_padicNorm_eq_zero (le_antisymm h2 (padicNorm.nonneg _))

theorem bound_c_abs_L_le_abs_A {c ρ : ℕ} {η L h_zero_smul A polynomial_coefficients_and_size : ℝ} (hc : 0 < c) (hρ : 0 < ρ) (hη : 4 * c * ρ * η ≤ 1)
    (h1 : 4 * c * |h_zero_smul| ≤ |polynomial_coefficients_and_size|) (h2 : |L - h_zero_smul| ≤ 2 * ρ * |A - polynomial_coefficients_and_size|) (h3 : |A - polynomial_coefficients_and_size| ≤ η * |A|) :
    c * |L| ≤ |A| := by
  have hc1 : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have rho_cont_diff : (1 : ℝ) ≤ ρ := by exact_mod_cast hρ
  have h_rho_lower_bound : (1 : ℝ) ≤ c * ρ := one_le_mul_of_one_le_of_one_le hc1 rho_cont_diff
  have leading_coeff_abs_pos := abs_nonneg A
  have h_extra_19 : η ≤ 1 / 4 := by
    by_contra h0
    have h : 1 / 4 < η := lt_of_not_ge h0
    have : (4 : ℝ) * η ≤ 4 * (c * ρ) * η := by nlinarith
    nlinarith
  have h_trace_eq : η * |A| ≤ |A| / 4 := by nlinarith
  have h_coeff_size_bound : |polynomial_coefficients_and_size| ≤ |A| + |A - polynomial_coefficients_and_size| :=
    abs_le.2 ⟨by linarith [neg_abs_le A, le_abs_self (A - polynomial_coefficients_and_size)], by
        linarith [le_abs_self A, neg_abs_le (A - polynomial_coefficients_and_size)]⟩
  have h_reg_cond : |L| ≤ |h_zero_smul| + |L - h_zero_smul| :=
    abs_le.2 ⟨by linarith [neg_abs_le h_zero_smul, neg_abs_le (L - h_zero_smul)], by
        linarith [le_abs_self h_zero_smul, le_abs_self (L - h_zero_smul)]⟩
  have first_map_eq : 4 * (c * |h_zero_smul|) ≤ |A| + |A| / 4 := by linarith
  have h_second_in_k0 : c * |L - h_zero_smul| ≤ |A| / 2 := by
    calc (c : ℝ) * |L - h_zero_smul| ≤ c * (2 * ρ * (η * |A|)) := by gcongr; exact h2.trans (by gcongr)
      _ = (4 * c * ρ * η) * |A| / 2 := by ring
      _ ≤ 1 * |A| / 2 := by gcongr
      _ = |A| / 2 := by ring
  have supported_by_k := mul_le_mul_of_nonneg_left h_reg_cond (by positivity : (0 : ℝ) ≤ c)
  nlinarith

end main_separation_hypothesis

theorem main_result_29 : main_separation_hypothesis := by
  intro c M k ρ σ Φ _ _ ξ η e hc hρ hη gen_val_le_one box_extension_bound
  classical
  set y : Option (Fin k) × σ → ℚ := fun l => e l.1 l.2 with hy
  set K : ℕ := 4 * c * ρ with hK
  have noetherian_factorization : 2 * K < 8 * c * ρ + 1 := by rw [hK]; ring_nf; omega
  let idx : ℚ → Fin (8 * c * ρ + 1) := fun t =>
    ⟨min (Int.toNat (⌊(4 * c : ℚ) * t⌋ + K)) (2 * K), lt_of_le_of_lt (min_le_right _ _) noetherian_factorization⟩
  let ratio : (Option (Fin k) × σ → ℚ) → Φ → ℚ := fun w i =>
    edge_point y w (rename (Prod.mk (none : Option (Fin k))) (ξ i)) / aeval y
        (rename (Prod.mk (none : Option (Fin k))) (ξ i))
  let eqv : (Φ → Fin (8 * c * ρ + 1)) ≃ Fin ((8 * c * ρ + 1) ^ card Φ) :=
    Fintype.equivFinOfCardEq (by simp)
  refine ⟨fun w => eqv fun i => idx (ratio w i), ?_⟩
  rintro ⟨v, v', kernel_nonzero, hcol, hsym⟩
  set d := v - v' with hd
  have hA : ∀ (j : Option (Fin k)) (f : MvPolynomial σ ℤ), aeval y (rename (Prod.mk j) f) =
      aeval (e j) f := by
    intro j f; rw [aeval_rename]; rfl
  have h_theta_3 : ∀ (j : Option (Fin k)) (f : MvPolynomial σ ℤ),
      edge_point y d (rename (Prod.mk j) f) = edge_point (e j) (fun l => d (j, l)) f := by
    intro j f; rw [minimal_poly_height_bounds.evaluation_floor_separation.evaluation_rename_injective (Prod.mk_right_injective j)]; rfl
  have house_zero_eq_zero_house_function_and_theta_polynomials : ∀ p, aeval y (extend_polynomials_with_option k ξ p) = 0 → edge_point y d (extend_polynomials_with_option k ξ p) = 0 :=
    fun p h0 => main_separation_hypothesis.evaluation_vanishing_under_condition (hsym p).1 h0
  have hdiff : ∀ p, |edge_point y d (extend_polynomials_with_option k ξ p)| ≤
      2 * ρ * |aeval y (extend_polynomials_with_option k ξ p)| := by
    intro p
    by_cases h0 : aeval y (extend_polynomials_with_option k ξ p) = 0
    · rw [house_zero_eq_zero_house_function_and_theta_polynomials p h0, h0]; simp
    · obtain ⟨exponential_size_bound, product_le_exponential⟩ := (hsym p).2 h0
      rw [hd, main_separation_hypothesis.subtraction_chain_indicator_evaluation]
      calc |edge_point y v (extend_polynomials_with_option k ξ p) - edge_point y v' (extend_polynomials_with_option k ξ p)|
          ≤ |edge_point y v (extend_polynomials_with_option k ξ p)| + |edge_point y v' (extend_polynomials_with_option k ξ p)| := abs_sub _ _
        _ ≤ 2 * ρ * |aeval y (extend_polynomials_with_option k ξ p)| := by linarith
  have h_norm_bound_9 : ∀ i, 4 * c * |edge_point y d (rename (Prod.mk (none : Option (Fin k))) (ξ i))| ≤
      |aeval y (rename (Prod.mk (none : Option (Fin k))) (ξ i))| := by
    intro i
    have hs : extend_polynomials_with_option k ξ (Sum.inl (none, i)) =
        rename (Prod.mk (none : Option (Fin k))) (ξ i) := rfl
    by_cases h0 : aeval y (rename (Prod.mk (none : Option (Fin k))) (ξ i)) = 0
    · rw [← hs] at h0 ⊢; rw [house_zero_eq_zero_house_function_and_theta_polynomials _ h0, h0]; simp
    · obtain ⟨exponential_size_bound, product_le_exponential⟩ := (hsym (Sum.inl (none, i))).2 (hs ▸ h0)
      rw [hs] at exponential_size_bound product_le_exponential
      set f := rename (Prod.mk (none : Option (Fin k))) (ξ i) with hf
      have hpos : 0 < |aeval y f| := abs_pos.2 h0
      have hr : ∀ w, |edge_point y w f| ≤ ρ * |aeval y f| → |ratio w i| ≤ ρ := by
        intro w hw
        show |edge_point y w f / aeval y f| ≤ ρ
        rw [abs_div, div_le_iff₀ hpos]; exact hw
      have hidx : idx (ratio v i) = idx (ratio v' i) := congrFun (eqv.injective hcol) i
      have h_approx_bound_4 := minimal_poly_height_bounds.evaluation_floor_separation.floor_separation_bound (c := 4 * c) (B := ρ)
          (K := K)
        (by positivity) (le_of_eq (by rw [hK]; push_cast; ring)) (hr v exponential_size_bound) (hr v' product_le_exponential)
            (congrArg Fin.val hidx)
      have hLr : edge_point y d f = aeval y f * (ratio v i - ratio v' i) := by
        rw [hd, main_separation_hypothesis.subtraction_chain_indicator_evaluation, mul_sub]
        show _ = aeval y f * (edge_point y v f / aeval y f) - aeval y f * (edge_point y v' f / aeval y f)
        rw [mul_div_cancel₀ _ h0, mul_div_cancel₀ _ h0]
      rw [hLr, abs_mul]
      have h4 : (0 : ℚ) < 4 * c := by positivity
      calc (4 * c : ℚ) * (|aeval y f| * |ratio v i - ratio v' i|) ≤
            4 * c * (|aeval y f| * (1 / (4 * c))) := by
            gcongr
        _ = |aeval y f| := by field_simp
  have hsize : ∀ (j : Option (Fin k)) (i : Φ), (c : ℚ) * |edge_point (e j) (fun l => d (j, l)) (ξ i)| ≤
      |aeval (e j) (ξ i)| := by
    rintro (_ | j) i
    · have h := h_norm_bound_9 i
      rw [h_theta_3, hA] at h
      have : (c : ℚ) * |edge_point (e none) (fun l => d (none, l)) (ξ i)| ≤
          4 * c * |edge_point (e none) (fun l => d (none, l)) (ξ i)| := by
        have := abs_nonneg (edge_point (e none) (fun l => d (none, l)) (ξ i))
        nlinarith
      linarith
    · have h1 := h_norm_bound_9 i
      have h2 := hdiff (Sum.inr (j, i))
      have hs : extend_polynomials_with_option k ξ (Sum.inr (j, i)) =
          rename (Prod.mk (some j)) (ξ i) - rename (Prod.mk (none : Option (Fin k))) (ξ i) := rfl
      rw [hs, minimal_poly_height_bounds.evaluation_floor_separation.evaluation_subtraction_evaluation_floor_separation, map_sub, h_theta_3, h_theta_3, hA, hA] at h2
      rw [h_theta_3, hA] at h1
      have h3 := box_extension_bound j i
      generalize edge_point (e (some j)) (fun l => d (some j, l)) (ξ i) = L at h2 ⊢
      generalize edge_point (e none) (fun l => d (none, l)) (ξ i) = h_zero_smul at h1 h2
      generalize aeval (e (some j)) (ξ i) = A at h2 h3 ⊢
      generalize aeval (e none) (ξ i) = polynomial_coefficients_and_size at h1 h2 h3
      have h_coeff_eq_3 : 4 * (c : ℝ) * |(h_zero_smul : ℝ)| ≤ |(polynomial_coefficients_and_size : ℝ)| := by exact_mod_cast h1
      have h2' : |(L : ℝ) - h_zero_smul| ≤ 2 * ρ * |(A : ℝ) - polynomial_coefficients_and_size| := by exact_mod_cast h2
      have h_g3_fixed : |(A : ℝ) - polynomial_coefficients_and_size| ≤ η * |(A : ℝ)| := by exact_mod_cast h3
      have := main_separation_hypothesis.bound_c_abs_L_le_abs_A hc hρ hη h_coeff_eq_3 h2' h_g3_fixed
      exact_mod_cast this
  have h_claim : ∀ j, (fun l => d (j, l)) = 0 := by
    intro j
    apply gen_val_le_one j
    intro i
    refine ⟨hsize j i, fun q hq => ?_⟩
    have h := (hsym (Sum.inl (j, i))).1 q hq
    have hs : extend_polynomials_with_option k ξ (Sum.inl (j, i)) = rename (Prod.mk j) (ξ i) := rfl
    rw [hs, h_theta_3, hA] at h
    exact h
  exact kernel_nonzero (sub_eq_zero.1 (funext fun l => congrFun (h_claim l.1) l.2))

end multivariate_polynomial_homogeneous.minimal_poly_height_bounds.tower_data_probabilistic_independence_bounds
