module
public import Proofs.theta_kernel_inner_product
public import Proofs.exponential_log_bounds

@[expose] public section

namespace valuation_height_bounds_4

open Matrix Real UpperHalfPlane
open scoped MatrixGroups ComplexConjugate

open theta_energy_estimates.height_bound_system theta_energy_estimates.stabilizer_bilinear_form_bound theta_energy_estimates.theta_kernel_operator_norm
  theta_energy_estimates.exponential_log_bounds_2 in
theorem composite_hypothesis_for_main_holds : theta_energy_estimates := by
  intro hE hW hU p n _ κ ρ J τ hp hn hκ hρ _ hneg left_kernel_of_one_minus_eps hτ hy house_zero_eq_zero_house_function_and_theta_polynomials
  have hL := log_p_lower_bound_weaker hp
  have nonneg_eight_m0 := p_lower_bound_10k hp
  have hy1 : 1 ≤ τ.im := by
    have : (1 : ℝ) ≤ Real.log p ^ 20 := one_le_pow₀ (by linarith)
    linarith
  set S := ∑ c : Fin 3 → ZMod 48, ‖evaluate_kappa_at_c κ c‖ * ∏ i, squared_norm_sum_theta_sum_energy_bound (fun x : ZMod p => theta_series_component (c i) τ x) with hS
  have hpos : ∀ d : ZMod 48, 0 < squared_norm_sum_theta_sum_energy_bound (fun x : ZMod p => theta_series_component d τ x) := fun d =>
    lt_of_lt_of_le (by positivity) (theta_energy_lower_bound d τ hy1 nonneg_eight_m0)
  have hS0 : 0 < S := by
    obtain ⟨c, hc⟩ : ∃ c : Fin 3 → ZMod 48, evaluate_kappa_at_c κ c ≠ 0 := by
      have key : ∀ v : Fin 3 → ℤ, (6 : ℤ) ∣ ∑ i, v i ∧ v ⬝ᵥ v ≡ 2 * n [ZMOD 48] →
          (fun i => (((v i : ZMod 48)).val : ℤ)) = v → ∃ c : Fin 3 → ZMod 48, evaluate_kappa_at_c κ c ≠ 0 := by
        intro v boolean_component_weight complex_sign_to_zmod2
        refine ⟨fun i => (v i : ZMod 48), ?_⟩
        have h1 := hκ.1 v
        simp only [boolean_component_weight, and_self, ↓reduceIte] at h1
        simp only [evaluate_kappa_at_c, complex_sign_to_zmod2, ne_eq, Int.cast_eq_zero]
        intro h0
        rw [h0] at h1
        norm_num at h1
      rcases hn with rfl | rfl | rfl | rfl
      · exact key ![1, 47, 0] ⟨by simp [Fin.sum_univ_three], by simp [Int.ModEq, dotProduct, Fin.sum_univ_three]⟩ (by funext i; fin_cases i <;> rfl)
      · exact key ![3, 2, 1] ⟨by simp [Fin.sum_univ_three], by simp [Int.ModEq, dotProduct, Fin.sum_univ_three]⟩ (by funext i; fin_cases i <;> rfl)
      · exact key ![3, 4, 47] ⟨by simp [Fin.sum_univ_three], by simp [Int.ModEq, dotProduct, Fin.sum_univ_three]⟩ (by funext i; fin_cases i <;> rfl)
      · exact key ![5, 45, 46] ⟨by simp [Fin.sum_univ_three], by simp [Int.ModEq, dotProduct, Fin.sum_univ_three]⟩ (by funext i; fin_cases i <;> rfl)
    have hle : ‖evaluate_kappa_at_c κ c‖ * ∏ i, squared_norm_sum_theta_sum_energy_bound (fun x : ZMod p => theta_series_component (c i) τ x) ≤ S := by
      rw [hS]
      exact Finset.single_le_sum (f := fun c : Fin 3 → ZMod 48 =>
        ‖evaluate_kappa_at_c κ c‖ * ∏ i, squared_norm_sum_theta_sum_energy_bound (fun x : ZMod p => theta_series_component (c i) τ x))
        (fun c _ => mul_nonneg (norm_nonneg _) (Finset.prod_nonneg fun i _ => (hpos (c i)).le)) (a := c) (by simp only [Finset.mem_univ])
    exact lt_of_lt_of_le (mul_pos (norm_pos_iff.2 hc) (Finset.prod_pos fun i _ => hpos (c i))) hle
  set θ := theta_series_mod_p (p := p) κ τ with hθ
  set N := stabilizer_orbit_set J with hN
  have : Fact (2 < p) := ⟨by omega⟩
  have h_dist_bound_5 : (1 : SL(2, ZMod p)) ∈ N := by simp [hN, stabilizer_orbit_set]
  have neg_one_mem_n : (-1 : SL(2, ZMod p)) ∈ N := by simp [hN, stabilizer_orbit_set]
  have kernel_nonzero : (-1 : SL(2, ZMod p)) ≠ 1 := by
    intro h
    have := congrArg (fun g : SL(2, ZMod p) => g 0 0) h
    simp at this
    exact ZMod.neg_one_ne_one this
  have s_cubed_cubed_le_x_cubed : ∀ φ : (Fin 3 → ZMod p) → ℂ, weil_tensor_action ρ 1 φ = φ := by
    intro φ
    funext x
    simp only [weil_tensor_action, map_one, Matrix.one_apply]
    rw [Finset.sum_eq_single x]
    · simp
    · intro y _ hxy
      obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
        by_contra h
        push Not at h
        exact hxy (funext h).symm
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi]), zero_mul]
    · simp
  have psi_single_dot_v_eq_psi_v : ∀ φ : (Fin 3 → ZMod p) → ℂ, star φ ⬝ᵥ φ = ((∑ x, ‖φ x‖ ^ 2 : ℝ) : ℂ) := by
    intro φ
    simp only [dotProduct, Pi.star_apply]
    push_cast
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Complex.star_def, Complex.conj_mul']
  have h0 : ∑ g ∈ N, star θ ⬝ᵥ weil_tensor_action ρ g θ = 0 := by
    have : star θ ⬝ᵥ orbit_sum_weil_action ρ J θ = 0 := by rw [house_zero_eq_zero_house_function_and_theta_polynomials]; simp
    rw [← this]
    simp only [orbit_sum_weil_action, dotProduct, Finset.sum_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
  set N' := (N.erase 1).erase (-1) with hN'
  have hsplit : ∑ g ∈ N, star θ ⬝ᵥ weil_tensor_action ρ g θ = star θ ⬝ᵥ weil_tensor_action ρ 1 θ +
      star θ ⬝ᵥ weil_tensor_action ρ (-1) θ + ∑ g ∈ N', star θ ⬝ᵥ weil_tensor_action ρ g θ := by
    rw [← Finset.add_sum_erase N _ h_dist_bound_5, ← Finset.add_sum_erase (N.erase 1) _ (Finset.mem_erase.2 ⟨kernel_nonzero, neg_one_mem_n⟩)]
    ring
  set Θ := ∑ x, ‖θ x‖ ^ 2 with hΘ
  have theta_sum_bound_2 : 2 * Θ ≤ ∑ g ∈ N', ‖star θ ⬝ᵥ weil_tensor_action ρ g θ‖ := by
    rw [s_cubed_cubed_le_x_cubed, hneg, psi_single_dot_v_eq_psi_v, h0] at hsplit
    have heq : (((2 * Θ : ℝ)) : ℂ) = -∑ g ∈ N', star θ ⬝ᵥ weil_tensor_action ρ g θ := by
      rw [hΘ]
      push_cast at hsplit ⊢
      linear_combination (-1 : ℂ) * hsplit
    have := congrArg norm heq
    rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (by norm_num) (Finset.sum_nonneg fun x _ => sq_nonneg _))] at this
    rw [this]
    exact norm_sum_le _ _
  have hsub : ∀ (P : SL(2, ZMod p) → Prop) [DecidablePred P], N'.filter P ⊆ N := by
    intro P _ g hg
    simp only [Finset.mem_filter, hN', Finset.mem_erase] at hg
    exact hg.1.2.2
  have card_bound_9 : ∀ (P : SL(2, ZMod p) → Prop) [DecidablePred P], ((N'.filter P).card : ℝ) ≤ 4 * p := by
    intro P _
    exact_mod_cast (Finset.card_le_card (hsub P)).trans (matrix_set_card_le_p4 left_kernel_of_one_minus_eps)
  have h_card_bound_27 : ((N'.filter fun g : SL(2, ZMod p) => g 1 0 = 0).card : ℝ) ≤ 4 * p := card_bound_9 _
  have h_exp_nonneg : 0 ≤ 48 ^ 3 * (Real.exp (-(π * τ.im * p / (48 * p))) * (40 * p) ^ 2 /
      (Real.exp (-(200 * π * τ.im / p)) / 4)) * S := mul_nonneg (by positivity) hS0.le
  have hA : ∑ g ∈ N'.filter (fun g : SL(2, ZMod p) => g 1 0 = 0), ‖star θ ⬝ᵥ weil_tensor_action ρ g θ‖ ≤
      4 * p * (48 ^ 3 * (Real.exp (-(π * τ.im * p / (48 * p))) * (40 * p) ^ 2 /
        (Real.exp (-(200 * π * τ.im / p)) / 4)) * S) := by
    calc _ ≤ ∑ g ∈ N'.filter (fun g : SL(2, ZMod p) => g 1 0 = 0), 48 ^ 3 * (Real.exp (-(π * τ.im * p / (48 * p))) *
          (40 * p) ^ 2 / (Real.exp (-(200 * π * τ.im / p)) / 4)) * S := by
          refine Finset.sum_le_sum fun g hg => ?_
          simp only [Finset.mem_filter, hN', Finset.mem_erase] at hg
          exact theta_function_matrix_coefficient_bound hκ hn hρ left_kernel_of_one_minus_eps τ hy1 nonneg_eight_m0 hg.1.2.2 hg.2 hg.1.2.1 hg.1.1
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right h_card_bound_27 h_exp_nonneg
  have hB : ∑ g ∈ N'.filter (fun g : SL(2, ZMod p) => ¬ g 1 0 = 0), ‖star θ ⬝ᵥ weil_tensor_action ρ g θ‖ ≤
      48 ^ 3 * S * ∑ g ∈ N'.filter (fun g : SL(2, ZMod p) => ¬ g 1 0 = 0), operator_norm_quantity ρ τ g ^ 3 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun g _ => ?_
    have := theta_function_coefficient_bound_general hκ ρ τ hy1 nonneg_eight_m0 g
    linarith
  set X := 48 ^ 2 * (10 ^ 4 * (1 + √(p / τ.im)) ^ 2 / p) with hX
  have hrX : ∀ g ∈ N'.filter (fun g : SL(2, ZMod p) => ¬ g 1 0 = 0), operator_norm_quantity ρ τ g ≤ √X := by
    intro g hg
    simp only [Finset.mem_filter] at hg
    exact (le_abs_self _).trans (Real.abs_le_sqrt (operator_norm_bound_nonzero_lower_entry hU hp hρ hτ hg.2))
  have hr0 : ∀ g, 0 ≤ operator_norm_quantity ρ τ g := fun g => Real.sqrt_nonneg _
  have h_poly_ineq_2 : ∀ g ∈ N'.filter (fun g : SL(2, ZMod p) => ¬ g 1 0 = 0),
      operator_norm_quantity ρ τ g ^ 3 ≤ operator_norm_quantity ρ τ g ^ 2 * √X := by
    intro g hg
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_left (hrX g hg) (sq_nonneg _)
  have hε : 48 ^ 3 * ∑ g ∈ N'.filter (fun g : SL(2, ZMod p) => ¬ g 1 0 = 0), operator_norm_quantity ρ τ g ^ 3 ≤ 1 / 10 := by
    by_cases p_j_eq_two_false : τ.im ≤ (p : ℝ) ^ (9 / 10 : ℝ)
    · obtain ⟨hA1, hAB, integrality_adjoint_kernel_2, pow_four_le_eight, h_j_bound_2⟩ := floor_product_main_bound hp hy p_j_eq_two_false
      refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) h_j_bound_2
      calc _ ≤ ∑ g ∈ N'.filter (fun g : SL(2, ZMod p) => ¬ g 1 0 = 0), operator_norm_quantity ρ τ g ^ 2 * √X :=
            Finset.sum_le_sum h_poly_ineq_2
        _ ≤ ∑ g ∈ N, operator_norm_quantity ρ τ g ^ 2 * √X := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun g _ _ => mul_nonneg (sq_nonneg _) (Real.sqrt_nonneg _)
            exact hsub _
        _ = (∑ g ∈ N, operator_norm_quantity ρ τ g ^ 2) * √X := by rw [Finset.sum_mul]
        _ ≤ _ := by
            refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
            calc _ ≤ ∑ g ∈ N, 48 ^ 2 * ((2 * (p : ℝ) ^ 2 / (p : ℝ) ^ 9 +
                  ((quadratic_residue_pairs p ⌊Real.log p * √(p / τ.im)⌋₊ ⌊100 * Real.log p * √(p * τ.im)⌋₊).filter
                    fun v => g.1 *ᵥ v ∈ quadratic_residue_pairs p ⌊Real.log p * √(p / τ.im)⌋₊
                      ⌊100 * Real.log p * √(p * τ.im)⌋₊).card) / p) :=
                  Finset.sum_le_sum fun g _ => operator_norm_bound_small_im hW hU hp hρ hτ p_j_eq_two_false g
              _ = 48 ^ 2 * ((N.card * (2 * (p : ℝ) ^ 2 / (p : ℝ) ^ 9) +
                  ((∑ g ∈ N, ((quadratic_residue_pairs p ⌊Real.log p * √(p / τ.im)⌋₊ ⌊100 * Real.log p * √(p * τ.im)⌋₊).filter
                    fun v => g.1 *ᵥ v ∈ quadratic_residue_pairs p ⌊Real.log p * √(p / τ.im)⌋₊
                      ⌊100 * Real.log p * √(p * τ.im)⌋₊).card : ℕ) : ℝ)) / p) := by
                  rw [← Finset.mul_sum, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
                  push_cast
                  ring
              _ ≤ _ := by
                  have hc := matrix_set_card_le_p4 left_kernel_of_one_minus_eps
                  have height_product_bound_height_invariance_and_dependence := box_count_bound hE left_kernel_of_one_minus_eps _ _ hA1 hAB integrality_adjoint_kernel_2 pow_four_le_eight
                  have pow_le_house_pow : (N.card : ℝ) ≤ 4 * p := by exact_mod_cast hc
                  gcongr
    · push Not at p_j_eq_two_false
      have hh := sqrt_ratio_expression_bound hp p_j_eq_two_false
      rw [← hX] at hh
      refine le_trans (mul_le_mul_of_nonneg_left (?_ : _ ≤ 4 * p * X * √X) (by norm_num)) (le_of_eq_of_le (by ring) hh)
      calc _ ≤ ∑ g ∈ N'.filter (fun g : SL(2, ZMod p) => ¬ g 1 0 = 0), X * √X := by
            refine Finset.sum_le_sum fun g hg => (h_poly_ineq_2 g hg).trans ?_
            refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
            simp only [Finset.mem_filter] at hg
            exact operator_norm_bound_nonzero_lower_entry hU hp hρ hτ hg.2
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 4 * p * (X * √X) := mul_le_mul_of_nonneg_right (card_bound_9 _) (mul_nonneg (by rw [hX]; positivity) (Real.sqrt_nonneg _))
        _ = 4 * p * X * √X := by ring
  have h_shift_degree_eq := exponential_ratio_bound hp hy1
  have ideal_restriction_norm_bound := scaled_exponential_ratio_bound hp hy
  have h_log_height_bound_2 := theta_series_norm_lower_bound hκ τ hy1 nonneg_eight_m0
  have hsum := Finset.sum_filter_add_sum_filter_not N' (fun g : SL(2, ZMod p) => g 1 0 = 0)
    (fun g => ‖star θ ⬝ᵥ weil_tensor_action ρ g θ‖)
  have e1 : 4 * p * (48 ^ 3 * (Real.exp (-(π * τ.im * p / (48 * p))) * (40 * p) ^ 2 /
      (Real.exp (-(200 * π * τ.im / p)) / 4)) * S) ≤ S / 10 := by
    have := mul_le_mul_of_nonneg_right ideal_restriction_norm_bound hS0.le
    linarith
  have e2 : 48 ^ 3 * S * ∑ g ∈ N'.filter (fun g : SL(2, ZMod p) => ¬ g 1 0 = 0), operator_norm_quantity ρ τ g ^ 3 ≤ S / 10 := by
    have := mul_le_mul_of_nonneg_right hε hS0.le
    linarith
  have eval_rename_sum_inr_eq_aeval_map : (1 - 1 / 10) * S ≤ Θ := by
    refine le_trans ?_ h_log_height_bound_2
    exact mul_le_mul_of_nonneg_right (by linarith) hS0.le
  linarith

end valuation_height_bounds_4
