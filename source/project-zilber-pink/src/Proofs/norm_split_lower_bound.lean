import Proofs.theta_function_lattice
import Proofs.theta_series_fiber
import Proofs.mod_decomposition_galois

set_option autoImplicit false

noncomputable section
namespace theta_series_lie_algebra.B
open bounded_height_framework.gaussian_theta_transformations Matrix Complex matrix_quadratic_form_bounds

theorem norm_identity_split_real_complex {g M : ℕ} (τ : triplet_structure g) (y : fin_g_coproduct g → ℝ) (c : separating_model_data g M) : ‖box_sum_over_finite_set M τ y c‖ =
    ‖shifted_lattice_sum 0 τ (fun j => -(((c (.inr j) : ℕ) : ℝ) / M + y (.inr j)))
      fun j => ((((c (.inl j) : ℕ) : ℝ) / M + y (.inl j) : ℝ) : ℂ)‖ := by
  rw [box_sum_over_finite_set, norm_eq_norm_2, eq_complex_dot, theta_function_factorization_theta_series_quadratic_forms, norm_mul, add_zero, norm_exp_lam_k]
  have : ∀ x : fin_g_coproduct g → ℝ, (embed_inr_to_complex x ⬝ᵥ main_result_step_two x / 2).im = 0 := fun x => by simp [main_result_step_two, embed_inr_to_complex, dotProduct, im_sum]
  rw [this, mul_zero, neg_zero, Real.exp_zero, one_mul]
  rfl

theorem product_sd_lower_bound_base_case : lub_bound_property := by
  intro g c hc
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hc
  obtain ⟨D, hD, hdc_2⟩ : ∃ D : ℕ, 0 < D ∧ 1 / (D : ℝ) ≤ c := ⟨n + 1, n.succ_pos, by push_cast; exact hn.le⟩
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  obtain ⟨C₀, hC₀⟩ := uniform_bound_complex_gaussian (g := g) 0 hc
  refine ⟨1 + 4 * g * D ^ 2 + 4 * 3 ^ (g + 16 * g * D ^ 2) * D ^ 2, by positivity, fun M hM hd => ?_⟩
  have hR := rational_simplified_lattice_bound (g := g) hD (Nat.le_of_dvd hM hd)
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hp : 0 ≤ Real.pi * (g * D) := by positivity
  refine ⟨max C₀ (Real.pi * (g * D) + 1), lt_max_of_lt_right (by positivity), fun τ ⟨hτ, r1, r2, minimum_exponential_sum_implies_zero_derivative, _⟩ y => ⟨?_, ?_⟩⟩
  · have hY : ∀ i, 0 ≤ (τ i i).im := fun i => hc.le.trans (r1 i)
    have det_map_eq : ∀ i j, 1 / (D : ℝ) * |(τ i j).im| ≤ (τ i i).im := fun i j =>
      (mul_le_mul_of_nonneg_right hdc_2 (abs_nonneg _)).trans (r2 i j)
    choose a p hk using fun j => extended_scheme_height_properties.int_mod_decomposition hM ⌊-(M * y (.inr j))⌋
    let u : Fin g → ℝ := fun j => -y (.inr j) - (⌊-(M * y (.inr j))⌋ : ℝ) / M
    have hu : ∀ j, |(M : ℝ) * u j| ≤ 1 := fun j => by
      have e : (M : ℝ) * u j = Int.fract (-(M * y (.inr j))) := by simp only [u, Int.fract]; field_simp
      rw [e, abs_of_nonneg (Int.fract_nonneg _)]; exact (Int.fract_lt_one _).le
    have hu' : ∀ j, |u j| ≤ 1 := fun j => by
      have := hu j
      rw [abs_mul, abs_of_nonneg (by linarith)] at this
      nlinarith [abs_nonneg (u j)]
    have h1 := hR τ ⟨hτ, fun x => (mul_le_mul_of_nonneg_right hdc_2
      (Finset.sum_nonneg fun i _ => mul_nonneg (hY i) (sq_nonneg _))).trans (minimum_exponential_sum_implies_zero_derivative x), fun j => hdc_2.trans (r1 j), det_map_eq⟩
      u (fun j => y (.inl j)) hu
    have h2 : ‖scaled_lattice_sum 0 M τ u fun j => (y (.inl j) : ℂ)‖ ≤ ‖box_sum_over_finite_set M τ y‖ := by
      rw [multiset_sum_exp_shift_identity 0 hM hτ, norm_mul, norm_inv, norm_pow, Complex.norm_natCast,
        inv_mul_le_iff₀ (by positivity)]
      refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ ‖box_sum_over_finite_set M τ y‖ fun b _ => ?_).trans (by simp))
      refine le_trans (le_of_eq ?_) (norm_le_pi_norm (box_sum_over_finite_set M τ y) (Sum.elim b a))
      have e1 : (fun j => -((((Sum.elim b a : separating_model_data g M) (.inr j) : ℕ) : ℝ) / M + y (.inr j))) = fun j => u j + p j := by
        funext j
        have : (⌊-(M * y (.inr j))⌋ : ℝ) = (a j : ℕ) + M * p j := by exact_mod_cast hk j
        simp only [u, this, Sum.elim_inr]
        field_simp; ring
      have e2 : ‖exp (-(2 * Real.pi * I * ∑ j, (u j : ℂ) * ((b j : ℕ) : ℂ) / M))‖ = 1 := by
        have := exp_norm_one (-∑ j, u j * ((b j : ℕ) : ℝ) / M)
        rw [ex] at this
        push_cast at this
        rwa [mul_neg] at this
      rw [norm_identity_split_real_complex, e1, integer_shift_first_arg, norm_mul, e2, one_mul]
      congr 2
      funext j
      simp [add_comm]
    have h3 : ‖gaussian_exponential_summand τ 0 u‖ = Real.exp (-(Real.pi * ∑ i, ∑ j, u i * ((τ i j).im * u j))) := by
      have : ((fun j => (u j : ℂ)) ⬝ᵥ τ *ᵥ fun j => (u j : ℂ)).im = ∑ i, ∑ j, u i * ((τ i j).im * u j) := by
        simp [dotProduct, mulVec, im_sum, Finset.mul_sum]
      rw [gaussian_exponential_summand, norm_exp, ← this]
      simp
    have h4 : ∑ i, ∑ j, u i * ((τ i j).im * u j) ≤ g * D * sum_of_diagonal_imaginary_parts τ := by
      rw [sum_of_diagonal_imaginary_parts, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => (Finset.sum_le_card_nsmul _ _ (D * (τ i i).im) fun j _ => ?_).trans
        (by simp [mul_assoc])
      have k := det_map_eq i j
      rw [one_div, inv_mul_le_iff₀ hD'] at k
      refine (le_abs_self _).trans (le_trans ?_ k)
      rw [abs_mul, abs_mul]
      exact (mul_le_of_le_one_left (by positivity) (hu' i)).trans (mul_le_of_le_one_right (abs_nonneg _) (hu' j))
    have ht : 0 ≤ sum_of_diagonal_imaginary_parts τ := Finset.sum_nonneg fun i _ => hY i
    refine le_trans ?_ (h1.trans h2)
    have h5 := le_max_right C₀ (Real.pi * (g * D) + 1)
    generalize max C₀ (Real.pi * (g * D) + 1) = C at h5 ⊢
    have reduction_coordinate_height_dichotomy : Real.exp (-(C * (1 + sum_of_diagonal_imaginary_parts τ))) ≤ ‖gaussian_exponential_summand τ 0 u‖ * Real.exp (-1) := by
      rw [h3, ← Real.exp_add, Real.exp_le_exp]
      nlinarith [mul_le_mul_of_nonneg_left h4 Real.pi_pos.le, mul_le_mul_of_nonneg_right h5 ht]
    nlinarith [Real.exp_neg_one_lt_d9, norm_nonneg (gaussian_exponential_summand τ 0 u)]
  · refine (pi_norm_le_iff_of_nonneg (le_max_of_le_right (by positivity))).2 fun k => ?_
    rw [norm_identity_split_real_complex]
    exact (hC₀ τ ⟨hτ, minimum_exponential_sum_implies_zero_derivative, r1, r2⟩ _ _).trans (le_max_left _ _)

theorem period_domain_main_conjecture (hB : divisibility_base_property) (hR : self_referential_property) (hA : tree_edge) (h7 : integral_closure_valuation_2) (hG : self_referential_minimal_divisor) (hL : lub_bound_property) : base_data_existence_prop := by
  intro g
  obtain ⟨c, hc, h_main_bound_2⟩ := hR g
  obtain ⟨c', η, h1, h2, h3, ball_bounded_prop⟩ := hA g c hc
  refine chain_threshold_structure.mono (chain_threshold_structure.tower_le_prod (hB g c' h1) (chain_threshold_structure.tower_le_prod (hL g c' h1) (hG g))) fun M hM ⟨⟨h4, 𝒯, hb⟩, hl, hg⟩ => ?_
  exact ⟨c', 𝒯, ⟨hM, h4, c, c', η, h1, h2, h3, h_main_bound_2, ball_bounded_prop, hb⟩,
    ⟨h1, fun τ hτ => (h_main_bound_2 τ hτ).imp fun γ h => (h7 g).2.1 c c' _ h1 h2 h⟩, hb, hl, hg⟩

end theta_series_lie_algebra.B
