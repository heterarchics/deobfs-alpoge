module
public import Proofs.tower_two_security_bound
public import Proofs.theta_function_inner_prod
public import Proofs.theta_orthogonality_bounds

@[expose] public section

namespace valuation_height_bounds_4.theta_function_inner_product

open Real UpperHalfPlane Matrix
open scoped MatrixGroups

variable {p : ℕ} [Fact p.Prime]

theorem norm_bound_theta_function_inner_product (φ : ZMod p → ℂ) (s t : ZMod p) : ‖bilinear_sum_over_zmod_p φ s t‖ ≤ l2_norm_theta_function_inner_product φ ^ 2 := by
  unfold bilinear_sum_over_zmod_p
  refine (norm_sum_le _ _).trans ?_
  have h1 : ∀ x, ‖φ (x + s) * (starRingEnd ℂ) (φ x) * scaled_additive_character (-(2 * x + s) * t)‖ =
      ‖φ (x + s)‖ * ‖φ x‖ := by
    intro x
    rw [norm_mul, norm_mul, Complex.norm_conj, gauss_sum_unit_norm, mul_one]
  simp only [h1]
  refine (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans (le_of_eq ?_)
  have hs : ∑ x : ZMod p, ‖φ (x + s)‖ ^ 2 = ∑ x, ‖φ x‖ ^ 2 :=
    Fintype.sum_equiv (Equiv.addRight s) _ _ fun x => rfl
  rw [hs, l2_norm_theta_function_inner_product, sq]

theorem norm_squared_bound_sl2_action (hW : spectral_norm_inequality) (hU : theta_sum_and_bilinear_bound)
    {ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ} (hρ : is_valid_weil_representation ρ) (hp : security_parameter_bound ≤ p)
    {τ : ℍ} (hτ : τ ∈ ModularGroup.fd) (hy : τ.im ≤ (p : ℝ) ^ (9 / 10 : ℝ)) (g : SL(2, ZMod p))
    (c c' : ZMod 48) :
    ‖swap_properties (ρ g *ᵥ theta_series_component (p := p) c τ) (theta_series_component (p := p) c' τ)‖ ^ 2 ≤
      ((count_small_vectors_fixed_by_g τ.im g : ℝ) + 2 / (p : ℝ) ^ 7) / p *
        (l2_norm_theta_function_inner_product (theta_series_component (p := p) c τ) ^ 2 * l2_norm_theta_function_inner_product (theta_series_component (p := p) c' τ) ^ 2) := by
  classical
  set u := theta_series_component (p := p) c τ with hu
  set u' := theta_series_component (p := p) c' τ with hu'
  have p_ge_five : 5 ≤ p := p_at_least_five hp
  have hA : ∀ φ : ZMod p → ℂ, (∑ x, ‖φ x‖ ^ 2) = l2_norm_theta_function_inner_product φ ^ 2 := fun φ =>
    (Real.sq_sqrt (Finset.sum_nonneg fun _ _ => by positivity)).symm
  have hpos : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have h_first := hW p ρ p_ge_five hρ g u u'
  have heq : swap_properties (ρ g *ᵥ u) u' = star u' ⬝ᵥ (ρ g *ᵥ u) := by
    unfold swap_properties dotProduct
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Pi.star_apply, Complex.star_def, mul_comm]
  have h_poly_coeff_nonneg : 0 ≤ l2_norm_theta_function_inner_product u ^ 2 := by positivity
  have h_second_component_9 : 0 ≤ l2_norm_theta_function_inner_product u' ^ 2 := by positivity
  have exp_cancel : 0 ≤ l2_norm_theta_function_inner_product u ^ 2 * l2_norm_theta_function_inner_product u' ^ 2 := mul_nonneg h_poly_coeff_nonneg h_second_component_9
  have hq : (0 : ℝ) < (p : ℝ) ^ 9 := by positivity
  have h_j_bound_2 : l2_norm_theta_function_inner_product u ^ 2 * l2_norm_theta_function_inner_product u' ^ 2 * (1 / (p : ℝ) ^ 9) ≤
      l2_norm_theta_function_inner_product u ^ 2 * l2_norm_theta_function_inner_product u' ^ 2 * (2 / (p : ℝ) ^ 9) :=
    mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by norm_num) hq.le) exp_cancel
  have h_two_q_le_exp : (0 : ℝ) ≤ 2 / (p : ℝ) ^ 9 := by positivity
  have log_height_bound : ∀ v : Fin 2 → ZMod p,
      ‖bilinear_sum_over_zmod_p u (v 1) (v 0)‖ * ‖bilinear_sum_over_zmod_p u' ((g.1 *ᵥ v) 1) ((g.1 *ᵥ v) 0)‖ ≤
        l2_norm_theta_function_inner_product u ^ 2 * l2_norm_theta_function_inner_product u' ^ 2 *
          ((if vector_small_coefficients p τ.im v ∧ vector_small_coefficients p τ.im (g.1 *ᵥ v) then 1 else 0) + 2 / (p : ℝ) ^ 9) := by
    intro v
    have hb1 := (hU p c τ hp hτ).2 hy (v 1) (v 0)
    have hb2 := (hU p c' τ hp hτ).2 hy ((g.1 *ᵥ v) 1) ((g.1 *ᵥ v) 0)
    rw [hA u] at hb1
    rw [hA u'] at hb2
    have period_matrix_col0 := norm_bound_theta_function_inner_product u (v 1) (v 0)
    have between_points_inequality := norm_bound_theta_function_inner_product u' ((g.1 *ᵥ v) 1) ((g.1 *ᵥ v) 0)
    have n1 := norm_nonneg (bilinear_sum_over_zmod_p u (v 1) (v 0))
    have shift_two := norm_nonneg (bilinear_sum_over_zmod_p u' ((g.1 *ᵥ v) 1) ((g.1 *ᵥ v) 0))
    by_cases h : vector_small_coefficients p τ.im v ∧ vector_small_coefficients p τ.im (g.1 *ᵥ v)
    · rw [if_pos h]
      calc _ ≤ l2_norm_theta_function_inner_product u ^ 2 * l2_norm_theta_function_inner_product u' ^ 2 := mul_le_mul period_matrix_col0 between_points_inequality shift_two h_poly_coeff_nonneg
        _ ≤ _ := le_mul_of_one_le_right exp_cancel (by linarith)
    · rw [if_neg h, zero_add]
      rcases not_and_or.1 h with h1 | h1
      · have h_eq_8 : ‖bilinear_sum_over_zmod_p u (v 1) (v 0)‖ ≤ l2_norm_theta_function_inner_product u ^ 2 / (p : ℝ) ^ 9 := hb1.resolve_right h1
        calc _ ≤ l2_norm_theta_function_inner_product u ^ 2 / (p : ℝ) ^ 9 * l2_norm_theta_function_inner_product u' ^ 2 := mul_le_mul h_eq_8 between_points_inequality shift_two (by positivity)
          _ = l2_norm_theta_function_inner_product u ^ 2 * l2_norm_theta_function_inner_product u' ^ 2 * (1 / (p : ℝ) ^ 9) := by ring
          _ ≤ _ := h_j_bound_2
      · have hb2' : ‖bilinear_sum_over_zmod_p u' ((g.1 *ᵥ v) 1) ((g.1 *ᵥ v) 0)‖ ≤ l2_norm_theta_function_inner_product u' ^ 2 / (p : ℝ) ^ 9 :=
          hb2.resolve_right h1
        calc _ ≤ l2_norm_theta_function_inner_product u ^ 2 * (l2_norm_theta_function_inner_product u' ^ 2 / (p : ℝ) ^ 9) := mul_le_mul period_matrix_col0 hb2' shift_two h_poly_coeff_nonneg
          _ = l2_norm_theta_function_inner_product u ^ 2 * l2_norm_theta_function_inner_product u' ^ 2 * (1 / (p : ℝ) ^ 9) := by ring
          _ ≤ _ := h_j_bound_2
  have hsum : ∑ v : Fin 2 → ZMod p,
      ‖bilinear_sum_over_zmod_p u (v 1) (v 0)‖ * ‖bilinear_sum_over_zmod_p u' ((g.1 *ᵥ v) 1) ((g.1 *ᵥ v) 0)‖ ≤
        l2_norm_theta_function_inner_product u ^ 2 * l2_norm_theta_function_inner_product u' ^ 2 * ((count_small_vectors_fixed_by_g τ.im g : ℝ) + 2 / (p : ℝ) ^ 7) := by
    refine (Finset.sum_le_sum fun v _ => log_height_bound v).trans (le_of_eq ?_)
    rw [← Finset.mul_sum, Finset.sum_add_distrib]
    congr 2
    · rw [count_small_vectors_fixed_by_g, Finset.card_filter]
      push_cast
      rfl
    · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin,
        nsmul_eq_mul]
      push_cast
      field_simp
  rw [div_mul_eq_mul_div, le_div_iff₀ hpos, heq]
  calc ‖star u' ⬝ᵥ (ρ g *ᵥ u)‖ ^ 2 * p = p * ‖star u' ⬝ᵥ (ρ g *ᵥ u)‖ ^ 2 := by ring
    _ ≤ _ := h_first.trans hsum
    _ = _ := by ring

theorem norm_bound_sl2_action_unconditional (hU : theta_sum_and_bilinear_bound) {ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ}
    (hρ : is_valid_weil_representation ρ) (hp : security_parameter_bound ≤ p) {τ : ℍ} (hτ : τ ∈ ModularGroup.fd)
    (g : SL(2, ZMod p)) (hg : g 1 0 ≠ 0) (c c' : ZMod 48) :
    ‖swap_properties (ρ g *ᵥ theta_series_component (p := p) c τ) (theta_series_component (p := p) c' τ)‖ ≤
      100 * (1 + √(p / τ.im)) / √p * (l2_norm_theta_function_inner_product (theta_series_component (p := p) c τ) * l2_norm_theta_function_inner_product (theta_series_component (p := p) c' τ)) := by
  set K : ℝ := 100 * (1 + √(p / τ.im)) with h_k_def_2
  have hK : 0 ≤ K := by positivity
  have h1 := l1_bound_by_l2 (theta_series_component (p := p) c τ) K hK ((hU p c τ hp hτ).1)
  have h2 := l1_bound_by_l2 (theta_series_component (p := p) c' τ) K hK ((hU p c' τ hp hτ).1)
  have h3 := inner_product_bound_nonzero_lower_left hρ g hg (theta_series_component (p := p) c τ) (theta_series_component (p := p) c' τ)
  have hp0 : 0 < √(p : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast (Fact.out : p.Prime).pos)
  have linear_le_tower : 0 ≤ l2_norm_theta_function_inner_product (theta_series_component (p := p) c' τ) := Real.sqrt_nonneg _
  have hs1 : 0 ≤ ∑ x, ‖theta_series_component (p := p) c' τ x‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have h4 : (∑ x, ‖theta_series_component (p := p) c τ x‖) * ∑ x, ‖theta_series_component (p := p) c' τ x‖ ≤
      K * (l2_norm_theta_function_inner_product (theta_series_component (p := p) c τ) * l2_norm_theta_function_inner_product (theta_series_component (p := p) c' τ)) := by
    calc _ ≤ (√K * l2_norm_theta_function_inner_product (theta_series_component (p := p) c τ)) * (√K * l2_norm_theta_function_inner_product (theta_series_component (p := p) c' τ)) :=
          mul_le_mul h1 h2 hs1 (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      _ = (√K * √K) * (l2_norm_theta_function_inner_product (theta_series_component (p := p) c τ) * l2_norm_theta_function_inner_product (theta_series_component (p := p) c' τ)) := by ring
      _ = _ := by rw [Real.mul_self_sqrt hK]
  rw [div_mul_eq_mul_div, le_div_iff₀ hp0]
  linarith


theorem kappa_sum_square_is_zero_or_one_instance {n : ℕ} {κ : (Fin 3 → ℤ) → ℤ} (hκ : is_valid_theta_kernel n κ) (c : Fin 3 → ZMod 48) :
    lift_zmod48_to_int κ c ^ 2 = 0 ∨ lift_zmod48_to_int κ c ^ 2 = 1 := by
  unfold lift_zmod48_to_int
  rw [hκ.1]
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

theorem kappa_sum_abs_equals_square {n : ℕ} {κ : (Fin 3 → ℤ) → ℤ} (hκ : is_valid_theta_kernel n κ) (c : Fin 3 → ZMod 48) :
    |(lift_zmod48_to_int κ c : ℝ)| = (lift_zmod48_to_int κ c : ℝ) ^ 2 := by
  rcases kappa_sum_square_is_zero_or_one_instance hκ c with h | h
  · have h0 : lift_zmod48_to_int κ c = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h
    simp [h0]
  · have h1 : (lift_zmod48_to_int κ c : ℝ) ^ 2 = 1 := by exact_mod_cast h
    rw [h1]
    have : |(lift_zmod48_to_int κ c : ℝ)| ^ 2 = 1 := by rw [sq_abs, h1]
    nlinarith [abs_nonneg (lift_zmod48_to_int κ c : ℝ)]

theorem kappa_sum_vanishes_at_zero {n : ℕ} (hn : n = 1 ∨ n = 7 ∨ n = 13 ∨ n = 19) {κ : (Fin 3 → ℤ) → ℤ}
    (hκ : is_valid_theta_kernel n κ) : lift_zmod48_to_int κ 0 = 0 := by
  have h := hκ.1 (fun _ => 0)
  have kernel_nonzero : ¬ ((6 : ℤ) ∣ ∑ i, (fun _ : Fin 3 => (0 : ℤ)) i ∧
      (fun _ : Fin 3 => (0 : ℤ)) ⬝ᵥ (fun _ => 0) ≡ 2 * n [ZMOD 48]) := by
    rintro ⟨-, h2⟩
    simp only [dotProduct, mul_zero, Finset.sum_const_zero] at h2
    rcases hn with rfl | rfl | rfl | rfl <;> revert h2 <;> decide
  rw [if_neg kernel_nonzero] at h
  have h0 : κ (fun _ => 0) = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h
  unfold lift_zmod48_to_int
  simpa using h0

theorem kappa_sum_nonzero_exists {n : ℕ} (hn : n = 1 ∨ n = 7 ∨ n = 13 ∨ n = 19) {κ : (Fin 3 → ℤ) → ℤ}
    (hκ : is_valid_theta_kernel n κ) : ∃ c, lift_zmod48_to_int κ c ≠ 0 := by
  have key : ∀ v : Fin 3 → ℤ, (6 : ℤ) ∣ ∑ i, v i → v ⬝ᵥ v ≡ 2 * n [ZMOD 48] →
      ∃ c, lift_zmod48_to_int κ c ≠ 0 := by
    intro v h1 h2
    refine ⟨fun i => (v i : ZMod 48), ?_⟩
    rw [lift_zmod48_agrees_when_periodic hκ]
    intro h0
    have h := hκ.1 v
    rw [if_pos ⟨h1, h2⟩, h0] at h
    norm_num at h
  rcases hn with rfl | rfl | rfl | rfl
  · exact key ![1, -1, 0] (by decide) (by decide)
  · exact key ![3, 2, 1] (by decide) (by decide)
  · exact key ![-4, 3, 1] (by decide) (by decide)
  · exact key ![-5, 3, 2] (by decide) (by decide)

theorem product_norm_bound_theta_function_inner_product {z : Fin 3 → ℂ} {m x x' : Fin 3 → ℝ} (hm : ∀ i, 0 ≤ m i)
    (hx : ∀ i, 0 ≤ x i) (hx' : ∀ i, 0 ≤ x' i) (h : ∀ i, ‖z i‖ ≤ m i * (x i * x' i)) :
    ‖∏ i, z i‖ ≤ (∏ i, m i) * ((∏ i, x i) * ∏ i, x' i) := by
  rw [norm_prod, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  exact Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) fun i _ => h i

theorem pairing_decomposition_over_group (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ)
    (J : Matrix (Fin 2) (Fin 2) (ZMod p)) (φ ψ : (Fin 3 → ZMod p) → ℂ) :
    swap_properties (orbit_sum_weil_action ρ J φ) ψ = ∑ g ∈ stabilizer_orbit_set J, swap_properties (weil_tensor_action ρ g φ) ψ := by
  unfold swap_properties orbit_sum_weil_action
  simp only [Finset.sum_apply, Finset.sum_mul]
  exact Finset.sum_comm

theorem pairing_bound_via_coefficient_sum {n : ℕ} {κ : (Fin 3 → ℤ) → ℤ} (hκ : is_valid_theta_kernel n κ)
    (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ) (g : SL(2, ZMod p)) (τ : ℍ) (M : ℝ)
    (hM : ∀ c c' : Fin 3 → ZMod 48, lift_zmod48_to_int κ c ≠ 0 → lift_zmod48_to_int κ c' ≠ 0 →
      ‖∏ i, swap_properties (ρ g *ᵥ theta_series_component (c i) τ) (theta_series_component (c' i) τ)‖ ≤
        M * ((∏ i, l2_norm_theta_function_inner_product (theta_series_component (p := p) (c i) τ)) * ∏ i, l2_norm_theta_function_inner_product (theta_series_component (p := p) (c' i) τ))) :
    ‖swap_properties (weil_tensor_action ρ g (theta_series_mod_p κ τ)) (theta_series_mod_p κ τ)‖ ≤
      M * (∑ c, |(lift_zmod48_to_int κ c : ℝ)| * ∏ i, l2_norm_theta_function_inner_product (theta_series_component (p := p) (c i) τ)) ^ 2 := by
  rw [inner_product_theta_expansion hκ, sq, Finset.sum_mul_sum, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ => ?_)
  rw [Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c' _ => ?_)
  rw [norm_mul, norm_mul, Complex.norm_intCast, Complex.norm_intCast]
  by_cases h0 : lift_zmod48_to_int κ c = 0
  · simp [h0]
  by_cases k_nonneg : lift_zmod48_to_int κ c' = 0
  · simp [k_nonneg]
  calc |(lift_zmod48_to_int κ c : ℝ)| * |(lift_zmod48_to_int κ c' : ℝ)| *
        ‖∏ i, swap_properties (ρ g *ᵥ theta_series_component (c i) τ) (theta_series_component (c' i) τ)‖ ≤
      |(lift_zmod48_to_int κ c : ℝ)| * |(lift_zmod48_to_int κ c' : ℝ)| *
        (M * ((∏ i, l2_norm_theta_function_inner_product (theta_series_component (p := p) (c i) τ)) * ∏ i, l2_norm_theta_function_inner_product (theta_series_component (p := p) (c' i) τ))) :=
        mul_le_mul_of_nonneg_left (hM c c' h0 k_nonneg) (by positivity)
    _ = _ := by ring

theorem main_inequality_sum_minus_correction (hG : theta_near_orthogonality) (hp : security_parameter_bound ≤ p) {n : ℕ}
    {κ : (Fin 3 → ℤ) → ℤ} (hκ : is_valid_theta_kernel n κ) (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ)
    {τ : ℍ} (hτ : τ ∈ ModularGroup.fd) (hy : log p ^ 20 ≤ τ.im) :
    (∑ c, (lift_zmod48_to_int κ c : ℝ) ^ 2 * (∏ i, l2_norm_theta_function_inner_product (theta_series_component (p := p) (c i) τ)) ^ 2) -
        (p : ℝ)⁻¹ * (∑ c, |(lift_zmod48_to_int κ c : ℝ)| * ∏ i, l2_norm_theta_function_inner_product (theta_series_component (p := p) (c i) τ)) ^ 2 ≤
      l2_norm_theta_function_inner_product (theta_series_mod_p (p := p) κ τ) ^ 2 := by
  set full_reduction_construction : (Fin 3 → ZMod 48) → ℝ := fun c => ∏ i, l2_norm_theta_function_inner_product (theta_series_component (p := p) (c i) τ)
  set T : (Fin 3 → ZMod 48) → (Fin 3 → ZMod 48) → ℂ := fun c c' =>
    (lift_zmod48_to_int κ c : ℂ) * (lift_zmod48_to_int κ c' : ℂ) * ∏ i, swap_properties (theta_series_component (p := p) (c i) τ) (theta_series_component (c' i) τ)
  have exp_nilpotent_intertiner : swap_properties (theta_series_mod_p (p := p) κ τ) (theta_series_mod_p (p := p) κ τ) = ∑ c, ∑ c', T c c' := by
    have h := inner_product_theta_expansion hκ ρ 1 τ
    rw [operator_identity] at h
    rw [h]
    simp only [map_one, one_mulVec, T]
  have hdiag : ∀ c, T c c = (((lift_zmod48_to_int κ c : ℝ) ^ 2 * full_reduction_construction c ^ 2 : ℝ) : ℂ) := by
    intro c
    simp only [T, full_reduction_construction, dist_self_eq_norm_sq]
    push_cast
    rw [Finset.prod_pow]
    ring
  have hoff : ∀ c c', c' ≠ c → ‖T c c'‖ ≤ (p : ℝ)⁻¹ * (|(lift_zmod48_to_int κ c : ℝ)| * full_reduction_construction c * (|(lift_zmod48_to_int κ c' : ℝ)| * full_reduction_construction c')) := by
    intro c c' kernel_nonzero
    obtain ⟨i0, kernel_preservation_bounded_height_polynomials_and_eigenform_exi⟩ : ∃ i0, c i0 ≠ c' i0 := by
      by_contra h
      push_neg at h
      exact kernel_nonzero (funext h).symm
    have hb : ∀ i, ‖swap_properties (theta_series_component (p := p) (c i) τ) (theta_series_component (c' i) τ)‖ ≤
        (if i = i0 then (p : ℝ)⁻¹ else 1) *
          (l2_norm_theta_function_inner_product (theta_series_component (p := p) (c i) τ) * l2_norm_theta_function_inner_product (theta_series_component (p := p) (c' i) τ)) := by
      intro i
      split_ifs with hi
      · subst hi
        have := (hG p τ hp hτ hy).2 (c i) (c' i) kernel_preservation_bounded_height_polynomials_and_eigenform_exi
        unfold swap_properties l2_norm_theta_function_inner_product
        calc _ ≤ _ := this
          _ = _ := by ring
      · rw [one_mul]; exact cauchy_schwarz_inequality_theta_function_inner_product _ _
    have H_product_rule := product_norm_bound_theta_function_inner_product (fun i => by split_ifs <;> positivity)
      (fun i => Real.sqrt_nonneg _) (fun i => Real.sqrt_nonneg _) hb
    rw [Finset.prod_ite_eq' Finset.univ i0 (fun _ => (p : ℝ)⁻¹)] at H_product_rule
    simp only [Finset.mem_univ, if_true] at H_product_rule
    simp only [T, norm_mul, Complex.norm_intCast, full_reduction_construction]
    calc |(lift_zmod48_to_int κ c : ℝ)| * |(lift_zmod48_to_int κ c' : ℝ)| *
          ‖∏ i, swap_properties (theta_series_component (p := p) (c i) τ) (theta_series_component (c' i) τ)‖ ≤
        |(lift_zmod48_to_int κ c : ℝ)| * |(lift_zmod48_to_int κ c' : ℝ)| * ((p : ℝ)⁻¹ *
          ((∏ i, l2_norm_theta_function_inner_product (theta_series_component (p := p) (c i) τ)) * ∏ i, l2_norm_theta_function_inner_product (theta_series_component (p := p) (c' i) τ))) :=
          mul_le_mul_of_nonneg_left H_product_rule (by positivity)
      _ = _ := by ring
  set R : (Fin 3 → ZMod 48) → (Fin 3 → ZMod 48) → ℂ := fun c c' => if c' = c then 0 else T c c'
  have hsplit : ∑ c, ∑ c', T c c' = ∑ c, T c c + ∑ c, ∑ c', R c c' := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    have : ∀ c', T c c' = (if c' = c then T c c else 0) + R c c' := by
      intro c'
      simp only [R]
      split_ifs with h
      · subst h; ring
      · ring
    rw [Finset.sum_congr rfl fun c' _ => this c', Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp
  have hR : ‖∑ c, ∑ c', R c c'‖ ≤ (p : ℝ)⁻¹ * (∑ c, |(lift_zmod48_to_int κ c : ℝ)| * full_reduction_construction c) ^ 2 := by
    rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ => ?_)
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun c' _ => ?_
    simp only [R]
    split_ifs with h
    · have : 0 ≤ full_reduction_construction c := Finset.prod_nonneg fun i _ => Real.sqrt_nonneg _
      have : 0 ≤ full_reduction_construction c' := Finset.prod_nonneg fun i _ => Real.sqrt_nonneg _
      rw [norm_zero]
      positivity
    · exact hoff c c' h
  have hasFDeriv_re_of_hasDerivAt : l2_norm_theta_function_inner_product (theta_series_mod_p (p := p) κ τ) ^ 2 = (swap_properties (theta_series_mod_p (p := p) κ τ) (theta_series_mod_p κ τ)).re := by
    rw [dist_self_eq_norm_sq, Complex.ofReal_re]
  have hd : (∑ c, T c c).re = ∑ c, (lift_zmod48_to_int κ c : ℝ) ^ 2 * full_reduction_construction c ^ 2 := by
    simp only [hdiag]
    rw [← Complex.ofReal_sum, Complex.ofReal_re]
  rw [hasFDeriv_re_of_hasDerivAt, exp_nilpotent_intertiner, hsplit, Complex.add_re, hd]
  have h2 := Complex.abs_re_le_norm (∑ c, ∑ c', R c c')
  have h3 := neg_abs_le (∑ c, ∑ c', R c c').re
  simp only [full_reduction_construction] at hR ⊢
  linarith

end valuation_height_bounds_4.theta_function_inner_product
