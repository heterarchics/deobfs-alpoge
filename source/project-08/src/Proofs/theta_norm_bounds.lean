module
public import Proofs.theta_norm_bounds_2
public import Proofs.gaussian_summable_bounds
public import Proofs.theta_approximation_bounds

@[expose] public section

namespace valuation_height_bounds_4

open Real UpperHalfPlane Matrix
open scoped MatrixGroups

open theta_function_inner_product

variable {p : ℕ} [Fact p.Prime]


private theorem modular_form_sum_positivity (hG : theta_near_orthogonality) (hp : security_parameter_bound ≤ p) {n : ℕ}
    (hn : n = 1 ∨ n = 7 ∨ n = 13 ∨ n = 19) {κ : (Fin 3 → ℤ) → ℤ} (hκ : is_valid_theta_kernel n κ) {τ : ℍ}
    (hτ : τ ∈ ModularGroup.fd) (hy : log p ^ 20 ≤ τ.im) :
    0 < ∑ c, (lift_zmod48_to_int κ c : ℝ) ^ 2 * (∏ i, l2_norm_theta_function_inner_product (theta_series_component (p := p) (c i) τ)) ^ 2 := by
  obtain ⟨c0, hc0⟩ := kappa_sum_nonzero_exists hn hκ
  have hs : (lift_zmod48_to_int κ c0 : ℝ) ^ 2 = 1 := by
    rcases kappa_sum_square_is_zero_or_one_instance hκ c0 with h | h
    · exact absurd (pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h) hc0
    · exact_mod_cast h
  have hpos : 0 < ∏ i, l2_norm_theta_function_inner_product (theta_series_component (p := p) (c0 i) τ) :=
    Finset.prod_pos fun i _ => Real.sqrt_pos.2 ((hG p τ hp hτ hy).1 (c0 i))
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum
    (f := fun c => (lift_zmod48_to_int κ c : ℝ) ^ 2 * (∏ i, l2_norm_theta_function_inner_product (theta_series_component (p := p) (c i) τ)) ^ 2)
    (fun c _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)) (Finset.mem_univ c0))
  rw [hs, one_mul]
  exact pow_pos hpos 2

private theorem sum_product_squared_bound (κ : (Fin 3 → ℤ) → ℤ) (τ : ℍ) :
    (∑ c, |(lift_zmod48_to_int κ c : ℝ)| * ∏ i, l2_norm_theta_function_inner_product (theta_series_component (p := p) (c i) τ)) ^ 2 ≤
      48 ^ 3 * ∑ c, (lift_zmod48_to_int κ c : ℝ) ^ 2 * (∏ i, l2_norm_theta_function_inner_product (theta_series_component (p := p) (c i) τ)) ^ 2 := by
  have h := sq_sum_le_card_mul_sum_sq (s := Finset.univ)
    (f := fun c : Fin 3 → ZMod 48 =>
      |(lift_zmod48_to_int κ c : ℝ)| * ∏ i, l2_norm_theta_function_inner_product (theta_series_component (p := p) (c i) τ))
  have hcard : ((Finset.univ : Finset (Fin 3 → ZMod 48)).card : ℝ) = 48 ^ 3 := by
    rw [Finset.card_univ, Fintype.card_pi, Finset.prod_const, ZMod.card, Finset.card_univ,
      Fintype.card_fin]
    norm_num
  rw [hcard] at h
  refine h.trans (le_of_eq ?_)
  congr 1
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [mul_pow, sq_abs]

private theorem norm_bound_special_element (h_extend_poly_y : theta_torsion_shift_bound) (hp : security_parameter_bound ≤ p) {n : ℕ}
    (hn : n = 1 ∨ n = 7 ∨ n = 13 ∨ n = 19) {κ : (Fin 3 → ℤ) → ℤ} (hκ : is_valid_theta_kernel n κ)
    {ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ} (hρ : is_valid_weil_representation ρ) {τ : ℍ}
    (hτ : τ ∈ ModularGroup.fd) (hy : log p ^ 20 ≤ τ.im) {g : SL(2, ZMod p)} (eval_sum_result : g 1 0 = 0)
    (main_implication_one_holds_number_theoretic_transfer : g 0 0 ^ 2 = -1) :
    ‖swap_properties (weil_tensor_action ρ g (theta_series_mod_p κ τ)) (theta_series_mod_p κ τ)‖ ≤
      (log p)⁻¹ *
        (∑ c, |(lift_zmod48_to_int κ c : ℝ)| * ∏ i, l2_norm_theta_function_inner_product (theta_series_component (p := p) (c i) τ)) ^ 2 := by
  have p_ge_five := p_at_least_five hp
  have h2 := two_ne_zero_mod_p_theta_function_inner_product p_ge_five
  have imaginary_part_inequality : g 0 0 ≠ 1 := fun h => h2 (by rw [h] at main_implication_one_holds_number_theoretic_transfer; linear_combination main_implication_one_holds_number_theoretic_transfer)
  have h_ne_neg_one : g 0 0 ≠ -1 := fun h => h2 (by rw [h] at main_implication_one_holds_number_theoretic_transfer; linear_combination main_implication_one_holds_number_theoretic_transfer)
  have ha0 : g 0 0 ≠ 0 := fun h => by
    rw [h] at main_implication_one_holds_number_theoretic_transfer
    exact one_ne_zero (by linear_combination main_implication_one_holds_number_theoretic_transfer : (1 : ZMod p) = 0)
  have hL : 0 ≤ (log p)⁻¹ := inv_nonneg.2 (Real.log_natCast_nonneg p)
  refine pairing_bound_via_coefficient_sum hκ ρ g τ _ fun c c' hc _ => ?_
  have h_tensor_nonzero : c ≠ 0 := fun h => hc (h ▸ kappa_sum_vanishes_at_zero hn hκ)
  obtain ⟨i0, kernel_preservation_bounded_height_polynomials_and_eigenform_exi⟩ : ∃ i0, c i0 ≠ 0 := by
    by_contra h
    push Not at h
    exact h_tensor_nonzero (funext h)
  have hb : ∀ i, ‖swap_properties (ρ g *ᵥ theta_series_component (c i) τ) (theta_series_component (c' i) τ)‖ ≤
      (if i = i0 then (log p)⁻¹ else 1) *
        (l2_norm_theta_function_inner_product (theta_series_component (p := p) (c i) τ) * l2_norm_theta_function_inner_product (theta_series_component (p := p) (c' i) τ)) := by
    intro i
    refine (inner_product_bound_upper_triangular hρ g eval_sum_result _ _).trans ?_
    split_ifs with hi
    · subst hi
      have := h_extend_poly_y p τ (g 0 0) hp hτ hy imaginary_part_inequality h_ne_neg_one ⟨2, by simp, Or.inr main_implication_one_holds_number_theoretic_transfer⟩ (c i) (c' i) kernel_preservation_bounded_height_polynomials_and_eigenform_exi
      unfold l2_norm_theta_function_inner_product
      calc _ ≤ _ := this
        _ = _ := by ring
    · rw [one_mul]
      exact scaled_inner_product_cauchy_schwarz _ ha0 _ _
  have H_product_rule := product_norm_bound_theta_function_inner_product (fun i => by split_ifs <;> [exact hL; exact zero_le_one])
    (fun i => Real.sqrt_nonneg _) (fun i => Real.sqrt_nonneg _) hb
  rw [Finset.prod_ite_eq' Finset.univ i0 (fun _ => (log p)⁻¹)] at H_product_rule
  simp only [Finset.mem_univ, if_true] at H_product_rule
  exact H_product_rule

private theorem norm_bound_general_element (hU : theta_sum_and_bilinear_bound) (hp : security_parameter_bound ≤ p) {n : ℕ}
    {κ : (Fin 3 → ℤ) → ℤ} (hκ : is_valid_theta_kernel n κ) {ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ}
    (hρ : is_valid_weil_representation ρ) {τ : ℍ} (hτ : τ ∈ ModularGroup.fd) {g : SL(2, ZMod p)} (eval_sum_result : g 1 0 ≠ 0)
    {s : ℝ} (hs0 : 0 ≤ s)
    (hs : ∀ c c' : ZMod 48, ‖swap_properties (ρ g *ᵥ theta_series_component c τ) (theta_series_component c' τ)‖ ≤
      s * (l2_norm_theta_function_inner_product (theta_series_component (p := p) c τ) * l2_norm_theta_function_inner_product (theta_series_component (p := p) c' τ))) :
    ‖swap_properties (weil_tensor_action ρ g (theta_series_mod_p κ τ)) (theta_series_mod_p κ τ)‖ ≤
      100 * (1 + √(p / τ.im)) / √p * s ^ 2 *
        (∑ c, |(lift_zmod48_to_int κ c : ℝ)| * ∏ i, l2_norm_theta_function_inner_product (theta_series_component (p := p) (c i) τ)) ^ 2 := by
  set e := 100 * (1 + √(p / τ.im)) / √p
  have he : 0 ≤ e := by positivity
  refine pairing_bound_via_coefficient_sum hκ ρ g τ _ fun c c' _ _ => ?_
  have hb : ∀ i, ‖swap_properties (ρ g *ᵥ theta_series_component (c i) τ) (theta_series_component (c' i) τ)‖ ≤
      (if i = 0 then e else s) *
        (l2_norm_theta_function_inner_product (theta_series_component (p := p) (c i) τ) * l2_norm_theta_function_inner_product (theta_series_component (p := p) (c' i) τ)) := by
    intro i
    split_ifs
    · exact norm_bound_sl2_action_unconditional hU hρ hp hτ g eval_sum_result _ _
    · exact hs _ _
  have H_product_rule := product_norm_bound_theta_function_inner_product (fun i => by split_ifs <;> assumption)
    (fun i => Real.sqrt_nonneg _) (fun i => Real.sqrt_nonneg _) hb
  have hm : ∏ i : Fin 3, (if i = 0 then e else s) = e * s ^ 2 := by
    simp only [Fin.prod_univ_three]
    simp
    ring
  rw [hm] at H_product_rule
  exact H_product_rule

private theorem main_result_from_hypotheses_valuation_height_bounds_5 (hG : theta_near_orthogonality) (h_extend_poly_y : theta_torsion_shift_bound) :
    hypotheses_bundle_2 := by
  intro mid_bound hW hU p n _ κ ρ J a b c τ hp0 hn hκ hρ h_pow_bound_3 hθ hc ha hb haJ h_left_kernel_3 ha0 corollary_Q hτ hy hS
  have p_ge_five : 5 ≤ p := p_at_least_five hp0
  have hL : (2 : ℝ) ^ 150 ≤ log p := p_large_lower_bounds hp0
  have h2p := two_over_p_le_inv_log_p hp0
  have hpf : ∀ _ : Unit, security_parameter_bound ≤ p := fun _ => hp0
  clear hp0
  have h_pow_pos_3 : 0 < log p := lt_of_lt_of_le (by positivity) hL
  have discriminant_pos := modular_form_sum_positivity hG (hpf ()) hn hκ hτ hy
  have sum_sq_bound := sum_product_squared_bound (p := p) κ τ
  have h_bounded_dependence_8 := main_inequality_sum_minus_correction hG (hpf ()) hκ ρ hτ hy
  have h_symplectic_invariance : ∀ g ∈ stabilizer_orbit_set J, g 1 0 = 0 → g ≠ 1 → g ≠ -1 →
      ‖swap_properties (weil_tensor_action ρ g (theta_series_mod_p κ τ)) (theta_series_mod_p κ τ)‖ ≤
        (log p)⁻¹ * (∑ c, |(lift_zmod48_to_int κ c : ℝ)| * ∏ i, l2_norm_theta_function_inner_product (theta_series_component (p := p) (c i) τ)) ^ 2 :=
    fun g h_g_le_n eval_sum_result h1 h2 => norm_bound_special_element h_extend_poly_y (hpf ()) hn hκ hρ hτ hy eval_sum_result
      (stabilizer_diagonal_entry_squared_is_neg_one p_ge_five hc haJ h_left_kernel_3 ha0 corollary_Q h_g_le_n eval_sum_result h1 h2)
  have hKr : ∀ g : SL(2, ZMod p), g 1 0 ≠ 0 → ∀ s : ℝ, 0 ≤ s →
      (∀ c c' : ZMod 48, ‖swap_properties (ρ g *ᵥ theta_series_component c τ) (theta_series_component c' τ)‖ ≤
        s * (l2_norm_theta_function_inner_product (theta_series_component (p := p) c τ) * l2_norm_theta_function_inner_product (theta_series_component (p := p) c' τ))) →
      ‖swap_properties (weil_tensor_action ρ g (theta_series_mod_p κ τ)) (theta_series_mod_p κ τ)‖ ≤
        100 * (1 + √(p / τ.im)) / √p * s ^ 2 *
          (∑ c, |(lift_zmod48_to_int κ c : ℝ)| * ∏ i, l2_norm_theta_function_inner_product (theta_series_component (p := p) (c i) τ)) ^ 2 :=
    fun g eval_sum_result s hs0 hs => norm_bound_general_element hU (hpf ()) hκ hρ hτ eval_sum_result hs0 hs
  have h_param_ineq : ∀ g : SL(2, ZMod p), g 1 0 ≠ 0 → ∀ c c' : ZMod 48,
      ‖swap_properties (ρ g *ᵥ theta_series_component c τ) (theta_series_component c' τ)‖ ≤
        100 * (1 + √(p / τ.im)) / √p *
          (l2_norm_theta_function_inner_product (theta_series_component (p := p) c τ) * l2_norm_theta_function_inner_product (theta_series_component (p := p) c' τ)) :=
    fun g eval_sum_result c c' => norm_bound_sl2_action_unconditional hU hρ (hpf ()) hτ g eval_sum_result c c'
  have ideal_restriction_norm_bound := fun hyp : τ.im ≤ (p : ℝ) ^ (9 / 10 : ℝ) => main_inequality_y_in_range (hpf ()) hy hyp
  have h_pow_bound_5 := fun hyp : (p : ℝ) ^ (9 / 10 : ℝ) < τ.im => main_inequality_y_large (hpf ()) hyp
  have he0 : 0 ≤ 100 * (1 + √(p / τ.im)) / √p := by positivity
  generalize (∑ c, |(lift_zmod48_to_int κ c : ℝ)| * ∏ i, l2_norm_theta_function_inner_product (theta_series_component (p := p) (c i) τ)) = S1
    at sum_sq_bound h_bounded_dependence_8 h_symplectic_invariance hKr
  generalize (∑ c, (lift_zmod48_to_int κ c : ℝ) ^ 2 * (∏ i, l2_norm_theta_function_inner_product (theta_series_component (p := p) (c i) τ)) ^ 2) = D
    at discriminant_pos sum_sq_bound h_bounded_dependence_8
  generalize 100 * (1 + √(p / τ.im)) / √p = e at hKr h_param_ineq ideal_restriction_norm_bound h_pow_bound_5 he0
  set θ := theta_series_mod_p (p := p) κ τ with h_theta_def
  set N := stabilizer_orbit_set J with hN
  set X : SL(2, ZMod p) → ℂ := fun g => swap_properties (weil_tensor_action ρ g θ) θ with hX
  have key : ∑ g ∈ N, X g = 0 := by
    rw [hX, ← pairing_decomposition_over_group, hS]
    simp [swap_properties]
  have h_dist_bound_5 : (1 : SL(2, ZMod p)) ∈ N := by simp [N, stabilizer_orbit_set]
  have neg_one_mem_n : (-1 : SL(2, ZMod p)) ∈ N := by simp [N, stabilizer_orbit_set]
  have kernel_nonzero : (1 : SL(2, ZMod p)) ≠ -1 := sl2_identity_neq_neg_one (by omega)
  have hX1 : X 1 = ((l2_norm_theta_function_inner_product θ ^ 2 : ℝ) : ℂ) := by simp only [X, operator_identity, dist_self_eq_norm_sq]
  have hx2_2 : X (-1) = ((l2_norm_theta_function_inner_product θ ^ 2 : ℝ) : ℂ) := by simp only [X]; rw [hθ, dist_self_eq_norm_sq]
  set R := (N.erase 1).erase (-1) with hR
  have hsum : ∑ g ∈ N, X g = X 1 + X (-1) + ∑ g ∈ R, X g := by
    rw [← Finset.add_sum_erase N X h_dist_bound_5,
      ← Finset.add_sum_erase (N.erase 1) X (Finset.mem_erase.2 ⟨kernel_nonzero.symm, neg_one_mem_n⟩)]
    ring
  have aeval_in_ring : ∀ g ∈ R, g ∈ N ∧ g ≠ 1 ∧ g ≠ -1 := by
    intro g hg
    simp only [R, Finset.mem_erase] at hg
    exact ⟨hg.2.2, hg.2.1, hg.1⟩
  have linear_le_tower : 0 ≤ l2_norm_theta_function_inner_product θ := Real.sqrt_nonneg _
  have h2 : 2 * l2_norm_theta_function_inner_product θ ^ 2 ≤ ∑ g ∈ R, ‖X g‖ := by
    have hc : (((2 * l2_norm_theta_function_inner_product θ ^ 2 : ℝ)) : ℂ) = -∑ g ∈ R, X g := by
      rw [hsum, hX1, hx2_2] at key
      push_cast at key ⊢
      linear_combination key
    have h := congrArg norm hc
    rw [norm_neg, Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg zero_le_two (sq_nonneg _))] at h
    rw [h]
    exact norm_sum_le _ _
  rw [← Finset.sum_filter_add_sum_filter_not R (fun g => g 1 0 = 0)] at h2
  have sq_nonneg_s1 : 0 ≤ S1 ^ 2 := sq_nonneg _
  have h_one_le_pow_6 : 0 ≤ (log p)⁻¹ := inv_nonneg.2 h_pow_pos_3.le
  have hT : ∑ g ∈ R.filter (fun g => g 1 0 = 0), ‖X g‖ ≤ 2 * ((log p)⁻¹ * S1 ^ 2) := by
    have hcard : (R.filter fun g => g 1 0 = 0).card ≤ 2 := by
      refine le_trans (Finset.card_le_card ?_) (borel_subgroup_upper_triangular_card_le_two p_ge_five hc haJ h_left_kernel_3 ha0 corollary_Q)
      intro g hg
      simp only [Finset.mem_filter] at hg ⊢
      obtain ⟨h_g_le_n, h1, h2⟩ := aeval_in_ring g hg.1
      exact ⟨h_g_le_n, hg.2, h1, h2⟩
    have hbound : ∀ g ∈ R.filter (fun g => g 1 0 = 0), ‖X g‖ ≤ (log p)⁻¹ * S1 ^ 2 := by
      intro g hg
      simp only [Finset.mem_filter] at hg
      obtain ⟨h_g_le_n, hg1, obtain_third⟩ := aeval_in_ring g hg.1
      exact h_symplectic_invariance g h_g_le_n hg.2 hg1 obtain_third
    calc _ ≤ (R.filter fun g => g 1 0 = 0).card • ((log p)⁻¹ * S1 ^ 2) :=
          Finset.sum_le_card_nsmul _ _ _ hbound
      _ ≤ 2 * ((log p)⁻¹ * S1 ^ 2) := by
        rw [nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (mul_nonneg h_one_le_pow_6 sq_nonneg_s1)
  have hK : ∑ g ∈ R.filter (fun g => ¬ g 1 0 = 0), ‖X g‖ ≤ 1 / log p * S1 ^ 2 := by
    by_cases hyp : τ.im ≤ (p : ℝ) ^ (9 / 10 : ℝ)
    · have hbound : ∀ g ∈ R.filter (fun g => ¬ g 1 0 = 0), ‖X g‖ ≤
          e * (((count_small_vectors_fixed_by_g τ.im g : ℝ) + 2 / (p : ℝ) ^ 7) / p) * S1 ^ 2 := by
        intro g hg
        simp only [Finset.mem_filter] at hg
        have hA : 0 ≤ ((count_small_vectors_fixed_by_g τ.im g : ℝ) + 2 / (p : ℝ) ^ 7) / p := by positivity
        have h := hKr g hg.2 _ (Real.sqrt_nonneg (((count_small_vectors_fixed_by_g τ.im g : ℝ) + 2 / (p : ℝ) ^ 7) / p))
          fun c c' => by
          have hll :
              0 ≤ l2_norm_theta_function_inner_product (theta_series_component (p := p) c τ) * l2_norm_theta_function_inner_product (theta_series_component (p := p) c' τ) :=
            mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
          calc _ ≤ √(((count_small_vectors_fixed_by_g τ.im g : ℝ) + 2 / (p : ℝ) ^ 7) / p *
                (l2_norm_theta_function_inner_product (theta_series_component (p := p) c τ) *
                  l2_norm_theta_function_inner_product (theta_series_component (p := p) c' τ)) ^ 2) :=
                Real.le_sqrt_of_sq_le (by
                  rw [mul_pow (l2_norm_theta_function_inner_product _)]
                  exact norm_squared_bound_sl2_action hW hU hρ (hpf ()) hτ hyp g c c')
            _ = _ := by rw [Real.sqrt_mul hA, Real.sqrt_sq hll]
        rw [Real.sq_sqrt hA] at h
        exact h
      calc _ ≤ ∑ g ∈ R.filter (fun g => ¬ g 1 0 = 0),
            e * (((count_small_vectors_fixed_by_g τ.im g : ℝ) + 2 / (p : ℝ) ^ 7) / p) * S1 ^ 2 := Finset.sum_le_sum hbound
        _ ≤ ∑ g ∈ N, e * (((count_small_vectors_fixed_by_g τ.im g : ℝ) + 2 / (p : ℝ) ^ 7) / p) * S1 ^ 2 := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun g _ _ => by positivity
          intro g hg
          exact (aeval_in_ring g (Finset.mem_filter.1 hg).1).1
        _ = e * ((∑ g ∈ N, (count_small_vectors_fixed_by_g τ.im g : ℝ) + N.card * (2 / (p : ℝ) ^ 7)) / p) * S1 ^ 2 := by
          rw [← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_div, Finset.sum_add_distrib,
            Finset.sum_const, nsmul_eq_mul]
        _ ≤ e * ((10 ^ 11 * p * log p ^ 6 + 2 * p * (2 / (p : ℝ) ^ 7)) / p) * S1 ^ 2 := by
          gcongr
          · exact main_sum_upper_bound mid_bound (hpf ()) hc haJ h_left_kernel_3 ha0 corollary_Q hy hyp
          · exact_mod_cast stabilizer_card_le_two_p p_ge_five hc haJ h_left_kernel_3 ha0 corollary_Q
        _ ≤ 1 / log p * S1 ^ 2 := mul_le_mul_of_nonneg_right (ideal_restriction_norm_bound hyp) sq_nonneg_s1
    · push Not at hyp
      have hbound : ∀ g ∈ R.filter (fun g => ¬ g 1 0 = 0), ‖X g‖ ≤ e ^ 3 * S1 ^ 2 := by
        intro g hg
        simp only [Finset.mem_filter] at hg
        have h := hKr g hg.2 e he0 (h_param_ineq g hg.2)
        calc _ ≤ _ := h
          _ = _ := by ring
      have hcard : ((R.filter fun g => ¬ g 1 0 = 0).card : ℝ) ≤ 2 * p := by
        have := (Finset.card_le_card (s := R.filter fun g => ¬ g 1 0 = 0) (t := N)
          (fun g hg => (aeval_in_ring g (Finset.mem_filter.1 hg).1).1)).trans
          (stabilizer_card_le_two_p p_ge_five hc haJ h_left_kernel_3 ha0 corollary_Q)
        exact_mod_cast this
      calc _ ≤ (R.filter fun g => ¬ g 1 0 = 0).card • (e ^ 3 * S1 ^ 2) :=
            Finset.sum_le_card_nsmul _ _ _ hbound
        _ ≤ 2 * p * (e ^ 3 * S1 ^ 2) := by
          rw [nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right hcard (mul_nonneg (pow_nonneg he0 3) sq_nonneg_s1)
        _ = 2 * p * e ^ 3 * S1 ^ 2 := by ring
        _ ≤ 1 / log p * S1 ^ 2 := mul_le_mul_of_nonneg_right (h_pow_bound_5 hyp) sq_nonneg_s1
  have hfin : 2 * D ≤ 5 / log p * S1 ^ 2 := by
    have h3 : 2 * (p : ℝ)⁻¹ * S1 ^ 2 ≤ 1 / log p * S1 ^ 2 := by
      rw [← div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right h2p sq_nonneg_s1
    have h4 : 2 * ((log p)⁻¹ * S1 ^ 2) = 2 * (1 / log p * S1 ^ 2) := by rw [one_div]
    have h5 : 5 / log p * S1 ^ 2 = 5 * (1 / log p * S1 ^ 2) := by ring
    nlinarith
  have reduction_coordinate_height_dichotomy : 5 / log p * S1 ^ 2 ≤ 5 / log p * (48 ^ 3 * D) :=
    mul_le_mul_of_nonneg_left sum_sq_bound (div_nonneg (by norm_num) h_pow_pos_3.le)
  have h7 : 5 / log p * (48 ^ 3 * D) < 2 * D := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ h_pow_pos_3]
    have : (5 : ℝ) * 48 ^ 3 < 2 * 2 ^ 150 := by norm_num
    nlinarith
  linarith


theorem main_result_public_valuation_height_bounds_5 : hypotheses_bundle_2 :=
  main_result_from_hypotheses_valuation_height_bounds_5 theta_near_orthogonality_main theta_torsion_shift_bound_instance

end valuation_height_bounds_4
