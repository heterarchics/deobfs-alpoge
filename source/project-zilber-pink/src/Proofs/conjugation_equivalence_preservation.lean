import Proofs.theta_series_quadratic_forms_3

set_option autoImplicit false

noncomputable section
namespace theta_series_lie_algebra.B
open Matrix Complex matrix_quadratic_form_bounds

variable {g r M : ℕ}

theorem conjugation_preserves_inner_product_theta_series_quadratic_forms {T T' : triplet_structure (g + r)} (hT : T ∈ extended_siegel_domain g r) (hT' : T' ∈ extended_siegel_domain g r) (h : valid_params_probabilistic_independence_bounds (co M T) (co M T'))
    (o : optional_ordered_pair r) : valid_params_probabilistic_independence_bounds (box_sum_over_finite_set M (delta_i T) (abs_ev T *ᵥ monomial_to_poly o)) (box_sum_over_finite_set M (delta_i T') (abs_ev T' *ᵥ monomial_to_poly o)) := by
  obtain ⟨s, hs, e⟩ := h
  refine ⟨s * ex (weighted_matrix_sum (at_5 T) o / 2) / ex (weighted_matrix_sum (at_5 T') o / 2), div_ne_zero (mul_ne_zero hs (complex_exp_ne_zero_torus_fourier_theta_series _)) (complex_exp_ne_zero_torus_fourier_theta_series _),
    funext fun c => ?_⟩
  have := congrFun e (o, c)
  rw [Pi.smul_apply, coefficient_formula_theta_series_quadratic_forms hT, coefficient_formula_theta_series_quadratic_forms hT', smul_eq_mul] at this
  rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff (complex_exp_ne_zero_torus_fourier_theta_series _), this]
  ring

theorem conjugation_preserves_scalar_multiple {T T' : triplet_structure (g + r)} (hT : T ∈ extended_siegel_domain g r) (hT' : T' ∈ extended_siegel_domain g r) {s : ℂ}
    (e : co M T' = s • co M T) : rational_theta_series M (delta_i T') = s • rational_theta_series M (delta_i T) := funext fun c => by
  rw [Pi.smul_apply, ← co_none_eq hT.1, ← co_none_eq hT'.1, e]; rfl

theorem equivalence_preserved_under_integer_map {τ τ' : triplet_structure g} (h : valid_params_probabilistic_independence_bounds (rational_theta_series M τ) (rational_theta_series M τ')) (a : fin_g_coproduct g → ℤ) :
    valid_params_probabilistic_independence_bounds (box_sum_over_finite_set M τ (int_to_real_matrix_map a)) (box_sum_over_finite_set M τ' (int_to_real_matrix_map a)) := by
  obtain ⟨s, hs, e⟩ := h
  refine ⟨s, hs, funext fun c => ?_⟩
  rw [Pi.smul_apply, ← zero_add (int_to_real_matrix_map a), shift_integer_lattice, shift_integer_lattice, zero_vectors_hom_zero, zero_vectors_hom_zero, e, Pi.smul_apply, smul_eq_mul,
    smul_eq_mul, mul_left_comm]

theorem imaginary_unit_in_set_theta_series_quadratic_forms (g : ℕ) : (I • 1 : triplet_structure g) ∈ symm_implies g := by
  refine ⟨isSymm_one.smul _, ?_⟩
  have : (I • 1 : triplet_structure g).map im = 1 := by
    ext i j
    by_cases h : i = j <;> simp [h, Matrix.one_apply]
  rw [this]; exact PosDef.one

theorem complex_exp_eq_one_iff_int {a : ℂ} (h : ex a = 1) : ∃ n : ℤ, a = n := by
  obtain ⟨n, hn⟩ := exp_eq_one_iff.1 h
  exact ⟨n, mul_left_cancel₀ two_pi_I_ne_zero (hn.trans (mul_comm _ _))⟩

namespace growth_data_sorting_network_permutation_bounds
variable (X : growth_data_sorting_network_permutation_bounds) {c₀ : ℝ} {𝒯 : Finset (Finset (separating_model_data g M))}
include X

theorem gamma_component_divisibility (hG : good_function_structure_probabilistic_independence_bounds g M c₀ 𝒯) (γ : multiplicative_submultiplicative (g + r)) (hγ : γ ∈ star_preserves_lie_bracket g r M) :
    (approx_mod_integer (2 * M) (submatrix_top_left_sum_type γ.1) 1 ∨ r = 0 ∧ approx_mod_integer (2 * M) (submatrix_top_left_sum_type γ.1) (-1)) ∧
      ∀ i j, (M : ℤ) ∣ γ.1 (g_inverse_lipschitz g r (.inl i)) (.inr (Fin.natAdd g j)) := by
  obtain ⟨h, hp⟩ := (X.membership_characterization_galois_action_height_bounds γ).1 hγ
  obtain ⟨-, γ₀, b, c, e0, e⟩ := (X.double_poly_map g r).2.2.1 γ h
  have hn : ∀ τ ∈ symm_implies g, valid_params_probabilistic_independence_bounds (rational_theta_series M τ) (rational_theta_series M (multiplicative_action_instance γ₀.1 τ)) := fun τ hτ => by
    obtain ⟨t1, t2, -⟩ := (X.ad_J_is_idempotent_cubed g r).2.1 τ hτ 0 0 isSymm_zero
    obtain ⟨s, hs, twisted_eval_hom⟩ := hp _ t1
    have := conjugation_preserves_scalar_multiple t1 (X.group_action_preserves_subset h t1) twisted_eval_hom
    rw [(X.transformed_coordinate_relations h e t1).1, t2] at this
    exact ⟨s, hs, this⟩
  have key : ∀ (j : Fin r) (a : fin_g_coproduct g → ℤ) i, (M : ℤ) ∣ (γ₀.1 *ᵥ a) i + b i j - a i := fun j a i => by
    obtain ⟨t1, t2, sum_bounded_by_next_growth, -⟩ := (X.ad_J_is_idempotent_cubed g r).2.1 _ (imaginary_unit_in_set_theta_series_quadratic_forms g) (Matrix.of fun i _ => int_to_real_matrix_map a i) 0 isSymm_zero
    have h1 := conjugation_preserves_inner_product_theta_series_quadratic_forms t1 (X.group_action_preserves_subset h t1) (hp _ t1) (digit_weighted_with_piecewise_gamma j)
    rw [(X.transformed_coordinate_relations h e t1).1, (X.transformed_coordinate_relations h e t1).2.1, t2, sum_bounded_by_next_growth, embed_std_basis_eq_pi_single, mulVec_single_one, mulVec_single_one] at h1
    obtain ⟨l, hl⟩ := (X.hf g M hG.compatible_structure_canonical_family.1 (dvd_trans ⟨2, rfl⟩ hG.compatible_structure_canonical_family.2.1) _ (X.action_preserves_galois_action_height_bounds_3 γ₀ (imaginary_unit_in_set_theta_series_quadratic_forms g))).2.1 _ _
      (relation_trans_bounded_dependence_structure (frac_ring_poly_relation_is_symmetric (equivalence_preserved_under_integer_map (hn _ (imaginary_unit_in_set_theta_series_quadratic_forms g)) a)) h1)
    have h2 : (toR (omega_is_good γ₀.1) *ᵥ int_to_real_matrix_map a) i + ((b i j : ℚ) : ℝ) = a i + M * l i := congrFun hl i
    rw [show toR (omega_is_good γ₀.1) *ᵥ int_to_real_matrix_map a = _ from (mat_vec_mul_cast_commutes γ₀.1 _).symm, int_to_real_matrix_map, Rat.cast_intCast] at h2
    have h3 : (γ₀.1 *ᵥ a) i + b i j = a i + M * l i := by exact_mod_cast h2
    exact ⟨l i, by linarith⟩
  have hb : ∀ i j, (M : ℤ) ∣ b i j := fun i j => by simpa using key j 0 i
  refine ⟨?_, fun i j => ?_⟩
  · rw [← e0]
    rcases hG.base.gamma_component_divisibility γ₀ (((X.a2 g M 𝒯 hG.compatible_structure_canonical_family).1 γ₀).2 hn) with h1 | h1
    · exact .inl h1
    rcases r.eq_zero_or_pos with h0 | h0
    · exact .inr ⟨h0, h1⟩
    refine .inl fun i _ => False.elim ?_
    have h4 : (4 : ℤ) ∣ M := by exact_mod_cast hG.compatible_structure_canonical_family.2.1
    have h5 := h4.trans (key ⟨0, h0⟩ (Pi.single i 1) i)
    have reduction_coordinate_height_dichotomy := h4.trans (hb i ⟨0, h0⟩)
    have h7 := (h4.trans (by push_cast; exact dvd_mul_left _ _)).trans (h1 i i)
    simp only [mulVec_single_one, col_apply, Pi.single_eq_same, Matrix.sub_apply, Matrix.neg_apply, one_apply_eq]
      at h5 h7
    omega
  · have h1 : ((γ.1 (g_inverse_lipschitz g r (.inl i)) (.inr (Fin.natAdd g j)) : ℤ) : ℚ) = b i j :=
      (congrFun (congrFun e _) _).trans (cross_block_lower_left _ _ _ i j)
    rw [Int.cast_injective h1]
    exact hb i j

theorem inst_mem_setOf (hG : good_function_structure_probabilistic_independence_bounds g M c₀ 𝒯) (T : triplet_structure (g + r)) (hT : T ∈ extended_siegel_domain g r) (T' : triplet_structure (g + r)) (hT' : T' ∈ extended_siegel_domain g r)
    (hp : valid_params_probabilistic_independence_bounds (co M T) (co M T')) : ∃ γ ∈ star_preserves_lie_bracket g r M, T' = multiplicative_action_instance γ.1 T := by
  have hM := hG.compatible_structure_canonical_family.1
  have h2 : 2 ∣ M := dvd_trans ⟨2, rfl⟩ hG.compatible_structure_canonical_family.2.1
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  obtain ⟨κ, hκ, matrix_property_3⟩ := id hp
  have en := conjugation_preserves_scalar_multiple hT hT' matrix_property_3
  obtain ⟨γ₀, hc, hn, etale_and_subring⟩ : ∃ γ₀ : multiplicative_submultiplicative g, approx_mod_integer (2 * M) γ₀.1 1 ∧ (∀ τ ∈ symm_implies g, valid_params_probabilistic_independence_bounds (rational_theta_series M τ) (rational_theta_series M (multiplicative_action_instance γ₀.1 τ))) ∧
      delta_i T' = multiplicative_action_instance γ₀.1 (delta_i T) := by
    obtain ⟨γ₀, h0, etale_and_subring⟩ := hG.base.sep (delta_i T) hT.2 (delta_i T') hT'.2 ⟨κ, hκ, en⟩
    have hn := ((X.a2 g M 𝒯 hG.compatible_structure_canonical_family).1 γ₀).1 h0
    rcases hG.base.gamma_component_divisibility γ₀ h0 with h1 | h1
    · exact ⟨γ₀, h1, hn, etale_and_subring⟩
    have ha : ∀ τ ∈ symm_implies g, multiplicative_action_instance (-γ₀.1) τ = multiplicative_action_instance γ₀.1 τ := fun τ hτ => by
      have e : omega_is_good (-γ₀.1) = -1 * omega_is_good γ₀.1 := by ext i j; simp [omega_is_good]
      rw [(X.choice_q_H_pi_bound g).1, (X.choice_q_H_pi_bound g).1, e, (((X.choice_q_H_pi_bound g).2.2.2 _ ((X.choice_q_H_pi_bound g).2.1 γ₀).1).2 τ hτ).2.2 _
        (SymplecticGroup.neg_mem (one_mem _)), ((X.choice_q_H_pi_bound g).2.2.1 _).2]
    refine ⟨⟨-γ₀.1, SymplecticGroup.neg_mem γ₀.2⟩, fun i j => ?_, fun τ hτ => (ha τ hτ).symm ▸ hn τ hτ,
      etale_and_subring.trans (ha _ hT.2).symm⟩
    rw [show (-γ₀.1 - 1) i j = -((γ₀.1 - -1) i j) by simp [sub_eq_add_neg, add_comm]]
    exact (h1 i j).neg_right
  have bilinear_form_sub_left := theta_gamma_eigenvalue X.law X.hf hM hG.compatible_structure_canonical_family.2.1 hc (τ := delta_i T) hT.2 (etale_and_subring ▸ en)
  choose l hl using fun j => (X.hf g M hM h2 _ (X.action_preserves_galois_action_height_bounds_3 γ₀ (τ := delta_i T) hT.2)).2.1 _ _
    (relation_trans_bounded_dependence_structure (frac_ring_poly_relation_is_symmetric ⟨κ, hκ, bilinear_form_sub_left _⟩) (etale_and_subring ▸ conjugation_preserves_inner_product_theta_series_quadratic_forms hT hT' hp (digit_weighted_with_piecewise_gamma j)))
  obtain ⟨B, hB⟩ : ∃ B : is_product_function g r ℤ, abs_ev T' = toR (omega_is_good γ₀.1) * abs_ev T + map_to_real_x (((M : ℤ) • B).map Int.cast) :=
    ⟨Matrix.of fun i j => l j i, Matrix.ext fun i j => by
      have := congrFun (hl j) i
      rw [mulVec_mulVec, embed_std_basis_eq_pi_single, mulVec_single_one, mulVec_single_one] at this
      simpa [map_to_real_x] using this⟩
  obtain ⟨D, hD⟩ : ∃ D, D = at_5 T' - at_5 T -
    real_cast_bound_at_level ((2 : ℝ)⁻¹ • make_tuple (map_to_real_x (((M : ℤ) • B).map Int.cast)) (toR (omega_is_good γ₀.1) * abs_ev T)) := ⟨_, rfl⟩
  have transfer_structure_transfer_structure_and_integral_closure : D.IsSymm := hD ▸ (((X.ad_J_is_idempotent_cubed g r).1 T' hT').2.1.sub ((X.ad_J_is_idempotent_cubed g r).1 T hT).2.1).sub
    (IsSymm.map (((X.m1 g r).1 ℝ 0 0 0 0 0 _ _ 0 0).2.2.2.1.smul _) ofReal)
  obtain ⟨γ, h, c, e, hx⟩ := (X.double_poly_map g r).2.2.2 γ₀ ((M : ℤ) • B) (-D.map re) (transfer_structure_transfer_structure_and_integral_closure.map _).neg
  obtain ⟨k, hk⟩ := h2
  have co_intertwining : ∀ S ∈ extended_siegel_domain g r, ∀ t : ℂ, rational_theta_series M (multiplicative_action_instance γ₀.1 (delta_i S)) = t • rational_theta_series M (delta_i S) → ∀ o i,
      co M (multiplicative_action_instance γ.1 S) (o, i) = ex (weighted_matrix_sum (real_cast_bound_at_level (map_to_real_x c)) o / 2) * (t * co M S (o, i)) := fun S hS t ht o i => by
    have e1 : prop_to_sign (((M : ℤ) • B) *ᵥ indicator_index o) = M * M * prop_to_sign (B *ᵥ indicator_index o) := by
      simp only [smul_mulVec, prop_to_sign, dotProduct, Finset.mul_sum, Function.comp, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun _ _ => by ring
    have e2 : label_set (((M : ℤ) • B) *ᵥ indicator_index o) (fintype_index i) = M * label_set (B *ᵥ indicator_index o) (fintype_index i) := by
      rw [smul_mulVec]; exact smul_dotProduct _ _ _
    have g_inverse_lipschitz : (((M * M * prop_to_sign (B *ᵥ indicator_index o) : ℤ) : ℂ) / 2 + ((M * label_set (B *ᵥ indicator_index o) (fintype_index i) : ℤ) : ℂ) / M) =
        ((k * M * prop_to_sign (B *ᵥ indicator_index o) + label_set (B *ᵥ indicator_index o) (fintype_index i) : ℤ) : ℂ) := by
      have : (M : ℂ) = 2 * k := by exact_mod_cast hk
      push_cast
      rw [mul_div_cancel_left₀ _ hM']
      linear_combination ((M : ℂ) * prop_to_sign (B *ᵥ indicator_index o) / 2) * this
    rw [X.local_analytic_representation h e hS, theta_gamma_eigenvalue X.law X.hf hM hG.compatible_structure_canonical_family.2.1 hc (τ := delta_i S) hS.2 ht, e1, e2, g_inverse_lipschitz, exp_addition_formula, exp_int_one, one_mul,
      coefficient_formula_theta_series_quadratic_forms hS, Pi.smul_apply, smul_eq_mul]
    ring
  obtain ⟨p1, p2, two_pow_le_ack_three⟩ := X.transformed_coordinate_relations h e hT
  have pow_four_le_two_pow : at_5 (multiplicative_action_instance γ.1 T) + D = real_cast_bound_at_level (map_to_real_x c) + at_5 T' := by
    rw [two_pow_le_ack_three, hD]
    ext i j
    simp only [real_cast_bound_at_level, Matrix.add_apply, Matrix.sub_apply, Matrix.map_apply, ofReal_add]
    ring
  have hq : ∀ o, ex (weighted_matrix_sum D o / 2) = 1 := fun o => by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 ((X.hf g M hM ⟨k, hk⟩ (delta_i T') hT'.2).1 (abs_ev T' *ᵥ monomial_to_poly o))
    have h1 := co_intertwining T hT κ (etale_and_subring ▸ en) o i
    rw [show κ * co M T (o, i) = co M T' (o, i) from (congrFun matrix_property_3 _).symm, coefficient_formula_theta_series_quadratic_forms (X.group_action_preserves_subset h hT), coefficient_formula_theta_series_quadratic_forms hT', p1, p2,
      ← etale_and_subring, ← hB, mul_left_comm, ← exp_addition_formula, ← add_div, ← quadratic_form_additive_theta_series_quadratic_forms, ← pow_four_le_two_pow, quadratic_form_additive_theta_series_quadratic_forms, add_div, exp_addition_formula, ← mul_assoc] at h1
    exact (mul_eq_left₀ (mul_ne_zero hi (complex_exp_ne_zero_torus_fourier_theta_series _))).1 h1.symm
  have h_entropy_bound_7 : real_cast_bound_at_level (map_to_real_x c) = D := Matrix.ext fun i j => by
    choose n hn using fun o => complex_exp_eq_one_iff_int (hq o)
    obtain ⟨a, ha⟩ : ∃ a : ℤ, D i j = a := by
      rcases prime_divisibility_matrix transfer_structure_transfer_structure_and_integral_closure i j with h1 | ⟨o, h1⟩
      · exact ⟨2 * n (digit_weighted_with_piecewise_gamma i), by push_cast; linear_combination h1 + 2 * hn (digit_weighted_with_piecewise_gamma i)⟩
      · exact ⟨n o - n (digit_weighted_with_piecewise_gamma i) - n (digit_weighted_with_piecewise_gamma j), by
          push_cast; linear_combination (1 / 2 : ℂ) * h1 + hn o - hn (digit_weighted_with_piecewise_gamma i) - hn (digit_weighted_with_piecewise_gamma j)⟩
    obtain ⟨a', ha'⟩ : ∃ a' : ℤ, c i j = a' := by
      have h1 : ((γ.1 (g_inverse_lipschitz g r (.inr (.inl i))) (g_inverse_lipschitz g r (.inr (.inr j))) : ℤ) : ℚ) = _ :=
        (congrFun (congrFun e _) _).trans (block_lower_right_entry _ _ _ i j)
      have h3 : (((M : ℤ) • B).map (Int.cast : ℤ → ℚ))ᵀ * J (Fin g) ℚ * ((M : ℤ) • B).map Int.cast =
          (((M : ℤ) • B)ᵀ * J (Fin g) ℤ * ((M : ℤ) • B)).map (Int.castRingHom ℚ) := by
        rw [Matrix.map_mul, Matrix.map_mul]
        congr 2
        ext (i | i) (j | j) <;> simp [J, one_apply]
      replace h1 := h1.trans (congrArg (fun A : neighborhood_structure r ℚ => c i j - 2⁻¹ * A i j) h3)
      rw [transpose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.map_apply, Matrix.smul_apply] at h1
      generalize (Bᵀ * J (Fin g) ℤ * ((M : ℤ) • B)) i j = w at h1
      have h4 : (M : ℚ) = 2 * k := by exact_mod_cast hk
      refine ⟨γ.1 (g_inverse_lipschitz g r (.inr (.inl i))) (g_inverse_lipschitz g r (.inr (.inr j))) + k * w, ?_⟩
      simp only [smul_eq_mul, eq_intCast, Int.cast_mul, Int.cast_natCast, Int.cast_add] at h1 ⊢
      rw [h1, h4]; ring
    have h5 := abs_le.1 (hx i j)
    simp only [Matrix.neg_apply, Matrix.map_apply, ha, ha', intCast_re, Rat.cast_intCast] at h5
    have reduction_coordinate_height_dichotomy : a' < a + 1 := by exact_mod_cast (by linarith [h5.2] : (a' : ℝ) < a + 1)
    have h7 : a < a' + 1 := by exact_mod_cast (by linarith [h5.1] : (a : ℝ) < a' + 1)
    simp only [real_cast_bound_at_level, map_to_real_x, Matrix.map_apply, ha, ha', Rat.cast_intCast, ofReal_intCast]
    rw [show a' = a by omega]
  rw [h_entropy_bound_7] at co_intertwining pow_four_le_two_pow
  refine ⟨γ, (X.membership_characterization_galois_action_height_bounds γ).2 ⟨h, fun S hS => ?_⟩, ?_⟩
  · obtain ⟨t, ht, e'⟩ := hn (delta_i S) hS.2
    exact ⟨t, ht, funext fun ⟨o, i⟩ => by rw [co_intertwining S hS t e', hq, one_mul]; rfl⟩
  · rw [← ((X.ad_J_is_idempotent_cubed g r).1 T' hT').1, ← ((X.ad_J_is_idempotent_cubed g r).1 _ (X.group_action_preserves_subset h hT)).1, p1, p2, ← etale_and_subring, ← hB,
      add_right_cancel (pow_four_le_two_pow.trans (add_comm _ _))]

theorem derivative_injectivity (hG : good_function_structure_probabilistic_independence_bounds g M c₀ 𝒯) (T : triplet_structure (g + r)) (hT : T ∈ extended_siegel_domain g r) (Δ : triplet_structure (g + r)) (s : ℂ) (hΔ : Δ.IsSymm)
    (hd : ∀ k, deriv (fun t : ℂ => co M (T + t • Δ) k) 0 = s * co M T k) : Δ = 0 := by
  have hF := X.hf g M hG.compatible_structure_canonical_family.1 (dvd_trans ⟨2, rfl⟩ hG.compatible_structure_canonical_family.2.1) (delta_i T) hT.2
  have hs : ∀ t : ℂ, (T + t • Δ).IsSymm := fun t => hT.1.add (hΔ.smul t)
  have t1 : ∀ t : ℂ, delta_i (T + t • Δ) = delta_i T + t • delta_i Δ := fun _ => rfl
  have t2 : ∀ t : ℂ, twist_unit (T + t • Δ) = twist_unit T + t • twist_unit Δ := fun _ => rfl
  have sum_bounded_by_next_growth : ∀ t : ℂ, (T + t • Δ).submatrix (Fin.natAdd g) (Fin.natAdd g) =
    T.submatrix (Fin.natAdd g) (Fin.natAdd g) + t • Δ.submatrix (Fin.natAdd g) (Fin.natAdd g) := fun _ => rfl
  have h0 : ∀ c, deriv (fun t : ℂ => rational_theta_series M (delta_i T + t • delta_i Δ) c) 0 = s * rational_theta_series M (delta_i T) c := fun c => by
    simpa only [co_none_eq (hs _), co_none_eq hT.1, t1] using hd (none, c)
  have h1 : delta_i Δ = 0 := hG.base.derivative_injectivity (delta_i T) hT.2 _ s (hΔ.submatrix _) h0
  obtain rfl : s = 0 := by
    obtain ⟨c, hc⟩ := Function.ne_iff.1 ((X.a2 g M 𝒯 hG.compatible_structure_canonical_family).2.2.2.1 (delta_i T) hT.2)
    have := h0 c
    simp only [h1, smul_zero, add_zero, deriv_const] at this
    exact (mul_eq_zero.1 this.symm).resolve_right hc
  have h2 : ∀ k, HasDerivAt (fun t : ℂ => co M (T + t • Δ) k) 0 0 := fun k => by
    have d0 : DifferentiableAt ℂ (fun (t : ℂ) i j => T i j + t * Δ i j) 0 := by fun_prop
    have d1 := DifferentiableAt.comp (g := fun T' : Fin (g + r) → Fin (g + r) → ℂ => filtration_matroid (Matrix.of T') (construct_vector_from_key k)) 0
      (by simpa only [zero_mul, add_zero] using (((X.bound_iterated g r).1 T hT).2.2.1 (construct_vector_from_key k)).differentiableAt) d0
    have d2 : DifferentiableAt ℂ (fun t : ℂ => co M (T + t • Δ) k) 0 := by
      simp only [co_equals_quadratic_form_of_embedding]; exact d1
    have := d2.hasDerivAt
    rwa [hd, zero_mul] at this
  generalize hW : T.submatrix (Fin.natAdd g) (Fin.natAdd g) = W at sum_bounded_by_next_growth
  have h3 : ∀ (t : ℂ) o (c : separating_model_data g M), co M (T + t • Δ) (o, c) = witt_vector_iterated_verschiebung (delta_i T) (fun i => ((c i : ℕ) : ℝ) / M)
      (twist_unit T *ᵥ construct_H_from_e (monomial_to_poly o) + t • twist_unit Δ *ᵥ construct_H_from_e (monomial_to_poly o)) *
        ex ((weighted_matrix_sum W o + t * weighted_matrix_sum (Δ.submatrix (Fin.natAdd g) (Fin.natAdd g)) o) / 2) := fun t o c => by
    rw [co_formula_symmetric_exponential (hs t), t1, t2, sum_bounded_by_next_growth, h1, smul_zero, add_zero, orientation_indicator_cast_commutes, add_mulVec, add_mulVec, smul_mulVec, smul_mulVec,
      dotProduct_add, dotProduct_smul]
    rfl
  have h4 : ∀ o, twist_unit Δ *ᵥ construct_H_from_e (monomial_to_poly o) = 0 := fun o => by
    obtain ⟨η, hη⟩ := complexification_surjective (τ := delta_i T) hT.2 (twist_unit Δ *ᵥ construct_H_from_e (monomial_to_poly o))
    obtain ⟨y, hy⟩ := complexification_surjective (τ := delta_i T) hT.2 (twist_unit T *ᵥ construct_H_from_e (monomial_to_poly o))
    generalize weighted_matrix_sum (Δ.submatrix (Fin.natAdd g) (Fin.natAdd g)) = q at h3
    let G : ℂ → ℂ := fun t => ex (-((embed_inr_to_complex y + t • embed_inr_to_complex η) ⬝ᵥ (shifted_complex_vec (delta_i T) y + t • shifted_complex_vec (delta_i T) η)) / 2 -
      (weighted_matrix_sum W o + t * q o) / 2)
    have cone_membership_divisibility : DifferentiableAt ℂ G 0 := by unfold G ex dotProduct; fun_prop
    have e : ∀ (t : ℝ) c, box_sum_over_finite_set M (delta_i T) (y + t • η) c = G t * co M (T + (t : ℂ) • Δ) (o, c) := fun t c => by
      rw [h3, box_sum_over_finite_set, lower_tail_eq_indicator_icio (τ := delta_i T) hT.2.1, embed_inr_additive, embed_inr_smul, shifted_vec_additive, complexification_smul, ← hy, ← hη, mul_left_comm, ← exp_addition_formula,
        sub_add_cancel, mul_comm]
    have := hF.2.2.1 y η (deriv G 0 / G 0) fun c => by
      have d := (cone_membership_divisibility.hasDerivAt.mul (h2 (o, c))).comp_ofReal (z := 0)
      have e0 := e 0 c
      rw [zero_smul, add_zero, ofReal_zero] at e0
      simp only [e]
      rw [e0, ← mul_assoc, div_mul_cancel₀ _ (show G 0 ≠ 0 from complex_exp_ne_zero_torus_fourier_theta_series _)]
      rw [mul_zero, add_zero] at d
      exact d
    rw [← hη, this, ← zero_smul ℝ (0 : fin_g_coproduct g → ℝ), complexification_smul, ofReal_zero, zero_smul]
  have h5 : ∀ o, weighted_matrix_sum (Δ.submatrix (Fin.natAdd g) (Fin.natAdd g)) o = 0 := fun o => by
    obtain ⟨c, hc⟩ := Function.ne_iff.1 (hF.1 (abs_ev T *ᵥ monomial_to_poly o))
    rw [box_sum_over_finite_set, lower_tail_eq_indicator_icio (τ := delta_i T) hT.2.1, linear_map_identity hT] at hc
    have d := h2 (o, c)
    simp only [h3, h4, smul_zero, add_zero] at d
    generalize weighted_matrix_sum (Δ.submatrix (Fin.natAdd g) (Fin.natAdd g)) o = q at d ⊢
    have d1 := ((((((hasDerivAt_id (0 : ℂ)).mul_const q).const_add (weighted_matrix_sum W o)).div_const 2).const_mul
      (2 * Real.pi * I)).cexp).const_mul (witt_vector_iterated_verschiebung (delta_i T) (fun i => ((c i : ℕ) : ℝ) / M) (twist_unit T *ᵥ construct_H_from_e (monomial_to_poly o)))
    have d2 := (mul_eq_zero.1 ((mul_eq_zero.1 ((mul_eq_zero.1 (d1.unique d)).resolve_left
      (right_ne_zero_of_mul hc))).resolve_left (exp_ne_zero _))).resolve_left two_pi_I_ne_zero
    linear_combination 2 * d2
  have reduction_coordinate_height_dichotomy : ∀ i j, Δ (Fin.castAdd r i) (Fin.natAdd g j) = 0 := fun i j => by
    have := congrFun (h4 (digit_weighted_with_piecewise_gamma j)) i
    rwa [retraction_of_embed_std_basis, mulVec_single_one] at this
  ext a b
  refine Fin.addCases (fun i => ?_) (fun i => ?_) a <;> refine Fin.addCases (fun j => ?_) (fun j => ?_) b
  · exact congrFun (congrFun h1 i) j
  · exact reduction_coordinate_height_dichotomy i j
  · exact (hΔ.apply _ _).trans (reduction_coordinate_height_dichotomy j i)
  · rcases prime_divisibility_matrix (hΔ.submatrix (Fin.natAdd g)) i j with h | ⟨o, h⟩
    · exact h.trans (h5 _)
    · rw [h5, h5, h5, sub_zero, sub_zero] at h
      exact (mul_eq_zero.1 h).resolve_left two_ne_zero

end growth_data_sorting_network_permutation_bounds

end theta_series_lie_algebra.B
