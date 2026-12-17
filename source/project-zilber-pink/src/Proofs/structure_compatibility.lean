import Proofs.block_diag_matrix_ops
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace theta_series_lie_algebra.derivation_eval_structure
open Matrix Complex matrix_quadratic_form_bounds
open theta_series_lie_algebra.lie_algebra_height_and_submodule (extract_witness_from_existential_bounded_field_degree_framework Ext)
open theta_series_lie_algebra.pade_approximation_main (bounded_rational_matrix_lie_algebra_height_and_submodule conditional_vector_map matrix_linear_equiv_pi bound_composed int_to_complex_vec bezout_coprime_data derivation_frame_existence)
variable {g r : ℕ}
variable {g₀ g₁ : ℕ}

theorem instance_structure_compatibility_and_submodule_decomposition : ext_implies_nonvanishing_product_chain := by
  rintro ⟨fr, -, -, ⟨m1, double_poly_map, ad_J_is_idempotent_cubed, galois_division_valuation, -⟩, -, ⟨-, bound_iterated, -⟩, -⟩ card_bound_2 prod_card_bound - g₀ g₁ r
  have witt_trunc_lift := fun {g} {T : triplet_structure (g + r)} h => ((ad_J_is_idempotent_cubed g r).1 T h).2.1
  have sg : ∀ T₀ ∈ extended_siegel_domain g₀ r, ∀ T₁ ∈ extended_siegel_domain g₁ r, sign_form (delta_i T₀) (delta_i T₁) ∈ symm_implies (g₀ + g₁) := fun T₀ h₀ T₁ h₁ =>
    vec_mul_block_diag T₀ T₁ ▸ (((card_bound_2 g₀ r g₁ r).1 T₀ T₁).1.2 ⟨h₀, h₁⟩).2
  refine ⟨fun T₀ h₀ T₁ h₁ => ?_, fun T hT h => ?_⟩
  · obtain ⟨a1, a2, a3, a_le_t_minus_invR_times_J_with_Q, ackermann_bound_by_A⟩ := (ad_J_is_idempotent_cubed _ r).2.1 _ (sg T₀ h₀ T₁ h₁)
      (core_morphism_map ℝ (Fin.castAdd g₁ : Fin g₀ → _) * abs_ev T₀ + core_morphism_map ℝ (Fin.natAdd g₀ : Fin g₁ → _) * abs_ev T₁) _ ((witt_trunc_lift h₀).add (witt_trunc_lift h₁))
    rw [← pairing_decomposition_formula h₀ h₁] at a1 a2 a3 a_le_t_minus_invR_times_J_with_Q ackermann_bound_by_A
    have iterate_ack_four_le_ack_six := (congrArg cast_to_complex a2).trans (eval_additivity_on_pair (τ₀ := delta_i T₀) (τ₁ := delta_i T₁) h₀.2 h₁.2)
    refine ⟨a1, iterate_ack_four_le_ack_six, a3, a_le_t_minus_invR_times_J_with_Q, ?_, fun S hS => ?_, fun M o c => ?_, fun β D hβ hD => ?_⟩
    · have r1 : ∀ {m n : Type} (A B : Matrix m n ℝ), real_cast_bound_at_level (A + B) = real_cast_bound_at_level A + real_cast_bound_at_level B := fun A B => by ext; simp [real_cast_bound_at_level]
      have r2 : ∀ {a : ℕ} (f : Fin a → Fin (g₀ + g₁)) (A : matrix_over a ℝ), real_cast_bound_at_level (up f A) = up f (real_cast_bound_at_level A) := fun f => up_map_a_eq_up ofRealHom
      have minimum_exponential_sum_implies_zero_derivative : ∀ {a : ℕ} (f : Fin a → Fin (g₀ + g₁)) (A : theta_series_lie_algebra.is_product_function a r ℝ), real_cast_bound_at_level (core_morphism_map ℝ f * A) = core_morphism_map ℂ f * real_cast_bound_at_level A := fun f A =>
        (Matrix.map_mul (f := ofRealHom)).trans (by rw [vandermonde_map_ring_hom_structure_compatibility_and_submodule_decomposition]; rfl)
      have fin24_to_fin4_integer_table : theta_series_lie_algebra.toC (central_element (g₀ + g₁) r) = submodule_of_sub 1 0 0 0 := (map_ring_hom_special_eigenspace_transform_2 _ _ _ _ (Rat.castHom ℂ).toAddMonoidHom).trans (by simp)
      rw [(galois_division_valuation _ r _ a1).2.2.1, (galois_division_valuation _ r _ h₀).2.2.1, (galois_division_valuation _ r _ h₁).2.2.1, iterate_ack_four_le_ack_six, a3, a_le_t_minus_invR_times_J_with_Q, blockDiag_mul_blockEmbed, block_diag_sum_smul, up_induction_compat, up_induction_compat, fin24_to_fin4_integer_table,
        pade_approximation_main.tuple_add (m1 := m1), pade_approximation_main.tuple_smul (m1 := m1), pade_approximation_main.tuple_sub (m1 := m1)]
      simp only [r1, r2, minimum_exponential_sum_implies_zero_derivative]
      congr 1
      · simp
      · simp
      · simp only [Matrix.mul_sub, Matrix.mul_smul]; module
      · module
    · obtain ⟨c1, c2, abs_le_one_cases, main_result_step_three, -⟩ := (ad_J_is_idempotent_cubed _ r).2.1 (delta_i T₀) h₀.2 (abs_ev T₀) _ ((witt_trunc_lift h₀).add hS)
      obtain ⟨d1, d2, d3, D4_vec_mul_injective, -⟩ := (ad_J_is_idempotent_cubed _ r).2.1 (delta_i T₁) h₁.2 (abs_ev T₁) _ ((witt_trunc_lift h₁).add hS.neg)
      rw [((ad_J_is_idempotent_cubed _ r).1 _ h₀).2.2.2, ((ad_J_is_idempotent_cubed _ r).1 _ h₁).2.2.2, pairing_decomposition_formula c1 d1, c2, abs_le_one_cases, main_result_step_three, d2, d3, D4_vec_mul_injective, pairing_decomposition_formula h₀ h₁,
        add_add_add_comm, add_neg_cancel, add_zero]
    · rw [(((bound_iterated _ r).1 _ a1).2.2.2 M _).1, (((bound_iterated _ r).1 _ h₀).2.2.2 M _).1, (((bound_iterated _ r).1 _ h₁).2.2.2 M _).1, a2, a_le_t_minus_invR_times_J_with_Q,
        ← (congrArg _ a3).trans (ideal_elements_square_zero _ _).1, ← (congrArg _ a3).trans (ideal_elements_square_zero _ _).2, transpose_vandermonde_submatrix, transpose_vandermonde_submatrix, mul_mul_mul_comm,
        ← B.exp_addition_formula, add_mulVec, dotProduct_add, add_div, box_sum_over_finite_set, box_sum_over_finite_set, box_sum_over_finite_set, lower_tail_sup, lower_tail_sup, lower_tail_sup, sign_form, prod_card_bound _ _ (delta_i T₀) h₀.2 (delta_i T₁) h₁.2,
        mul_mul_mul_comm (ex _), ← B.exp_addition_formula, B.bilin_form_eq_matvec, B.bilin_form_eq_matvec, B.bilin_form_eq_matvec]
      congr 3
      simp [dotProduct, mulVec, Fin.sum_univ_add, B.main_result_step_two, B.embed_inr_to_complex]
      ring
    · obtain ⟨γ, hγ, b, c, hc, rfl⟩ := (((double_poly_map g₁ r).1 ℚ).1 β).1 hβ
      have s1 := symplectic_block_embed_mem (a := g₀) hγ
      obtain ⟨c0, linear_bound_coefficient, -⟩ := ((fr.hL2 g₁).2.2.2 γ hγ).2 (delta_i T₁) h₁.2
      have main_result_final := ((ad_J_is_idempotent_cubed _ r).2.1 (delta_i T₁) h₁.2 (abs_ev T₁) _ (witt_trunc_lift h₁)).2.2.2.2 γ hγ b c hc
      rw [((ad_J_is_idempotent_cubed _ r).1 _ h₁).1] at main_result_final
      obtain ⟨c1, c2, abs_le_one_cases, main_result_step_three, -⟩ := (ad_J_is_idempotent_cubed _ r).2.1 _ c0 (toR γ * abs_ev T₁ + map_to_real_x b) _ ((witt_trunc_lift h₁).add (((hc.map (Rat.cast : ℚ → ℝ)).add
        ((pade_approximation_main.bracket_is_symmetric (m1 := m1) (v := map_to_real_x b) (v' := toR γ * abs_ev T₁)).smul (2 : ℝ)⁻¹)).map ofReal))
      refine ⟨six_zero_instance (symplectic_block_embed g₀ γ) (core_morphism_map ℚ (Fin.natAdd g₀ : Fin g₁ → _) * b) c,
        (((double_poly_map _ r).1 ℚ).1 _).2 ⟨_, s1, _, c, hc, rfl⟩, ?_, ?_⟩
      · obtain ⟨zero_pos_def, X, x1, c0_prime_bound⟩ := bounded_denominator_characterization.1 hD
        obtain ⟨one_le_y_x, y2, h_zero_set_cover, def_delta_weighted_term⟩ := (scaled_boundedness_componentwise x1).1 c0_prime_bound
        have i_two_ge_one : bounded_rational_matrix_lie_algebra_height_and_submodule 1 (core_morphism_map ℚ (Fin.natAdd g₀ : Fin g₁ → _)) := pade_approximation_main.bounded_integer_lift_one.sub' _ _
        have i0 : bounded_rational_matrix_lie_algebra_height_and_submodule 1 (core_morphism_map ℚ (Fin.castAdd g₁ : Fin g₀ → _)) := pade_approximation_main.bounded_integer_lift_one.sub' _ _
        have integer_matrix_one := (((i0.mul pade_approximation_main.bounded_integer_lift_one).mul i0.transpose_2).smul D).add ((i_two_ge_one.mul one_le_y_x).mul i_two_ge_one.transpose_2)
        have total_scale := i_two_ge_one.mul y2
        have power_p_minus_one_in_closure := h_zero_set_cover.mul i_two_ge_one.transpose_2
        rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_add] at integer_matrix_one
        rw [Matrix.mul_smul] at total_scale
        rw [Matrix.smul_mul] at power_p_minus_one_in_closure
        refine bounded_denominator_characterization.2 ⟨zero_pos_def, X + (_ + (_ + _)), x1.trans (Nat.le_add_right _ _), (scaled_boundedness_componentwise (x1.trans (Nat.le_add_right _ _))).2
          ⟨integer_matrix_one.mono (le_add_left (Nat.le_add_right _ _)), total_scale.mono (le_add_left (le_add_left (Nat.le_add_right _ _))),
            Eq.mp (congrArg (fun A => bounded_rational_matrix_lie_algebra_height_and_submodule _ ((D : ℚ) • A)) ?_) (power_p_minus_one_in_closure.mono (le_add_left (le_add_left (Nat.le_add_left _ _)))),
            Eq.mp (congrArg (fun A => bounded_rational_matrix_lie_algebra_height_and_submodule _ ((D : ℚ) • (c - (2 : ℚ)⁻¹ • A))) ?_) (def_delta_weighted_term.mono (Nat.le_add_right _ _))⟩⟩
        · rw [transpose_mul, Matrix.mul_assoc bᵀ _ (J _ ℚ), vandermonde_transpose_commutes_with_J, symplectic_block_embed, up, up]
          simp only [Matrix.mul_assoc, (ideal_elements_square_zero _ _).2, Matrix.neg_mul]
        · rw [transpose_mul, Matrix.mul_assoc bᵀ _ (J _ ℚ), vandermonde_transpose_commutes_with_J]
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc _ᵀ (core_morphism_map _ _), vandermonde_transpose_mul_self_eq_one (Fin.natAdd_injective g₁ g₀), Matrix.one_mul]
      · have t1 : toR (symplectic_block_embed g₀ γ) = up (Fin.castAdd g₁) 1 + up (Fin.natAdd g₀) (toR γ) :=
          (Matrix.map_add _ (map_add (Rat.castHom ℝ)) _ _).trans (by
            rw [up_map_a_eq_up, up_map_a_eq_up, Matrix.map_one _ (map_zero _) (map_one _)]; rfl)
        have t2 : map_to_real_x (core_morphism_map ℚ (Fin.natAdd g₀ : Fin g₁ → _) * b) = core_morphism_map ℝ (Fin.castAdd g₁ : Fin g₀ → _) * (0 : theta_series_lie_algebra.is_product_function g₀ r ℝ) + core_morphism_map ℝ (Fin.natAdd g₀ : Fin g₁ → _) * map_to_real_x b :=
          (Matrix.map_mul (f := Rat.castHom ℝ)).trans (by rw [vandermonde_map_ring_hom_structure_compatibility_and_submodule_decomposition, Matrix.mul_zero, zero_add]; rfl)
        have sum_bounded_by_next_growth : IsUnit (toR γ).det := (Rat.castHom ℝ).map_det γ ▸ (SymplecticGroup.symplectic_det hγ).map (Rat.castHom ℝ)
        obtain ⟨d0, complex_sum_bounded_by, -⟩ := ((fr.hL2 _).2.2.2 _ s1).2 _ (sg T₀ h₀ T₁ h₁)
        have d1 := sg T₀ h₀ _ c1
        rw [ackermann_bound_by_A _ s1 _ c hc, main_result_final]
        erw [pairing_decomposition_formula h₀ c1, c2, abs_le_one_cases, main_result_step_three]
        rw [c2] at d1
        rw [t1, t2, blockDiag_mul_blockEmbed, block_diag_sum_smul, pade_approximation_main.bracket_left_zero, (fr.complexification_tensor_lift_2 _).2.1 d0 d1 (by
          rw [complex_sum_bounded_by, eval_additivity_on_pair (τ₀ := delta_i T₀) (τ₁ := delta_i T₁) h₀.2 h₁.2, eval_additivity_on_pair (τ₀ := delta_i T₀) h₀.2 c0, linear_bound_coefficient, t1,
            inv_eq_right_inv (B := up (Fin.castAdd g₁) 1 + up (Fin.natAdd g₀) (toR γ)⁻¹) (by
              rw [blockDiag_mul_structure_compatibility_and_submodule_decomposition, mul_nonsing_inv _ sum_bounded_by_next_growth, mul_one, up_one_add_up_one_eq_one]), blockDiag_mul_structure_compatibility_and_submodule_decomposition, blockDiag_mul_structure_compatibility_and_submodule_decomposition, one_mul, mul_one])]
        congr 1
        · simp only [Matrix.mul_add, Matrix.mul_zero, Matrix.one_mul]; abel
        · rw [zero_add, add_assoc]; rfl
  · have e0 := fromBlocks_antiDiag_decomposition (R := ℝ) (a := g₀) (b := g₁) 0 0 0 0 1 0 0 1
    rw [fromBlocks_zero, fromBlocks_one, scale_zero_id, zero_add, show sign_form (0 : Matrix (Fin g₀) (Fin g₀) ℝ)
      (0 : Matrix (Fin g₁) (Fin g₁) ℝ) = 0 by simp [sign_form]] at e0
    rw [← e0, cast_to_complex, fromBlocks_multiply, fromBlocks_multiply, fromBlocks_inj] at h
    simp only [mul_zero, zero_mul, add_zero, zero_add] at h
    have u : IsUnit ((delta_i T).map im).det := hT.2.2.det_pos.ne'.isUnit
    have matrix_right_inverse : (delta_i T).map im * sign_form 0 1 = sign_form 0 1 * (delta_i T).map im := by
      rw [← nonsing_inv_mul_cancel_right _ (_ * sign_form 0 1) u, mul_assoc _ (sign_form 0 1), ← h.2.2.1, mul_nonsing_inv_cancel_left _ _ u]
    have matrix_left_inverse : (delta_i T).map re * sign_form 0 1 = sign_form 0 1 * (delta_i T).map re := by
      rw [← nonsing_inv_mul_cancel_right _ (_ * sign_form 0 1) u, mul_assoc _ (sign_form 0 1), ← h.2.2.1, ← mul_assoc, h.1, mul_assoc,
        nonsing_inv_mul_cancel_right _ _ u]
    have unit_shift_lemma : ∀ x y, delta_i T (Fin.castAdd g₁ x) (Fin.natAdd g₀ y) = 0 := fun x y => Complex.ext
      (by simpa [Matrix.mul_apply, Fin.sum_univ_add, sign_form, Matrix.one_apply] using congrFun₂ matrix_left_inverse (Fin.castAdd g₁ x) (Fin.natAdd g₀ y))
      (by simpa [Matrix.mul_apply, Fin.sum_univ_add, sign_form, Matrix.one_apply] using congrFun₂ matrix_right_inverse (Fin.castAdd g₁ x) (Fin.natAdd g₀ y))
    have pair_four_eq_neg_2 : ∀ x y, delta_i T (Fin.natAdd g₀ y) (Fin.castAdd g₁ x) = 0 := fun x y => (hT.2.1.apply _ _).trans (unit_shift_lemma x y)
    obtain ⟨c1, c2, abs_le_one_cases, main_result_step_three, -⟩ := (ad_J_is_idempotent_cubed _ r).2.1 ((delta_i T).submatrix (Fin.castAdd g₁) (Fin.castAdd g₁))
      ⟨hT.2.1.submatrix _, hT.2.2.submatrix (Fin.castAdd_injective _ _)⟩ ((core_morphism_map ℝ (Fin.castAdd g₁ : Fin g₀ → _))ᵀ * abs_ev T) _ (witt_trunc_lift hT)
    obtain ⟨d1, d2, d3, D4_vec_mul_injective, -⟩ := (ad_J_is_idempotent_cubed _ r).2.1 ((delta_i T).submatrix (Fin.natAdd g₀) (Fin.natAdd g₀))
      ⟨hT.2.1.submatrix _, hT.2.2.submatrix (Fin.natAdd_injective _ _)⟩ ((core_morphism_map ℝ (Fin.natAdd g₀ : Fin g₁ → _))ᵀ * abs_ev T) 0 isSymm_zero
    refine ⟨_, c1, _, d1, ?_⟩
    rw [pairing_decomposition_formula c1 d1, c2, abs_le_one_cases, main_result_step_three, d2, d3, D4_vec_mul_injective, ← split, add_zero, show sign_form _ _ = delta_i T from
      block_diag_matrix_injective (by rintro (x | x) (y | y) <;> simp [sign_form, unit_shift_lemma, pair_four_eq_neg_2]), ((ad_J_is_idempotent_cubed _ r).1 _ hT).1]

end theta_series_lie_algebra.derivation_eval_structure
