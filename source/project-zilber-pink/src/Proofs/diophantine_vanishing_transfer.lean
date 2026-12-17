import Proofs.valuation_field_existence

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.H.U
open Matrix Complex matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds matrix_quadratic_form_bounds.number_theoretic_transfer.height_bound_thue_siegel
open MvPolynomial (aeval eval monomial)
open matrix_quadratic_form_bounds.F (proportional_entries_from)
open matrix_quadratic_form_bounds.number_theoretic_transfer (bounded_prime_ideal valuation_ring_contraction filter_add_step)
open scoped IntermediateField
variable {D : data_bundle_almost_complex_lattice_automorphic} (C : D.galois_descent_data_approximation_admissibility) {ζ : ℂ}

theorem r_implies (r : matrix_quadratic_form_bounds.number_theoretic_transfer.definable_lattice_transfer) (m : ℕ) : ∃ c : ℕ, ∀ (σ : Type) [Fintype σ] (L : Type) [Field L] [CharZero L] [IsAlgClosed L]
    (S : Fin m → ℂ) (X Z : ℕ) (T : σ → L) ξ ev N (I : index_data_structure C m), presentation_data_descent_data_frobenius_lifting S X Z T ξ ev N → 2 ≤ X → X ^ c ≤ Z →
    (∀ f : MvPolynomial (Fin m) ℤ, integer_matrix_properties f X (2 ^ X) → aeval S f = 0 → aeval ξ f = 0) ∧ (Is I X S → Is I X ξ) := by
  obtain ⟨c, H⟩ := r m
  refine ⟨(C.r 3 + 1) * c, fun σ _ L _ _ _ S X Z T ξ ev N I h c0_prime_bound one_point_weighted_sum_probabilistic_independence_bounds => ?_⟩
  obtain ⟨Y, one_le_y_x, y2, h_zero_set_cover⟩ : ∃ Y, C.r 3 + 1 ≤ Y ∧ X ≤ Y ∧ Y ^ c ≤ Z :=
    ⟨X ^ (C.r 3 + 1), (Nat.lt_pow_self c0_prime_bound).le, Nat.le_self_pow (by omega) X, pow_mul X _ c ▸ one_point_weighted_sum_probabilistic_independence_bounds⟩
  replace H := H σ L S X Y Z T ξ ev N h (by omega) y2 h_zero_set_cover
  have K : ∀ {f f' : MvPolynomial (Fin m) ℤ} {D D' B B'}, integer_matrix_properties f D B → integer_matrix_properties f' D' B' → D ≤ Y → D' ≤ Y →
      B + B' ≤ 2 ^ 2 → aeval S f = aeval S f' → aeval ξ f = aeval ξ f' := fun p p' d d' b e => by
    rw [← sub_eq_zero, ← map_sub] at e ⊢
    exact H _ (((p.mono d le_rfl).sub_2 (p'.mono d' le_rfl)).mono le_rfl (b.trans (pow_le_pow_right₀ one_le_two (by omega)))) e
  have x := integer_matrix_properties.X (σ := Fin m)
  have cd : ∀ Q : Finset (Fin (C.r 3)), Q.card + 1 ≤ Y := fun Q => by have := Q.card_le_univ.trans_eq (Fintype.card_fin _); omega
  refine ⟨fun f p => H f (p.mono y2 (pow_le_pow_right₀ one_le_two y2)), fun ⟨⟨Q, q, A, a, a', e⟩, e1, e2⟩ =>
    ⟨⟨Q, q, A, a, a', fun j => ?_⟩, fun t => ⟨(e1 t).1.imp fun c e => ?_, fun c => ?_⟩, fun t Q q => ?_⟩⟩
  · have := cd Q
    simpa using K ((x (I.χ j)).mul (matrix_quadratic_form_bounds.number_theoretic_transfer.I.product_card_bound_analytic_combinatorics Q (I.u j))) ((x I.z).pow A) (by omega) (by omega) (by norm_num)
      (by simpa using e j)
  · simpa using K (x I.z) ((x (I.u false c)).sub_2 (x (I.u true c))) (by omega) (by omega) (by norm_num) (by simpa using e)
  · simpa using K ((x (I.u false c)).sub_2 (x (I.u true c))) ((x I.z).mul (x (I.ρ c))) (by omega) (by omega) (by norm_num)
      (by simpa using (e1 t).2 c)
  · have := cd Q
    simpa using K (matrix_quadratic_form_bounds.number_theoretic_transfer.I.product_card_bound_analytic_combinatorics Q (I.u false)) ((x I.z).mul (x (I.μ Q))) (by omega) (by omega) (by norm_num)
      (by simpa using e2 t Q q)

theorem index_type_constructor (h_mul_le_9 : transcendence_degree_lower_bound_roth_type_height_bounds) (hST : equivariance_valuation_approximation) (h_val_galois_bound : matrix_quadratic_form_bounds.number_theoretic_transfer.valuation_bound_under_galois) (w_reduction_descent : matrix_quadratic_form_bounds.number_theoretic_transfer.main_axiom_system) (h_height_valuation : matrix_quadratic_form_bounds.number_theoretic_transfer.height_inequality_with_valuation_constraints) (matrix_conjugate : h_field_automorphism_extension) (hH : linear_independence_and_finite_rank) (h_lv_zero : theta_abelian_variety_heights)
    (z : is_admissible_algebraic_number C ζ) (m₀ m c₁ n : ℕ) (modular_form_norm_estimates : bounded_truncation_existence C) (submatrix_2 : existence_of_zeta_m_c C ζ m₀) : ∃ c : ℕ, ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L]
    (I : index_data_structure C m) x (k : vector_field_and_frame_conditions) [NumberField k] (y : Fin m → k) (P X Z : ℕ) (T : Fin (n + 1) → L) (ξ : Fin m → L) (ev : integral_closure_with_rationals T →+* ℂ)
    (N : ℕ) U (N₀ : ℕ) v (𝒬 : Finset ℕ) w, quaternion_structure I ζ x (fun i => y i) X Z T ξ ev N → X ^ c ≤ Z → y I.z ≠ 0 →
    unimodular_closure_property D U (x false) → D.projection_structure_step_filtration_projection U N₀ v → Module.finrank ℚ k ≤ X → N₀ ≤ 2 ^ X → P ≤ X →
    (∀ f : MvPolynomial (Fin m) ℤ, integer_matrix_properties f X (2 ^ X) → aeval (fun i => (y i : ℂ)) f = 0 → aeval ξ f = 0) →
    prime_set_valuation_condition I ζ m₀ c₁ P x y v 𝒬 w → choice_admissibility D (x false) (X ^ c) ∨
      ∑ p ∈ 𝒬, Real.log p ≤ Height.logHeight (fun o : Option (Fin m) => o.elim 1 y) / X + X ^ c := by
  classical
  obtain ⟨c2, h_lv_zero⟩ := h_lv_zero D C ζ z m n modular_form_norm_estimates
  obtain ⟨abs_le_one_cases, hH⟩ := hH D C ζ z m n modular_form_norm_estimates
  obtain ⟨linear_bound_coefficient, h_mul_le_9⟩ := h_mul_le_9 n
  obtain ⟨main_result_final, submatrix_2⟩ := submatrix_2
  obtain ⟨main_classification_result, h7⟩ := (((matrix_quadratic_form_bounds.number_theoretic_transfer.height_bound_thue_siegel.rho_structure.identity_is_polynomial_growth.add (matrix_quadratic_form_bounds.number_theoretic_transfer.height_bound_thue_siegel.rho_structure.identity_is_polynomial_growth.pow main_result_final)).pow c₁).add (matrix_quadratic_form_bounds.number_theoretic_transfer.height_bound_thue_siegel.rho_structure.identity_is_polynomial_growth.pow main_result_final)).add
    ((matrix_quadratic_form_bounds.number_theoretic_transfer.height_bound_thue_siegel.rho_structure.const m).add ((matrix_quadratic_form_bounds.number_theoretic_transfer.height_bound_thue_siegel.rho_structure.const 2).mul ((matrix_quadratic_form_bounds.number_theoretic_transfer.height_bound_thue_siegel.rho_structure.const m₀).mul (matrix_quadratic_form_bounds.number_theoretic_transfer.height_bound_thue_siegel.rho_structure.identity_is_polynomial_growth.pow main_result_final))))
  obtain ⟨c, hc⟩ := exists_exponent_controlling_bound n c2 (abs_le_one_cases + 1) 3 linear_bound_coefficient main_classification_result
  refine ⟨c, fun L _ _ _ I x k _ y P X Z T ξ ev N U N₀ v 𝒬 w hd one_point_weighted_sum_probabilistic_independence_bounds hz block_sign_matrix hpr hk hN₀ compose_polynomial_with_arg rel hQ => ?_⟩
  have span_of_pair := hd.two
  have norm_inv_two_complex_le_one : X ^ c2 ≤ X ^ c := le_trans (Nat.le_add_left _ _) (hc X span_of_pair 0 0 (Nat.zero_le _) (Nat.zero_le _))
  rcases h_lv_zero L I x _ X Z T ξ ev N U N₀ v (vanishing_set_function_family n c2 X) hd (norm_inv_two_complex_le_one.trans one_point_weighted_sum_probabilistic_independence_bounds) block_sign_matrix hpr hN₀ with h | ⟨J, sc_reaches_class, left_kernel_of_one_minus_eps, matrix_j_def, h_class_reach, h_sc_reaches, hl⟩
  · exact .inl (bound_monotonicity_diophantine_approximation_valuation_3 h (by exact_mod_cast norm_inv_two_complex_le_one))
  right
  have standard_etale_charts : X ≤ threshold_bound_height_bound_thue_siegel n c2 X := Nat.le_add_left _ _
  obtain ⟨l, lp, x0_2, box_nat, lam_eq, ⟨Λ⟩⟩ := submatrix_2 (threshold_bound_height_bound_thue_siegel n c2 X) sc_reaches_class (span_of_pair.trans standard_etale_charts) h_class_reach
    (h_sc_reaches.trans (Nat.pow_le_pow_right two_pos ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))))
  replace h7 := h7 _ (span_of_pair.trans standard_etale_charts)
  replace hc := fun N => hc X span_of_pair _ N le_rfl
  beta_reduce at h7
  generalize threshold_bound_height_bound_thue_siegel n c2 X ^ main_result_final = Y at box_nat Λ h7
  generalize threshold_bound_height_bound_thue_siegel n c2 X ^ main_classification_result = b at h7 hc
  obtain ⟨G, eval2_vanishing_specialized, O, hd', ok, hto, sep, matrix_compatibility_under_map, hex, hB⟩ := hl m₀ l Y Λ lp lam_eq (by omega)
  obtain ⟨M, v', M0, hM1, hM⟩ := hQ.2 l Y Λ lp (by omega) (by omega)
  replace hM1 : M ≤ 2 ^ b := hM1.trans (Nat.pow_le_pow_right two_pos
    ((Nat.pow_le_pow_left (show P + Y ≤ threshold_bound_height_bound_thue_siegel n c2 X + Y by omega) c₁).trans (by omega)))
  obtain ⟨B, hBc, sat, hB⟩ := hB v'
  obtain ⟨hx, fd, hN⟩ := hH L I T ξ _ X Z eval2_vanishing_specialized N m₀ l Y Λ G hd'.mod span_of_pair ok
  have hF := hc _ (hN.trans ((Nat.mul_le_mul (Nat.le_add_right X b) (Nat.pow_le_pow_left (show Y ≤ X + b by omega) 2)).trans_eq
    (pow_succ' _ 2).symm))
  have triangular_action_conditions : 0 < Module.finrank (kernel_sub T) (G.K T ξ) := Module.finrank_pos
  have vanishing_propagation : 0 < (X + b) ^ (abs_le_one_cases + 1) := pow_pos (by omega) _
  have ax_schining_main : X + b ≤ (X + b) ^ (abs_le_one_cases + 1) := Nat.le_self_pow (by omega) _
  have matrix_determinant_diophantine_approximation : (X + Y) ^ abs_le_one_cases ≤ (X + b) ^ (abs_le_one_cases + 1) :=
    (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (Nat.le_succ _))
  have un : ∀ (E : IntermediateField (kernel_sub T) L) (j : ℕ) a, (N : L) ^ j * a ∈ E ↔ a ∈ E := fun E j a => ⟨fun h => by
    have := mul_mem (inv_mem (pow_mem (natCast_mem E N) j)) h
    rwa [inv_mul_cancel_left₀ (pow_ne_zero j (Nat.cast_ne_zero.2 hd'.mod.pos.ne'))] at this, mul_mem (pow_mem (natCast_mem E N) j)⟩
  have block_extract_lower_right := IntermediateField.subset_adjoin (kernel_sub T) (E := L)
  obtain ⟨ψ, combined_map_first_component, hψ, h_combined_map⟩ := h_mul_le_9 L T hd'.mod.basis (Fin m ⊕ Bool × Λ.A)
    (Sum.elim (fun i => N ^ 1 * ξ i) fun p => N ^ Y * G.U p.1 p.2) ((X + b) ^ (abs_le_one_cases + 1)) (X ^ c2) _ _ _ J O (G.K T ξ) B
    (le_antisymm (IntermediateField.adjoin_le_iff.2 (by
        rintro _ ((⟨i, rfl⟩ | ⟨a, rfl⟩) | ⟨a, rfl⟩)
        exacts [(un _ 1 _).1 (block_extract_lower_right _ ⟨.inl i, rfl⟩), (un _ Y _).1 (block_extract_lower_right _ ⟨.inr (false, a), rfl⟩), (un _ Y _).1 (block_extract_lower_right _ ⟨.inr (true, a), rfl⟩)]))
      (IntermediateField.adjoin_le_iff.2 (by
        rintro _ ⟨i | ⟨_ | _, a⟩, rfl⟩
        exacts [(un _ 1 _).2 (block_extract_lower_right _ (.inl (.inl ⟨i, rfl⟩))), (un _ Y _).2 (block_extract_lower_right _ (.inl (.inr ⟨a, rfl⟩))), (un _ Y _).2 (block_extract_lower_right _ (.inr ⟨a, rfl⟩))])))
    rfl (le_trans (by
      have := Nat.mul_le_mul_left m₀ Λ.card.1
      simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]; omega) Nat.lt_two_pow_self.le)
    (by
      rintro (i | p)
      · rw [Sum.elim_inl, pow_one]
        exact (hd'.mod.hs i).mono (by omega) (pow_le_pow_right₀ one_le_two (by omega))
      · exact (hx p.1 p.2).mono matrix_determinant_diophantine_approximation (pow_le_pow_right₀ one_le_two matrix_determinant_diophantine_approximation)) left_kernel_of_one_minus_eps matrix_j_def sep matrix_compatibility_under_map sat (product_power_inequality_height_bound_thue_siegel triangular_action_conditions vanishing_propagation hBc)
  clear hc ax_schining_main matrix_determinant_diophantine_approximation
  have total_coeff_degree : degree_2 T (ψ : L) ≤ Module.finrank (kernel_sub T) (G.K T ξ) := norm_le_total_norm _ ψ
  generalize Module.finrank (kernel_sub T) (G.K T ξ) = N₁ at hF triangular_action_conditions hψ h_combined_map total_coeff_degree
  generalize (X + b) ^ (abs_le_one_cases + 1) = W at hF vanishing_propagation hψ h_combined_map
  have def_adjoint_commutator : (n + 1) * (N₁ * W) + 2 * N₁ * W = (n + 3) * (N₁ * W) := by ring
  have derivation_mul_valuation_bound_valuation_quadratic_form_bounds : N₁ * W * cubic_polynomial_derivation_existence_localization n X = X * ((n + 3) * (N₁ * W)) * X := by unfold cubic_polynomial_derivation_existence_localization; ring
  rw [def_adjoint_commutator] at hψ
  change lattice_reindexing_linear_maps T (ψ : L) _ (2 ^ lift_to_zmod_p_pow n linear_bound_coefficient X W N₁) at hψ
  rw [derivation_mul_valuation_bound_valuation_quadratic_form_bounds] at h_combined_map
  unfold main_upper_bound_expression at hF
  have zero_pos_def : 0 < (n + 3) * (N₁ * W) := by positivity
  generalize (n + 3) * (N₁ * W) = D at hF hψ h_combined_map zero_pos_def
  generalize lift_to_zmod_p_pow n linear_bound_coefficient X W N₁ = E at hF hψ
  have x0 : val eval2_vanishing_specialized (ψ : L) ≠ 0 := fun e => combined_map_first_component (Subtype.ext
    (hST _ L T hd'.mod.basis ℂ eval2_vanishing_specialized ψ D E N₁ Z hd'.mod.indep hψ total_coeff_degree (by omega) (by omega) e))
  have germ_valuation_axioms : (1 : ℝ) ≤ 2 ^ E := one_le_pow₀ one_le_two
  obtain ⟨v1, v2, v3⟩ := w_reduction_descent m _ L _ X Z T ξ eval2_vanishing_specialized N ψ D _ hd'.mod germ_valuation_axioms hψ
  obtain ⟨Q, -, hT⟩ := hd'.div
  have main := h_height_valuation k (Fin m) y (y I.z) (val eval2_vanishing_specialized ψ) (X * D) (X * D * X) (2 ^ E * 2 ^ (X * D))
    (𝒬.filter fun p => ¬ p ∣ N * M) x0
    (v1 fun i => (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) (y i)).algebraMap (A := ℂ))
    (one_le_mul_of_one_le_of_one_le germ_valuation_axioms (one_le_pow₀ one_le_two)) v2 v3 (by
      intro p hp
      obtain ⟨hp, transform_neg_I_smul_composition⟩ := Finset.mem_filter.1 hp
      obtain ⟨pp, wp, rotated_exponential, wz⟩ := hQ.1 p hp
      refine ⟨pp, w p, wp, wz, fun O' e => ?_⟩
      rw [← e] at wp rotated_exponential
      have infinite_place_nat_eq_id := valuation_nat_eq_one_when_coprime O' (by simpa using (valuation_lt_one_comap_iff _ O' _).1 wp) pp fun h : p ∣ N => transform_neg_I_smul_composition (h.mul_right _)
      obtain ⟨F, _, le, hE⟩ := secondary_main_result_valuation_gauss_sum_transcendence matrix_conjugate hd'.mod ok hto infinite_place_nat_eq_id (fun f a => rel f (a.mono compose_polynomial_with_arg (pow_le_pow_right₀ one_le_two compose_polynomial_with_arg))) _
        (hM p hp (fun h => transform_neg_I_smul_composition (h.mul_left _)) O' e)
      refine h_val_galois_bound m n L _ X Z T ξ eval2_vanishing_specialized N I.z Q F O O' ψ _ hd'.mod hT (le (block_extract_lower_right _ (.inl (.inl ⟨_, rfl⟩)))) (le ψ.2) hψ.1 matrix_compatibility_under_map infinite_place_nat_eq_id rotated_exponential
        fun σ h1 h2 => h_combined_map _ (hB σ h1 (hE _ (fun i => ?_) h2 fun ht => hex ht σ h1))
      simpa [eval_ring_hom_transcendence_valuation_bounds_3] using (over_invariant_under_field_equiv matrix_compatibility_under_map σ (MvPolynomial.X i)).1)
  have choice_q_H_pi_bound : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  have nonvanishing_log_representation : Real.log (2 ^ E * 2 ^ (X * D)) ≤ (E + X * D : ℕ) := by
    rw [← pow_add, Real.log_pow]
    exact mul_le_of_le_one_right (Nat.cast_nonneg _) choice_q_H_pi_bound
  have hb : (Module.finrank ℚ k : ℝ) * Real.log (2 ^ E * 2 ^ (X * D)) ≤ (X * (E + X * D) : ℕ) := by
    rw [Nat.cast_mul X]
    exact (mul_le_mul_of_nonneg_left nonvanishing_log_representation (Nat.cast_nonneg _)).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hk) (Nat.cast_nonneg _))
  have s1 := real_linear_bound (a := (X * D : ℕ)) (X := X) (b := (X * (E + X * D) : ℕ))
    (Nat.one_le_cast.2 (Nat.mul_pos (by omega) zero_pos_def)) (Nat.one_le_cast.2 (by omega)) (Nat.cast_nonneg _)
    ((Nat.cast_mul (α := ℝ) (X * D) X ▸ main).trans (add_le_add_left hb _))
  have s2 := sum_log_weighted_monotone (𝒬.filter fun p => p ∣ N * M) (Nat.mul_pos hd'.mod.pos M0) fun p hp =>
    ⟨(hQ.1 p (Finset.mem_filter.1 hp).1).1, (Finset.mem_filter.1 hp).2⟩
  have cancellation_mod_three := log_le_pow_bound (a := X + b) (Nat.mul_pos hd'.mod.pos M0)
    (by rw [pow_add]; exact Nat.mul_le_mul hd'.mod.le hM1)
  have existence_bound_nat_param : ((X * (E + X * D) : ℕ) : ℝ) + (X + b : ℕ) ≤ (X : ℝ) ^ c := by
    have : X * (E + X * D) + (X + b) ≤ X ^ c := by omega
    exact_mod_cast this
  rw [← Finset.sum_filter_add_sum_filter_not 𝒬 fun p => p ∣ N * M]
  linarith

theorem opaque_secondary_theorem_conclusion : secondary_theorem_implication := by
  intro h2 h_mul_le_9 hST h_filter_cond_2 h_val_galois_bound w_reduction_descent h_height_valuation matrix_conjugate hH h_lv_zero D K ζ z m₀ m c₁ modular_form_norm_estimates submatrix_2
  choose cn derivation_valuation_transfer_from_hypotheses using fun n => index_type_constructor K h_mul_le_9 hST h_val_galois_bound w_reduction_descent h_height_valuation matrix_conjugate hH h_lv_zero z m₀ m c₁ n modular_form_norm_estimates submatrix_2
  obtain ⟨c1, hR⟩ := r_implies K h_filter_cond_2 m
  obtain ⟨C, spectrum_map_comp_3, hC⟩ : ∃ C, c1 ≤ C ∧ ∀ n < m, cn n ≤ C := ⟨c1 + ∑ n ∈ Finset.range m, cn n, Nat.le_add_right _ _,
    fun n hn => (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 hn)).trans (Nat.le_add_left _ _)⟩
  obtain ⟨C', h2⟩ := h2 m C
  refine ⟨C' * (C + 1), fun I x k _ y U N P v 𝒬 w hat his hz block_sign_matrix hpr lie_adjoint_and_bilinear_forms hk hN hQ => ?_⟩
  have h0 := Height.logHeight_nonneg fun o : Option (Fin m) => o.elim 1 y
  have P0 : (0 : ℝ) < P := Nat.cast_pos.2 (by omega)
  rcases h2 ℂ (fun i => y i) I.z P (fun e => hz (Subtype.ext e)) lie_adjoint_and_bilinear_forms with ⟨G, Q, germ_at_zero, hG, e⟩ |
    ⟨n, X, L, _, _, _, T, ξ, ev, N', nm, compose_polynomial_with_arg, adjoint_kernel_and_exponential_coordinate_bounds, mod, eval_homogeneous_division_equivalence⟩
  · right
    have e' : (G : k) = y I.z * MvPolynomial.aeval y Q := by
      apply (algebraMap k ℂ).injective
      rw [map_intCast, map_mul, e]
      congr 1
      exact (MvPolynomial.comp_aeval_apply y (algebraMap k ℂ).toIntAlgHom Q).symm
    have h_main_conjunction : 0 < G.natAbs := Int.natAbs_pos.2 germ_at_zero
    have s1 := sum_log_weighted_monotone 𝒬 h_main_conjunction fun p hp => by
      obtain ⟨pp, wp, rotated_exponential, wz⟩ := hQ.1 p hp
      generalize w p = w at wp rotated_exponential wz
      refine ⟨pp, by_contra fun hn => ?_⟩
      have a1 := valuation_nat_eq_one_when_coprime w wp pp hn
      have a2 : w.valuation (G : k) < 1 := by
        rw [e', map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_right' ((w.valuation_le_one_iff _).2 (aeval_in_subfield w rotated_exponential Q))) wz
      rcases Int.natAbs_eq G with h | h <;> rw [h] at a2 <;> simp only [Int.cast_neg, Int.cast_natCast,
        Valuation.map_neg, a1, lt_self_iff_false] at a2
    have s2 := log_le_pow_bound (a := P ^ C') h_main_conjunction (by rw [Int.abs_eq_natAbs] at hG; exact_mod_cast hG)
    have cancellation_mod_three : ((P ^ C' : ℕ) : ℝ) ≤ (P : ℝ) ^ (C' * (C + 1)) := by
      exact_mod_cast Nat.pow_le_pow_right (by omega) (Nat.le_mul_of_pos_right _ (by omega))
    have := div_nonneg h0 P0.le
    linarith
  have span_of_pair : 2 ≤ X := lie_adjoint_and_bilinear_forms.trans compose_polynomial_with_arg
  have up : ∀ a ≤ C, X ^ a ≤ X ^ C := fun a ha => Nat.pow_le_pow_right (by omega) ha
  have top : (X : ℝ) ^ cn n ≤ (P : ℝ) ^ (C' * (C + 1)) := by
    have : X ^ cn n ≤ P ^ (C' * (C + 1)) := by
      rw [pow_mul]
      exact (Nat.pow_le_pow_right (by omega) ((hC n nm).trans (Nat.le_succ C))).trans (Nat.pow_le_pow_left adjoint_kernel_and_exponential_coordinate_bounds _)
    exact_mod_cast this
  obtain ⟨r1, r2⟩ := hR _ L _ X _ T ξ ev N' I mod span_of_pair (up _ spectrum_map_comp_3)
  rcases derivation_valuation_transfer_from_hypotheses n L I x k y P X (X ^ C) T ξ ev N' U N v 𝒬 w ⟨span_of_pair, mod, eval_homogeneous_division_equivalence, hat, r2 (is_property_preserved_under_ring_hom (algebraMap k ℂ) his compose_polynomial_with_arg)⟩
    (up _ (hC n nm)) hz block_sign_matrix hpr (hk.trans compose_polynomial_with_arg) (hN.trans (Nat.pow_le_pow_right two_pos compose_polynomial_with_arg)) compose_polynomial_with_arg r1 hQ with h | h
  · exact .inl (bound_monotonicity_diophantine_approximation_valuation_3 h top)
  · exact .inr (h.trans (add_le_add (div_le_div_of_nonneg_left h0 P0 (Nat.cast_le.2 compose_polynomial_with_arg)) top))

end almost_complex_lattice_automorphic.H.U
