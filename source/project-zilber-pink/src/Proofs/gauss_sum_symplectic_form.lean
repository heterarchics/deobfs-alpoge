import Proofs.frame_lie_height_bounds

set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra.lie_algebra_height_and_submodule
open Matrix Complex NumberField matrix_quadratic_form_bounds matrix_quadratic_form_bounds.gaussian_sum_period_domain
open theta_series_lie_algebra.height_bounds_and_theta_series_approximation (minimal_height_height_bounds_and_theta_series_approximation polynomial_data_structure scaling_factor_existence definable_x equivariance_condition_height_bounds_and_theta_series_approximation)
open bilinear_form_shift_operator (alternating_bilinear_form_siegel_parabolic_covering evaluate_over_D apply_group_element_at_index structure_morphism_data)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

theorem lower_tail_eq_indicator_icio (τ : triplet_structure g) (x y : fin_g_coproduct g → ℝ) : lower_tail_sup τ x y = structure_morphism_data (-J (Fin g) ℤ) x (gaussian_sum_period_domain.theta_series_sum_theta_series_lie_algebra τ) y := by
  rw [lower_tail_sup, structure_morphism_data, add_comm, alternating_bilinear_form_siegel_parabolic_covering, show (-J (Fin g) ℤ).map (Int.cast : ℤ → ℝ) = torus_fourier_theta_series.over_morphism_component_properties (-J (Fin g) ℤ) from rfl, map_neg, torus_fourier_theta_series.scalar_extension_of_symplectic_form,
    neg_mulVec, dotProduct_neg, bilinear_form_shift_operator.exp_decay_factor, ex, ofReal_div, ofReal_neg, ofReal_ofNat]
  rfl

theorem eq_matrix_block_congruence (M : ℕ) (τ : triplet_structure g) (y : fin_g_coproduct g → ℝ) : box_sum_over_finite_set M τ y = definable_x (-J (Fin g) ℤ) (gaussian_sum_period_domain.theta_series_sum_theta_series_lie_algebra τ) M y := funext fun c => by
  rw [box_sum_over_finite_set, lower_tail_eq_indicator_icio, definable_x]
  congr 1

abbrev embed_single_slice {R : Type} (x : fin_g_coproduct g → R) (b n : Fin r → R) : fin_g_coproduct (g + r) → R := Sum.elim x (Sum.elim b n) ∘ (g_inverse_lipschitz g r).symm

theorem bilinear_form_single_site (x x' : fin_g_coproduct g → ℤ) (b n b' n' : Fin r → ℤ) :
    embed_single_slice x b n ⬝ᵥ J _ ℤ *ᵥ embed_single_slice x' b' n' = x ⬝ᵥ J _ ℤ *ᵥ x' - b ⬝ᵥ n' + n ⬝ᵥ b' := by
  have : ∀ G (x y : fin_g_coproduct G → ℤ), x ⬝ᵥ J _ ℤ *ᵥ y = ∑ i, x (.inr i) * y (.inl i) - ∑ i, x (.inl i) * y (.inr i) := fun G x y => by
    simp [J, dotProduct, mulVec, one_apply, sub_eq_neg_add]
  rw [this, this]
  simp [g_inverse_lipschitz, dotProduct, Fin.sum_univ_add]
  ring

theorem gauss_sum_transformation_with_shift (bound_iterated : germ_valuation_axioms) (N : ℕ) (n : Fin r → ℤ) (T : triplet_structure (g + r)) (hT : T ∈ extended_siegel_domain g r) (j : ℤ) (x : fin_g_coproduct g → ℤ)
    (b : Fin r → ℤ) : (filtration_matroid T fun i => ((embed_single_slice x b (j • -n) i : ℤ) : ℚ) / N) =
      structure_morphism_data (-J (Fin g) ℤ) (apply_group_element_at_index N x) (gaussian_sum_period_domain.theta_series_sum_theta_series_lie_algebra (delta_i T)) (((j : ℝ) / N) • abs_ev T *ᵥ evaluate_over_D n) * (ex ((fun l => (j * n l / N : ℂ)) ⬝ᵥ
        at_5 T *ᵥ (fun l => (j * n l / N : ℂ)) / 2) * ex (1 / (2 * N ^ 2 : ℕ)) ^ (j * n ⬝ᵥ b)) := by
  convert ((bound_iterated g r).1 T hT).1 (fun i => x i / N) (fun i => b i / N) (fun l => j * n l / N) using 2
  · refine funext ((g_inverse_lipschitz g r).surjective.forall.2 ?_)
    rintro (i | i | i) <;> simp [neg_div]
  · rw [lower_tail_eq_indicator_icio, ← mulVec_smul]
    congr 2 <;> ext i <;> simp [apply_group_element_at_index, evaluate_over_D]
    ring
  · rw [← ex_power_rule_gaussian_sum_period_domain, ← torus_fourier_theta_series.exp_addition_formula, dotProduct_add, add_div]
    congr 2
    · simp
    simp only [dotProduct, Finset.mul_sum, Finset.sum_div, Int.cast_sum]
    exact Finset.sum_congr rfl fun _ _ => by push_cast; ring

theorem unimodular_preserves_sum_elim_form {U : matrix_over (g + r) ℤ} (row : ∀ j, U (.inr (Fin.natAdd g j)) = Pi.single (.inr (Fin.natAdd g j)) 1) (x b n) :
    ∃ x' b', U *ᵥ embed_single_slice x b n = embed_single_slice x' b' n :=
  ⟨fun i => (U *ᵥ embed_single_slice x b n) (g_inverse_lipschitz g r (.inl i)), fun i => (U *ᵥ embed_single_slice x b n) (g_inverse_lipschitz g r (.inr (.inl i))),
    funext ((g_inverse_lipschitz g r).surjective.forall.2 (by
      rintro (i | i | i)
      · simp
      · simp
      · exact (congrArg (· ⬝ᵥ _) (row i)).trans ((single_dotProduct _ _ _).trans (by simp [g_inverse_lipschitz]))))⟩

theorem matrix_action_via_sum_elim (U : matrix_over (g + r) ℤ) (a i) : (submatrix_top_left_sum_type U *ᵥ a) i = (U *ᵥ embed_single_slice a 0 0) (g_inverse_lipschitz g r (.inl i)) := by
  rcases i with i | i <;> simp [submatrix_top_left_sum_type, g_inverse_lipschitz, mulVec, dotProduct, Fin.sum_univ_add]

theorem sum_elim_linearity_decomposition (j : ℤ) (n : Fin r → ℤ) (x x' : fin_g_coproduct g → ℤ) (b b') :
    embed_single_slice (j • x' + x) (b + j • b') (j • -n) = embed_single_slice x b 0 + j • embed_single_slice x' b' (-n) :=
  funext ((g_inverse_lipschitz g r).surjective.forall.2 (by rintro (i | i | i) <;> simp [add_comm]))

theorem gauss_sum_modular_transformation_existence (bound_iterated : germ_valuation_axioms) {σ} {T T' : triplet_structure (g + r)} {u} (mk : compatible_isomorphism_structure σ T T' u) {N : ℕ} (triangular_action_conditions : 0 < N) (n : Fin r → ℤ) :
    ∃ c, ∀ j : ℤ, ∃ s, ∀ a, σ (structure_morphism_data (-J (Fin g) ℤ) (apply_group_element_at_index N a) (gaussian_sum_period_domain.theta_series_sum_theta_series_lie_algebra (delta_i T)) (((j : ℝ) / N) • abs_ev T *ᵥ evaluate_over_D n)) =
      s * structure_morphism_data (-J (Fin g) ℤ) (apply_group_element_at_index N (submatrix_top_left_sum_type (u (2 * N ^ 2)) *ᵥ a)) (gaussian_sum_period_domain.theta_series_sum_theta_series_lie_algebra (delta_i T')) (((j : ℝ) / N) • (abs_ev T' *ᵥ evaluate_over_D n + evaluate_over_D c)) := by
  obtain ⟨κ, -, h⟩ := mk.val
  replace h := h N _ (by positivity) dvd_rfl
  obtain ⟨k, -, hk⟩ := mk.mul (2 * N ^ 2) (by positivity)
  obtain ⟨m, hm⟩ := bilinear_form_shift_operator.equiv_mod_iff_map_eq.1 hk
  have row := mk.row (2 * N ^ 2)
  have src := mk.src
  have tgt := mk.tgt
  generalize u (2 * N ^ 2) = U at h hm hk row ⊢
  have e0 := unimodular_preserves_sum_elim_form row
  clear mk hk row
  obtain ⟨c, s, hc⟩ := e0 0 0 (-n)
  have witt_trunc_lift := gauss_sum_transformation_with_shift (g := g) bound_iterated N n
  refine ⟨c, fun j => ⟨?s, fun a => ?_⟩⟩
  swap
  obtain ⟨x, b, ha⟩ := e0 a 0 0
  obtain rfl : submatrix_top_left_sum_type U *ᵥ a = x := funext fun i => (matrix_action_via_sum_elim U a i).trans (by simp [ha])
  have o := bilinear_form_single_site (submatrix_top_left_sum_type U *ᵥ a) c b 0 s (-n)
  rw [← ha, ← hc, ← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, hm, add_mulVec, smul_mulVec,
    smul_mulVec, dotProduct_add, dotProduct_smul, dotProduct_smul, bilinear_form_single_site] at o
  simp only [mulVec_zero, dotProduct_zero, zero_dotProduct, sub_zero, add_zero, smul_zero, zero_add, dotProduct_neg,
    smul_eq_mul] at o
  have l := sum_elim_linearity_decomposition (g := g) j n
  have := h (embed_single_slice (j • 0 + a) (0 + j • 0) (j • -n))
  have z := primitive_root_exp_one_over_n (n := 2 * N ^ 2) (by positivity)
  have e := congrFun (gaussian_shift_composition (E := -J (Fin g) ℤ) (apply_group_element_at_index N (j • c)) (apply_group_element_at_index N (submatrix_top_left_sum_type U *ᵥ a)) (gaussian_sum_period_domain.theta_series_sum_theta_series_lie_algebra (delta_i T')))
    (((j : ℝ) / N) • abs_ev T' *ᵥ evaluate_over_D n)
  rw [structure_morphism_data, ← scaling_additive_bilinear_form_shift_operator, gaussian_sum_period_domain.gauss_sum_quadratic_form_identity, Pi.smul_apply, smul_eq_mul, show submatrix_top_left_sum_type U *ᵥ a ⬝ᵥ (-J (Fin g) ℤ) *ᵥ j • c = j * n ⬝ᵥ b +
    (2 * N ^ 2 : ℕ) * -(j * embed_single_slice a 0 0 ⬝ᵥ m *ᵥ embed_single_slice 0 0 (-n)) by
      rw [neg_mulVec, mulVec_smul, dotProduct_neg, dotProduct_smul, dotProduct_comm n, smul_eq_mul]
      linear_combination j * o, zpow_add₀ (torus_fourier_theta_series.complex_exp_ne_zero_torus_fourier_theta_series _), _root_.zpow_mul _ (_ : ℕ), zpow_natCast, z.pow_eq_one,
    _root_.one_zpow, mul_one] at e
  rw [witt_trunc_lift T src, l, mulVec_add, mulVec_smul, ha, hc, ← l, witt_trunc_lift T' tgt, smul_zero, zero_add, map_mul,
    ← eq_div_iff ((map_ne_zero σ).2 (mul_ne_zero (torus_fourier_theta_series.complex_exp_ne_zero_torus_fourier_theta_series _) (zpow_ne_zero _ (torus_fourier_theta_series.complex_exp_ne_zero_torus_fourier_theta_series _)))), dotProduct_add n b,
    mul_add, zpow_add₀ (torus_fourier_theta_series.complex_exp_ne_zero_torus_fourier_theta_series _), mul_left_comm (ex _), ← mul_assoc (structure_morphism_data _ _ _ _), mul_comm (structure_morphism_data _ _ _ _), ← e,
    mul_right_comm, ← mul_assoc, ← div_mul_eq_mul_div] at this
  rw [this, smul_add, show ((j : ℝ) / N) • evaluate_over_D c = apply_group_element_at_index N (j • c) from funext fun i => by simp [apply_group_element_at_index, evaluate_over_D]; ring]

open IntermediateField in
theorem root_adjoin_finite_extension_bound (k : height_bounds_and_theta_series_approximation.vector_field_and_frame_conditions) [FiniteDimensional ℚ k] {n : ℕ} (h : 0 < n) : ∃ k' : height_bounds_and_theta_series_approximation.vector_field_and_frame_conditions, FiniteDimensional ℚ k' ∧ k ≤ k' ∧
    ex (1 / n) ∈ k' ∧ Module.finrank ℚ k' ≤ n * Module.finrank ℚ k := by
  have z := primitive_root_exp_one_over_n h
  have gamma_in_level3_implies : IsIntegral ℚ _ := (z.isIntegral h).tower_top
  have := adjoin.finiteDimensional gamma_in_level3_implies
  refine ⟨ℚ⟮ex (1 / n)⟯ ⊔ k, inferInstance, le_sup_right, le_sup_left (b := k) (mem_adjoin_simple_self _ _),
    (finrank_sup_le _ _).trans (Nat.mul_le_mul_right _ ?_)⟩
  rw [adjoin.finrank gamma_in_level3_implies, ← Polynomial.cyclotomic_eq_minpoly_rat z h, Polynomial.natDegree_cyclotomic]
  exact Nat.totient_le _

theorem ext_implies_group_action_axioms : ext_implies_lie_algebra_height_and_submodule_3 := by
  intro ⟨f, _, _, weight_div_mul_left, _, b, p_adic_main_theorem⟩ g
  have d := frame_implies_standard_rational_evaluation f
  obtain ⟨M₀, p, h⟩ := and_of_null_sets (f.base_exists_all_c g 1 one_pos) (modular_existence_of_good_triple f.base_exists_all_c f.field_aut_compat f.aut_trans_group_action f.hL2 d g)
  refine ⟨M₀, p, fun M hM matrix_fderiv => ?_⟩
  obtain ⟨⟨-, 𝒯, B⟩, g2⟩ := h (M ^ 2) (by positivity) (matrix_fderiv.pow two_ne_zero)
  obtain ⟨⟨galois_division_valuation, -⟩, g1⟩ := h M hM matrix_fderiv
  obtain ⟨C, opaque_implication_3⟩ := T.opaque_implication_3 f.hL2 d (bilinear_form_shift_operator.factorial_le_f bilinear_form_shift_operator.hypothesis_implication_opaque) g _ _ 𝒯 B (by positivity)
  refine ⟨8 * (M ^ 2) ^ 2 * C, fun τ k hk => ?_⟩
  have := hk.2.1
  obtain ⟨k₀, _, le, hz, d0⟩ := root_adjoin_finite_extension_bound k (n := 8 * (M ^ 2) ^ 2) (by positivity)
  obtain ⟨k₁, h1, d1⟩ := opaque_implication_3 τ k₀ {τ} inferInstance (by exact_mod_cast hz) fun σ hσ => by
    obtain ⟨u, mk, -⟩ := g1 τ k σ hk fun a ha => hσ a (le ha)
    exact ⟨τ, u, 1, mk, Finset.mem_singleton.2 (((f.hL2 g).1 _ _).trans ((congrArg (mobius_transform_matrix_quadratic_form_bounds · τ) bilinear_form_shift_operator.norm_one_integral_extension_automorphism).trans
      ((f.hL2 g).2.2.1 τ).1))⟩
  have := h1.2.1
  refine ⟨k ⊔ k₁, inferInstance, le_sup_left, (IntermediateField.finrank_sup_le _ _).trans ((Nat.mul_le_mul_left _
    (d1.trans (Nat.mul_le_mul_right _ d0))).trans_eq (by simp; ring)), fun r v k' le boolean_component_weight σ hσ N triangular_action_conditions n => ?_⟩
  obtain ⟨u₀, mk₀, u1⟩ := g2 τ k₁ σ h1 fun a ha => hσ a (le (le_sup_right (a := k) ha))
  obtain ⟨m1, e1, e2, -⟩ := (weight_div_mul_left.2.2.1 g r).2.1 τ hk.1 v 0 isSymm_zero
  obtain ⟨T', u, mk, g_inverse_lipschitz, eventually_property_c_at_top, -⟩ := p_adic_main_theorem.1 g r σ _ τ u₀ m1 (e1.symm ▸ mk₀) 1 one_pos
  have H := fun N triangular_action_conditions n => gauss_sum_modular_transformation_existence b.2.1 mk (N := N) triangular_action_conditions n
  simp only [e1, e2, g_inverse_lipschitz, eventually_property_c_at_top] at H
  obtain ⟨solve_linear_system, zmod_two, -⟩ := b.1 g M hM (Dvd.dvd.trans ⟨2, rfl⟩ galois_division_valuation) τ hk.1
  have : ∀ j, ∃ l : fin_g_coproduct g → ℤ, (abs_ev T')ᵀ j = vᵀ j + evaluate_over_D l := fun j => by
    obtain ⟨c, h⟩ := H M hM (Pi.single j 1)
    obtain ⟨s, h⟩ := h M
    have e : ∀ v : theta_series_lie_algebra.is_product_function g r ℝ, v *ᵥ evaluate_over_D (Pi.single j 1) = vᵀ j := fun v => funext fun i => by
      simp [mulVec, dotProduct, evaluate_over_D, Pi.single_apply]
    rw [e, e, Int.cast_natCast, div_self (by positivity), one_smul, one_smul] at h
    replace h : ∀ a, σ (box_sum_over_finite_set M τ (vᵀ j) a) = s * box_sum_over_finite_set M τ ((abs_ev T')ᵀ j + evaluate_over_D c) a := fun a => by
      obtain ⟨m, hm⟩ := bilinear_form_shift_operator.equiv_mod_iff_map_eq.1 u1
      rw [eq_matrix_block_congruence, eq_matrix_block_congruence, definable_x, definable_x, h, gaussian_congruence_mod_N ((d g).2 τ hk.1).1 hM]
      ext i
      rw [hm, add_mulVec, smul_mulVec, one_mulVec, bilinear_form_shift_operator.truncated_composition_in_kernel, bilinear_form_shift_operator.truncated_composition_in_kernel, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Int.cast_add, Int.cast_mul, Int.cast_natCast (2 * M ^ 2), ZMod.natCast_self, zero_mul, add_zero]
    obtain ⟨a, n0⟩ := Function.ne_iff.1 (solve_linear_system (vᵀ j))
    have n1 := (map_ne_zero σ).2 n0
    obtain ⟨l, hl⟩ := zmod_two ((abs_ev T')ᵀ j + evaluate_over_D c) (vᵀ j) ⟨s * box_sum_over_finite_set M τ (vᵀ j) a / σ (box_sum_over_finite_set M τ (vᵀ j) a),
      div_ne_zero (mul_ne_zero (left_ne_zero_of_mul (h a ▸ n1)) n0) n1, funext fun i => by
        have := hσ _ (boolean_component_weight j i a)
        rw [← eq_matrix_block_congruence, map_div₀, h i, div_eq_div_iff n1 n0] at this
        rw [Pi.smul_apply, smul_eq_mul]
        field_simp
        linear_combination -this⟩
    exact ⟨-(c + M • l), funext fun i => by rw [hl]; simp [evaluate_over_D]⟩
  choose l hl using this
  obtain ⟨c, h⟩ := H N triangular_action_conditions n
  refine ⟨_, (of l)ᵀ *ᵥ n + c, ?_, fun a b => by
    simpa only [theta_series_lie_algebra.exp_decay_factor, bilinear_form_shift_operator.exp_decay_factor, ofReal_div, ofReal_ofNat] using (eta2_over_eta3_cubed f.field_descent_valuation_4 f.lie_lattice_transfer d g σ τ u₀ N mk₀ triangular_action_conditions).1.2 a b⟩
  convert h using 7
  ext i
  simp [mulVec, dotProduct, evaluate_over_D, show ∀ j, abs_ev T' i j = v i j + l j i from fun j => congrFun (hl j) i, add_mul,
    Finset.sum_add_distrib, add_assoc]

end theta_series_lie_algebra.lie_algebra_height_and_submodule
