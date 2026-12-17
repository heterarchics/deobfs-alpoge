import Proofs.rep_symplectic_bounds
set_option autoImplicit false
noncomputable section
namespace matrix_quadratic_form_bounds.number_theoretic_transfer
open Matrix Complex Filter Topology Metric
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (dimension_type upper_triangle_function sym main_result_3_2 transcendence_flatness_framework extend_action upper_to_real_block gamma_matrix_over_ring conjugate_by_gamma_group_action_analytic_solution approximation_structure_probabilistic_independence_bounds product_formula_admissible fiber_action_on_point good_set_conditions upper_half_plane_abc_analytic_foundation sum_lo_sq_times sub_equiv_mapped_inductive)
open MvPolynomial (eval)
variable {g : ℕ}

theorem sym_commutes_with_projection (j_cusp_form_discriminant_decay : good_uniformization_hypotheses.s_unit_equation_bound) (γ : multiplicative_submultiplicative g) (v : upper_triangle_function g) (ratio_le_sum_cross : v ∈ transcendence_flatness_framework g) : sym (extend_action γ v) = H_det_one γ.1 (sym v) := by
  obtain ⟨hd, -, e, -⟩ := (j_cusp_form_discriminant_decay g).2.2.2 γ v ratio_le_sum_cross
  rw [← Matrix.fromBlocks_toBlocks (gamma_matrix_over_ring ℂ γ), Matrix.fromBlocks_mul_fromRows, Matrix.fromRows_mul] at e
  have e1 := (Matrix.fromRows_inj e).1
  rw [Matrix.mul_one] at e1
  have e2 : H_det_one γ.1 (sym v) = ((gamma_matrix_over_ring ℂ γ).toBlocks₁₁ * sym v + (gamma_matrix_over_ring ℂ γ).toBlocks₁₂) * (den γ.1 (sym v))⁻¹ := rfl
  rw [e2, e1, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hd.isUnit, Matrix.mul_one]

theorem exists_b_such_that_relation_holds (A : real_matrix g ℝ) : ∃ B, bounded_by_m B A :=
  ⟨∑ p : fin_g_coproduct g × fin_g_coproduct g, ‖A p.1 p.2‖, fun i j =>
    Finset.single_le_sum (f := fun p : fin_g_coproduct g × fin_g_coproduct g => ‖A p.1 p.2‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ (i, j))⟩

theorem nonneg_of (τ : valuation_ring_structure g) (hτ : τ ∈ symm_implies g) (x : fin_g_coproduct g → ℝ) : 0 ≤ kigami_limit_function τ x := by
  have hx : x = Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr) := by ext (i | i) <;> rfl
  rw [hx, symm_quadratic_form_decomposition τ hτ.1]
  exact add_nonneg (hτ.2.inv.posSemidef.dotProduct_mulVec_nonneg _) (hτ.2.posSemidef.dotProduct_mulVec_nonneg _)

theorem one_plus_nilpotent_pow {R : Type} [Ring R] (ν : R) (h : ν * ν = 0) (n : ℕ) : (1 + ν) ^ n = 1 + n • ν := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, ih, add_mul, one_mul, mul_add, mul_one, smul_mul_assoc, h, smul_zero, succ_nsmul]; abel

theorem c_maps_full_monomial_to_one : combined_theorem_implication := by
  intro j_cusp_form_discriminant_decay h_main_implication aeval_valuation_one_preserved analytic_equiv_property_implication teichm_ller_lift affine_transform g m β T han hm hm0 hT hper
  obtain ⟨C, spectrum_map_comp_4, hC⟩ := aeval_valuation_one_preserved g
  have hyI : ∀ y : ℝ, 0 < y → (y : ℂ) * I ∈ upper_half_plane_abc_analytic_foundation := fun y hy => by simpa [upper_half_plane_abc_analytic_foundation] using hy
  have height_sum_bound_root_of_unity_height : ∀ u ∈ upper_half_plane_abc_analytic_foundation, ∀ n : ℕ, u + n * m ∈ upper_half_plane_abc_analytic_foundation := fun u hu n => by simpa [upper_half_plane_abc_analytic_foundation] using hu
  have iter : ∀ u ∈ upper_half_plane_abc_analytic_foundation, ∀ n : ℕ, β (u + n * m) = extend_action (T ^ n) (β u) := by
    intro u hu n
    induction n with
    | zero => rw [pow_zero, (j_cusp_form_discriminant_decay g).2.2.1 _ (hm hu)]; simp
    | succ n ih =>
      rw [pow_succ', ((j_cusp_form_discriminant_decay g).2.2.2 _ _ (hm hu)).2.2.2, ← ih, ← hper _ (height_sum_bound_root_of_unity_height u hu n)]
      congr 1
      push_cast
      ring
  have eqv : ∀ y : ℝ, 0 < y → ∀ n : ℕ,
      Eqv ((n * m / y) ^ 2 + 4) (sym (β (y * I))) (sym (extend_action (T ^ n) (β (y * I)))) := by
    intro y hy n
    have h := analytic_equiv_property_implication g β han hm _ (hyI y hy) _ (height_sum_bound_root_of_unity_height _ (hyI y hy) n)
    rw [iter _ (hyI y hy)] at h
    have e : ‖(y : ℂ) * I + n * m - (starRingEnd ℂ) (y * I)‖ ^ 2 / (((y : ℂ) * I + n * m).im * ((y : ℂ) * I).im) =
        (n * m / y) ^ 2 + 4 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp
      field_simp
      ring
    rwa [e] at h
  have grow_function : ∀ y : ℝ, 0 < y → ∀ (n : ℕ) x,
      kigami_limit_function (sym (β (y * I))) (gamma_matrix_over_ring ℝ (T ^ n) *ᵥ x) ≤ ((n * m / y) ^ 2 + 4) * kigami_limit_function (sym (β (y * I))) x := by
    intro y hy n x
    rw [← sym_invariance_under_group_action h_main_implication (T ^ n) _ (hm (hyI y hy)) x]
    exact (eqv y hy n _).2
  have hν : (T.1 - 1) * (T.1 - 1) = 0 := by
    have h1 : sym (β ((1 : ℝ) * I)) ∈ symm_implies g := hm (hyI 1 one_pos)
    obtain ⟨B, hB⟩ := exists_b_such_that_relation_holds (cast_to_complex (sym (β ((1 : ℝ) * I))))
    refine teichm_ller_lift _ T.1 (C * B * (m + 2)) hT fun n i j => ?_
    have := ((hC _ h1).2.2.2 _ h1).1 B ((m + 2) * (n + 1)) (gamma_matrix_over_ring ℝ (T ^ n)) (by positivity) hB hB (fun x =>
      (grow_function 1 one_pos n x).trans (mul_le_mul_of_nonneg_right (by
        have a1 : (0 : ℝ) ≤ n := by positivity
        have a2 : (0 : ℝ) ≤ m := by positivity
        have a3 : (n * m + 2 : ℝ) ≤ (m + 2) * (n + 1) := by nlinarith
        have a_le_t_minus_invR_times_J_with_Q := pow_le_pow_left₀ (by positivity) a3 2
        rw [div_one]
        nlinarith [mul_nonneg a1 a2]) (nonneg_of _ h1 x))) i j
    rw [mul_assoc (C * B), ← SubmonoidClass.coe_pow, ← Int.norm_cast_real]
    exact this
  have house_one_le_one_house_function_and_theta_polynomials : T = 1 → ∃ b, structure_good_function β b ∧ Eqv (4 * m) (sym (β I)) (sym b) := fun h =>
    affine_transform g m β han hm hm0 fun u hu => by rw [hper u hu, h, (j_cusp_form_discriminant_decay g).2.2.1 _ (hm hu)]
  have hrec : grid_or_option_type β → T = 1 := by
    rintro ⟨B, hB⟩
    obtain ⟨n, hn⟩ := exists_nat_gt (max (C * B * 4) 0)
    have quadratic_form_real_part_nonnegativity : (0 : ℝ) < n := lt_of_le_of_lt (le_max_right _ _) hn
    obtain ⟨y, ⟨γ, hγ⟩, hy⟩ := (hB.and_eventually (eventually_ge_atTop ((n : ℝ) * m))).exists
    have hy0 : 0 < y := lt_of_lt_of_le (by positivity) hy
    have ratio_le_sum_cross := hm (hyI y hy0)
    have hv' : sym (extend_action γ (β (y * I))) ∈ symm_implies g := ((j_cusp_form_discriminant_decay g).2.2.2 γ _ ratio_le_sum_cross).2.1
    have h_gamma_nilpotent : (gamma_matrix_over_ring ℝ T - 1) * (gamma_matrix_over_ring ℝ T - 1) = 0 := by
      have := congrArg (Int.castRingHom ℝ).mapMatrix hν
      rw [map_mul, map_sub, map_one, map_zero] at this
      exact this
    have hp : gamma_matrix_over_ring ℝ (T ^ n) = 1 + n • (gamma_matrix_over_ring ℝ T - 1) := by
      rw [← one_plus_nilpotent_pow _ h_gamma_nilpotent, add_sub_cancel]
      exact map_pow (Int.castRingHom ℝ).mapMatrix T.1 n
    have h1 : ∀ x, kigami_limit_function (sym (β (y * I))) ((gamma_matrix_over_ring ℝ T - 1) *ᵥ x) ≤ (4 / n) ^ 2 * kigami_limit_function (sym (β (y * I))) x := by
      intro x
      have a1 := grow_function y hy0 n x
      have a2 := nonneg_of _ ratio_le_sum_cross x
      have a3 : ((n * m / y) ^ 2 + 4 : ℝ) ≤ 5 := by
        have := pow_le_one₀ (n := 2) (by positivity) ((div_le_one hy0).2 hy)
        linarith
      have a_le_t_minus_invR_times_J_with_Q := nonneg_of _ ratio_le_sum_cross ((2 : ℝ) • x + (n : ℝ) • ((gamma_matrix_over_ring ℝ T - 1) *ᵥ x))
      rw [hp, ← Nat.cast_smul_eq_nsmul ℝ, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec] at a1
      generalize (gamma_matrix_over_ring ℝ T - 1) *ᵥ x = z at a1 a_le_t_minus_invR_times_J_with_Q ⊢
      have iterated_double_bound_ackermann_five := a1.trans (mul_le_mul_of_nonneg_right a3 a2)
      rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      simp only [kigami_limit_function, Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
        dotProduct_smul, smul_eq_mul] at a2 a_le_t_minus_invR_times_J_with_Q iterated_double_bound_ackermann_five ⊢
      nlinarith
    have hi : gamma_matrix_over_ring ℝ γ * gamma_matrix_over_ring ℝ γ⁻¹ = 1 := by rw [← rep_mul_is_mul, mul_inv_cancel, rep_one_is_one]
    have e : gamma_matrix_over_ring ℝ (γ * T * γ⁻¹) - 1 = gamma_matrix_over_ring ℝ γ * ((gamma_matrix_over_ring ℝ T - 1) * gamma_matrix_over_ring ℝ γ⁻¹) := by
      rw [rep_mul_is_mul, rep_mul_is_mul, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, hi, Matrix.mul_assoc]
    have h2 := ((hC _ hv').2.2.2 _ hv').1 B (4 / n) (gamma_matrix_over_ring ℝ (γ * T * γ⁻¹) - 1) (by positivity) hγ hγ fun x => by
      rw [e, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, sym_invariance_under_group_action h_main_implication γ _ ratio_le_sum_cross]
      refine (h1 _).trans (le_of_eq ?_)
      rw [← sym_invariance_under_group_action h_main_implication γ _ ratio_le_sum_cross, Matrix.mulVec_mulVec, hi, Matrix.one_mulVec]
    have h3 : C * B * (4 / n) < 1 := by
      rw [← mul_div_assoc, div_lt_one quadratic_form_real_part_nonnegativity]
      exact lt_of_le_of_lt (le_max_left _ _) hn
    have h4 : γ * T * γ⁻¹ = 1 := by
      refine Subtype.ext (sub_eq_zero.1 (Matrix.ext fun i j => ?_))
      have a1 := lt_of_le_of_lt (h2 i j) h3
      have a2 : (gamma_matrix_over_ring ℝ (γ * T * γ⁻¹) - 1) i j = ((((γ * T * γ⁻¹).1 - (1 : multiplicative_submultiplicative g).1) i j : ℤ) : ℝ) := by
        rw [← rep_one_is_one, Matrix.sub_apply, Matrix.sub_apply, Int.cast_sub]
        rfl
      rw [a2, Real.norm_eq_abs, ← Int.cast_abs] at a1
      exact Int.abs_lt_one_iff.1 (by exact_mod_cast a1)
    simpa using h4
  refine ⟨hν, ?_, fun h => (house_one_le_one_house_function_and_theta_polynomials h).imp fun _ h => h.1, hrec, ?_, fun b hb => ?_⟩
  · have h1 := SymplecticGroup.mem_iff'.1 T.2
    have h2 : T.1 * (1 - (T.1 - 1)) = 1 := by
      have : T.1 * (1 - (T.1 - 1)) = 1 - (T.1 - 1) * (T.1 - 1) := by noncomm_ring
      rw [this, hν, sub_zero]
    have h3 : T.1ᵀ * J (Fin g) ℤ = J (Fin g) ℤ * (1 - (T.1 - 1)) := by
      conv_rhs => rw [← h1, Matrix.mul_assoc, h2, Matrix.mul_one]
    unfold subring_second_projection_condition
    rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.sub_mul, h3]
    noncomm_ring
  · have := eqv 1 one_pos 1
    rw [pow_one, sym_commutes_with_projection j_cusp_form_discriminant_decay _ _ (hm (hyI 1 one_pos))] at this
    simpa using this
  · obtain ⟨B, hB⟩ := exists_b_such_that_relation_holds (upper_to_real_block b)
    have h1 : ∀ᶠ y : ℝ in atTop, ∀ i j, ‖upper_to_real_block (β (y * I)) i j‖ ≤ B + 1 := by
      refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
      have := (((h_main_implication g).2.1 i j b hb.1).continuousAt.tendsto.comp hb.2).norm
      exact this.eventually_le_const (lt_of_le_of_lt (hB i j) (lt_add_one B))
    obtain ⟨b', hb', hE⟩ := house_one_le_one_house_function_and_theta_polynomials (hrec ⟨B + 1, ((h1.and (eventually_gt_atTop 0)).mono fun y hy =>
      ⟨1, by rw [(j_cusp_form_discriminant_decay g).2.2.1 _ (hm (hyI y hy.2))]; exact hy.1⟩).frequently⟩)
    rwa [tendsto_nhds_unique hb.2 hb'.2]

end matrix_quadratic_form_bounds.number_theoretic_transfer
