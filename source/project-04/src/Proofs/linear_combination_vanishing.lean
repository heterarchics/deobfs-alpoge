import Proofs.vanishing_order_bump_functions

noncomputable section

open Set Filter

namespace bounded_height_framework.height_bound_conjectures_2.Core

private lemma linear_combination_expansion_analytic_approximation_and_vanishing {X : Type} {B : Fin 3 → X → ℝ} {α ψ κ : X → ℝ} {c m : ℝ} (h₀ : B 0 = α)
    (h₁ : B 1 = m • ψ + c • α) (h₂ : B 2 = κ + c • α) (z : Fin 3 → ℝ) :
    ∑ i, z i • B i = (z 0 + c * z 1 + c * z 2) • α + (m * z 1) • ψ + z 2 • κ := by
  rw [Fin.sum_univ_three, h₀, h₁, h₂]
  funext x
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

private lemma sum_single_update_valuation_dimension_and_covering_bounds_3 {X ι : Type} [Fintype ι] [DecidableEq ι] (B : ι → X → ℝ) (z : ι → ℝ) (i : ι)
    (t : ℝ) : ∑ j, (z + Pi.single i t : ι → ℝ) j • B j = ∑ j, z j • B j + t • B i := by
  simp [Pi.single_apply, add_smul, Finset.sum_add_distrib]

theorem core_prop_4_premise_chain_alt_unconditionally_holds : prop_4_premise_chain_alt := by
  intro l e between prop_e_hypothesis_chain_2 n m X _ A U ψ κ θ h_condition_2 ε hε
  have h_homogeneous_2 := h_condition_2.prime_homogeneous_ideal_from_evaluation
  have valid_branch_chart_2 := h_homogeneous_2.1
  have hm : (0 : ℝ) < m := by exact_mod_cast h_condition_2.pos
  have hm0 : (m : ℝ) ≠ 0 := hm.ne'
  obtain ⟨c₁, spec_inclusion_eq_kappa, fl_psi_eq_phi⟩ := h_condition_2.free
  have hfα : U.vertical_independent U.α := (l.weakly_differentiable_of_norm_bounded _ X U valid_branch_chart_2).2.2.2.2.2.2.1
  have h_cong_lift : ∀ φ, U.vertical_independent φ → U.HasGoodLimit φ := fun φ h => Submodule.subset_span h
  have nonvanishing_persists : U.HasGoodLimit ((c₁ : ℝ) • U.α) := by
    have := h_cong_lift _ hfα
    unfold structure_with_polynomial_data.HasGoodLimit at *
    exact Submodule.smul_mem _ _ this
  have has_good_limit_2 : U.HasGoodLimit κ := by
    have h : κ = (κ + (c₁ : ℝ) • U.α) - (c₁ : ℝ) • U.α := by simp
    have h1 := h_cong_lift _ spec_inclusion_eq_kappa
    unfold structure_with_polynomial_data.HasGoodLimit at *
    rw [h]
    exact sub_mem h1 nonvanishing_persists
  have has_good_limit_12 : U.HasGoodLimit ψ := by
    have h : ψ = (m : ℝ)⁻¹ • (((m : ℝ) • ψ + (c₁ : ℝ) • U.α) - (c₁ : ℝ) • U.α) := by
      simp [smul_smul, inv_mul_cancel₀ hm0]
    have h1 := h_cong_lift _ fl_psi_eq_phi
    unfold structure_with_polynomial_data.HasGoodLimit at *
    rw [h]
    exact Submodule.smul_mem _ _ (sub_mem h1 nonvanishing_persists)
  have has_good_limit_10 : ∀ a b c : ℝ, U.HasGoodLimit (a • U.α + b • ψ + c • κ) := by
    intro a b c
    have h1 := h_cong_lift _ hfα
    unfold structure_with_polynomial_data.HasGoodLimit at *
    exact add_mem (add_mem (Submodule.smul_mem _ a h1) (Submodule.smul_mem _ b has_good_limit_12)) (Submodule.smul_mem _ c has_good_limit_2)
  have bilinear_sum_eq : ∀ u : ℤ × ℤ × ℤ,
      U.matrix_patch ((m : ℝ) • ψ) κ u = (u.1 : ℝ) • U.α + ((m : ℝ) * u.2.1) • ψ + (u.2.2 : ℝ) • κ := by
    intro u; funext x; simp only [structure_with_polynomial_data.matrix_patch, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  obtain ⟨B, hB⟩ : ∃ B : Fin 3 → X → ℝ, B = ![U.α, (m : ℝ) • ψ + (c₁ : ℝ) • U.α, κ + (c₁ : ℝ) • U.α] := ⟨_, rfl⟩
  have hB₀ : B 0 = U.α := by simp [hB]
  have hB₁ : B 1 = (m : ℝ) • ψ + (c₁ : ℝ) • U.α := by simp [hB]
  have hB₂ : B 2 = κ + (c₁ : ℝ) • U.α := by simp [hB]
  have admissible_linear_recurrence : ∀ i, U.vertical_independent (B i) := by
    intro i
    fin_cases i
    · simpa [hB₀] using hfα
    · simpa [hB₁] using fl_psi_eq_phi
    · simpa [hB₂] using spec_inclusion_eq_kappa
  have hsum := linear_combination_expansion_analytic_approximation_and_vanishing hB₀ hB₁ hB₂
  have h_has_good_limit_11 : ∀ z : Fin 3 → ℝ, U.HasGoodLimit (∑ i, z i • B i) := fun z => by rw [hsum]; exact has_good_limit_10 _ _ _
  obtain ⟨v, fatou_component⟩ : ∃ v : (Fin 3 → ℝ) → ℝ, v = fun z => U.atom_2 (∑ i, z i • B i) := ⟨_, rfl⟩
  have h_reg_cond : LocallyLipschitz v := fatou_component ▸ (e.volume_monotonicity_lipschitz_2 n X (Fin 3) U B h_homogeneous_2 fun i => h_cong_lift _ (admissible_linear_recurrence i)).1
  have house_nonneg_house_function_and_theta_polynomials : ∀ z, 0 ≤ v z := fun z => by rw [fatou_component]; exact (e.valuation_dim_implication n X U _ h_homogeneous_2 (h_has_good_limit_11 z)).1
  have hhom : ∀ s > (0 : ℝ), ∀ z, v (s • z) = s ^ (n + 1) * v z := by
    intro s hs z
    have h : ∑ i, (s • z) i • B i = s • ∑ i, z i • B i := by
      simp only [Pi.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul]
    simp only [fatou_component, h]
    exact (e.valuation_dim_implication n X U _ h_homogeneous_2 (h_has_good_limit_11 z)).2.1 s hs
  obtain ⟨c, hc⟩ := h_condition_2.exact
  have hderiv : ∀ x, 0 < v x → DifferentiableAt ℝ v x →
      0 ≤ fderiv ℝ v x (![-(c₁ : ℝ), 0, 1] - (2 : ℝ) • ![-(c₁ : ℝ) / (2 * m), 1 / (2 * m), 0]) := by
    intro x hx hdx
    refine e.limit n (c + 1) v x ![-(c₁ : ℝ), 0, 1] ![-(c₁ : ℝ) / (2 * m), 1 / (2 * m), 0] (2 * n + 4)
      h_reg_cond.continuous hx hdx hhom ?_
    intro w ε' hε' hpos
    rw [fatou_component] at hpos
    obtain ⟨V', l', hl', prop_3, h_lub_eq_eval⟩ := e.volume_approx_scaling n X U _ h_homogeneous_2 (h_has_good_limit_11 _) hpos ε' hε'
    obtain ⟨psi_beta, h_mul_self_sqrt⟩ : ∃ psi_beta : ℤ × ℤ × ℤ, psi_beta = (w 0 + c₁ * w 1 + c₁ * w 2, w 1, w 2) := ⟨_, rfl⟩
    obtain ⟨pi_coding, hvc⟩ : ∃ pi_coding : ℤ × ℤ × ℤ, pi_coding = psi_beta + (((c + 1 : ℕ) : ℤ), 0, 0) := ⟨_, rfl⟩
    have e₀ : ∑ i, ((fun i => (w i : ℝ)) - Pi.single 0 ε' : Fin 3 → ℝ) i • B i + ε' • U.α =
        U.matrix_patch ((m : ℝ) • ψ) κ psi_beta := by
      rw [hsum, bilinear_sum_eq]; funext x; simp [h_mul_self_sqrt]; ring
    have embed_torsion : ∑ i, (fun i => (w i : ℝ)) i • B i = U.matrix_patch ((m : ℝ) • ψ) κ psi_beta := by
      rw [hsum, bilinear_sum_eq]; funext x; simp [h_mul_self_sqrt]
    have h_sum_smul_eq : ∑ i, ((fun i => (w i : ℝ)) + Pi.single 0 ((c + 1 : ℕ) : ℝ) : Fin 3 → ℝ) i • B i =
        U.matrix_patch ((m : ℝ) • ψ) κ pi_coding := by
      rw [hsum, bilinear_sum_eq]; funext x; simp [hvc, h_mul_self_sqrt]; ring_nf; simp
    rw [e₀] at prop_3
    have l_prime_pos : (0 : ℝ) < l' := by exact_mod_cast hl'
    have h_has_good_limit_3 : U.HasGoodLimit (U.matrix_patch ((m : ℝ) • ψ) κ psi_beta) := by rw [bilinear_sum_eq]; exact has_good_limit_10 _ _ _
    obtain ⟨V, v_property_7, h_remainder_16⟩ := prop_e_hypothesis_chain_2 n c l' X U V' _ h_homogeneous_2 h_has_good_limit_3 (hc psi_beta) hl' prop_3
    have h_mapped_matrix : U.matrix_patch ((m : ℝ) • ψ) κ psi_beta + ((c : ℝ) + 1) • U.α = U.matrix_patch ((m : ℝ) • ψ) κ pi_coding := by
      rw [bilinear_sum_eq, bilinear_sum_eq]; funext x; simp [hvc, h_mul_self_sqrt]; ring
    rw [h_mapped_matrix] at v_property_7
    obtain ⟨⟨J, left_kernel_of_one_minus_eps⟩, -⟩ := id v_property_7
    have left_kernel_prop := (l.change _ X U V J h_homogeneous_2 left_kernel_of_one_minus_eps).2.2.1
    have hH := (e.h_weight_limit n X V left_kernel_of_one_minus_eps.1).1
    have diophantine_approximation_property_holds_integral_extension_auto : (![-(c₁ : ℝ), 0, 1] ⬝ᵥ fun i => (n + 1 : ℝ) * V.limit_valuation (B i)) / (n + 1) = V.limit_valuation κ := by
      have aeval_homogeneous_scaling_span_integrality_transcendence := (hH U.α (left_kernel_prop _ (h_cong_lift _ hfα))).2.1 c₁
      have bound_add_diophantine_approximation_bounds_7 := (hH κ (left_kernel_prop _ has_good_limit_2)).2.2 _ (left_kernel_prop _ nonvanishing_persists)
      simp only [dotProduct, Fin.sum_univ_three, hB₀, hB₂, bound_add_diophantine_approximation_bounds_7, aeval_homogeneous_scaling_span_integrality_transcendence]
      simp
      field_simp
      ring
    refine ⟨V.max_fiber_cardinality, V'.max_fiber_cardinality / l' ^ (n + 1), (n + 1) * V'.limit_valuation U.α / l' ^ n,
      fun i => (n + 1 : ℝ) * V.limit_valuation (B i), ?_, fun t => ?_, ?_, fun i t => ?_, ?_⟩
    · rw [fatou_component, le_div_iff₀ (by positivity), mul_comm]
      exact h_lub_eq_eval
    · refine (e.scaled_volume_lower_bound n X U V' (U.matrix_patch ((m : ℝ) • ψ) κ psi_beta) U.α l' t h_homogeneous_2 h_has_good_limit_3 hfα l_prime_pos prop_3).trans_eq ?_
      rw [fatou_component]; dsimp only; rw [sum_single_update_valuation_dimension_and_covering_bounds_3, embed_torsion, hB₀]
    · push_cast; exact h_remainder_16
    · have h := e.scaled_volume_lower_bound n X U V (U.matrix_patch ((m : ℝ) • ψ) κ pi_coding) (B i) 1 t h_homogeneous_2 (by rw [bilinear_sum_eq]; exact has_good_limit_10 _ _ _)
        (admissible_linear_recurrence i) one_pos (by rwa [one_smul])
      simp only [one_pow, div_one] at h
      refine h.trans_eq ?_
      rw [fatou_component]; dsimp only; rw [sum_single_update_valuation_dimension_and_covering_bounds_3, h_sum_smul_eq]
    · intro M η hη
      obtain ⟨R, ha, hb', hcc⟩ := between n m M X A U V ψ κ θ pi_coding h_condition_2 v_property_7 η hη
      refine ⟨R, fun k hk => ?_, fun k hk => ?_, fun k hk => ?_⟩
      · rw [diophantine_approximation_property_holds_integral_extension_auto]; exact ha k hk
      · simpa only [hB₀] using hb' k hk
      · refine (hcc k hk).trans_eq ?_
        rw [fatou_component]; dsimp only; congr 2
        rw [hsum, bilinear_sum_eq]
        funext x
        simp [hvc, h_mul_self_sqrt, Matrix.vecHead, Matrix.vecTail]
        field_simp
        ring
  obtain ⟨total_coeff_degree, h_degree_bound_31, -⟩ := e.chord_slope_val_bound n X U h_homogeneous_2
  have h_deriv_single := e.monotone_along_ray_2 (Fin 3) v _ h_reg_cond house_nonneg_house_function_and_theta_polynomials hderiv (Pi.single 0 1)
  have hpos : ∀ t > (0 : ℝ), 0 < U.atom_2 (U.α + t • (κ - ψ)) := by
    intro t ht
    have h := h_deriv_single t ht.le
    have e₁ : v (Pi.single 0 1) = U.atom_2 U.α := by
      rw [fatou_component]; dsimp only; rw [hsum]; congr 1; funext x; simp
    have e₂ : v (Pi.single 0 1 + t • (![-(c₁ : ℝ), 0, 1] - (2 : ℝ) • ![-(c₁ : ℝ) / (2 * m), 1 / (2 * m), 0])) =
        U.atom_2 (U.α + t • (κ - ψ)) := by
      rw [fatou_component]; dsimp only; rw [hsum]; congr 1; funext x; simp; field_simp; ring
    rw [e₁, e₂, h_degree_bound_31] at h
    exact lt_of_lt_of_le (by exact_mod_cast total_coeff_degree) h
  have h_good_limit_10 : U.HasGoodLimit (κ - ψ) := by
    convert has_good_limit_10 0 (-1) 1 using 1
    funext x; simp; ring
  exact e.dual n X U (κ - ψ) h_homogeneous_2 h_good_limit_10 (Or.inl hpos) ε hε

end bounded_height_framework.height_bound_conjectures_2.Core
