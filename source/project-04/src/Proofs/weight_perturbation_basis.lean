import Proofs.multiplicity_chart_invariance

noncomputable section

open Set Filter

namespace bounded_height_framework.height_bound_conjectures_2.valuation_dimension_and_covering_bounds
open main_multivariable_approximation (complex_vector_main_multivariable_approximation)

private lemma linear_combination_three_basis {X : Type} {B : Fin 3 → X → ℝ} {α ψ κ : X → ℝ} {c : ℝ} (h₀ : B 0 = α) (h₁ : B 1 = ψ)
    (h₂ : B 2 = κ + c • α) (z : Fin 3 → ℝ) :
    ∑ i, z i • B i = (z 0 + c * z 2) • α + z 1 • ψ + z 2 • κ := by
  rw [Fin.sum_univ_three, h₀, h₁, h₂]
  funext x
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

private lemma sum_single_update_valuation_dimension_and_covering_bounds_3 {X ι : Type} [Fintype ι] [DecidableEq ι] (B : ι → X → ℝ) (z : ι → ℝ) (i : ι)
    (t : ℝ) : ∑ j, (z + Pi.single i t : ι → ℝ) j • B j = ∑ j, z j • B j + t • B i := by
  simp [Pi.single_apply, add_smul, Finset.sum_add_distrib]

theorem weight_function_perturbation_positivity : tensor_evaluation_height_bounds := by
  intro l valuation_dim_implication h_weight_limit chord_slope_val_bound scaled_volume_lower_bound volume_approx_scaling monotone_along_ray_2 volume_monotonicity_lipschitz_2 dual base_setup_properties_2 core prop_e_hypothesis_chain_2 limit n
    d X _ U y κ b h_homogeneous_2 hopen h_trans_basis_2 hind hcan ε hε
  have valid_branch_chart_2 := h_homogeneous_2.1
  obtain ⟨c₁, hc₁⟩ := hcan.free
  have hfα : U.vertical_independent U.α := (l.weakly_differentiable_of_norm_bounded _ X U valid_branch_chart_2).2.2.2.2.2.2.1
  have fl_psi_eq_phi : U.vertical_independent (teichmuller_product y) := (base_setup_properties_2 _ _ X U y valid_branch_chart_2 h_trans_basis_2).1
  have h_cong_lift : ∀ φ, U.vertical_independent φ → U.HasGoodLimit φ := fun φ h => Submodule.subset_span h
  have has_good_limit_2 : U.HasGoodLimit κ := by
    have h : κ = (κ + (c₁ : ℝ) • U.α) - (c₁ : ℝ) • U.α := by simp
    unfold structure_with_polynomial_data.HasGoodLimit at *
    rw [h]
    exact sub_mem (h_cong_lift _ hc₁) (Submodule.smul_mem _ _ (h_cong_lift _ hfα))
  have has_good_limit_10 : ∀ a b c : ℝ, U.HasGoodLimit (a • U.α + b • teichmuller_product y + c • κ) := by
    intro a b c
    have h1 := h_cong_lift _ hfα
    have h2 := h_cong_lift _ fl_psi_eq_phi
    unfold structure_with_polynomial_data.HasGoodLimit at *
    exact add_mem (add_mem (Submodule.smul_mem _ a h1) (Submodule.smul_mem _ b h2)) (Submodule.smul_mem _ c has_good_limit_2)
  have hF : ∀ a b c a' b' c' : ℝ, a = a' → b = b' → c = c' →
      a • U.α + b • teichmuller_product y + c • κ = a' • U.α + b' • teichmuller_product y + c' • κ := by
    rintro a b c _ _ _ rfl rfl rfl; rfl
  obtain ⟨B, hB⟩ : ∃ B : Fin 3 → X → ℝ, B = ![U.α, teichmuller_product y, κ + (c₁ : ℝ) • U.α] := ⟨_, rfl⟩
  have hB₀ : B 0 = U.α := by simp [hB]
  have hB₁ : B 1 = teichmuller_product y := by simp [hB]
  have hB₂ : B 2 = κ + (c₁ : ℝ) • U.α := by simp [hB]
  have admissible_linear_recurrence : ∀ i, U.vertical_independent (B i) := by
    intro i
    fin_cases i
    · simpa [hB₀] using hfα
    · simpa [hB₁] using fl_psi_eq_phi
    · simpa [hB₂] using hc₁
  have hsum := linear_combination_three_basis hB₀ hB₁ hB₂
  have h_has_good_limit_11 : ∀ z : Fin 3 → ℝ, U.HasGoodLimit (∑ i, z i • B i) := fun z => by rw [hsum]; exact has_good_limit_10 _ _ _
  obtain ⟨v, fatou_component⟩ : ∃ v : (Fin 3 → ℝ) → ℝ, v = fun z => U.atom_2 (∑ i, z i • B i) := ⟨_, rfl⟩
  have h_reg_cond : LocallyLipschitz v := fatou_component ▸ (volume_monotonicity_lipschitz_2 n X (Fin 3) U B h_homogeneous_2 fun i => h_cong_lift _ (admissible_linear_recurrence i)).1
  have house_nonneg_house_function_and_theta_polynomials : ∀ z, 0 ≤ v z := fun z => by rw [fatou_component]; exact (valuation_dim_implication n X U _ h_homogeneous_2 (h_has_good_limit_11 z)).1
  have hhom : ∀ s > (0 : ℝ), ∀ z, v (s • z) = s ^ (n + 1) * v z := by
    intro s hs z
    have h : ∑ i, (s • z) i • B i = s • ∑ i, z i • B i := by
      simp only [Pi.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul]
    simp only [fatou_component, h]
    exact (valuation_dim_implication n X U _ h_homogeneous_2 (h_has_good_limit_11 z)).2.1 s hs
  have h_condition_2 : one_dim_setup U y κ := by
    unfold one_dim_setup
    exact ⟨h_homogeneous_2, hopen, h_trans_basis_2, ⟨b, hind⟩, hcan⟩
  obtain ⟨c, hc⟩ := prop_e_hypothesis_chain_2 n d X U y κ h_condition_2
  have hderiv : ∀ x, 0 < v x → DifferentiableAt ℝ v x →
      0 ≤ fderiv ℝ v x (![-(c₁ : ℝ), 0, 1] - (2 : ℝ) • ![0, 1 / 2, 0]) := by
    intro x hx hdx
    refine limit n c v x ![-(c₁ : ℝ), 0, 1] ![0, 1 / 2, 0] (2 * n + 4) h_reg_cond.continuous hx hdx hhom ?_
    intro w ε' hε' hpos
    rw [fatou_component] at hpos
    obtain ⟨V', l', hl', prop_3, h_lub_eq_eval⟩ := volume_approx_scaling n X U _ h_homogeneous_2 (h_has_good_limit_11 _) hpos ε' hε'
    obtain ⟨psi_beta, h_mul_self_sqrt⟩ : ∃ psi_beta : ℤ × ℤ × ℤ, psi_beta = (w 0 + c₁ * w 2, w 1, w 2) := ⟨_, rfl⟩
    obtain ⟨pi_coding, hvc⟩ : ∃ pi_coding : ℤ × ℤ × ℤ, pi_coding = psi_beta + ((c : ℤ), 0, 0) := ⟨_, rfl⟩
    have derivation_comb_zero : ∀ u : ℤ × ℤ × ℤ,
        U.weighted_sum_of_generators y κ u = (u.1 : ℝ) • U.α + (u.2.1 : ℝ) • teichmuller_product y + (u.2.2 : ℝ) • κ := fun u => rfl
    have e₀ : ∑ i, ((fun i => (w i : ℝ)) - Pi.single 0 ε' : Fin 3 → ℝ) i • B i + ε' • U.α = U.weighted_sum_of_generators y κ psi_beta := by
      rw [hsum, derivation_comb_zero]; funext x; simp [h_mul_self_sqrt]; ring
    have embed_torsion : ∑ i, (fun i => (w i : ℝ)) i • B i = U.weighted_sum_of_generators y κ psi_beta := by
      rw [hsum, derivation_comb_zero]; funext x; simp [h_mul_self_sqrt]
    have h_sum_smul_eq : ∑ i, ((fun i => (w i : ℝ)) + Pi.single 0 (c : ℝ) : Fin 3 → ℝ) i • B i = U.weighted_sum_of_generators y κ pi_coding := by
      rw [hsum, derivation_comb_zero]
      refine hF _ _ _ _ _ _ ?_ ?_ ?_ <;> simp [hvc, h_mul_self_sqrt]
      ring
    rw [e₀] at prop_3
    have l_prime_pos : (0 : ℝ) < l' := by exact_mod_cast hl'
    obtain ⟨V, v_property_7, h_remainder_16⟩ := hc psi_beta V' l' hl' prop_3
    rw [← hvc] at v_property_7
    obtain ⟨⟨J, left_kernel_of_one_minus_eps⟩, -⟩ := id v_property_7
    have left_kernel_prop := (l.change _ X U V J h_homogeneous_2 left_kernel_of_one_minus_eps).2.2.1
    have hH := (h_weight_limit n X V left_kernel_of_one_minus_eps.1).1
    have nonvanishing_persists : U.HasGoodLimit ((c₁ : ℝ) • U.α) := by
      have := h_cong_lift _ hfα
      unfold structure_with_polynomial_data.HasGoodLimit at *
      exact Submodule.smul_mem _ _ this
    have diophantine_approximation_property_holds_integral_extension_auto : (![-(c₁ : ℝ), 0, 1] ⬝ᵥ fun i => (n + 1 : ℝ) * V.limit_valuation (B i)) / (n + 1) = V.limit_valuation κ := by
      have aeval_homogeneous_scaling_span_integrality_transcendence := (hH U.α (left_kernel_prop _ (h_cong_lift _ hfα))).2.1 c₁
      have bound_add_diophantine_approximation_bounds_7 := (hH κ (left_kernel_prop _ has_good_limit_2)).2.2 _ (left_kernel_prop _ nonvanishing_persists)
      simp only [dotProduct, Fin.sum_univ_three, hB₀, hB₂, bound_add_diophantine_approximation_bounds_7, aeval_homogeneous_scaling_span_integrality_transcendence]
      simp
      field_simp
      ring
    refine ⟨V.max_fiber_cardinality, V'.max_fiber_cardinality / l' ^ (n + 1), (n + 1) * V'.limit_valuation U.α / l' ^ n,
      fun i => (n + 1 : ℝ) * V.limit_valuation (B i), ?_, fun t => ?_, h_remainder_16, fun i t => ?_, ?_⟩
    · rw [fatou_component, le_div_iff₀ (by positivity), mul_comm]
      exact h_lub_eq_eval
    · refine (scaled_volume_lower_bound n X U V' (U.weighted_sum_of_generators y κ psi_beta) U.α l' t h_homogeneous_2 (has_good_limit_10 _ _ _) hfα l_prime_pos prop_3).trans_eq ?_
      rw [fatou_component]; dsimp only; rw [sum_single_update_valuation_dimension_and_covering_bounds_3, embed_torsion, hB₀]
    · have h := scaled_volume_lower_bound n X U V (U.weighted_sum_of_generators y κ pi_coding) (B i) 1 t h_homogeneous_2 (has_good_limit_10 _ _ _) (admissible_linear_recurrence i) one_pos
        (by rwa [one_smul])
      simp only [one_pow, div_one] at h
      refine h.trans_eq ?_
      rw [fatou_component]; dsimp only; rw [sum_single_update_valuation_dimension_and_covering_bounds_3, h_sum_smul_eq]
    · intro M η hη
      obtain ⟨R, ha, hb', hcc⟩ := core n d M X U V y κ pi_coding h_condition_2 v_property_7 η hη
      refine ⟨R, fun m hm => ?_, fun m hm => ?_, fun m hm => ?_⟩
      · rw [diophantine_approximation_property_holds_integral_extension_auto]; exact ha m hm
      · simpa only [hB₀] using hb' m hm
      · refine (hcc m hm).trans_eq ?_
        rw [fatou_component]; dsimp only; congr 2
        rw [hsum, derivation_comb_zero]
        refine Eq.trans (b := ((m : ℝ) * pi_coding.1) • U.α + ((m : ℝ) * pi_coding.2.1 - 1 / 2) • teichmuller_product y +
          (1 + (m : ℝ) * pi_coding.2.2) • κ) ?_ (hF _ _ _ _ _ _ ?_ ?_ ?_)
        · funext x; simp; ring
        all_goals simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        all_goals simp [hvc, h_mul_self_sqrt]
        ring
  obtain ⟨total_coeff_degree, h_degree_bound_31, -⟩ := chord_slope_val_bound n X U h_homogeneous_2
  have h_deriv_single := monotone_along_ray_2 (Fin 3) v _ h_reg_cond house_nonneg_house_function_and_theta_polynomials hderiv (Pi.single 0 1)
  have hpos : ∀ t > (0 : ℝ), 0 < U.atom_2 (U.α + t • (κ - teichmuller_product y)) := by
    intro t ht
    have h := h_deriv_single t ht.le
    have e₁ : v (Pi.single 0 1) = U.atom_2 U.α := by
      rw [fatou_component]; dsimp only; rw [hsum]; congr 1; funext x; simp
    have e₂ : v (Pi.single 0 1 + t • (![-(c₁ : ℝ), 0, 1] - (2 : ℝ) • ![0, 1 / 2, 0])) =
        U.atom_2 (U.α + t • (κ - teichmuller_product y)) := by
      rw [fatou_component]; dsimp only; rw [hsum]; congr 1; funext x; simp; ring
    rw [e₁, e₂, h_degree_bound_31] at h
    exact lt_of_lt_of_le (by exact_mod_cast total_coeff_degree) h
  have h_good_limit_10 : U.HasGoodLimit (κ - teichmuller_product y) := by
    convert has_good_limit_10 0 (-1) 1 using 1
    funext x; simp; ring
  exact dual n X U (κ - teichmuller_product y) h_homogeneous_2 h_good_limit_10 (Or.inl hpos) ε hε

end bounded_height_framework.height_bound_conjectures_2.valuation_dimension_and_covering_bounds
