import Mathlib
import Proofs.weierstrass_approximation

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace elliptic_torsion_conjecture.weierstrass_period_bounds.Z

open MvPowerSeries elliptic_torsion_conjecture.weierstrass_period_bounds elliptic_torsion_conjecture.weierstrass_period_bounds.weight_ideal_weierstrass_approximation

theorem main_theorem_8 : cardinality_degree_inequality := by
  intro hinj l Λ D T' c σ J m u Γ p1 L hT' hm hσ hu hli h_gamma_transpose hdist hp1 h2 hL hI
  have hw1 : ∀ j : Fin m, 1 ≤ wt σ T' j := fun j => by
    rw [wt]
    split_ifs <;> omega
  have exp_inv_level_two : m ≤ 4 := by
    rw [hm]
    exact (Finset.card_le_univ J).trans (by simp)
  have alg_indep_c : ∀ γ ∈ Γ, ∀ b ∈ L, epsilon_lift Λ u (p1 + γ) b ∈ tensor_rank (wt σ T') T' := by
    intro γ hγ b hb μ hμ
    have hf := (hI γ hγ).1 (epsilon_lift Λ u (p1 + γ) b) (Ideal.subset_span ⟨b, hb, rfl⟩)
    exact coeff_eq_zero_of_lt_weightedOrder _ (lt_of_lt_of_le (by exact_mod_cast hμ) hf)
  have h_hom_bound : ∀ γ ∈ Γ, ∀ i ∈ J,
      epsilon_lift Λ u (p1 + γ) (x_var_high i ^ 2 - Polynomial.aeval (a2_2 i) (Λ.A_factorial_bound i)) = 0 :=
    fun γ hγ i hi => weierstrass_p_equation_power_series Λ u _ i (half_not_in_lattice _ _ (h2 γ hγ i hi))
  have hbase := simultaneous_power_series_approximation Λ hinj J u hu hli Γ p1 h_gamma_transpose hdist h2 (4 * c)
  obtain ⟨K0, hK0⟩ : ∃ K0, K0 = 2 * (4 * c) + 3 * (4 * c) * Γ.card := ⟨_, rfl⟩
  rw [← hK0] at hbase
  have h_bounded : ∀ s : ℕ, ∀ t : (Fin 4 → ℂ) → MvPowerSeries (Fin m) ℂ,
      lift_preserves_property_probabilistic_independence_bounds Λ u p1 Γ J (K0 + 36 * D * s) (wt σ T') (s * T') t := by
    classical
    intro s
    induction s with
    | zero =>
      intro t
      exact ⟨0, Submodule.zero_mem _, fun γ _ μ hμ => absurd hμ (by simp)⟩
    | succ s ih =>
      have hermitian_power_series : ∀ (r : (Fin 4 → ℂ) → MvPowerSeries (Fin m) ℂ) (b : hermitian_complex_structure), b ∈ L →
          lift_preserves_property_probabilistic_independence_bounds Λ u p1 Γ J (K0 + 36 * D * (s + 1)) (wt σ T') ((s + 1) * T')
            (fun γ => r γ * epsilon_lift Λ u (p1 + γ) b) := by
        intro r b hb
        obtain ⟨q, hq, hqr⟩ := ih r
        refine ⟨q * b, ?_, fun γ hγ => ?_⟩
        · have := filtered_submodule_mul_weight_ideal_weierstrass_approximation J _ _ q b hq (bounded_degree_in_filtration J (12 * D) b (hL b hb).1 (hL b hb).2)
          rwa [show K0 + 36 * D * s + 3 * (12 * D) = K0 + 36 * D * (s + 1) by ring] at this
        · rw [map_mul, ← sub_mul]
          have := weight_ideal_mul_le (wt σ T') (s * T') T' (Ideal.mul_mem_mul (hqr γ hγ) (alg_indep_c γ hγ b hb))
          rwa [show s * T' + T' = (s + 1) * T' by ring] at this
      have h_span_membership_2 : ∀ h_gamma_nonneg ∈ Γ, ∀ y ∈ Ideal.span (taylor_series_from_vectors Λ u (p1 + h_gamma_nonneg) '' L),
          lift_preserves_property_probabilistic_independence_bounds Λ u p1 Γ J (K0 + 36 * D * (s + 1)) (wt σ T') ((s + 1) * T') (Pi.single h_gamma_nonneg y) := by
        intro h_gamma_nonneg _ y hy
        obtain ⟨n, f, g, hfg⟩ := Submodule.mem_span_set'.mp hy
        have hg : ∀ i, ∃ b ∈ L, epsilon_lift Λ u (p1 + h_gamma_nonneg) b = ↑(g i) := fun i => (g i).2
        choose sign_form h_growth_4 h_place_height using hg
        have hsplit : Pi.single h_gamma_nonneg y =
            ∑ i, fun γ => (Pi.single h_gamma_nonneg (f i) : (Fin 4 → ℂ) → MvPowerSeries (Fin m) ℂ) γ *
              epsilon_lift Λ u (p1 + γ) (sign_form i) := by
          funext γ
          rw [← hfg, Finset.sum_apply]
          by_cases hγ : γ = h_gamma_nonneg
          · subst hγ
            simp [h_place_height, smul_eq_mul]
          · simp [hγ]
        rw [hsplit]
        exact approximation_property_finite_sum Λ u p1 Γ J _ (wt σ T') _ Finset.univ _ fun i _ => hermitian_power_series _ (sign_form i) (h_growth_4 i)
      intro t
      obtain ⟨q0, zero_character_bounded_denominator, h_q0_2⟩ := hbase t
      have h_frobenius_defect_eq : ∀ γ, ∃ y z, γ ∈ Γ → (y ∈ Ideal.span (taylor_series_from_vectors Λ u (p1 + γ) '' L) ∧
          z ∈ nonconstant_ideal m ^ ((s + 1) * T') ∧ t γ - epsilon_lift Λ u (p1 + γ) q0 = y + z) := by
        intro γ
        by_cases hγ : γ ∈ Γ
        · obtain ⟨y, hy, z, hz, hyz⟩ :=
            Submodule.mem_sup.mp ((hI γ hγ).2 ((s + 1) * T') (h_q0_2 γ hγ))
          exact ⟨y, z, fun _ => ⟨hy, hz, hyz.symm⟩⟩
        · exact ⟨0, 0, fun h => absurd h hγ⟩
      choose Y Z map_eq_target using h_frobenius_defect_eq
      have g1 : lift_preserves_property_probabilistic_independence_bounds Λ u p1 Γ J (K0 + 36 * D * (s + 1)) (wt σ T') ((s + 1) * T')
          (fun γ => epsilon_lift Λ u (p1 + γ) q0) :=
        ⟨q0, filtered_submodule_monotone_weight_ideal_weierstrass_approximation J (by omega) zero_character_bounded_denominator, fun γ _ => by rw [sub_self]; exact Submodule.zero_mem _⟩
      have g2 : lift_preserves_property_probabilistic_independence_bounds Λ u p1 Γ J (K0 + 36 * D * (s + 1)) (wt σ T') ((s + 1) * T')
          (∑ h_gamma_nonneg ∈ Γ, Pi.single h_gamma_nonneg (Y h_gamma_nonneg)) :=
        approximation_property_finite_sum Λ u p1 Γ J _ (wt σ T') _ Γ _ fun h_gamma_nonneg h_diag_bound_2 => h_span_membership_2 h_gamma_nonneg h_diag_bound_2 (Y h_gamma_nonneg) (map_eq_target h_gamma_nonneg h_diag_bound_2).1
      have eta2_over_eta3_cubed : lift_preserves_property_probabilistic_independence_bounds Λ u p1 Γ J (K0 + 36 * D * (s + 1)) (wt σ T') ((s + 1) * T') Z :=
        ⟨0, Submodule.zero_mem _, fun γ hγ => by
          rw [map_zero, sub_zero]
          exact maximal_ideal_pow_le_weight_ideal (wt σ T') hw1 _ (map_eq_target γ hγ).2.1⟩
      refine root_system_agreement Λ u p1 Γ J _ (wt σ T') _ t _ (approximation_property_additive Λ u p1 Γ J _ (wt σ T') _ _ _
        (approximation_property_additive Λ u p1 Γ J _ (wt σ T') _ _ _ g1 g2) eta2_over_eta3_cubed) fun γ hγ => ?_
      have hsum : (∑ h_gamma_nonneg ∈ Γ, Pi.single h_gamma_nonneg (Y h_gamma_nonneg)) γ = Y γ := by
        rw [Finset.sum_apply, Finset.sum_eq_single γ]
        · simp
        · intro b _ hb
          simp [Ne.symm hb]
        · intro h
          exact absurd hγ h
      simp only [Pi.add_apply]
      rw [hsum]
      have := (map_eq_target γ hγ).2.2
      linear_combination this
  have h_aux_8 : ∀ k, 1 ≤ k → Γ.card * T' ^ σ * k ^ m ≤ (144 * D * k + (K0 + 1)) ^ m := by
    intro k hk
    have h_factorization_13 : Fintype.card ↥Γ * Fintype.card ((j : Fin m) → Fin (scaled_bound_weight_ideal_weierstrass_approximation σ T' k j)) ≤
        (K0 + 36 * D * (4 * k) + 1) ^ J.card := by
      refine B_bound Λ J (K0 + 36 * D * (4 * k)) (4 * k * T') (fun x : ↥Γ => epsilon_lift Λ u (p1 + ↑x))
        ?_ ?_ (finsupp_of_bounded_function_weight_ideal_weierstrass_approximation (scaled_bound_weight_ideal_weierstrass_approximation σ T' k)) (bounded_finsupp_conversion_injective _) (wt σ T') ?_ ?_
      · intro x c q
        exact power_series_map_smul Λ u _ c q
      · intro x i hi
        exact h_hom_bound x.1 x.2 i hi
      · exact finsupp_weight_bound_weight_ideal_weierstrass_approximation σ T' k exp_inv_level_two hk hT'
      · intro t
        classical
        obtain ⟨q, hq, hqt⟩ := h_bounded (4 * k)
          (fun γ => if h : γ ∈ Γ then t ⟨γ, h⟩ else 0)
        refine ⟨q, hq, fun x => ?_⟩
        simpa [dif_pos x.2] using hqt x.1 x.2
    rw [Fintype.card_coe, card_bounded_functions σ T' k hσ, ← hm,
      show K0 + 36 * D * (4 * k) + 1 = 144 * D * k + (K0 + 1) by ring] at h_factorization_13
    calc Γ.card * T' ^ σ * k ^ m = Γ.card * (k ^ m * T' ^ σ) := by ring
      _ ≤ _ := h_factorization_13
  exact asymptotic_bound_to_exact _ (144 * D) (K0 + 1) m (by omega) h_aux_8
