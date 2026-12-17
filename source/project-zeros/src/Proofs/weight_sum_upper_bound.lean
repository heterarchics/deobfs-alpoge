module

public import Proofs.approximation_map_existence_3

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.sieve_data_structure_spectral_character_approximation.height_and_inner_product_lower_bounds.weight_sum_upper_bound
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field spectral_character_approximation.sieve_data_structure_spectral_character_approximation

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : additive_combinatorics_sieve.Field.field_galois_approximation.main_construction_data_additive_combinatorics_sieve L} {sc : sieve_parameter_context} {c : ℕ} {B : ℝ}

theorem weight_sum_bound_weight_sum_upper_bound {m : ℕ} {a : bounded_measurable_function L} (ha : chain_and_tails_property w sc c B m a) (hS : sc.ω.S.Nonempty) :
    automorphism_family_weight m a ≤ sc.T ^ 2 / 4 := by
  obtain ⟨-, hmn, g, hR, -, h_main_implication_2⟩ := ha
  obtain ⟨⟨-, ⟨-, exp_nilpotent_intertiner, -⟩⟩, -, -, supported_by_k_3⟩ := hR
  have hβ := g.beta_pos_x
  have hη := g.h_eta_pos_4
  have hT := sc.sc_T_lower_bound
  have valuation_subring_integral : (0 : ℝ) < sc.T := by linarith
  set k_eta_product : ℝ := (g.K : ℝ) * g.η with k_eta_bound_2
  have h_nonneg_product_38 : 0 ≤ k_eta_product := mul_nonneg (Nat.cast_nonneg _) hη.le
  have hle : g.β ≤ g.β * Real.exp k_eta_product := le_mul_of_one_le_right hβ.le (Real.one_le_exp h_nonneg_product_38)
  have key : ∀ τ k, ∫ μ in Set.Ioi (0 : ℝ), (a τ k μ : ℝ) / μ ≤ k_eta_product := by
    intro τ k
    have hg : Integrable ((Set.Ioc g.β (g.β * Real.exp k_eta_product)).indicator fun μ => μ⁻¹)
        (volume.restrict (Set.Ioi 0)) := by
      refine (IntegrableOn.integrable_indicator ?_ measurableSet_Ioc).restrict
      exact ((continuousOn_inv₀.mono fun μ (hμ : μ ∈ Set.Icc g.β (g.β * Real.exp k_eta_product)) =>
        (ne_of_gt (by linarith [hμ.1]))).integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
    calc ∫ μ in Set.Ioi (0 : ℝ), (a τ k μ : ℝ) / μ
        ≤ ∫ μ in Set.Ioi (0 : ℝ), (Set.Ioc g.β (g.β * Real.exp k_eta_product)).indicator (fun μ => μ⁻¹) μ := by
          refine integral_mono_of_nonneg ?_ hg ?_
          · refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun μ hμ => ?_)
            exact div_nonneg (a τ k μ).2 (le_of_lt hμ)
          · refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun μ hμ => ?_)
            by_cases h : a τ k μ = 0
            · simp only [h, NNReal.coe_zero, zero_div]
              exact Set.indicator_nonneg (fun x hx => inv_nonneg.2 (hβ.trans hx.1).le) μ
            · have hmem : ∃ i < g.K, μ ∈ g.pairing_map i := by
                by_contra hno
                simp only [not_exists, not_and] at hno
                exact h ((h_main_implication_2 τ).2.1.2 k μ hno)
              obtain ⟨i, h_dim_extension, hi⟩ := hmem
              have opaque_X_property_from_group_data : μ ∈ Set.Ioc g.β (g.β * Real.exp k_eta_product) := by
                refine ⟨lt_of_le_of_lt ?_ hi.1, hi.2.trans ?_⟩
                · exact le_mul_of_one_le_right hβ.le
                    (Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) hη.le))
                · refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hβ.le
                  have : ((i : ℝ) + 1) ≤ g.K := by exact_mod_cast h_dim_extension
                  exact mul_le_mul_of_nonneg_right this hη.le
              rw [Set.indicator_of_mem opaque_X_property_from_group_data]
              have hμ0 : (0 : ℝ) < μ := hμ
              have imaginary_part_inequality : (a τ k μ : ℝ) ≤ 1 := by exact_mod_cast (h_main_implication_2 τ).2.2 k μ
              dsimp only
              rw [div_eq_mul_inv]
              calc (a τ k μ : ℝ) * μ⁻¹ ≤ 1 * μ⁻¹ := by gcongr
                _ = μ⁻¹ := one_mul _
      _ = k_eta_product := by
          rw [setIntegral_indicator measurableSet_Ioc,
            Set.inter_eq_right.2 (Set.Ioc_subset_Ioi_self.trans (Set.Ioi_subset_Ioi hβ.le)),
            ← intervalIntegral.integral_of_le hle,
            integral_inv_of_pos hβ (mul_pos hβ (Real.exp_pos _)),
            mul_div_cancel_left₀ _ hβ.ne', Real.log_exp]
  have h_log_lower_bound_9 : k_eta_product ≤ Real.log sc.T := by
    calc k_eta_product = Real.log (Real.exp k_eta_product) := (Real.log_exp _).symm
      _ ≤ Real.log sc.T := Real.log_le_log (Real.exp_pos _) exp_nilpotent_intertiner
  have h_log_nonneg_30 : 0 ≤ Real.log sc.T := Real.log_nonneg (by linarith)
  have h_applied_8 : (m : ℝ) ≤ sc.T := by
    obtain ⟨P, hP⟩ := hS
    have h7 : (7 : ℝ) ≤ P := by exact_mod_cast sc.ω.prime_lower_bound_2 P hP
    have h_diag : (P : ℝ) ≤ sc.Y := (sc.scaled_component_has P hP).2
    have h_log_y_eq : 1 ≤ Real.log sc.Y := by
      have he : Real.exp 1 ≤ sc.Y := by linarith [Real.exp_one_lt_d9]
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log sc.Y := Real.log_le_log (Real.exp_pos _) he
    have hmn' : (m : ℝ) ≤ sc.n := by exact_mod_cast hmn
    have quadratic_form_real_part_nonnegativity : (0 : ℝ) ≤ sc.n := Nat.cast_nonneg _
    calc (m : ℝ) ≤ sc.n := hmn'
      _ ≤ sc.n * Real.log sc.Y := le_mul_of_one_le_right quadratic_form_real_part_nonnegativity h_log_y_eq
      _ ≤ sc.T := sc.log_bound_34
  have hcard : Fintype.card (L ≃ₐ[ℚ] L) = Fintype.card w.D := by
    rw [w.card_D_eq_finrank, ← IsGalois.card_aut_eq_finrank, Nat.card_eq_fintype_card]
  have moller_column_decomposition : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.card_D_at_least_one
  have hdc : (Fintype.card w.D : ℝ) ≤ w.supported_by_K_only := w.card_D_le_bound
  have h_size_bound : 64 * (Fintype.card w.D : ℝ) ^ 2 ≤ sc.T := by
    set d : ℝ := (Fintype.card w.D : ℝ) with hd
    have h_x1 : d ^ 10 ≤ sc.T := (pow_le_pow_left₀ (by linarith) hdc 10).trans supported_by_k_3
    rcases Nat.lt_or_ge (Fintype.card w.D) 2 with h2 | h2
    · have : Fintype.card w.D = 1 := by have := w.card_D_at_least_one; omega
      rw [hd, this]
      norm_num
      linarith
    · have h2' : (2 : ℝ) ≤ d := by rw [hd]; exact_mod_cast h2
      have z_sub_x_ne_zero : (256 : ℝ) ≤ d ^ 8 := by
        calc (256 : ℝ) = 2 ^ 8 := by norm_num
          _ ≤ d ^ 8 := pow_le_pow_left₀ (by norm_num) h2' 8
      have : 64 * d ^ 2 ≤ d ^ 10 := by
        have modular_difference_expression_derivative : 0 ≤ d ^ 2 := sq_nonneg d
        calc 64 * d ^ 2 ≤ d ^ 8 * d ^ 2 := by nlinarith
          _ = d ^ 10 := by ring
      linarith
  have four_le_pow_d : 4 * (Fintype.card w.D : ℝ) * Real.log sc.T ≤ sc.T := by
    set d : ℝ := (Fintype.card w.D : ℝ) with hd
    have hs0 : 0 < Real.sqrt sc.T := Real.sqrt_pos.2 valuation_subring_integral
    have nonvanishing_log_representation : Real.log sc.T ≤ 2 * Real.sqrt sc.T := by
      have h1 := Real.log_le_sub_one_of_pos hs0
      rw [Real.log_sqrt valuation_subring_integral.le] at h1
      linarith
    have z_sub_x_ne_zero : 8 * d ≤ Real.sqrt sc.T := by
      have := Real.sqrt_le_sqrt h_size_bound
      rwa [show 64 * d ^ 2 = (8 * d) ^ 2 by ring, Real.sqrt_sq (by linarith)] at this
    have hss : Real.sqrt sc.T * Real.sqrt sc.T = sc.T := Real.mul_self_sqrt valuation_subring_integral.le
    calc 4 * d * Real.log sc.T ≤ 4 * d * (2 * Real.sqrt sc.T) :=
          mul_le_mul_of_nonneg_left nonvanishing_log_representation (by linarith)
      _ = (8 * d) * Real.sqrt sc.T := by ring
      _ ≤ Real.sqrt sc.T * Real.sqrt sc.T := mul_le_mul_of_nonneg_right z_sub_x_ne_zero hs0.le
      _ = sc.T := hss
  have h_gamma_bound_3 : ∀ τ, single_weight_integral_sum m (a τ) ≤ sc.T * Real.log sc.T := by
    intro τ
    unfold single_weight_integral_sum
    calc ∑ k ∈ Finset.range m, ∫ μ in Set.Ioi (0 : ℝ), (a τ k μ : ℝ) / μ
        ≤ ∑ _k ∈ Finset.range m, Real.log sc.T :=
          Finset.sum_le_sum fun k _ => (key τ k).trans h_log_lower_bound_9
      _ = m * Real.log sc.T := by simp
      _ ≤ sc.T * Real.log sc.T := mul_le_mul_of_nonneg_right h_applied_8 h_log_nonneg_30
  unfold automorphism_family_weight
  calc ∑ τ, single_weight_integral_sum m (a τ) ≤ ∑ alg_hom : L ≃ₐ[ℚ] L, sc.T * Real.log sc.T :=
        Finset.sum_le_sum fun τ _ => h_gamma_bound_3 τ
    _ = (Fintype.card w.D : ℝ) * (sc.T * Real.log sc.T) := by
        rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]
    _ ≤ sc.T ^ 2 / 4 := by nlinarith

end spectral_character_approximation.sieve_data_structure_spectral_character_approximation.height_and_inner_product_lower_bounds.weight_sum_upper_bound
