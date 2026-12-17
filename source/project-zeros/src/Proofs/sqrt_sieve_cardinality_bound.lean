module
public import Proofs.weighted_sum_sieve_data
import Proofs.cone_construction_bound
import Proofs.projection_contraction_props
import Proofs.integral_support_sieve
import Proofs.weighted_prime_exception_bound
import Proofs.cone_module_rational_approx

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space matrix_step_filtration_foundations additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
  {w : main_construction_data_additive_combinatorics_sieve L} {ω : prime_weight_structure} {n : ℕ} {T homogeneous_approximation h_lo_nonneg τ tau_val ε e₁ R B : ℝ} {σ₀ σ₁ : Type} [Fintype σ₀]
  [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] {j : σ₁} {approximation_step_frobenius_approximation_convergence : L ≃ₐ[ℚ] L}
  {b : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {k : ℕ} {V : Option (σ₀ ⊕ σ₁) → product_finite_type → 𝓞 L}
  {cN : Fin k → ℤ} {D : matrix_step_filtration_foundations.matrix_step_function_data_structure w.W.M k}

private theorem sqrt_bound {n : ℕ} {σ : Type} [Fintype σ] {b : σ → ℕ → ℝ → ℝ≥0} {homogeneous_approximation T h_lo_nonneg : ℝ}
    (b_le_approximation : ∀ α m μ, (b α m μ : ℝ) ≤ homogeneous_approximation)
    (hsupp : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < h_lo_nonneg) (hcard : (Fintype.card σ : ℝ) ≤ T)
    (log_bound_imp : 1 < h_lo_nonneg → n * Real.log h_lo_nonneg ≤ T) (hT : 0 ≤ T) (h_approx_nonneg : 0 ≤ homogeneous_approximation) :
    0 ≤ sum_additive_combinatorics_sieve_2 n b ∧ √(sum_additive_combinatorics_sieve_2 n b) ≤ homogeneous_approximation * T := by
  classical
  have log_height_bound : ∀ α m, 0 ≤ ∫ μ in Set.Ioi (0 : ℝ), (b α m μ : ℝ) * b α m μ / μ := by
    intro α m
    refine MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun μ hμ => ?_
    exact div_nonneg (mul_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)) (le_of_lt hμ)
  have hnn : 0 ≤ sum_additive_combinatorics_sieve_2 n b := by
    unfold sum_additive_combinatorics_sieve_2 weighted_integral_sum_additive_combinatorics_sieve
    exact Finset.sum_nonneg fun α _ => Finset.sum_nonneg fun m _ => log_height_bound α m
  refine ⟨hnn, ?_⟩
  have h_busemann_retraction_2 : 0 ≤ homogeneous_approximation * T := mul_nonneg h_approx_nonneg hT
  rw [← Real.sqrt_sq h_busemann_retraction_2]
  apply Real.sqrt_le_sqrt
  rcases le_or_gt h_lo_nonneg 1 with hlo | hlo
  · have hz : ∀ α m μ, b α m μ = 0 := by
      intro α m μ
      by_contra h
      have := hsupp α m μ h
      linarith [this.1, this.2]
    have h0 : sum_additive_combinatorics_sieve_2 n b = 0 := by
      unfold sum_additive_combinatorics_sieve_2 weighted_integral_sum_additive_combinatorics_sieve
      simp [hz]
    rw [h0]
    positivity
  · have hL : 0 ≤ Real.log h_lo_nonneg := Real.log_nonneg hlo.le
    have intro_var : MeasureTheory.IntegrableOn (fun x : ℝ => x⁻¹) (Set.Ioo 1 h_lo_nonneg) := by
      have hc : ContinuousOn (fun x : ℝ => x⁻¹) (Set.Icc 1 h_lo_nonneg) :=
        continuousOn_inv₀.mono fun x hx => ne_of_gt (lt_of_lt_of_le one_pos hx.1)
      exact (hc.integrableOn_compact isCompact_Icc).mono_set Set.Ioo_subset_Icc_self
    have hgi : MeasureTheory.Integrable (fun μ : ℝ => homogeneous_approximation ^ 2 * (Set.Ioo 1 h_lo_nonneg).indicator (fun x => x⁻¹) μ)
        (MeasureTheory.volume.restrict (Set.Ioi 0)) :=
      (((MeasureTheory.integrable_indicator_iff measurableSet_Ioo).2 intro_var).restrict).const_mul _
    have z_val_g_eq_ite : ∫ μ in Set.Ioi (0 : ℝ), homogeneous_approximation ^ 2 * (Set.Ioo 1 h_lo_nonneg).indicator (fun x => x⁻¹) μ =
        homogeneous_approximation ^ 2 * Real.log h_lo_nonneg := by
      rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_indicator measurableSet_Ioo,
        MeasureTheory.Measure.restrict_restrict measurableSet_Ioo,
        Set.inter_eq_left.2 (show Set.Ioo (1 : ℝ) h_lo_nonneg ⊆ Set.Ioi 0 from fun x hx => lt_trans one_pos hx.1),
        ← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hlo.le,
        integral_inv_of_pos one_pos (lt_trans one_pos hlo), div_one]
    have hint : ∀ α m, ∫ μ in Set.Ioi (0 : ℝ), (b α m μ : ℝ) * b α m μ / μ ≤ homogeneous_approximation ^ 2 * Real.log h_lo_nonneg := by
      intro α m
      rw [← z_val_g_eq_ite]
      refine MeasureTheory.integral_mono_of_nonneg ?_ hgi ?_
      · exact MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioi fun μ hμ =>
          div_nonneg (mul_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)) (le_of_lt hμ)
      · refine MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioi fun μ hμ => ?_
        by_cases hm : μ ∈ Set.Ioo 1 h_lo_nonneg
        · simp only [Set.indicator, hm, ite_true]
          have h0 : (0 : ℝ) ≤ b α m μ := NNReal.coe_nonneg _
          have h1 := b_le_approximation α m μ
          have hinv : 0 ≤ μ⁻¹ := inv_nonneg.2 (le_of_lt hμ)
          have hsq : (b α m μ : ℝ) * b α m μ ≤ homogeneous_approximation ^ 2 := by nlinarith
          rw [div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_right hsq hinv
        · have corollary_Q : b α m μ = 0 := by
            by_contra h
            exact hm (hsupp α m μ h)
          simp [Set.indicator, hm, corollary_Q]
    have scaled_bound_lower : 0 ≤ (n : ℝ) * Real.log h_lo_nonneg := mul_nonneg (Nat.cast_nonneg _) hL
    calc sum_additive_combinatorics_sieve_2 n b ≤ ∑ _α : σ, ∑ _m ∈ Finset.range n, homogeneous_approximation ^ 2 * Real.log h_lo_nonneg := by
          unfold sum_additive_combinatorics_sieve_2 weighted_integral_sum_additive_combinatorics_sieve
          exact Finset.sum_le_sum fun α _ => Finset.sum_le_sum fun m _ => hint α m
      _ = (Fintype.card σ : ℝ) * (homogeneous_approximation ^ 2 * ((n : ℝ) * Real.log h_lo_nonneg)) := by
          simp only [Finset.sum_const, Finset.card_range, Finset.card_univ, nsmul_eq_mul]
          ring
      _ ≤ T * (homogeneous_approximation ^ 2 * T) :=
          mul_le_mul hcard (mul_le_mul_of_nonneg_left (log_bound_imp hlo) (sq_nonneg _))
            (mul_nonneg (sq_nonneg _) scaled_bound_lower) hT
      _ = (homogeneous_approximation * T) ^ 2 := by ring


private theorem cardinality_option_sigma_bound (hI : sieve_data_structure_field_galois_approximation w ω n T homogeneous_approximation h_lo_nonneg τ tau_val ε e₁ R B j approximation_step_frobenius_approximation_convergence b k V cN D) :
    (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) : ℝ) ≤ T := by
  have hG : Fintype.card (L ≃ₐ[ℚ] L) = Fintype.card w.D := by
    rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank, Module.finrank_eq_card_basis w.b]
  have h := hI.hcard
  rw [Fintype.card_prod, hG]
  push_cast
  linarith only [h]

theorem sqrt_bound_and_approximation (hI : sieve_data_structure_field_galois_approximation w ω n T homogeneous_approximation h_lo_nonneg τ tau_val ε e₁ R B j approximation_step_frobenius_approximation_convergence b k V cN D) :
    0 ≤ sum_additive_combinatorics_sieve_2 n b ∧ √(sum_additive_combinatorics_sieve_2 n b) ≤ homogeneous_approximation * T ∧ ∀ v, norm_from_origin (D.z v) ≤ √(sum_additive_combinatorics_sieve_2 n b) + e₁ := by
  classical
  have hT := hI.hT
  have h_bound_property := cardinality_option_sigma_bound hI
  obtain ⟨P₀, h_prime_weight_2, -⟩ := prime_weight_structure.weight_exception_sum_bound.exists ω
    (prime_weight_structure.zero_of_all ω (Q := fun _ => True) fun _ _ => trivial) (by norm_num)
  have hnb := sqrt_bound hI.b_le_approximation hI.hsupp h_bound_property (fun h1 => le_trans
    (mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith only [h1]) (hI.prime_lower_bound P₀ h_prime_weight_2)) (Nat.cast_nonneg n))
    (hI.hn P₀ h_prime_weight_2)) (by linarith only [hT]) (by linarith only [hI.homogeneous_approx_bound])
  refine ⟨hnb.1, hnb.2, ?_⟩
  intro v
  have epsilon_minus_one_mem : ε + ε < 1 := by
    rcases le_or_gt ε 0 with h0 | h0
    · linarith only [h0]
    · have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hI.hk
      have h5 : 5 * ε ≤ (k + 2) * ε := mul_le_mul_of_nonneg_right (by linarith only [hk']) h0.le
      linarith only [h5, hI.hε]
  obtain ⟨P, h_weighted_homog_sum, h_prime_weight, h_prime_3⟩ := prime_weight_structure.weight_exception_sum_bound.exists ω (prime_weight_structure.weight_exception_sum_bound.and_complexity ω (hI.almost_every v) hI.injective_mod_p) epsilon_minus_one_mem
  obtain ⟨E, hE⟩ := hI.evasion_condition P h_weighted_homog_sum
  have hd := h_prime_weight E hE
  have mult_submult_prop : P ∈ w.multiplicative_submultiplicative := hI.hω h_weighted_homog_sum
  have hr : norm_from_origin (w.residual_map P (D.z v)) = norm_from_origin (D.z v) := (w.projection_preserves_norm_and_component mult_submult_prop (D.z v)).2
  set X := w.omega_is_good.cone_module_from_family P n b (update_add_multiple_additive_combinatorics_sieve E (none, approximation_step_frobenius_approximation_convergence) (some (.inr j), approximation_step_frobenius_approximation_convergence) (cN v : ZMod ((P : ℕ) ^ n))) with hX
  have h_n_plus_one_x_lt_one : norm_from_origin X ≤ √(sum_additive_combinatorics_sieve_2 n b) := by
    by_cases h7 : 7 ≤ (P : ℕ)
    · have h_log_factorial_bound : Fact (P : ℕ).Prime := ⟨P.2⟩
      set N : Finset (OnePoint (ZMod (P : ℕ))) :=
        Finset.univ.image fun u : Fin k => ((cN u : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) with card_def_x
      have h_n_ne_zero : N.card = k := by
        rw [card_def_x, Finset.card_image_of_injective _ (fun x y h => h_prime_3 (OnePoint.coe_injective h)),
          Finset.card_univ, Fintype.card_fin]
      have infty_not_in_good_set : OnePoint.infty ∉ N := by
        simp [card_def_x]
      have h_support_exists : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < (P : ℕ) := fun α m μ h =>
        ⟨(hI.hsupp α m μ h).1, lt_of_lt_of_le (hI.hsupp α m μ h).2 (hI.prime_lower_bound P h_weighted_homog_sum)⟩
      have hij : ((none, approximation_step_frobenius_approximation_convergence) : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) ≠ (some (.inr j), approximation_step_frobenius_approximation_convergence) := by simp
      have hwb := main_construction_bound_field_valuation_galois (w.sys P h7) b N w.rational_linear_map_integrality (by linarith only [hT]) (hI.hn P h_weighted_homog_sum) hij h_bound_property
        hI.hb hI.b_le_approximation h_support_exists hI.hint infty_not_in_good_set (by rw [h_n_ne_zero]; exact hI.hk) (by rw [h_n_ne_zero]; exact hI.sieve_nonzero_cond)
        (by linarith only [hI.homogeneous_approx_bound]) E (by convert hE.1)
      have h2 := hwb.2.1 (cN v)
      rw [(eq_under_support_additive_combinatorics_sieve_2 w.rational_linear_map_integrality b hI.hb h_support_exists).1] at h2
      have h_mul_div_assoc : X = (w.core P).core_morphism_map (cone_construction_additive_combinatorics_sieve (w.sys P h7) n b E (none, approximation_step_frobenius_approximation_convergence) (some (.inr j), approximation_step_frobenius_approximation_convergence) (cN v)) := by
        rw [hX, main_construction_data_additive_combinatorics_sieve.unfold_core w.omega_is_good P h7]
        rfl
      rw [h_mul_div_assoc]
      refine le_of_eq (((w.core P).embedding_preserves_gram_and_norm _ 0).2.trans ?_)
      rw [← h2, Real.sqrt_sq (norm_nonneg_normed_cone_structure_3 _)]
    · have h0 : X = 0 := by
        rw [hX]
        unfold additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve.cone_module_from_family
        exact finset_sum_eq_zero_of_all_zero fun α _ => by simp [additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve.parallel_set, h7]
      rw [h0]
      exact (show norm_from_origin _ = (0 : ℝ) from dist_self _).le.trans (Real.sqrt_nonneg _)
  calc norm_from_origin (D.z v) = norm_from_origin (w.residual_map P (D.z v)) := hr.symm
    _ ≤ dist (w.residual_map P (D.z v)) X + norm_from_origin X := dist_triangle _ _ _
    _ ≤ e₁ + √(sum_additive_combinatorics_sieve_2 n b) := add_le_add hd h_n_plus_one_x_lt_one
    _ = √(sum_additive_combinatorics_sieve_2 n b) + e₁ := add_comm _ _

end additive_combinatorics_sieve.Field.field_galois_approximation
