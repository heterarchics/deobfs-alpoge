module

public import Proofs.lipschitz_sieve_bounds
public import Proofs.cone_construction_error_bound
public import Proofs.upper_triangular_shear
import Proofs.cone_update_independence
import Proofs.prime_integral_sieve
import Proofs.weighted_prime_exception
import Proofs.cone_module_rational_approx

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open scoped NNReal
namespace additive_combinatorics_sieve.tower_evaluation_and_smoothed_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space matrix_step_filtration_foundations

variable (w : main_construction_data_additive_combinatorics_sieve) {ω : prime_weight_structure} {n : ℕ} {T poly_bounded_at lo hi h_lo_nonneg τ tau_val ε e₁ R B : ℝ} {σ₀ σ₁ : Type} [Fintype σ₀]
  [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] (j : σ₁) (b : Option (σ₀ ⊕ σ₁) → ℕ → ℝ → ℝ≥0) {k : ℕ}
  (V : Option (σ₀ ⊕ σ₁) → saturation_set → ℤ) (c : Fin k → ℤ) (D : matrix_step_filtration_foundations.matrix_step_function_data_structure w.A.M k)

private theorem sqrt_sum_bound_tower_evaluation_and_smoothed_bounds {n : ℕ} {σ : Type} [Fintype σ] {b : σ → ℕ → ℝ → ℝ≥0} {poly_bounded_at T h_lo_nonneg : ℝ}
    (b_le_approximation : ∀ α m μ, (b α m μ : ℝ) ≤ poly_bounded_at)
    (hsupp : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < h_lo_nonneg) (hcard : (Fintype.card σ : ℝ) ≤ T)
    (log_bound_imp : 1 < h_lo_nonneg → n * Real.log h_lo_nonneg ≤ T) (hT : 0 ≤ T) (h_approx_nonneg : 0 ≤ poly_bounded_at) :
    0 ≤ sum_additive_combinatorics_sieve_2 n b ∧ √(sum_additive_combinatorics_sieve_2 n b) ≤ poly_bounded_at * T := by
  classical
  have log_height_bound_2 : ∀ α m, 0 ≤ ∫ μ in Set.Ioi (0 : ℝ), (b α m μ : ℝ) * b α m μ / μ := by
    intro α m
    refine MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun μ hμ => ?_
    exact div_nonneg (mul_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)) (le_of_lt hμ)
  have hnn : 0 ≤ sum_additive_combinatorics_sieve_2 n b := by
    unfold sum_additive_combinatorics_sieve_2 weighted_integral_sum_additive_combinatorics_sieve
    exact Finset.sum_nonneg fun α _ => Finset.sum_nonneg fun m _ => log_height_bound_2 α m
  refine ⟨hnn, ?_⟩
  have h_busemann_retraction_2 : 0 ≤ poly_bounded_at * T := mul_nonneg h_approx_nonneg hT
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
    have hgi : MeasureTheory.Integrable (fun μ : ℝ => poly_bounded_at ^ 2 * (Set.Ioo 1 h_lo_nonneg).indicator (fun x => x⁻¹) μ)
        (MeasureTheory.volume.restrict (Set.Ioi 0)) :=
      (((MeasureTheory.integrable_indicator_iff measurableSet_Ioo).2 intro_var).restrict).const_mul _
    have z_val_g_eq_ite : ∫ μ in Set.Ioi (0 : ℝ), poly_bounded_at ^ 2 * (Set.Ioo 1 h_lo_nonneg).indicator (fun x => x⁻¹) μ =
        poly_bounded_at ^ 2 * Real.log h_lo_nonneg := by
      rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_indicator measurableSet_Ioo,
        MeasureTheory.Measure.restrict_restrict measurableSet_Ioo,
        Set.inter_eq_left.2 (show Set.Ioo (1 : ℝ) h_lo_nonneg ⊆ Set.Ioi 0 from fun x hx => lt_trans one_pos hx.1),
        ← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hlo.le,
        integral_inv_of_pos one_pos (lt_trans one_pos hlo), div_one]
    have hint : ∀ α m, ∫ μ in Set.Ioi (0 : ℝ), (b α m μ : ℝ) * b α m μ / μ ≤ poly_bounded_at ^ 2 * Real.log h_lo_nonneg := by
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
          have hsq : (b α m μ : ℝ) * b α m μ ≤ poly_bounded_at ^ 2 := by nlinarith
          rw [div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_right hsq hinv
        · have corollary_Q : b α m μ = 0 := by
            by_contra h
            exact hm (hsupp α m μ h)
          simp [Set.indicator, hm, corollary_Q]
    have scaled_bound_lower : 0 ≤ (n : ℝ) * Real.log h_lo_nonneg := mul_nonneg (Nat.cast_nonneg _) hL
    calc sum_additive_combinatorics_sieve_2 n b ≤ ∑ _α : σ, ∑ _m ∈ Finset.range n, poly_bounded_at ^ 2 * Real.log h_lo_nonneg := by
          unfold sum_additive_combinatorics_sieve_2 weighted_integral_sum_additive_combinatorics_sieve
          exact Finset.sum_le_sum fun α _ => Finset.sum_le_sum fun m _ => hint α m
      _ = (Fintype.card σ : ℝ) * (poly_bounded_at ^ 2 * ((n : ℝ) * Real.log h_lo_nonneg)) := by
          simp only [Finset.sum_const, Finset.card_range, Finset.card_univ, nsmul_eq_mul]
          ring
      _ ≤ T * (poly_bounded_at ^ 2 * T) :=
          mul_le_mul hcard (mul_le_mul_of_nonneg_left (log_bound_imp hlo) (sq_nonneg _))
            (mul_nonneg (sq_nonneg _) scaled_bound_lower) hT
      _ = (poly_bounded_at * T) ^ 2 := by ring

theorem main_approximation_bound_tower_evaluation_and_smoothed_bounds (hT : 100 ≤ T) (hn : ∀ P ∈ ω.S, n * Real.log P ≤ T)
    (hcard : (Fintype.card (Option (σ₀ ⊕ σ₁)) : ℝ) ≤ T) (hb : ∀ α, decreasing_truncated_sequence_prop n (b α))
    (homogeneous_approx_bound : 100 ≤ poly_bounded_at) (b_le_approximation : ∀ α m μ, (b α m μ : ℝ) ≤ poly_bounded_at) (he₁ : e₁ ≤ poly_bounded_at)
    (approx_bound : poly_bounded_at ^ 2 * T ^ 2 + 1 ≤ R) (hsupp : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < h_lo_nonneg)
    (prime_lower_bound : ∀ P ∈ ω.S, h_lo_nonneg ≤ (P : ℝ))
    (hint : ∀ m μ, b (some (.inr j)) m μ ≤ b none m μ ∧ b none (m + 1) μ ≤ b (some (.inr j)) m μ) (hk : 3 ≤ k)
    (sieve_nonzero_cond : ∀ m μ, (b none m μ : ℝ) - b (some (.inr j)) m μ ≠ 0 → (lo ≤ μ ∧ μ ≤ hi) ∧
      2 * μ / k ≤ (b none m μ : ℝ) - b (some (.inr j)) m μ ∧ (b none m μ : ℝ) - b (some (.inr j)) m μ ≤ μ)
    (hlo : 0 < lo) (hlh : lo ≤ hi) (hhi : hi ≤ poly_bounded_at) (hV : ∀ α, Loc (V α))
    (evasion_condition : ∀ P ∈ ω.S, ∃ E : Option (σ₀ ⊕ σ₁) → saturation_set → ZMod ((P : ℕ) ^ n), valid_modular_assignment τ E V)
    (hτ : 0 ≤ τ) (tau_le_bound : τ ≤ tau_val) (h_bound_11 : 8 * Fintype.card (Option (σ₀ ⊕ σ₁)) * tau_val ≤ 1 / 2)
    (hc : Function.Injective c) (nonvanishing_log_representation : ∀ v, Real.log (1 + |(c v : ℝ)|) ≤ T ^ 2)
    (injective_mod_p : ω.weight_exception_sum_bound ε fun P => Function.Injective fun v => (c v : ZMod P))
    (hg : ∀ v, D.g v = foldr_update (c v)) (hR : ∀ v, (D.R v : ℝ) ≤ R) (hfin : ∀ v, w.A.finite_step_range_condition (D.z v))
    (hD : ∀ v, w.d.D (D.z v) ≤ B)
    (almost_every : ∀ v, ω.weight_exception_sum_bound ε fun P => ∀ E : Option (σ₀ ⊕ σ₁) → saturation_set → ZMod ((P : ℕ) ^ n), valid_modular_assignment τ E V →
      dist (w.A.field_map P (D.z v)) (w.cone_module_from_family P n b (update_add_multiple_additive_combinatorics_sieve E none (some (.inr j)) (c v : ZMod ((P : ℕ) ^ n)))) ≤ e₁)
    (hε : (k + 2) * ε ≤ 1 / 2) (hΛ : ((k + 2) * (R + B + T + 100)) ^ 80 ≤ ω.Λ) :
    0 ≤ sum_additive_combinatorics_sieve_2 n b ∧ √(sum_additive_combinatorics_sieve_2 n b) ≤ poly_bounded_at * T ∧ (∀ v, p_adic_norm_formula (D.z v) ≤ √(sum_additive_combinatorics_sieve_2 n b) + e₁) := by
  obtain ⟨P₀, h_prime_weight_2, -⟩ := prime_weight_structure.weight_exception_sum_bound.exists ω
    (prime_weight_structure.zero_of_all ω (Q := fun _ => True) fun _ _ => trivial) (by norm_num)
  have hnb := sqrt_sum_bound_tower_evaluation_and_smoothed_bounds b_le_approximation hsupp hcard (fun h1 => le_trans
    (mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith only [h1]) (prime_lower_bound P₀ h_prime_weight_2)) (Nat.cast_nonneg n))
    (hn P₀ h_prime_weight_2)) (by linarith only [hT]) (by linarith only [homogeneous_approx_bound])
  refine ⟨hnb.1, hnb.2, ?_⟩
  intro v
  have epsilon_minus_one_mem : ε + ε < 1 := by
    rcases le_or_gt ε 0 with h0 | h0
    · linarith only [h0]
    · have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
      have h5 : 5 * ε ≤ (k + 2) * ε := mul_le_mul_of_nonneg_right (by linarith only [hk']) h0.le
      linarith only [h5, hε]
  obtain ⟨P, h_weighted_homog_sum, h_prime_weight, h_prime_3⟩ := prime_weight_structure.weight_exception_sum_bound.exists ω (prime_weight_structure.weight_exception_sum_bound.tower_le_prod ω (almost_every v) injective_mod_p) epsilon_minus_one_mem
  obtain ⟨E, hE⟩ := evasion_condition P h_weighted_homog_sum
  have hd := h_prime_weight E hE
  have hr : p_adic_norm_formula (w.A.field_map P (D.z v)) = p_adic_norm_formula (D.z v) := matroid_structure_entropy_decomposition_determinant_3.map_preserves_lattice_configuration_box_element_4 P _
  set L := w.cone_module_from_family P n b (update_add_multiple_additive_combinatorics_sieve E none (some (.inr j)) (c v : ZMod ((P : ℕ) ^ n))) with hL
  have struct_factor_bound_def : p_adic_norm_formula L ≤ √(sum_additive_combinatorics_sieve_2 n b) := by
    by_cases h7 : 7 ≤ (P : ℕ)
    · classical
      have h_log_factorial_bound : Fact (P : ℕ).Prime := ⟨P.2⟩
      set N : Finset (OnePoint (ZMod (P : ℕ))) :=
        Finset.univ.image fun u : Fin k => ((c u : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) with card_def_2
      have h_n_ne_zero_2 : N.card = k := by
        rw [card_def_2, Finset.card_image_of_injective _ (fun x y h => h_prime_3 (OnePoint.coe_injective h)),
          Finset.card_univ, Fintype.card_fin]
      have infty_not_in_good_set : OnePoint.infty ∉ N := by
        simp [card_def_2]
      have h_support_exists : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < (P : ℕ) := fun α m μ h =>
        ⟨(hsupp α m μ h).1, lt_of_lt_of_le (hsupp α m μ h).2 (prime_lower_bound P h_weighted_homog_sum)⟩
      have hwb := main_theorem_with_constraints (w.sys P h7) j b N w.implies_cohomological_bound_hypotheses_3 (by linarith only [hT]) (hn P h_weighted_homog_sum) hcard hb b_le_approximation h_support_exists hint infty_not_in_good_set
        (by rw [h_n_ne_zero_2]; exact hk) (by rw [h_n_ne_zero_2]; exact sieve_nonzero_cond) hlo hlh hhi E hE.1
      have h2 := hwb.2.1 (c v)
      rw [(eq_under_support_additive_combinatorics_sieve_2 w.implies_cohomological_bound_hypotheses_3 b hb h_support_exists).1] at h2
      have h_comap_eq : L = (w.core P).core_morphism_map (cone_construction_additive_combinatorics_sieve (w.sys P h7) n b E none (some (.inr j)) (c v)) := by
        rw [hL, main_construction_data_additive_combinatorics_sieve.unfold_core w P h7]
        rfl
      rw [h_comap_eq, ((w.core P).embedding_preserves_gram_and_norm _ 0).2, ← h2, Real.sqrt_sq (norm_nonneg_normed_cone_structure_3 _)]
    · have h0 : L = 0 := by
        rw [hL]
        unfold main_construction_data_additive_combinatorics_sieve.cone_module_from_family
        exact finset_sum_eq_zero_of_all_zero fun α _ => by simp [main_construction_data_additive_combinatorics_sieve.span_membership_set, h7]
      rw [h0]
      have : p_adic_norm_formula (0 : (w.A.res P).M.F) = 0 := dist_self _
      rw [this]
      exact Real.sqrt_nonneg _
  calc p_adic_norm_formula (D.z v) = p_adic_norm_formula (w.A.field_map P (D.z v)) := hr.symm
    _ ≤ dist (w.A.field_map P (D.z v)) L + p_adic_norm_formula L := dist_triangle _ _ _
    _ ≤ e₁ + √(sum_additive_combinatorics_sieve_2 n b) := add_le_add hd struct_factor_bound_def
    _ = √(sum_additive_combinatorics_sieve_2 n b) + e₁ := add_comm _ _

end additive_combinatorics_sieve.tower_evaluation_and_smoothed_bounds
