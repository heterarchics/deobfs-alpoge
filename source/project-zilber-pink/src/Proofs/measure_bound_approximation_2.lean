module
public import Proofs.crt_measure_norm_bounds
public import Proofs.convex_sum_rearrangement
public import Proofs.weighted_counting_cone_bound
public import Proofs.equidistribution_sieve_bounds

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant normed_smul_metric_space entropy_decomposition_determinant.probabilistic_independence_bounds additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {w : main_construction_data_additive_combinatorics_sieve L} {sc : sieve_parameter_context} {g : Parameters} {scaled_ker_projection : L ≃ₐ[ℚ] L} {σ : Type} [Fintype σ] [DecidableEq σ]
  {S : σ → CoefficientData g} {hi : σ → ℝ} {q : σ → ℕ} [∀ α, NeZero (q α)] {J : ∀ α, w.field_sieve_data sc scaled_ker_projection (q α) (S α).iterative_join}
  {p : transcendental_witness L} {s : σ → ℝ} {cS : ℕ}

theorem main_measure_bound_field_galois_approximation (ST : auxiliary_structure_for_main_construction w sc g scaled_ker_projection S hi q J p s cS)
    (h_remaining_13 : ∀ α, (S α).morphism_structure (hi α)) (hf : ∀ α i, (S α).f i ≤ sc.n) (hP : ((p.1.P : ℕ) : ℝ) ≤ sc.T)
    (hσ : (Fintype.card σ : ℝ) ≤ sc.T) (hs : ∀ α, s α = 0 ∨ g.β / sc.T ≤ s α ∧ s α ≤ g.β * sc.T)
    {s₀ : ℝ≥0} (hs₀ : ∀ α, s α ≤ s₀) (hspec_applied : (s₀ : ℝ) ≤ g.β * sc.T) {z : ℝ}
    (hq : ∀ α, (Fintype.card w.D : ℝ) * Real.log (q α) ≤ z) (hz : z ≤ sc.T)
    (U : ∀ α, saturation_set → uniform_ball w.D (ST.exponent_bound α)) (hU : proper_analytic_action_data fun ω α => U α ω)
    (Y : ∀ α, saturation_set → uniform_ball w.D (ST.D α * ST.h ^ 2)) (hY : proper_analytic_action_data fun ω α => Y α ω)
    (Z : saturation_set → ∀ α, uniform_ball w.D (q α)) (one_point_weighted_sum_probabilistic_independence_bounds : proper_analytic_action_data Z) :
    p_adic_norm_formula ((w.weighted_operator_sum ST.torsion_character_quotient_representation (fun α => (s α).toNNReal) U ⊞₂ w.weighted_operator_sum ST.is_special_element_def (fun α => (s α).toNNReal) Y) ⊞₂
                        convex_combination_probabilistic_independence_bounds_3 w.W (fun α ω => Z ω α) (fun α => (s α).toNNReal)) ≤
      10 * s₀ * √(Fintype.card σ * z) := by
  obtain ⟨h1, h2⟩ := bound_two_weighted_sums ST h_remaining_13 hf hP hσ hs hs₀ hspec_applied hq hz U hU Y hY
  set s' : σ → ℝ≥0 := fun α => (s α).toNNReal with sum_def_eq
  have hs' : ∀ α, (s' α : ℝ) ≤ s₀ := fun α => by
    exact_mod_cast Real.toNNReal_le_iff_le_coe.2 (hs₀ α)
  have hZ' : proper_analytic_action_data fun ω α => (fun α ω => Z ω α) α ω := one_point_weighted_sum_probabilistic_independence_bounds
  obtain ⟨weak_diff_bound, hI⟩ := indep_pi_iff.mp hZ'
  have hL : ∀ α, Loc (fun ω => Z ω α) := fun α => (weak_diff_bound α).1
  have hK : ∃ a : L, a ≠ 0 ∧ a ≠ 1 := ⟨2, two_ne_zero, by
    intro h
    have h2 : ((2 : ℕ) : L) = ((1 : ℕ) : L) := by exact_mod_cast h
    exact absurd (Nat.cast_injective h2) (by norm_num)⟩
  have exponential_inverse_for_level_two : p_adic_norm_formula (convex_combination_probabilistic_independence_bounds_3 w.W (fun α ω => Z ω α) s') ^ 2 ≤ (s₀ : ℝ) ^ 2 * (Fintype.card σ * z) := by
    rw [← norm_sq_eq_sq_norm, lift_pairing_formula_lift_interpolation_and_zmod_reduction w.W hK hI hL s' s']
    calc ∑ α, (s' α : ℝ) * s' α * H (fun ω => Z ω α) ≤ ∑ _α : σ, (s₀ : ℝ) * s₀ * z := by
          refine Finset.sum_le_sum fun α _ => ?_
          have hH : H (fun ω => Z ω α) = (Fintype.card w.D : ℝ) * Real.log (q α) := by
            rw [(weak_diff_bound α).H, Fintype.card_fun, ZMod.card, Nat.cast_pow, Real.log_pow]
          have h_alg_indep_apply : 0 ≤ H (fun ω => Z ω α) := by
            rw [hH]; exact mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)
          have hss : (s' α : ℝ) * s' α ≤ s₀ * s₀ :=
            mul_le_mul (hs' α) (hs' α) (s' α).2 s₀.2
          exact mul_le_mul hss (hH ▸ hq α) h_alg_indep_apply (mul_nonneg s₀.2 s₀.2)
      _ = (s₀ : ℝ) ^ 2 * (Fintype.card σ * z) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have hm : p_adic_norm_formula (convex_combination_probabilistic_independence_bounds_3 w.W (fun α ω => Z ω α) s') ≤ s₀ * √(Fintype.card σ * z) := by
    calc p_adic_norm_formula (convex_combination_probabilistic_independence_bounds_3 w.W (fun α ω => Z ω α) s')
        = √(p_adic_norm_formula (convex_combination_probabilistic_independence_bounds_3 w.W (fun α ω => Z ω α) s') ^ 2) := (Real.sqrt_sq (norm_nonneg_normed_cone_structure_3 _)).symm
      _ ≤ √((s₀ : ℝ) ^ 2 * (Fintype.card σ * z)) := Real.sqrt_le_sqrt exponential_inverse_for_level_two
      _ = s₀ * √(Fintype.card σ * z) := by
          rw [Real.sqrt_mul (sq_nonneg _)]
          congr 1
          exact Real.sqrt_sq s₀.2
  have h_norm_sq_bound_4 : √(2 * Fintype.card σ * z) ≤ 2 * √(Fintype.card σ * z) := by
    rw [mul_assoc, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have : √(2 : ℝ) ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    exact mul_le_mul_of_nonneg_right this (Real.sqrt_nonneg _)
  have hR : 0 ≤ (s₀ : ℝ) * √(Fintype.card σ * z) := mul_nonneg s₀.2 (Real.sqrt_nonneg _)
  have h_sqrt_ineq : (s₀ : ℝ) * √(2 * Fintype.card σ * z) ≤ 2 * (s₀ * √(Fintype.card σ * z)) := by
    calc (s₀ : ℝ) * √(2 * Fintype.card σ * z) ≤ s₀ * (2 * √(Fintype.card σ * z)) :=
          mul_le_mul_of_nonneg_left h_norm_sq_bound_4 s₀.2
      _ = 2 * (s₀ * √(Fintype.card σ * z)) := by ring
  calc _ ≤ p_adic_norm_formula (w.weighted_operator_sum ST.torsion_character_quotient_representation s' U ⊞₂ w.weighted_operator_sum ST.is_special_element_def s' Y) + p_adic_norm_formula (convex_combination_probabilistic_independence_bounds_3 w.W (fun α ω => Z ω α) s') :=
        entropy_decomposition_determinant.probabilistic_independence_bounds.symmetry_extension.add_subadditive_norm _ _
    _ ≤ (p_adic_norm_formula (w.weighted_operator_sum ST.torsion_character_quotient_representation s' U) + p_adic_norm_formula (w.weighted_operator_sum ST.is_special_element_def s' Y)) + p_adic_norm_formula (convex_combination_probabilistic_independence_bounds_3 w.W (fun α ω => Z ω α) s') := by
        gcongr; exact entropy_decomposition_determinant.probabilistic_independence_bounds.symmetry_extension.add_subadditive_norm _ _
    _ ≤ 10 * s₀ * √(Fintype.card σ * z) := by linarith

end additive_combinatorics_sieve.Field.field_galois_approximation
