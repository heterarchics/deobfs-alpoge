module

public import Proofs.sieve_weight_lower_bound_2
import Proofs.normed_cone_structure
import Proofs.kernel_equivariance_local
import Proofs.entropy_dependence_restriction
import Proofs.conditional_expectation

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace spectral_character_approximation.energy_and_field_height_existence_thresholds.discrepancy_bound

open additive_combinatorics_sieve additive_combinatorics_sieve.Field entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem discrepancy_bound_2 (E : main_structure_spectral_character_approximation L) {r q : ℕ} [NeZero q] (σ : ℕ → ℝ) {s : ℝ} (h_sigma_exists : ∀ j, 0 ≤ σ j)
    (hσ : ∀ j, σ j ≤ s) (X : product_finite_type → vec_mod_q E.w.D q) (hX : uniform_random_variable X) :
    norm_from_origin (E.weighted_sum_motive σ r X) ≤ r * s * Real.sqrt (Fintype.card E.w.D * Real.log q) := by
  have hs0 : 0 ≤ s := (h_sigma_exists 0).trans (hσ 0)
  have hF : ∀ j : ℕ, norm_from_origin (kernel_quotient_path_construction E.w.W (E.lift_to_power (j + 1) X)) ≤ Real.sqrt (Fintype.card E.w.D * Real.log q) := by
    intro j
    have h_sum_elim_eq : measurable_wrt (E.lift_to_power (j + 1) X) X := by
      intro ω ω' h
      have e1 : E.lift_to_power (j + 1) X ω = E.lift_to_power (j + 1) (fun _ => X ω) ω := rfl
      have e2 : E.lift_to_power (j + 1) X ω' = E.lift_to_power (j + 1) (fun _ => X ω') ω := rfl
      rw [e1, e2, h]
    have hsq : norm_from_origin (kernel_quotient_path_construction E.w.W (E.lift_to_power (j + 1) X)) ^ 2 ≤ Fintype.card E.w.D * Real.log q := by
      rw [norm_sq_W_eq_H (hX.1.pair_relation_base h_sum_elim_eq)]
      refine (entropy_deterministic_map hX.1 h_sum_elim_eq).trans_eq ?_
      rw [hX.H, Fintype.card_fun, ZMod.card]
      push_cast
      rw [Real.log_pow]
    exact (le_abs_self _).trans (Real.abs_le_sqrt hsq)
  have hw : ∀ j : ℕ, (((σ j - σ (j + 1)).toNNReal : ℝ≥0) : ℝ) ≤ s := by
    intro j
    rw [Real.coe_toNNReal']
    exact max_le (by linarith [hσ j, h_sigma_exists (j + 1)]) hs0
  have height_product_bound_height_invariance_and_dependence : ∀ (l : List ℕ) (u : ℕ → E.w.W.M.F),
      norm_from_origin ((l.map u).foldr (· ⊞₂ ·) 0) ≤ (l.map fun j => norm_from_origin (u j)).sum := by
    intro l u
    induction l with
    | nil => simp [norm_from_origin]
    | cons i l ih =>
      simp only [List.map_cons, List.foldr_cons, List.sum_cons]
      exact (sieve_projection_bounds.norm_subadditive_norm_group_action_properties _ _).trans (add_le_add le_rfl ih)
  have log_height_bound : ∀ j : ℕ, norm_from_origin ((σ j - σ (j + 1)).toNNReal • kernel_quotient_path_construction E.w.W (E.lift_to_power (j + 1) X)) ≤
      s * Real.sqrt (Fintype.card E.w.D * Real.log q) := by
    intro j
    rw [norm_smul_nnreal]
    exact mul_le_mul (hw j) (hF j) dist_nonneg hs0
  unfold main_structure_spectral_character_approximation.weighted_sum_motive span_of_finset_pairwise
  refine (height_product_bound_height_invariance_and_dependence _ _).trans ?_
  rw [Finset.sum_map_toList (s := Finset.range r) (f := fun j => norm_from_origin ((σ j - σ (j + 1)).toNNReal •
    kernel_quotient_path_construction E.w.W (E.lift_to_power (j + 1) X)))]
  refine (Finset.sum_le_sum fun j _ => log_height_bound j).trans_eq ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_assoc]

end spectral_character_approximation.energy_and_field_height_existence_thresholds.discrepancy_bound

end
