module
public import Proofs.smooth_sieve_weight
public import Proofs.field_sieve_main_hypothesis
public import Proofs.field_galois_approximation_transfer

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section

namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve.Field

namespace smooth_weight_sieve

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem pred_congruence_of_index {w : main_construction_data_additive_combinatorics_sieve L} {ω : prime_weight_structure} {S : ℝ} {n : ℕ} {σ : Type} [Fintype σ]
    [DecidableEq σ] {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {β : L ≃ₐ[ℚ] L} {q q' : σ → ℕ}
    [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] {B e : ℝ} (hq : q = q') (h : w.compatibility_condition_extension_data_boundedness ω S n a β q B e) :
    w.compatibility_condition_extension_data_boundedness ω S n a β q' B e := by
  subst hq
  exact h

theorem pred_reindexing_equiv {w : main_construction_data_additive_combinatorics_sieve L} {ω : prime_weight_structure} {S : ℝ} {n A : ℕ} {σ : Type} [Fintype σ]
    [DecidableEq σ] (sign_eq_eval : σ ≃ Fin A × Fin A) {s : Nat.Primes → Fin A × Fin A → ℕ → ℝ → ℝ≥0}
    (hst : bounded_coefficient_condition_additive_combinatorics_sieve ω S n s) {β : L ≃ₐ[ℚ] L} {q : σ → ℕ} [∀ x, NeZero (q x)] {B e : ℝ}
    (h : w.compatibility_condition_extension_data_boundedness ω S n s β (fun p => q (sign_eq_eval.symm p)) B e) :
    w.compatibility_condition_extension_data_boundedness ω S n (fun P x => s P (sign_eq_eval x)) β q B e := by
  intro X hX
  have hX' : proper_analytic_action_data (fun o (p : Fin A × Fin A) => X (sign_eq_eval.symm p) o) :=
    additive_combinatorics_sieve.smooth_weight_sieve.uniform_random_variable_preserved_under_equiv hX (Equiv.piCongrLeft' (fun x => uniform_ball w.D (q x)) sign_eq_eval)
  have h2 := (h (fun p => X (sign_eq_eval.symm p)) hX').indep_family_reindex hst sign_eq_eval.symm
  have hV : ((fun p o => inv_apply_2 (w.ext_galois_basis β) (X (sign_eq_eval.symm p) o)) ∘ sign_eq_eval.symm.symm) =
      fun x o => inv_apply_2 (w.ext_galois_basis β) (X x o) := by
    funext x
    have key : ∀ y, y = x → (fun o => inv_apply_2 (w.ext_galois_basis β) (X y o)) = fun o => inv_apply_2 (w.ext_galois_basis β) (X x o) := by
      rintro y rfl; rfl
    exact key _ (sign_eq_eval.symm_apply_apply x)
  have ha : (fun P => s P ∘ sign_eq_eval.symm.symm) = fun P x => s P (sign_eq_eval x) := by
    funext P x
    simp
  rw [hV, ha] at h2
  exact h2

theorem log_scale_bounds {w : main_construction_data_additive_combinatorics_sieve L} {κ : ℕ} {ω : prime_weight_structure} {g : Parameters} {Lp m h k Y : ℕ} {ℓ S G wd : ℝ}
    (hR : w.main_hypothesis_bundle_field_sieve_construction κ ω g Lp m h k Y ℓ S G wd) :
    0 ≤ additive_combinatorics_sieve.smooth_weight_sieve.twist_action g Lp m (m * wd) ∧
      additive_combinatorics_sieve.smooth_weight_sieve.twist_action g Lp m (m * wd) ≤ additive_combinatorics_sieve.smooth_weight_sieve.twist_action g Lp m ((m : ℝ) ^ 2 * wd) ∧
      g.beta_times_exponential Lp / 2 * Real.exp (((additive_combinatorics_sieve.smooth_weight_sieve.twist_action g Lp m ((m : ℝ) ^ 2 * wd) : ℝ) +
        ceil_eta_over_h (1 / 20) ((m : ℝ) ^ 40)⁻¹) * ((m : ℝ) ^ 40)⁻¹) ≤ 4 * ((m : ℝ) ^ 2 * wd) := by
  exact additive_combinatorics_sieve.smooth_weight_sieve.log_scale_bounds hR.1

end smooth_weight_sieve

end additive_combinatorics_sieve.Field.field_galois_approximation
