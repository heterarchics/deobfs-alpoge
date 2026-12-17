module

public import Proofs.shear_matrix_equidistribution
public import Proofs.valuation_ordering_property
import Proofs.predicate_height_bounds
import Proofs.crt_and_log_bounds

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.matrix_word_data

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve}

theorem predicate_monotone_in_S {Γ : Type} [Fintype Γ] {y : approximation_data_field_sieve_construction w Γ} {S S' Λ e : ℝ} (h : valuation_ordering_property y S Λ e) (hΛ : 0 ≤ Λ)
    (hS : S ≤ S') : valuation_ordering_property y S' Λ e := by
  intro X X' hX hX' τ h0 h1 hpr
  refine (h X X' hX hX' τ h0 h1 hpr).trans ?_
  unfold sqrt_three_tau_power_plus_tau_h
  gcongr

variable {σ : Type} [Fintype σ] [DecidableEq σ] {q q' : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]

theorem predicate_transfer_with_log_bound {θ : ℝ≥0} (hθ : θ ≤ 1) {y : approximation_data_field_sieve_construction w (∀ α, ZMod (q α))} {S Λ e : ℝ} (h : valuation_ordering_property y S Λ e)
    (hq : ∑ α, Real.log (q α) ≤ S) (hq' : ∑ α, Real.log (q' α) ≤ S) :
    valuation_ordering_property (push_product_fst_snd θ q' y) S (Λ + 20) e := by
  have kernel_nonzero_2 : ∀ (r : σ → ℕ) [∀ α, NeZero (r α)], ∀ α ∈ Finset.univ, ((r α : ℕ) : ℝ) ≠ 0 :=
    fun r _ α _ => Nat.cast_ne_zero.2 (NeZero.ne (r α))
  have hc : Real.log (Fintype.card (∀ α, ZMod (q α))) ≤ S := by
    rw [height_increment_crt.card_pi_zmod_eq_prod, Real.log_prod (kernel_nonzero_2 q)]
    exact hq
  have hc' : Real.log (Fintype.card (∀ α, ZMod (q' α))) ≤ S := by
    rw [height_increment_crt.card_pi_zmod_eq_prod, Real.log_prod (kernel_nonzero_2 q')]
    exact hq'
  have hpre : product_structure_q_qprime θ q' y = perturbed_element_construction θ Prod.snd
      (preimage_2 (fun a : (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α)) => zmod_shift_add a.1 a.2)
        (height_increment_crt.chinese_remainder_crt q') y) := rfl
  have h1 : valuation_ordering_property (product_structure_q_qprime θ q' y) S (Λ + 2 * θ) e := by
    rw [hpre]
    exact map_preserves_property_predicate_height_bounds θ Prod.snd hc' (pullback_predicate_height_bounds _ h)
  have h2 : valuation_ordering_property (single_step 2 Prod.fst Prod.snd (product_structure_q_qprime θ q' y)) S
      (Λ + 2 * θ + 2 * (2 : ℝ≥0) + 2 * (2 : ℝ≥0)) e :=
    translation_preserves_property 2 (map_preserves_property_predicate_height_bounds 2 Prod.snd hc' (map_preserves_property_predicate_height_bounds 2 Prod.fst hc h1))
  refine monotone_predicate_height_bounds_3 (push_preserves_property h2) ?_ le_rfl
  have h_theta_le_bound_2 : (θ : ℝ) ≤ 1 := by exact_mod_cast hθ
  push_cast
  linarith

end spectral_character_approximation.matrix_word_data
