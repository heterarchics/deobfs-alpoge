module

public import Proofs.complete_lattice_valuation_rank
import Proofs.lipschitz_evaluation_bounds

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space
namespace matrix_step_filtration_foundations
variable {K : Type} [Field K] [Infinite K] {Λ : chain_threshold_structure K} {M : finite_strict_complete_distance.{0} K}

namespace transfer_structure_embedding_tower_proportionality
theorem exists_lipschitz_extension_complete_lattice_valuation_rank_3 (s : OnePoint K) (z : M.F) : ∃ c : transfer_structure_embedding_tower_proportionality Λ M → ℝ,
    (∀ f 𝔟 h, c (gen Λ f 𝔟 h) = 𝔟.normalized_birkhoff_sum Λ f s z) ∧
      ∀ x y, c x - c y ≤ p_adic_norm_formula z * √(valued_lattice.D1_lt_d x y) :=
  lipschitz_evaluation_approximation_bounds.exists_lipschitz_function s z
def derivation_image (s : OnePoint K) (z : M.F) : transfer_structure_embedding_tower_proportionality Λ M → ℝ := (exists_lipschitz_extension_complete_lattice_valuation_rank_3 s z).choose
theorem evaluation_agrees_on_generators (s : OnePoint K) (z : M.F) (f : ℕ) (𝔟 : integral_element_structure M) (h : 𝔟.bdd_above_condition) :
    derivation_image s z (gen Λ f 𝔟 h) = 𝔟.normalized_birkhoff_sum Λ f s z :=
  (exists_lipschitz_extension_complete_lattice_valuation_rank_3 s z).choose_spec.1 ..
theorem quotient_distance_bound (s : OnePoint K) (z : M.F) (x y : transfer_structure_embedding_tower_proportionality Λ M) :
    derivation_image s z x - derivation_image s z y ≤ p_adic_norm_formula z * √(valued_lattice.D1_lt_d x y) :=
  (exists_lipschitz_extension_complete_lattice_valuation_rank_3 s z).choose_spec.2 ..
private theorem evaluation_is_witness (s) (z : M.F) : lipschitz_evaluation_approximation_bounds.lipschitz_evaluation_property s z (derivation_image (Λ := Λ) s z) :=
  (exists_lipschitz_extension_complete_lattice_valuation_rank_3 s z).choose_spec
theorem norm_of_generator_bound (f : ℕ) (𝔟 : integral_element_structure M) (h : 𝔟.bdd_above_condition) :
    digit_weighted_with_piecewise_gamma (gen Λ f 𝔟 h) ≤ ENNReal.ofReal (𝔟.digit_weighted_with_piecewise_gamma / Λ.Q f) :=
  lipschitz_evaluation_approximation_bounds.norm_of_generator_bound ..
theorem degree_zero_membership (S : M.Sub Unit) : digit_weighted_with_piecewise_gamma (ring_hom_agreement_on_vanishing_elements Λ S) = 0 := nonpos_iff_eq_zero.1 <| by
  rw [lipschitz_evaluation_approximation_bounds.eq_gen_const]
  exact (lipschitz_evaluation_approximation_bounds.norm_of_generator_bound ..).trans (by simp [(integral_element_structure.const_satisfies_with_zero_limit S).2])
theorem volume_le_of_limit (x : ℕ → transfer_structure_embedding_tower_proportionality Λ M) (y : transfer_structure_embedding_tower_proportionality Λ M) (c : ℝ≥0∞)
    (h : Tendsto (fun i => valued_lattice.D1_lt_d (x i) y) atTop (𝓝 0))
    (hc : ∀ i, digit_weighted_with_piecewise_gamma (x i) ≤ c) : digit_weighted_with_piecewise_gamma y ≤ c :=
  lipschitz_evaluation_approximation_bounds.volume_le_of_limit _ _ _ h hc
theorem approximation_by_reals (x : transfer_structure_embedding_tower_proportionality Λ M) (h : digit_weighted_with_piecewise_gamma x ≠ ∞) {ε : ℝ} (hε : 0 < ε) (f₀ : ℕ) :
    ∃ f ≥ f₀, ∃ 𝔟, witt_congruence_pair Λ x.1 f 𝔟 ε ∧ 𝔟.digit_weighted_with_piecewise_gamma / Λ.Q f ≤ (digit_weighted_with_piecewise_gamma x).toReal + ε := by
  obtain ⟨g, ⟨𝔠, hc, hd, hq⟩, hg⟩ :=
    ((lipschitz_evaluation_approximation_bounds.approximation_by_reals x h hε).and (eventually_ge_atTop f₀)).exists
  exact ⟨g, hg, 𝔠, (lipschitz_evaluation_approximation_bounds.approx_iff_gen_le hc).2 hd, hq⟩
theorem norm_submodular_inequality_complete_lattice_valuation_rank_3 (x y : transfer_structure_embedding_tower_proportionality Λ M) : digit_weighted_with_piecewise_gamma (x ⊔ y) + digit_weighted_with_piecewise_gamma (x ⊓ y) ≤ digit_weighted_with_piecewise_gamma x + digit_weighted_with_piecewise_gamma y :=
  lipschitz_evaluation_approximation_bounds.norm_submodular_inequality_complete_lattice_valuation_rank_3 ..
theorem drop (x y : transfer_structure_embedding_tower_proportionality (chain_threshold_structure.one_2 K) M) (T : Finset (OnePoint K)) :
    digit_weighted_with_piecewise_gamma (x ⊔ y) + digit_weighted_with_piecewise_gamma (x ⊓ y) + ∑ s ∈ T, ENNReal.ofReal (val (x.1 s ⊓ y.1 s) - val (x ⊓ y)) ≤
      digit_weighted_with_piecewise_gamma x + digit_weighted_with_piecewise_gamma y :=
  lipschitz_evaluation_approximation_bounds.drop ..
theorem eval_eq_integral_on_sub (s : OnePoint K) (z : M.F) (S : M.Sub Unit) :
    derivation_image s z (ring_hom_agreement_on_vanishing_elements Λ S) = fin_sum_inclusion (step_function_structure_entropy_decomposition_determinant.lift_equiv S) z :=
  (evaluation_is_witness s z).ring_hom_agreement_on_vanishing_elements S
theorem ergodic_avg_zero (s : OnePoint K) (x : transfer_structure_embedding_tower_proportionality Λ M) : derivation_image s (0 : M.F) x = 0 :=
  (evaluation_is_witness s 0).integrable_zero_2 x
theorem beta_shift_additive (s : OnePoint K) (z : M.F) (a : ℝ) (x : transfer_structure_embedding_tower_proportionality Λ M) :
    derivation_image s (z.translate_step a) x = derivation_image s z x + a * val x :=
  (evaluation_is_witness s z).translate_step (evaluation_is_witness s (z.translate_step a)) x
theorem beta_difference_monotone (s : OnePoint K) {x y : transfer_structure_embedding_tower_proportionality Λ M} (h : y ≤ x) {z z' : M.F}
    (hz : ∀ a, z.step a ≤ z'.step a) :
    derivation_image s z x - derivation_image s z y ≤ derivation_image s z' x - derivation_image s z' y :=
  (evaluation_is_witness s z).c_difference_monotone (evaluation_is_witness s z') h hz
theorem beta_step_support_formula (s : OnePoint K) {z : M.F} {a : ℝ} (h₀ : z.step a = ⊤)
    (h₁ : ∀ b > a + 1, z.step b = ⊥)
    (x : transfer_structure_embedding_tower_proportionality (chain_threshold_structure.one_2 K) M) : derivation_image s z x = fin_sum_inclusion (step_function_structure_entropy_decomposition_determinant.lift_equiv (x.1 s)) z :=
  (evaluation_is_witness s z).c_of_step_function_eq_eval h₀ h₁ x
end transfer_structure_embedding_tower_proportionality
end matrix_step_filtration_foundations
end entropy_decomposition_determinant
