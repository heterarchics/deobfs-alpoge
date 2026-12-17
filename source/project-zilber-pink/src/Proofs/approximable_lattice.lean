module

public import Proofs.lattice_discriminant_bounds

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space
namespace matrix_step_filtration_foundations
variable {K : Type} [Field K] (Λ : chain_threshold_structure K) {M : finite_strict_complete_distance.{0} K}

def integral_element_structure.at (𝔟 : integral_element_structure M) (Λ : chain_threshold_structure K) (f : ℕ) : OnePoint K → M.Sub Unit :=
  fun s => 𝔟.box_sum_over_finite_set (scaled_y0 (Λ.factorization_exponent_stability_result f s))
def witt_congruence_pair (x : OnePoint K → M.Sub Unit) (f : ℕ) (𝔟 : integral_element_structure M) (ε : ℝ) : Prop :=
  𝔟.bdd_above_condition ∧ ∀ s, valued_lattice.D1_lt_d (x s) (𝔟.at Λ f s) ≤ ε
def approximable_matrix_step_filtration_foundations (x : OnePoint K → M.Sub Unit) : Prop := ∀ ε > 0, ∃ f 𝔟, witt_congruence_pair Λ x f 𝔟 ε
def transfer_structure_embedding_tower_proportionality (Λ : chain_threshold_structure K) (M : finite_strict_complete_distance.{0} K) : Type := {x : OnePoint K → M.Sub Unit // approximable_matrix_step_filtration_foundations Λ x}

namespace transfer_structure_embedding_tower_proportionality
variable {Λ}
instance : PartialOrder (transfer_structure_embedding_tower_proportionality Λ M) := Subtype.partialOrder _
@[ext] theorem ext {x y : transfer_structure_embedding_tower_proportionality Λ M} (h : ∀ s, x.1 s = y.1 s) : x = y :=
  Subtype.ext (funext h)
theorem at_is {𝔟 : integral_element_structure M} (h : 𝔟.bdd_above_condition) (f : ℕ) : approximable_matrix_step_filtration_foundations Λ (𝔟.at Λ f) :=
  fun _ hε => ⟨f, 𝔟, h, fun s => (valued_lattice.dist_self_eq_zero_modular_lattice_metric _).trans_le hε.le⟩
def gen (Λ : chain_threshold_structure K) (f : ℕ) (𝔟 : integral_element_structure M) (h : 𝔟.bdd_above_condition) : transfer_structure_embedding_tower_proportionality Λ M := ⟨_, at_is h f⟩
def rank_in_subset (x : transfer_structure_embedding_tower_proportionality Λ M) : ℝ := finite_strict_complete_distance.theta_log_map (x.1 OnePoint.infty)
def digit_weighted_with_piecewise_gamma (x : transfer_structure_embedding_tower_proportionality Λ M) : ℝ≥0∞ :=
  ⨆ (ε : ℝ) (_ : 0 < ε), ⨅ (f : ℕ) (𝔟 : integral_element_structure M) (_ : witt_congruence_pair Λ x.1 f 𝔟 ε), ENNReal.ofReal (𝔟.digit_weighted_with_piecewise_gamma / Λ.Q f)
def _root_.entropy_decomposition_determinant.matrix_step_filtration_foundations.integral_element_structure.normalized_birkhoff_sum (𝔟 : integral_element_structure M) (Λ : chain_threshold_structure K) (f : ℕ) (s : OnePoint K) (z : M.F) : ℝ :=
  𝔟.derivation_image (one_point_matrix_matrix_step_filtration_foundations (Λ.factorization_exponent_stability_result f s)) (Λ.Q f • z) / Λ.Q f
end transfer_structure_embedding_tower_proportionality
end matrix_step_filtration_foundations
end entropy_decomposition_determinant
