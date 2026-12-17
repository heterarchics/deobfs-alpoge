module

public import Proofs.cross_ratio_lattice_bounds

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space
namespace matrix_step_filtration_foundations
variable {K : Type} [Field K] (Λ : chain_threshold_structure K) {M : finite_strict_complete_distance.{0} K}

def integral_element_structure.at (𝔟 : integral_element_structure M) (Λ : chain_threshold_structure K) (f : ℕ) : OnePoint K → M.Sub Unit := fun s => 𝔟.ef (scaled_y0 (Λ.exists_root_extending_independent_tuple f s))
def witt_congruence_pair (x : OnePoint K → M.Sub Unit) (f : ℕ) (𝔟 : integral_element_structure M) (ε : ℝ) : Prop :=
  𝔟.bdd_above_condition ∧ ∀ s, valued_lattice.discr_abs_ge_one (x s) (𝔟.at Λ f s) ≤ ε
def approximable_matrix_step_filtration_foundations (x : OnePoint K → M.Sub Unit) : Prop := ∀ ε > 0, ∃ f 𝔟, witt_congruence_pair Λ x f 𝔟 ε
def iteration_data (Λ : chain_threshold_structure K) (M : finite_strict_complete_distance.{0} K) : Type := {x : OnePoint K → M.Sub Unit // approximable_matrix_step_filtration_foundations Λ x}

namespace iteration_data
variable {Λ}
instance : PartialOrder (iteration_data Λ M) := Subtype.partialOrder _
@[ext] theorem ext {x y : iteration_data Λ M} (h : ∀ s, x.1 s = y.1 s) : x = y := Subtype.ext (funext h)
theorem basis_at_approximable {𝔟 : integral_element_structure M} (h : 𝔟.bdd_above_condition) (f : ℕ) : approximable_matrix_step_filtration_foundations Λ (𝔟.at Λ f) := fun ε hε =>
  ⟨f, 𝔟, h, fun s => by simp [valued_lattice.discr_abs_ge_one, hε.le]⟩
def gen (Λ : chain_threshold_structure K) (f : ℕ) (𝔟 : integral_element_structure M) (h : 𝔟.bdd_above_condition) : iteration_data Λ M := ⟨_, basis_at_approximable h f⟩
def rank_in_subset (x : iteration_data Λ M) : ℝ := finite_strict_complete_distance.r_log_bound (x.1 OnePoint.infty)
def bound_sum_involving_T6 (x : iteration_data Λ M) : ℝ≥0∞ :=
  ⨆ (ε : ℝ) (_ : 0 < ε), ⨅ (f : ℕ) (𝔟 : integral_element_structure M) (_ : witt_congruence_pair Λ x.1 f 𝔟 ε), ENNReal.ofReal (𝔟.bound_sum_involving_T6 / Λ.Q f)
def _root_.entropy_decomposition_determinant.matrix_step_filtration_foundations.integral_element_structure.normalized_birkhoff_sum (𝔟 : integral_element_structure M) (Λ : chain_threshold_structure K) (f : ℕ) (s : OnePoint K) (z : M.F) : ℝ :=
  𝔟.congruence_bound (one_point_to_matrix_matrix_step_filtration_foundations (Λ.exists_root_extending_independent_tuple f s)) (Λ.Q f • z) / Λ.Q f
end iteration_data
end matrix_step_filtration_foundations
end entropy_decomposition_determinant
