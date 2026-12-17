module

public import Proofs.mass_distribution_step_fn
public import Proofs.matrix_right_inverse

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space
set_option warn.classDefReducibility false
universe u

variable {K : Type} [Field K] {M : finite_strict_complete_distance.{u} K} {ρ κ : Type} [Fintype ρ] [Fintype κ]

def has_standard_column_property [DecidableEq ρ] (v : Matrix ρ κ ℤ) : Prop := ∀ j, ∃ i, ∀ j', v j' i = if j' = j then 1 else 0

def counting_function_with_offset (v : Matrix ρ κ ℤ) (y : κ → M.F) (β : κ → ℝ) (b : ℝ) : ℝ :=
  finite_strict_complete_distance.log_cubed_bound (weighted_sup_of_submodules v fun i => (y i).step (b - β i)) - if b < 0 then (Fintype.card ρ : ℝ) else 0
def integrated_counting_function (v : Matrix ρ κ ℤ) (y : κ → M.F) (β : κ → ℝ) : ℝ := ∫ b, counting_function_with_offset v y β b

theorem matrix_sub_unit_commutes (v : Matrix ρ κ ℤ) (U : κ → M.Sub Unit) : weighted_sup_of_submodules v U = matroid_structure_entropy_decomposition_determinant_2.Sub.matrix_image (matrix_map_int_to_ring K v) U :=
  (finite_strict_complete_distance.matrix_image_eq_iSup (matrix_map_int_to_ring K v) U).symm

def gaussian_tail_probability_entropy_decomposition_determinant (d b : ℝ) : ℝ := (ProbabilityTheory.gaussianReal 0 1).real {z | b ≤ d * z}

def step_sub_unit {A : Type} (y : A → M.F) (p : A × ℝ) : M.Sub Unit := (y p.1).step p.2

end entropy_decomposition_determinant
