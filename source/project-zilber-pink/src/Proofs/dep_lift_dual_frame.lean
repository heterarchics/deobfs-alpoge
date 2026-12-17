import Proofs.sieve_bilinear_implication_chain
import Proofs.q_power_monotonicity

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions
open bounded_height_framework.G (partition_block seminorm_structure)

namespace matrix_unit_factorization

variable {ι : Type} {dep : ι → ℕ}

def dep_lift_to_monoid {R : Type} [One R] (u : ι → R) : seminorm_structure dep → R
  | (_, false) => 1
  | (β, true) => u (G.partition_block.b_matrix_equality_from_gamma β)

theorem dep_lift_preserves_units {R : Type} [Monoid R] {u : ι → R} (hu : ∀ l, IsUnit (u l)) (α : seminorm_structure dep) :
    IsUnit (dep_lift_to_monoid u α) := by
  rcases α with ⟨β, _ | _⟩
  · exact isUnit_one
  · exact hu _

theorem unit_scaled_matrix_preserves_condition {p : ℕ} [Fact p.Prime] [NeZero p] {B σ : Type} (w : Matrix σ B (witt_vector_over_Zp p))
    (c : σ → witt_vector_over_Zp p) (hc : ∀ α, IsUnit (c α)) (hw : matrix_factorization_of_submodule w) :
    matrix_factorization_of_submodule (Matrix.of fun α l => c α * w α l) := by
  let v : σ → (probabilistic_independence_bounds.positive_valuation_set p)ˣ := fun α => ((hc α).map WittVector.constantCoeff).unit
  have h := hw.units_smul v
  unfold matrix_factorization_of_submodule
  convert h using 1
  funext α l
  simp [v, WittVector.mul_coeff_zero, Units.smul_def]

end matrix_unit_factorization

open matrix_unit_factorization in
theorem main_result_87 : condition_f_frame_to_modular_transform := by
  intro hR A n ι _ _ K dep P E u hP hE hu
  refine ⟨fun α l => dep_lift_to_monoid u α * P.2 (K.row_at_label (seminorm_structure dep) α l),
    unit_scaled_matrix_preserves_condition _ _ (dep_lift_preserves_units hu) (((hR K).1 (seminorm_structure dep)).frame P), fun z y s t b hy => ?_⟩
  have hfr : Matrix.of (G.apply_group_element_at_index dep y fun α l => dep_lift_to_monoid u α * P.2 (K.row_at_label (seminorm_structure dep) α l)) =
      Matrix.of fun α l => dep_lift_to_monoid u α * P.2 (evaluate_z_on_dep K dep z α l) := by
    funext α l
    rcases α with ⟨β, _ | _⟩
    · simp [G.apply_group_element_at_index, evaluate_z_on_dep, dep_lift_to_monoid, ← hy]
      ring
    · rfl
  simp only [step_map_x, construct_submodule_family, algebraic_cocycle_data.scaled_y0, hfr]
  exact congrArg (fun x => x.step (b * K.sig))
    ((K.S.cont P hP).derivation_orbit_set.unit _ _ _ _ hE (((hR K).2 dep z z).2.2.2.2.1 P) (dep_lift_preserves_units hu))

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
