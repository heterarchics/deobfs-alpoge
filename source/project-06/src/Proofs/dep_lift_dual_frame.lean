import Proofs.sieve_bilinear_implication_chain
import Proofs.q_power_monotonicity

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions
open bounded_height_framework.G (partition_block almost_commutes_with_matrix)

namespace matrix_unit_factorization

variable {ι : Type} {dep : ι → ℕ}

def dep_lift_to_monoid {R : Type} [One R] (u : ι → R) : almost_commutes_with_matrix dep → R
  | (_, false) => 1
  | (β, true) => u (G.partition_block.fst_2 β)

theorem dep_lift_preserves_units {R : Type} [Monoid R] {u : ι → R} (hu : ∀ l, IsUnit (u l)) (α : almost_commutes_with_matrix dep) :
    IsUnit (dep_lift_to_monoid u α) := by
  rcases α with ⟨β, _ | _⟩
  · exact isUnit_one
  · exact hu _

theorem unit_scaled_matrix_preserves_condition {p : ℕ} [Fact p.Prime] [NeZero p] {B σ : Type} (w : Matrix σ B (witt_vector_over_Zp p))
    (c : σ → witt_vector_over_Zp p) (hc : ∀ α, IsUnit (c α)) (hw : matrix_submodule_retraction w) :
    matrix_submodule_retraction (Matrix.of fun α l => c α * w α l) := by
  let v : σ → (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)ˣ := fun α => ((hc α).map WittVector.constantCoeff).unit
  have h := hw.units_smul v
  unfold matrix_submodule_retraction
  convert h using 1
  funext α l
  simp [v, WittVector.mul_coeff_zero, Units.smul_def]

end matrix_unit_factorization

open matrix_unit_factorization in
theorem main_result_68 : condition_f_frame_to_modular_transform := by
  intro hR A n ι _ _ K dep P E u hP hE hu
  refine ⟨fun α l => dep_lift_to_monoid u α * P.2 (K.row_at_label (almost_commutes_with_matrix dep) α l),
    unit_scaled_matrix_preserves_condition _ _ (dep_lift_preserves_units hu) (((hR K).1 (almost_commutes_with_matrix dep)).frame P), fun z y s t b hy => ?_⟩
  have hfr : Matrix.of (G.step_update dep y fun α l => dep_lift_to_monoid u α * P.2 (K.row_at_label (almost_commutes_with_matrix dep) α l)) =
      Matrix.of fun α l => dep_lift_to_monoid u α * P.2 (evaluate_z_on_dep K dep z α l) := by
    funext α l
    rcases α with ⟨β, _ | _⟩
    · simp [G.step_update, evaluate_z_on_dep, dep_lift_to_monoid, ← hy]
      ring
    · rfl
  simp only [step_map_x, construct_submodule_family, algebraic_cocycle_data.scaled_y0, hfr]
  exact congrArg (fun x => x.step (b * K.sig))
    ((K.S.cont P hP).construct_jacket_instance.unit _ _ _ _ hE (((hR K).2 dep z z).2.2.2.2.1 P) (dep_lift_preserves_units hu))

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
