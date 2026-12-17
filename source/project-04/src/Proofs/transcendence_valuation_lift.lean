import Proofs.ackermann_height_dichotomy
import Proofs.schanuel_height_framework

noncomputable section

namespace bounded_height_framework.transcendence_schanuel

open MvPolynomial V.extended_scheme_height_properties V.algebraic_independence_bounding transcendence_height_bounds

def full_equivalence_data : Prop := ∃ (g : ℕ) (Y : transcendence_data_transcendence_height_bounds_2 1), Y.n = 1 ∧ bounded_degree_polynomial_system (M := 1) g ![X 0 * X 1 * (X 1 - X 0)] (fun _ => 3) ![] ∧
  Y.size_bound_class g ∧ aeval Y.x (X 0 * X 1 * (X 1 - X 0) : MvPolynomial (Fin 2) ℤ) ≠ 0 ∧
  multivariate_polynomial_condition_via_rational_map Y ![X 0 * X 1 * (X 1 - X 0)] 3 ∧ ∀ (F : Type) [Field F] (t : F), val_in_adjoin Y.x ![1, t]

def lift_preserves_target_property : Prop := computable_polynomial_axioms_and_schanuel.derivations_existence_statement → full_equivalence_data

end bounded_height_framework.transcendence_schanuel
