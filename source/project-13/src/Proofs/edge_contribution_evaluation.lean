import Proofs.sieve_data_framework
import Proofs.approximation_independence_axioms
import Proofs.frobenius_weighted_energy
import Proofs.indexed_element_transference

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.ultrafilter_data
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space bounded_height_framework.E.homogeneous_eval_membership_relation bounded_height_framework.E.global_zeta_properties

def canonical_choice {σ τ : Type} (φ : (σ → ℤ) → τ → ℤ) (Z : σ → integer_valued_function) : τ → integer_valued_function :=
  fun β ω => φ (fun α => Z α ω) β
def update_with_edge_contributions {B σ : Type} [Fintype B] [DecidableEq σ] (top bot : B → σ) (c : B → ℤ) (v : σ → ℤ) :
    σ → ℤ :=
  fun α => v α + ∑ β, if top β = α then c β * v (bot β) else 0
def separates_points_by_algebra_maps {B σ : Type} (top bot : B → σ) : Prop := Function.Injective top ∧ ∀ β β', top β ≠ bot β'

end bounded_height_framework.E.ultrafilter_data
