import Proofs.valuation_mass_bound
import Proofs.valuation_adjoin_finite_type
import Proofs.valuation_quotient_extension
import Proofs.differential_field_tower
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace reduction_valuation_roth
open MvPolynomial IntermediateField Filter E291425 ENNReal
noncomputable section

namespace differential_structure
variable {S : graded_system dual_algebraic_closure_Q} {Ω : Type} [Field Ω] [Algebra dual_algebraic_closure_Q Ω] (T : differential_structure S Ω)
end differential_structure

structure dynamical_system_data (S : graded_system dual_algebraic_closure_Q) (x : S.ι → dual_algebraic_closure_Q) (σ : ultrafilter_limit_structure_reduction_valuation_roth) (Ω : Type) [Field Ω] [Algebra dual_algebraic_closure_Q Ω] extends differential_structure S Ω where
  n : σ.I → ℕ
  cmp : σ.ultraproduct_valuation_hierarchy S.d n
  e : σ.valuation_ring_structure Ω
  mem : ∀ u i, w u i ∈ e.O
  val : ∀ u i, e.val (w u i) = σ.iterate_eval S x (fun j => n j - u) i
  faithful : ∀ (m : ℕ) (P : S.R), P.IsHomogeneous m → aeval (σ.iterate_eval S x n) P = 0 → aeval (w 0) P = 0
  small : ∀ z ∈ Z, σ.choice_admissibility (e.val z)

end
end reduction_valuation_roth
