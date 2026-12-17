module

public import Proofs.reduction_map_structure
import Proofs.submodule_transfer_map
import Proofs.base_change_compat

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space
set_option warn.classDefReducibility false
universe u

theorem valuation_filter_convergence_property.modular_action_structure.nonempty_prime_structure {Z : valuation_filter_convergence_property} (P : Nat.Primes) (D : Z.modular_action_structure P) :
    Nonempty (extension_data_valuation_ring_integral_closure Z.instance_construction_modular_action_jacobian D.T_structure_bundle (algebraic_closure_zmod P)) :=
  haveI : Fact P.1.Prime := ⟨P.2⟩
  D.nonempty_zmod_structure.elim fun r => r.symplectic_basis_extend (K' := AlgebraicClosure (ZMod P.1))

end entropy_decomposition_determinant
