module
public import Proofs.tensor_galois_repr_matrix

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
namespace additive_combinatorics_sieve.Field
open entropy_decomposition_determinant

namespace Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L) {κ κ' : Type} [Fintype κ]
  [Fintype κ'] [DecidableEq κ] [DecidableEq κ']

def reduce_submodule_mod_p_field_valuation_galois {P : Nat.Primes} (ι : 𝓞 L →+* algebraic_closure_zmod P) (S : h.W.M.Sub κ) : (h.A.res P).M.Sub κ :=
  (h.A.red P (h.e κ S)).map (basis_ring_hom_matrix h.ω ι κ)

variable {P : Nat.Primes} (ι : 𝓞 L →+* algebraic_closure_zmod P)

theorem reduce_preserves_join (hP : good_function_structure_probabilistic_independence_bounds L P) (S : h.W.M.Sub κ) (S' : h.W.M.Sub κ') :
    h.reduce_submodule_mod_p_field_valuation_galois ι (S.sum_submodule S') = (h.reduce_submodule_mod_p_field_valuation_galois ι S).sum_submodule (h.reduce_submodule_mod_p_field_valuation_galois ι S') :=
  h.dual_map_preserves_submodule_join P hP ι S S'

theorem reduce_map_inequality (hP : good_function_structure_probabilistic_independence_bounds L P) (t : Matrix κ' κ (𝓞 L)) (S : h.W.M.Sub κ) :
    (h.reduce_submodule_mod_p_field_valuation_galois ι S).map (t.map ι) ≤ h.reduce_submodule_mod_p_field_valuation_galois ι (S.map (toF t)) :=
  h.image_map_matrix_compatibility P hP ι t S

end Ext

end additive_combinatorics_sieve.Field
