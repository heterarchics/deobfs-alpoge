import Proofs.p_basis_jacobian_trace
import Proofs.derivation_determinant_factorization
set_option autoImplicit false

namespace transcendence_bounded_freeness.dual_basis_structure_galois_valuation_descent

theorem non_degeneracy_transfer_matrix_transcendence : diagram_det_extension_property := by
  intro p k L σ _ _ _ _ _ _ _ z D hp hF C h hC left_kernel_of_one_minus_eps
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : CharP L p := charP_of_injective_algebraMap (algebraMap k L).injective p
  let C' : L →+ L := AddMonoidHom.mk' (fun g => C (g * to_matrix D h) / to_matrix D h) fun a b => by rw [add_mul, map_add, add_div]
  have e : ∀ g, C' g = C (g * to_matrix D h) / to_matrix D h := fun _ => rfl
  have lin : ∀ a b, C' (a ^ p * b) = a * C' b := fun a b => by rw [e, e, mul_assoc, hC.lin, mul_div_assoc]
  have mon : ∀ α : σ → Fin p, C' (∏ i, h i ^ (α i).1) = if ∀ i, (α i).1 + 1 = p then 1 else 0 := fun α => by
    rw [e, div_eq_iff left_kernel_of_one_minus_eps]
    exact determinant_closure_monomial_identities.additive_map_determinant_identity hF.dual hC.gen hC.lin hC.mon h α
  exact ⟨C', ⟨determinant_closure_monomial_identities.gen_witness_existence hC.gen lin mon, lin, mon⟩, fun g => by rw [e, div_mul_cancel₀ _ left_kernel_of_one_minus_eps]⟩

end transcendence_bounded_freeness.dual_basis_structure_galois_valuation_descent
