module
public import Proofs.vanishing_ideal_degree_bound

@[expose] public section

namespace bounded_height_framework.gaussian_theta_transformations.descent_data_frobenius_lifting

theorem dual_basis_derivations_trivial_instance : dual_basis_derivations_descent_data_frobenius_lifting := by
  intro B S _ _ _ g e
  refine ⟨fun a => (e.coord a).compDer (KaehlerDifferential.D B S), fun v => ?_, ?_, ?_⟩
  · exact (e.sum_repr _).symm
  · intro a m u v he b
    have h := congrArg (e.coord b) he
    simp only [Module.Basis.coord_apply, Module.Basis.repr_self, map_sum, map_smul,
      smul_eq_mul] at h
    change ∑ i, u i * e.repr (KaehlerDifferential.D B S (v i)) b = _
    rw [← h, Finsupp.single_apply]
  · intro s hs a v boolean_component_weight
    induction boolean_component_weight using Algebra.adjoin_induction with
    | mem v boolean_component_weight => exact hs v boolean_component_weight a
    | algebraMap r => simp
    | add x y _ _ hx hy => simpa using add_mem hx hy
    | mul x y hx' hy' hx hy =>
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      exact add_mem (mul_mem hx' hy) (mul_mem hy' hx)

end bounded_height_framework.gaussian_theta_transformations.descent_data_frobenius_lifting
