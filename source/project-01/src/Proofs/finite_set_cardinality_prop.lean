import Proofs.span_submodule_heights
import Proofs.hilbert_irreducibility_bounds
set_option autoImplicit false

theorem theta_abelian_variety_heights.P.prop_holds : theta_abelian_variety_heights.base_case_zero_polys := by
  intro ι Z _ x β e K ne inj cut cl f
  lift K to Finset Z using f
  rw [Set.encard_coe_eq_coe_finsetCard]
  exact Nat.cast_le.2 (theta_abelian_variety_heights.P.hilbert_irreducibility_and_degree_bounds.from_avg x β e K inj cut (fun _ h => cl h) ne)
