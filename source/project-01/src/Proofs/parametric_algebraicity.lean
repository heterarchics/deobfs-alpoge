import Proofs.spanning_set_filtration
import Proofs.derivation_frobenius_submodule
import Proofs.frobenius_transfer_monomial

set_option autoImplicit false
namespace derivation_approximation_framework
theorem holds_operator_norm_indicator_properties : unique_fixed_point_nearby := by
  intro p k Ω R τ κ _ _ _ _ _ _ _ _ _ _ _ _ _ t y D₀ D C pp f₀ f c E V K ρ J perm_invariant_family_pointwise r h_vanishing_cardinality height_estimates ch cl ld
  have := Fact.mk pp
  have := charP_of_injective_algebraMap (algebraMap k R).injective p
  have := charP_of_injective_algebraMap (algebraMap k Ω).injective p
  obtain ⟨C₀, c₀⟩ := transcendence_bounded_freeness.dual_basis_structure_galois_valuation_descent.existence_of_constant_main p k Ω τ t D₀ pp f₀
  have := f₀.sep
  have e : ∀ i j, D i (algebraMap Ω R (t j)) = if i = .inl j then 1 else 0 := fun i j => f.dual i (.inl j)
  obtain ⟨h2, h3, h4, h5, reduction_coordinate_height_dichotomy⟩ := lie_algebra_slice_axioms_bundle.hyp rfl rfl c.lin c.mon f.dual c.gen c₀.gen fun a b =>
    ⟨D₀ a b, ((transcendence_bounded_freeness.dual_basis_structure_galois_valuation_descent.J.parametrized_family_existence f₀.dual (IsScalarTower.toAlgHom k Ω R) (D (.inl a)) b).trans (by simp [e])).symm⟩
  obtain ⟨F, n, a, b⟩ := lie_algebra_slice_axioms_bundle.holds_operator_norm_indicator_properties c.lin h2 h3 (fun a => D (.inl a)) h4 h5 reduction_coordinate_height_dichotomy perm_invariant_family_pointwise r h_vanishing_cardinality height_estimates ch cl ((lie_algebra_slice_axioms_bundle.lead c.lin).1 ld)
  exact ⟨F, n, a, fun i => ⟨(b i).1, (b i).2.1, (b i).2.2.1, ⟨(b i).2.2.2.1.1, (lie_algebra_slice_axioms_bundle.lead c.lin).2 (b i).2.2.2.1.2⟩, (b i).2.2.2.2⟩⟩
end derivation_approximation_framework
