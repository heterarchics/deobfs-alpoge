import Proofs.abelian_variety_heights_2
import Proofs.additive_subgroup_nsmul_closure
set_option autoImplicit false

open theta_abelian_variety_heights.P.additive_subgroup_closure in
theorem theta_abelian_variety_heights.P.finiteness_transfer_condition_holds : theta_abelian_variety_heights.finiteness_transfer_condition := by
  rintro K A S S' N n0 h ⟨n, n1, d⟩
  refine ⟨N * n, mul_ne_zero n0 n1, fun O o => (d O o).imp fun Q q => ⟨?_, q.2⟩⟩
  rw [mul_nsmul']
  refine mul ?_ q.1
  rintro _ ⟨P, m, f, hf, rfl⟩
  obtain ⟨φ, e⟩ : ∃ φ : theta_abelian_variety_heights.ratio_in_submodule A →+ theta_abelian_variety_heights.ratio_in_submodule A, ∀ P, φ P = Additive.ofMul (CategoryTheory.CategoryStruct.comp (Additive.toMul P) f) := hom f hf
  have k : ∀ P' ∈ S', φ P' ∈ theta_abelian_variety_heights.module S' := fun P' m' => AddSubgroup.subset_closure ⟨P', m', f, hf, e P'⟩
  exact (congrArg (N • · ∈ theta_abelian_variety_heights.module S') (e P)).mp (mapped_sub φ k (h P m))
