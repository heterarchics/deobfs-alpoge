module

public import Proofs.diaphragm_descent_data

@[expose] public section

namespace bounded_height_framework.gaussian_theta_transformations.descent_data_frobenius_lifting

private lemma not_linear_independent_if_rank_too_small {A M : Type} [Field A] [AddCommGroup M]
    [Module A M] {r : ℕ} (s : Set M) (hs : Module.rank A (Submodule.span A s) ≤ r)
    (v : Fin (r + 1) → M) (boolean_component_weight : ∀ j, v j ∈ s) : ¬LinearIndependent A v := fun h => by
  have hv' : LinearIndependent A fun j => (⟨v j, Submodule.subset_span (boolean_component_weight j)⟩ :
      Submodule.span A s) :=
    LinearIndependent.of_comp (Submodule.span A s).subtype h
  have := hv'.cardinal_le_rank.trans hs
  simp at this

theorem determinant_vanishing_main_result : determinant_vanishing_from_rank_bound := by
  intro g n n' r ι B S R K J L _ _ _ _ _ _ _ 𝒟 μ hrank z γ
  set M := Matrix.of fun i j => μ.form (γ i) (𝒟.derivation_map_descent_data_morphisms_pole_submodules (z j))
  refine IsReduced.eq_zero _ ?_
  rw [← mem_nilradical, nilradical_eq_sInf, Submodule.mem_sInf]
  intro (P : Ideal R) (hP : P.IsPrime)
  rw [← Ideal.algebraMap_residueField_eq_zero, RingHom.map_det]
  set y := algebraMap R P.ResidueField
  obtain ⟨c, hc, k, hk⟩ := Fintype.not_linearIndependent_iff.mp <|
    not_linear_independent_if_rank_too_small _ (hrank P.ResidueField y)
      (fun j => μ.eval_variable_type y (𝒟.derivation_map_descent_data_morphisms_pole_submodules (z j))) fun j => ⟨z j, rfl⟩
  refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨c, fun h => hk (congrFun h k), ?_⟩
  funext i
  simpa [M, Matrix.mulVec, dotProduct, geometric_setup_linear_recurrence_and_polynomial_bounds.dual_basis_data_structure_descent_data_morphisms_pole_submodules.eval_variable_type, mul_comm] using congrFun hc (γ i)

end bounded_height_framework.gaussian_theta_transformations.descent_data_frobenius_lifting
