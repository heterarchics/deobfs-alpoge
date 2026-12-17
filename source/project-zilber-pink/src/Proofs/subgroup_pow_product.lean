module

public import Proofs.submodule_decomposition_factorization

@[expose] public section

noncomputable section
namespace entropy_decomposition_determinant.ultraproduct_pseudo_metric_completeness
universe u
open matroid_structure_entropy_decomposition_determinant_4
variable {R : Type} [CommRing R] {I : Type} {M : I → matroid_structure_entropy_decomposition_determinant_4.{u} R} {ι : Type} [Fintype ι]

theorem sub_pow_commutes_with_prod (S : ∀ i, (M i).Sub Unit) : pi_submodule_lift_algebraic_endomorphism_submodule (fun i => (S i).pow ι) = (pi_submodule_lift_algebraic_endomorphism_submodule S).pow ι := by
  apply Subtype.ext
  ext x
  rw [mem_pi_submodule_iff_algebraic_endomorphism_submodule_3]
  simp only [Sub.pow, Submodule.mem_iInf, Submodule.mem_comap]
  constructor
  · intro h j
    exact mem_pi_submodule_iff_algebraic_endomorphism_submodule_3.2 fun i => h i j
  · intro h i j
    exact mem_pi_submodule_iff_algebraic_endomorphism_submodule_3.1 (h j) i

end entropy_decomposition_determinant.ultraproduct_pseudo_metric_completeness
