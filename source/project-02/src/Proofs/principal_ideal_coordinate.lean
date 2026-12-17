module
public import Proofs.kahler_differential_scheme_2

@[expose] public section

namespace bounded_height_framework.V.extended_scheme_height_properties

open AlgebraicGeometry NumberField

attribute [-instance] V_structure.charZero_instance_V_K

private lemma is_homogeneous_degree_3 :
    cubic_polynomial_kahler_differential_scheme_theory.IsHomogeneous 3 :=
  ((MvPolynomial.isHomogeneous_X (𝓞 ℚ) (0 : Fin 2)).mul
    (MvPolynomial.isHomogeneous_X (𝓞 ℚ) (1 : Fin 2))).mul
    ((MvPolynomial.isHomogeneous_X (𝓞 ℚ) (1 : Fin 2)).sub
      (MvPolynomial.isHomogeneous_X (𝓞 ℚ) (0 : Fin 2)))

private lemma ideal_sheaf_germ_in_maximal_ideal {X : Scheme} (D : X.IdealSheafData) {x : X}
    (hxD : x ∈ D.support) {U : X.affineOpens} (hxU : x ∈ U.1) {f : Γ(X, U.1)}
    (hf : f ∈ D.ideal U) :
    X.presheaf.germ U.1 x hxU f ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk x) := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, ← Scheme.mem_basicOpen X f x hxU]
  exact (Scheme.mem_zeroLocus_iff X _ x).1 ((D.mem_support_iff_of_mem hxU).1 hxD) f hf

theorem principal_ideal_implies_coordinate_predicate : implies_coordinate_predicate := by
  intro q_exists
  refine ⟨⟨3, is_homogeneous_degree_3⟩, ?_⟩
  intro x hx b hb
  obtain ⟨h, h_deformation, complex_sign_to_zmod2⟩ := q_exists b
  have hmem : h ∈ vanishing_ideal_sheaf_data.ideal (affine_open_cover b) :=
    h_deformation ▸ Ideal.subset_span rfl
  exact ⟨_, ideal_sheaf_germ_in_maximal_ideal vanishing_ideal_sheaf_data hx hb hmem, complex_sign_to_zmod2 x hb⟩

end bounded_height_framework.V.extended_scheme_height_properties
