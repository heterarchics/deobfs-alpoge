import Proofs.abelian_smooth_model

namespace matrix_quadratic_forms

open galois_stabilizer_spec CategoryTheory Limits AlgebraicGeometry MvPolynomial MonoidalCategory CartesianMonoidalCategory
  TensorProduct

variable {K : intermediate_field_Q_galois_stabilizer_arithmetic} {A : proper_integral_group_object_galois_stabilizer_arithmetic K} {ι : Type} {c : affine_cover_data_matrix_quadratic_forms A.X ι} {O : ValuationSubring K}
  {G : Over (Spec (.of O))} {j : A.X.left ⟶ G.left}

structure proper_flat_pullback_cover_structure (c : affine_cover_data_matrix_quadratic_forms A.X ι) (G : Over (Spec (.of O))) (j : A.X.left ⟶ G.left) : Prop where
  proper : IsProper G.hom
  flat : Flat G.hom
  build_monic_poly : IsPullback j A.X.hom G.hom (spec_map_of_ring_hom_galois_stabilizer_spec O.subtype)
  points : ∀ (F : Type) [Field F] (i : K →+* F) (R : Subring F) [IsLocalRing R] (P : tree_truncation_data A i), (∀ a ∈ O, i a ∈ R) →
    ((∃ Q : Spec (.of R) ⟶ G.left, spec_map_of_ring_hom_galois_stabilizer_spec R.subtype ≫ Q = P.additive_spec_hom_left_component ≫ j) ↔
      ∃ x, c.lifts_to P.additive_spec_hom_left_component x ∧ is_denominator R x 1)
  mk_coordinate_ring_data : ∀ y : G.left, ∃ (U : G.left.Opens) (k : ι) (φ : MvPolynomial ι O →+* Γ(G.left, U)), y ∈ U ∧
    IsAffineOpen U ∧ Function.Surjective φ ∧ j ⁻¹ᵁ U = c.domain k ∧ ∀ (F : Type) [Field F] (i : K →+* F) (P : tree_truncation_data A i) x,
      c.lifts_to P.additive_spec_hom_left_component x → x k = 1 → ∀ p, ev (P.additive_spec_hom_left_component ≫ j) U (φ p) = eval₂ (i.comp O.subtype) x p

open MonObj in
def universal_property_group_action (j : A.X.left ⟶ G.left) (d : G ⊗ G ⟶ G) : Prop := ∀ {T : Over (Spec (.of K))} (P Q : T ⟶ A.X)
  (s : T.left ⟶ (G ⊗ G).left), s ≫ (fst G G).left = P.left ≫ j → s ≫ (snd G G).left = Q.left ≫ j →
    s ≫ d.left = (P / Q).left ≫ j

end matrix_quadratic_forms
