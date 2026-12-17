import Proofs.abelian_smooth_model
import Proofs.scheme_morphism_evaluation

namespace matrix_quadratic_forms_2

open galois_stabilizer_spec CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj

theorem isomorphic_divisor_classes.isomorphic_groups_from_relation {K : field_structure_def} {A B : proper_integral_group_object_galois_stabilizer_arithmetic K} (h : isomorphic_divisor_classes A B) :
    Nonempty (Grp.mk A.X ≅ Grp.mk B.X) := by
  obtain ⟨f, φ, h⟩ := h
  have : IsIntegral A.X.left := GeometricallyIntegral.isIntegral_of_subsingleton A.X.hom
  have : IsLocallyNoetherian A.X.left := LocallyOfFiniteType.isLocallyNoetherian A.X.hom
  have : IsIntegral (A.X ⊗ A.X).left := inferInstanceAs (IsIntegral (Limits.pullback A.X.hom A.X.hom))
  have : LocallyOfFiniteType (A.X ⊗ A.X).hom :=
    inferInstanceAs (LocallyOfFiniteType (Limits.pullback.fst A.X.hom A.X.hom ≫ A.X.hom))
  have mul : μ[A.X] ≫ f.hom = (f.hom ⊗ₘ f.hom) ≫ μ[B.X] :=
    vanishing_ideal_cone_geometry.away_ring_hom_ext (S := Set.univ) (Set.image_univ ▸ vanishing_ideal_cone_geometry.main_conclusion (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic) (A.X ⊗ A.X)) fun P _ => by
      have e := (h _).symm.trans ((congrArg valuation_ring_structure.hom (φ.map_add (.ofMul (P ≫ fst _ _)) (.ofMul (P ≫ snd _ _)))).trans
        (congrArg₂ (· * ·) (h _) (h _)))
      rw [← lift_comp_fst_snd P, lift_map_assoc, ← Category.assoc]
      exact e
  refine ⟨Grp.mkIso f (mul_eq_left.1 (?_ : (η[A.X] ≫ f.hom) * _ = _) |>.trans (one_eq_one _).symm) mul⟩
  rw [Hom.mul_def, ← lift_map_assoc, ← mul, ← Category.assoc, ← Hom.mul_def, one_eq_one, _root_.mul_one]

theorem diophantine_transfer_abelian_varieties : diophantine_transfer_property := fun _ _ _ _ _ h ⟨G, proper, smooth, ⟨ψ⟩⟩ =>
  ⟨G, proper, smooth, h.isomorphic_groups_from_relation.map (· ≪≫ ψ)⟩

end matrix_quadratic_forms_2
