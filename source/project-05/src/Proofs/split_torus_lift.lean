import Proofs.chart_height_diophantine
import Proofs.spec_map_blowup_cover

namespace abelian_variety_computability.torque_structure

open CategoryTheory AlgebraicGeometry MonObj MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace split_torus_universal

variable {K : intermediate_field_Q_abelian_variety_classification} (t : ℕ)

abbrev free_abelian_group_on_finite : Type := Abelianization (FreeGroup (Fin t))

abbrev torus_over_spec (K : intermediate_field_Q_abelian_variety_classification) : Over (Spec (.of K)) :=
  (Spec (.of (MonoidAlgebra K (free_abelian_group_on_finite t)))).asOver (Spec (.of K))

def units_to_free_abelian_hom (R : Type) [CommRing R] : (Fin t → Rˣ) ≃* (free_abelian_group_on_finite t →* R) where
  toFun u := (Units.coeHom R).comp (Abelianization.lift (FreeGroup.lift u))
  invFun φ j := φ.toHomUnits (Abelianization.of (FreeGroup.of j))
  left_inv u := funext fun j => Units.ext (by simp)
  right_inv φ := by
    ext
    simp
  map_mul' u v := by
    ext
    simp

def torus_hom_lift {R : Type} [CommRing R] (i : K →+* R) (u : Fin t → Rˣ) : MonoidAlgebra K (free_abelian_group_on_finite t) →+* R :=
  MonoidAlgebra.liftNCRingHom i (units_to_free_abelian_hom t R u) fun _ _ => Commute.all _ _

theorem comp_ring_hom {R S : Type} [CommRing R] [CommRing S] (i : K →+* R) (f : R →+* S) (u : Fin t → Rˣ) :
    torus_hom_lift t (f.comp i) (fun j => Units.map (f : R →* S) (u j)) = f.comp (torus_hom_lift t i u) := by
  refine MonoidAlgebra.ringHom_ext (fun a => ?_) fun m => ?_
  · simp [torus_hom_lift]
  · have h : units_to_free_abelian_hom t S (fun j => Units.map (f : R →* S) (u j)) = (f : R →* S).comp (units_to_free_abelian_hom t R u) := by
      ext
      simp [units_to_free_abelian_hom]
    simp [torus_hom_lift, h]

def predicate_equiv {R : Type} [CommRing R] (i : K →+* R) : (Fin t → Rˣ) ≃* (Over.mk (spec_map_of_ring_hom_abelian_variety_computability i) ⟶ torus_over_spec t K) :=
  letI := i.toAlgebra
  (units_to_free_abelian_hom t R).trans ((MonoidAlgebra.liftMulEquiv (R := K) (M := free_abelian_group_on_finite t) (A := R)).trans Spec.mapMulEquiv)

theorem units_to_over_left_eq_spec_map {R : Type} [CommRing R] (i : K →+* R) (u : Fin t → Rˣ) :
    (predicate_equiv t i u).left = Spec.map (CommRingCat.ofHom (torus_hom_lift t i u)) := by
  letI := i.toAlgebra
  have h : (predicate_equiv t i u).left = Spec.map (CommRingCat.ofHom
      (MonoidAlgebra.lift K R (free_abelian_group_on_finite t) (units_to_free_abelian_hom t R u)).toRingHom) := rfl
  rw [h]
  congr 2

section Product

variable {Y M N : Over (Spec (.of K))} [MonObj M] [MonObj N]

def tensor_product_pair_equiv : (Y ⟶ M ⊗ N) ≃* (Y ⟶ M) × (Y ⟶ N) where
  toFun P := (P ≫ fst M N, P ≫ snd M N)
  invFun Q := lift Q.1 Q.2
  left_inv P := by simp
  right_inv Q := by simp
  map_mul' P Q := Prod.ext (MonObj.mul_comp _ _ _) (MonObj.mul_comp _ _ _)

end Product

variable (A : proper_integral_group_scheme K)

def torification_universal_object : torque_structure K where
  toGrp := A.toGrp ⊗ Grp.mk (torus_over_spec t K)
  comm := inferInstanceAs (IsCommMonObj (A.X ⊗ torus_over_spec t K))
  base := A
  proj := fst _ _
  t := t
  normalized_weyl_element i := tensor_product_pair_equiv.symm.toMonoidHom.comp ((MonoidHom.inr _ _).comp (predicate_equiv t i).toMonoidHom)
  torque_action {R S} _ _ i f u := by
    let h : Over.mk (spec_map_of_ring_hom_abelian_variety_computability (f.comp i)) ⟶ Over.mk (spec_map_of_ring_hom_abelian_variety_computability i) := Over.homMk (spec_map_of_ring_hom_abelian_variety_computability f)
      (Spec.map_comp (CommRingCat.ofHom i) (CommRingCat.ofHom f)).symm
    have hτ : h ≫ predicate_equiv t i u = predicate_equiv t (f.comp i) fun j => Units.map (f : R →* S) (u j) := by
      apply Over.OverMorphism.ext
      rw [Over.comp_left, units_to_over_left_eq_spec_map, units_to_over_left_eq_spec_map, comp_ring_hom]
      exact (Spec.map_comp (CommRingCat.ofHom (torus_hom_lift t i u)) (CommRingCat.ofHom f)).symm
    have key : h ≫ lift (1 : Over.mk (spec_map_of_ring_hom_abelian_variety_computability i) ⟶ A.X) (predicate_equiv t i u) =
        lift (1 : Over.mk (spec_map_of_ring_hom_abelian_variety_computability (f.comp i)) ⟶ A.X) (predicate_equiv t (f.comp i) fun j => Units.map (f : R →* S) (u j)) := by
      rw [comp_lift, MonObj.comp_one, hτ]
    have := congrArg CommaMorphism.left key
    exact this.symm
  injective_weyl_element i _ _ hab := (predicate_equiv t i).injective (congrArg Prod.snd (tensor_product_pair_equiv.symm.injective hab))
  exact i P := by
    constructor
    · intro hP
      refine ⟨(predicate_equiv t i).symm (P ≫ snd _ _), ?_⟩
      apply tensor_product_pair_equiv.injective
      simp only [MonoidHom.coe_comp, MulEquiv.coe_toMonoidHom, Function.comp_apply, MonoidHom.inr_apply,
        MulEquiv.apply_symm_apply]
      exact Prod.ext hP.symm rfl
    · rintro ⟨u, rfl⟩
      exact congrArg Prod.fst (tensor_product_pair_equiv.apply_symm_apply ((1 : _ ⟶ A.X), predicate_equiv t i u))
  pullback_subscheme_morphism_exists x := ⟨⊤, (⊤ : A.X.left.Opens).ι ≫ (lift (𝟙 A.X) (toUnit A.X ≫ η[torus_over_spec t K])).left, trivial, by
    change _ ≫ _ ≫ (fst A.X (torus_over_spec t K)).left = _
    rw [← Over.comp_left, lift_fst, Over.id_left, Category.comp_id]⟩

end split_torus_universal

open split_torus_universal in
theorem torque_existence_statement_holds : split_torus_universal := fun _ A t => ⟨torification_universal_object t A, rfl, rfl⟩

end

end abelian_variety_computability.torque_structure
