import Proofs.empty_module_placeholder
import Proofs.alg_pullback_smul
import Proofs.tensor_product_ring_hom
import Proofs.algebraic_extension_countability
import Proofs.alg_closed_extension_exists
import Proofs.analytic_continuation_property
import Proofs.analytic_continuation_property_2
import Proofs.scheme_morphism_point_transfer
import Proofs.module_map_composition
import Proofs.alg_closure_automorphisms
import Proofs.geometric_fiber_pullback

namespace axiom_bundle

open galois_stabilizer_arithmetic CategoryTheory AlgebraicGeometry Limits MonObj MonoidalCategory CartesianMonoidalCategory
namespace structure_dominance_transitive_closure

variable {K : field_structure_def}

theorem tensor_product_is_reduced (L : Type) [Field L] [Algebra K L] : IsReduced (TensorProduct K L algebraic_closure_Q_galois_stabilizer_arithmetic) := by
  refine IsReduced.tensorProduct_of_flat_of_forall_fg fun B hB => ?_
  have := (Subalgebra.fg_iff_finiteType B).1 hB
  let _ : Field B := (Subalgebra.isField_of_algebraic B).toField
  have : Algebra.IsAlgebraic K B := .of_injective B.val Subtype.val_injective
  have : Algebra.FormallyUnramified K B := .of_isSeparable K B
  exact Algebra.FormallyUnramified.isReduced_of_field L _

instance : GeometricallyReduced (spec_map_of_ring_hom_abelian_variety_classification (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic)) := by
  refine ⟨geometrically_iff_of_commRing_of_isClosedUnderIsomorphisms.2 fun L _ _ => ?_⟩
  have := tensor_product_is_reduced (K := K) L
  exact isReduced_of_isOpenImmersion (pullbackSymmetry _ _ ≪≫ pullbackSpecIso K L algebraic_closure_Q_galois_stabilizer_arithmetic).hom

instance : Flat (spec_map_of_ring_hom_abelian_variety_classification (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic)) := inferInstance

instance : Surjective (spec_map_of_ring_hom_abelian_variety_classification (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic)) := inferInstance

theorem embeddings_differ_by_ring_aut {Ω : Type} [Field Ω] {e e' : algebraic_closure_Q_galois_stabilizer_arithmetic →+* Ω}
    (h : e.comp (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic) = e'.comp (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic)) :
    ∃ g : stabilizer_of_intermediate_field K, e.comp (g.1 : algebraic_closure_Q_galois_stabilizer_arithmetic →+* algebraic_closure_Q_galois_stabilizer_arithmetic) = e' := by
  let _ : Algebra algebraic_closure_Q_galois_stabilizer_arithmetic Ω := e.toAlgebra
  let φ : algebraic_closure_Q_galois_stabilizer_arithmetic →ₐ[K] Ω := ⟨e', fun x => (RingHom.congr_fun h x).symm⟩
  exact ⟨⟨(φ.restrictNormal' algebraic_closure_Q_galois_stabilizer_arithmetic).toRingEquiv, fun z hz => (φ.restrictNormal' algebraic_closure_Q_galois_stabilizer_arithmetic).commutes ⟨z, hz⟩⟩,
    RingHom.ext fun x => φ.restrictNormal_commutes algebraic_closure_Q_galois_stabilizer_arithmetic x⟩

variable {A B : proper_integral_group_object_galois_stabilizer_arithmetic K} {φ : main_structure_unitary_approximation_setup A →+ main_structure_unitary_approximation_setup B}

theorem galois_action_fixes_comap (h : alg_and_smul_structure φ) (g : stabilizer_of_intermediate_field K) : good_pair_condition_algebraic_independence_heights_3.iterated_power_tower_bounded_height_finiteness A g ≫ good_pair_condition_algebraic_independence_heights_3.additive_spec_hom_left_component h.alg = good_pair_condition_algebraic_independence_heights_3.additive_spec_hom_left_component h.alg :=
  good_pair_condition_algebraic_independence_heights_3.morphism_equality_via_points ((good_pair_condition_algebraic_independence_heights_3.pullback_lift_projection_identity h.alg rfl).trans (good_pair_condition_algebraic_independence_heights_3.choose_morphism_compatibility h.alg).symm) fun P => by
    rw [← smul_inv_smul g P, good_pair_condition_algebraic_independence_heights_3.g_action_commutes_with_iso h.alg rfl, good_pair_condition_algebraic_independence_heights_3.choose_morphism_point_action, smul_inv_smul, ← h.smul,
      smul_inv_smul]

theorem norm_product_eq_combined (h : alg_and_smul_structure φ) {Ω : Type} [Field Ω] {a b : Spec (.of Ω) ⟶ good_pair_condition_algebraic_independence_heights_3.d_minus A}
    (e : a ≫ pullback.fst _ _ = b ≫ pullback.fst _ _) : a ≫ good_pair_condition_algebraic_independence_heights_3.additive_spec_hom_left_component h.alg = b ≫ good_pair_condition_algebraic_independence_heights_3.additive_spec_hom_left_component h.alg := by
  obtain ⟨⟨e₁⟩, h₁⟩ := Spec.map_surjective (a ≫ pullback.snd _ _)
  obtain ⟨⟨e₂⟩, h₂⟩ := Spec.map_surjective (b ≫ pullback.snd _ _)
  change spec_map_of_ring_hom_abelian_variety_classification e₁ = _ at h₁
  change spec_map_of_ring_hom_abelian_variety_classification e₂ = _ at h₂
  obtain ⟨g, rfl⟩ := embeddings_differ_by_ring_aut (K := K) (e := e₁) (e' := e₂) (by
    have : spec_map_of_ring_hom_abelian_variety_classification (e₁.comp (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic)) = spec_map_of_ring_hom_abelian_variety_classification (e₂.comp (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic)) := by
      rw [← zero_sum_existence.spectrum_map_comp, ← zero_sum_existence.spectrum_map_comp, h₁, h₂, Category.assoc, Category.assoc,
        ← pullback.condition, reassoc_of% e]
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective this))
  have : b = a ≫ good_pair_condition_algebraic_independence_heights_3.iterated_power_tower_bounded_height_finiteness A g := pullback.hom_ext
    (by rw [good_pair_condition_algebraic_independence_heights_3.iterated_power_tower_bounded_height_finiteness, Category.assoc, pullback.lift_fst, e])
    (by rw [good_pair_condition_algebraic_independence_heights_3.iterated_power_tower_bounded_height_finiteness, Category.assoc, pullback.lift_snd, ← h₂, ← Category.assoc, ← h₁,
      zero_sum_existence.spectrum_map_comp])
  rw [this, Category.assoc, galois_action_fixes_comap h]

theorem away_ring_hom_ext {u v : A.X ⟶ B.X} (h : ∀ P : main_structure_unitary_approximation_setup A, P.hom ≫ u = P.hom ≫ v) : u = v := by
  apply Over.OverMorphism.ext
  rw [← cancel_epi (pullback.fst A.X.hom (spec_map_of_ring_hom_abelian_variety_classification (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic)))]
  refine good_pair_condition_algebraic_independence_heights_3.morphism_equality_via_points (by rw [Category.assoc, Category.assoc, Over.w, Over.w]) fun P => ?_
  rw [good_pair_condition_algebraic_independence_heights_3.lift_to_spec_pullback_fst_assoc, good_pair_condition_algebraic_independence_heights_3.lift_to_spec_pullback_fst_assoc]
  exact congrArg CommaMorphism.left (h P)

theorem galois_morphism_induces_map (h : alg_and_smul_structure φ) : ∃ f : A.X ⟶ B.X, ∀ P, (φ P).hom = P.hom ≫ f := by
  let p := pullback.fst A.X.hom (spec_map_of_ring_hom_abelian_variety_classification (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic))
  have : IsLocallyNoetherian (good_pair_condition_algebraic_independence_heights_3.d_minus A) :=
    LocallyOfFiniteType.isLocallyNoetherian (pullback.snd A.X.hom (spec_map_of_ring_hom_abelian_variety_classification (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic)))
  have k : pullback.fst p p ≫ good_pair_condition_algebraic_independence_heights_3.additive_spec_hom_left_component h.alg = pullback.snd p p ≫ good_pair_condition_algebraic_independence_heights_3.additive_spec_hom_left_component h.alg :=
    ext_of_fromSpecResidueField_eq _ _ B.X.hom Set.univ dense_univ
      (fun x _ => by
        rw [← Category.assoc, ← Category.assoc]
        exact norm_product_eq_combined h (Ω := (pullback p p).residueField x) (by
          rw [Category.assoc, Category.assoc, pullback.condition]))
      (by rw [Category.assoc, Category.assoc, good_pair_condition_algebraic_independence_heights_3.choose_morphism_compatibility, ← pullback.condition,
        pullback.condition_assoc])
  let f := EffectiveEpi.desc p (good_pair_condition_algebraic_independence_heights_3.additive_spec_hom_left_component h.alg) fun a b e => by
    rw [← pullback.lift_fst a b e, Category.assoc, k, pullback.lift_snd_assoc]
  have hf : p ≫ f = good_pair_condition_algebraic_independence_heights_3.additive_spec_hom_left_component h.alg := EffectiveEpi.fac _ _ _
  refine ⟨Over.homMk f (by rw [← cancel_epi p, reassoc_of% hf, good_pair_condition_algebraic_independence_heights_3.choose_morphism_compatibility, pullback.condition]),
    fun P => Over.OverMorphism.ext ?_⟩
  change (φ P).additive_spec_hom_left_component = P.additive_spec_hom_left_component ≫ f
  rw [← good_pair_condition_algebraic_independence_heights_3.choose_morphism_point_action h.alg, ← hf, good_pair_condition_algebraic_independence_heights_3.lift_to_spec_pullback_fst_assoc]

end structure_dominance_transitive_closure

end axiom_bundle
