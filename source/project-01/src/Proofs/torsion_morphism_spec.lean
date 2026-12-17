import Proofs.abelian_variety_l_function
import Proofs.cartesian_group_hom

set_option autoImplicit false
namespace complex_torus_lattice.P.torsion_morphism_algebraic_geometry
open abelian_variety_computability CategoryTheory AlgebraicGeometry MonObj Matrix Multiplicative Limits MonoidalCategory
open matrix_quadratic_forms_2 (abelian_variety_multiplicative_structure frobenius_energy_measure is_isomorphism_of_additive_map)
variable {K : intermediate_field_Q_abelian_variety_classification} {A B : proper_integral_group_scheme K} {e : algebraic_closure_Q_abelian_variety_classification →+* ℂ} {g g' : ℕ} {F : abelian_variety_multiplicative_structure (to_algebra_object A) e g} {F' : abelian_variety_multiplicative_structure (to_algebra_object B) e g'}
  {φ : galois_stabilizer_spec.main_structure_unitary_approximation_setup (to_algebra_object A) →+ galois_stabilizer_spec.main_structure_unitary_approximation_setup (to_algebra_object B)} {a : Matrix (frobenius_energy_measure g') (frobenius_energy_measure g) ℤ}

theorem inj (A : proper_integral_group_scheme K) (e : algebraic_closure_Q_abelian_variety_classification →+* ℂ) : Function.Injective (galois_stabilizer_spec.valuation_ring_structure.map (to_algebra_object A) e rfl : galois_stabilizer_spec.main_structure_unitary_approximation_setup (to_algebra_object A) →+ _) :=
  axiom_bundle.map_injective_for_fields ⟨A.X, A.grp, A.proper, A.integral⟩ e rfl
theorem tor (h : lower_bound_set F F' φ a) (n : ℕ+) (m : frobenius_energy_measure g → ℤ) : φ (F.torsion fun i => m i / n) = F'.torsion fun i => (a *ᵥ m) i / n :=
  inj B e (by
    rw [h _ (fun i => m i / n) ((F.map_torsion _).trans (by simp)), F'.map_torsion]
    congr 2
    funext i
    simp [mulVec, dotProduct, add_div, Finset.sum_div, mul_div_assoc])
theorem psi_bot_comap (h : lower_bound_set F F' φ a) {n : ℕ} (i : vanishing_degree_property a n) {P : galois_stabilizer_spec.main_structure_unitary_approximation_setup (to_algebra_object A)} (z : φ P = 0) : n • P = 0 := by
  obtain ⟨-, b, hb⟩ := i
  obtain ⟨w, hw⟩ := F.schematization_data_2.surj (galois_stabilizer_spec.valuation_ring_structure.map (to_algebra_object A) e rfl P)
  obtain ⟨x, rfl⟩ := F.period_complex.2.2 w
  obtain ⟨m, hm⟩ := (F'.kernel _).1 ((h P x hw.symm).symm.trans (by rw [z, _root_.map_zero]))
  have e1 : integer_matrix_cocycle ℝ a *ᵥ x = fun i => (m i : ℝ) := F'.period_complex.2.1 (hm.trans (by simp))
  have e2 : integer_matrix_cocycle ℝ b * integer_matrix_cocycle ℝ a = n • 1 := by
    have := congrArg (Int.castRingHom ℝ).mapMatrix hb
    rw [map_nsmul, _root_.map_one] at this
    exact (Matrix.map_mul (f := Int.castRingHom ℝ)).symm.trans this
  have phi_preserves_sum_condition := congrArg (integer_matrix_cocycle ℝ b *ᵥ ·) e1
  simp only [mulVec_mulVec, e2, smul_mulVec, one_mulVec] at phi_preserves_sum_condition
  refine inj A e ?_
  rw [map_nsmul, ← hw, ← map_nsmul, _root_.map_zero, F.kernel]
  refine ⟨b *ᵥ m, (mulVec_smul _ n _).symm.trans (congrArg _ (funext fun i => ?_))⟩
  simpa [mulVec, dotProduct] using congrArg Complex.ofReal (congrFun phi_preserves_sum_condition i)
theorem spec_id_is_identity : spec_map_of_ring_hom_abelian_variety_classification (RingHom.id algebraic_closure_Q_abelian_variety_classification) = 𝟙 _ := by simp [spec_map_of_ring_hom_abelian_variety_classification]
theorem eval_hom_injective {X : CategoryTheory.Over (Spec (.of algebraic_closure_Q_abelian_variety_classification))} (h1 : LocallyOfFiniteType X.hom) (h2 : AlgebraicGeometry.IsReduced X.left) (f f' : X ⟶ (d_minus B).X)
    (h : ∀ P : CategoryTheory.Over.mk (spec_map_of_ring_hom_abelian_variety_classification (RingHom.id algebraic_closure_Q_abelian_variety_classification)) ⟶ X, P ≫ f = P ≫ f') : f = f' := by
  have := B.proper
  have : IsSeparated (d_minus B).X.hom := (inferInstance : IsSeparated (pullback.snd B.X.hom (spec_map_of_ring_hom_abelian_variety_classification (algebraMap K algebraic_closure_Q_abelian_variety_classification))))
  exact CategoryTheory.Over.OverMorphism.ext (axiom_bundle.good_pair_condition_algebraic_independence_heights_3.scheme_morphism_equality X.hom (d_minus B).X.hom ((CategoryTheory.Over.w f).trans (CategoryTheory.Over.w f').symm) fun s hs =>
    congrArg (fun z : CategoryTheory.Over.mk (spec_map_of_ring_hom_abelian_variety_classification (RingHom.id algebraic_closure_Q_abelian_variety_classification)) ⟶ (d_minus B).X => z.left) (h (CategoryTheory.Over.homMk s (hs.trans spec_id_is_identity.symm))))
theorem proper_geometrically_integral_pullback_properties {X S : Scheme.{0}} {k : Type} [Field k] (f : X ⟶ S) (s : Spec (.of k) ⟶ S) (h1 : IsProper f) (h2 : GeometricallyIntegral f) :
    (LocallyOfFiniteType (pullback.snd f s) ∧ AlgebraicGeometry.IsReduced (pullback f s)) ∧
      LocallyOfFiniteType (pullback.fst (pullback.snd f s) (pullback.snd f s) ≫ pullback.snd f s) ∧
        AlgebraicGeometry.IsReduced (pullback (pullback.snd f s) (pullback.snd f s)) := by
  have : AlgebraicGeometry.IsIntegral (pullback f s) := GeometricallyIntegral.geometrically_isIntegral _ _ _ (.of_hasPullback _ _)
  have : IsLocallyNoetherian (pullback f s) := LocallyOfFiniteType.isLocallyNoetherian (pullback.snd f s)
  have : AlgebraicGeometry.IsIntegral (pullback (pullback.snd f s) (pullback.snd f s)) := inferInstance
  exact ⟨⟨inferInstance, inferInstance⟩, inferInstance, inferInstance⟩
theorem subgroup_map (A : proper_integral_group_scheme K) : (LocallyOfFiniteType (d_minus A).X.hom ∧ AlgebraicGeometry.IsReduced (d_minus A).X.left) ∧
    LocallyOfFiniteType ((d_minus A).X ⊗ (d_minus A).X).hom ∧ AlgebraicGeometry.IsReduced ((d_minus A).X ⊗ (d_minus A).X).left :=
  proper_geometrically_integral_pullback_properties A.X.hom (spec_map_of_ring_hom_abelian_variety_classification (algebraMap K algebraic_closure_Q_abelian_variety_classification)) A.proper A.integral
section
variable (u : main_structure_unitary_approximation_setup A ≃* torus_embedding_data (RingHom.id _) (d_minus A))
noncomputable def symmetric_poly_homogeneous (P : galois_stabilizer_spec.main_structure_unitary_approximation_setup (to_algebra_object A)) : torus_embedding_data (RingHom.id _) (d_minus A) := u P.hom
theorem update_resultant_additivity (P Q : galois_stabilizer_spec.main_structure_unitary_approximation_setup (to_algebra_object A)) : symmetric_poly_homogeneous u (P + Q) = symmetric_poly_homogeneous u P * symmetric_poly_homogeneous u Q := _root_.map_mul u P.hom Q.hom
theorem torsion_to_morphism_nsmul (n : ℕ) (P : galois_stabilizer_spec.main_structure_unitary_approximation_setup (to_algebra_object A)) : symmetric_poly_homogeneous u (n • P) = symmetric_poly_homogeneous u P ^ n := _root_.map_pow u P.hom n
theorem torsion_to_morphism_zero : symmetric_poly_homogeneous u 0 = 1 := _root_.map_one u
theorem torsion_to_morphism_bijective : Function.Bijective (symmetric_poly_homogeneous u) := u.bijective
theorem torsion_morphism_section (P : galois_stabilizer_spec.main_structure_unitary_approximation_setup (to_algebra_object A)) : (symmetric_poly_homogeneous u P).left ≫ pullback.snd A.X.hom (spec_map_of_ring_hom_abelian_variety_classification (algebraMap K algebraic_closure_Q_abelian_variety_classification)) = 𝟙 _ :=
  (CategoryTheory.Over.w (symmetric_poly_homogeneous u P)).trans spec_id_is_identity
end
variable {u : main_structure_unitary_approximation_setup A ≃* torus_embedding_data (RingHom.id _) (d_minus A)} {u' : main_structure_unitary_approximation_setup B ≃* torus_embedding_data (RingHom.id _) (d_minus B)} (hu : split_isomorphism u) (hu' : split_isomorphism u')
include hu hu'
theorem additive_spec_hom_left_component (h : is_isomorphism_of_additive_map φ) : ∃ f : d_minus A ⟶ d_minus B, ∀ P, symmetric_poly_homogeneous u P ≫ f.hom.hom = symmetric_poly_homogeneous u' (φ P) := by
  obtain ⟨m, h1, h2⟩ := h
  obtain ⟨f, hf⟩ : ∃ f : (d_minus A).X ⟶ (d_minus B).X, f.left ≫ pullback.fst B.X.hom (spec_map_of_ring_hom_abelian_variety_classification (algebraMap K algebraic_closure_Q_abelian_variety_classification)) = m :=
    ⟨CategoryTheory.Over.homMk (pullback.lift m (pullback.snd _ _) h1) (pullback.lift_snd _ _ _), pullback.lift_fst _ _ _⟩
  subst hf
  have k : ∀ P, symmetric_poly_homogeneous u P ≫ f = symmetric_poly_homogeneous u' (φ P) := fun P => CategoryTheory.Over.OverMorphism.ext (pullback.hom_ext
    ((Category.assoc _ _ _).trans ((h2 P (symmetric_poly_homogeneous u P).left (hu P.hom) (torsion_morphism_section u P)).symm.trans (hu' (φ P).hom).symm))
    ((CategoryTheory.Over.w (symmetric_poly_homogeneous u P ≫ f)).trans (CategoryTheory.Over.w (symmetric_poly_homogeneous u' (φ P))).symm))
  obtain ⟨f', rfl⟩ := product_powers (CategoryTheory.Over.mk (spec_map_of_ring_hom_abelian_variety_classification (RingHom.id algebraic_closure_Q_abelian_variety_classification))) f
    (eval_hom_injective (inferInstance : LocallyOfFiniteType (𝟙 (Spec (.of algebraic_closure_Q_abelian_variety_classification)))) (inferInstance : AlgebraicGeometry.IsReduced (Spec (.of algebraic_closure_Q_abelian_variety_classification))))
    (eval_hom_injective (subgroup_map A).2.1 (subgroup_map A).2.2) fun P Q => by
      obtain ⟨P, rfl⟩ := (torsion_to_morphism_bijective u).2 P
      obtain ⟨Q, rfl⟩ := (torsion_to_morphism_bijective u).2 Q
      rw [← update_resultant_additivity, k, k, k, _root_.map_add, update_resultant_additivity]
  exact ⟨f', k⟩
theorem adjoin_algebraic_of_algebraically_independent (f : d_minus A ⟶ d_minus B) : ∃ φ : galois_stabilizer_spec.main_structure_unitary_approximation_setup (to_algebra_object A) →+ galois_stabilizer_spec.main_structure_unitary_approximation_setup (to_algebra_object B), is_isomorphism_of_additive_map φ ∧ ∀ P, symmetric_poly_homogeneous u P ≫ f.hom.hom = symmetric_poly_homogeneous u' (φ P) := by
  choose ψ k using fun P => (torsion_to_morphism_bijective u').2 (symmetric_poly_homogeneous u P ≫ f.hom.hom)
  refine ⟨AddMonoidHom.mk' ψ fun P Q => (torsion_to_morphism_bijective u').1 (by rw [update_resultant_additivity, k, k, k, update_resultant_additivity, house_mul_le_mul_house_function_and_theta_polynomials]),
    ⟨f.hom.hom.left ≫ pullback.fst B.X.hom (spec_map_of_ring_hom_abelian_variety_classification (algebraMap K algebraic_closure_Q_abelian_variety_classification)), ?_, fun P s s1 s2 => ?_⟩, fun P => (k P).symm⟩
  · have w : f.hom.hom.left ≫ pullback.snd B.X.hom (spec_map_of_ring_hom_abelian_variety_classification (algebraMap K algebraic_closure_Q_abelian_variety_classification)) =
        pullback.snd A.X.hom (spec_map_of_ring_hom_abelian_variety_classification (algebraMap K algebraic_closure_Q_abelian_variety_classification)) := CategoryTheory.Over.w f.hom.hom
    exact (Category.assoc _ _ _).trans ((whisker_eq _ pullback.condition).trans ((Category.assoc _ _ _).symm.trans (eq_whisker w _)))
  · obtain rfl : s = (symmetric_poly_homogeneous u P).left := pullback.hom_ext (s1.trans (hu (galois_stabilizer_spec.valuation_ring_structure.hom (A := to_algebra_object A) P)).symm) (s2.trans (torsion_morphism_section u P).symm)
    exact (hu' (ψ P).hom).symm.trans ((eq_whisker (congrArg (fun z : torus_embedding_data (RingHom.id _) (d_minus B) => z.left) (k P)) _).trans
      (Category.assoc _ _ _))
end complex_torus_lattice.P.torsion_morphism_algebraic_geometry

open CategoryTheory MonObj Matrix Multiplicative complex_torus_lattice.P.torsion_morphism_algebraic_geometry in
theorem complex_torus_lattice.P.p_torsion_main_result (lin : complex_torus_lattice.matrix_extension_degree_bound) : complex_torus_lattice.dual_universal_cover_pairing := by
  rintro K _ A B e g g' Φ Φ' u u' ⟨F, j, -, t⟩ ⟨F', j', -, t'⟩ hu hu'
  obtain ⟨l1, sum_type_cardinality_bound⟩ := lin K A B e g g' F F'
  have max_valuation : ∀ {f : d_minus A ⟶ d_minus B} {φ : galois_stabilizer_spec.main_structure_unitary_approximation_setup (to_algebra_object A) →+ galois_stabilizer_spec.main_structure_unitary_approximation_setup (to_algebra_object B)} {a}, (∀ P, symmetric_poly_homogeneous u P ≫ f.hom.hom = symmetric_poly_homogeneous u' (φ P)) →
      lower_bound_set F F' φ a → matrix_weighted_bound_property (Φ.up u) (Φ'.up u') f a := fun {f φ a} h r n p => by
    obtain ⟨m, rfl⟩ := (ZMod.intCast_surjective (n := n)).comp_left p
    have : integer_matrix_cocycle (ZMod n) a *ᵥ (fun i => (m i : ZMod n)) = fun i => ((a *ᵥ m) i : ZMod n) := funext fun i => by simp [mulVec, dotProduct]
    show u (Φ.t n (ofAdd fun i => (m i : ZMod n))) ≫ f.hom.hom = u' (Φ'.t n (ofAdd (integer_matrix_cocycle (ZMod n) a *ᵥ fun i => (m i : ZMod n))))
    rw [this, t, t', ← tor r]
    exact h _
  refine ⟨fun f => ?_, fun a m => ?_, fun f f' a h h' => ?_, fun f f' => ?_⟩
  · obtain ⟨φ, p, h⟩ := adjoin_algebraic_of_algebraically_independent hu hu' f
    obtain ⟨a, c, r⟩ := sum_type_cardinality_bound φ p
    refine ⟨a, ⟨by rw [j, j']; exact c, fun s m => by
      rw [Subgroup.mem_bot.1 m, _root_.map_one, _root_.map_one, Matrix.mul_one, Matrix.one_mul]⟩, max_valuation h r, fun n i P z => ?_⟩
    obtain ⟨P, rfl⟩ := (torsion_to_morphism_bijective u).2 P
    rw [← torsion_to_morphism_nsmul, psi_bot_comap r i ((torsion_to_morphism_bijective u').1 (((h P).symm.trans z).trans (torsion_to_morphism_zero u').symm)), torsion_to_morphism_zero]
  · obtain ⟨φ, p, r⟩ := l1 a (by rw [← j, ← j']; exact m.1)
    obtain ⟨f, h⟩ := additive_spec_hom_left_component hu hu' p
    exact ⟨f, max_valuation h r⟩
  · obtain ⟨φ, p, k⟩ := adjoin_algebraic_of_algebraically_independent hu hu' f
    obtain ⟨φ', p', k'⟩ := adjoin_algebraic_of_algebraically_independent hu hu' f'
    have q : ∀ P : galois_stabilizer_spec.main_structure_unitary_approximation_setup (to_algebra_object A), IsOfFinAddOrder P → φ P = φ' P := fun P o => by
      obtain ⟨n, n0, z⟩ := o.exists_nsmul_eq_zero
      obtain ⟨x, hx⟩ := ((Φ.unit_product_from_list ⟨n, n0⟩).2 P.hom).2 z
      have : u (Φ.t ⟨n, n0⟩ x) ≫ f.hom.hom = u (Φ.t ⟨n, n0⟩ x) ≫ f'.hom.hom := (h ⟨n, n0⟩ x.toAdd).trans (h' ⟨n, n0⟩ x.toAdd).symm
      rw [hx] at this
      exact (torsion_to_morphism_bijective u').1 ((k P).symm.trans (this.trans (k' P)))
    obtain rfl : φ = φ' := matrix_quadratic_forms_2.equivariant_map_unique_on_torsion p p' q
    refine group_morphism_eq_of_hom_eq (eval_hom_injective (subgroup_map A).1.1 (subgroup_map A).1.2 _ _ fun P => ?_)
    obtain ⟨P, rfl⟩ := (torsion_to_morphism_bijective u).2 P
    exact (k P).trans (k' P).symm
  · obtain ⟨φ, p, k⟩ := adjoin_algebraic_of_algebraically_independent hu hu' f
    obtain ⟨φ', p', k'⟩ := adjoin_algebraic_of_algebraically_independent hu hu' f'
    obtain ⟨f'', h⟩ := additive_spec_hom_left_component hu hu' (φ := φ + φ') (axiom_bundle.hodge_structure_props.add p p')
    refine ⟨f'', eval_hom_injective (subgroup_map A).1.1 (subgroup_map A).1.2 _ _ fun P => ?_⟩
    obtain ⟨P, rfl⟩ := (torsion_to_morphism_bijective u).2 P
    rw [MonObj.comp_mul, h, k, k', AddMonoidHom.add_apply, update_resultant_additivity]
