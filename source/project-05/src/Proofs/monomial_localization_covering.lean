import Proofs.diophantine_parametrization
import Proofs.spec_map_blowup_cover
import Proofs.additive_subgroup_transfer

namespace abelian_variety_computability.torque_structure

open CategoryTheory AlgebraicGeometry MonObj MvPolynomial valuation_height_bounds_4.derivation_height_main proper_integral_group_scheme

noncomputable section

variable {K : intermediate_field_Q_abelian_variety_classification} (G : torque_structure K)

instance X_is_comm_mon_obj : IsCommMonObj G.X := G.comm

namespace over_category_monomial

abbrev tree_truncation_data (R : Type) [CommRing R] [Algebra K R] : Type := Over.mk (spec_map_of_ring_hom_abelian_variety_computability (algebraMap K R)) ⟶ G.X

variable {G} {R S : Type} [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]

def spec_map_alg_hom (f : R →ₐ[K] S) : tree_truncation_data G R →* tree_truncation_data G S where
  toFun P := algebra_hom_induces_spec_map f ≫ P
  map_one' := MonObj.comp_one _
  map_mul' P Q := MonObj.comp_mul _ _ _

variable (G) in
def over_monomial_proj (R : Type) [CommRing R] [Algebra K R] : tree_truncation_data G R →* G.base.pointed_stalk_hom (algebraMap K R) where
  toFun P := P ≫ G.proj.hom.hom
  map_one' := MonObj.one_comp _
  map_mul' P Q := MonObj.mul_comp _ _ _

theorem ring_hom_factorization_derivation_valuation_restriction_tools_dup (P : G.base.pointed_stalk_hom (algebraMap K R)) :
    ∃ s : Set R, Ideal.span s = ⊤ ∧ ∀ f ∈ s, ∃ Q : tree_truncation_data G (Localization.Away f),
      Q ≫ G.proj.hom.hom = algebra_hom_induces_spec_map (IsScalarTower.toAlgHom K R (Localization.Away f)) ≫ P := by
  classical
  choose U sec hxU cone_witt_cond using G.pullback_subscheme_morphism_exists
  choose I hI using fun x => scheme_opens_preimage_ideal P.left (U x)
  refine ⟨⋃ x, (I x : Set R), ?_, fun f hf => ?_⟩
  · by_contra kernel_nonzero
    obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ kernel_nonzero
    letI : Field (R ⧸ M) := Ideal.Quotient.field M
    have : Subsingleton (Spec (.of (R ⧸ M))) := inferInstanceAs (Subsingleton (PrimeSpectrum (R ⧸ M)))
    obtain ⟨x₀⟩ : Nonempty (Spec (.of (R ⧸ M))) := inferInstanceAs (Nonempty (PrimeSpectrum (R ⧸ M)))
    have htop : ⊤ ≤ (spec_map_of_ring_hom_abelian_variety_computability (Ideal.Quotient.mk M) ≫ P.left) ⁻¹ᵁ U ((spec_map_of_ring_hom_abelian_variety_computability (Ideal.Quotient.mk M) ≫ P.left) x₀) := by
      intro y _
      rw [Subsingleton.elim y x₀]
      exact hxU _
    have h1 := (hI _ (R ⧸ M) (Ideal.Quotient.mk M)).1 htop
    have h2 : (I ((spec_map_of_ring_hom_abelian_variety_computability (Ideal.Quotient.mk M) ≫ P.left) x₀) : Set R) ⊆ M := fun a ha =>
      hle (Ideal.subset_span (Set.mem_iUnion.2 ⟨_, ha⟩))
    have h3 := Ideal.map_mono (f := Ideal.Quotient.mk M) h2
    rw [Ideal.map_quotient_self, h1] at h3
    exact top_ne_bot (le_bot_iff.1 h3)
  · obtain ⟨x, hfx⟩ := Set.mem_iUnion.1 hf
    have htop : ⊤ ≤ (spec_map_of_ring_hom_abelian_variety_computability (algebraMap R (Localization.Away f)) ≫ P.left) ⁻¹ᵁ U x :=
      (hI x _ (algebraMap R (Localization.Away f))).2 (Ideal.eq_top_of_isUnit_mem _
        (Ideal.mem_map_of_mem _ hfx) (IsLocalization.Away.algebraMap_isUnit f))
    have hrange : Set.range (spec_map_of_ring_hom_abelian_variety_computability (algebraMap R (Localization.Away f)) ≫ P.left) ⊆ Set.range (U x).ι := by
      rw [Scheme.Opens.range_ι]
      rintro _ ⟨y, rfl⟩
      exact htop trivial
    have hgs : IsOpenImmersion.lift (U x).ι _ hrange ≫ sec x ≫ G.proj.hom.hom.left =
        spec_map_of_ring_hom_abelian_variety_computability (algebraMap R (Localization.Away f)) ≫ P.left := by
      rw [cone_witt_cond, IsOpenImmersion.lift_fac]
    refine ⟨Over.homMk (IsOpenImmersion.lift (U x).ι _ hrange ≫ sec x) ?_, ?_⟩
    · simp only [Over.mk_hom]
      rw [← Over.w G.proj.hom.hom, Category.assoc, reassoc_of% hgs, Over.w P]
      simp only [Over.mk_hom, spec_map_of_ring_hom_abelian_variety_computability, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq]
    · apply Over.OverMorphism.ext
      simp only [Over.comp_left, Over.homMk_left, algebra_hom_induces_spec_map, Category.assoc, IsScalarTower.coe_toAlgHom]
      exact hgs

variable {r n : ℕ} (c : G.base.chart_data_matrix_quadratic_forms (r + 1)) (ρ : Fin n → MvPolynomial (Fin (r + 1)) K)
  (boolean_component_weight : ∀ i k, c.eval_chart_hom k (ρ i) = 0)
  (hk : ∀ k q, c.eval_chart_hom k q = 0 → ∀ (R : Type) [CommRing R] [Algebra K R] (x : Fin (r + 1) → R), x k = 1 →
    (∀ i, aeval x (ρ i) = 0) → aeval x q = 0)

variable (G) in
def group_object_instance : functor_with_localization_lift (blowup_cover_instance c ρ boolean_component_weight hk) G.t where
  tree_truncation_data R _ _ := Additive (tree_truncation_data G R)
  group R _ _ := inferInstance
  map f := (spec_map_alg_hom f).toAdditive
  map_id P := by
    change algebra_hom_induces_spec_map (AlgHom.id K _) ≫ Additive.toMul P = Additive.toMul P
    rw [spec_map_id_eq_id, Category.id_comp]
  map_map f f' P := by
    change algebra_hom_induces_spec_map f' ≫ algebra_hom_induces_spec_map f ≫ Additive.toMul P = algebra_hom_induces_spec_map (f'.comp f) ≫ Additive.toMul P
    rw [spec_map_comp_arithmetic_geometry_torsors_and_heights, Category.assoc]
  proj := (over_monomial_proj G _).toAdditive
  proj_map f P := by
    change (algebra_hom_induces_spec_map f ≫ Additive.toMul P) ≫ G.proj.hom.hom = algebra_hom_induces_spec_map f ≫ Additive.toMul P ≫ G.proj.hom.hom
    rw [Category.assoc]
  normalized_weyl_element := (G.normalized_weyl_element _).toAdditive
  functor_lift {R S} _ _ _ _ f u := by
    change algebra_hom_induces_spec_map f ≫ G.normalized_weyl_element _ u = G.normalized_weyl_element _ fun j => Units.map (f : R →* S) (u j)
    have h := G.torque_action (algebraMap K R) (f : R →+* S) u
    have key : ∀ i : K →+* S, i = algebraMap K S → ∀ v, (G.normalized_weyl_element i v).left = (G.normalized_weyl_element (algebraMap K S) v).left := by
      rintro _ rfl _
      rfl
    rw [key _ (AlgHom.comp_algebraMap f)] at h
    apply Over.OverMorphism.ext
    simp only [algebra_hom_induces_spec_map, Over.comp_left, Over.homMk_left]
    exact h.symm
  injective_weyl_element {R} _ _ _ _ h := G.injective_weyl_element (algebraMap K R) h
  exact {R} _ _ P := (G.exact (algebraMap K R) (Additive.toMul P)).trans
    ⟨fun ⟨u, hu⟩ => ⟨.ofMul u, hu⟩, fun ⟨u, hu⟩ => ⟨u.toMul, hu⟩⟩
  lift P := by
    obtain ⟨s, hs, h⟩ := ring_hom_factorization_derivation_valuation_restriction_tools_dup (Additive.toMul P)
    exact ⟨s, hs, fun f hf => (h f hf).imp fun Q hQ => hQ⟩

end over_category_monomial

open over_category_monomial in
theorem polynomial_parametrization_existence : over_category_monomial := by
  intro finite_level_property_holds K _ G
  obtain ⟨m, ⟨c⟩⟩ := finite_level_property_holds K G.base
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (abelian_variety_computability.implies_opaque_from_opaque.ne_zero_of_equiv c)
  obtain ⟨n, ρ, hh, boolean_component_weight, hk⟩ := dual_basis_of_independent c
  exact ⟨r, n, ρ, blowup_cover_instance c ρ boolean_component_weight hk, group_object_instance G c ρ boolean_component_weight hk, fun R _ _ => AddEquiv.refl _, hh,
    fun _ => trivial, fun R S _ _ _ _ f P => rfl⟩

end

end abelian_variety_computability.torque_structure
