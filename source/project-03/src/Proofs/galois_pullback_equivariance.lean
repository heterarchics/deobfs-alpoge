import Proofs.empty_placeholder_2
import Proofs.matrix_eigenvalue_map
import Proofs.commutant_lattice_characterization
import Proofs.spectrum_map_comp

namespace kz_exponential_property.galois_pullback_actions

open galois_stabilizer_arithmetic CategoryTheory AlgebraicGeometry Limits
open scoped TensorProduct
variable {K : intermediate_field_Q_galois_stabilizer_arithmetic} {A B : proper_integral_group_object_galois_stabilizer_arithmetic K}

theorem galois_action_on_algebra_map (g : stabilizer_of_intermediate_field K) :
    spec_map_of_ring_hom_galois_stabilizer_spec (g.1 : algebraic_closure_Q_galois_stabilizer_arithmetic →+* algebraic_closure_Q_galois_stabilizer_arithmetic) ≫ spec_map_of_ring_hom_galois_stabilizer_spec (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic) = spec_map_of_ring_hom_galois_stabilizer_spec (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic) := by
  rw [spectrum_map_composition.spec_preserves_composition, galois_aut_compatible]

noncomputable def hat (A : proper_integral_group_object_galois_stabilizer_arithmetic K) (g : stabilizer_of_intermediate_field K) :
    pullback A.X.hom (spec_map_of_ring_hom_galois_stabilizer_spec (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic)) ⟶ pullback A.X.hom (spec_map_of_ring_hom_galois_stabilizer_spec (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic)) :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ spec_map_of_ring_hom_galois_stabilizer_spec (g.1 : algebraic_closure_Q_galois_stabilizer_arithmetic →+* algebraic_closure_Q_galois_stabilizer_arithmetic)) (by
    rw [Category.assoc, galois_action_on_algebra_map, pullback.condition])

noncomputable def point_to_pullback_map (P : main_structure_unitary_approximation_setup A) :
    Spec (.of algebraic_closure_Q_galois_stabilizer_arithmetic) ⟶ pullback A.X.hom (spec_map_of_ring_hom_galois_stabilizer_spec (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic)) :=
  pullback.lift P.additive_spec_hom_left_component (𝟙 _) ((spectrum_map_composition.spectrum_map_coordinate_composition P).trans (Category.id_comp _).symm)

theorem galois_action_commutes_with_point_map (g : stabilizer_of_intermediate_field K) (P : main_structure_unitary_approximation_setup A) :
    point_to_pullback_map (g • P) ≫ hat A g = spec_map_of_ring_hom_galois_stabilizer_spec (g.1 : algebraic_closure_Q_galois_stabilizer_arithmetic →+* algebraic_closure_Q_galois_stabilizer_arithmetic) ≫ point_to_pullback_map P := by
  apply pullback.hom_ext
  · simp only [hat, point_to_pullback_map, Category.assoc, pullback.lift_fst]
    rfl
  · simp only [hat, point_to_pullback_map, Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc,
      Category.id_comp, Category.comp_id]

theorem galois_equivariance_of_morphism {φ : main_structure_unitary_approximation_setup A →+ main_structure_unitary_approximation_setup B} (h : alg_pullback_condition φ) (g : stabilizer_of_intermediate_field K) :
    alg_pullback_condition ((DistribSMul.toAddMonoidHom (main_structure_unitary_approximation_setup B) g).comp
      (φ.comp (DistribSMul.toAddMonoidHom (main_structure_unitary_approximation_setup A) g⁻¹))) := by
  obtain ⟨f, hf, h⟩ := h
  refine ⟨hat A g ≫ f, ?_, fun P s h₁ h₂ => ?_⟩
  · rw [Category.assoc, hf, hat, pullback.lift_snd_assoc, Category.assoc, galois_action_on_algebra_map]
  · obtain rfl : s = point_to_pullback_map (g • g⁻¹ • P) := pullback.hom_ext
      (by rw [h₁, smul_inv_smul, point_to_pullback_map, pullback.lift_fst]) (by rw [h₂, point_to_pullback_map, pullback.lift_snd])
    rw [← Category.assoc, galois_action_commutes_with_point_map, Category.assoc,
      ← h _ (point_to_pullback_map (g⁻¹ • P)) (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)]
    rfl

theorem exists_gaussian_embedding {Ω : Type} [Field Ω] (B : proper_integral_group_object_galois_stabilizer_arithmetic K) (m : Spec (.of Ω) ⟶ B.X.left) :
    ∃ (R : CommRingCat) (j : Spec R ⟶ B.X.left) (_ : IsOpenImmersion j) (a : R ⟶ .of Ω)
      (b : CommRingCat.of K ⟶ R), Spec.map a ≫ j = m ∧ Spec.map b = j ≫ B.X.hom ∧
        b.hom.FiniteType := by
  obtain ⟨x⟩ : Nonempty (Spec (.of Ω)) := inferInstance
  obtain ⟨R, j, _, hj, -⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (TopologicalSpace.Opens.mem_top (m x))
  have hr : Set.range m ⊆ Set.range j := by
    rintro _ ⟨y, rfl⟩
    rwa [Subsingleton.elim y x]
  obtain ⟨a, ha⟩ := Spec.map_surjective (IsOpenImmersion.lift j m hr)
  obtain ⟨b, hb⟩ := Spec.map_surjective (j ≫ B.X.hom)
  refine ⟨R, j, inferInstance, a, b, by rw [ha, IsOpenImmersion.lift_fac], hb, ?_⟩
  rw [← HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType), hb]
  infer_instance

theorem galois_fixed_element_finite_set {R : Type} [CommRing R] [Algebra K R] (c : R ⊗[K] algebraic_closure_Q_galois_stabilizer_arithmetic) : ∃ S : Finset algebraic_closure_Q_galois_stabilizer_arithmetic,
    ∀ σ : R ⊗[K] algebraic_closure_Q_galois_stabilizer_arithmetic →+* R ⊗[K] algebraic_closure_Q_galois_stabilizer_arithmetic, (∀ r : R, σ (r ⊗ₜ 1) = r ⊗ₜ 1) →
      (∀ z ∈ S, σ (1 ⊗ₜ z) = 1 ⊗ₜ z) → σ c = c := by
  classical
  induction c using TensorProduct.induction_on with
  | zero => exact ⟨∅, fun σ _ _ => map_zero σ⟩
  | tmul r z =>
    refine ⟨{z}, fun σ h h' => ?_⟩
    have : r ⊗ₜ[K] z = (r ⊗ₜ 1) * (1 ⊗ₜ z) := by simp
    rw [this, map_mul, h, h' z (by simp)]
  | add c d hc hd =>
    obtain ⟨S, hS⟩ := hc
    obtain ⟨T, hT⟩ := hd
    exact ⟨S ∪ T, fun σ h h' => by
      rw [map_add, hS σ h fun z hz => h' z (by simp [hz]), hT σ h fun z hz => h' z (by simp [hz])]⟩

theorem integral_over_pullback (A : proper_integral_group_object_galois_stabilizer_arithmetic K) :
    IsIntegral (pullback A.X.hom (spec_map_of_ring_hom_galois_stabilizer_spec (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic))) :=
  have : IsLocallyNoetherian (pullback A.X.hom (spec_map_of_ring_hom_galois_stabilizer_spec (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic))) :=
    LocallyOfFiniteType.isLocallyNoetherian (pullback.snd _ _)
  GeometricallyIntegral.isIntegral_of_subsingleton (pullback.snd _ _)

theorem surj_units_and_elements (A : proper_integral_group_object_galois_stabilizer_arithmetic K) : ∃ (Ω : Type) (_ : Field Ω)
    (η : Spec (.of Ω) ⟶ pullback A.X.hom (spec_map_of_ring_hom_galois_stabilizer_spec (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic))) (_ : IsDominant η)
    (σ : stabilizer_of_intermediate_field K → Ω →+* Ω), (∀ g, spec_map_of_ring_hom_galois_stabilizer_spec (σ g) ≫ η = η ≫ hat A g) ∧
      ∀ x : Ω, ∃ S : Finset algebraic_closure_Q_galois_stabilizer_arithmetic, ∀ g : stabilizer_of_intermediate_field K, (∀ z ∈ S, g.1 z = z) → σ g x = x := by
  classical
  obtain ⟨R, j, _, a, b, -, hb, -⟩ := exists_gaussian_embedding A (0 : main_structure_unitary_approximation_setup A).additive_spec_hom_left_component
  let _ : Algebra K R := b.hom.toAlgebra
  have := integral_over_pullback A
  have : Nontrivial (R ⊗[K] algebraic_closure_Q_galois_stabilizer_arithmetic) := by
    have : Nontrivial R := a.hom.domain_nontrivial
    exact Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_flat_left K R algebraic_closure_Q_galois_stabilizer_arithmetic
      (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic).injective
  let k : Spec (.of (R ⊗[K] algebraic_closure_Q_galois_stabilizer_arithmetic)) ⟶ pullback A.X.hom (spec_map_of_ring_hom_galois_stabilizer_spec (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic)) :=
    (pullbackSpecIso K R algebraic_closure_Q_galois_stabilizer_arithmetic).inv ≫ pullback.map _ _ _ _ j (𝟙 _) (𝟙 _)
      ((Category.comp_id _).trans hb) (by simp)
  have ceiling_quotient_formula : k ≫ pullback.fst _ _ = spec_map_of_ring_hom_galois_stabilizer_spec Algebra.TensorProduct.includeLeftRingHom ≫ j := by
    rw [Category.assoc, pullback.lift_fst, ← Category.assoc, pullbackSpecIso_inv_fst]
  have degree_formula_local_embedding_approximation : k ≫ pullback.snd _ _ =
      spec_map_of_ring_hom_galois_stabilizer_spec (Algebra.TensorProduct.includeRight (R := K) (A := R) (B := algebraic_closure_Q_galois_stabilizer_arithmetic)).toRingHom := by
    rw [Category.assoc, pullback.lift_snd, Category.comp_id, pullbackSpecIso_inv_snd]
    rfl
  have : IsOpenImmersion k := inferInstance
  have : IsDomain (R ⊗[K] algebraic_closure_Q_galois_stabilizer_arithmetic) :=
    (affine_isIntegral_iff (.of (R ⊗[K] algebraic_closure_Q_galois_stabilizer_arithmetic))).1 (isIntegral_of_isOpenImmersion k)
  have : IsDominant k := ⟨k.isOpenEmbedding.isOpen_range.dense (Set.range_nonempty _)⟩
  have inj := IsFractionRing.injective (R ⊗[K] algebraic_closure_Q_galois_stabilizer_arithmetic) (FractionRing (R ⊗[K] algebraic_closure_Q_galois_stabilizer_arithmetic))
  have : IsDominant (spec_map_of_ring_hom_galois_stabilizer_spec (algebraMap (R ⊗[K] algebraic_closure_Q_galois_stabilizer_arithmetic) (FractionRing (R ⊗[K] algebraic_closure_Q_galois_stabilizer_arithmetic)))) :=
    ⟨(PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical _).2 
      (((RingHom.injective_iff_ker_eq_bot _).1 inj).trans_le bot_le)⟩
  let t : stabilizer_of_intermediate_field K → R ⊗[K] algebraic_closure_Q_galois_stabilizer_arithmetic ≃+* R ⊗[K] algebraic_closure_Q_galois_stabilizer_arithmetic := fun g => (Algebra.TensorProduct.congr
    (AlgEquiv.refl (R := K) (A₁ := R)) 
      ({ g.1 with commutes' := fun z => g.2 z z.2 } : algebraic_closure_Q_galois_stabilizer_arithmetic ≃ₐ[K] algebraic_closure_Q_galois_stabilizer_arithmetic)).toRingEquiv
  have ht : ∀ g (r : R) (z : algebraic_closure_Q_galois_stabilizer_arithmetic), t g (r ⊗ₜ z) = r ⊗ₜ g.1 z := fun _ _ _ => rfl
  let σ : stabilizer_of_intermediate_field K → FractionRing (R ⊗[K] algebraic_closure_Q_galois_stabilizer_arithmetic) →+* FractionRing (R ⊗[K] algebraic_closure_Q_galois_stabilizer_arithmetic) := fun g =>
    (IsFractionRing.ringEquivOfRingEquiv (t g) : FractionRing (R ⊗[K] algebraic_closure_Q_galois_stabilizer_arithmetic) ≃+* _).toRingHom
  have hσ : ∀ g c, σ g (algebraMap (R ⊗[K] algebraic_closure_Q_galois_stabilizer_arithmetic) _ c) = algebraMap (R ⊗[K] algebraic_closure_Q_galois_stabilizer_arithmetic) _ (t g c) :=
    fun g c => IsFractionRing.ringEquivOfRingEquiv_algebraMap _ _
  refine ⟨FractionRing (R ⊗[K] algebraic_closure_Q_galois_stabilizer_arithmetic), inferInstance, spec_map_of_ring_hom_galois_stabilizer_spec (algebraMap _ _) ≫ k, inferInstance, σ,
    fun g => pullback.hom_ext ?_ ?_, fun x => ?_⟩
  · simp only [Category.assoc, hat, pullback.lift_fst, ceiling_quotient_formula]
    simp only [← Category.assoc, spectrum_map_composition.spec_preserves_composition]
    congr 2
    exact RingHom.ext fun r => (hσ g (r ⊗ₜ 1)).trans (by rw [ht, map_one]; rfl)
  · simp only [Category.assoc, hat, pullback.lift_snd, degree_formula_local_embedding_approximation, reassoc_of% degree_formula_local_embedding_approximation, spectrum_map_composition.spec_preserves_composition]
    congr 1
    exact RingHom.ext fun z => hσ g (1 ⊗ₜ z)
  · obtain ⟨c, d, -, rfl⟩ := IsFractionRing.div_surjective (A := R ⊗[K] algebraic_closure_Q_galois_stabilizer_arithmetic) x
    obtain ⟨S, hS⟩ := galois_fixed_element_finite_set c
    obtain ⟨T, hT⟩ := galois_fixed_element_finite_set d
    refine ⟨S ∪ T, fun g hg => ?_⟩
    have e1 : ∀ r : R, t g (r ⊗ₜ 1) = r ⊗ₜ 1 := fun r => by rw [ht, map_one]
    have e2 : ∀ z ∈ S ∪ T, t g (1 ⊗ₜ z) = 1 ⊗ₜ z := fun z hz => by rw [ht, hg z hz]
    rw [map_div₀, hσ, hσ]
    exact congrArg₂ (fun u v => algebraMap _ _ u / algebraMap _ _ v)
      (hS (t g).toRingHom e1 fun z hz => e2 z (by simp [hz]))
      (hT (t g).toRingHom e1 fun z hz => e2 z (by simp [hz]))

theorem equivariant_map_finite_stabilizer {φ : main_structure_unitary_approximation_setup A →+ main_structure_unitary_approximation_setup B} (h : alg_pullback_condition φ) : ∃ S : Finset algebraic_closure_Q_galois_stabilizer_arithmetic, ∀ g : stabilizer_of_intermediate_field K,
    (∀ z ∈ S, g.1 z = z) → ∀ P, φ (g • P) = g • φ P := by
  classical
  obtain ⟨f, hf, h⟩ := h
  obtain ⟨Ω, _, η, _, σ, h1, h2⟩ := surj_units_and_elements A
  obtain ⟨R, j, _, a, b, ha, hb, hft⟩ := exists_gaussian_embedding B (η ≫ f)
  let _ : Algebra K R := b.hom.toAlgebra
  obtain ⟨T, hT⟩ := Algebra.FiniteType.out (R := K) (A := R) (self := hft)
  choose S hS using h2
  refine ⟨T.biUnion fun r => S (a r), fun g hg P => tree_truncation_data.ext ?_⟩
  have normalized_valuation_ratio_core_diophantine_approximation : (hat A g ≫ f) ≫ B.X.hom = f ≫ B.X.hom := by
    rw [Category.assoc, hf, hat, pullback.lift_snd_assoc, Category.assoc, galois_action_on_algebra_map]
  have e0 : b ≫ a ≫ CommRingCat.ofHom (σ g) = b ≫ a := by
    apply Spec.map_injective
    simp only [Spec.map_comp, Category.assoc, hb, reassoc_of% ha]
    rw [reassoc_of% h1 g, ← Category.assoc (hat A g), normalized_valuation_ratio_core_diophantine_approximation]
  have e1 : a ≫ CommRingCat.ofHom (σ g) = a := by
    ext z
    have hz : z ∈ Algebra.adjoin K (T : Set R) := hT ▸ trivial
    show σ g (a z) = a z
    induction hz using Algebra.adjoin_induction with
    | mem y hy => exact hS _ g fun w hw => hg w (Finset.mem_biUnion.2 ⟨y, hy, hw⟩)
    | algebraMap y => exact congrArg (fun f : CommRingCat.of K ⟶ .of Ω => f y) e0
    | add y y' _ _ h h' => rw [map_add, map_add, h, h']
    | mul y y' _ _ h h' => rw [map_mul, map_mul, h, h']
  have := integral_over_pullback A
  have e2 : hat A g ≫ f = f := ext_of_isDominant_of_isSeparated B.X.hom normalized_valuation_ratio_core_diophantine_approximation η (by
    rw [← reassoc_of% h1 g, ← ha, ← Category.assoc, ← Spec.map_comp, e1])
  show _ = spec_map_of_ring_hom_galois_stabilizer_spec (g.1 : algebraic_closure_Q_galois_stabilizer_arithmetic →+* algebraic_closure_Q_galois_stabilizer_arithmetic) ≫ (φ P).additive_spec_hom_left_component
  rw [h P (point_to_pullback_map P) (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _),
    h _ (point_to_pullback_map (g • P)) (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _), ← Category.assoc,
    ← galois_action_commutes_with_point_map, Category.assoc, e2]

end kz_exponential_property.galois_pullback_actions
