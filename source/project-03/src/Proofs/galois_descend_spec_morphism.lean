import Proofs.empty_module_placeholder
import Proofs.alg_pullback_smul
import Proofs.tensor_product_ring_hom
import Proofs.algebraic_extension_countability
import Proofs.alg_closed_extension_exists
import Proofs.analytic_continuation_property
import Proofs.analytic_continuation_property_2
import Proofs.scheme_morphism_point_transfer
import Proofs.module_map_composition
import Proofs.forcing_amm_lemma
import Proofs.galois_torsion_lifts
import Proofs.embedding_periodicity_structure
import Proofs.finite_polynomial_stabilizer
import Proofs.field_embedding_automorphism

open galois_stabilizer_arithmetic kz_exponential_property group_action_lifting.T ring_automorphism_lifting.K vanishing_ideal_cone_geometry sigma_decomposition_and_lattice Matrix Filter Topology CategoryTheory AlgebraicGeometry
noncomputable section
namespace lattice_reindexing_linear_maps.galois_lattice_torsion

variable {K F M M' : intermediate_field_Q_galois_stabilizer_arithmetic} {A : proper_integral_group_object_galois_stabilizer_arithmetic K} {B : proper_integral_group_object_galois_stabilizer_arithmetic F} {e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ} {ε : ℚ → algebraic_closure_Q_galois_stabilizer_arithmetic} {g g' : ℕ}
  {Ω : Matrix (Fin g) (Fin g) ℂ} {Ω' : Matrix (Fin g') (Fin g') ℂ} {j : V (Fin g) →+ low_rank_decomposition_circuit_complexity_encoding_3 A e}
  {j' : V (Fin g') →+ low_rank_decomposition_circuit_complexity_encoding_3 B e} {X : Ab M e ε (Fin g)} {Y : Ab M' e ε (Fin g')}
  {π : pair_of_rational_vectors (Fin g) →+ kz_exponential_property.main_structure_unitary_approximation_setup A} {π' : pair_of_rational_vectors (Fin g') →+ kz_exponential_property.main_structure_unitary_approximation_setup B}
section
open Limits local_term_lattice_bound MonObj

theorem closed_point_factors_through_open_immersion {Z : Scheme.{0}} (y : Spec (.of ℂ) ⟶ Z) {R : CommRingCat.{0}} (θ : Spec R ⟶ Z)
    [IsOpenImmersion θ] (h : y (IsLocalRing.closedPoint ℂ) ∈ Set.range θ) :
    ∃ w : R →+* ℂ, y = spec_map_of_ring_hom_galois_stabilizer_spec w ≫ θ := by
  obtain ⟨w, hw⟩ := Spec.map_surjective (IsOpenImmersion.lift θ y (by
    rintro _ ⟨x, rfl⟩
    rwa [Subsingleton.elim x (IsLocalRing.closedPoint ℂ)]))
  exact ⟨w.hom, by rw [spec_map_of_ring_hom_galois_stabilizer_spec, CommRingCat.ofHom_hom, hw]; exact (IsOpenImmersion.lift_fac _ _ _).symm⟩

theorem induced_map_injective {R S : Type} [CommRing R] [CommRing S] {a b : R →+* S} (h : spec_map_of_ring_hom_galois_stabilizer_spec a = spec_map_of_ring_hom_galois_stabilizer_spec b) :
    a = b := congrArg CommRingCat.Hom.hom (Spec.map_injective h)

theorem field_map_to_complex_is_epi {L : Type} [Field L] (i : L →+* ℂ) : Epi (spec_map_of_ring_hom_galois_stabilizer_spec i) := by
  have : Flat (spec_map_of_ring_hom_galois_stabilizer_spec i) := by
    rw [HasRingHomProperty.Spec_iff (P := @Flat)]
    let _ := i.toAlgebra
    exact (inferInstance : Module.Flat L ℂ)
  have : Surjective (spec_map_of_ring_hom_galois_stabilizer_spec i) := ⟨fun x => ⟨IsLocalRing.closedPoint ℂ, Subsingleton.elim _ _⟩⟩
  exact Flat.epi_of_flat_of_surjective _

theorem galois_descend_spec_morphism {Z : Scheme.{0}} {L : Type} [Field L] (i : L →+* ℂ) (y : Spec (.of ℂ) ⟶ Z)
    (h : ∀ σ : RingAut ℂ, (∀ z, σ (i z) = i z) → spec_map_of_ring_hom_galois_stabilizer_spec (σ : ℂ →+* ℂ) ≫ y = y) :
    ∃ y₀ : Spec (.of L) ⟶ Z, spec_map_of_ring_hom_galois_stabilizer_spec i ≫ y₀ = y := by
  obtain ⟨R, θ, _, hy, -⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (U := ⊤) (x := y (IsLocalRing.closedPoint ℂ)) trivial
  obtain ⟨w, rfl⟩ := closed_point_factors_through_open_immersion y θ hy
  have m : ∀ r, w r ∈ i.fieldRange := fun r => by
    simpa using fixed_point_in_subfield 1 i.fieldRange (x := w r) fun σ hσ => by
      have := h σ fun z => hσ _ ⟨z, rfl⟩
      rw [← Category.assoc, cancel_mono, spectrum_map_composition.spec_preserves_composition] at this
      exact RingHom.congr_fun (induced_map_injective this) r
  refine ⟨spec_map_of_ring_hom_galois_stabilizer_spec ((i.rangeRestrictFieldEquiv.symm : _ →+* L).comp (w.codRestrict _ m)) ≫ θ, ?_⟩
  rw [← Category.assoc, spectrum_map_composition.spec_preserves_composition]
  exact congrArg (spec_map_of_ring_hom_galois_stabilizer_spec · ≫ θ) (RingHom.ext fun r =>
    congrArg Subtype.val (i.rangeRestrictFieldEquiv.apply_symm_apply ⟨_, m r⟩))

theorem dominant_point_classification {W : Scheme.{0}} [IsIntegral W] (t : W ⟶ Spec (.of algebraic_closure_Q_galois_stabilizer_arithmetic)) [LocallyOfFiniteType t]
    (e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ) : ∃ i : W.functionField →+* ℂ,
      (spec_map_of_ring_hom_galois_stabilizer_spec i ≫ W.fromSpecStalk _) ≫ t = spec_map_of_ring_hom_galois_stabilizer_spec e ∧ IsDominant (spec_map_of_ring_hom_galois_stabilizer_spec i ≫ W.fromSpecStalk _) ∧
      ∀ ξ : Spec (.of ℂ) ⟶ W, IsDominant ξ →
        ∃ σ : RingAut ℂ, spec_map_of_ring_hom_galois_stabilizer_spec (σ : ℂ →+* ℂ) ≫ spec_map_of_ring_hom_galois_stabilizer_spec i ≫ W.fromSpecStalk _ = ξ := by
  have := algebraic_closure_countable_theta_function_analytic_lattice
  have : Countable W.functionField := by
    obtain ⟨_, ⟨U, hU, rfl⟩, x, -⟩ := W.isBasis_affineOpens.exists_subset_of_mem_open
      (Set.mem_univ (genericPoint W)) isOpen_univ
    have : Nonempty U := ⟨⟨_, x⟩⟩
    have := functionField_isFractionRing_of_isAffineOpen W U hU
    have k := t.finiteType_appLE (U := ⊤) (isAffineOpen_top _) hU le_top
    have : Countable Γ(Spec (.of algebraic_closure_Q_galois_stabilizer_arithmetic), ⊤) :=
      (Scheme.ΓSpecIso (.of algebraic_closure_Q_galois_stabilizer_arithmetic)).commRingCatIsoToRingEquiv.injective.countable
    let _ := (t.appLE ⊤ U le_top).hom.toAlgebra
    obtain ⟨n, p, hp⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.1 k
    have : Countable (MvPolynomial (Fin n) Γ(Spec (.of algebraic_closure_Q_galois_stabilizer_arithmetic), ⊤)) := Cardinal.mk_le_aleph0_iff.1
      (MvPolynomial.cardinalMk_le_max.trans (by simp [Cardinal.natCast_lt_aleph0.le]))
    have := hp.countable
    exact Function.Surjective.countable (f := fun q : Γ(W, U) × Γ(W, U) =>
      algebraMap _ W.functionField q.1 / algebraMap _ _ q.2) fun z =>
        let ⟨a, b, _, c⟩ := IsFractionRing.div_surjective (A := Γ(W, U)) z; ⟨(a, b), c⟩
  obtain ⟨a, ha⟩ := Spec.map_surjective (W.fromSpecStalk (genericPoint W) ≫ t)
  obtain ⟨L, _, _, e', f, r, h1, h2, h3⟩ := exists_isometry_to_cls e
    ((algebraMap W.functionField (AlgebraicClosure W.functionField)).comp a.hom)
    (Set.countable_range (algebraMap W.functionField (AlgebraicClosure W.functionField)))
  let i₀ : W.functionField →+* L := (f.rangeRestrictFieldEquiv.symm : f.fieldRange →+* L).comp
    ((algebraMap _ _).codRestrict _ fun z => h3 ⟨z, rfl⟩)
  have choice_I2_lower_bound : ∀ z, f (i₀ z) = algebraMap _ _ z := fun z =>
    congrArg Subtype.val (f.rangeRestrictFieldEquiv.apply_symm_apply _)
  clear_value i₀
  refine ⟨r.comp i₀, ?_, ⟨?_⟩, fun ξ hξ => ?_⟩
  · have : (r.comp i₀).comp a.hom = e := h2 ▸ RingHom.ext fun z =>
      congrArg r (f.injective ((choice_I2_lower_bound _).trans (RingHom.congr_fun h1 z).symm))
    rw [Category.assoc, ← ha, ← this]
    exact spectrum_map_composition.spec_preserves_composition (r.comp i₀) a.hom
  · refine Dense.mono (s₁ := {genericPoint W}) ?_ (dense_iff_closure_eq.2 (genericPoint_closure W))
    rintro _ rfl
    refine ⟨IsLocalRing.closedPoint ℂ, ?_⟩
    exact (Scheme.Hom.comp_apply _ _ _).trans ((congrArg _ (Subsingleton.elim
      (α := PrimeSpectrum W.functionField) _ _)).trans Scheme.fromSpecStalk_closedPoint)
  · have q : ξ (IsLocalRing.closedPoint ℂ) = genericPoint W := IsGenericPoint.eq
      ((hξ.denseRange.mono (by
        rintro _ ⟨x, rfl⟩
        rw [Subsingleton.elim x (IsLocalRing.closedPoint ℂ)]
        rfl)).closure_eq) (genericPoint_spec W)
    obtain ⟨b, hb⟩ : ∃ b : W.presheaf.stalk (genericPoint W) ⟶ .of ℂ,
        Spec.map b ≫ W.fromSpecStalk _ = ξ :=
      q ▸ ⟨_, Scheme.Spec_stalkClosedPointTo_fromSpecStalk ξ⟩
    obtain ⟨σ, hσ⟩ := ring_hom_factors_through_galois (L := W.functionField) (r.comp i₀) b.hom
    refine ⟨σ, ?_⟩
    rw [← Category.assoc, spectrum_map_composition.spec_preserves_composition, ← hb]
    exact congrArg (spec_map_of_ring_hom_galois_stabilizer_spec · ≫ _) (RingHom.ext (g := b.hom) hσ)

theorem sheaf_gluing_morphism_galois_lattice_torsion {W Z S T : Scheme.{0}} [AlgebraicGeometry.IsReduced W] (C : W.OpenCover)
    (ρ : ∀ i, C.X i ⟶ Z) {p : Z ⟶ S} [AlgebraicGeometry.IsSeparated p] {q : W ⟶ S}
    (w : ∀ i, ρ i ≫ p = C.f i ≫ q) {ξ : T ⟶ W} [IsDominant ξ] {y : T ⟶ Z} (ζ : ∀ i, T ⟶ C.X i)
    (derivation_pair_in_closure : ∀ i, ζ i ≫ C.f i = ξ) (total_scale : ∀ i, ζ i ≫ ρ i = y) :
    ∃ G : W ⟶ Z, G ≫ p = q ∧ ∀ i, C.f i ≫ G = ρ i := by
  have product_gaussian_measure := C.ι_glueMorphisms ρ fun P P' => by
    have := isReduced_of_isOpenImmersion (pullback.fst (C.f P) (C.f P') ≫ C.f P)
    have e := (derivation_pair_in_closure P).trans (derivation_pair_in_closure P').symm
    have : IsDominant (pullback.lift _ _ e ≫ pullback.fst (C.f P) (C.f P') ≫ C.f P) := by
      rwa [pullback.lift_fst_assoc, derivation_pair_in_closure]
    have := IsDominant.of_comp_of_isOpenImmersion (pullback.lift _ _ e)
      (pullback.fst (C.f P) (C.f P') ≫ C.f P)
    refine ext_of_isDominant_of_isSeparated p ?_ (pullback.lift _ _ e) ?_
    · rw [Category.assoc, Category.assoc, w, w, pullback.condition_assoc]
    · rw [pullback.lift_fst_assoc, pullback.lift_snd_assoc, total_scale, total_scale]
  exact ⟨_, C.hom_ext _ _ fun P => by rw [reassoc_of% product_gaussian_measure P, w], product_gaussian_measure⟩

def card_le_pow_self {T : Scheme.{0}} (t : T ⟶ Spec (.of algebraic_closure_Q_galois_stabilizer_arithmetic)) (P : kz_exponential_property.main_structure_unitary_approximation_setup A) :
    Over.mk (t ≫ spec_map_of_ring_hom_galois_stabilizer_spec (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic)) ⟶ A.X :=
  (Over.homMk t rfl : _ ⟶ spec (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic)) ≫ P.hom

theorem over_category_addition_compat_galois_lattice_torsion {T : Scheme.{0}} {t : T ⟶ Spec (.of algebraic_closure_Q_galois_stabilizer_arithmetic)} {R : Type} [CommRing R] {c : algebraic_closure_Q_galois_stabilizer_arithmetic →+* R}
    {s : Spec (.of R) ⟶ T} (hs : s ≫ t = spec_map_of_ring_hom_galois_stabilizer_spec c) {a} (ha : c.comp (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic) = a)
    (x : Over.mk (t ≫ spec_map_of_ring_hom_galois_stabilizer_spec (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic)) ⟶ A.X) {Q : tree_truncation_data A a} (h : s ≫ x.left = Q.additive_spec_hom_left_component)
    (P : kz_exponential_property.main_structure_unitary_approximation_setup A) : s ≫ (x * card_le_pow_self t P).left = (Q + tree_truncation_data.map A c ha P).additive_spec_hom_left_component := by
  have := MonObj.comp_mul (lift_to_over_mk t ha s hs) x (card_le_pow_self t P)
  rw [show lift_to_over_mk t ha s hs ≫ x = Q.hom from Over.OverMorphism.ext h,
    show lift_to_over_mk t ha s hs ≫ card_le_pow_self t P = (tree_truncation_data.map A c ha P).hom from Over.OverMorphism.ext
      ((Category.assoc s t P.additive_spec_hom_left_component).symm.trans (congrArg (· ≫ P.additive_spec_hom_left_component) hs))] at this
  exact congrArg CommaMorphism.left this

theorem map_identity_is_id (P : kz_exponential_property.main_structure_unitary_approximation_setup A) : tree_truncation_data.map A (RingHom.id algebraic_closure_Q_galois_stabilizer_arithmetic) (id_comp_algebraMap_eq_algebraMap K) P = P :=
  tree_truncation_data.ext ((congrArg (· ≫ P.additive_spec_hom_left_component) (spec_map_id algebraic_closure_Q_galois_stabilizer_arithmetic)).trans (Category.id_comp _))

def translation_by_divisor (P : kz_exponential_property.main_structure_unitary_approximation_setup A) : map_stab A ⟶ map_stab A :=
  pullback.lift ((Over.homMk (pullback.fst _ _) pullback.condition * card_le_pow_self (pullback.snd _ _) P :
    Over.mk (_ ≫ _) ⟶ A.X).left) (pullback.snd _ _) (Over.w _)

@[reassoc] theorem translation_preserves_projection (P : kz_exponential_property.main_structure_unitary_approximation_setup A) : translation_by_divisor P ≫ pullback.snd _ _ = pullback.snd _ _ :=
  pullback.lift_snd _ _ _

@[reassoc] theorem translation_addition_law {R : Type} [CommRing R] {c : algebraic_closure_Q_galois_stabilizer_arithmetic →+* R} {a}
    (ha : c.comp (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic) = a) (Q : tree_truncation_data A a) (P : kz_exponential_property.main_structure_unitary_approximation_setup A) :
    point_to_pullback_map c ha Q ≫ translation_by_divisor P = point_to_pullback_map c ha (Q + tree_truncation_data.map A c ha P) := pullback.hom_ext
  (by rw [Category.assoc, translation_by_divisor, pullback.lift_fst, lift_to_spec_pullback_fst]
      exact over_category_addition_compat_galois_lattice_torsion (lift_to_spec_pullback_snd _ _ _) ha _ (lift_to_spec_pullback_fst _ _ _) P)
  (by rw [Category.assoc, translation_preserves_projection, lift_to_spec_pullback_snd, lift_to_spec_pullback_snd])

theorem translation_inverse {P Q : kz_exponential_property.main_structure_unitary_approximation_setup A} (h : P + Q = 0) : translation_by_divisor P ≫ translation_by_divisor Q = 𝟙 _ := pullback.hom_ext
  (morphism_equality_via_points (by simp only [Category.assoc, pullback.condition, translation_preserves_projection_assoc, Category.id_comp])
    fun R => by
      rw [Category.assoc, translation_addition_law_assoc, translation_addition_law_assoc, add_assoc, ← map_add, h, map_zero, add_zero,
        Category.id_comp])
  (by rw [Category.assoc, translation_preserves_projection, translation_preserves_projection, Category.id_comp])

instance (P : kz_exponential_property.main_structure_unitary_approximation_setup A) : IsIso (translation_by_divisor P) :=
  ⟨translation_by_divisor (-P), translation_inverse (add_neg_cancel P), translation_inverse (neg_add_cancel P)⟩

theorem section_factors_through_map {R : Type} [CommRing R] {c : algebraic_closure_Q_galois_stabilizer_arithmetic →+* R} {a} (ha : c.comp (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic) = a)
    {s : Spec (.of R) ⟶ map_stab A} (hs : s ≫ pullback.snd _ _ = spec_map_of_ring_hom_galois_stabilizer_spec c) : ∃ Q, s = point_to_pullback_map c ha Q :=
  ⟨point_from_over_category (s ≫ pullback.fst _ _) (by
    rw [Category.assoc, pullback.condition, reassoc_of% hs, spectrum_map_composition.spec_preserves_composition, ha]),
    pullback.hom_ext (by rw [lift_to_spec_pullback_fst]; rfl) (by rw [lift_to_spec_pullback_snd, hs])⟩

theorem equivariant_map_lift (f : low_rank_decomposition_circuit_complexity_encoding_3 A e →+ low_rank_decomposition_circuit_complexity_encoding_3 B e) (h : ∀ (σ : RingAut ℂ) (k : ∀ z, σ (e z) = e z) Q,
    f (tau_power_action A (fun z _ => k z) Q) = tau_power_action B (fun z _ => k z) (f Q)) :
    ∃ φ : kz_exponential_property.main_structure_unitary_approximation_setup A →+ kz_exponential_property.main_structure_unitary_approximation_setup B, alg_pullback_condition φ ∧ ∀ P, tree_truncation_data.map B e rfl (φ P) = f (tree_truncation_data.map A e rfl P) := by
  have := field_map_to_complex_is_epi e
  choose φ hφ using fun P : kz_exponential_property.main_structure_unitary_approximation_setup A => show ∃ R, tree_truncation_data.map B e rfl R = f (tree_truncation_data.map A e rfl P) by
    obtain ⟨y, hy⟩ := galois_descend_spec_morphism e (f (tree_truncation_data.map A e rfl P)).additive_spec_hom_left_component fun σ k => congrArg tree_truncation_data.additive_spec_hom_left_component
      ((h σ k _).symm.trans (congrArg f (is_fourier_type.module_map_composition_commutes (RingHom.ext k) _ _ rfl P)))
    exact ⟨point_from_over_category y (by rw [← cancel_epi (spec_map_of_ring_hom_galois_stabilizer_spec e), reassoc_of% hy, spectrum_map_composition.spectrum_map_coordinate_composition, spectrum_map_composition.spec_preserves_composition]),
      tree_truncation_data.ext hy⟩
  let φ' := AddMonoidHom.mk' φ fun P Q => map_injective_for_fields B e rfl (by simp only [hφ, map_add])
  refine ⟨φ', ?_, hφ⟩
  obtain ⟨i, choice_I2_lower_bound, choice_alpha_exponential_bound, choice_lower_bound⟩ := dominant_point_classification (pullback.snd _ _ : map_stab A ⟶ _) e
  obtain ⟨Q, hQ⟩ := section_factors_through_map rfl choice_I2_lower_bound
  have mv : ∀ (σ : RingAut ℂ) R, spec_map_of_ring_hom_galois_stabilizer_spec (σ : ℂ →+* ℂ) ≫ point_to_pullback_map e rfl Q = point_to_pullback_map e rfl R →
      spec_map_of_ring_hom_galois_stabilizer_spec (σ : ℂ →+* ℂ) ≫ (f Q).additive_spec_hom_left_component = (f R).additive_spec_hom_left_component := fun σ R c => by
    have k := congrArg (· ≫ pullback.snd _ _) c
    have k' := congrArg (· ≫ pullback.fst _ _) c
    simp only [Category.assoc, lift_to_spec_pullback_snd, lift_to_spec_pullback_fst, spectrum_map_composition.spec_preserves_composition] at k k'
    exact congrArg tree_truncation_data.additive_spec_hom_left_component ((h σ (RingHom.congr_fun (induced_map_injective k)) Q).symm.trans (congrArg f (tree_truncation_data.ext k')))
  obtain ⟨y, hy⟩ := galois_descend_spec_morphism i (f Q).additive_spec_hom_left_component fun σ k => mv σ Q (by
    rw [← hQ, ← Category.assoc, spectrum_map_composition.spec_preserves_composition, RingHom.ext (f := RingHom.comp _ i) k])
  have := field_map_to_complex_is_epi i
  obtain ⟨U, hU, ρ, r1, r2⟩ := spread_out_of_isGermInjective'
    ((pullback.snd _ _ : map_stab A ⟶ _) ≫ spec_map_of_ring_hom_galois_stabilizer_spec (algebraMap F algebraic_closure_Q_galois_stabilizer_arithmetic)) B.X.hom (x := genericPoint _) y
    ((cancel_epi (spec_map_of_ring_hom_galois_stabilizer_spec i)).1 ((Category.assoc _ _ _).symm.trans (by
      rw [hy, spectrum_map_composition.spectrum_map_coordinate_composition, ← spectrum_map_composition.spec_preserves_composition, ← choice_I2_lower_bound, Category.assoc, Category.assoc])))
  obtain ⟨ξ, n1, shift_two_3⟩ : ∃ ξ : Spec (.of ℂ) ⟶ U, ξ ≫ U.ι = point_to_pullback_map e rfl Q ∧ ξ ≫ ρ = (f Q).additive_spec_hom_left_component :=
    ⟨spec_map_of_ring_hom_galois_stabilizer_spec i ≫ U.fromSpecStalkOfMem _ hU, by
      rw [Category.assoc, Scheme.Opens.fromSpecStalkOfMem_ι]; exact hQ, by
      rw [Category.assoc, ← r1]; exact hy⟩
  rw [hQ] at choice_alpha_exponential_bound choice_lower_bound
  let t := U.ι ≫ (pullback.snd _ _ : map_stab A ⟶ _)
  let r : Over.mk (t ≫ spec_map_of_ring_hom_galois_stabilizer_spec (algebraMap F algebraic_closure_Q_galois_stabilizer_arithmetic)) ⟶ B.X :=
    Over.homMk ρ (r2.trans (Category.assoc _ _ _).symm)
  have : JacobsonSpace U := LocallyOfFiniteType.jacobsonSpace t
  have : JacobsonSpace (map_stab A) := LocallyOfFiniteType.jacobsonSpace (pullback.snd _ _ : map_stab A ⟶ _)
  obtain ⟨x₀, -, c₀⟩ := nonempty_inter_closedPoints (X := U) (Z := Set.univ) ⟨⟨_, hU⟩, trivial⟩
    isClosed_univ.isLocallyClosed
  obtain ⟨s, hs⟩ : ∃ s, s ≫ t = spec_map_of_ring_hom_galois_stabilizer_spec (RingHom.id algebraic_closure_Q_galois_stabilizer_arithmetic) :=
    ⟨_, (pointOfClosedPoint_comp t x₀ c₀).trans (spec_map_id algebraic_closure_Q_galois_stabilizer_arithmetic).symm⟩
  obtain ⟨P₀, h₀⟩ := section_factors_through_map (id_comp_algebraMap_eq_algebraMap K) ((Category.assoc _ _ _).trans hs)
  have st : ∀ P, s ≫ U.ι ≫ translation_by_divisor (P - P₀) = point_to_pullback_map _ (id_comp_algebraMap_eq_algebraMap K) P := fun P => by
    rw [reassoc_of% h₀, translation_addition_law, map_identity_is_id, add_sub_cancel]
  let R₀ : kz_exponential_property.main_structure_unitary_approximation_setup B := morphism_to_additive_family_element (lift_to_over_mk t (id_comp_algebraMap_eq_algebraMap F) s hs ≫ r)
  let C : (map_stab A).OpenCover := Scheme.Cover.mkOfCovers (kz_exponential_property.main_structure_unitary_approximation_setup A) (fun _ => U)
    (fun P => U.ι ≫ translation_by_divisor (P - P₀)) (fun x => by
      by_contra c
      obtain ⟨z, derivation_pair_in_closure, total_scale⟩ := nonempty_inter_closedPoints
        (Z := (⋃ P, Set.range (U.ι ≫ translation_by_divisor (P - P₀)))ᶜ) ⟨x, by simpa using c⟩
        (isOpen_iUnion fun P => IsOpenImmersion.isOpen_range _).isClosed_compl.isLocallyClosed
      obtain ⟨P, hP⟩ := section_factors_through_map (id_comp_algebraMap_eq_algebraMap K)
        ((pointOfClosedPoint_comp (pullback.snd _ _ : map_stab A ⟶ _) z total_scale).trans (spec_map_id algebraic_closure_Q_galois_stabilizer_arithmetic).symm)
      refine derivation_pair_in_closure (Set.mem_iUnion.2 ⟨P, s (IsLocalRing.closedPoint algebraic_closure_Q_galois_stabilizer_arithmetic), ?_⟩)
      refine (Scheme.Hom.comp_apply _ _ _).symm.trans ?_
      rw [st, ← hP]
      exact pointOfClosedPoint_apply ..) fun _ => inferInstance
  choose ζ derivation_pair_in_closure total_scale using fun P : kz_exponential_property.main_structure_unitary_approximation_setup A => show ∃ ζ : Spec (.of ℂ) ⟶ U,
      ζ ≫ U.ι ≫ translation_by_divisor (P - P₀) = point_to_pullback_map e rfl Q ∧ ζ ≫ (r * card_le_pow_self t (φ P - R₀)).left =
        (f Q + f (tree_truncation_data.map A e rfl P₀) - tree_truncation_data.map B e rfl R₀).additive_spec_hom_left_component by
    obtain ⟨σ, hσ⟩ := choice_lower_bound (point_to_pullback_map e rfl Q ≫ translation_by_divisor (P₀ - P)) inferInstance
    refine ⟨spec_map_of_ring_hom_galois_stabilizer_spec (σ : ℂ →+* ℂ) ≫ ξ, by
      rw [Category.assoc, reassoc_of% n1, reassoc_of% hσ, translation_inverse (by abel), Category.comp_id], ?_⟩
    rw [translation_addition_law] at hσ
    refine (over_category_addition_compat_galois_lattice_torsion (c := e) (by rw [Category.assoc, reassoc_of% n1, reassoc_of% hσ, lift_to_spec_pullback_snd]) rfl r
      ((Category.assoc _ _ _).trans ((congrArg _ shift_two_3).trans (mv σ _ hσ))) _).trans (congrArg _ ?_)
    simp only [map_add, map_sub, hφ]
    abel
  obtain ⟨G, g1, g2⟩ := sheaf_gluing_morphism_galois_lattice_torsion C (fun P => (r * card_le_pow_self t (φ P - R₀)).left) (p := B.X.hom)
    (q := pullback.snd _ _ ≫ spec_map_of_ring_hom_galois_stabilizer_spec (algebraMap F algebraic_closure_Q_galois_stabilizer_arithmetic)) (fun P => (Over.w _).trans (by
      change (U.ι ≫ _) ≫ _ = (U.ι ≫ translation_by_divisor _) ≫ _
      rw [Category.assoc, Category.assoc, translation_preserves_projection_assoc])) ζ derivation_pair_in_closure total_scale
  refine ⟨G, g1, fun P q q_bracket_bound pm_identity => ?_⟩
  obtain rfl : q = s ≫ U.ι ≫ translation_by_divisor (P - P₀) := (pullback.hom_ext (by rw [q_bracket_bound, lift_to_spec_pullback_fst])
    (by rw [pm_identity, lift_to_spec_pullback_snd, spec_map_id])).trans (st P).symm
  refine Eq.trans ?_ ((Category.assoc _ _ _).trans (congrArg (s ≫ ·) (g2 P))).symm
  refine Eq.trans ?_ (over_category_addition_compat_galois_lattice_torsion hs (id_comp_algebraMap_eq_algebraMap F) r (Q := R₀) rfl _).symm
  rw [map_identity_is_id, add_sub_cancel]
  rfl

end

end lattice_reindexing_linear_maps.galois_lattice_torsion

end
