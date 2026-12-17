import Mathlib.AlgebraicGeometry.SpreadingOut
import Proofs.abelian_variety_period
import Proofs.gaussian_dual_basis

section

section
open multivariate_polynomial_homogeneous.differentiable_lattice_structure multivariate_polynomial_homogeneous.galois_automorphisms_alg_closure multivariate_polynomial_homogeneous.gaussian_sum_identities
open Matrix CategoryTheory AlgebraicGeometry
noncomputable section
namespace multivariate_polynomial_homogeneous.proper_integral_group_scheme.hensel_lift_transcendence

variable {K M : intermediate_field_Q_galois_automorphisms_alg_closure} {e : alg_closure_Q →+* ℂ} {ε : ℚ → alg_closure_Q} {g : ℕ}

abbrev abelian_variety_eval (A : proper_integral_group_object_etale_derivations_galois_spectrum K) (e : alg_closure_Q →+* ℂ) :=
  additive_monoid_hom_to_obj A (e.comp (algebraMap K alg_closure_Q))

abbrev galois_twist_eval (A : proper_integral_group_object_etale_derivations_galois_spectrum K) {σ : RingAut ℂ} (h : ∀ z ∈ K, σ (e z) = e z) :
    abelian_variety_eval A e →+ abelian_variety_eval A e :=
  additive_monoid_hom_to_obj.points_map_galois_scheme_definitions A (σ : ℂ →+* ℂ) (galois_embedding_fixed_on_base h)

structure is_good_matrix_data (A : proper_integral_group_object_etale_derivations_galois_spectrum K) (Ω : Matrix (Fin g) (Fin g) ℂ)
    (j : phase_space_pair (Fin g) →+ abelian_variety_eval A e) : Prop where
  dim : topological_krull_dim_nat_etale_derivations_galois_spectrum A = g
  sg : valid_kahler_potential Ω
  ker : j.ker ≤ lattice_subgroup_generated_by_integer_cast g ∧ ∃ m : ℕ, m ≠ 0 ∧ ∀ l ∈ lattice_subgroup_generated_by_integer_cast g, j (m • l) = 0
  exp : ∃ (U : A.X.left.Opens) (t : Fin g → Γ(A.X.left, U)) (u : _) (N : Matrix (Fin g) (Fin g) ℂ),
    uniformizable_at_zero t u ∧ N.det ≠ 0 ∧ ∀ a, j a = u (N *ᵥ shifted_momentum Ω a)

structure is_good_period_map (A : proper_integral_group_object_etale_derivations_galois_spectrum K) (X : shimura_data_gaussian_sum_identities M e ε (Fin g))
    (π : rational_pair_type (Fin g) →+ height_one_spectrum_adic A) : Prop where
  le : K ≤ M
  ker : π.ker ≤ integer_lattice_subgroup _ ∧ ∃ m : ℕ, m ≠ 0 ∧ ∀ l ∈ integer_lattice_subgroup _, π (m • l) = 0
  surjective_cover : ∀ P, IsOfFinAddOrder P → P ∈ π.range
  gal_action_on_points : ∀ (γ : field_fixing_subgroup M) (σ : field_fixing_subgroup K), σ.1 = γ.1 → ∀ a a' : rational_pair_type (Fin g),
    σ • π a = π a' → X.Φ γ a = a'
  and_of_pred : ∃ j, is_good_matrix_data A X.Ω j ∧ ∀ a, additive_monoid_hom_to_obj.points_map_galois_scheme_definitions A e rfl (π a) = j (cast_rat_to_real_pair a)

end multivariate_polynomial_homogeneous.proper_integral_group_scheme.hensel_lift_transcendence

end

end

section
open multivariate_polynomial_homogeneous.galois_scheme_definitions multivariate_polynomial_homogeneous.galois_automorphisms_alg_closure
open Matrix Filter Topology CategoryTheory AlgebraicGeometry
noncomputable section
namespace multivariate_polynomial_homogeneous.proper_integral_group_scheme.hensel_lift_transcendence

variable {K F M M' : intermediate_field_Q_galois_automorphisms_alg_closure} {A : proper_integral_group_object_etale_derivations_galois_spectrum K} {B : proper_integral_group_object_etale_derivations_galois_spectrum F} {e : alg_closure_Q →+* ℂ} {ε : ℚ →
    alg_closure_Q} {g g' : ℕ}
  {Ω : Matrix (Fin g) (Fin g) ℂ} {Ω' : Matrix (Fin g') (Fin g') ℂ}

abbrev extract_abelian_variety_from_morphism (A : proper_integral_group_obj K) : proper_integral_group_object_etale_derivations_galois_spectrum K := ⟨A.X, A.grp, A.proper, A.integral⟩

end multivariate_polynomial_homogeneous.proper_integral_group_scheme.hensel_lift_transcendence

end

end

section
open multivariate_polynomial_homogeneous.galois_automorphisms_alg_closure multivariate_polynomial_homogeneous.gaussian_sum_identities
open Matrix Filter Topology CategoryTheory AlgebraicGeometry
noncomputable section
namespace multivariate_polynomial_homogeneous.proper_integral_group_scheme.hensel_lift_transcendence

variable {K F M M' : intermediate_field_Q_galois_automorphisms_alg_closure} {A : proper_integral_group_object_etale_derivations_galois_spectrum K} {B : proper_integral_group_object_etale_derivations_galois_spectrum F} {e : alg_closure_Q →+* ℂ} {ε : ℚ →
    alg_closure_Q} {g g' : ℕ}
  {Ω : Matrix (Fin g) (Fin g) ℂ} {Ω' : Matrix (Fin g') (Fin g') ℂ}
    {j : phase_space_pair (Fin g) →+ abelian_variety_eval A e}
  {j' : phase_space_pair (Fin g') →+ abelian_variety_eval B e} {X : shimura_data_gaussian_sum_identities M e ε (Fin g)}
    {Y : shimura_data_gaussian_sum_identities M' e ε (Fin g')}
  {π : rational_pair_type (Fin g) →+ height_one_spectrum_adic A} {π' : rational_pair_type (Fin g') →+ height_one_spectrum_adic B}

theorem period_map_torsion (h : is_good_period_map A X π) (a) :
    ∃ n : ℕ, n ≠ 0 ∧ n • π a = 0 := by
  obtain ⟨m, m0, k⟩ := h.ker.2
  obtain ⟨n, n0, l⟩ := lattice_scaling_exists a
  exact ⟨m * n, mul_ne_zero m0 n0, by rw [← map_nsmul, mul_smul, k _ l]⟩

end multivariate_polynomial_homogeneous.proper_integral_group_scheme.hensel_lift_transcendence

end

end

end

section

section
open multivariate_polynomial_homogeneous.galois_automorphisms_alg_closure multivariate_polynomial_homogeneous.gaussian_sum_identities
open Matrix Filter Topology CategoryTheory AlgebraicGeometry
noncomputable section
namespace multivariate_polynomial_homogeneous.proper_integral_group_scheme.hensel_lift_transcendence

variable {K F M M' : intermediate_field_Q_galois_automorphisms_alg_closure} {A : proper_integral_group_object_etale_derivations_galois_spectrum K} {B : proper_integral_group_object_etale_derivations_galois_spectrum F} {e : alg_closure_Q →+* ℂ} {ε : ℚ →
    alg_closure_Q} {g g' : ℕ}
  {Ω : Matrix (Fin g) (Fin g) ℂ} {Ω' : Matrix (Fin g') (Fin g') ℂ}
    {j : phase_space_pair (Fin g) →+ abelian_variety_eval A e}
  {j' : phase_space_pair (Fin g') →+ abelian_variety_eval B e} {X : shimura_data_gaussian_sum_identities M e ε (Fin g)}
    {Y : shimura_data_gaussian_sum_identities M' e ε (Fin g')}
  {π : rational_pair_type (Fin g) →+ height_one_spectrum_adic A} {π' : rational_pair_type (Fin g') →+ height_one_spectrum_adic B}
section
open Limits MonObj

private theorem lift_through_open_immersion_abelian_variety_period_torsor {Z : Scheme.{0}} (y : Spec (.of ℂ) ⟶ Z)
    {R : CommRingCat.{0}} (θ : Spec R ⟶ Z)
    [IsOpenImmersion θ] (h : y (IsLocalRing.closedPoint ℂ) ∈ Set.range θ) :
    ∃ w : R →+* ℂ, y = spec_map_of_ring_hom_etale_derivations_galois_spectrum w ≫ θ := by
  obtain ⟨w, hw⟩ := Spec.map_surjective (IsOpenImmersion.lift θ y (by
    rintro _ ⟨x, rfl⟩
    rwa [Subsingleton.elim x (IsLocalRing.closedPoint ℂ)]))
  exact ⟨w.hom, by
    rw [spec_map_of_ring_hom_etale_derivations_galois_spectrum, CommRingCat.ofHom_hom, hw]; exact (IsOpenImmersion.lift_fac _ _ _).symm⟩

private theorem spec_map_injective_abelian_variety_period_torsor {R S : Type} [CommRing R] [CommRing S] {a b : R →+* S}
    (h : spec_map_of_ring_hom_etale_derivations_galois_spectrum a = spec_map_of_ring_hom_etale_derivations_galois_spectrum b) :
    a = b := congrArg CommRingCat.Hom.hom (Spec.map_injective h)

private theorem spec_field_map_epi {L : Type} [Field L] (i : L →+* ℂ) : Epi (spec_map_of_ring_hom_etale_derivations_galois_spectrum i) := by
  have : Flat (spec_map_of_ring_hom_etale_derivations_galois_spectrum i) := by
    rw [HasRingHomProperty.Spec_iff (P := @Flat)]
    let _ := i.toAlgebra
    exact (inferInstance : Module.Flat L ℂ)
  have : Surjective (spec_map_of_ring_hom_etale_derivations_galois_spectrum i) :=
    ⟨fun x => ⟨IsLocalRing.closedPoint ℂ, Subsingleton.elim _ _⟩⟩
  exact Flat.epi_of_flat_of_surjective _

private theorem descent_along_field_embedding {Z : Scheme.{0}} {L : Type} [Field L]
    (i : L →+* ℂ)
    (y : Spec (.of ℂ) ⟶ Z)
    (h : ∀ σ : RingAut ℂ, (∀ z, σ (i z) = i z) → spec_map_of_ring_hom_etale_derivations_galois_spectrum (σ : ℂ →+* ℂ) ≫ y = y) :
    ∃ y₀ : Spec (.of L) ⟶ Z, spec_map_of_ring_hom_etale_derivations_galois_spectrum i ≫ y₀ = y := by
  obtain ⟨R, θ, _, hy, -⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (U := ⊤) (x := y (IsLocalRing.closedPoint ℂ)) trivial
  obtain ⟨w, rfl⟩ := lift_through_open_immersion_abelian_variety_period_torsor y θ hy
  have m : ∀ r, w r ∈ i.fieldRange := fun r => by
    simpa using fixed_subfield_power_frobenius 1 i.fieldRange (x := w r) fun σ hσ => by
      have := h σ fun z => hσ _ ⟨z, rfl⟩
      rw [← Category.assoc, cancel_mono, spec_map_comp_etale_derivations_galois_spectrum] at this
      exact RingHom.congr_fun (spec_map_injective_abelian_variety_period_torsor this) r
  refine ⟨spec_map_of_ring_hom_etale_derivations_galois_spectrum ((i.rangeRestrictFieldEquiv.symm : _ →+* L).comp (w.codRestrict _ m)) ≫ θ,
    ?_⟩
  rw [← Category.assoc, spec_map_comp_etale_derivations_galois_spectrum]
  exact congrArg (spec_map_of_ring_hom_etale_derivations_galois_spectrum · ≫ θ) (RingHom.ext fun r =>
    congrArg Subtype.val (i.rangeRestrictFieldEquiv.apply_symm_apply ⟨_, m r⟩))

private theorem function_field_dominant_lift {W : Scheme.{0}} [IsIntegral W]
    (t : W ⟶ Spec (.of alg_closure_Q))
    [LocallyOfFiniteType t]
    (e : alg_closure_Q →+* ℂ) : ∃ i : W.functionField →+* ℂ,
      (spec_map_of_ring_hom_etale_derivations_galois_spectrum i ≫ W.fromSpecStalk _) ≫ t = spec_map_of_ring_hom_etale_derivations_galois_spectrum e ∧
        IsDominant (spec_map_of_ring_hom_etale_derivations_galois_spectrum i ≫ W.fromSpecStalk _) ∧
      ∀ ξ : Spec (.of ℂ) ⟶ W, IsDominant ξ →
        ∃ σ : RingAut ℂ, spec_map_of_ring_hom_etale_derivations_galois_spectrum (σ : ℂ →+* ℂ) ≫ spec_map_of_ring_hom_etale_derivations_galois_spectrum i ≫ W.fromSpecStalk _ = ξ := by
  have := algebraic_closure_of_rationals_is_countable_galois_automorphisms_alg_closure
  have : Countable W.functionField := by
    obtain ⟨_, ⟨U, hU, rfl⟩, x, -⟩ := W.isBasis_affineOpens.exists_subset_of_mem_open
      (Set.mem_univ (genericPoint W)) isOpen_univ
    have : Nonempty U := ⟨⟨_, x⟩⟩
    have := functionField_isFractionRing_of_isAffineOpen W U hU
    have k := t.finiteType_appLE (U := ⊤) (isAffineOpen_top _) hU le_top
    have : Countable Γ(Spec (.of alg_closure_Q), ⊤) :=
      (Scheme.ΓSpecIso (.of alg_closure_Q)).commRingCatIsoToRingEquiv.injective.countable
    let _ := (t.appLE ⊤ U le_top).hom.toAlgebra
    obtain ⟨n, p, hp⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.1 k
    have : Countable (MvPolynomial (Fin n) Γ(Spec (.of alg_closure_Q), ⊤)) :=
      Cardinal.mk_le_aleph0_iff.1
      (MvPolynomial.cardinalMk_le_max.trans (by simp [Cardinal.natCast_lt_aleph0.le]))
    have := hp.countable
    exact Function.Surjective.countable (f := fun q : Γ(W, U) × Γ(W, U) =>
      algebraMap _ W.functionField q.1 / algebraMap _ _ q.2) fun z =>
        let ⟨a, b, _, c⟩ := IsFractionRing.div_surjective (A := Γ(W, U)) z; ⟨(a, b), c⟩
  obtain ⟨a, ha⟩ := Spec.map_surjective (W.fromSpecStalk (genericPoint W) ≫ t)
  obtain ⟨L, _, _, e', f, r, h1, h2, h3⟩ := factorization_through_alg_closed_field_v2 e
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
    exact spec_map_comp_etale_derivations_galois_spectrum (r.comp i₀) a.hom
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
    obtain ⟨σ, hσ⟩ := complex_automorphism_extending_embedding_v2 (L := W.functionField) (r.comp i₀) b.hom
    refine ⟨σ, ?_⟩
    rw [← Category.assoc, spec_map_comp_etale_derivations_galois_spectrum, ← hb]
    exact congrArg (spec_map_of_ring_hom_etale_derivations_galois_spectrum · ≫ _) (RingHom.ext (g := b.hom) hσ)

private theorem glue_morphisms_open_cover {W Z S T : Scheme.{0}} [AlgebraicGeometry.IsReduced W]
    (C : W.OpenCover)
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

def over_category_morphism_from_point_abelian_variety_period_torsor {T : Scheme.{0}} (t : T ⟶ Spec (.of alg_closure_Q)) (P : height_one_spectrum_adic A) :
    Over.mk (t ≫ spec_map_of_ring_hom_etale_derivations_galois_spectrum (algebraMap K alg_closure_Q)) ⟶ A.X :=
  (Over.homMk t rfl : _ ⟶ over_category_object_from_ring_hom (algebraMap K alg_closure_Q)) ≫ P.to_monoid_hom

private theorem over_category_addition_compat_abelian_variety_period_torsor {T : Scheme.{0}} {t : T ⟶ Spec (.of alg_closure_Q)} {R : Type}
    [CommRing R] {c : alg_closure_Q →+* R}
    {s : Spec (.of R) ⟶ T} (hs : s ≫ t = spec_map_of_ring_hom_etale_derivations_galois_spectrum c) {a}
      (ha : c.comp (algebraMap K alg_closure_Q) = a)
    (x : Over.mk (t ≫ spec_map_of_ring_hom_etale_derivations_galois_spectrum (algebraMap K alg_closure_Q)) ⟶ A.X) {Q : additive_monoid_hom_to_obj A a}
      (h : s ≫ x.left = Q.to_left_component)
    (P : height_one_spectrum_adic A) :
      s ≫ (x * over_category_morphism_from_point_abelian_variety_period_torsor t P).left = (Q + additive_monoid_hom_to_obj.points_map_galois_scheme_definitions A c ha P).to_left_component := by
  have := MonObj.comp_mul (over_morphism_from_compatible_map t ha s hs) x (over_category_morphism_from_point_abelian_variety_period_torsor t P)
  rw [show over_morphism_from_compatible_map t ha s hs ≫ x = Q.to_monoid_hom from Over.OverMorphism.ext h,
    show over_morphism_from_compatible_map t ha s hs ≫ over_category_morphism_from_point_abelian_variety_period_torsor t P = (additive_monoid_hom_to_obj.points_map_galois_scheme_definitions A c ha P).to_monoid_hom
      from Over.OverMorphism.ext
      ((Category.assoc s t P.to_left_component).symm.trans (congrArg (· ≫ P.to_left_component) hs))] at this
  exact congrArg CommaMorphism.left this

private theorem base_change_id_eq_self (P : height_one_spectrum_adic A) :
    additive_monoid_hom_to_obj.points_map_galois_scheme_definitions A (RingHom.id alg_closure_Q) (ring_hom_id_comp_algebra_map K) P = P :=
  additive_monoid_hom_to_obj.ext ((congrArg (· ≫ P.to_left_component) (spec_map_id_is_identity alg_closure_Q)).trans
    (Category.id_comp _))

def torsor_translation (P : height_one_spectrum_adic A) : geometric_fiber_over_algebraic_closure A ⟶ geometric_fiber_over_algebraic_closure A :=
  pullback.lift ((Over.homMk (pullback.fst _ _) pullback.condition * over_category_morphism_from_point_abelian_variety_period_torsor
    (pullback.snd _ _) P :
    Over.mk (_ ≫ _) ⟶ A.X).left) (pullback.snd _ _) (Over.w _)

@[reassoc] theorem torsor_translation_snd_compat (P : height_one_spectrum_adic A) :
    torsor_translation P ≫ pullback.snd _ _ = pullback.snd _ _ :=
  pullback.lift_snd _ _ _

@[reassoc] theorem torsor_translation_base_change_add {R : Type} [CommRing R] {c : alg_closure_Q →+* R} {a}
    (ha : c.comp (algebraMap K alg_closure_Q) = a) (Q : additive_monoid_hom_to_obj A a) (P : height_one_spectrum_adic A) :
    lift_to_geometric_fiber c ha Q ≫ torsor_translation P = lift_to_geometric_fiber c ha (Q + additive_monoid_hom_to_obj.points_map_galois_scheme_definitions A c ha P) :=
      pullback.hom_ext
  (by rw [Category.assoc, torsor_translation, pullback.lift_fst, lift_fst_projection]
      exact over_category_addition_compat_abelian_variety_period_torsor (lift_snd_projection _ _ _) ha _ (lift_fst_projection _ _ _) P)
  (by rw [Category.assoc, torsor_translation_snd_compat, lift_snd_projection, lift_snd_projection])

private theorem torsor_translation_inverse {P Q : height_one_spectrum_adic A} (h : P + Q = 0) :
    torsor_translation P ≫ torsor_translation Q = 𝟙 _ := pullback.hom_ext
  (morphism_equality_on_fiber_points (by
    simp only [Category.assoc, pullback.condition, torsor_translation_snd_compat_assoc, Category.id_comp])
    fun R => by
      rw [Category.assoc, torsor_translation_base_change_add_assoc, torsor_translation_base_change_add_assoc, add_assoc,
        ← map_add, h, map_zero, add_zero,
        Category.id_comp])
  (by rw [Category.assoc, torsor_translation_snd_compat, torsor_translation_snd_compat, Category.id_comp])

instance (P : height_one_spectrum_adic A) : IsIso (torsor_translation P) :=
  ⟨torsor_translation (-P), torsor_translation_inverse (add_neg_cancel P),
    torsor_translation_inverse (neg_add_cancel P)⟩

private theorem torsor_point_factorization {R : Type} [CommRing R] {c : alg_closure_Q →+* R} {a}
    (ha : c.comp (algebraMap K alg_closure_Q) = a)
    {s : Spec (.of R) ⟶ geometric_fiber_over_algebraic_closure A} (hs : s ≫ pullback.snd _ _ = spec_map_of_ring_hom_etale_derivations_galois_spectrum c) :
      ∃ Q, s = lift_to_geometric_fiber c ha Q :=
  ⟨spec_map_to_fiber_point (s ≫ pullback.fst _ _) (by
    rw [Category.assoc, pullback.condition, reassoc_of% hs, spec_map_comp_etale_derivations_galois_spectrum, ha]),
    pullback.hom_ext (by rw [lift_fst_projection]; rfl) (by rw [lift_snd_projection, hs])⟩

theorem equivariant_map_lift_to_torsor_hom (f : abelian_variety_eval A e →+ abelian_variety_eval B e)
    (h : ∀ (σ : RingAut ℂ) (k : ∀ z, σ (e z) = e z) Q,
    f (galois_twist_eval A (fun z _ => k z) Q) = galois_twist_eval B (fun z _ => k z) (f Q)) :
    ∃ φ : height_one_spectrum_adic A →+ height_one_spectrum_adic B, compatible_morphism_def φ ∧ ∀ P,
      additive_monoid_hom_to_obj.points_map_galois_scheme_definitions B e rfl (φ P) = f (additive_monoid_hom_to_obj.points_map_galois_scheme_definitions A e rfl P) := by
  have := spec_field_map_epi e
  choose φ hφ using fun P : height_one_spectrum_adic A => show ∃ R,
    additive_monoid_hom_to_obj.points_map_galois_scheme_definitions B e rfl R = f (additive_monoid_hom_to_obj.points_map_galois_scheme_definitions A e rfl P) by
    obtain ⟨y, hy⟩ :=
      descent_along_field_embedding e (f (additive_monoid_hom_to_obj.points_map_galois_scheme_definitions A e rfl P)).to_left_component fun σ
      k => congrArg additive_monoid_hom_to_obj.to_left_component
      ((h σ k _).symm.trans (congrArg f (base_change_compatibility_abelian_variety_period_torsor (RingHom.ext k) _ _ rfl P)))
    exact ⟨spec_map_to_fiber_point y (by
      rw [← cancel_epi (spec_map_of_ring_hom_etale_derivations_galois_spectrum e), reassoc_of% hy, polarization_base_change,
        spec_map_comp_etale_derivations_galois_spectrum]),
      additive_monoid_hom_to_obj.ext hy⟩
  let φ' := AddMonoidHom.mk' φ fun P Q => base_change_map_injective B e rfl (by
    simp only [hφ, map_add])
  refine ⟨φ', ?_, hφ⟩
  obtain ⟨i, choice_I2_lower_bound, choice_alpha_exponential_bound, choice_lower_bound⟩ := function_field_dominant_lift (pullback.snd _ _ : geometric_fiber_over_algebraic_closure A ⟶ _) e
  obtain ⟨Q, hQ⟩ := torsor_point_factorization rfl choice_I2_lower_bound
  have mv : ∀ (σ : RingAut ℂ) R,
    spec_map_of_ring_hom_etale_derivations_galois_spectrum (σ : ℂ →+* ℂ) ≫ lift_to_geometric_fiber e rfl Q = lift_to_geometric_fiber e rfl R →
      spec_map_of_ring_hom_etale_derivations_galois_spectrum (σ : ℂ →+* ℂ) ≫ (f Q).to_left_component = (f R).to_left_component := fun σ R c => by
    have k := congrArg (· ≫ pullback.snd _ _) c
    have k' := congrArg (· ≫ pullback.fst _ _) c
    simp only [Category.assoc, lift_snd_projection, lift_fst_projection, spec_map_comp_etale_derivations_galois_spectrum] at k k'
    exact congrArg additive_monoid_hom_to_obj.to_left_component
      ((h σ (RingHom.congr_fun (spec_map_injective_abelian_variety_period_torsor k)) Q).symm.trans
      (congrArg f (additive_monoid_hom_to_obj.ext k')))
  obtain ⟨y, hy⟩ := descent_along_field_embedding i (f Q).to_left_component fun σ k => mv σ Q (by
    rw [← hQ, ← Category.assoc, spec_map_comp_etale_derivations_galois_spectrum, RingHom.ext (f := RingHom.comp _ i) k])
  have := spec_field_map_epi i
  obtain ⟨U, hU, ρ, r1, r2⟩ := spread_out_of_isGermInjective'
    ((pullback.snd _ _ : geometric_fiber_over_algebraic_closure A ⟶ _) ≫ spec_map_of_ring_hom_etale_derivations_galois_spectrum (algebraMap F alg_closure_Q)) B.X.hom
      (x := genericPoint _) y
    ((cancel_epi (spec_map_of_ring_hom_etale_derivations_galois_spectrum i)).1 ((Category.assoc _ _ _).symm.trans (by
      rw [hy, polarization_base_change, ← spec_map_comp_etale_derivations_galois_spectrum, ← choice_I2_lower_bound, Category.assoc,
        Category.assoc])))
  obtain ⟨ξ, n1, shift_two⟩ : ∃ ξ : Spec (.of ℂ) ⟶ U, ξ ≫ U.ι = lift_to_geometric_fiber e rfl Q ∧
    ξ ≫ ρ = (f Q).to_left_component :=
    ⟨spec_map_of_ring_hom_etale_derivations_galois_spectrum i ≫ U.fromSpecStalkOfMem _ hU, by
      rw [Category.assoc, Scheme.Opens.fromSpecStalkOfMem_ι]; exact hQ, by
      rw [Category.assoc, ← r1]; exact hy⟩
  rw [hQ] at choice_alpha_exponential_bound choice_lower_bound
  let t := U.ι ≫ (pullback.snd _ _ : geometric_fiber_over_algebraic_closure A ⟶ _)
  let r : Over.mk (t ≫ spec_map_of_ring_hom_etale_derivations_galois_spectrum (algebraMap F alg_closure_Q)) ⟶ B.X :=
    Over.homMk ρ (r2.trans (Category.assoc _ _ _).symm)
  have : JacobsonSpace U := LocallyOfFiniteType.jacobsonSpace t
  have : JacobsonSpace (geometric_fiber_over_algebraic_closure A) :=
    LocallyOfFiniteType.jacobsonSpace (pullback.snd _ _ : geometric_fiber_over_algebraic_closure A ⟶ _)
  obtain ⟨x₀, -, c₀⟩ := nonempty_inter_closedPoints (X := U) (Z := Set.univ) ⟨⟨_, hU⟩, trivial⟩
    isClosed_univ.isLocallyClosed
  obtain ⟨s, hs⟩ : ∃ s, s ≫ t = spec_map_of_ring_hom_etale_derivations_galois_spectrum (RingHom.id alg_closure_Q) :=
    ⟨_, (pointOfClosedPoint_comp t x₀ c₀).trans (spec_map_id_is_identity alg_closure_Q).symm⟩
  obtain ⟨P₀, h₀⟩ :=
    torsor_point_factorization (ring_hom_id_comp_algebra_map K) ((Category.assoc _ _ _).trans hs)
  have st : ∀ P, s ≫ U.ι ≫ torsor_translation (P - P₀) = lift_to_geometric_fiber _ (ring_hom_id_comp_algebra_map K) P :=
    fun P => by
    rw [reassoc_of% h₀, torsor_translation_base_change_add, base_change_id_eq_self, add_sub_cancel]
  let R₀ : height_one_spectrum_adic B := point_to_fiber (over_morphism_from_compatible_map t (ring_hom_id_comp_algebra_map F) s hs ≫ r)
  let C : (geometric_fiber_over_algebraic_closure A).OpenCover := Scheme.Cover.mkOfCovers (height_one_spectrum_adic A) (fun _ => U)
    (fun P => U.ι ≫ torsor_translation (P - P₀)) (fun x => by
      by_contra c
      obtain ⟨z, derivation_pair_in_closure, total_scale⟩ := nonempty_inter_closedPoints
        (Z := (⋃ P, Set.range (U.ι ≫ torsor_translation (P - P₀)))ᶜ) ⟨x, by simpa using c⟩
        (isOpen_iUnion fun P => IsOpenImmersion.isOpen_range _).isClosed_compl.isLocallyClosed
      obtain ⟨P, hP⟩ := torsor_point_factorization (ring_hom_id_comp_algebra_map K)
        ((pointOfClosedPoint_comp (pullback.snd _ _ : geometric_fiber_over_algebraic_closure A ⟶ _) z total_scale).trans
          (spec_map_id_is_identity alg_closure_Q).symm)
      refine derivation_pair_in_closure (Set.mem_iUnion.2 ⟨P, s (IsLocalRing.closedPoint alg_closure_Q), ?_⟩)
      refine (Scheme.Hom.comp_apply _ _ _).symm.trans ?_
      rw [st, ← hP]
      exact pointOfClosedPoint_apply ..) fun _ => inferInstance
  choose ζ derivation_pair_in_closure total_scale using fun P : height_one_spectrum_adic A => show ∃ ζ : Spec (.of ℂ) ⟶ U,
      ζ ≫ U.ι ≫ torsor_translation (P - P₀) = lift_to_geometric_fiber e rfl Q ∧ ζ ≫ (r * over_category_morphism_from_point_abelian_variety_period_torsor t (φ P - R₀)).left =
        (f Q + f (additive_monoid_hom_to_obj.points_map_galois_scheme_definitions A e rfl P₀) - additive_monoid_hom_to_obj.points_map_galois_scheme_definitions B e rfl R₀).to_left_component by
    obtain ⟨σ, hσ⟩ := choice_lower_bound (lift_to_geometric_fiber e rfl Q ≫ torsor_translation (P₀ - P)) inferInstance
    refine ⟨spec_map_of_ring_hom_etale_derivations_galois_spectrum (σ : ℂ →+* ℂ) ≫ ξ, by
      rw [Category.assoc, reassoc_of% n1, reassoc_of% hσ, torsor_translation_inverse (by
        abel), Category.comp_id], ?_⟩
    rw [torsor_translation_base_change_add] at hσ
    refine (over_category_addition_compat_abelian_variety_period_torsor (c := e) (by
      rw [Category.assoc, reassoc_of% n1, reassoc_of% hσ, lift_snd_projection]) rfl r
      ((Category.assoc _ _ _).trans ((congrArg _ shift_two).trans (mv σ _ hσ))) _).trans (congrArg _ ?_)
    simp only [map_add, map_sub, hφ]
    abel
  obtain ⟨G, g1, g2⟩ :=
    glue_morphisms_open_cover C (fun P => (r * over_category_morphism_from_point_abelian_variety_period_torsor t (φ P - R₀)).left) (p := B.X.hom)
    (q := pullback.snd _ _ ≫ spec_map_of_ring_hom_etale_derivations_galois_spectrum (algebraMap F alg_closure_Q)) (fun P => (Over.w _).trans (by
      change (U.ι ≫ _) ≫ _ = (U.ι ≫ torsor_translation _) ≫ _
      rw [Category.assoc, Category.assoc, torsor_translation_snd_compat_assoc])) ζ derivation_pair_in_closure total_scale
  refine ⟨G, g1, fun P q q_bracket_bound pm_identity => ?_⟩
  obtain rfl : q = s ≫ U.ι ≫ torsor_translation (P - P₀) := (pullback.hom_ext (by rw [q_bracket_bound, lift_fst_projection])
    (by rw [pm_identity, lift_snd_projection, spec_map_id_is_identity])).trans (st P).symm
  refine Eq.trans ?_ ((Category.assoc _ _ _).trans (congrArg (s ≫ ·) (g2 P))).symm
  refine Eq.trans ?_ (over_category_addition_compat_abelian_variety_period_torsor hs (ring_hom_id_comp_algebra_map F) r
    (Q := R₀) rfl _).symm
  rw [base_change_id_eq_self, add_sub_cancel]
  rfl

end

end multivariate_polynomial_homogeneous.proper_integral_group_scheme.hensel_lift_transcendence

end

end

section
open multivariate_polynomial_homogeneous.differentiable_lattice_structure multivariate_polynomial_homogeneous.galois_automorphisms_alg_closure multivariate_polynomial_homogeneous.gaussian_sum_identities
open Matrix Filter Topology CategoryTheory AlgebraicGeometry
noncomputable section
namespace multivariate_polynomial_homogeneous.proper_integral_group_scheme.hensel_lift_transcendence

variable {K F M M' : intermediate_field_Q_galois_automorphisms_alg_closure} {A : proper_integral_group_object_etale_derivations_galois_spectrum K} {B : proper_integral_group_object_etale_derivations_galois_spectrum F} {e : alg_closure_Q →+* ℂ} {ε : ℚ →
    alg_closure_Q} {g g' : ℕ}
  {Ω : Matrix (Fin g) (Fin g) ℂ} {Ω' : Matrix (Fin g') (Fin g') ℂ}
    {j : phase_space_pair (Fin g) →+ abelian_variety_eval A e}
  {j' : phase_space_pair (Fin g') →+ abelian_variety_eval B e} {X : shimura_data_gaussian_sum_identities M e ε (Fin g)}
    {Y : shimura_data_gaussian_sum_identities M' e ε (Fin g')}
  {π : rational_pair_type (Fin g) →+ height_one_spectrum_adic A} {π' : rational_pair_type (Fin g') →+ height_one_spectrum_adic B}

theorem torsor_hom_vanishing_on_finite_order {φ : height_one_spectrum_adic A →+ height_one_spectrum_adic B}
    (k : compatible_morphism_def φ)
    (z : ∀ P, IsOfFinAddOrder P → φ P = 0) : φ = 0 := by
  have : Algebra.IsAlgebraic ℚ alg_closure_Q := AlgebraicClosure.isAlgebraic ℚ
  let e : alg_closure_Q →+* ℂ := (IsAlgClosed.lift : alg_closure_Q →ₐ[ℚ] ℂ).toRingHom
  obtain ⟨a⟩ := uniformization_conjecture_etale_derivations_galois_spectrum_3 K A
  obtain ⟨b⟩ := uniformization_conjecture_etale_derivations_galois_spectrum_3 F B
  obtain ⟨u, hu⟩ := a.exp (e.comp (algebraMap K alg_closure_Q))
  obtain ⟨v, boolean_component_weight⟩ := b.exp (e.comp (algebraMap F alg_closure_Q))
  obtain ⟨J, left_kernel_of_one_minus_eps⟩ := exists_matrix_intertwining_periods k a b
  replace left_kernel_of_one_minus_eps := left_kernel_of_one_minus_eps e _ _ rfl rfl u v hu boolean_component_weight
  have d := (uniformization_kernel_dense_etale_derivations_galois_spectrum_3 _ _ _ _ _ _ boolean_component_weight).1
  have l := linear_map_vanishes_on_dense_kernel (uniformization_kernel_dense_etale_derivations_galois_spectrum_3 _ _ _ _ _ _ hu).2 (u' := v)
    (inf_principal_eq_bot.1 (discreteTopology_subtype_iff.1 d 0 v.ker.zero_mem))
    (L := (J.map e).mulVecLin) fun x q => by
      obtain ⟨m, m₀, q⟩ := q.exists_nsmul_eq_zero
      obtain ⟨P, hP⟩ :=
        torsion_element_lifts_etale_derivations_galois_spectrum
        (conclusion_from_main_torsion_cardinality torsion_surjective_and_cardinality) rfl m₀.ne' q
      rw [mulVecLin_apply, ← left_kernel_of_one_minus_eps, ← hP, base_change_commutes_with_phi, z P, map_zero]
      refine isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨m, m₀, base_change_map_injective A e rfl ?_⟩
      rw [map_nsmul, hP, q, map_zero]
  refine AddMonoidHom.ext fun P => base_change_map_injective B e rfl ?_
  obtain ⟨x, hx⟩ := hu.surj (additive_monoid_hom_to_obj.points_map_galois_scheme_definitions A e rfl P)
  rw [← base_change_commutes_with_phi k rfl rfl, ← hx, left_kernel_of_one_minus_eps, ← mulVecLin_apply, l]
  simp

end multivariate_polynomial_homogeneous.proper_integral_group_scheme.hensel_lift_transcendence

end

end

end
