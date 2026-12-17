import Proofs.proportional_stability_cover

namespace vanishing_ideal_cone_geometry

open CategoryTheory AlgebraicGeometry Limits MvPolynomial galois_stabilizer_arithmetic axiom_bundle
namespace affine_scheme_evaluation

variable {R S : Type} [CommRing R] [CommRing S] {Y : Scheme.{0}} {U : Y.Opens} {P Q : Spec (.of R) ⟶ Y}

noncomputable def scheme_section_ring_hom (h : ⊤ ≤ P ⁻¹ᵁ U) : Γ(Y, U) →+* R :=
  (P.appLE U ⊤ h ≫ (Scheme.ΓSpecIso (.of R)).hom).hom

theorem ev_eq_z (h : ⊤ ≤ P ⁻¹ᵁ U) (s) : ev P U s = scheme_section_ring_hom h s := dif_pos h

theorem ev_naturality_x (h : ⊤ ≤ P ⁻¹ᵁ U) (w : R →+* S) :
    ⊤ ≤ (spec_map_of_ring_hom_abelian_variety_classification w ≫ P) ⁻¹ᵁ U ∧ ∀ s, ev (spec_map_of_ring_hom_abelian_variety_classification w ≫ P) U s = w (ev P U s) := by
  have h' : ⊤ ≤ (spec_map_of_ring_hom_abelian_variety_classification w ≫ P) ⁻¹ᵁ U := fun x _ => h (Set.mem_univ (spec_map_of_ring_hom_abelian_variety_classification w x))
  refine ⟨h', fun s => ?_⟩
  rw [ev, ev, dif_pos h, dif_pos h', ← Scheme.Hom.appLE_comp_appLE (spec_map_of_ring_hom_abelian_variety_classification w) P U ⊤ ⊤ h le_rfl]
  exact congrArg (fun f => f.hom (P.appLE U ⊤ h s))
    (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom w))

theorem rep (hU : IsAffineOpen U) (h : ⊤ ≤ P ⁻¹ᵁ U) : spec_map_of_ring_hom_abelian_variety_classification (scheme_section_ring_hom h) ≫ hU.fromSpec = P := by
  have := IsAffineOpen.SpecMap_appLE_fromSpec P hU (isAffineOpen_top _) h
  rw [IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv] at this
  change Spec.map (P.appLE U ⊤ h ≫ (Scheme.ΓSpecIso (.of R)).hom) ≫ _ = _
  rw [Spec.map_comp, Category.assoc, this, ← Category.assoc, ← Spec.map_comp, Iso.inv_hom_id,
    Spec.map_id, Category.id_comp]

theorem ext (hU : IsAffineOpen U) (h : ⊤ ≤ P ⁻¹ᵁ U) (h' : ⊤ ≤ Q ⁻¹ᵁ U)
    (e : ∀ s, ev P U s = ev Q U s) : P = Q := by
  rw [← rep hU h, ← rep hU h', show scheme_section_ring_hom h = scheme_section_ring_hom h' from RingHom.ext fun s => by
    rw [← ev_eq_z, ← ev_eq_z, e]]

theorem ring_hom_to_spec_construction (hU : IsAffineOpen U) (φ : Γ(Y, U) →+* R) :
    ⊤ ≤ (spec_map_of_ring_hom_abelian_variety_classification φ ≫ hU.fromSpec) ⁻¹ᵁ U ∧ ∀ s, ev (spec_map_of_ring_hom_abelian_variety_classification φ ≫ hU.fromSpec) U s = φ s := by
  have h : ⊤ ≤ (spec_map_of_ring_hom_abelian_variety_classification φ ≫ hU.fromSpec) ⁻¹ᵁ U := by
    rw [Scheme.Hom.comp_preimage, hU.fromSpec_preimage_self]
    exact le_rfl
  refine ⟨h, fun s => ?_⟩
  have := Spec.map_injective ((cancel_mono hU.fromSpec).1 (rep hU h))
  rw [ev_eq_z h]
  exact congrArg (fun f => f.hom s) this

theorem isUnit_iff_nonvanishing (h : ⊤ ≤ P ⁻¹ᵁ U) (s : Γ(Y, U)) :
    ⊤ ≤ P ⁻¹ᵁ Y.basicOpen s ↔ IsUnit (ev P U s) := by
  have := Scheme.basicOpen_appLE P ⊤ U h s
  rw [top_inf_eq, basicOpen_eq_of_affine'] at this
  rw [← this, ev, dif_pos h]
  generalize (Scheme.ΓSpecIso (.of R)).hom (P.appLE U ⊤ h s) = r
  refine ⟨fun k => by_contra fun n => ?_,
    fun k p _ m => p.2.ne_top (Ideal.eq_top_of_isUnit_mem _ m k)⟩
  obtain ⟨I, hI, m⟩ := exists_max_ideal_of_mem_nonunits n
  exact k (Set.mem_univ (⟨I, hI.isPrime⟩ : PrimeSpectrum R)) m

end affine_scheme_evaluation

open affine_scheme_evaluation
variable {K : Type} [Field K] {X : Over (Spec (.of K))} {ι : Type} (c : affine_cover_data_vanishing_ideal_cone_geometry X ι)

theorem affine_cover_data_vanishing_ideal_cone_geometry.local_ring_point_factorization_exists {R : Type} [CommRing R] [IsLocalRing R] (P : Spec (.of R) ⟶ X.left) :
    ∃ x, c.tale_point_data P x := by
  have : P (IsLocalRing.closedPoint R) ∈ ⨆ j, c.U j := by rw [c.cover]; trivial
  obtain ⟨j, hj⟩ := TopologicalSpace.Opens.mem_iSup.1 this
  have h := (Scheme.preimage_eq_top_of_closedPoint_mem P hj).ge
  have e : ev P (c.U j) (c.t j j) = 1 := by rw [c.one, ev_eq_z h, map_one]
  exact ⟨fun i => ev P (c.U j) (c.t j i), j, h, by simp [e], fun i => by simp [e]⟩

theorem affine_cover_data_vanishing_ideal_cone_geometry.tale_point_data.fin2_decompose {R : Type} [CommRing R] {P : Spec (.of R) ⟶ X.left} {x : ι → R}
    (h : c.tale_point_data P x) (j : ι) : (⊤ ≤ P ⁻¹ᵁ c.U j ↔ IsUnit (x j)) ∧
      (IsUnit (x j) → ∀ i, x i = x j * ev P (c.U j) (c.t j i)) := by
  obtain ⟨k, h1, h2, h3⟩ := h
  have e : ⊤ ≤ P ⁻¹ᵁ c.U j ↔ IsUnit (x j) := by
    rw [h3 j, IsUnit.mul_iff, and_iff_right h2, ← isUnit_iff_nonvanishing h1, ← c.inf, Scheme.Hom.preimage_inf, le_inf_iff,
      and_iff_right h1]
  refine ⟨e, fun u i => ?_⟩
  rw [h3 i, h3 j, c.mul R P j k i (e.2 u) h1, mul_assoc]

theorem affine_cover_data_vanishing_ideal_cone_geometry.tale_point_data.smul {R : Type} [CommRing R] {P : Spec (.of R) ⟶ X.left} {x y : ι → R}
    (h : c.tale_point_data P x) : c.tale_point_data P y ↔ ∃ a : Rˣ, y = a • x := by
  constructor
  · rintro ⟨j, h1, ⟨b, hb⟩, h3⟩
    obtain ⟨nat_index_eq, pair_two_eq_add⟩ := h.fin2_decompose c j
    obtain ⟨a, ha⟩ := nat_index_eq.1 h1
    refine ⟨b * a⁻¹, funext fun i => ?_⟩
    rw [h3 i, Pi.smul_apply, pair_two_eq_add ⟨a, ha⟩ i, ← ha, ← hb, Units.smul_def, smul_eq_mul, Units.val_mul,
      mul_assoc, Units.inv_mul_cancel_left]
  · rintro ⟨a, rfl⟩
    obtain ⟨j, h1, h2, h3⟩ := h
    refine ⟨j, h1, a.isUnit.mul h2, fun i => ?_⟩
    simp only [Pi.smul_apply, Units.smul_def, smul_eq_mul]
    rw [h3 i, mul_assoc]

theorem affine_cover_data_vanishing_ideal_cone_geometry.tale_point_data.map {R R' : Type} [CommRing R] [CommRing R'] (ψ : R →+* R')
    {P : Spec (.of R) ⟶ X.left} {x : ι → R} (h : c.tale_point_data P x) :
    c.tale_point_data (spec_map_of_ring_hom_abelian_variety_classification ψ ≫ P) fun i => ψ (x i) := by
  obtain ⟨j, h1, h2, h3⟩ := h
  obtain ⟨nat_index_eq, pair_two_eq_add⟩ := ev_naturality_x h1 ψ
  exact ⟨j, nat_index_eq, h2.map ψ, fun i => by rw [pair_two_eq_add, ← map_mul, ← h3]⟩

theorem affine_cover_data_vanishing_ideal_cone_geometry.tale_point_data.ext {R : Type} [CommRing R] {e : K →+* R} {P Q : spec e ⟶ X} {x : ι → R}
    (h : c.tale_point_data P.left x) (k : c.tale_point_data Q.left x) : P = Q := by
  obtain ⟨j, h1, h2, h3⟩ := h
  obtain ⟨nat_index_eq, pair_two_eq_add⟩ := k.fin2_decompose c j
  refine Over.OverMorphism.ext (affine_scheme_evaluation.ext (c.regular_add_scalar j) h1 (nat_index_eq.2 h2) fun s => ?_)
  obtain ⟨p, hp⟩ := c.gen j s
  rw [hp R e P h1, hp R e Q (nat_index_eq.2 h2)]
  exact congrArg (eval₂ e · p) (funext fun i => h2.mul_left_cancel ((h3 i).symm.trans (pair_two_eq_add h2 i)))

theorem affine_cover_data_vanishing_ideal_cone_geometry.tale_point_data.subset_lemma {F Ω : Type} [Field F] [Field Ω] (e : K →+* F) (ψ : F →+* Ω)
    {P : spec (ψ.comp e) ⟶ X} {x : ι → F} (h : c.tale_point_data P.left fun i => ψ (x i)) :
    ∃ Q : spec e ⟶ X, c.tale_point_data Q.left x ∧ spec_map_of_ring_hom_abelian_variety_classification ψ ≫ Q.left = P.left := by
  obtain ⟨j, h1, h2, h3⟩ := h
  have e1 : ∀ s, ∃ y, ψ y = scheme_section_ring_hom h1 s := fun s => by
    obtain ⟨p, hp⟩ := c.gen j s
    refine ⟨eval₂ e (fun i => x i / x j) p, ?_⟩
    rw [← ev_eq_z, hp Ω _ P h1, eval₂_comp_left]
    refine congrArg (eval₂ _ · p) (funext fun i => ?_)
    rw [Function.comp_apply, map_div₀, div_eq_iff h2.ne_zero, mul_comm]
    exact h3 i
  choose f hf using e1
  let φ : Γ(X.left, c.U j) →+* F :=
    { toFun := f
      map_one' := ψ.injective (by simp [hf])
      map_mul' a b := ψ.injective (by simp [hf])
      map_zero' := ψ.injective (by simp [hf])
      map_add' a b := ψ.injective (by simp [hf]) }
  obtain ⟨nat_index_eq, pair_two_eq_add⟩ := ring_hom_to_spec_construction (c.regular_add_scalar j) φ
  have e2 : spec_map_of_ring_hom_abelian_variety_classification ψ ≫ spec_map_of_ring_hom_abelian_variety_classification φ ≫ (c.regular_add_scalar j).fromSpec = P.left := by
    rw [← rep (c.regular_add_scalar j) h1, show scheme_section_ring_hom h1 = ψ.comp φ from RingHom.ext fun s => (hf s).symm,
      ← Category.assoc]
    exact congrArg (· ≫ _) (Spec.map_comp (CommRingCat.ofHom φ) (CommRingCat.ofHom ψ)).symm
  refine ⟨Over.homMk (spec_map_of_ring_hom_abelian_variety_classification φ ≫ (c.regular_add_scalar j).fromSpec) ?_, ⟨j, nat_index_eq, ?_, fun i => ψ.injective ?_⟩, e2⟩
  · obtain ⟨g, hg⟩ := Spec.map_surjective ((spec_map_of_ring_hom_abelian_variety_classification φ ≫ (c.regular_add_scalar j).fromSpec) ≫ X.hom)
    have phi_preserves_sum_condition : Spec.map (g ≫ CommRingCat.ofHom ψ) = spec_map_of_ring_hom_abelian_variety_classification (ψ.comp e) := by
      rw [Spec.map_comp, hg, ← Category.assoc]
      exact (congrArg (· ≫ X.hom) e2).trans (Over.w P)
    have bounded_rational_projection_from_linear_map : g = CommRingCat.ofHom e := CommRingCat.hom_ext (RingHom.ext fun a =>
      ψ.injective (congrArg (fun f => f.hom a) (Spec.map_injective phi_preserves_sum_condition)))
    exact hg.symm.trans (congrArg Spec.map bounded_rational_projection_from_linear_map)
  · exact Ne.isUnit fun m => h2.ne_zero (by simp [m])
  · refine (h3 i).trans ?_
    rw [map_mul, ev_eq_z h1, ← hf]
    exact congrArg (fun a => ψ (x j) * ψ a) (pair_two_eq_add _).symm

theorem main_conclusion {Ω : Type} [Field Ω] [IsAlgClosed Ω] (e : K →+* Ω) (T : Over (Spec (.of K)))
    [LocallyOfFiniteType T.hom] : n_fibering_set (Set.range fun P : spec e ⟶ T => P.left) := by
  intro C V hC hV h
  have : JacobsonSpace T.left := LocallyOfFiniteType.jacobsonSpace T.hom
  obtain ⟨x, h1, hx⟩ := nonempty_inter_closedPoints h (hC.isLocallyClosed.inter hV.isLocallyClosed)
  have : IsFinite (T.left.fromSpecResidueField x ≫ T.hom) := by
    have := isClosed_singleton_iff_isClosedImmersion.1 hx
    rw [isFinite_iff_locallyOfFiniteType_of_jacobsonSpace]
    infer_instance
  obtain ⟨g, hg⟩ := Spec.map_surjective (T.left.fromSpecResidueField x ≫ T.hom)
  have i : g.hom.IsIntegral := by
    rw [← IsIntegralHom.SpecMap_iff, hg]
    infer_instance
  let _ := g.hom.toAlgebra
  let _ := e.toAlgebra
  have : Algebra.IsIntegral K (T.left.residueField x) := ⟨i⟩
  let l : T.left.residueField x →ₐ[K] Ω := IsAlgClosed.lift
  refine ⟨_, ⟨Over.homMk (spec_map_of_ring_hom_abelian_variety_classification l.toRingHom ≫ T.left.fromSpecResidueField x) ?_, rfl⟩, ?_⟩
  · rw [Category.assoc, ← hg]
    exact (Spec.map_comp _ _).symm.trans
      (congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext l.commutes)))
  · rintro _ ⟨y, rfl⟩
    change T.left.fromSpecResidueField x (spec_map_of_ring_hom_abelian_variety_classification l.toRingHom y) ∈ _
    rwa [Scheme.fromSpecResidueField_apply]

end vanishing_ideal_cone_geometry
