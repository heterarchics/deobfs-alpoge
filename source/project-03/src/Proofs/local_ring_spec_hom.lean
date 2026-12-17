import Proofs.spec_frobenius_torsion

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations.neron_group_law_main_theorems

open CategoryTheory AlgebraicGeometry Limits MonObj Function NumberField smooth_frame_approximation_height_bounds

namespace trivial_square_zero_spec

open IsLocalRing

lemma spec_to_equiv_of_local_ring_compat {X : Scheme.{0}} {A B : CommRingCat.{0}} [IsLocalRing A] [IsLocalRing B]
    (π : A ⟶ B) [IsLocalHom π.hom] (f : Spec A ⟶ X) :
    SpecToEquivOfLocalRing X B (Spec.map π ≫ f) =
      ⟨f (closedPoint A), Scheme.stalkClosedPointTo f ≫ π, by
        rw [CommRingCat.hom_comp]; infer_instance⟩ := by
  rw [← Equiv.eq_symm_apply, SpecToEquivOfLocalRing_symm_apply, Spec.map_comp,
    Category.assoc, Scheme.Spec_stalkClosedPointTo_fromSpecStalk]

lemma spec_morphism_injectivity {X : Scheme.{0}} {A B₁ B₂ : CommRingCat.{0}} [IsLocalRing A] [IsLocalRing B₁]
    [IsLocalRing B₂] (π₁ : A ⟶ B₁) (π₂ : A ⟶ B₂) [IsLocalHom π₁.hom] [IsLocalHom π₂.hom]
    (hπ : ∀ a b : A, π₁ a = π₁ b → π₂ a = π₂ b → a = b) {f g : Spec A ⟶ X}
    (h₁ : Spec.map π₁ ≫ f = Spec.map π₁ ≫ g) (h₂ : Spec.map π₂ ≫ f = Spec.map π₂ ≫ g) :
    f = g := by
  have e₁ := congrArg (SpecToEquivOfLocalRing X B₁) h₁
  have e₂ := congrArg (SpecToEquivOfLocalRing X B₂) h₂
  rw [spec_to_equiv_of_local_ring_compat, spec_to_equiv_of_local_ring_compat, SpecToEquivOfLocalRing_eq_iff] at e₁ e₂
  obtain ⟨hx, k₁⟩ := e₁
  obtain ⟨_, k₂⟩ := e₂
  apply (SpecToEquivOfLocalRing X A).injective
  rw [SpecToEquivOfLocalRing_eq_iff]
  refine ⟨hx, ?_⟩
  ext a
  apply hπ
  · have h := congrArg (fun φ => CommRingCat.Hom.hom φ a) k₁
    simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply] at h ⊢
    exact h
  · have h := congrArg (fun φ => CommRingCat.Hom.hom φ a) k₂
    simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply] at h ⊢
    exact h

variable (k K : Type) [CommRing k] [Field K] [Algebra k K]

instance triv_sq_zero_ext_is_local_ring : IsLocalRing (TrivSqZeroExt K (K × K)) :=
  IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun x => by
    simp only [TrivSqZeroExt.isUnit_iff_isUnit_fst, TrivSqZeroExt.fst_sub,
      TrivSqZeroExt.fst_one, isUnit_iff_ne_zero]
    by_cases h : x.fst = 0 <;> simp [h]

abbrev alg_hom_of_linear_map_triv_sq_zero {M N : Type} [AddCommGroup M] [Module K M] [Module Kᵐᵒᵖ M] [IsCentralScalar K M]
    [Module k M] [IsScalarTower k K M] [AddCommGroup N] [Module K N] [Module Kᵐᵒᵖ N]
    [IsCentralScalar K N] [Module k N] [IsScalarTower k K N] (f : M →ₗ[K] N) :
    TrivSqZeroExt K M →ₐ[k] TrivSqZeroExt K N :=
  (TrivSqZeroExt.map f).restrictScalars k

section maps

variable {M N P : Type} [AddCommGroup M] [Module K M] [Module Kᵐᵒᵖ M] [IsCentralScalar K M]
  [Module k M] [IsScalarTower k K M] [AddCommGroup N] [Module K N] [Module Kᵐᵒᵖ N]
  [IsCentralScalar K N] [Module k N] [IsScalarTower k K N] [AddCommGroup P] [Module K P]
  [Module Kᵐᵒᵖ P] [IsCentralScalar K P] [Module k P] [IsScalarTower k K P]

lemma alg_hom_of_linear_map_comp (f : M →ₗ[K] N) (g : N →ₗ[K] P) : (alg_hom_of_linear_map_triv_sq_zero k K g).comp (alg_hom_of_linear_map_triv_sq_zero k K f) = alg_hom_of_linear_map_triv_sq_zero k K (g ∘ₗ f) :=
  AlgHom.ext fun x => TrivSqZeroExt.ext (by simp) (by simp)

lemma alg_hom_of_linear_map_id : alg_hom_of_linear_map_triv_sq_zero k K (LinearMap.id : M →ₗ[K] M) = AlgHom.id k _ :=
  AlgHom.ext fun x => TrivSqZeroExt.ext (by simp) (by simp)

lemma alg_hom_of_linear_map_zero : alg_hom_of_linear_map_triv_sq_zero k K (0 : M →ₗ[K] N) =
    (TrivSqZeroExt.inlAlgHom k K N).comp (TrivSqZeroExt.fstHom k K M) :=
  AlgHom.ext fun x => TrivSqZeroExt.ext (by simp) (by simp)

instance alg_hom_of_linear_map_is_local_hom (f : M →ₗ[K] N) :
    IsLocalHom ((alg_hom_of_linear_map_triv_sq_zero k K f : TrivSqZeroExt K M →ₐ[k] TrivSqZeroExt K N) :
      TrivSqZeroExt K M →+* TrivSqZeroExt K N) :=
  ⟨fun x hx => by
    rw [TrivSqZeroExt.isUnit_iff_isUnit_fst] at hx ⊢
    simpa using hx⟩

end maps

lemma spec_preserves_composition {R S T : Type} [CommRing R] [CommRing S] [CommRing T] [Algebra k R]
    [Algebra k S] [Algebra k T] (ψ : R →ₐ[k] S) (χ : S →ₐ[k] T) :
    spec_map_of_ring_hom_galois_stabilizer_spec (χ.comp ψ) = spec_map_of_ring_hom_galois_stabilizer_spec χ ≫ spec_map_of_ring_hom_galois_stabilizer_spec ψ := by
  ext1
  simp [spec_map_of_ring_hom_galois_stabilizer_spec, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  rfl

lemma spec_map_id {R : Type} [CommRing R] [Algebra k R] : spec_map_of_ring_hom_galois_stabilizer_spec (AlgHom.id k R) = 𝟙 _ := by
  ext1
  simp [spec_map_of_ring_hom_galois_stabilizer_spec]

lemma spec_triv_sq_zero_ext_separation {X : Over (Spec (.of k))} {f g : spec k (TrivSqZeroExt K (K × K)) ⟶ X}
    (h₁ : spec_map_of_ring_hom_galois_stabilizer_spec (alg_hom_of_linear_map_triv_sq_zero k K (LinearMap.fst K K K)) ≫ f = spec_map_of_ring_hom_galois_stabilizer_spec (alg_hom_of_linear_map_triv_sq_zero k K (LinearMap.fst K K K)) ≫ g)
    (h₂ : spec_map_of_ring_hom_galois_stabilizer_spec (alg_hom_of_linear_map_triv_sq_zero k K (LinearMap.snd K K K)) ≫ f = spec_map_of_ring_hom_galois_stabilizer_spec (alg_hom_of_linear_map_triv_sq_zero k K (LinearMap.snd K K K)) ≫ g) :
    f = g := by
  ext1
  let π₁ : CommRingCat.of (TrivSqZeroExt K (K × K)) ⟶ CommRingCat.of (DualNumber K) :=
    CommRingCat.ofHom ((alg_hom_of_linear_map_triv_sq_zero k K (LinearMap.fst K K K) : _ →ₐ[k] DualNumber K) : _ →+* DualNumber K)
  let π₂ : CommRingCat.of (TrivSqZeroExt K (K × K)) ⟶ CommRingCat.of (DualNumber K) :=
    CommRingCat.ofHom ((alg_hom_of_linear_map_triv_sq_zero k K (LinearMap.snd K K K) : _ →ₐ[k] DualNumber K) : _ →+* DualNumber K)
  have i₁ : IsLocalHom π₁.hom := alg_hom_of_linear_map_is_local_hom k K _
  have i₂ : IsLocalHom π₂.hom := alg_hom_of_linear_map_is_local_hom k K _
  refine spec_morphism_injectivity π₁ π₂ ?_ ?_ ?_
  · intro a b ha hb
    have e₁ := congrArg TrivSqZeroExt.fst ha
    have e₂ := congrArg TrivSqZeroExt.snd ha
    have e₃ := congrArg TrivSqZeroExt.snd hb
    simp [π₁, π₂] at e₁ e₂ e₃
    exact TrivSqZeroExt.ext e₁ (Prod.ext e₂ e₃)
  · have h := congrArg CommaMorphism.left h₁
    simp only [spec_map_of_ring_hom_galois_stabilizer_spec, Over.comp_left, Over.homMk_left] at h
    exact h
  · have h := congrArg CommaMorphism.left h₂
    simp only [spec_map_of_ring_hom_galois_stabilizer_spec, Over.comp_left, Over.homMk_left] at h
    exact h

lemma pull {X : Over (Spec (.of k))} {M N P : Type} [AddCommGroup M] [Module K M]
    [Module Kᵐᵒᵖ M] [IsCentralScalar K M] [Module k M] [IsScalarTower k K M] [AddCommGroup N]
    [Module K N] [Module Kᵐᵒᵖ N] [IsCentralScalar K N] [Module k N] [IsScalarTower k K N]
    [AddCommGroup P] [Module K P] [Module Kᵐᵒᵖ P] [IsCentralScalar K P] [Module k P]
    [IsScalarTower k K P] (f : M →ₗ[K] N) (g : N →ₗ[K] P) (v : spec k (TrivSqZeroExt K M) ⟶ X) :
    spec_map_of_ring_hom_galois_stabilizer_spec (alg_hom_of_linear_map_triv_sq_zero k K g) ≫ spec_map_of_ring_hom_galois_stabilizer_spec (alg_hom_of_linear_map_triv_sq_zero k K f) ≫ v = spec_map_of_ring_hom_galois_stabilizer_spec (alg_hom_of_linear_map_triv_sq_zero k K (g ∘ₗ f)) ≫ v := by
  rw [← Category.assoc, ← spec_preserves_composition, alg_hom_of_linear_map_comp]

section point

variable {k K} (G : finite_etale_group_over_spec k) (v : spec k (DualNumber K) ⟶ G.X)

lemma one_2 : spec_map_of_ring_hom_galois_stabilizer_spec (alg_hom_of_linear_map_triv_sq_zero k K (LinearMap.id : K →ₗ[K] K)) ≫ v = v := by
  rw [alg_hom_of_linear_map_id, spec_map_id, Category.id_comp]

variable (boolean_component_weight : spec_map_of_ring_hom_galois_stabilizer_spec (TrivSqZeroExt.fstHom k K K) ≫ v = 1)
include boolean_component_weight

lemma pull_zero : spec_map_of_ring_hom_galois_stabilizer_spec (alg_hom_of_linear_map_triv_sq_zero k K (0 : K →ₗ[K] K)) ≫ v = 1 := by
  rw [alg_hom_of_linear_map_zero, spec_preserves_composition, Category.assoc, boolean_component_weight, MonObj.comp_one]

lemma add (c d : K) : spec_map_of_ring_hom_galois_stabilizer_spec (alg_hom_of_linear_map_triv_sq_zero k K ((c + d) • LinearMap.id : K →ₗ[K] K)) ≫ v =
    (spec_map_of_ring_hom_galois_stabilizer_spec (alg_hom_of_linear_map_triv_sq_zero k K (c • LinearMap.id : K →ₗ[K] K)) ≫ v) *
      (spec_map_of_ring_hom_galois_stabilizer_spec (alg_hom_of_linear_map_triv_sq_zero k K (d • LinearMap.id : K →ₗ[K] K)) ≫ v) := by
  have key : spec_map_of_ring_hom_galois_stabilizer_spec (alg_hom_of_linear_map_triv_sq_zero k K (LinearMap.prod LinearMap.id LinearMap.id)) ≫ v =
      (spec_map_of_ring_hom_galois_stabilizer_spec (alg_hom_of_linear_map_triv_sq_zero k K (LinearMap.inl K K K)) ≫ v) *
        (spec_map_of_ring_hom_galois_stabilizer_spec (alg_hom_of_linear_map_triv_sq_zero k K (LinearMap.inr K K K)) ≫ v) := by
    apply spec_triv_sq_zero_ext_separation
    · rw [MonObj.comp_mul, pull, pull, pull]
      have e₁ : LinearMap.fst K K K ∘ₗ LinearMap.prod LinearMap.id LinearMap.id = LinearMap.id := by
        ext; simp
      have e₂ : LinearMap.fst K K K ∘ₗ LinearMap.inl K K K = LinearMap.id := by ext; simp
      have e₃ : LinearMap.fst K K K ∘ₗ LinearMap.inr K K K = 0 := by ext; simp
      rw [e₁, e₂, e₃, one_2, pull_zero G v boolean_component_weight, _root_.mul_one]
    · rw [MonObj.comp_mul, pull, pull, pull]
      have e₁ : LinearMap.snd K K K ∘ₗ LinearMap.prod LinearMap.id LinearMap.id = LinearMap.id := by
        ext; simp
      have e₂ : LinearMap.snd K K K ∘ₗ LinearMap.inl K K K = 0 := by ext; simp
      have e₃ : LinearMap.snd K K K ∘ₗ LinearMap.inr K K K = LinearMap.id := by ext; simp
      rw [e₁, e₂, e₃, one_2, pull_zero G v boolean_component_weight, _root_.one_mul]
  have h := congrArg
    (spec_map_of_ring_hom_galois_stabilizer_spec (alg_hom_of_linear_map_triv_sq_zero k K (LinearMap.coprod (c • LinearMap.id) (d • LinearMap.id) : K × K →ₗ[K] K)) ≫ ·)
    key
  simp only [MonObj.comp_mul, pull] at h
  have f₁ : LinearMap.coprod (c • LinearMap.id) (d • LinearMap.id) ∘ₗ
      LinearMap.prod LinearMap.id LinearMap.id = (c + d) • (LinearMap.id : K →ₗ[K] K) := by
    ext; simp [add_smul]
  have f₂ : LinearMap.coprod (c • LinearMap.id) (d • LinearMap.id) ∘ₗ LinearMap.inl K K K =
      c • (LinearMap.id : K →ₗ[K] K) := by ext; simp
  have f₃ : LinearMap.coprod (c • LinearMap.id) (d • LinearMap.id) ∘ₗ LinearMap.inr K K K =
      d • (LinearMap.id : K →ₗ[K] K) := by ext; simp
  rwa [f₁, f₂, f₃] at h

lemma pow (n : ℕ) : spec_map_of_ring_hom_galois_stabilizer_spec (alg_hom_of_linear_map_triv_sq_zero k K ((n : K) • LinearMap.id : K →ₗ[K] K)) ≫ v = v ^ n := by
  induction n with
  | zero => simpa using pull_zero G v boolean_component_weight
  | succ n ih => rw [Nat.cast_succ, add G v boolean_component_weight, ih, one_smul, one_2, pow_succ]

end point

end trivial_square_zero_spec

theorem pull_is_ring_hom : trivial_square_zero_spec := by
  intro k K _ _ _ G n v hn boolean_component_weight v_none_eq_x
  have h := trivial_square_zero_spec.pow G v boolean_component_weight n
  rw [v_none_eq_x] at h
  have e : ((n : K)⁻¹ • LinearMap.id) ∘ₗ ((n : K) • LinearMap.id) = (LinearMap.id : K →ₗ[K] K) := by
    ext; simp [hn]
  rw [← trivial_square_zero_spec.one_2 G v, ← e, ← trivial_square_zero_spec.pull, h, MonObj.comp_one]

end bounded_height_framework.gaussian_theta_transformations.neron_group_law_main_theorems
