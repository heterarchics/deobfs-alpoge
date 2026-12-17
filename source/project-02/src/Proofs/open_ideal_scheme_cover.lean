import Proofs.quotient_ring_lift
import Proofs.scheme_sections_uniqueness

namespace abelian_variety_computability.torque_structure

open CategoryTheory AlgebraicGeometry MonObj MvPolynomial valuation_height_bounds_3.derivation_height_main Limits

noncomputable section

namespace scheme_lifts_and_open_cover

variable {K : setup_hypotheses_bundle} {r : ℕ} {κ : Type} {ρ : κ → MvPolynomial (Fin (r + 1)) K} {G : torque_structure K}
  {T : functor_structure ρ}

section Ideal

variable {R S A L : Type} [CommRing R] [Algebra K R] [CommRing S] [Algebra K S] [CommRing A] [Algebra K A]
  [Field L] [Algebra K L]

def open_set_ideal (P : T.tree_truncation_data R) (j : Fin (r + 1)) : Ideal R := (T.isOpen P j).choose

theorem open_ideal_map_top_iff (P : T.tree_truncation_data R) (j : Fin (r + 1)) (f : R →ₐ[K] S) :
    (∃ y, T.solution_point_data (T.map f P) j y) ↔ (open_set_ideal P j).map f = ⊤ :=
  (T.isOpen P j).choose_spec S f

theorem open_ideal_top_iff_nonempty_graded_lifts_homogeneous (P : T.tree_truncation_data R) (j : Fin (r + 1)) : (∃ y, T.solution_point_data P j y) ↔ open_set_ideal P j = ⊤ := by
  have h := open_ideal_map_top_iff P j (AlgHom.id K R)
  have e : (open_set_ideal P j).map (AlgHom.id K R) = open_set_ideal P j :=
    le_antisymm (Ideal.map_le_iff_le_comap.2 fun x hx => hx) fun x hx => Ideal.mem_map_of_mem _ hx
  rwa [T.map_id, e] at h

theorem ideal_map_top_iff_not_contained_in_ker (φ : R →ₐ[K] L) (I : Ideal R) : I.map φ = ⊤ ↔ ¬ I ≤ RingHom.ker φ := by
  rw [← Ideal.map_eq_bot_iff_le_ker]
  rcases (I.map φ).eq_bot_or_top with h | h <;> simp [h]

theorem prime_ideal_complex_point (w : Ideal A) [w.IsPrime] :
    ∃ (L : Type) (_ : Field L) (_ : Algebra K L) (φ : A →ₐ[K] L), RingHom.ker φ = w := by
  letI : Algebra K w.ResidueField := ((algebraMap A w.ResidueField).comp (algebraMap K A)).toAlgebra
  exact ⟨w.ResidueField, inferInstance, inferInstance,
    { algebraMap A w.ResidueField with commutes' := fun _ => rfl }, Ideal.ker_algebraMap_residueField w⟩

theorem open_ideal_comap_equiv {P : T.tree_truncation_data R} {Q : T.tree_truncation_data S} (g : R →ₐ[K] A) (h : S →ₐ[K] A)
    (e : T.map g P = T.map h Q) (j : Fin (r + 1)) (w : Ideal A) [w.IsPrime] :
    ¬ open_set_ideal P j ≤ w.comap g ↔ ¬ open_set_ideal Q j ≤ w.comap h := by
  obtain ⟨L, _, _, φ, hφ⟩ := prime_ideal_complex_point (K := K) w
  have k : ∀ {B : Type} [CommRing B] [Algebra K B] (f : B →ₐ[K] A), RingHom.ker (φ.comp f) = w.comap f := by
    intro B _ _ f
    ext x
    simp [RingHom.mem_ker, ← hφ]
  rw [← k, ← k, ← ideal_map_top_iff_not_contained_in_ker, ← ideal_map_top_iff_not_contained_in_ker, ← open_ideal_map_top_iff, ← open_ideal_map_top_iff,
    ← T.map_map, ← T.map_map, e]

end Ideal

theorem scheme_point_affine_cover {Z : Scheme} (z : Z) :
    ∃ (V : Z.Opens) (hV : IsAffineOpen V) (w : Spec Γ(Z, V)), hV.fromSpec w = z := by
  obtain ⟨V, hV, hz, -⟩ := (TopologicalSpace.Opens.isBasis_iff_nbhd.1 Z.isBasis_affineOpens)
    (show z ∈ (⊤ : Z.Opens) from trivial)
  have hV' : IsAffineOpen V := hV
  have : z ∈ Set.range hV'.fromSpec := by
    rw [hV'.range_fromSpec]
    exact hz
  obtain ⟨w, hw⟩ := this
  exact ⟨V, hV', w, hw⟩

theorem spec_preimage_ring_hom_compat {k : Type} [CommRing k] {A : CommRingCat} {R S : Type} [CommRing R] [CommRing S]
    (a : Spec A ⟶ Spec (.of R)) (b : Spec A ⟶ Spec (.of S)) (f : k →+* R) (f' : k →+* S)
    (h : a ≫ spec_map_of_ring_hom_abelian_variety_computability f = b ≫ spec_map_of_ring_hom_abelian_variety_computability f') : (Spec.preimage a).hom.comp f = (Spec.preimage b).hom.comp f' := by
  rw [← Spec.map_preimage a, ← Spec.map_preimage b, spec_map_of_ring_hom_abelian_variety_computability, spec_map_of_ring_hom_abelian_variety_computability, ← Spec.map_comp, ← Spec.map_comp] at h
  exact congrArg CommRingCat.Hom.hom (Spec.map_injective h)

variable (ψ : ∀ (R : Type) [CommRing R] [Algebra K R], T.tree_truncation_data R ≃+ Additive (Over.mk (spec_map_of_ring_hom_abelian_variety_computability (algebraMap K R)) ⟶ G.X))

theorem fiber_product_point_existence (hψ : commutes_with_ring_map_linear_recurrence_and_polynomial_bounds T ψ) {R S : Type} [CommRing R] [Algebra K R] [CommRing S]
    [Algebra K S] (P : T.tree_truncation_data R) (Q : T.tree_truncation_data S) {Z : Scheme} (f₁ : Z ⟶ Spec (.of R)) (f₂ : Z ⟶ Spec (.of S))
    (hf : f₁ ≫ (ψ R P).toMul.left = f₂ ≫ (ψ S Q).toMul.left) (z : Z) :
    ∃ (A : Type) (_ : CommRing A) (_ : Algebra K A) (g : R →ₐ[K] A) (h : S →ₐ[K] A) (w : PrimeSpectrum A),
      T.map g P = T.map h Q ∧ w.asIdeal.comap g = (f₁ z).asIdeal ∧ w.asIdeal.comap h = (f₂ z).asIdeal := by
  obtain ⟨V, hV, w, hw⟩ := scheme_point_affine_cover z
  letI : Algebra K Γ(Z, V) := ((Spec.preimage (hV.fromSpec ≫ f₁)).hom.comp (algebraMap K R)).toAlgebra
  have hab : (hV.fromSpec ≫ f₁) ≫ (ψ R P).toMul.left = (hV.fromSpec ≫ f₂) ≫ (ψ S Q).toMul.left := by
    rw [Category.assoc, Category.assoc, hf]
  have hc : (Spec.preimage (hV.fromSpec ≫ f₂)).hom.comp (algebraMap K S) =
      (Spec.preimage (hV.fromSpec ≫ f₁)).hom.comp (algebraMap K R) := by
    refine (spec_preimage_ring_hom_compat _ _ _ _ ?_).symm
    have e₁ := Over.w (ψ R P).toMul
    have e₂ := Over.w (ψ S Q).toMul
    simp only [Over.mk_hom] at e₁ e₂
    rw [← e₁, ← e₂, ← Category.assoc, hab, Category.assoc]
  let g : R →ₐ[K] Γ(Z, V) := { (Spec.preimage (hV.fromSpec ≫ f₁)).hom with commutes' := fun _ => rfl }
  let h : S →ₐ[K] Γ(Z, V) :=
    { (Spec.preimage (hV.fromSpec ≫ f₂)).hom with commutes' := fun x => congrArg (· x) hc }
  have ga : spec_map_of_ring_hom_abelian_variety_computability (g : R →+* Γ(Z, V)) = hV.fromSpec ≫ f₁ := Spec.map_preimage _
  have hb : spec_map_of_ring_hom_abelian_variety_computability (h : S →+* Γ(Z, V)) = hV.fromSpec ≫ f₂ := Spec.map_preimage _
  refine ⟨Γ(Z, V), inferInstance, inferInstance, g, h, w, psi_left_injective (ψ := ψ) ?_, ?_, ?_⟩
  · rw [hψ, hψ, ga, hb, hab]
  · have e : (hV.fromSpec ≫ f₁) w = f₁ z := by rw [Scheme.Hom.comp_apply, hw]
    rw [← ga] at e
    exact congrArg PrimeSpectrum.asIdeal e
  · have e : (hV.fromSpec ≫ f₂) w = f₂ z := by rw [Scheme.Hom.comp_apply, hw]
    rw [← hb] at e
    exact congrArg PrimeSpectrum.asIdeal e

theorem loc_finite_support (hψ : commutes_with_ring_map_linear_recurrence_and_polynomial_bounds T ψ) {R S : Type} [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    (P : T.tree_truncation_data R) (Q : T.tree_truncation_data S) (p : Spec (.of R)) (q : Spec (.of S))
    (hpq : (ψ R P).toMul.left p = (ψ S Q).toMul.left q) :
    ∃ (A : Type) (_ : CommRing A) (_ : Algebra K A) (g : R →ₐ[K] A) (h : S →ₐ[K] A) (w : PrimeSpectrum A),
      T.map g P = T.map h Q ∧ w.asIdeal.comap g = p.asIdeal ∧ w.asIdeal.comap h = q.asIdeal := by
  obtain ⟨z, coordinate_satisfies_H, hz2⟩ := Scheme.Pullback.exists_preimage_pullback p q hpq
  have := fiber_product_point_existence ψ hψ P Q _ _ pullback.condition z
  rwa [coordinate_satisfies_H, hz2] at this

def nonvanishing_locus_set (j : Fin (r + 1)) : Set G.X.left :=
  {x | ∃ (R : Type) (_ : CommRing R) (_ : Algebra K R) (P : T.tree_truncation_data R) (p : Spec (.of R)),
    (ψ R P).toMul.left p = x ∧ ¬ open_set_ideal P j ≤ p.asIdeal}

variable {ψ}

theorem mem_nonvanishing_locus_iff (hψ : commutes_with_ring_map_linear_recurrence_and_polynomial_bounds T ψ) {R : Type} [CommRing R] [Algebra K R] (P : T.tree_truncation_data R) (j : Fin (r + 1))
    (p : Spec (.of R)) : (ψ R P).toMul.left p ∈ nonvanishing_locus_set ψ j ↔ ¬ open_set_ideal P j ≤ p.asIdeal := by
  refine ⟨fun ⟨S, _, _, Q, q, hq, hQ⟩ => ?_, fun h => ⟨R, _, _, P, p, rfl, h⟩⟩
  obtain ⟨A, _, _, g, h, w, e, hg, hh⟩ := loc_finite_support ψ hψ Q P q p hq
  rw [← hg] at hQ
  rw [← hh]
  exact (open_ideal_comap_equiv g h e j w.asIdeal).1 hQ

def mk_point_from_iso {R : Type} [CommRing R] [Algebra K R] (P : Spec (.of R) ⟶ G.X.left)
    (hP : P ≫ G.X.hom = spec_map_of_ring_hom_abelian_variety_computability (algebraMap K R)) : T.tree_truncation_data R :=
  (ψ R).symm (.ofMul (Over.homMk P hP))

theorem recover_point_roundtrip {R : Type} [CommRing R] [Algebra K R] (P : Spec (.of R) ⟶ G.X.left)
    (hP : P ≫ G.X.hom = spec_map_of_ring_hom_abelian_variety_computability (algebraMap K R)) : (ψ R (mk_point_from_iso (ψ := ψ) P hP)).toMul.left = P := by
  simp [mk_point_from_iso]

abbrev induced_algebra_from_morphism {A : CommRingCat} (P : Spec A ⟶ G.X.left) : Algebra K A :=
  (Spec.preimage (P ≫ G.X.hom)).hom.toAlgebra

theorem induced_algebra_instance_lemma {A : CommRingCat} (P : Spec A ⟶ G.X.left) :
    letI := induced_algebra_from_morphism P
    P ≫ G.X.hom = spec_map_of_ring_hom_abelian_variety_computability (algebraMap K A) :=
  (Spec.map_preimage _).symm

theorem nonvanishing_locus_is_open_scheme_lifts_and_open_cover (hψ : commutes_with_ring_map_linear_recurrence_and_polynomial_bounds T ψ) (j : Fin (r + 1)) : IsOpen (nonvanishing_locus_set (G := G) ψ j) := by
  rw [isOpen_iff_forall_mem_open]
  intro x hx
  obtain ⟨V, hV, w, rfl⟩ := scheme_point_affine_cover x
  letI := induced_algebra_from_morphism hV.fromSpec
  set P : T.tree_truncation_data Γ(G.X.left, V) := mk_point_from_iso hV.fromSpec (induced_algebra_instance_lemma hV.fromSpec)
  have hP : (ψ _ P).toMul.left = hV.fromSpec := recover_point_roundtrip _ _
  refine ⟨hV.fromSpec '' (PrimeSpectrum.zeroLocus (open_set_ideal P j : Set Γ(G.X.left, V)))ᶜ, ?_,
    hV.fromSpec.isOpenEmbedding.isOpenMap _ (PrimeSpectrum.isClosed_zeroLocus _).isOpen_compl, ?_⟩
  · rintro _ ⟨q, hq, rfl⟩
    rw [← hP]
    exact (mem_nonvanishing_locus_iff hψ P j q).2 hq
  · refine ⟨w, ?_, rfl⟩
    rw [← hP] at hx
    exact (mem_nonvanishing_locus_iff hψ P j w).1 hx

def nonvanishing_locus_open_subscheme (hψ : commutes_with_ring_map_linear_recurrence_and_polynomial_bounds T ψ) (j : Fin (r + 1)) : G.X.left.Opens := ⟨nonvanishing_locus_set ψ j, nonvanishing_locus_is_open_scheme_lifts_and_open_cover hψ j⟩

theorem preimage_covering_iff_existence (hψ : commutes_with_ring_map_linear_recurrence_and_polynomial_bounds T ψ) {R : Type} [CommRing R] [Algebra K R] (P : T.tree_truncation_data R)
    (j : Fin (r + 1)) : ⊤ ≤ (ψ R P).toMul.left ⁻¹ᵁ nonvanishing_locus_open_subscheme hψ j ↔ ∃ y, T.solution_point_data P j y := by
  rw [open_ideal_top_iff_nonempty_graded_lifts_homogeneous]
  constructor
  · intro h
    by_contra kernel_nonzero
    obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ kernel_nonzero
    exact (mem_nonvanishing_locus_iff hψ P j ⟨M, hM.isPrime⟩).1 (h (show (⟨M, hM.isPrime⟩ : Spec (.of R)) ∈ ⊤ from trivial)) hle
  · intro h p _
    exact (mem_nonvanishing_locus_iff hψ P j p).2 fun hle => p.2.ne_top (top_le_iff.1 (h ▸ hle))

end scheme_lifts_and_open_cover

end

end abelian_variety_computability.torque_structure
