import Proofs.cone_structure_definitions

namespace ring_automorphism_lifting.K

open MvPolynomial

abbrev uniform_shift_bound_section_bundle_quotient (A ι : Type) [CommRing A] : Type 1 :=
  ∀ (Ω : Type) [Field Ω], (A →+* Ω) → (ι → Ω) → Prop

def is_constructible_predicate {A ι : Type} [CommRing A] (P : uniform_shift_bound_section_bundle_quotient A ι) : Prop :=
  ∃ C : Set (PrimeSpectrum (MvPolynomial ι A)), Topology.IsConstructible C ∧
    ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (e : A →+* Ω) (x : ι → Ω),
      P Ω e x ↔ (⟨RingHom.ker (eval₂Hom e x), RingHom.ker_isPrime _⟩ : PrimeSpectrum _) ∈ C

variable {A A' ι κ : Type} [CommRing A] [CommRing A'] {P Q : uniform_shift_bound_section_bundle_quotient A ι}
section
open PrimeSpectrum TensorProduct

theorem comap_preserves_constructible_constructible_predicate_algebraic_geometry {C : Set (PrimeSpectrum A)} (h : Topology.IsConstructible C) (φ : A →+* A') :
    Topology.IsConstructible (comap φ ⁻¹' C) := by
  obtain ⟨S, rfl⟩ := exists_constructibleSetData_iff.2 h
  exact S.toSet_map φ ▸ (S.map φ).isConstructible_toSet

theorem mem_constructible_set_iff {Ω : Type} [Field Ω] (φ : A →+* Ω) (S : ConstructibleSetData A) :
    (⟨RingHom.ker φ, RingHom.ker_isPrime _⟩ : PrimeSpectrum A) ∈ S.toSet ↔
      ∃ c ∈ S, (∀ i, φ (c.g i) = 0) ∧ φ c.f ≠ 0 := by
  simp [ConstructibleSetData.toSet, BasicConstructibleSetData.toSet, Set.range_subset_iff,
    and_left_comm]

theorem tensor_product_nontrivial_constructible_predicate_algebraic_geometry (K Ω L : Type) [Field K] [Field Ω] [Field L] [Algebra K Ω] [Algebra K L] :
    Nontrivial (Ω ⊗[K] L) := inferInstance

theorem equal_kernels_factor_through_constructible_predicate_algebraic_geometry {Ω L : Type} [Field Ω] [Field L] (φ : A →+* Ω) (ψ : A →+* L)
    (h : RingHom.ker φ = RingHom.ker ψ) : ∃ (T : Type) (_ : CommRing T) (_ : Nontrivial T)
      (i : Ω →+* T) (j : L →+* T), i.comp φ = j.comp ψ := by
  have := RingHom.ker_isPrime φ
  let K := FractionRing (A ⧸ RingHom.ker φ)
  have h2 : Function.Injective (Ideal.Quotient.lift (RingHom.ker φ) ψ fun _ ha => h.le ha) :=
    RingHom.lift_injective_of_ker_le_ideal _ _ h.ge
  let _ : Algebra K Ω := (IsFractionRing.lift φ.kerLift_injective).toAlgebra
  let _ : Algebra K L := (IsFractionRing.lift h2).toAlgebra
  refine ⟨Ω ⊗[K] L, inferInstance, tensor_product_nontrivial_constructible_predicate_algebraic_geometry K Ω L, Algebra.TensorProduct.includeLeftRingHom,
    Algebra.TensorProduct.includeRight.toRingHom, RingHom.ext fun a => ?_⟩
  have e1 : φ a = algebraMap K Ω (algebraMap _ K (Ideal.Quotient.mk _ a)) :=
    (IsFractionRing.lift_algebraMap φ.kerLift_injective (Ideal.Quotient.mk _ a)).symm
  have e2 : ψ a = algebraMap K L (algebraMap _ K (Ideal.Quotient.mk _ a)) :=
    (IsFractionRing.lift_algebraMap h2 (Ideal.Quotient.mk _ a)).symm
  rw [RingHom.comp_apply, RingHom.comp_apply, e1, e2]
  exact (Algebra.TensorProduct.includeRight.commutes _).symm

theorem constructible_set_lifts_to_alg_closed [Finite κ] {Ω : Type} [Field Ω] [IsAlgClosed Ω] (φ : A →+* Ω)
    {C : Set (PrimeSpectrum (MvPolynomial κ A))} (h : Topology.IsConstructible C) {q} (hq : q ∈ C)
    (e : comap MvPolynomial.C q = ⟨RingHom.ker φ, RingHom.ker_isPrime _⟩) : ∃ y : κ → Ω,
      (⟨RingHom.ker (eval₂Hom φ y), RingHom.ker_isPrime _⟩ : PrimeSpectrum _) ∈ C := by
  obtain ⟨S, rfl⟩ := exists_constructibleSetData_iff.2 h
  let L := FractionRing (MvPolynomial κ A ⧸ q.asIdeal)
  let l : MvPolynomial κ A →+* L := (algebraMap _ L).comp (Ideal.Quotient.mk q.asIdeal)
  have hl : RingHom.ker l = q.asIdeal := by
    rw [RingHom.ker_comp_of_injective _ (IsFractionRing.injective _ L), Ideal.mk_ker]
  obtain ⟨c, hc, h1, h2⟩ := (mem_constructible_set_iff l S).1 (by
    rwa [show (⟨RingHom.ker l, RingHom.ker_isPrime _⟩ : PrimeSpectrum _) = q from
      PrimeSpectrum.ext hl])
  obtain ⟨T, _, _, i, j, hij⟩ := equal_kernels_factor_through_constructible_predicate_algebraic_geometry φ (l.comp MvPolynomial.C) (by
    rw [← RingHom.comap_ker, hl]
    exact (congrArg PrimeSpectrum.asIdeal e).symm)
  by_contra! hn
  have h3 : map φ c.f ∈ (Ideal.span (Set.range fun k => map φ (c.g k))).radical := by
    rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := Ω),
      MvPolynomial.mem_vanishingIdeal_iff]
    intro y hy
    by_contra h4
    refine hn y ((mem_constructible_set_iff _ S).2 ⟨c, hc, fun k => ?_, ?_⟩)
    · simpa [aeval_def, eval₂_map] using hy _ (Ideal.subset_span ⟨k, rfl⟩)
    · simpa [aeval_def, eval₂_map] using h4
  have k : ∀ s, eval₂Hom i (fun k => j (l (X k))) (map φ s) = j (l s) := fun s =>
    RingHom.congr_fun (f := (eval₂Hom i fun k => j (l (X k))).comp (map φ)) (g := j.comp l)
      (ringHom_ext (fun a => by simpa using RingHom.congr_fun hij a) fun k => by simp) s
  obtain ⟨n, hn⟩ := h3
  have h5 := (Ideal.span_le (I := RingHom.ker (eval₂Hom i fun k => j (l (X k))))).2 (by
    rintro _ ⟨a, rfl⟩
    exact (k _).trans (by rw [h1, map_zero])) hn
  rw [RingHom.mem_ker, map_pow, k, ← map_pow, map_eq_zero_iff _ j.injective] at h5
  exact pow_ne_zero n h2 h5

end

theorem is_constructible_predicate.congr (h : is_constructible_predicate P) (k : ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (e : A →+* Ω) x,
    P Ω e x ↔ Q Ω e x) : is_constructible_predicate Q := by
  obtain ⟨C, h1, h2⟩ := h
  exact ⟨C, h1, fun Ω _ _ e x => (k Ω e x).symm.trans (h2 Ω e x)⟩

theorem is_constructible_predicate.eq (s t : MvPolynomial ι A) : is_constructible_predicate fun _ _ e x => eval₂ e x s = eval₂ e x t := by
  exact ⟨_, (PrimeSpectrum.isConstructible_basicOpen (f := s - t)).compl, fun _ _ _ _ _ => by
    simp [sub_eq_zero]⟩

theorem is_constructible_predicate.holds_for_neg (h : is_constructible_predicate P) : is_constructible_predicate fun Ω _ e x => ¬ P Ω e x := by
  obtain ⟨C, h1, h2⟩ := h
  exact ⟨Cᶜ, h1.compl, fun Ω _ _ e x => not_congr (h2 Ω e x)⟩

theorem is_constructible_predicate.ramsey_and (h : is_constructible_predicate P) (k : is_constructible_predicate Q) : is_constructible_predicate fun Ω _ e x => P Ω e x ∧ Q Ω e x := by
  obtain ⟨C, h1, h2⟩ := h
  obtain ⟨D, ceiling_quotient_formula, degree_formula_local_embedding_approximation⟩ := k
  exact ⟨C ∩ D, h1.inter ceiling_quotient_formula, fun Ω _ _ e x => and_congr (h2 Ω e x) (degree_formula_local_embedding_approximation Ω e x)⟩

theorem is_constructible_predicate.holds_for_finite_forall {α : Type} [Finite α] {P : α → uniform_shift_bound_section_bundle_quotient A ι} (h : ∀ a, is_constructible_predicate (P a)) :
    is_constructible_predicate fun Ω _ e x => ∀ a, P a Ω e x := by
  choose C h1 h2 using h
  exact ⟨⋂ a, C a, .iInter h1, fun Ω _ _ e x =>
    (forall_congr' fun a => h2 a Ω e x).trans Set.mem_iInter.symm⟩

theorem is_constructible_predicate.subst (h : is_constructible_predicate P) (φ : A →+* A') (t : ι → MvPolynomial κ A') :
    is_constructible_predicate fun Ω _ e x => P Ω (e.comp φ) fun i => eval₂ e x (t i) := by
  obtain ⟨C, h1, h2⟩ := h
  refine ⟨_, comap_preserves_constructible_constructible_predicate_algebraic_geometry h1 (eval₂Hom (MvPolynomial.C.comp φ) t), fun Ω _ _ e x =>
    (h2 Ω _ _).trans (iff_of_eq (congrArg (· ∈ C) (PrimeSpectrum.ext ?_)))⟩
  refine Eq.trans (congrArg RingHom.ker (ringHom_ext (fun a => ?_) fun i => ?_))
    (RingHom.comap_ker _ _).symm <;> simp

theorem is_constructible_predicate.ex [Finite κ]
    {P : ∀ (Ω : Type) [Field Ω], (A →+* Ω) → (ι → Ω) → (κ → Ω) → Prop}
    (h : is_constructible_predicate fun Ω _ e (x : ι ⊕ κ → Ω) => P Ω e (fun i => x (.inl i)) fun i => x (.inr i)) :
    is_constructible_predicate fun Ω _ e x => ∃ y, P Ω e x y := by
  obtain ⟨C, h1, h2⟩ := h
  let ψ : MvPolynomial (ι ⊕ κ) A →+* MvPolynomial κ (MvPolynomial ι A) :=
    eval₂Hom (MvPolynomial.C.comp MvPolynomial.C) (Sum.elim (fun i => MvPolynomial.C (X i)) X)
  have h3 := comap_preserves_constructible_constructible_predicate_algebraic_geometry h1 ψ
  have key : ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (e : A →+* Ω) (x : ι → Ω) (y : κ → Ω),
      P Ω e x y ↔ (⟨RingHom.ker (eval₂Hom (eval₂Hom e x) y), RingHom.ker_isPrime _⟩ :
        PrimeSpectrum _) ∈ PrimeSpectrum.comap ψ ⁻¹' C := fun Ω _ _ e x y => by
    refine (h2 Ω e (Sum.elim x y)).trans (iff_of_eq (congrArg (· ∈ C) (PrimeSpectrum.ext ?_)))
    refine Eq.trans (congrArg RingHom.ker (ringHom_ext (fun a => by simp [ψ]) ?_))
      (RingHom.comap_ker _ _).symm
    rintro (i | i) <;> simp [ψ]
  refine ⟨_, PrimeSpectrum.isConstructible_comap_image (f := MvPolynomial.C)
    (RingHom.finitePresentation_algebraMap.2 inferInstance) h3, fun Ω _ _ e x =>
    ⟨fun ⟨y, hy⟩ => ⟨_, (key Ω e x y).1 hy, PrimeSpectrum.ext ?_⟩, fun ⟨q, hq, e⟩ =>
      (constructible_set_lifts_to_alg_closed _ h3 hq e).imp fun y => (key Ω _ x y).2⟩⟩
  exact (RingHom.comap_ker _ _).trans (congrArg RingHom.ker (eval₂Hom_comp_C _ _))

theorem is_constructible_predicate.all [Finite κ]
    {P : ∀ (Ω : Type) [Field Ω], (A →+* Ω) → (ι → Ω) → (κ → Ω) → Prop}
    (h : is_constructible_predicate fun Ω _ e (x : ι ⊕ κ → Ω) => P Ω e (fun i => x (.inl i)) fun i => x (.inr i)) :
    is_constructible_predicate fun Ω _ e x => ∀ y, P Ω e x y := by
  exact (is_constructible_predicate.ex (P := fun Ω _ e x y => ¬ P Ω e x y) h.holds_for_neg).holds_for_neg.congr fun _ _ _ _ _ => by simp

theorem is_constructible_predicate.theta_higher_form_proportionality_equivalence [Finite κ] (s : κ → ι) :
    is_constructible_predicate (fun _ _ _ x => (fun i => x (s i)) = 0 : uniform_shift_bound_section_bundle_quotient A ι) := by
  exact (is_constructible_predicate.holds_for_finite_forall fun i => is_constructible_predicate.eq (X (s i)) 0).congr fun _ _ _ _ _ => by simp [funext_iff]

theorem is_constructible_predicate.substitution_preserves_property {J : Type} [Finite J] {d : J → Type} (S : Finset (MvPolynomial (Σ j, d j) A))
    (t : ∀ j, d j → MvPolynomial ι A) :
    is_constructible_predicate fun _ _ e x => katznelson_vanishing_condition e S fun j i => eval₂ e x (t j i) := by
  refine is_constructible_predicate.all (κ := J) (P := fun _ _ e x c => ∀ m ∈ S,
    eval₂ e (fun z => c z.1 * eval₂ e x (t z.1 z.2)) m = 0) ?_
  have k := fun m : S => (is_constructible_predicate.eq m.1 0).subst (κ := ι ⊕ J) (RingHom.id A)
    fun z => X (.inr z.1) * rename .inl (t z.1 z.2)
  refine (is_constructible_predicate.holds_for_finite_forall k).congr fun _ _ _ _ _ => ?_
  simp [eval₂_rename, Function.comp_def]

end ring_automorphism_lifting.K
