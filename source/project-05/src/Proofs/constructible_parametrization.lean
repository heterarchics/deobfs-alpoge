import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.LocalProperties.Reduced
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.Spectrum.Prime.Chevalley
import Mathlib.RingTheory.Valuation.LocalSubring
import Proofs.scaled_value_vanishing

namespace multivariate_polynomial_homogeneous.nullstellensatz_parametrization

open MvPolynomial

abbrev parametric_family (A ι : Type) [CommRing A] : Type 1 :=
  ∀ (Ω : Type) [Field Ω], (A →+* Ω) → (ι → Ω) → Prop

def is_constructible_family {A ι : Type} [CommRing A] (P : parametric_family A ι) : Prop :=
  ∃ C : Set (PrimeSpectrum (MvPolynomial ι A)), Topology.IsConstructible C ∧
    ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (e : A →+* Ω) (x : ι → Ω),
      P Ω e x ↔ (⟨RingHom.ker (eval₂Hom e x), RingHom.ker_isPrime _⟩ : PrimeSpectrum _) ∈ C

variable {A A' ι κ : Type} [CommRing A] [CommRing A'] {P Q : parametric_family A ι}
section
open PrimeSpectrum TensorProduct

theorem comap_preserves_constructible_nullstellensatz_parametrization {C : Set (PrimeSpectrum A)} (h : Topology.IsConstructible C)
    (φ : A →+* A') :
    Topology.IsConstructible (comap φ ⁻¹' C) := by
  obtain ⟨S, rfl⟩ := exists_constructibleSetData_iff.2 h
  exact S.toSet_map φ ▸ (S.map φ).isConstructible_toSet

theorem mem_constructible_iff {Ω : Type} [Field Ω] (φ : A →+* Ω) (S : ConstructibleSetData A) :
    (⟨RingHom.ker φ, RingHom.ker_isPrime _⟩ : PrimeSpectrum A) ∈ S.toSet ↔
      ∃ c ∈ S, (∀ i, φ (c.g i) = 0) ∧ φ c.f ≠ 0 := by
  simp [ConstructibleSetData.toSet, BasicConstructibleSetData.toSet, Set.range_subset_iff,
    and_left_comm]

theorem tensor_product_nontrivial_nullstellensatz_parametrization (K Ω L : Type) [Field K] [Field Ω] [Field L] [Algebra K Ω]
    [Algebra K L] :
    Nontrivial (Ω ⊗[K] L) := inferInstance

theorem equal_kernels_factor_through_nullstellensatz_parametrization {Ω L : Type} [Field Ω] [Field L] (φ : A →+* Ω) (ψ : A →+* L)
    (h : RingHom.ker φ = RingHom.ker ψ) : ∃ (T : Type) (_ : CommRing T) (_ : Nontrivial T)
      (i : Ω →+* T) (j : L →+* T), i.comp φ = j.comp ψ := by
  have := RingHom.ker_isPrime φ
  let K := FractionRing (A ⧸ RingHom.ker φ)
  have h2 : Function.Injective (Ideal.Quotient.lift (RingHom.ker φ) ψ fun _ ha => h.le ha) :=
    RingHom.lift_injective_of_ker_le_ideal _ _ h.ge
  let _ : Algebra K Ω := (IsFractionRing.lift φ.kerLift_injective).toAlgebra
  let _ : Algebra K L := (IsFractionRing.lift h2).toAlgebra
  refine ⟨Ω ⊗[K] L, inferInstance, tensor_product_nontrivial_nullstellensatz_parametrization K Ω L,
    Algebra.TensorProduct.includeLeftRingHom,
    Algebra.TensorProduct.includeRight.toRingHom, RingHom.ext fun a => ?_⟩
  have e1 : φ a = algebraMap K Ω (algebraMap _ K (Ideal.Quotient.mk _ a)) :=
    (IsFractionRing.lift_algebraMap φ.kerLift_injective (Ideal.Quotient.mk _ a)).symm
  have e2 : ψ a = algebraMap K L (algebraMap _ K (Ideal.Quotient.mk _ a)) :=
    (IsFractionRing.lift_algebraMap h2 (Ideal.Quotient.mk _ a)).symm
  rw [RingHom.comp_apply, RingHom.comp_apply, e1, e2]
  exact (Algebra.TensorProduct.includeRight.commutes _).symm

theorem constructible_surjective_lift [Finite κ] {Ω : Type} [Field Ω] [IsAlgClosed Ω] (φ : A →+* Ω)
    {C : Set (PrimeSpectrum (MvPolynomial κ A))} (h : Topology.IsConstructible C) {q} (hq : q ∈ C)
    (e : comap MvPolynomial.C q = ⟨RingHom.ker φ, RingHom.ker_isPrime _⟩) : ∃ y : κ → Ω,
      (⟨RingHom.ker (eval₂Hom φ y), RingHom.ker_isPrime _⟩ : PrimeSpectrum _) ∈ C := by
  obtain ⟨S, rfl⟩ := exists_constructibleSetData_iff.2 h
  let L := FractionRing (MvPolynomial κ A ⧸ q.asIdeal)
  let l : MvPolynomial κ A →+* L := (algebraMap _ L).comp (Ideal.Quotient.mk q.asIdeal)
  have hl : RingHom.ker l = q.asIdeal := by
    rw [RingHom.ker_comp_of_injective _ (IsFractionRing.injective _ L), Ideal.mk_ker]
  obtain ⟨c, hc, h1, h2⟩ := (mem_constructible_iff l S).1 (by
    rwa [show (⟨RingHom.ker l, RingHom.ker_isPrime _⟩ : PrimeSpectrum _) = q from
      PrimeSpectrum.ext hl])
  obtain ⟨T, _, _, i, j, hij⟩ := equal_kernels_factor_through_nullstellensatz_parametrization φ (l.comp MvPolynomial.C) (by
    rw [← RingHom.comap_ker, hl]
    exact (congrArg PrimeSpectrum.asIdeal e).symm)
  by_contra! hn
  have h3 : map φ c.f ∈ (Ideal.span (Set.range fun k => map φ (c.g k))).radical := by
    rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := Ω),
      MvPolynomial.mem_vanishingIdeal_iff]
    intro y hy
    by_contra h4
    refine hn y ((mem_constructible_iff _ S).2 ⟨c, hc, fun k => ?_, ?_⟩)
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

theorem is_constructible_family.congr (h : is_constructible_family P) (k : ∀ (Ω : Type) [Field Ω]
    [IsAlgClosed Ω] (e : A →+* Ω) x,
    P Ω e x ↔ Q Ω e x) : is_constructible_family Q := by
  obtain ⟨C, h1, h2⟩ := h
  exact ⟨C, h1, fun Ω _ _ e x => (k Ω e x).symm.trans (h2 Ω e x)⟩

theorem is_constructible_family.eq (s t : MvPolynomial ι A) :
    is_constructible_family fun _ _ e x => eval₂ e x s = eval₂ e x t := by
  exact ⟨_, (PrimeSpectrum.isConstructible_basicOpen (f := s - t)).compl, fun _ _ _ _ _ => by
    simp [sub_eq_zero]⟩

theorem is_constructible_family.neg_2 (h : is_constructible_family P) :
    is_constructible_family fun Ω _ e x => ¬ P Ω e x := by
  obtain ⟨C, h1, h2⟩ := h
  exact ⟨Cᶜ, h1.compl, fun Ω _ _ e x => not_congr (h2 Ω e x)⟩

theorem is_constructible_family.and_2_x (h : is_constructible_family P)
    (k : is_constructible_family Q) : is_constructible_family fun Ω _ e x => P Ω e x ∧ Q Ω e x := by
  obtain ⟨C, h1, h2⟩ := h
  obtain ⟨D, ceiling_quotient_formula, degree_formula_local_embedding_approximation⟩ := k
  exact ⟨C ∩ D, h1.inter ceiling_quotient_formula, fun Ω _ _ e x => and_congr (h2 Ω e x) (degree_formula_local_embedding_approximation Ω e x)⟩

theorem is_constructible_family.finite_and {α : Type} [Finite α] {P : α →
    parametric_family A ι} (h : ∀ a, is_constructible_family (P a)) :
    is_constructible_family fun Ω _ e x => ∀ a, P a Ω e x := by
  choose C h1 h2 using h
  exact ⟨⋂ a, C a, .iInter h1, fun Ω _ _ e x =>
    (forall_congr' fun a => h2 a Ω e x).trans Set.mem_iInter.symm⟩

theorem is_constructible_family.subst (h : is_constructible_family P) (φ : A →+* A') (t : ι →
    MvPolynomial κ A') :
    is_constructible_family fun Ω _ e x => P Ω (e.comp φ) fun i => eval₂ e x (t i) := by
  obtain ⟨C, h1, h2⟩ := h
  refine ⟨_, comap_preserves_constructible_nullstellensatz_parametrization h1 (eval₂Hom (MvPolynomial.C.comp φ) t),
    fun Ω _ _ e x =>
    (h2 Ω _ _).trans (iff_of_eq (congrArg (· ∈ C) (PrimeSpectrum.ext ?_)))⟩
  refine Eq.trans (congrArg RingHom.ker (ringHom_ext (fun a => ?_) fun i => ?_))
    (RingHom.comap_ker _ _).symm <;> simp

theorem is_constructible_family.exists_2 [Finite κ]
    {P : ∀ (Ω : Type) [Field Ω], (A →+* Ω) → (ι → Ω) → (κ → Ω) → Prop}
    (h : is_constructible_family fun Ω _ e (x : ι ⊕ κ → Ω) => P Ω e (fun i => x (.inl i)) fun i =>
      x (.inr i)) :
    is_constructible_family fun Ω _ e x => ∃ y, P Ω e x y := by
  obtain ⟨C, h1, h2⟩ := h
  let ψ : MvPolynomial (ι ⊕ κ) A →+* MvPolynomial κ (MvPolynomial ι A) :=
    eval₂Hom (MvPolynomial.C.comp MvPolynomial.C) (Sum.elim (fun i => MvPolynomial.C (X i)) X)
  have h3 := comap_preserves_constructible_nullstellensatz_parametrization h1 ψ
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
      (constructible_surjective_lift _ h3 hq e).imp fun y => (key Ω _ x y).2⟩⟩
  exact (RingHom.comap_ker _ _).trans (congrArg RingHom.ker (eval₂Hom_comp_C _ _))

theorem is_constructible_family.split_sum_type [Finite κ]
    {P : ∀ (Ω : Type) [Field Ω], (A →+* Ω) → (ι → Ω) → (κ → Ω) → Prop}
    (h : is_constructible_family fun Ω _ e (x : ι ⊕ κ → Ω) => P Ω e (fun i => x (.inl i)) fun i =>
      x (.inr i)) :
    is_constructible_family fun Ω _ e x => ∀ y, P Ω e x y := by
  exact (is_constructible_family.exists_2 (P := fun Ω _ e x y =>
    ¬ P Ω e x y) h.neg_2).neg_2.congr fun _ _ _ _ _ => by simp

theorem is_constructible_family.linear_substitution_nullstellensatz_parametrization [Finite κ] (s : κ → ι) :
    is_constructible_family (fun _ _ _ x => (fun i => x (s i)) = 0 : parametric_family A ι) := by
  exact (is_constructible_family.finite_and fun i =>
    is_constructible_family.eq (X (s i)) 0).congr fun _ _ _ _ _ => by simp [funext_iff]

theorem is_constructible_family.eval_substitution {J : Type} [Finite J] {d : J →
    Type} (S : Finset (MvPolynomial (Σ j, d j) A))
    (t : ∀ j, d j → MvPolynomial ι A) :
    is_constructible_family fun _ _ e x => multivariate_poly_vanishing_on_parametrized_set e S fun j i => eval₂ e x (t j i) := by
  refine is_constructible_family.split_sum_type (κ := J) (P := fun _ _ e x c => ∀ m ∈ S,
    eval₂ e (fun z => c z.1 * eval₂ e x (t z.1 z.2)) m = 0) ?_
  have k := fun m : S => (is_constructible_family.eq m.1 0).subst (κ := ι ⊕ J) (RingHom.id A)
    fun z => X (.inr z.1) * rename .inl (t z.1 z.2)
  refine (is_constructible_family.finite_and k).congr fun _ _ _ _ _ => ?_
  simp [eval₂_rename, Function.comp_def]

end multivariate_polynomial_homogeneous.nullstellensatz_parametrization

namespace multivariate_polynomial_homogeneous.nullstellensatz_parametrization

open MvPolynomial
variable {J K : Type} [Finite J] [Finite K] {ι : J → Type} {κ : K → Type}

noncomputable def parametrize_poly_nullstellensatz_parametrization {A R : Type} [CommRing A] [CommRing R] (e : A →+* R)
    (P : ∀ j, ι j → R) (m : MvPolynomial (Σ j, ι j) A) : MvPolynomial J R :=
  eval₂ (C.comp e) (fun x => X x.1 * C (P x.1 x.2)) m

private theorem parametrize_poly_eval_commutes {A R : Type} [CommRing A] [CommRing R] (e : A →+* R)
    (P : ∀ j, ι j → R) (m : MvPolynomial (Σ j, ι j) A) (c : J → R) :
    eval c (parametrize_poly_nullstellensatz_parametrization e P m) = eval₂ e (fun x => c x.1 * P x.1 x.2) m := by
  rw [parametrize_poly_nullstellensatz_parametrization, eval₂_comp_left]
  congr 1
  · ext; simp
  · funext x; simp

private theorem parametrize_poly_map {A R R' : Type} [CommRing A] [CommRing R] [CommRing R']
    (g : R →+* R')
    (e : A →+* R) (P : ∀ j, ι j → R) (m : MvPolynomial (Σ j, ι j) A) :
    MvPolynomial.map g (parametrize_poly_nullstellensatz_parametrization e P m) = parametrize_poly_nullstellensatz_parametrization (g.comp e) (fun j i => g (P j i)) m := by
  rw [parametrize_poly_nullstellensatz_parametrization, eval₂_comp_left, parametrize_poly_nullstellensatz_parametrization]
  congr 1
  · ext1; simp
  · funext x; simp

private theorem of_parametrize_zero {A Ω : Type} [CommRing A] [Field Ω]
    {e : A →+* Ω}
    {S : Finset (MvPolynomial (Σ j, ι j) A)} {P : ∀ j, ι j → Ω}
    (h : ∀ m ∈ S, parametrize_poly_nullstellensatz_parametrization e P m = 0) : multivariate_poly_vanishing_on_parametrized_set e S P := fun c m hm => by
  rw [← parametrize_poly_eval_commutes, h m hm, map_zero]

private theorem iff_parametrize_zero {A Ω : Type} [CommRing A] [Field Ω]
    [Infinite Ω]
    {e : A →+* Ω}
    {S : Finset (MvPolynomial (Σ j, ι j) A)} {P : ∀ j, ι j → Ω} :
    multivariate_poly_vanishing_on_parametrized_set e S P ↔ ∀ m ∈ S, parametrize_poly_nullstellensatz_parametrization e P m = 0 :=
  ⟨fun h m hm => MvPolynomial.funext fun c => by
    rw [parametrize_poly_eval_commutes, h c m hm, map_zero], of_parametrize_zero⟩

private theorem iff_predicate_transfer {A Ω : Type} [CommRing A] [Field Ω] {e : A →+* Ω}
    {S : Finset (MvPolynomial (Σ j, ι j) A)} {Q : (∀ j, ι j → Ω) → Prop}
    (h : ∀ P, (∀ m ∈ S, eval₂ e (fun x => P x.1 x.2) m = 0) ↔ Q P)
    (k : ∀ P (c : J → Ω), Q P → Q fun j => c j • P j) (P : ∀ j, ι j → Ω) :
      multivariate_poly_vanishing_on_parametrized_set e S P ↔ Q P :=
  ⟨fun a => (h P).1 (by simpa using a 1), fun a c => (h _).2 (k P c a)⟩

theorem multivariate_poly_vanishing_on_parametrized_set.smul {A Ω : Type} [CommRing A] [Field Ω] {e : A →+* Ω}
    {S : Finset (MvPolynomial (Σ j, ι j) A)} {P : ∀ j, ι j → Ω} (h : multivariate_poly_vanishing_on_parametrized_set e S P)
      (c : J → Ω) :
    multivariate_poly_vanishing_on_parametrized_set e S fun j => c j • P j := fun c' m hm => by
  simpa only [Pi.smul_apply, smul_eq_mul, ← mul_assoc] using h (fun j => c' j * c j) m hm

theorem multivariate_poly_vanishing_on_parametrized_set.reduce {A R Ω Ω' : Type} [CommRing A] [CommRing R] [Field Ω] [Infinite Ω]
    [Field Ω']
    {f : R →+* Ω} (hf : Function.Injective f) (g : R →+* Ω') {e : A →+* R}
    {S : Finset (MvPolynomial (Σ j, ι j) A)} {P : ∀ j, ι j → R}
    (h : multivariate_poly_vanishing_on_parametrized_set (f.comp e) S fun j i => f (P j i)) :
      multivariate_poly_vanishing_on_parametrized_set (g.comp e) S fun j i => g (P j i) :=
  of_parametrize_zero fun m hm => by
    have := iff_parametrize_zero.1 h m hm
    rw [← parametrize_poly_map, map_eq_zero_iff _ (map_injective f hf)] at this
    rw [← parametrize_poly_map, this, map_zero]

theorem multivariate_poly_vanishing_on_parametrized_set.map {A Ω Ω' : Type} [CommRing A] [Field Ω] [Infinite Ω] [Field Ω']
    (f : Ω →+* Ω')
    {e : A →+* Ω} {S : Finset (MvPolynomial (Σ j, ι j) A)} {P : ∀ j, ι j → Ω} :
    multivariate_poly_vanishing_on_parametrized_set (f.comp e) S (fun j i => f (P j i)) ↔ multivariate_poly_vanishing_on_parametrized_set e S P :=
  have := Infinite.of_injective f f.injective
  ⟨fun h => h.reduce f.injective (RingHom.id Ω),
    fun h => multivariate_poly_vanishing_on_parametrized_set.reduce (f := RingHom.id Ω) Function.injective_id f h⟩

private theorem valuation_subring_factorization_nullstellensatz_parametrization {R Ω : Type} [CommRing R] [Field Ω] (φ : R →+* Ω)
    (q : Ideal R) [q.IsPrime]
    (h : RingHom.ker φ ≤ q) : ∃ (V : ValuationSubring Ω) (ψ : R →+* V),
      V.subtype.comp ψ = φ ∧ ∀ x, x ∈ q ↔ ¬ IsUnit (ψ x) := by
  have hu : ∀ y : q.primeCompl, IsUnit (φ y) := fun y => isUnit_iff_ne_zero.2 fun k => y.2 (h k)
  obtain ⟨V, hV, hl⟩ := IsLocalRing.exists_factor_valuationRing
    (IsLocalization.lift (S := Localization.AtPrime q) hu)
  refine ⟨V, ((IsLocalization.lift hu).codRestrict V.toSubring hV).comp
    (algebraMap R (Localization.AtPrime q)), RingHom.ext fun x => IsLocalization.lift_eq hu x,
    fun x => ?_⟩
  rw [← IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime q) q x,
    IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  exact not_congr (isUnit_map_iff ((IsLocalization.lift hu).codRestrict V.toSubring hV) _).symm

private theorem prime_spectrum_alg_closed_factorization {R : Type} [CommRing R]
    {p q : PrimeSpectrum R}
    (h : p.asIdeal ≤ q.asIdeal) :
    ∃ (Ω Ω' : Type) (_ : Field Ω) (_ : IsAlgClosed Ω) (_ : Field Ω') (_ : IsAlgClosed Ω')
      (V : ValuationSubring Ω) (φ : R →+* V) (g : V →+* Ω'),
      RingHom.ker (V.subtype.comp φ) = p.asIdeal ∧ RingHom.ker (g.comp φ) = q.asIdeal := by
  have hφ : RingHom.ker ((algebraMap p.asIdeal.ResidueField
      (AlgebraicClosure p.asIdeal.ResidueField)).comp (algebraMap R _)) = p.asIdeal := by
    rw [RingHom.ker_comp_of_injective _ (RingHom.injective _), Ideal.ker_algebraMap_residueField]
  obtain ⟨V, ψ, h1, h2⟩ := valuation_subring_factorization_nullstellensatz_parametrization _ q.asIdeal (hφ.le.trans h)
  refine ⟨_, AlgebraicClosure (IsLocalRing.ResidueField V), inferInstance, inferInstance,
    inferInstance, inferInstance, V, ψ,
    (algebraMap (IsLocalRing.ResidueField V) _).comp (IsLocalRing.residue V),
    (congrArg RingHom.ker h1).trans hφ, Ideal.ext fun x => ?_⟩
  rw [RingHom.mem_ker, RingHom.comp_apply, RingHom.comp_apply, map_eq_zero,
    IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, h2]

def exists_nonzero_extension_nullstellensatz_parametrization_2 {F Ω : Type} [CommRing F] [Field Ω] (e : F →+* Ω)
    (S : Finset (MvPolynomial (Σ x : J ⊕ K, Sum.elim ι κ x) F)) (P : ∀ j, ι j → Ω) : Prop :=
  ∃ Q : ∀ k, κ k → Ω, (∀ k, Q k ≠ 0) ∧ multivariate_poly_vanishing_on_parametrized_set e S (Sum.rec (motive := fun x =>
    Sum.elim ι κ x → Ω) P Q)

private theorem exists_nonzero_extension_nullstellensatz_parametrization_3 {F : Type} [CommRing F] [∀ k, Finite (κ k)]
    (S : Finset (MvPolynomial (Σ x : J ⊕ K, Sum.elim ι κ x) F)) :
    is_constructible_family fun _ _ e (x : (Σ j, ι j) → _) => exists_nonzero_extension_nullstellensatz_parametrization_2 e S fun j i =>
      x ⟨j, i⟩ := by
  have d1 := (is_constructible_family.finite_and fun k : K =>
    (is_constructible_family.linear_substitution_nullstellensatz_parametrization (A := F)
      fun i : κ k => (Sum.inr ⟨k, i⟩ : (Σ j, ι j) ⊕ Σ k, κ k)).neg_2).and_2_x
    (is_constructible_family.eval_substitution S (Sum.rec (motive := fun x => Sum.elim ι κ x →
      MvPolynomial ((Σ j, ι j) ⊕ Σ k, κ k) F)
      (fun j i => X (.inl ⟨j, i⟩)) fun k i => X (.inr ⟨k, i⟩)))
  have d2 := is_constructible_family.exists_2 (A := F) (ι := Σ j, ι j) (κ := Σ k,
    κ k) (P := fun Ω _ e x y =>
    (∀ k, (fun i => y ⟨k, i⟩) ≠ 0) ∧ multivariate_poly_vanishing_on_parametrized_set e S (Sum.rec (motive := fun x =>
      Sum.elim ι κ x → Ω)
      (fun j i => x ⟨j, i⟩) fun k i => y ⟨k, i⟩)) (d1.congr fun Ω _ _ e x => by
        refine and_congr Iff.rfl (iff_of_eq (congrArg _ ?_))
        funext z i
        rcases z with j | k <;> exact eval₂_X _ _ _)
  exact d2.congr fun Ω _ _ e x => ⟨fun ⟨y, h⟩ => ⟨_, h⟩, fun ⟨Q, h⟩ => ⟨fun x => Q x.1 x.2, h⟩⟩

private theorem valuation_ring_transfer {F Ω Ω' : Type} [CommRing F] [Field Ω] [Infinite Ω]
    [Field Ω']
    [∀ k, Finite (κ k)] {S : Finset (MvPolynomial (Σ x : J ⊕ K, Sum.elim ι κ x) F)}
    (V : ValuationSubring Ω) (e : F →+* V) (g : V →+* Ω') (P : ∀ j, ι j → V)
    (h : exists_nonzero_extension_nullstellensatz_parametrization_2 (V.subtype.comp e) S fun j i => V.subtype (P j i)) :
    exists_nonzero_extension_nullstellensatz_parametrization_2 (g.comp e) S fun j i => g (P j i) := by
  obtain ⟨Q, vandermonde_and_nonvanishing, hQ⟩ := h
  have : ∀ k, ∃ i, Q k i ≠ 0 ∧ ∀ i', (Q k i)⁻¹ * Q k i' ∈ V := fun k => by
    obtain ⟨i0, h0⟩ := Function.ne_iff.1 (vandermonde_and_nonvanishing k)
    have : Nonempty (κ k) := ⟨i0⟩
    obtain ⟨i, hi⟩ := Finite.exists_max fun i => V.valuation (Q k i)
    have n0 : Q k i ≠ 0 := fun z => h0 (by simpa [z] using hi i0)
    refine ⟨i, n0, fun i' => ?_⟩
    rw [← V.valuation_le_one_iff, map_mul, map_inv₀]
    exact inv_mul_le_one_of_le₀ (hi i') zero_le
  choose i n0 hi using this
  let W : ∀ x, Sum.elim ι κ x → V :=
    Sum.rec (motive := fun x => Sum.elim ι κ x → V) P fun k a => ⟨_, hi k a⟩
  have e1 : (fun x a => V.subtype (W x a)) =
      fun x => Sum.elim (1 : J → Ω) (fun k => (Q k (i k))⁻¹) x •
        Sum.rec (motive := fun x => Sum.elim ι κ x → Ω) (fun j i => V.subtype (P j i)) Q x := by
    funext z a
    rcases z with j | k
    · exact (one_mul _).symm
    · rfl
  have h3 := multivariate_poly_vanishing_on_parametrized_set.reduce (S := S) (f := V.subtype) (e := e) Subtype.val_injective g
    (P := W)
    (by rw [e1]; exact hQ.smul _)
  refine ⟨fun k a => g ⟨_, hi k a⟩, fun k z => ?_, ?_⟩
  · have : g ⟨_, hi k (i k)⟩ = 0 := congrFun z (i k)
    rw [show (⟨_, hi k (i k)⟩ : V) = 1 from Subtype.ext (inv_mul_cancel₀ (n0 k)), map_one] at this
    exact one_ne_zero this
  · refine Eq.mp (congrArg _ ?_) h3
    funext z a
    rcases z with j | k <;> rfl

theorem multivariate_poly_vanishing_on_parametrized_set.exists_elimination_set {F : Type} [Field F] [∀ j, Finite (ι j)] [∀ k,
    Finite (κ k)]
    (S : Finset (MvPolynomial (Σ x : J ⊕ K, Sum.elim ι κ x) F)) :
    ∃ S' : Finset (MvPolynomial (Σ j, ι j) F), ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω]
      (e : F →+* Ω) (P : ∀ j, ι j → Ω), multivariate_poly_vanishing_on_parametrized_set e S' P ↔ ∃ Q : ∀ k, κ k → Ω,
        (∀ k, Q k ≠ 0) ∧
        multivariate_poly_vanishing_on_parametrized_set e S (Sum.rec (motive := fun x => Sum.elim ι κ x → Ω) P Q) := by
  obtain ⟨D, hD, h⟩ := exists_nonzero_extension_nullstellensatz_parametrization_3 S
  have h' : ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (ψ : MvPolynomial (Σ j, ι j) F →+* Ω)
      (p : PrimeSpectrum _), RingHom.ker ψ = p.asIdeal →
      (exists_nonzero_extension_nullstellensatz_parametrization_2 (ψ.comp C) S (fun j i => ψ (X ⟨j, i⟩)) ↔ p ∈ D) := fun Ω _ _ ψ p hp => by
    refine (h Ω (ψ.comp C) fun x => ψ (X x)).trans (iff_of_eq (congrArg _ (PrimeSpectrum.ext ?_)))
    refine Eq.trans (congrArg RingHom.ker ?_) hp
    ext <;> simp
  have cl : IsClosed D := PrimeSpectrum.isClosed_of_stableUnderSpecialization_of_isConstructible
    (fun p q hpq hp => by
      obtain ⟨Ω, Ω', _, _, _, _, V, φ, g, h1, h2⟩ :=
        prime_spectrum_alg_closed_factorization (p := p) (q := q)
        ((PrimeSpectrum.le_iff_specializes p q).2 hpq)
      exact (h' Ω' _ q h2).1 (valuation_ring_transfer V (φ.comp C) g (fun j i => φ (X ⟨j, i⟩))
        ((h' Ω _ p h1).2 hp))) hD
  obtain ⟨I, rfl⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal _).1 cl
  obtain ⟨S', rfl⟩ := IsNoetherian.noetherian I
  refine ⟨S', fun Ω _ _ e => iff_predicate_transfer (Q := exists_nonzero_extension_nullstellensatz_parametrization_2 e S) (fun P =>
    ?_) ?_⟩
  · refine Iff.trans ?_ (h Ω e fun x => P x.1 x.2).symm
    erw [PrimeSpectrum.zeroLocus_span]
    rfl
  · rintro P c ⟨Q, vandermonde_and_nonvanishing, hQ⟩
    refine ⟨Q, vandermonde_and_nonvanishing, Eq.mp (congrArg _ ?_) (hQ.smul (Sum.elim c 1))⟩
    funext z
    rcases z with j | k
    · rfl
    · exact one_smul _ _

end multivariate_polynomial_homogeneous.nullstellensatz_parametrization
