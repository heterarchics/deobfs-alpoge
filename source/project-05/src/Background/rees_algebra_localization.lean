import Mathlib
import Background.blowup_scheme_morphism
import Background.rees_algebra_graded

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace ideal_sheaf_smooth_resolution

universe u v

section Ring

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S]

def polynomial_eval_to_localization_away (φ : R →+* S) (s : S) : Polynomial R →+* Localization.Away s :=
  Polynomial.eval₂RingHom
    (((algebraMap S (Localization.Away s)) : S →+* Localization.Away s).comp φ)
    (Localization.Away.invSelf s)

theorem polynomial_eval_monomial_formula (φ : R →+* S) (s : S) (n : ℕ) (r : R) :
    polynomial_eval_to_localization_away φ s (Polynomial.monomial n r) =
      algebraMap S (Localization.Away s) (φ r) * Localization.Away.invSelf s ^ n := by
  simp [polynomial_eval_to_localization_away]

theorem ideal_power_divisibility_in_localization (I : Ideal R) (φ : R →+* S) (s : S)
    (hI : Ideal.map φ I = Ideal.span {s}) (n : ℕ) (r : R) (hr : r ∈ I ^ n) :
    ∃ c : S, φ r = c * s ^ n := by
  have hmem : φ r ∈ Ideal.span {s ^ n} := by
    have h1 : φ r ∈ Ideal.map φ (I ^ n) := Ideal.mem_map_of_mem φ hr
    rwa [Ideal.map_pow, hI, Ideal.span_singleton_pow] at h1
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hmem
  exact ⟨c, by rw [hc, mul_comm]⟩

private theorem away_mul_inv_self {T : Type v} [CommRing T] (t : T) :
    algebraMap T (Localization.Away t) t * Localization.Away.invSelf t = 1 := by
  have h : Localization.Away.invSelf t
      = Localization.mk 1 ⟨t, Submonoid.mem_powers t⟩ := rfl
  rw [h, Localization.mk_eq_mk', mul_comm, IsLocalization.mk'_spec, map_one]

theorem exists_lift_away_reesAlgebra (I : Ideal R) (φ : R →+* S) (s : S)
    (hI : Ideal.map φ I = Ideal.span {s}) (p : ↥(reesAlgebra I)) :
    ∃ c : S, algebraMap S (Localization.Away s) c = polynomial_eval_to_localization_away φ s (p : Polynomial R) := by
  have hmem : ∀ i : ℕ, (p : Polynomial R).coeff i ∈ I ^ i := by
    have hp := p.2
    rw [mem_reesAlgebra_iff] at hp
    exact hp
  have key : ∀ i : ℕ, ∃ c : S, φ ((p : Polynomial R).coeff i) = c * s ^ i := fun i =>
    ideal_power_divisibility_in_localization I φ s hI i ((p : Polynomial R).coeff i) (hmem i)
  choose c hc using key
  refine ⟨∑ i ∈ Finset.range ((p : Polynomial R).natDegree + 1), c i, ?_⟩
  have h_intro_57 : polynomial_eval_to_localization_away φ s (p : Polynomial R) =
      Polynomial.eval₂
        (((algebraMap S (Localization.Away s)) : S →+* Localization.Away s).comp φ)
        (Localization.Away.invSelf s) (p : Polynomial R) := rfl
  rw [map_sum, h_intro_57, Polynomial.eval₂_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [RingHom.comp_apply, hc i, map_mul, map_pow, mul_assoc, ← mul_pow,
    away_mul_inv_self s, one_pow, mul_one]

def reesAlgebra_lift (I : Ideal R) (φ : R →+* S) (s : S)
    (hI : Ideal.map φ I = Ideal.span {s}) (_hs : s ∈ nonZeroDivisors S)
    (p : ↥(reesAlgebra I)) : S :=
  (exists_lift_away_reesAlgebra I φ s hI p).choose

theorem reesAlgebra_lift_spec (I : Ideal R) (φ : R →+* S) (s : S)
    (hI : Ideal.map φ I = Ideal.span {s}) (hs : s ∈ nonZeroDivisors S)
    (p : ↥(reesAlgebra I)) :
    algebraMap S (Localization.Away s) (reesAlgebra_lift I φ s hI hs p) =
      polynomial_eval_to_localization_away φ s (p : Polynomial R) :=
  (exists_lift_away_reesAlgebra I φ s hI p).choose_spec

private theorem reesAlgebra_lift_one (I : Ideal R) (φ : R →+* S) (s : S)
    (hI : Ideal.map φ I = Ideal.span {s}) (hs : s ∈ nonZeroDivisors S) :
    reesAlgebra_lift I φ s hI hs 1 = 1 := by
  have hinj : Function.Injective (algebraMap S (Localization.Away s)) :=
    IsLocalization.injective (Localization.Away s) (Submonoid.powers_le.mpr hs)
  apply hinj
  rw [reesAlgebra_lift_spec I φ s hI hs 1]
  simp

private theorem reesAlgebra_lift_mul (I : Ideal R) (φ : R →+* S) (s : S)
    (hI : Ideal.map φ I = Ideal.span {s}) (hs : s ∈ nonZeroDivisors S)
    (p q : ↥(reesAlgebra I)) :
    reesAlgebra_lift I φ s hI hs (p * q) = reesAlgebra_lift I φ s hI hs p * reesAlgebra_lift I φ s hI hs q := by
  have hM : Submonoid.powers s ≤ nonZeroDivisors S := by
    intro x hx
    obtain ⟨n, rfl⟩ := hx
    exact pow_mem hs n
  have hinj : Function.Injective (algebraMap S (Localization.Away s)) :=
    IsLocalization.injective (S := Localization.Away s) (M := Submonoid.powers s) hM
  apply hinj
  have hcoe : ((p * q : ↥(reesAlgebra I)) : Polynomial R)
      = (p : Polynomial R) * (q : Polynomial R) := rfl
  rw [map_mul, reesAlgebra_lift_spec, reesAlgebra_lift_spec, reesAlgebra_lift_spec, hcoe, map_mul]

private theorem reesAlgebra_lift_zero (I : Ideal R) (φ : R →+* S) (s : S)
    (hI : Ideal.map φ I = Ideal.span {s}) (hs : s ∈ nonZeroDivisors S) :
    reesAlgebra_lift I φ s hI hs 0 = 0 := by
  have hinj : Function.Injective (algebraMap S (Localization.Away s)) :=
    IsLocalization.injective (Localization.Away s) (Submonoid.powers_le.mpr hs)
  apply hinj
  rw [reesAlgebra_lift_spec I φ s hI hs 0]
  simp

private theorem reesAlgebra_lift_add (I : Ideal R) (φ : R →+* S) (s : S)
    (hI : Ideal.map φ I = Ideal.span {s}) (hs : s ∈ nonZeroDivisors S)
    (p q : ↥(reesAlgebra I)) :
    reesAlgebra_lift I φ s hI hs (p + q) = reesAlgebra_lift I φ s hI hs p + reesAlgebra_lift I φ s hI hs q := by
  have hM : Submonoid.powers s ≤ nonZeroDivisors S := by
    intro x hx
    obtain ⟨n, rfl⟩ := hx
    exact pow_mem hs n
  have hinj : Function.Injective (algebraMap S (Localization.Away s)) :=
    IsLocalization.injective (S := Localization.Away s) (M := Submonoid.powers s) hM
  apply hinj
  have hcoe : ((p + q : ↥(reesAlgebra I)) : Polynomial R)
      = (p : Polynomial R) + (q : Polynomial R) := rfl
  rw [map_add, reesAlgebra_lift_spec, reesAlgebra_lift_spec, reesAlgebra_lift_spec, hcoe, map_add]

def reesAlgebra_lift_ringHom (I : Ideal R) (φ : R →+* S) (s : S)
    (hI : Ideal.map φ I = Ideal.span {s}) (hs : s ∈ nonZeroDivisors S) :
    ↥(reesAlgebra I) →+* S where
  toFun := reesAlgebra_lift I φ s hI hs
  map_one' := reesAlgebra_lift_one I φ s hI hs
  map_mul' := reesAlgebra_lift_mul I φ s hI hs
  map_zero' := reesAlgebra_lift_zero I φ s hI hs
  map_add' := reesAlgebra_lift_add I φ s hI hs

theorem reesAlgebra_lift_ringHom_coe (I : Ideal R) (φ : R →+* S) (s : S)
    (hI : Ideal.map φ I = Ideal.span {s}) (hs : s ∈ nonZeroDivisors S)
    (p : ↥(reesAlgebra I)) :
    reesAlgebra_lift_ringHom I φ s hI hs p = reesAlgebra_lift I φ s hI hs p := rfl

theorem reesAlgebra_lift_ringHom_comp_algebraMap (I : Ideal R) (φ : R →+* S) (s : S)
    (hI : Ideal.map φ I = Ideal.span {s}) (hs : s ∈ nonZeroDivisors S) (r : R) :
    reesAlgebra_lift_ringHom I φ s hI hs (algebraMap R ↥(reesAlgebra I) r) = φ r := by
  have hinj : Function.Injective (algebraMap S (Localization.Away s)) :=
    IsLocalization.injective (Localization.Away s) (Submonoid.powers_le.mpr hs)
  apply hinj
  rw [reesAlgebra_lift_ringHom_coe, reesAlgebra_lift_spec I φ s hI hs]
  have hcoe : ((algebraMap R ↥(reesAlgebra I) r : ↥(reesAlgebra I)) : Polynomial R)
      = Polynomial.C r := rfl
  rw [hcoe]
  simp [polynomial_eval_to_localization_away]

theorem reesAlgebra_lift_ringHom_of_mem (I : Ideal R) (φ : R →+* S) (s : S)
    (hI : Ideal.map φ I = Ideal.span {s}) (hs : s ∈ nonZeroDivisors S)
    (b : R) (hb : b ∈ I) (hbs : φ b = s) :
    reesAlgebra_lift_ringHom I φ s hI hs (rees_algebra_of_mem I b hb) = 1 := by
  have hinj : Function.Injective (algebraMap S (Localization.Away s)) :=
    IsLocalization.injective (Localization.Away s) (Submonoid.powers_le.mpr hs)
  apply hinj
  rw [reesAlgebra_lift_ringHom_coe, reesAlgebra_lift_spec I φ s hI hs, map_one, rees_algebra_of_mem_coe,
    polynomial_eval_monomial_formula, hbs, pow_one]
  exact away_mul_inv_self s

theorem reesAlgebra_lift_ringHom_of_subtype (I : Ideal R) (φ : R →+* S) (s : S)
    (hI : Ideal.map φ I = Ideal.span {s}) (hs : s ∈ nonZeroDivisors S)
    (a : ↥I) (ha : φ (a : R) = s) :
    reesAlgebra_lift_ringHom I φ s hI hs (rees_algebra_of_ideal_elem I a) = 1 := by
  have hinj : Function.Injective (algebraMap S (Localization.Away s)) :=
    IsLocalization.injective (Localization.Away s) (Submonoid.powers_le.mpr hs)
  apply hinj
  rw [reesAlgebra_lift_ringHom_coe, reesAlgebra_lift_spec I φ s hI hs, rees_algebra_of_ideal_elem_coe, polynomial_eval_monomial_formula, ha,
    pow_one, away_mul_inv_self,
    map_one (algebraMap S (Localization.Away s))]

end Ring

section Scheme

variable {R : Type u} [CommRing R]

def scheme_to_affine_ringHom {W : Scheme.{u}} (g : W ⟶ Spec (CommRingCat.of R)) : R →+* Γ(W, ⊤) :=
  ((Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ g.appTop).hom

theorem scheme_to_affine_ringHom_def {W : Scheme.{u}} (g : W ⟶ Spec (CommRingCat.of R)) :
    scheme_to_affine_ringHom g = ((Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ g.appTop).hom := rfl

private def homogeneous_localization_away_val_ringHom {B : Type u} [CommRing B] (J : Ideal B) (a : ↥J) :
    HomogeneousLocalization.Away (reesAlgebra_degree_component J) (rees_algebra_of_ideal_elem J a) →+*
      Localization.Away (rees_algebra_of_ideal_elem J a) where
  toFun := HomogeneousLocalization.val
  map_one' := by simp
  map_mul' := fun p q => by simp
  map_zero' := by simp
  map_add' := fun p q => by simp

private theorem away_val_eq_homogeneous_localization_val {B : Type u} [CommRing B] (J : Ideal B) (a : ↥J)
    (p : HomogeneousLocalization.Away (reesAlgebra_degree_component J) (rees_algebra_of_ideal_elem J a)) :
    homogeneous_localization_away_val_ringHom J a p = HomogeneousLocalization.val p := rfl

private theorem rees_algebra_powers_is_unit {B : Type u} [CommRing B] (J : Ideal B)
    {T : Type v} [CommRing T] (φ : B →+* T) (a : ↥J)
    (hgen : Ideal.map φ J = Ideal.span {φ (a : B)})
    (hnzd : φ (a : B) ∈ nonZeroDivisors T) :
    ∀ y : Submonoid.powers (rees_algebra_of_ideal_elem J a),
      IsUnit (reesAlgebra_lift_ringHom J φ (φ (a : B)) hgen hnzd (y : ↥(reesAlgebra J))) := by
  intro y
  obtain ⟨n, hn⟩ := y.2
  have hy : (y : ↥(reesAlgebra J)) = rees_algebra_of_ideal_elem J a ^ n := hn.symm
  rw [hy, map_pow, reesAlgebra_lift_ringHom_of_subtype J φ (φ (a : B)) hgen hnzd a rfl, one_pow]
  exact isUnit_one

private def dehomogenize_ring_hom {B : Type u} [CommRing B] (J : Ideal B)
    {T : Type v} [CommRing T] (φ : B →+* T) (a : ↥J)
    (hgen : Ideal.map φ J = Ideal.span {φ (a : B)})
    (hnzd : φ (a : B) ∈ nonZeroDivisors T) :
    HomogeneousLocalization.Away (reesAlgebra_degree_component J) (rees_algebra_of_ideal_elem J a) →+* T :=
  RingHom.comp
    (IsLocalization.lift (S := Localization.Away (rees_algebra_of_ideal_elem J a))
      (g := reesAlgebra_lift_ringHom J φ (φ (a : B)) hgen hnzd) (rees_algebra_powers_is_unit J φ a hgen hnzd))
    (homogeneous_localization_away_val_ringHom J a)

private theorem dehomogenize_of_homogenize_poly {B : Type u} [CommRing B] (J : Ideal B)
    {T : Type v} [CommRing T] (φ : B →+* T) (a : ↥J)
    (hgen : Ideal.map φ J = Ideal.span {φ (a : B)})
    (hnzd : φ (a : B) ∈ nonZeroDivisors T) (r : B) :
    dehomogenize_ring_hom J φ a hgen hnzd (away_localization_ring_hom J a r) = φ r := by
  have hcoe : ((algebraMap B ↥(reesAlgebra J) r : ↥(reesAlgebra J)) : Polynomial B)
      = Polynomial.C r := rfl
  have h1 : ((rees_algebra_degree_zero_ring_equiv J r : ↥(reesAlgebra_degree_component J 0)) : ↥(reesAlgebra J))
      = algebraMap B ↥(reesAlgebra J) r := by
    apply Subtype.ext
    rw [rees_algebra_ring_equiv_to_polynomial, hcoe]
  have hz : HomogeneousLocalization.val
        (HomogeneousLocalization.fromZeroRingHom (reesAlgebra_degree_component J)
          (Submonoid.powers (rees_algebra_of_ideal_elem J a)) (rees_algebra_degree_zero_ring_equiv J r))
      = Localization.mk ((rees_algebra_degree_zero_ring_equiv J r : ↥(reesAlgebra_degree_component J 0)) : ↥(reesAlgebra J)) 1 := rfl
  have complex_sign_to_zmod2 : HomogeneousLocalization.val (away_localization_ring_hom J a r)
      = algebraMap ↥(reesAlgebra J) (Localization.Away (rees_algebra_of_ideal_elem J a))
          (algebraMap B ↥(reesAlgebra J) r) := by
    rw [away_localization_ring_hom_eval, hz, h1, Localization.mk_one_eq_algebraMap]
  unfold dehomogenize_ring_hom
  rw [RingHom.comp_apply, away_val_eq_homogeneous_localization_val, complex_sign_to_zmod2, IsLocalization.lift_eq,
    reesAlgebra_lift_ringHom_comp_algebraMap]

theorem scheme_factor_through_blowup (I : Ideal R) {W : Scheme.{u}} [IsAffine W]
    (g : W ⟶ Spec (CommRingCat.of R)) (a : ↥I)
    (hgen : Ideal.map (scheme_to_affine_ringHom g) I = Ideal.span {scheme_to_affine_ringHom g (a : R)})
    (hnzd : scheme_to_affine_ringHom g (a : R) ∈ nonZeroDivisors Γ(W, ⊤)) :
    ∃ h : W ⟶ proj_scheme_of_ideal I,
      h ≫ blowup_to_spec_2.blowup_to_spec I = g ∧
        Set.range h.base ⊆ Set.range (blowup_away_open_immersion I a).base := by
  refine ⟨W.toSpecΓ ≫
      Spec.map (CommRingCat.ofHom (dehomogenize_ring_hom I (scheme_to_affine_ringHom g) a hgen hnzd)) ≫
        blowup_away_open_immersion I a, ?_, ?_⟩
  · have h2 : blowup_away_open_immersion I a ≫ blowup_to_spec_2.blowup_to_spec I
        = Spec.map (CommRingCat.ofHom (away_localization_ring_hom I a)) := by
      rw [spec_map_compatibility_ideal_sheaf_smooth_resolution, algebraMap_eq_away_localization_hom]
    have h3 : CommRingCat.ofHom (away_localization_ring_hom I a) ≫
          CommRingCat.ofHom (dehomogenize_ring_hom I (scheme_to_affine_ringHom g) a hgen hnzd)
        = CommRingCat.ofHom (scheme_to_affine_ringHom g) := by
      rw [← CommRingCat.ofHom_comp]
      exact congrArg CommRingCat.ofHom
        (RingHom.ext fun r => dehomogenize_of_homogenize_poly I (scheme_to_affine_ringHom g) a hgen hnzd r)
    have nat : W.toSpecΓ ≫ Spec.map g.appTop = g ≫ (Spec (CommRingCat.of R)).toSpecΓ := by
      rw [Scheme.toSpecΓ_naturality]
    have triangular_map : (Spec (CommRingCat.of R)).toSpecΓ ≫
        Spec.map (Scheme.ΓSpecIso (CommRingCat.of R)).inv = 𝟙 (Spec (CommRingCat.of R)) := by
      simp
    rw [Category.assoc, Category.assoc, h2, ← Spec.map_comp, h3, scheme_to_affine_ringHom_def,
      CommRingCat.ofHom_hom, Spec.map_comp, ← Category.assoc, nat, Category.assoc, triangular_map,
      Category.comp_id]
  · rintro x ⟨w, rfl⟩
    exact ⟨(W.toSpecΓ ≫
      Spec.map (CommRingCat.ofHom (dehomogenize_ring_hom I (scheme_to_affine_ringHom g) a hgen hnzd))).base w,
      by simp⟩

end Scheme

end ideal_sheaf_smooth_resolution
