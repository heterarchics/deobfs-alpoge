import Mathlib
import Background.blowup_scheme_morphism
import Background.rees_algebra_localization
import Background.spec_section_hom
import Background.rees_algebra_graded

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace ideal_sheaf_smooth_resolution

universe u v

def pullback_ideal (R : Type u) [CommRing R] {σ : Type v} (S : Finset σ) : Ideal (MvPolynomial σ R) :=
  Ideal.span ((MvPolynomial.X : σ → MvPolynomial σ R) '' (S : Set σ))

theorem variable_ideal_eq_span (R : Type u) [CommRing R] {σ : Type v} (S : Finset σ) :
    pullback_ideal R S = Ideal.span ((MvPolynomial.X : σ → MvPolynomial σ R) '' (S : Set σ)) := rfl

theorem variable_in_variable_ideal (R : Type u) [CommRing R] {σ : Type v} (S : Finset σ) {i : σ}
    (hi : i ∈ S) : (MvPolynomial.X i : MvPolynomial σ R) ∈ pullback_ideal R S :=
  Ideal.subset_span ⟨i, Finset.mem_coe.mpr hi, rfl⟩

def subalgebra_X_element (R : Type u) [CommRing R] {σ : Type v} (S : Finset σ) (i : σ) (hi : i ∈ S) :
    ↥(pullback_ideal R S) :=
  ⟨MvPolynomial.X i, variable_in_variable_ideal R S hi⟩

@[simp] theorem subalgebra_X_element_coe (R : Type u) [CommRing R] {σ : Type v} (S : Finset σ) (i : σ)
    (hi : i ∈ S) :
    ((subalgebra_X_element R S i hi : ↥(pullback_ideal R S)) : MvPolynomial σ R) = MvPolynomial.X i := rfl

private theorem reesAlgebra_ideal_membership {A : Type u} [CommRing A] (s : Set A)
    (P : Ideal ↥(reesAlgebra (Ideal.span s)))
    (hP : ∀ y ∈ s, ∀ hy : y ∈ Ideal.span s, rees_algebra_of_ideal_elem (Ideal.span s) ⟨y, hy⟩ ∈ P)
    (a : ↥(Ideal.span s)) : rees_algebra_of_ideal_elem (Ideal.span s) a ∈ P := by
  obtain ⟨r, hr⟩ := a
  induction hr using Submodule.span_induction with
  | mem x hx => exact hP x hx _
  | zero =>
      have e : rees_algebra_of_ideal_elem (Ideal.span s) (0 : ↥(Ideal.span s)) = 0 := by
        apply Subtype.ext
        simp [rees_algebra_of_ideal_elem_coe]
      show rees_algebra_of_ideal_elem (Ideal.span s) (0 : ↥(Ideal.span s)) ∈ P
      rw [e]
      exact P.zero_mem
  | add x y hx hy ihx ihy =>
      have e : rees_algebra_of_ideal_elem (Ideal.span s) ((⟨x, hx⟩ : ↥(Ideal.span s)) + ⟨y, hy⟩)
          = rees_algebra_of_ideal_elem (Ideal.span s) ⟨x, hx⟩ + rees_algebra_of_ideal_elem (Ideal.span s) ⟨y, hy⟩ := by
        apply Subtype.ext
        simp [rees_algebra_of_ideal_elem_coe]
      show rees_algebra_of_ideal_elem (Ideal.span s) ((⟨x, hx⟩ : ↥(Ideal.span s)) + ⟨y, hy⟩) ∈ P
      rw [e]
      exact P.add_mem ihx ihy
  | smul c x hx ih =>
      have e : rees_algebra_of_ideal_elem (Ideal.span s) (c • (⟨x, hx⟩ : ↥(Ideal.span s)))
          = c • rees_algebra_of_ideal_elem (Ideal.span s) ⟨x, hx⟩ := by
        apply Subtype.ext
        simp [rees_algebra_of_ideal_elem_coe, Polynomial.smul_monomial, smul_eq_mul]
      show rees_algebra_of_ideal_elem (Ideal.span s) (c • (⟨x, hx⟩ : ↥(Ideal.span s))) ∈ P
      rw [e, Algebra.smul_def]
      exact Ideal.mul_mem_left P _ ih

private theorem homogeneous_reesAlgebra_ideal_membership {A : Type u} [CommRing A] (s : Set A)
    (P : HomogeneousIdeal (reesAlgebra_degree_component (Ideal.span s)))
    (hP : ∀ y ∈ s, ∀ hy : y ∈ Ideal.span s, rees_algebra_of_ideal_elem (Ideal.span s) ⟨y, hy⟩ ∈ P)
    (a : ↥(Ideal.span s)) : rees_algebra_of_ideal_elem (Ideal.span s) a ∈ P :=
  reesAlgebra_ideal_membership s P.toIdeal (fun y hy hy2 => hP y hy hy2) a

theorem affine_cover_by_D_X (R : Type u) [CommRing R] {σ : Type v}
    (S : Finset σ) :
    (⨆ i : ↥S, Scheme.Hom.opensRange
        (blowup_away_open_immersion (pullback_ideal R S) (subalgebra_X_element R S i.1 i.2)))
      = (⊤ : (proj_scheme_of_ideal (pullback_ideal R S)).Opens) := by
  refine le_antisymm le_top ?_
  rw [SetLike.le_def]
  intro x _
  have h_in_closure : x ∈ (⨆ a : ↥(pullback_ideal R S),
      Proj.basicOpen (reesAlgebra_degree_component (pullback_ideal R S)) (rees_algebra_of_ideal_elem (pullback_ideal R S) a)) := by
    rw [blowup_basic_opens_cover]
    trivial
  obtain ⟨a, ha⟩ := TopologicalSpace.Opens.mem_iSup.mp h_in_closure
  by_contra hxn
  refine (Proj.mem_basicOpen ..).mp ha ?_
  refine homogeneous_reesAlgebra_ideal_membership
    ((MvPolynomial.X : σ → MvPolynomial σ R) '' (S : Set σ)) _ ?_ a
  intro y hy hy2
  obtain ⟨i, hiS, rfl⟩ := hy
  by_contra hcon
  refine hxn (TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨i, Finset.mem_coe.mp hiS⟩, ?_⟩)
  rw [blowup_away_opens_range]
  exact (Proj.mem_basicOpen ..).mpr hcon

theorem X_is_nonzero_divisor (R : Type u) [CommRing R] {σ : Type v} (i : σ) :
    (MvPolynomial.X i : MvPolynomial σ R) ∈ nonZeroDivisors (MvPolynomial σ R) := by
  have key : ∀ x : MvPolynomial σ R, x * MvPolynomial.X i = 0 → x = 0 := by
    intro x hx
    ext m
    have h := MvPolynomial.coeff_mul_X m i x
    rw [hx, MvPolynomial.coeff_zero] at h
    simp [← h]
  rw [mem_nonZeroDivisors_iff]
  exact ⟨fun x hx => key x (by rw [mul_comm]; exact hx), key⟩

def multiply_by_X_s_aeval (R : Type u) [CommRing R] {σ : Type v} [DecidableEq σ] (S : Finset σ) (s : σ) :
    MvPolynomial σ R →ₐ[R] MvPolynomial σ R :=
  MvPolynomial.aeval fun i =>
    if i ∈ S ∧ i ≠ s then (MvPolynomial.X i : MvPolynomial σ R) * MvPolynomial.X s
    else MvPolynomial.X i

theorem multiply_by_X_s_on_X (R : Type u) [CommRing R] {σ : Type v} [DecidableEq σ] (S : Finset σ)
    (s : σ) (i : σ) :
    multiply_by_X_s_aeval R S s (MvPolynomial.X i) =
      if i ∈ S ∧ i ≠ s then (MvPolynomial.X i : MvPolynomial σ R) * MvPolynomial.X s
      else MvPolynomial.X i :=
  MvPolynomial.aeval_X _ i

@[simp] theorem multiply_by_X_s_on_X_in_S (R : Type u) [CommRing R] {σ : Type v} [DecidableEq σ]
    (S : Finset σ) (s : σ) {i : σ} (hi : i ∈ S) (kernel_nonzero : i ≠ s) :
    multiply_by_X_s_aeval R S s (MvPolynomial.X i) =
      (MvPolynomial.X i : MvPolynomial σ R) * MvPolynomial.X s := by
  rw [multiply_by_X_s_on_X, if_pos ⟨hi, kernel_nonzero⟩]

@[simp] theorem multiply_by_X_s_fixes_X_s (R : Type u) [CommRing R] {σ : Type v} [DecidableEq σ]
    (S : Finset σ) (s : σ) :
    multiply_by_X_s_aeval R S s (MvPolynomial.X s) = (MvPolynomial.X s : MvPolynomial σ R) := by
  rw [multiply_by_X_s_on_X, if_neg]
  rintro ⟨-, h⟩
  exact h rfl

@[simp] theorem multiply_by_X_s_fixes_other_X (R : Type u) [CommRing R] {σ : Type v} [DecidableEq σ]
    (S : Finset σ) (s : σ) {i : σ} (h : ¬ (i ∈ S ∧ i ≠ s)) :
    multiply_by_X_s_aeval R S s (MvPolynomial.X i) = (MvPolynomial.X i : MvPolynomial σ R) := by
  rw [multiply_by_X_s_on_X, if_neg h]

theorem multiply_by_X_s_fixes_C (R : Type u) [CommRing R] {σ : Type v} [DecidableEq σ]
    (S : Finset σ) (s : σ) (r : R) :
    multiply_by_X_s_aeval R S s (MvPolynomial.C r) = (MvPolynomial.C r : MvPolynomial σ R) := by
  rw [← MvPolynomial.algebraMap_eq]
  exact (multiply_by_X_s_aeval R S s).commutes r

theorem map_subalgebra_under_multiply (R : Type u) [CommRing R] {σ : Type v} [DecidableEq σ]
    (S : Finset σ) (s : σ) (hs : s ∈ S) :
    Ideal.map (multiply_by_X_s_aeval R S s).toRingHom (pullback_ideal R S)
      = Ideal.span {(MvPolynomial.X s : MvPolynomial σ R)} := by
  apply le_antisymm
  · rw [variable_ideal_eq_span, Ideal.map_span, Ideal.span_le]
    rintro y ⟨x, ⟨i, hi, rfl⟩, rfl⟩
    show (multiply_by_X_s_aeval R S s).toRingHom (MvPolynomial.X i) ∈
      Ideal.span {(MvPolynomial.X s : MvPolynomial σ R)}
    by_cases h : i ∈ S ∧ i ≠ s
    · rw [show (multiply_by_X_s_aeval R S s).toRingHom (MvPolynomial.X i)
          = (MvPolynomial.X i : MvPolynomial σ R) * MvPolynomial.X s from
        multiply_by_X_s_on_X_in_S R S s h.1 h.2]
      exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
    · have i_eq_s : i = s := by
        by_contra kernel_nonzero
        exact h ⟨Finset.mem_coe.mp hi, kernel_nonzero⟩
      rw [show (multiply_by_X_s_aeval R S s).toRingHom (MvPolynomial.X i)
          = (MvPolynomial.X i : MvPolynomial σ R) from multiply_by_X_s_fixes_other_X R S s h, i_eq_s]
      exact Ideal.mem_span_singleton_self _
  · rw [Ideal.span_le, Set.singleton_subset_iff]
    have h1 : (MvPolynomial.X s : MvPolynomial σ R) ∈ pullback_ideal R S := variable_in_variable_ideal R S hs
    have h2 := Ideal.mem_map_of_mem ((multiply_by_X_s_aeval R S s).toRingHom) h1
    rw [show (multiply_by_X_s_aeval R S s).toRingHom (MvPolynomial.X s)
        = (MvPolynomial.X s : MvPolynomial σ R) from multiply_by_X_s_fixes_X_s R S s] at h2
    exact h2

private theorem reesAlgebra_degree_zero_coe {A : Type u} [CommRing A] (I : Ideal A) (r : A) :
    ((rees_algebra_degree_zero_ring_equiv I r : ↥(reesAlgebra_degree_component I 0)) : ↥(reesAlgebra I))
      = algebraMap A ↥(reesAlgebra I) r := by
  apply Subtype.ext
  rw [rees_algebra_ring_equiv_to_polynomial]
  simp [Polynomial.C_eq_algebraMap]

private def reesAlgebra_iso_to_mvPolynomial (R : Type u) [CommRing R] {σ : Type v} [DecidableEq σ]
    (S : Finset σ) (s : σ) (hs : s ∈ S) :
    ↥(reesAlgebra (pullback_ideal R S)) →+* MvPolynomial σ R :=
  reesAlgebra_lift_ringHom (pullback_ideal R S) (multiply_by_X_s_aeval R S s).toRingHom (MvPolynomial.X s)
    (map_subalgebra_under_multiply R S s hs) (X_is_nonzero_divisor R s)

private theorem reesAlgebra_iso_maps_algebraMap (R : Type u) [CommRing R] {σ : Type v} [DecidableEq σ]
    (S : Finset σ) (s : σ) (hs : s ∈ S) (r : MvPolynomial σ R) :
    reesAlgebra_iso_to_mvPolynomial R S s hs (algebraMap (MvPolynomial σ R) ↥(reesAlgebra (pullback_ideal R S)) r)
      = multiply_by_X_s_aeval R S s r :=
  reesAlgebra_lift_ringHom_comp_algebraMap (pullback_ideal R S) (multiply_by_X_s_aeval R S s).toRingHom (MvPolynomial.X s)
    (map_subalgebra_under_multiply R S s hs) (X_is_nonzero_divisor R s) r

private theorem dehomogenize_of_homogenize_is_one (R : Type u) [CommRing R] {σ : Type v} [DecidableEq σ]
    (S : Finset σ) (s : σ) (hs : s ∈ S) :
    reesAlgebra_iso_to_mvPolynomial R S s hs (rees_algebra_of_ideal_elem (pullback_ideal R S) (subalgebra_X_element R S s hs)) = 1 :=
  reesAlgebra_lift_ringHom_of_subtype (pullback_ideal R S) (multiply_by_X_s_aeval R S s).toRingHom (MvPolynomial.X s)
    (map_subalgebra_under_multiply R S s hs) (X_is_nonzero_divisor R s)
    (subalgebra_X_element R S s hs) (by rw [subalgebra_X_element_coe]; exact multiply_by_X_s_fixes_X_s R S s)

private theorem dehomogenize_powers_are_units (R : Type u) [CommRing R] {σ : Type v} [DecidableEq σ]
    (S : Finset σ) (s : σ) (hs : s ∈ S) :
    ∀ y : ↥(Submonoid.powers (rees_algebra_of_ideal_elem (pullback_ideal R S) (subalgebra_X_element R S s hs))),
      IsUnit (reesAlgebra_iso_to_mvPolynomial R S s hs (y : ↥(reesAlgebra (pullback_ideal R S)))) := by
  rintro ⟨y, n, rfl⟩
  show IsUnit (reesAlgebra_iso_to_mvPolynomial R S s hs
    ((rees_algebra_of_ideal_elem (pullback_ideal R S) (subalgebra_X_element R S s hs)) ^ n))
  rw [map_pow, dehomogenize_of_homogenize_is_one, one_pow]
  exact isUnit_one

private def away_to_localization_map {A : Type u} [CommRing A] (I : Ideal A) (a : ↥I) :
    HomogeneousLocalization.Away (reesAlgebra_degree_component I) (rees_algebra_of_ideal_elem I a) →+*
      Localization (Submonoid.powers (rees_algebra_of_ideal_elem I a)) :=
  algebraMap (HomogeneousLocalization.Away (reesAlgebra_degree_component I) (rees_algebra_of_ideal_elem I a))
    (Localization (Submonoid.powers (rees_algebra_of_ideal_elem I a)))

private theorem away_to_localization_map_eq_val {A : Type u} [CommRing A] (I : Ideal A) (a : ↥I)
    (z : HomogeneousLocalization.Away (reesAlgebra_degree_component I) (rees_algebra_of_ideal_elem I a)) :
    away_to_localization_map I a z = HomogeneousLocalization.val z :=
  HomogeneousLocalization.algebraMap_apply ..

private def dehomogenize_ring_hom (R : Type u) [CommRing R] {σ : Type v} [DecidableEq σ]
    (S : Finset σ) (s : σ) (hs : s ∈ S) :
    HomogeneousLocalization.Away (reesAlgebra_degree_component (pullback_ideal R S))
        (rees_algebra_of_ideal_elem (pullback_ideal R S) (subalgebra_X_element R S s hs)) →+* MvPolynomial σ R :=
  (IsLocalization.lift (dehomogenize_powers_are_units R S s hs)).comp
    (away_to_localization_map (pullback_ideal R S) (subalgebra_X_element R S s hs))

private theorem dehomogenize_eq_lift_val (R : Type u) [CommRing R] {σ : Type v} [DecidableEq σ]
    (S : Finset σ) (s : σ) (hs : s ∈ S)
    (z : HomogeneousLocalization.Away (reesAlgebra_degree_component (pullback_ideal R S))
      (rees_algebra_of_ideal_elem (pullback_ideal R S) (subalgebra_X_element R S s hs))) :
    dehomogenize_ring_hom R S s hs z =
      IsLocalization.lift (dehomogenize_powers_are_units R S s hs) (HomogeneousLocalization.val z) := by
  show IsLocalization.lift (dehomogenize_powers_are_units R S s hs)
      (away_to_localization_map (pullback_ideal R S) (subalgebra_X_element R S s hs) z) = _
  rw [away_to_localization_map_eq_val]

private theorem dehomogenize_of_homogenize_poly (R : Type u) [CommRing R] {σ : Type v} [DecidableEq σ]
    (S : Finset σ) (s : σ) (hs : s ∈ S) (r : MvPolynomial σ R) :
    dehomogenize_ring_hom R S s hs (away_localization_ring_hom (pullback_ideal R S) (subalgebra_X_element R S s hs) r)
      = multiply_by_X_s_aeval R S s r := by
  have complex_sign_to_zmod2 : HomogeneousLocalization.val (away_localization_ring_hom (pullback_ideal R S) (subalgebra_X_element R S s hs) r)
      = Localization.mk
          ((rees_algebra_degree_zero_ring_equiv (pullback_ideal R S) r : ↥(reesAlgebra (pullback_ideal R S)))) 1 := rfl
  rw [dehomogenize_eq_lift_val, complex_sign_to_zmod2, Localization.mk_eq_mk', IsLocalization.mk'_one,
    IsLocalization.lift_eq, reesAlgebra_degree_zero_coe, reesAlgebra_iso_maps_algebraMap]

private def homogenize_ring_hom (R : Type u) [CommRing R] {σ : Type v} [DecidableEq σ]
    (S : Finset σ) (s : σ) (hs : s ∈ S) :
    MvPolynomial σ R →+* HomogeneousLocalization.Away (reesAlgebra_degree_component (pullback_ideal R S))
      (rees_algebra_of_ideal_elem (pullback_ideal R S) (subalgebra_X_element R S s hs)) :=
  MvPolynomial.eval₂Hom
    ((away_localization_ring_hom (pullback_ideal R S) (subalgebra_X_element R S s hs)).comp
      (MvPolynomial.C : R →+* MvPolynomial σ R))
    (fun i => if h : i ∈ S ∧ i ≠ s then
        transition_fraction (pullback_ideal R S) (subalgebra_X_element R S s hs) (subalgebra_X_element R S i h.1)
      else away_localization_ring_hom (pullback_ideal R S) (subalgebra_X_element R S s hs) (MvPolynomial.X i))

private theorem homogenize_C_eq_ideal_inclusion (R : Type u) [CommRing R] {σ : Type v} [DecidableEq σ]
    (S : Finset σ) (s : σ) (hs : s ∈ S) (r : R) :
    homogenize_ring_hom R S s hs (MvPolynomial.C r)
      = away_localization_ring_hom (pullback_ideal R S) (subalgebra_X_element R S s hs) (MvPolynomial.C r) :=
  MvPolynomial.eval₂Hom_C _ _ r

private theorem homogenize_X_case_split (R : Type u) [CommRing R] {σ : Type v} [DecidableEq σ]
    (S : Finset σ) (s : σ) (hs : s ∈ S) (i : σ) :
    homogenize_ring_hom R S s hs (MvPolynomial.X i)
      = if h : i ∈ S ∧ i ≠ s then
          transition_fraction (pullback_ideal R S) (subalgebra_X_element R S s hs) (subalgebra_X_element R S i h.1)
        else away_localization_ring_hom (pullback_ideal R S) (subalgebra_X_element R S s hs) (MvPolynomial.X i) :=
  MvPolynomial.eval₂Hom_X' _ _ i

private theorem homogenize_X_s_eq_ideal_inclusion (R : Type u) [CommRing R] {σ : Type v} [DecidableEq σ]
    (S : Finset σ) (s : σ) (hs : s ∈ S) :
    homogenize_ring_hom R S s hs (MvPolynomial.X s)
      = away_localization_ring_hom (pullback_ideal R S) (subalgebra_X_element R S s hs) (MvPolynomial.X s) := by
  rw [homogenize_X_case_split, dif_neg]
  rintro ⟨-, h⟩
  exact h rfl

private theorem homogenize_dehomogenize_eq_inclusion (R : Type u) [CommRing R] {σ : Type v} [DecidableEq σ]
    (S : Finset σ) (s : σ) (hs : s ∈ S) (f : MvPolynomial σ R) :
    homogenize_ring_hom R S s hs (multiply_by_X_s_aeval R S s f)
      = away_localization_ring_hom (pullback_ideal R S) (subalgebra_X_element R S s hs) f := by
  have key : (homogenize_ring_hom R S s hs).comp ((multiply_by_X_s_aeval R S s).toRingHom)
      = away_localization_ring_hom (pullback_ideal R S) (subalgebra_X_element R S s hs) := by
    refine MvPolynomial.ringHom_ext ?_ ?_
    · intro r
      show homogenize_ring_hom R S s hs (multiply_by_X_s_aeval R S s (MvPolynomial.C r)) = _
      rw [multiply_by_X_s_fixes_C, homogenize_C_eq_ideal_inclusion]
    · intro i
      show homogenize_ring_hom R S s hs (multiply_by_X_s_aeval R S s (MvPolynomial.X i)) = _
      by_cases h : i ∈ S ∧ i ≠ s
      · rw [multiply_by_X_s_on_X_in_S R S s h.1 h.2, map_mul, homogenize_X_case_split, dif_pos h, homogenize_X_s_eq_ideal_inclusion]
        have hb := ring_hom_b_equals_transition_times_a (pullback_ideal R S) (subalgebra_X_element R S s hs)
          (subalgebra_X_element R S i h.1)
        rw [subalgebra_X_element_coe, subalgebra_X_element_coe] at hb
        exact hb.symm
      · rw [multiply_by_X_s_fixes_other_X R S s h, homogenize_X_case_split, dif_neg h]
  exact DFunLike.congr_fun key f

private theorem dehomogenize_homogenize_eq_id (R : Type u) [CommRing R] {σ : Type v} [DecidableEq σ]
    (S : Finset σ) (s : σ) (hs : s ∈ S) (f : MvPolynomial σ R) :
    dehomogenize_ring_hom R S s hs (homogenize_ring_hom R S s hs f) = f := by
  have key : (dehomogenize_ring_hom R S s hs).comp (homogenize_ring_hom R S s hs) = RingHom.id (MvPolynomial σ R) := by
    refine MvPolynomial.ringHom_ext ?_ ?_
    · intro r
      show dehomogenize_ring_hom R S s hs (homogenize_ring_hom R S s hs (MvPolynomial.C r)) = MvPolynomial.C r
      rw [homogenize_C_eq_ideal_inclusion, dehomogenize_of_homogenize_poly, multiply_by_X_s_fixes_C]
    · intro i
      show dehomogenize_ring_hom R S s hs (homogenize_ring_hom R S s hs (MvPolynomial.X i)) = MvPolynomial.X i
      by_cases h : i ∈ S ∧ i ≠ s
      · rw [homogenize_X_case_split, dif_pos h]
        have hb := ring_hom_b_equals_transition_times_a (pullback_ideal R S) (subalgebra_X_element R S s hs)
          (subalgebra_X_element R S i h.1)
        rw [subalgebra_X_element_coe, subalgebra_X_element_coe] at hb
        have h2 := congrArg (dehomogenize_ring_hom R S s hs) hb
        rw [dehomogenize_of_homogenize_poly, map_mul, dehomogenize_of_homogenize_poly,
          multiply_by_X_s_on_X_in_S R S s h.1 h.2, multiply_by_X_s_fixes_X_s] at h2
        have hnzd := X_is_nonzero_divisor R s
        exact (mul_cancel_right_mem_nonZeroDivisors hnzd).mp h2.symm
      · rw [homogenize_X_case_split, dif_neg h, dehomogenize_of_homogenize_poly, multiply_by_X_s_fixes_other_X R S s h]
  exact DFunLike.congr_fun key f

private theorem homogenize_surjective (R : Type u) [CommRing R] {σ : Type v} [DecidableEq σ]
    (S : Finset σ) (s : σ) (hs : s ∈ S) : Function.Surjective (homogenize_ring_hom R S s hs) := by
  intro z
  obtain ⟨n, r, hr⟩ := away_elem_has_denominator_form (pullback_ideal R S) (subalgebra_X_element R S s hs) z
  have hLc : dehomogenize_ring_hom R S s hs
      (away_localization_ring_hom (pullback_ideal R S) (subalgebra_X_element R S s hs)
        ((subalgebra_X_element R S s hs : ↥(pullback_ideal R S)) : MvPolynomial σ R))
      = (MvPolynomial.X s : MvPolynomial σ R) := by
    rw [dehomogenize_of_homogenize_poly, subalgebra_X_element_coe, multiply_by_X_s_fixes_X_s]
  have hpL : dehomogenize_ring_hom R S s hs
      (away_localization_ring_hom (pullback_ideal R S) (subalgebra_X_element R S s hs)
        ((subalgebra_X_element R S s hs : ↥(pullback_ideal R S)) : MvPolynomial σ R) ^ n)
      = dehomogenize_ring_hom R S s hs
        (away_localization_ring_hom (pullback_ideal R S) (subalgebra_X_element R S s hs)
          ((subalgebra_X_element R S s hs : ↥(pullback_ideal R S)) : MvPolynomial σ R)) ^ n :=
    map_pow (dehomogenize_ring_hom R S s hs)
      (away_localization_ring_hom (pullback_ideal R S) (subalgebra_X_element R S s hs)
        ((subalgebra_X_element R S s hs : ↥(pullback_ideal R S)) : MvPolynomial σ R)) n
  have h2 : dehomogenize_ring_hom R S s hs z * (MvPolynomial.X s : MvPolynomial σ R) ^ n
      = multiply_by_X_s_aeval R S s r := by
    have hcg := congrArg (dehomogenize_ring_hom R S s hs) hr
    rw [map_mul, hpL, hLc, dehomogenize_of_homogenize_poly] at hcg
    exact hcg
  have uniformizer_prop : homogenize_ring_hom R S s hs ((MvPolynomial.X s : MvPolynomial σ R) ^ n)
      = homogenize_ring_hom R S s hs (MvPolynomial.X s) ^ n :=
    map_pow (homogenize_ring_hom R S s hs) (MvPolynomial.X s) n
  have h3 : homogenize_ring_hom R S s hs (dehomogenize_ring_hom R S s hs z) *
      away_localization_ring_hom (pullback_ideal R S) (subalgebra_X_element R S s hs) (MvPolynomial.X s) ^ n
      = away_localization_ring_hom (pullback_ideal R S) (subalgebra_X_element R S s hs) r := by
    have hcg := congrArg (homogenize_ring_hom R S s hs) h2
    rw [map_mul, uniformizer_prop, homogenize_X_s_eq_ideal_inclusion, homogenize_dehomogenize_eq_inclusion] at hcg
    exact hcg
  have h_in_away_loc : away_localization_ring_hom (pullback_ideal R S) (subalgebra_X_element R S s hs) (MvPolynomial.X s) ∈
      nonZeroDivisors (HomogeneousLocalization.Away (reesAlgebra_degree_component (pullback_ideal R S))
        (rees_algebra_of_ideal_elem (pullback_ideal R S) (subalgebra_X_element R S s hs))) :=
    away_image_is_non_zero_divisor (pullback_ideal R S) (subalgebra_X_element R S s hs)
  have hnzd : away_localization_ring_hom (pullback_ideal R S) (subalgebra_X_element R S s hs) (MvPolynomial.X s) ^ n ∈
      nonZeroDivisors (HomogeneousLocalization.Away (reesAlgebra_degree_component (pullback_ideal R S))
        (rees_algebra_of_ideal_elem (pullback_ideal R S) (subalgebra_X_element R S s hs))) :=
    pow_mem h_in_away_loc n
  refine ⟨dehomogenize_ring_hom R S s hs z, ?_⟩
  have h : homogenize_ring_hom R S s hs (dehomogenize_ring_hom R S s hs z) *
      away_localization_ring_hom (pullback_ideal R S) (subalgebra_X_element R S s hs) (MvPolynomial.X s) ^ n
      = z * away_localization_ring_hom (pullback_ideal R S) (subalgebra_X_element R S s hs) (MvPolynomial.X s) ^ n := by
    rw [h3]
    exact hr.symm
  exact (mul_cancel_right_mem_nonZeroDivisors hnzd).mp h

private theorem exists_ring_equiv_away_mvPolynomial (R : Type u) [CommRing R] {σ : Type v} [DecidableEq σ]
    (S : Finset σ) (s : σ) (hs : s ∈ S) :
    ∃ e : HomogeneousLocalization.Away (reesAlgebra_degree_component (pullback_ideal R S))
        (rees_algebra_of_ideal_elem (pullback_ideal R S) (subalgebra_X_element R S s hs)) ≃+* MvPolynomial σ R,
      e.symm.toRingHom.comp (multiply_by_X_s_aeval R S s).toRingHom
        = away_localization_ring_hom (pullback_ideal R S) (subalgebra_X_element R S s hs) := by
  have hL : Function.LeftInverse (dehomogenize_ring_hom R S s hs) (homogenize_ring_hom R S s hs) :=
    fun f => dehomogenize_homogenize_eq_id R S s hs f
  refine ⟨(RingEquiv.ofBijective (homogenize_ring_hom R S s hs)
      ⟨hL.injective, homogenize_surjective R S s hs⟩).symm, ?_⟩
  rw [RingEquiv.symm_symm]
  refine RingHom.ext fun f => ?_
  exact homogenize_dehomogenize_eq_inclusion R S s hs f

def ring_equiv_away_mvPolynomial (R : Type u) [CommRing R] {σ : Type v} [DecidableEq σ] (S : Finset σ) (s : σ)
    (hs : s ∈ S) :
    HomogeneousLocalization.Away (reesAlgebra_degree_component (pullback_ideal R S))
        (rees_algebra_of_ideal_elem (pullback_ideal R S) (subalgebra_X_element R S s hs)) ≃+* MvPolynomial σ R :=
  (exists_ring_equiv_away_mvPolynomial R S s hs).choose

theorem multivariate_poly_ring_hom_comp_eq (R : Type u) [CommRing R] {σ : Type v} [DecidableEq σ]
    (S : Finset σ) (s : σ) (hs : s ∈ S) :
    (ring_equiv_away_mvPolynomial R S s hs).symm.toRingHom.comp (multiply_by_X_s_aeval R S s).toRingHom
      = away_localization_ring_hom (pullback_ideal R S) (subalgebra_X_element R S s hs) :=
  (exists_ring_equiv_away_mvPolynomial R S s hs).choose_spec

theorem multivariate_poly_ring_hom_apply (R : Type u) [CommRing R] {σ : Type v} [DecidableEq σ]
    (S : Finset σ) (s : σ) (hs : s ∈ S) (f : MvPolynomial σ R) :
    ring_equiv_away_mvPolynomial R S s hs (away_localization_ring_hom (pullback_ideal R S) (subalgebra_X_element R S s hs) f)
      = multiply_by_X_s_aeval R S s f := by
  have h := congrArg (fun g : MvPolynomial σ R →+*
      HomogeneousLocalization.Away (reesAlgebra_degree_component (pullback_ideal R S))
        (rees_algebra_of_ideal_elem (pullback_ideal R S) (subalgebra_X_element R S s hs)) => g f)
    (multivariate_poly_ring_hom_comp_eq R S s hs)
  simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    RingEquiv.toRingHom_eq_coe] at h
  rw [← h]
  exact (ring_equiv_away_mvPolynomial R S s hs).apply_symm_apply _

end ideal_sheaf_smooth_resolution
