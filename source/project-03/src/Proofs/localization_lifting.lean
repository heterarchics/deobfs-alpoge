module
public import Proofs.minor_divisibility_lifting

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations.valuation_ring_division_transfer

open MvPolynomial bounded_height_framework.graded_localization_algebra

variable {R K : Type} [CommRing R] [Field K] [Algebra R K] {h' h : R}

private abbrev localization_inclusion_algebra (hle : adjoin_inverse_eval K h' ≤ adjoin_inverse_eval K h) : Algebra (adjoin_inverse_eval K h') (adjoin_inverse_eval K h) :=
  (Subalgebra.inclusion hle).toRingHom.toAlgebra

private theorem away_is_localization (hle : adjoin_inverse_eval K h' ≤ adjoin_inverse_eval K h)
    [IsLocalization.Away h (adjoin_inverse_eval K h)] :
    letI := localization_inclusion_algebra hle
    IsLocalization.Away (algebraMap R (adjoin_inverse_eval K h') h) (adjoin_inverse_eval K h) := by
  let := localization_inclusion_algebra hle
  have hR (r : R) : algebraMap (adjoin_inverse_eval K h') (adjoin_inverse_eval K h) (algebraMap R _ r) = algebraMap R _ r := rfl
  refine ⟨?_, fun z => ?_, fun {a b} hab => ⟨1, ?_⟩⟩
  · rintro ⟨_, n, rfl⟩
    simpa [hR] using (IsLocalization.Away.algebraMap_isUnit (S := adjoin_inverse_eval K h) h).pow n
  · obtain ⟨⟨r, _, n, rfl⟩, hz⟩ := IsLocalization.surj (Submonoid.powers h) z
    exact ⟨⟨algebraMap R _ r, _, n, rfl⟩, by simpa [hR] using hz⟩
  · simp [Subalgebra.inclusion_injective hle hab]

private theorem field_independent_of_base {A B ι ν : Type} [CommRing A] [CommRing B] [Algebra A K] [Algebra B K]
    {g : ℕ} {y : ι → K} (P : structure_data_graded_localization_algebra A ν g y) (P' : structure_data_graded_localization_algebra B ν g y)
    (hd : ∀ j f, P'.deriv j f = P.deriv j f) (hc : P'.grading_map = P.grading_map)
    (boolean_component_weight : P'.volume = P.volume) (E : Fin g → ν) (j : Fin g) (v : K) :
    P'.field E j v = P.field E j v := by
  simp [structure_data_graded_localization_algebra.field, structure_data_graded_localization_algebra.coefficient_def, hd, hc, boolean_component_weight]

theorem conjunction_implies_divisibility_lifting : conjunction_of_hypotheses_implies_lifting := by
  intro hA hC hP hR hF hN hW hV R K _ _ _ g F i E h hh hdvd
  obtain ⟨hloc, hsub⟩ := hA R K F.injective h hh
  have hle := hsub _ (dvd_of_mul_right_dvd hdvd)
  let := localization_inclusion_algebra hle
  have : IsScalarTower (adjoin_inverse_eval K (F.den i)) (adjoin_inverse_eval K h) K := .of_algebraMap_eq fun _ => rfl
  have := away_is_localization hle
  set M := Submonoid.powers (algebraMap R (adjoin_inverse_eval K (F.den i)) h)
  obtain ⟨P, hd, hc, boolean_component_weight, hm, hf⟩ :=
    hP (adjoin_inverse_eval K (F.den i)) (adjoin_inverse_eval K h) K _ _ M g F.coord (F.graded_localization i)
  obtain ⟨l, hl, hs⟩ :=
    hF (adjoin_inverse_eval K (F.den i)) (adjoin_inverse_eval K h) K _ _ M F.coord _ (F.form i) (F.span_decomposition i)
  have hl' (f : F.monic_homogeneous_degree_condition) (t : K) (ht ht') :
      l f ⟨t, ht'⟩ = algebraMap (adjoin_inverse_eval K (F.den i)) (adjoin_inverse_eval K h) (F.form i f ⟨t, ht⟩) := by
    obtain ⟨_, e⟩ := hl f t ht
    exact e
  have hunit : IsUnit (algebraMap R (adjoin_inverse_eval K h) h) := IsLocalization.Away.algebraMap_isUnit h
  have := F.formally_smooth_2 i
  have : Algebra.FormallySmooth (adjoin_inverse_eval K (F.den i)) (adjoin_inverse_eval K h) := .of_isLocalization M
  refine ⟨{
    base := E
    graded_localization := P
    deriv_eq := fun j f => (hd j f).trans (F.deriv_eq_2 i j f)
    field_eq := hc.trans (F.h_invariant i)
    discriminant_eq_2 := boolean_component_weight.trans (F.volume_eq i)
    as_determinant := fun E => by rw [hm, F.minor_eq]; rfl
    h_minor_is_unit := by
      rw [hm, F.minor_eq]
      exact (isUnit_of_dvd_unit (map_dvd _ (dvd_of_mul_left_dvd hdvd)) hunit :)
    injective := Subtype.val_injective
    smooth := fun c => (hC (adjoin_inverse_eval K (F.den i)) (adjoin_inverse_eval K h) K _ M F.coord).1 c (F.smooth i c)
    faithful := fun c => hf c (F.faithful i c)
    cohomology_at_zero := (hR (adjoin_inverse_eval K (F.den i)) (adjoin_inverse_eval K h) K _ M F.coord).2 (F.cohomology_at_zero i)
    pull_zero := fun T _ _ q m hm => by
      let : Algebra (adjoin_inverse_eval K (F.den i)) T :=
        ((algebraMap (adjoin_inverse_eval K h) T).comp (algebraMap (adjoin_inverse_eval K (F.den i)) (adjoin_inverse_eval K h))).toAlgebra
      rw [mapped_ideal_mv_poly, (hR (adjoin_inverse_eval K (F.den i)) (adjoin_inverse_eval K h) K _ M F.coord).1, mapped_ideal_mv_poly,
        Ideal.map_map]
      convert hV _ T _ _ q m (F.pull_zero i T q m hm) using 2
      exact RingHom.ext (map_map _ _)
    rank_le := hN (adjoin_inverse_eval K (F.den i)) (adjoin_inverse_eval K h) K _ M F.coord _ _ Subtype.val_injective
      Subtype.val_injective (F.finrank_eq i)
    form := l
    form_eq := fun f γ => by rw [hl' f _ (finsupp_single_sum_in_chart_scheme_span _ _ _), F.form_eq]; rfl
    span_decomposition := hs
    independent := fun A _ x hb => by
      obtain ⟨β, hβ⟩ := F.independent i A (x.comp (algebraMap _ _)) hb
      refine ⟨β, ?_⟩
      convert hβ using 3 with b f
      simp only [RingHom.comp_apply, field_independent_of_base _ _ hd hc boolean_component_weight]
      rw [← hl']
    exists_point := fun A _ x => by
      obtain ⟨e, he⟩ := F.exists_point i A (x.comp (algebraMap _ _))
      exact (hC (adjoin_inverse_eval K (F.den i)) (adjoin_inverse_eval K h) K _ M F.coord).2.2 A F.origin x e he
    formally_smooth := .comp ℤ (adjoin_inverse_eval K (F.den i)) (adjoin_inverse_eval K h)
    formally_smooth_2 := .of_isLocalization (Submonoid.powers h)
    comm_ring_polynomial_derivative_structure := fun f => (hW (adjoin_inverse_eval K (F.den i)) (adjoin_inverse_eval K h) _ M _ _ (F.comm_ring_polynomial_derivative_structure i f)).some }, rfl⟩

end bounded_height_framework.gaussian_theta_transformations.valuation_ring_division_transfer
