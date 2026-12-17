module
public import Proofs.charpoly_frame_props

@[expose] public section

noncomputable section

open Polynomial IntermediateField Module NumberField IsDedekindDomain
open scoped Polynomial.Bivariate

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]

def coeffs_bounded_by_valuation (l : HeightOneSpectrum (𝓞 F)) (Q : F[X]) : Prop := ∀ i, l.valuation F (Q.coeff i) ≤ 1

namespace Frame

variable {η : Frame F K} {l : HeightOneSpectrum (𝓞 F)}

variable (η l) in
def frame_subring : Subring K := Subring.closure (algebraMap F K '' {c | l.valuation F c ≤ 1} ∪ {η.T})

variable (η l) in
def finite_place_valuation_ring : Subring K := (integralClosure (η.frame_subring l) K).toSubring

theorem element_in_set_via_relation {u : K} : u ∈ η.finite_place_valuation_ring l ↔ IsIntegral (η.frame_subring l) u := Iff.rfl

private theorem coeffs_bounded_iff_lifts {Q : F[X]} :
    coeffs_bounded_by_valuation l Q ↔ Q ∈ lifts (l.valuation F).integer.subtype := by
  simp [lifts_iff_coeff_lifts, coeffs_bounded_by_valuation, Valuation.mem_integer_iff]

variable (η l) in
private def frame_ring_hom : (l.valuation F).integer[X] →+* K :=
  (aeval η.T).toRingHom.comp (mapRingHom (l.valuation F).integer.subtype)

private theorem frame_subring_eq_hom_range : η.frame_subring l = (frame_ring_hom η l).range := by
  apply le_antisymm
  · refine Subring.closure_le.2 (Set.union_subset ?_ ?_)
    · rintro _ ⟨c, hc, rfl⟩
      exact ⟨C ⟨c, hc⟩, by simp [frame_ring_hom]⟩
    · rintro _ rfl
      exact ⟨X, by simp [frame_ring_hom]⟩
  · rintro _ ⟨p, rfl⟩
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simpa using add_mem hp hq
    | monomial n a =>
      simp only [frame_ring_hom, RingHom.coe_comp, Function.comp_apply, coe_mapRingHom, map_monomial,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_monomial]
      refine mul_mem ?_ (pow_mem ?_ _)
      · exact Subring.subset_closure (Or.inl ⟨a, a.2, rfl⟩)
      · exact Subring.subset_closure (Or.inr rfl)

variable (η l) in
private def choose_transition : (l.valuation F).integer[X] →+* η.frame_subring l :=
  (frame_ring_hom η l).codRestrict _ fun p => frame_subring_eq_hom_range (η := η) ▸ ⟨p, rfl⟩

private theorem frame_integral_ring_hom_surjective : Function.Surjective (choose_transition η l) := by
  rintro ⟨u, hu⟩
  rw [frame_subring_eq_hom_range] at hu
  obtain ⟨p, rfl⟩ := hu
  exact ⟨p, rfl⟩

private theorem frame_integral_closure_comp_eq :
    (algebraMap (η.frame_subring l) K).comp (choose_transition η l) = frame_ring_hom η l := rfl

omit [NumberField F] in
private theorem aeval_aeval_eq_eval_Frame (x y : K) (P : F[X][Y]) :
    aevalAeval x y P = P.eval₂ (aeval x).toRingHom y := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, eval₂_add, hp, hq]
  | monomial n a => simp [← C_mul_X_pow_eq_monomial]

theorem mem_integral_closure_iff_Frame {u : K} : u ∈ η.frame_subring l ↔ ∃ Q : F[X], coeffs_bounded_by_valuation l Q ∧ aeval η.T Q = u := by
  rw [frame_subring_eq_hom_range]
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨p.map (l.valuation F).integer.subtype, coeffs_bounded_iff_lifts.2 (mem_lifts _ |>.2 ⟨p, rfl⟩), rfl⟩
  · rintro ⟨Q, hQ, rfl⟩
    obtain ⟨p, rfl⟩ := (mem_lifts _).1 (coeffs_bounded_iff_lifts.1 hQ)
    exact ⟨p, rfl⟩

theorem mem_integral_extension_iff {u : K} : u ∈ η.finite_place_valuation_ring l ↔
    ∃ P : F[X][Y], P.Monic ∧ (∀ j, coeffs_bounded_by_valuation l (P.coeff j)) ∧ aevalAeval η.T u P = 0 := by
  constructor
  · rintro ⟨p, hp, homogeneous_form_eval_diophantine_approximation_main_2⟩
    have hl : p ∈ lifts (choose_transition η l) :=
      (lifts_iff_coeff_lifts _).2 fun n => frame_integral_ring_hom_surjective _
    obtain ⟨q, hqp, -, hq⟩ := lifts_and_natDegree_eq_and_monic hl hp
    refine ⟨q.map (mapRingHom (l.valuation F).integer.subtype), hq.map _, fun j => ?_, ?_⟩
    · rw [coeff_map]
      exact coeffs_bounded_iff_lifts.2 ((mem_lifts _).2 ⟨_, rfl⟩)
    · rw [aeval_aeval_eq_eval_Frame, eval₂_map, ← homogeneous_form_eval_diophantine_approximation_main_2, ← hqp, eval₂_map]
      rfl
  · rintro ⟨P, hP, hc, h0⟩
    have hl : P ∈ lifts (mapRingHom (l.valuation F).integer.subtype) :=
      (lifts_iff_coeff_lifts _).2 fun n => (mem_lifts _).1 (coeffs_bounded_iff_lifts.1 (hc n))
    obtain ⟨q, neg_j_tau_product, -, hq⟩ := lifts_and_natDegree_eq_and_monic hl hP
    refine ⟨q.map (choose_transition η l), hq.map _, ?_⟩
    rw [eval₂_map, frame_integral_closure_comp_eq, ← h0, aeval_aeval_eq_eval_Frame, ← neg_j_tau_product, eval₂_map]
    rfl

private theorem integral_closure_le_integral_extension : η.frame_subring l ≤ η.finite_place_valuation_ring l :=
  fun u hu => isIntegral_algebraMap (x := (⟨u, hu⟩ : η.frame_subring l))

theorem aeval_of_integral_poly_in_integral_extension {Q : F[X]} (hQ : coeffs_bounded_by_valuation l Q) : aeval η.T Q ∈ η.finite_place_valuation_ring l :=
  integral_closure_le_integral_extension (mem_integral_closure_iff_Frame.2 ⟨Q, hQ, rfl⟩)

theorem integral_extension_smul_closed {c : F} (hc : l.valuation F c ≤ 1) {u : K} (hu : u ∈ η.finite_place_valuation_ring l) :
    c • u ∈ η.finite_place_valuation_ring l := by
  rw [Algebra.smul_def]
  exact mul_mem (integral_closure_le_integral_extension (Subring.subset_closure (Or.inl ⟨c, hc, rfl⟩))) hu

private theorem integral_closure_le_adjoin_Frame : η.frame_subring l ≤ (Algebra.adjoin F {η.T}).toSubring := by
  refine Subring.closure_le.2 (Set.union_subset ?_ ?_)
  · rintro _ ⟨c, -, rfl⟩
    exact Subalgebra.algebraMap_mem _ c
  · rintro _ rfl
    exact Algebra.self_mem_adjoin_singleton F η.T

private theorem integral_closure_mem_adjoin {a : K} (ha : a ∈ η.frame_subring l) : a ∈ F⟮η.T⟯ := by
  refine (Subring.closure_le (t := F⟮η.T⟯.toSubalgebra.toSubring)).2 (Set.union_subset ?_ ?_) ha
  · rintro _ ⟨c, -, rfl⟩
    exact IntermediateField.algebraMap_mem _ c
  · rintro _ rfl
    exact mem_adjoin_simple_self F η.T

omit [NumberField F] in
private theorem aeval_adjoin_gen_eq (Q : F[X]) : (aeval (AdjoinSimple.gen F η.T) Q : K) = aeval η.T Q :=
  (aeval_algHom_apply F⟮η.T⟯.val (AdjoinSimple.gen F η.T) Q).symm

theorem integral_extension_element_satisfies_bounded_holomorphic {u : K} (hu : u ∈ η.finite_place_valuation_ring l) : η.is_integral_over_adjoin u := by
  obtain ⟨p, hp, homogeneous_form_eval_diophantine_approximation_main_2⟩ := hu
  exact ⟨p.map (Subring.inclusion integral_closure_le_adjoin_Frame), hp.map _, by rw [eval₂_map]; exact homogeneous_form_eval_diophantine_approximation_main_2⟩

theorem aeval_in_integral_extension_implies_integral_coeff {Q : F[X]} (h : aeval η.T Q ∈ η.finite_place_valuation_ring l) : coeffs_bounded_by_valuation l Q := by
  have homogeneous_form_eval_diophantine_approximation_main_2 (P : F[X][Y]) : aeval η.T (P.eval Q) = P.eval₂ (aeval η.T).toRingHom (aeval η.T Q) := by
    induction P using Polynomial.induction_on' with
    | add p q hp hq => rw [eval_add, map_add, eval₂_add, hp, hq]
    | monomial n a => simp
  obtain ⟨P, hP, hc, h0⟩ := mem_integral_extension_iff.1 h
  have bounded_integral_power_and_root : P.eval Q = 0 :=
    transcendental_iff_injective.1 η.transcendental (by rw [homogeneous_form_eval_diophantine_approximation_main_2, ← aeval_aeval_eq_eval_Frame, h0, map_zero])
  have hl : P ∈ lifts (mapRingHom (l.valuation F).integer.subtype) :=
    (lifts_iff_coeff_lifts _).2 fun n => (mem_lifts _).1 (coeffs_bounded_iff_lifts.1 (hc n))
  obtain ⟨q, neg_j_tau_product, -, hq⟩ := lifts_and_natDegree_eq_and_monic hl hP
  let := Polynomial.algebra (R := (l.valuation F).integer) (A := F)
  have hint : IsIntegral (l.valuation F).integer[X] Q :=
    ⟨q, hq, by rw [← bounded_integral_power_and_root, ← neg_j_tau_product, eval_map]; rfl⟩
  exact fun i => (Valuation.integer.integers _).mem_of_integral (hint.coeff i)

theorem integral_extension_minpoly_integral_coeff {u : K} (hu : u ∈ η.finite_place_valuation_ring l) : coeffs_bounded_by_valuation l (η.trace_polynomial u) := by
  refine aeval_in_integral_extension_implies_integral_coeff (η := η) ?_
  have h : IsIntegral (η.frame_subring l) (Algebra.trace F⟮η.T⟯ K u : K) :=
    trace_preserves_integrality_Frame _ (fun _ ha => integral_closure_mem_adjoin ha) hu
  rwa [(integral_extension_element_satisfies_bounded_holomorphic hu).trace_equals_aeval, aeval_adjoin_gen_eq] at h

theorem integral_extension_poly_coeff_integral {u : K} (hu : u ∈ η.finite_place_valuation_ring l) (j : ℕ) :
    coeffs_bounded_by_valuation l ((η.charpoly_monomial_sum u).coeff j) := by
  refine aeval_in_integral_extension_implies_integral_coeff (η := η) ?_
  have h : IsIntegral (η.frame_subring l) ((Algebra.lmul F⟮η.T⟯ K u).charpoly.coeff j : K) :=
    charpoly_coeff_is_integral_Frame _ (fun _ ha => integral_closure_mem_adjoin ha) hu j
  rwa [← (integral_extension_element_satisfies_bounded_holomorphic hu).map_eq_charpoly, coeff_map, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    aeval_adjoin_gen_eq] at h

end Frame

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
