module
public import Proofs.valuation_ring_linear_comb
public import Proofs.algebraic_power_basis
public import Proofs.valuation_unit_ball_subalgebra

@[expose] public section

noncomputable section

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

open valuation_derivation_degree.V char_p_frobenius_coefficients IntermediateField Module Polynomial

namespace extension_data_valuation_ring_integral_closure

variable {k L index_degree sum_type_with_bool_pair : Type} [Field k] [Field L] [Algebra k L] [Field index_degree] [Field sum_type_with_bool_pair] [Algebra index_degree sum_type_with_bool_pair]
  {R : extension_data_valuation_ring_integral_closure k L index_degree sum_type_with_bool_pair}
variable [IsAlgClosed k] [transcendental_extension_class_valuation_derivation_degree k L] [IsAlgClosed index_degree] [transcendental_extension_class_valuation_derivation_degree index_degree sum_type_with_bool_pair]

variable {t f : L}

private theorem valuation_polynomial_bound_derivation_preserves_valuation_lt_one_group {K M : Type} [Field K] [Field M] [Algebra K M] (P : place_type_measure_minkowski_constructions K M) {x : M}
    (hx : P.1 x ≤ 1) (q : K[X]) : P.1 (aeval x q) ≤ 1 := by
  rw [aeval_eq_sum_range]
  refine P.1.map_sum_le fun i _ => ?_
  rw [Algebra.smul_def, map_mul, map_pow]
  refine mul_le_one' ?_ (pow_le_one' hx _)
  rcases eq_or_ne (q.coeff i) 0 with h | h
  · simp [h]
  · exact (P.2.2 _ h).le

private theorem monic_root_valuation_bound {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation K Γ) {q : K[X]} (hq : q.Monic) (hc : ∀ i, v (q.coeff i) ≤ 1) {y : K} (hy : q.eval y = 0) :
    v y ≤ 1 := by
  have hl : q ∈ lifts v.integer.subtype := (lifts_iff_coeff_lifts q).2 fun i => ⟨⟨_, hc i⟩, rfl⟩
  obtain ⟨q', hq', -, hm⟩ := lifts_and_natDegree_eq_and_monic hl hq
  refine (Valuation.integer.integers v).mem_of_integral ⟨q', hm, ?_⟩
  rw [← hy, ← hq', eval_map]
  rfl

private theorem aeval_aeval_eq_map_eval {A B : Type} [CommRing A] [CommRing B] [Algebra A B] (x y : B)
    (G : A[X][X]) : aevalAeval x y G = (G.map (aeval x : A[X] →ₐ[A] B).toRingHom).eval y := by
  have h : ((aevalAeval x y : A[X][X] →ₐ[A] B) : A[X][X] →+* B) =
      (evalRingHom y).comp (mapRingHom (aeval x : A[X] →ₐ[A] B).toRingHom) :=
    ringHom_ext (fun a => by simp) (by simp)
  exact congrArg (fun φ : A[X][X] →+* B => φ G) h

omit [IsAlgClosed index_degree] in
theorem transcendental_reduction_element.integral_element_exists_monic_poly (ht : R.transcendental_reduction_element t) (hf : f ∈ bounded_lift_subalgebra k t) (hW : f ∈ R.W) :
    ∃ p : R.base_valuation_subring[X][X], p.Monic ∧ aevalAeval t f p = 0 := by
  classical
  have pred_trace : Transcendental k t := transcendental_over_base_field ht.transcendental
  obtain ⟨n, y, hy⟩ := ht.algebraic_power_basis_exists
  let _ : Algebra k[X] L := (aeval t : k[X] →ₐ[k] L).toRingHom.toAlgebra
  let _ : Algebra k[X] k⟮t⟯ := (aeval (AdjoinSimple.gen k t) : k[X] →ₐ[k] k⟮t⟯).toRingHom.toAlgebra
  have : IsScalarTower k[X] k⟮t⟯ L := IsScalarTower.of_algebraMap_eq fun q => by
    change aeval t q = algebraMap k⟮t⟯ L (aeval (AdjoinSimple.gen k t) q)
    rw [← aeval_algebraMap_apply]
    rfl
  have : IsFractionRing k[X] k⟮t⟯ :=
    IsLocalization.isLocalization_of_algEquiv (nonZeroDivisors k[X])
      (AlgEquiv.ofRingEquiv (f := (RatFunc.algEquivOfTranscendental t pred_trace).toRingEquiv) fun q => by
        change RatFunc.algEquivOfTranscendental t pred_trace (algebraMap k[X] (RatFunc k) q) = _
        rw [RatFunc.algEquivOfTranscendental_algebraMap]
        rfl)
  have hint : IsIntegral k[X] f := by
    let A : Subalgebra k L := (aeval t : k[X] →ₐ[k] L).range
    have htA : t ∈ A := ⟨X, aeval_X t⟩
    obtain ⟨q, hqm, hq⟩ := integral_criterion_via_places A (fun P hP => hf P (hP t htA)) ⟨t, htA, pred_trace⟩
    let φ : k[X] →+* A := ((aeval t : k[X] →ₐ[k] L).rangeRestrict : k[X] →+* A)
    have hl : q ∈ lifts φ := (lifts_iff_coeff_lifts q).2 fun i =>
      (aeval t : k[X] →ₐ[k] L).rangeRestrict_surjective (q.coeff i)
    obtain ⟨q', h_map_symm_map, -, h_monic_3⟩ := lifts_and_natDegree_eq_and_monic hl hqm
    refine ⟨q', h_monic_3, ?_⟩
    rw [← h_map_symm_map, eval₂_map] at hq
    exact hq
  have exists_orthogonal_nilpotent_element := minpoly.isIntegrallyClosed_eq_field_fractions' k⟮t⟯ hint
  have hcoeff : ∀ i j, ((minpoly k[X] f).coeff i).coeff j ∈ R.base_valuation_subring := fun i j => by
    have h1 := hy.minpoly_coeff_in_ring hW i
    rw [exists_orthogonal_nilpotent_element, coeff_map] at h1
    have h2 : ((algebraMap k[X] k⟮t⟯ ((minpoly k[X] f).coeff i) : k⟮t⟯) : L) =
        aeval t ((minpoly k[X] f).coeff i) := (IsScalarTower.algebraMap_apply k[X] k⟮t⟯ L _).symm
    rw [h2] at h1
    exact ValuationSubring.mem_comap.mpr (mem_ring_iff_val_le_one.mpr
      (((valuation_aeval_coefficient_bounds ht.transcendental _).1 j).trans (mem_ring_iff_val_le_one.mp h1)))
  have hl : minpoly k[X] f ∈ lifts (mapRingHom (algebraMap R.base_valuation_subring k)) :=
    (lifts_iff_coeff_lifts _).2 fun i => by
      obtain ⟨c, hc, -⟩ := lift_polynomial_coefficients_derivation_preserves_valuation_lt_one_group (hcoeff i)
      exact ⟨c, hc⟩
  obtain ⟨p, lift_monic, -, pm_intertwining⟩ := lifts_and_natDegree_eq_and_monic hl (minpoly.monic hint)
  refine ⟨p, pm_intertwining, ?_⟩
  have hE : ((aevalAeval t f : R.base_valuation_subring[X][X] →ₐ[R.base_valuation_subring] L) : R.base_valuation_subring[X][X] →+* L) =
      (eval₂RingHom (algebraMap k[X] L) f).comp (mapRingHom (mapRingHom (algebraMap R.base_valuation_subring k))) := by
    refine ringHom_ext (fun a => ?_) ?_
    · simp only [RingHom.coe_coe, aevalAeval_C, RingHom.comp_apply, coe_mapRingHom, map_C, coe_eval₂RingHom,
        eval₂_C]
      change _ = aeval t _
      rw [aeval_map_algebraMap]
    · simp
  have h3 := congrArg (fun φ : R.base_valuation_subring[X][X] →+* L => φ p) hE
  simp only [RingHom.coe_coe, RingHom.comp_apply, coe_mapRingHom, coe_eval₂RingHom] at h3
  rw [h3, lift_monic, ← aeval_def, minpoly.aeval]

omit [IsAlgClosed index_degree] in
theorem transcendental_reduction_element.ring_hom_preserves_membership (ht : R.transcendental_reduction_element t) (hf : f ∈ bounded_lift_subalgebra k t) :
    R.reduce_element f ∈ bounded_lift_subalgebra index_degree (R.reduce_element t) := by
  by_cases hW : f ∈ R.W
  · obtain ⟨p, pm_intertwining, hp⟩ := ht.integral_element_exists_monic_poly hf hW
    have h := (aevalAeval_mem_W_and_valuation ht.mem hW p).2
    rw [hp, residue_zero_residue_map_valuation_subring_2] at h
    intro P hP
    rw [aeval_aeval_eq_map_eval] at h
    refine monic_root_valuation_bound P.1 ((pm_intertwining.map _).map _) (fun i => ?_) h.symm
    rw [coeff_map]
    exact valuation_polynomial_bound_derivation_preserves_valuation_lt_one_group P hP _
  · rw [coeff_of_not_mem_support hW]
    exact zero_mem _

omit [IsAlgClosed index_degree] in
theorem transcendental_reduction_element.polynomial_eval_preserves_membership (ht : R.transcendental_reduction_element t) (hf : f ∈ bounded_lift_subalgebra k t) (hW : f ∈ R.W) {P : place_type_measure_minkowski_constructions k L}
    (hP : P.1 t ≤ 1) (boolean_component_weight : P.ev t ∈ R.base_valuation_subring) : P.ev f ∈ R.base_valuation_subring := by
  obtain ⟨p, pm_intertwining, hp⟩ := ht.integral_element_exists_monic_poly hf hW
  obtain ⟨φ, hφ⟩ := P.ev_factors_through_ring_hom
  let ι : k →+* P.1.valuationSubring :=
    (algebraMap k L).codRestrict P.1.valuationSubring fun a => (Valuation.mem_valuationSubring_iff _ _).2 (by
      rcases eq_or_ne a 0 with rfl | h
      · simp
      · exact (P.2.2 a h).le)
  have h_phi_inv : ∀ a, φ (ι a) = a := fun a => (hφ _).trans (P.ev_eq_section_hom (by simp [ι]))
  let a : R.base_valuation_subring := ⟨P.ev t, boolean_component_weight⟩
  let E : R.base_valuation_subring[X][X] →+* P.1.valuationSubring :=
    eval₂RingHom (eval₂RingHom (ι.comp R.base_valuation_subring.subtype) ⟨t, hP⟩) ⟨f, hf P hP⟩
  have hE : ∀ u, (E u : L) = aevalAeval t f u := by
    have h : P.1.valuationSubring.subtype.comp E =
        ((aevalAeval t f : R.base_valuation_subring[X][X] →ₐ[R.base_valuation_subring] L) : R.base_valuation_subring[X][X] →+* L) := by
      refine ringHom_ext (fun b => ?_) (by simp [E])
      simp only [RingHom.comp_apply, E, coe_eval₂RingHom, eval₂_C, RingHom.coe_coe, aevalAeval_C]
      rw [aeval_def, hom_eval₂]
      rfl
    exact fun u => congrArg (fun φ : R.base_valuation_subring[X][X] →+* L => φ u) h
  have galois_root : φ.comp E = (eval₂RingHom (algebraMap R.base_valuation_subring k) (P.ev f)).comp (mapRingHom (evalRingHom a)) := by
    refine ringHom_ext (fun b => ?_) ?_
    · simp only [RingHom.comp_apply, E, coe_eval₂RingHom, eval₂_C, coe_mapRingHom, map_C, coe_evalRingHom]
      rw [hom_eval₂]
      have hc : φ.comp (ι.comp R.base_valuation_subring.subtype) = algebraMap R.base_valuation_subring k :=
        RingHom.ext fun c => h_phi_inv c
      rw [hc, hφ]
      exact eval₂_at_apply (algebraMap R.base_valuation_subring k) a
    · simp [E, hφ]
  have h0 : eval₂ (algebraMap R.base_valuation_subring k) (P.ev f) (p.map (evalRingHom a)) = 0 := by
    have h := congrArg (fun g : R.base_valuation_subring[X][X] →+* k => g p) galois_root
    simp only [RingHom.comp_apply, coe_eval₂RingHom, coe_mapRingHom] at h
    rw [← h, hφ, hE, hp]
    exact P.ev_eq_section_hom (by simp)
  obtain ⟨b, hb⟩ := IsIntegrallyClosed.isIntegral_iff.mp ⟨_, pm_intertwining.map _, h0⟩
  rw [← hb]
  exact b.2

end extension_data_valuation_ring_integral_closure

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
