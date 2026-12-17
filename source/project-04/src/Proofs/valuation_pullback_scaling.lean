import Proofs.valuation_trdeg_correspondence

namespace E291425
open IntermediateField WithZero
noncomputable section
variable {k Φ E L M : Type} [Field k] [IsAlgClosed k] [CharZero k] [Field Φ] [Algebra k Φ] [transcendental_extension_class_derivation_conductor_valuation k Φ]
  [Field E] [Algebra k E] [transcendental_extension_class_derivation_conductor_valuation k E] [Field L] [Algebra k L] [transcendental_extension_class_derivation_conductor_valuation k L] [Field M] [Algebra k M] [transcendental_extension_class_derivation_conductor_valuation k M]

theorem delta_bounded_finite_range (φ : E →ₐ[k] L) : FiniteDimensional φ.fieldRange L := by
  obtain ⟨t, ht, -⟩ := transcendental_extension_class_derivation_conductor_valuation.out (k := k) (Φ := E)
  have := transcendental_extension_finite_dimensional (k := k) (t := φ t) fun h =>
    ht ((isAlgebraic_algHom_iff φ φ.injective).1 h)
  let _ := (inclusion (adjoin_simple_le_iff.2 ⟨t, rfl⟩ : k⟮φ t⟯ ≤ φ.fieldRange)).toAlgebra
  have : IsScalarTower k⟮φ t⟯ φ.fieldRange L := .of_algebraMap_eq fun _ => rfl
  exact Module.Finite.of_restrictScalars_finite k⟮φ t⟯ _ _

theorem exists_map_embedding (φ : E →ₐ[k] L) (w : surjective_valuation_structure k L) :
    ∃ p : surjective_valuation_structure k E × ℕ, 0 < p.2 ∧ ∀ u, w.to_fin_conversion (φ u) = p.2 * p.1.to_fin_conversion u := by
  obtain ⟨v, fatou_component⟩ := root_yields_valid_vector (k := k) (w.val.valuationSubring.comap (φ : E →+* L))
    (fun c => w.zero_iff_val_le_one.1 (φ.commutes c ▸ w.algebraMap_val_nonneg c : w.valuation_bound_by_exp (φ (algebraMap k E c)) 0)) fun h0 => by
      have := delta_bounded_finite_range φ
      simpa using (w.le_valuation_iff_int (inv_ne_zero w.preimage_of_exp_neg_one_ne_zero)).1 (w.zero_iff_val_le_one.2 (integral_element_in_valuation_ring_mv
        (R := φ.fieldRange) w.val.valuationSubring (fun ⟨_, r, hr⟩ => hr ▸ h0.ge (trivial : r ∈ ⊤))
          (IsIntegral.of_finite _ _)))
  have h1 : ∀ u, w.valuation_bound_by_exp (φ u) 0 ↔ v.valuation_bound_by_exp u 0 := fun u => w.zero_iff_val_le_one.trans (fatou_component u)
  have h2 := (h1 v.pair_AD_satisfies⁻¹).not.2 (by simp [v.le_valuation_iff_general, v.preimage_of_exp_neg_one_ne_zero])
  rw [w.le_valuation_iff_general, not_or, map_inv₀, w.valuation_inv_eq_neg] at h2
  refine ⟨(v, (w.to_fin_conversion (φ v.pair_AD_satisfies)).toNat), by omega, fun u => ?_⟩
  rw [Int.toNat_of_nonneg (by omega)]
  exact v.valuation_ring_homomorphism_compatibility (φ : E →+* L) w (fun u => (h1 u).2) u


def project_2 (φ : E →ₐ[k] L) (w : surjective_valuation_structure k L) : surjective_valuation_structure k E := (exists_map_embedding φ w).choose.1
def top_index (φ : E →ₐ[k] L) (w : surjective_valuation_structure k L) : ℕ := (exists_map_embedding φ w).choose.2

theorem valuation_scaling_factor_pos (φ : E →ₐ[k] L) (w : surjective_valuation_structure k L) : 0 < top_index φ w := (exists_map_embedding φ w).choose_spec.1
theorem valuation_pullback_formula (φ : E →ₐ[k] L) (w : surjective_valuation_structure k L) (u : E) : w.to_fin_conversion (φ u) = top_index φ w * (project_2 φ w).to_fin_conversion u :=
  (exists_map_embedding φ w).choose_spec.2 u

theorem valuation_divisibility_equiv (φ : E →ₐ[k] L) (w : surjective_valuation_structure k L) (u : E) (n : ℤ) :
    w.valuation_bound_by_exp (φ u) (top_index φ w * n) ↔ (project_2 φ w).valuation_bound_by_exp u n := by
  rw [surjective_valuation_structure.le_valuation_iff_general, surjective_valuation_structure.le_valuation_iff_general, valuation_pullback_formula, map_eq_zero,
    mul_le_mul_iff_right₀ (by exact_mod_cast valuation_scaling_factor_pos φ w)]

theorem valuation_unit_equiv (φ : E →ₐ[k] L) (w : surjective_valuation_structure k L) (u : E) : w.valuation_bound_by_exp (φ u) 1 ↔ (project_2 φ w).valuation_bound_by_exp u 1 := by
  rw [surjective_valuation_structure.le_valuation_iff_general, surjective_valuation_structure.le_valuation_iff_general, valuation_pullback_formula, map_eq_zero]
  exact or_congr_right (mul_pos_iff_of_pos_left (α := ℤ) (by exact_mod_cast valuation_scaling_factor_pos φ w))

theorem valuation_composition_at_zero_iff (φ : E →ₐ[k] L) (w : surjective_valuation_structure k L) (u : E) : w.valuation_bound_by_exp (φ u) 0 ↔ (project_2 φ w).valuation_bound_by_exp u 0 := by
  simpa using valuation_divisibility_equiv φ w u 0
theorem valuation_pullback_comp (φ : E →ₐ[k] L) (ψ : L →ₐ[k] M) (w : surjective_valuation_structure k M) : project_2 (ψ.comp φ) w = project_2 φ (project_2 ψ w) := surjective_valuation_structure.eq_of_le_and_rev_le fun u hu =>
  (valuation_composition_at_zero_iff φ _ u).1 ((valuation_composition_at_zero_iff ψ w _).1 ((valuation_composition_at_zero_iff (ψ.comp φ) w u).2 hu))

theorem field_range_finite_dimensional_derivation_conductor_valuation (φ : E →ₐ[k] L) : FiniteDimensional φ.fieldRange L := delta_bounded_finite_range φ

theorem conductor_positive_derivation_conductor_valuation (φ : E →ₐ[k] L) : 0 < rank_in_subset φ := by
  have := delta_bounded_finite_range φ
  exact Module.finrank_pos


open IsDedekindDomain in
theorem dedekind_valuation_sum_equals_conductor (φ : E →ₐ[k] L) {R : Type} [CommRing R] [IsDedekindDomain R] [Algebra R E]
    [IsFractionRing R E] (h : ∀ c : k, algebraMap k E c ∈ (algebraMap R E).range)
    (p : HeightOneSpectrum R) : ∃ T : Finset (surjective_valuation_structure k L),
      (∀ w, w ∈ T ↔ project_2 φ w = valuation_from_height_one h p) ∧ ∑ w ∈ T, top_index φ w = rank_in_subset φ := by
  classical
  let _ : Algebra E L := (φ : E →+* L).toAlgebra
  let _ : Algebra R L := ((φ : E →+* L).comp (algebraMap R E)).toAlgebra
  have : IsScalarTower R E L := .of_algebraMap_eq fun _ => rfl
  have hr : Module.finrank E L = rank_in_subset φ := Algebra.finrank_eq_of_equiv_equiv
    (AlgEquiv.ofInjectiveField φ).toRingEquiv (RingEquiv.refl L) (RingHom.ext fun _ => rfl)
  have : FiniteDimensional E L := Module.finite_of_finrank_pos (hr ▸ conductor_positive_derivation_conductor_valuation φ)
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  have := integralClosure.isDedekindDomain R E L
  have := integralClosure.isFractionRing_of_finite_extension (A := R) E L
  have := IsIntegralClosure.finite R E L (integralClosure R L)
  have : FaithfulSMul R (integralClosure R L) := (faithfulSMul_iff_algebraMap_injective _ _).2
    fun a b e => IsFractionRing.injective R E (φ.injective (congrArg Subtype.val e))
  have hc : ∀ c : k, ∃ r : R, algebraMap R L r = algebraMap k L c := fun c =>
    let ⟨r, hr⟩ := h c; ⟨r, (congrArg φ hr).trans (φ.commutes c)⟩
  have h' : ∀ c : k, algebraMap k L c ∈ (algebraMap (integralClosure R L) L).range := fun c =>
    let ⟨r, hr⟩ := hc c; ⟨algebraMap R _ r, hr⟩
  have hm : ∀ (P : HeightOneSpectrum (integralClosure R L)) s,
      (valuation_from_height_one h' P).valuation_bound_by_exp (algebraMap _ L s) 1 ↔ s ∈ P.asIdeal := fun P s =>
    (surjective_valuation_structure.val_lt_one_iff_val_pos _).trans (P.valuation_lt_one_iff_mem s)
  have := p.isMaximal
  have hP := fun P => IsDedekindDomain.mem_primesOverFinset_iff p.ne_bot (integralClosure R L) (P := P)
  let f : IsDedekindDomain.primesOverFinset p.asIdeal (integralClosure R L) →
      HeightOneSpectrum (integralClosure R L) := fun P =>
    ⟨P, ((hP P).1 P.2).1, Ideal.ne_bot_of_mem_primesOver p.ne_bot ((hP P).1 P.2)⟩
  have key : ∀ P, project_2 φ (valuation_from_height_one h' (f P)) = valuation_from_height_one h p ∧ top_index φ (valuation_from_height_one h' (f P)) =
      p.asIdeal.ramificationIdx' P.1 * p.asIdeal.inertiaDeg' P.1 := fun P => by
    have : (f P).asIdeal.LiesOver p.asIdeal := ((hP P).1 P.2).2
    have h1 : ∀ u, (valuation_from_height_one h' (f P)).to_fin_conversion (φ u) =
        p.asIdeal.ramificationIdx' P.1 * (valuation_from_height_one h p).to_fin_conversion u := fun u => by
      change -log ((f P).valuation L (algebraMap E L u)) = _ * -log (p.valuation E u)
      rw [← p.valuation_liesOver L (f P) u, log_pow, nsmul_eq_mul, mul_neg]
    have h2 : project_2 φ (valuation_from_height_one h' (f P)) = valuation_from_height_one h p := (surjective_valuation_structure.eq_of_le_and_rev_le fun u hu =>
      (valuation_composition_at_zero_iff φ _ u).1 ((surjective_valuation_structure.le_valuation_iff_general _).2 (((surjective_valuation_structure.le_valuation_iff_general _).1 hu).imp (by simp)
        fun h0 => by rw [h1]; positivity))).symm
    have h3 : p.asIdeal.inertiaDeg' (f P).asIdeal = 1 := by
      rw [Ideal.inertiaDeg'_algebraMap]
      refine ((LinearEquiv.ofBijective (Algebra.linearMap _ _) ⟨FaithfulSMul.algebraMap_injective _ _,
        fun x => ?_⟩).finrank_eq.symm).trans (Module.finrank_self _)
      obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨c, hs⟩ := (valuation_from_height_one h' (f P)).valuation_shift_to_positive
        ((surjective_valuation_structure.zero_iff_val_le_one _).2 ((f P).valuation_le_one s))
      obtain ⟨r, hr⟩ := hc c
      rw [← hr] at hs
      exact ⟨Ideal.Quotient.mk _ r, (Ideal.Quotient.eq.2 ((hm _ (s - algebraMap R _ r)).1 hs)).symm⟩
    have h4 := (valuation_pullback_formula φ _ _).symm.trans (h1 (valuation_from_height_one h p).pair_AD_satisfies)
    rw [h2] at h4
    exact ⟨h2, by rw [h3]; simpa using h4⟩
  refine ⟨Finset.univ.image fun P => valuation_from_height_one h' (f P), fun w => ⟨fun hw => ?_, fun hw => ?_⟩, ?_⟩
  · obtain ⟨P, -, rfl⟩ := Finset.mem_image.1 hw
    exact (key P).1
  · obtain ⟨P, rfl⟩ := w.valuation_from_dedekind_domain_classification h' fun b => w.zero_iff_val_le_one.2 (integral_element_in_valuation_ring_mv w.val.valuationSubring
      (fun r : R => w.zero_iff_val_le_one.1 ((valuation_composition_at_zero_iff φ w (algebraMap R E r)).2
        (hw ▸ (surjective_valuation_structure.zero_iff_val_le_one _).2 (p.valuation_le_one r)))) b.2)
    refine Finset.mem_image.2 ⟨⟨P.asIdeal, (hP _).2 ⟨P.isPrime, ⟨Ideal.ext fun r => ?_⟩⟩⟩,
      Finset.mem_univ _, rfl⟩
    refine Iff.trans ?_ ((valuation_unit_equiv φ _ (algebraMap R E r)).symm.trans (hm P (algebraMap R _ r)))
    rw [hw, surjective_valuation_structure.val_lt_one_iff_val_pos]
    exact (p.valuation_lt_one_iff_mem r).symm
  · rw [Finset.sum_image fun P _ Q _ e => Subtype.ext (Ideal.ext fun s =>
      (hm (f P) s).symm.trans ((show valuation_from_height_one h' (f P) = valuation_from_height_one h' (f Q) from e) ▸ hm (f Q) s)), ← hr,
      ← Ideal.sum_ramification_inertia (integralClosure R L) E L p.ne_bot, ← Finset.sum_coe_sort
        (IsDedekindDomain.primesOverFinset p.asIdeal (integralClosure R L))]
    exact Finset.sum_congr rfl fun P _ => (key P).2

omit [CharZero k] [transcendental_extension_class_derivation_conductor_valuation k Φ] in
theorem surjective_valuation_structure.valuation_nonzero_implies_transcendental (v : surjective_valuation_structure k Φ) {u : Φ} (h : v.to_fin_conversion u ≠ 0) : Transcendental k u :=
  transcendental_iff_not_in_k.2 fun c e => h (by simp [e])

theorem main_approximation_refined (φ : E →ₐ[k] L) (v : surjective_valuation_structure k E) : ∃ T : Finset (surjective_valuation_structure k L),
    (∀ w, w ∈ T ↔ project_2 φ w = v) ∧ ∑ w ∈ T, top_index φ w = rank_in_subset φ := by
  obtain ⟨_, _, -⟩ := integral_closure_dedekind_finite (v.valuation_nonzero_implies_transcendental (u := v.pair_AD_satisfies) (by simp))
  obtain ⟨p, hp⟩ := v.valuation_from_dedekind_domain_classification (k_in_integral_closure_range v.pair_AD_satisfies) fun b =>
    v.integral_element_preserves_valuation_support (v.le_valuation_iff_general.2 (by simp)) b.2
  simpa only [← hp] using dedekind_valuation_sum_equals_conductor φ (k_in_integral_closure_range v.pair_AD_satisfies) p

theorem pullback_fiber_finite (φ : E →ₐ[k] L) (v : surjective_valuation_structure k E) : {w | project_2 φ w = v}.Finite := let ⟨T, h, _⟩ := main_approximation_refined φ v; T.finite_toSet.subset fun w hw => (h w).2 hw


def fiber_of_p (φ : E →ₐ[k] L) (v : surjective_valuation_structure k E) : Finset (surjective_valuation_structure k L) := (pullback_fiber_finite φ v).toFinset
@[simp] theorem mem_pullback_fiber_finset_iff {φ : E →ₐ[k] L} {v : surjective_valuation_structure k E} {w : surjective_valuation_structure k L} : w ∈ fiber_of_p φ v ↔ project_2 φ w = v := by
  simp [fiber_of_p]

theorem sum_reindex_interval_to_range (φ : E →ₐ[k] L) (v : surjective_valuation_structure k E) : ∑ w ∈ fiber_of_p φ v, top_index φ w = rank_in_subset φ := by
  obtain ⟨T, h, h'⟩ := main_approximation_refined φ v
  rwa [show fiber_of_p φ v = T from Finset.ext fun w => mem_pullback_fiber_finset_iff.trans (h w).symm]

theorem valuation_pullback_surjective (φ : E →ₐ[k] L) : Function.Surjective (project_2 φ) := fun v =>
  let ⟨w, hw, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero ((sum_reindex_interval_to_range φ v).trans_ne (conductor_positive_derivation_conductor_valuation φ).ne')
  ⟨w, mem_pullback_fiber_finset_iff.1 hw⟩


omit [IsAlgClosed k] [CharZero k] [transcendental_extension_class_derivation_conductor_valuation k Φ] in
theorem transcendental_generates_whole_ring {t : Φ} (ht : Transcendental k t) (h : k⟮t⟯ = ⊤) : transcendental_extension_class_derivation_conductor_valuation k Φ :=
  ⟨t, ht, h ▸ Module.finite_of_finrank_eq_succ IntermediateField.finrank_top⟩

open scoped algebraAdjoinAdjoin in
theorem valuation_sum_equals_degree_derivation_conductor_valuation (u : Φ) : ∃ T : Finset (surjective_valuation_structure k Φ),
    (∀ v, v ∈ T ↔ 0 < v.to_fin_conversion u) ∧ ∑ v ∈ T, v.to_fin_conversion u = max_fiber_cardinality k u := by
  by_cases hu : IsAlgebraic k u
  · refine ⟨∅, fun v => iff_of_false (by simp) fun h => v.valuation_nonzero_implies_transcendental h.ne' hu, ?_⟩
    rw [max_fiber_cardinality, Module.finrank_of_not_finite fun h => ?_]
    · rfl
    obtain ⟨t, ht, -⟩ := transcendental_extension_class_derivation_conductor_valuation.out (k := k) (Φ := Φ)
    have := adjoin.finiteDimensional hu.isIntegral
    have := Module.Finite.trans (R := k) k⟮u⟯ Φ
    exact ht (IsAlgebraic.of_finite k t)
  have : transcendental_extension_class_derivation_conductor_valuation k k⟮u⟯ := transcendental_generates_whole_ring (t := AdjoinSimple.gen k u) (fun h => hu h.algebraMap)
    (lift_injective k⟮u⟯ ((lift_adjoin_simple k k⟮u⟯ _).trans (lift_top k k⟮u⟯).symm))
  have := adjoin_single_is_pir (k := k) u
  let x : Algebra.adjoin k {u} := ⟨u, Algebra.self_mem_adjoin_singleton k u⟩
  have hx : Prime x := by
    convert (MulEquiv.prime_iff (Polynomial.algEquivOfTranscendental k u hu)).2 Polynomial.prime_X
    exact (Polynomial.aeval_X x).symm
  let p : IsDedekindDomain.HeightOneSpectrum (Algebra.adjoin k {u}) :=
    ⟨Ideal.span {x}, (Ideal.span_singleton_prime hx.ne_zero).2 hx, by simpa using hx.ne_zero⟩
  have h : ∀ c : k, algebraMap k k⟮u⟯ c ∈ (algebraMap (Algebra.adjoin k {u}) k⟮u⟯).range :=
    fun c => ⟨algebraMap k _ c, rfl⟩
  obtain ⟨T, h1, h2⟩ := dedekind_valuation_sum_equals_conductor k⟮u⟯.val h p
  have h3 : ∀ v ∈ T, v.to_fin_conversion u = top_index k⟮u⟯.val v := fun v fatou_component => by
    refine (valuation_pullback_formula k⟮u⟯.val v (algebraMap _ _ x)).trans ?_
    rw [(h1 v).1 fatou_component, surjective_valuation_structure.to_fin_conversion, show (valuation_from_height_one h p).val (algebraMap _ _ x) = _ from
      (p.valuation_of_algebraMap x).trans (p.intValuation_singleton hx.ne_zero rfl)]
    simp
  refine ⟨T, fun v => ⟨fun fatou_component => h3 v fatou_component ▸ Nat.cast_pos.2 (valuation_scaling_factor_pos _ v), fun fatou_component => (h1 v).2 ?_⟩, by
    rw [Finset.sum_congr rfl h3, ← Nat.cast_sum, h2, rank_in_subset, fieldRange_val, max_fiber_cardinality]⟩
  obtain ⟨P, hP⟩ := (project_2 k⟮u⟯.val v).valuation_from_dedekind_domain_classification h fun b => (valuation_composition_at_zero_iff _ v _).1
    (v.integral_element_preserves_valuation_support (v.le_valuation_iff_general.2 (Or.inr fatou_component.le)) (isIntegral_algebraMap (x := b)))
  have h4 := (valuation_unit_equiv k⟮u⟯.val v (algebraMap _ _ x)).1 (v.le_valuation_iff_general.2 (Or.inr fatou_component))
  rw [hP, surjective_valuation_structure.val_lt_one_iff_val_pos] at h4
  rw [hP, IsDedekindDomain.HeightOneSpectrum.ext (p.isMaximal.eq_of_le P.isPrime.ne_top
    ((Ideal.span_singleton_le_iff_mem _).2 ((P.valuation_lt_one_iff_mem x).1 h4)))]

theorem nonzero_valuation_set_finite (u : Φ) : {v : surjective_valuation_structure k Φ | v.to_fin_conversion u ≠ 0}.Finite := by
  obtain ⟨T, h, -⟩ := valuation_sum_equals_degree_derivation_conductor_valuation (k := k) u
  obtain ⟨T', h', -⟩ := valuation_sum_equals_degree_derivation_conductor_valuation (k := k) u⁻¹
  refine (T.finite_toSet.union T'.finite_toSet).subset fun v fatou_component => ?_
  simpa [h, h'] using (lt_or_gt_of_ne fatou_component).symm

theorem finsupp_sum_valuation_equals_degree (u : Φ) : ∑ᶠ v : surjective_valuation_structure k Φ, max (v.to_fin_conversion u) 0 = max_fiber_cardinality k u := by
  obtain ⟨T, h, h'⟩ := valuation_sum_equals_degree_derivation_conductor_valuation (k := k) u
  rw [finsum_eq_sum_of_support_subset (s := T) _ fun v fatou_component => (h v).2 (by simpa using fatou_component), ← h']
  exact Finset.sum_congr rfl fun v fatou_component => max_eq_left ((h v).1 fatou_component).le

theorem finsum_neg_val_eq (u : Φ) : ∑ᶠ v : surjective_valuation_structure k Φ, max (-v.to_fin_conversion u) 0 = max_fiber_cardinality k u := by
  have h : ∀ u : Φ, k⟮u⁻¹⟯ ≤ k⟮u⟯ := fun u =>
    adjoin_simple_le_iff.2 (inv_mem (mem_adjoin_simple_self k u))
  have h1 := finsupp_sum_valuation_equals_degree (k := k) u⁻¹
  rw [max_fiber_cardinality, le_antisymm (h u) (by simpa using h u⁻¹)] at h1
  simpa only [surjective_valuation_structure.valuation_inv_eq_neg, max_fiber_cardinality] using h1

theorem hasFiniteSupport_max_val (u : Φ) : Function.HasFiniteSupport fun v : surjective_valuation_structure k Φ => max (v.to_fin_conversion u) 0 :=
  (nonzero_valuation_set_finite u).subset fun v fatou_component h => fatou_component (by simp [h])
theorem hasFiniteSupport_max_neg_val (u : Φ) : Function.HasFiniteSupport fun v : surjective_valuation_structure k Φ => max (-v.to_fin_conversion u) 0 :=
  (nonzero_valuation_set_finite u).subset fun v fatou_component h => fatou_component (by simp [h])
theorem finsum_val_eq_zero (u : Φ) : ∑ᶠ v : surjective_valuation_structure k Φ, v.to_fin_conversion u = 0 := by
  rw [← sub_self (max_fiber_cardinality k u : ℤ)]
  nth_rw 1 [← finsupp_sum_valuation_equals_degree]
  rw [← finsum_neg_val_eq, ← finsum_sub_distrib (hasFiniteSupport_max_val u) (hasFiniteSupport_max_neg_val u)]
  exact finsum_congr fun v => by omega


variable {ι : Type} [Fintype ι]
omit [IsAlgClosed k] [CharZero k] [transcendental_extension_class_derivation_conductor_valuation k Φ] in
theorem surjective_valuation_structure.val_of_apply_le_val_of (v : surjective_valuation_structure k Φ) (y : ι → Φ) (i : ι) : v.valuation_bound_by_exp (y i) (v.neg_log_sup_val y) := by
  rw [surjective_valuation_structure.valuation_bound_by_exp, surjective_valuation_structure.neg_log_sup_val, neg_neg]
  exact (Finset.le_sup (f := fun i => v.val (y i)) (Finset.mem_univ i)).trans le_exp_log

omit [IsAlgClosed k] [CharZero k] [transcendental_extension_class_derivation_conductor_valuation k Φ] in
theorem surjective_valuation_structure.exists_max_val_eq_eval (v : surjective_valuation_structure k Φ) {y : ι → Φ} (hy : y ≠ 0) : ∃ i, y i ≠ 0 ∧ v.to_fin_conversion (y i) = v.neg_log_sup_val y := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hy
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup _ ⟨j, Finset.mem_univ j⟩ fun i => v.val (y i)
  refine ⟨i, fun h => hj ?_, by rw [surjective_valuation_structure.neg_log_sup_val, hi, surjective_valuation_structure.to_fin_conversion]⟩
  simpa [h] using (Finset.le_sup (f := fun i => v.val (y i)) (Finset.mem_univ j)).trans_eq hi

omit [IsAlgClosed k] [CharZero k] [transcendental_extension_class_derivation_conductor_valuation k Φ] in
theorem surjective_valuation_structure.eval_smul_eq_val_add_eval (v : surjective_valuation_structure k Φ) {y : ι → Φ} (hy : y ≠ 0) {c : Φ} (hc : c ≠ 0) :
    v.neg_log_sup_val (c • y) = v.to_fin_conversion c + v.neg_log_sup_val y := by
  obtain ⟨i, h1, h2⟩ := v.exists_max_val_eq_eval hy
  obtain ⟨j, h3, h4⟩ := v.exists_max_val_eq_eval (smul_ne_zero hc hy)
  have h5 := (v.le_valuation_iff_int (mul_ne_zero hc h1)).1 (v.val_of_apply_le_val_of (c • y) i)
  have reduction_coordinate_height_dichotomy := (v.le_valuation_iff_int h3).1 ((v.at_valuation c).mul (v.val_of_apply_le_val_of y j))
  rw [v.valuation_mul_eq_add_valuation_log_properties hc h1] at h5
  omega

omit [IsAlgClosed k] [CharZero k] [transcendental_extension_class_derivation_conductor_valuation k Φ] in
theorem eval_zero_eq_zero (v : surjective_valuation_structure k Φ) : v.neg_log_sup_val (0 : ι → Φ) = 0 := by
  rw [surjective_valuation_structure.neg_log_sup_val, (Finset.sup_eq_bot_iff (fun i => v.val ((0 : ι → Φ) i)) _).2
    fun i _ => map_zero v.val]
  rfl
theorem nonzero_eval_set_finite (y : ι → Φ) : {v : surjective_valuation_structure k Φ | v.neg_log_sup_val y ≠ 0}.Finite := by
  by_cases hy : y = 0
  · simp [hy, eval_zero_eq_zero]
  exact (Set.finite_iUnion fun i => nonzero_valuation_set_finite (y i)).subset fun v fatou_component =>
    let ⟨i, _, h⟩ := v.exists_max_val_eq_eval hy; Set.mem_iUnion.2 ⟨i, h.trans_ne fatou_component⟩

theorem hasFiniteSupport_val_sub_eval (y : ι → Φ) (c : Φ) : Function.HasFiniteSupport fun v : surjective_valuation_structure k Φ => v.to_fin_conversion c - v.neg_log_sup_val y :=
  ((nonzero_valuation_set_finite c).union (nonzero_eval_set_finite y)).subset (Function.support_sub _ _)
theorem ht_eq_finsum_val_sub_eval (y : ι → Φ) (c : Φ) : ht k y = ∑ᶠ v : surjective_valuation_structure k Φ, (v.to_fin_conversion c - v.neg_log_sup_val y) := by
  rw [finsum_sub_distrib (nonzero_valuation_set_finite c) (nonzero_eval_set_finite y), finsum_val_eq_zero, ht, finsum_neg_distrib, zero_sub]
theorem ht_smul_eq_ht (y : ι → Φ) {c : Φ} (hc : c ≠ 0) : ht k (c • y) = ht k y := by
  by_cases hy : y = 0
  · simp [hy]
  rw [ht_eq_finsum_val_sub_eval _ c, ht]
  exact finsum_congr fun v => by rw [v.eval_smul_eq_val_add_eval hy hc]; ring

theorem ht_nonneg_height_degree_bounds_3 (y : ι → Φ) : 0 ≤ ht k y := by
  by_cases hy : y = 0
  · simp [hy, ht, eval_zero_eq_zero]
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hy
  exact ht_eq_finsum_val_sub_eval (k := k) y (y i) ▸ finsum_nonneg fun v => sub_nonneg.2 ((v.le_valuation_iff_int hi).1 (v.val_of_apply_le_val_of y i))

theorem hasFiniteSupport_map_finiteSupport (φ : E →ₐ[k] L) {f : surjective_valuation_structure k E → ℤ} (hf : Function.HasFiniteSupport f) :
    Function.HasFiniteSupport fun w => top_index φ w * f (project_2 φ w) :=
  (Set.Finite.preimage' hf fun v _ => pullback_fiber_finite φ v).subset fun _ hw => right_ne_zero_of_mul hw
theorem finsum_map_val_eq_mul_finsum (φ : E →ₐ[k] L) {f : surjective_valuation_structure k E → ℤ} (hf : Function.HasFiniteSupport f) :
    ∑ᶠ w, top_index φ w * f (project_2 φ w) = rank_in_subset φ * ∑ᶠ v, f v := by
  classical
  rw [finsum_eq_sum f hf, finsum_eq_sum_of_support_subset (s := hf.toFinset.biUnion (fiber_of_p φ)) _
    fun w hw => Finset.mem_biUnion.2 ⟨_, hf.mem_toFinset.2 (right_ne_zero_of_mul hw), mem_pullback_fiber_finset_iff.2 rfl⟩,
    Finset.sum_biUnion fun v _ v' _ h =>
      Finset.disjoint_left.2 fun w h1 h2 => h ((mem_pullback_fiber_finset_iff.1 h1).symm.trans (mem_pullback_fiber_finset_iff.1 h2)),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← sum_reindex_interval_to_range φ v, Nat.cast_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun w hw => by rw [mem_pullback_fiber_finset_iff.1 hw]
theorem le_ht_derivation_conductor_valuation {y : ι → Φ} {u : Φ} {j : ι}
    (h : u ≠ 0 → y j ≠ 0 ∧ ∀ v : surjective_valuation_structure k Φ, v.to_fin_conversion u < 0 → v.neg_log_sup_val y ≤ v.to_fin_conversion (y j) + v.to_fin_conversion u) :
    (max_fiber_cardinality k u : ℤ) ≤ ht k y := by
  rw [← finsum_neg_val_eq]
  by_cases hu : u = 0
  · simpa [hu] using ht_nonneg_height_degree_bounds_3 y
  rw [ht_eq_finsum_val_sub_eval _ (y j)]
  refine finsum_le_finsum (hasFiniteSupport_max_neg_val u) (hasFiniteSupport_val_sub_eval _ _) fun v => ?_
  have := (h hu).2 v
  have := (v.le_valuation_iff_int (h hu).1).1 (v.val_of_apply_le_val_of y j)
  simp only
  omega
theorem height_map_algebra_equiv (φ : E →ₐ[k] L) (y : ι → E) : ht k (fun i => φ (y i)) = rank_in_subset φ * ht k y := by
  by_cases hy : y = 0
  · rw [hy, show (fun i => φ ((0 : ι → E) i)) = 0 from funext fun _ => map_zero φ]
    simp [ht, eval_zero_eq_zero]
  rw [ht, ht, ← finsum_map_val_eq_mul_finsum φ ((nonzero_eval_set_finite y).subset fun v fatou_component => neg_ne_zero.1 fatou_component)]
  refine finsum_congr fun w => ?_
  obtain ⟨i, h1, h2⟩ := (project_2 φ w).exists_max_val_eq_eval hy
  obtain ⟨j, h3, h4⟩ := w.exists_max_val_eq_eval (y := fun i => φ (y i)) fun h => h1 (by simpa using congrFun h i)
  have h5 := (w.le_valuation_iff_int ((map_ne_zero φ).2 h1)).1 (w.val_of_apply_le_val_of (fun i => φ (y i)) i)
  have reduction_coordinate_height_dichotomy := (w.le_valuation_iff_int h3).1 ((valuation_divisibility_equiv φ w _ _).2 ((project_2 φ w).val_of_apply_le_val_of y j))
  rw [valuation_pullback_formula, h2] at h5
  linarith

theorem valuation_ratio_le_height (y : ι → Φ) (i j : ι) : (max_fiber_cardinality k (y i / y j) : ℤ) ≤ ht k y := le_ht_derivation_conductor_valuation fun h =>
  let ⟨hi, hj⟩ := div_ne_zero_iff.1 h
  ⟨hj, fun v _ => by simpa [v.valuation_div_eq_sub hi hj] using (v.le_valuation_iff_int hi).1 (v.val_of_apply_le_val_of y i)⟩

theorem height_le_sum_valuations_derivation_conductor_valuation (y : ι → Φ) {j : ι} (hj : y j ≠ 0) : ht k y ≤ ∑ i, (max_fiber_cardinality k (y i / y j) : ℤ) := by
  simp only [← finsum_neg_val_eq]
  rw [ht_eq_finsum_val_sub_eval _ (y j), sum_finsum_comm _ _ fun i _ => hasFiniteSupport_max_neg_val (y i / y j)]
  refine finsum_le_finsum (hasFiniteSupport_val_sub_eval _ _) ((Set.finite_iUnion fun i => hasFiniteSupport_max_neg_val (y i / y j)).subset
    fun v fatou_component => let ⟨i, _, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero fatou_component; Set.mem_iUnion.2 ⟨i, h⟩)
    fun v => ?_
  obtain ⟨i, h1, h2⟩ := v.exists_max_val_eq_eval (y := y) fun h => hj (congrFun h j)
  refine le_trans ?_ (Finset.single_le_sum (f := fun i => max (-v.to_fin_conversion (y i / y j)) 0)
    (fun _ _ => le_max_right _ _) (Finset.mem_univ i))
  simp [v.valuation_div_eq_sub h1 hj, h2]

theorem valuation_root_le_height_poly {n : ℕ} (a : Fin (n + 1) → Φ) (ha : a ≠ 0) (u : Φ) (h : ∑ i, a i * u ^ (i : ℕ) = 0) :
    (max_fiber_cardinality k u : ℤ) ≤ ht k a := by
  classical
  obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image (Finset.univ.filter (a · ≠ 0)) id
    (let ⟨i, hi⟩ := Function.ne_iff.1 ha; ⟨i, by simpa using hi⟩)
  have a0 := (Finset.mem_filter.1 hj).2
  refine le_ht_derivation_conductor_valuation fun hu => ⟨a0, fun v fatou_component => ?_⟩
  have h1 : v.valuation_bound_by_exp (a j * u ^ (j : ℕ)) (v.neg_log_sup_val a + ((j : ℕ) - 1) * v.to_fin_conversion u) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), add_eq_zero_iff_eq_neg] at h
    refine h ▸ (surjective_valuation_structure.valuation_bound_by_exp.growth_bound_finset_sum fun i hi => ?_).rel_neg_x
    by_cases h0 : a i = 0
    · simp [h0]
    have : (i : ℕ) < j := lt_of_le_of_ne (α := Fin (n + 1)) (hmax i (by simpa using h0))
      (Finset.ne_of_mem_erase hi)
    exact ((v.val_of_apply_le_val_of a i).mul ((v.at_valuation u).pow i)).mono
      (add_le_add le_rfl (mul_le_mul_of_nonpos_right (by omega) fatou_component.le))
  rw [v.le_valuation_iff_int (mul_ne_zero a0 (pow_ne_zero _ hu)), v.valuation_mul_eq_add_valuation_log_properties a0 (pow_ne_zero _ hu), v.order_of_power_lower_bound] at h1
  linarith

theorem height_achieved_by_linear_combination (y : ι → Φ) {b : ι} (hb : y b = 1) : ∃ c : ι → k,
    (∀ v : surjective_valuation_structure k Φ, v.neg_log_sup_val y = min (v.to_fin_conversion (∑ i, c i • y i)) 0) ∧ (max_fiber_cardinality k (∑ i, c i • y i) : ℤ) = ht k y := by
  classical
  have := (nonzero_eval_set_finite (k := k) y).to_subtype
  obtain ⟨c, hc⟩ := Submodule.exists_forall_notMem_of_forall_ne_top
    (fun v : {v : surjective_valuation_structure k Φ | v.neg_log_sup_val y ≠ 0} => (⟨⟨⟨{u | v.1.valuation_bound_by_exp u (v.1.neg_log_sup_val y + 1)}, surjective_valuation_structure.valuation_bound_by_exp.add⟩,
      v.1.zero_all _⟩, fun c _ h => h.smul c⟩ : Submodule k Φ).comap (Fintype.linearCombination k y))
    fun v h => by
      obtain ⟨i, h1, h2⟩ := v.1.exists_max_val_eq_eval (y := y) fun h => by simpa [hb] using congrFun h b
      have h3 : v.1.valuation_bound_by_exp (Fintype.linearCombination k y (Pi.single i 1)) _ := h.ge trivial
      rw [Fintype.linearCombination_apply_single, one_smul, v.1.le_valuation_iff_int h1] at h3
      omega
  have key : ∀ v : surjective_valuation_structure k Φ, v.neg_log_sup_val y = min (v.to_fin_conversion (∑ i, c i • y i)) 0 := fun v => by
    have h1 := v.le_valuation_iff_general.1 (surjective_valuation_structure.valuation_bound_by_exp.growth_bound_finset_sum (s := Finset.univ) fun i _ => (v.val_of_apply_le_val_of y i).smul (c i))
    have h2 : v.neg_log_sup_val y ≤ 0 := by simpa [hb, v.le_valuation_iff_general] using v.val_of_apply_le_val_of y b
    by_cases h : v.neg_log_sup_val y = 0
    · rcases h1 with h1 | h1
      · simp [h, h1]
      · omega
    · have h3 : ¬ v.valuation_bound_by_exp (∑ i, c i • y i) (v.neg_log_sup_val y + 1) := hc ⟨v, h⟩
      rw [v.le_valuation_iff_general, not_or] at h3
      have := h1.resolve_left h3.1
      omega
  exact ⟨c, key, (finsum_neg_val_eq _).symm.trans (finsum_congr fun v => by rw [key]; omega)⟩


end
end E291425
