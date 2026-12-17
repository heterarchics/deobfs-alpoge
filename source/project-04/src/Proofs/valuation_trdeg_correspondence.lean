import Proofs.valuation_degree_transcendence

namespace E291425
open IntermediateField WithZero
variable {k Φ : Type} [Field k] [IsAlgClosed k] [CharZero k] [Field Φ] [Algebra k Φ] [transcendental_extension_class_derivation_conductor_valuation k Φ]

section Helpers
open IsDedekindDomain
omit [IsAlgClosed k] [CharZero k]

omit [transcendental_extension_class_derivation_conductor_valuation k Φ] in
theorem transcendental_degree_one_finite_dim [Algebra.EssFiniteType k Φ] (h : Algebra.trdeg k Φ ≤ 1) {t : Φ}
    (ht : Transcendental k t) : FiniteDimensional k⟮t⟯ Φ := by
  have h1 := (((algebraicIndependent_unique_type_iff (x := fun _ : Unit => t)).2
    ht).isTranscendenceBasis_of_trdeg_le_of_finite (by simpa using h)).isAlgebraic_field
  rw [Set.range_const] at h1
  have : Algebra.EssFiniteType k⟮t⟯ Φ := .of_comp k _ _
  exact Algebra.finite_of_essFiniteType_of_isAlgebraic

open scoped algebraAdjoinAdjoin in
theorem essfinite_type_trdeg_le_one : Algebra.EssFiniteType k Φ ∧ Algebra.trdeg k Φ ≤ 1 := by
  obtain ⟨t, -, _⟩ := transcendental_extension_class_derivation_conductor_valuation.out (k := k) (Φ := Φ)
  have : Algebra.EssFiniteType k k⟮t⟯ := essFiniteType_iff.2 ⟨{t}, by simp⟩
  have : Algebra.IsAlgebraic (Algebra.adjoin k {t}) Φ := .trans _ k⟮t⟯ Φ
  exact ⟨.comp k k⟮t⟯ Φ, by simpa using Algebra.IsAlgebraic.trdeg_le_cardinalMk k ({t} : Set Φ)⟩

omit [transcendental_extension_class_derivation_conductor_valuation k Φ]

theorem adjoin_single_is_pir (t : Φ) : IsPrincipalIdealRing (Algebra.adjoin k {t}) := by
  rw [Algebra.adjoin_singleton_eq_range_aeval]
  exact .of_surjective _ (Polynomial.aeval t).rangeRestrict_surjective

theorem integral_element_in_valuation_ring_mv {R : Type} [CommRing R] [Algebra R Φ] (O : ValuationSubring Φ)
    (h : ∀ r, algebraMap R Φ r ∈ O) {u : Φ} (hu : IsIntegral R u) : u ∈ O := by
  let _ := ((algebraMap R Φ).codRestrict O h).toAlgebra
  have : IsScalarTower R O Φ := .of_algebraMap_eq fun _ => rfl
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 (hu.tower_top (A := O))
  exact y.2

theorem adjoin_elements_in_valuation_subring (O : ValuationSubring Φ) (hk : ∀ c : k, algebraMap k Φ c ∈ O) {t : Φ}
    (ht : t ∈ O) (r : Algebra.adjoin k {t}) : algebraMap _ Φ r ∈ O :=
  Algebra.adjoin_le (S := ⟨O.toSubring.toSubsemiring, hk⟩) (Set.singleton_subset_iff.2 ht) r.2

theorem valuation_subring_height_one_correspondence_derivation_conductor_valuation {B : Type} [CommRing B] [IsDedekindDomain B] [Algebra B Φ] [IsFractionRing B Φ]
    (O : ValuationSubring Φ) (hB : ∀ b, algebraMap B Φ b ∈ O) (hO : O ≠ ⊤) :
    ∃ P : HeightOneSpectrum B, ∀ u, u ∈ O ↔ P.valuation Φ u ≤ 1 := by
  let I := (IsLocalRing.maximalIdeal O).comap ((algebraMap B Φ).codRestrict O hB)
  have hI : ∀ b, b ∈ I ↔ O.valuation (algebraMap B Φ b) < 1 := fun b =>
    O.valuation_lt_one_iff ⟨_, hB b⟩
  have hd : ∀ n d u, d ∉ I → u * algebraMap B Φ d = algebraMap B Φ n →
      O.valuation u = O.valuation (algebraMap B Φ n) := fun n d u hd e => by
    rw [← e, map_mul, le_antisymm ((O.valuation_le_one_iff _).2 (hB d))
      (not_lt.1 ((hI d).not.1 hd)), mul_one]
  let P : HeightOneSpectrum B := ⟨I, Ideal.comap_isPrime _ _, fun h0 => hO (eq_top_iff.2 fun u _ => by
    obtain ⟨⟨n, d⟩, e⟩ := IsLocalization.surj (nonZeroDivisors B) u
    rw [← O.valuation_le_one_iff, hd n d u (h0 ▸ nonZeroDivisors.ne_zero d.2) e]
    exact (O.valuation_le_one_iff _).2 (hB n))⟩
  refine ⟨P, fun u => ⟨fun hu => not_lt.1 fun h => ?_, fun h => ?_⟩⟩
  · have h1 : P.valuation Φ u⁻¹ < 1 := by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ h
    obtain ⟨n, d, e⟩ := P.exists_primeCompl_mul_eq_of_integer _ h1.le
    have h2 : n ∈ I := (P.valuation_lt_one_iff_mem (K := Φ) n).1 (by
      change P.valuation Φ (algebraMap B Φ n) < 1
      rwa [← e, map_mul, P.valuation_eq_one_iff_notMem.2 d.2, mul_one])
    rw [hI, ← hd n d _ d.2 e, map_inv₀, inv_lt_one₀ (by
      rw [Valuation.pos_iff]; rintro rfl; simp at h)] at h2
    exact h2.not_ge ((O.valuation_le_one_iff u).2 hu)
  · obtain ⟨n, d, e⟩ := P.exists_primeCompl_mul_eq_of_integer _ h
    rw [← O.valuation_le_one_iff, hd n d u d.2 e]
    exact (O.valuation_le_one_iff _).2 (hB n)

noncomputable def valuation_from_height_one {B : Type} [CommRing B] [IsDedekindDomain B] [Algebra B Φ]
    [IsFractionRing B Φ] (h : ∀ c : k, algebraMap k Φ c ∈ (algebraMap B Φ).range)
    (P : HeightOneSpectrum B) : surjective_valuation_structure k Φ where
  val := P.valuation Φ
  surj := P.valuation_surjective Φ
  const c hc := by
    have h1 : ∀ c, P.valuation Φ (algebraMap k Φ c) ≤ 1 := fun c =>
      let ⟨b, hb⟩ := h c; hb ▸ P.valuation_le_one b
    have h2 := h1 c⁻¹
    rw [map_inv₀, map_inv₀, inv_le_one₀ (by simpa [Valuation.pos_iff] using hc)] at h2
    exact le_antisymm (h1 c) h2

theorem k_in_integral_closure_range (t : Φ) (c : k) :
    algebraMap k Φ c ∈ (algebraMap (integralClosure (Algebra.adjoin k {t}) Φ) Φ).range :=
  ⟨⟨_, isIntegral_algebraMap (x := algebraMap k (Algebra.adjoin k {t}) c)⟩, rfl⟩

theorem surjective_valuation_structure.valuation_ring_homomorphism_compatibility {L : Type} [Field L] [Algebra k L] (φ : Φ →+* L) (v : surjective_valuation_structure k Φ)
    (w : surjective_valuation_structure k L) (h : ∀ u, v.valuation_bound_by_exp u 0 → w.valuation_bound_by_exp (φ u) 0) (u : Φ) :
    w.to_fin_conversion (φ u) = w.to_fin_conversion (φ v.pair_AD_satisfies) * v.to_fin_conversion u := by
  by_cases hu : u = 0
  · simp [hu]
  have h0 := zpow_ne_zero (v.to_fin_conversion u) v.preimage_of_exp_neg_one_ne_zero
  have h1 : v.to_fin_conversion (u / v.pair_AD_satisfies ^ v.to_fin_conversion u) = 0 := by simp [v.valuation_div_eq_sub hu h0]
  have h2 := div_ne_zero hu h0
  have h3 := (w.le_valuation_iff_int ((map_ne_zero φ).2 h2)).1 (h _ ((v.le_valuation_iff_int h2).2 h1.ge))
  have h4 := (w.le_valuation_iff_int ((map_ne_zero φ).2 (inv_ne_zero h2))).1
    (h _ ((v.le_valuation_iff_int (inv_ne_zero h2)).2 (by rw [v.valuation_inv_eq_neg, h1, neg_zero])))
  rw [map_inv₀, w.valuation_inv_eq_neg] at h4
  rw [map_div₀, w.valuation_div_eq_sub ((map_ne_zero φ).2 hu) ((map_ne_zero φ).2 h0), map_zpow₀,
    w.valuation_pow_int_valuation_log_properties] at h3 h4
  linarith

theorem surjective_valuation_structure.valuation_unique_by_support {v w : surjective_valuation_structure k Φ} (h : ∀ u, v.valuation_bound_by_exp u 0 → w.valuation_bound_by_exp u 0) : v = w := by
  have h1 : ∀ u, w.to_fin_conversion u = w.to_fin_conversion v.pair_AD_satisfies * v.to_fin_conversion u := v.valuation_ring_homomorphism_compatibility (RingHom.id Φ) w h
  have h2 := Int.eq_one_of_mul_eq_one_right ((w.le_valuation_iff_int v.preimage_of_exp_neg_one_ne_zero).1
    (h _ ((v.le_valuation_iff_int v.preimage_of_exp_neg_one_ne_zero).2 (by simp)))) ((h1 w.pair_AD_satisfies).symm.trans w.log_valuation_of_preimage_eq_one)
  refine surjective_valuation_structure.ext (Valuation.ext fun u => ?_)
  by_cases hu : u = 0
  · simp [hu]
  · rw [v.maps_to_val_eq hu, w.maps_to_val_eq hu, h1, h2, one_mul]

theorem surjective_valuation_structure.valuation_from_dedekind_domain_classification (v : surjective_valuation_structure k Φ) {B : Type} [CommRing B] [IsDedekindDomain B] [Algebra B Φ]
    [IsFractionRing B Φ] (h : ∀ c : k, algebraMap k Φ c ∈ (algebraMap B Φ).range)
    (hB : ∀ b, v.valuation_bound_by_exp (algebraMap B Φ b) 0) : ∃ P, v = valuation_from_height_one h P := by
  obtain ⟨P, hP⟩ := valuation_subring_height_one_correspondence_derivation_conductor_valuation v.val.valuationSubring (fun b => v.zero_iff_val_le_one.1 (hB b)) fun h0 => by
    simpa using (v.le_valuation_iff_int (inv_ne_zero v.preimage_of_exp_neg_one_ne_zero)).1 (v.zero_iff_val_le_one.2 (h0.ge trivial))
  exact ⟨P, surjective_valuation_structure.valuation_unique_by_support fun u hu => (surjective_valuation_structure.zero_iff_val_le_one _).2 ((hP u).1 (v.zero_iff_val_le_one.1 hu))⟩

theorem surjective_valuation_structure.integral_element_preserves_valuation_support (v : surjective_valuation_structure k Φ) {t u : Φ} (fatou_component : v.valuation_bound_by_exp t 0)
    (hu : IsIntegral (Algebra.adjoin k {t}) u) : v.valuation_bound_by_exp u 0 :=
  v.zero_iff_val_le_one.2 (integral_element_in_valuation_ring_mv v.val.valuationSubring
    (adjoin_elements_in_valuation_subring _ (fun c => v.zero_iff_val_le_one.1 (v.algebraMap_val_nonneg c)) (v.zero_iff_val_le_one.1 fatou_component)) hu)

end Helpers

theorem transcendental_extension_finite_dimensional {t : Φ} (ht : Transcendental k t) : FiniteDimensional k⟮t⟯ Φ :=
  have := (essfinite_type_trdeg_le_one (k := k) (Φ := Φ)).1
  transcendental_degree_one_finite_dim essfinite_type_trdeg_le_one.2 ht

theorem volume_positive {t : Φ} (ht : Transcendental k t) : 0 < max_fiber_cardinality k t :=
  have := transcendental_extension_finite_dimensional ht
  Module.finrank_pos

omit [CharZero k] [transcendental_extension_class_derivation_conductor_valuation k Φ] in
theorem transcendental_iff_not_in_k {t : Φ} : Transcendental k t ↔ ∀ c : k, t ≠ algebraMap k Φ c :=
  ⟨fun h c e => h (e ▸ isAlgebraic_algebraMap c), fun h ht =>
    let ⟨c, hc⟩ := minpoly.mem_range_of_degree_eq_one k t
      (IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible ht.isIntegral))
    h c hc.symm⟩

omit [transcendental_extension_class_derivation_conductor_valuation k Φ] in
theorem trdeg_one_transcendental_structure {ι : Type} [Finite ι] (y : ι → Φ) (hy : adjoin k (Set.range y) = ⊤)
    (h : Algebra.trdeg k Φ ≤ 1) {t : Φ} (ht : Transcendental k t) : transcendental_extension_class_derivation_conductor_valuation k Φ :=
  have : Algebra.EssFiniteType k Φ := fg_top_iff.1 (hy ▸ fg_adjoin_of_finite (Set.finite_range y))
  ⟨t, ht, transcendental_degree_one_finite_dim h ht⟩

open scoped algebraAdjoinAdjoin in
theorem integral_closure_dedekind_finite {t : Φ} (ht : Transcendental k t) :
    IsDedekindDomain (integralClosure (Algebra.adjoin k {t}) Φ) ∧
      IsFractionRing (integralClosure (Algebra.adjoin k {t}) Φ) Φ ∧
        Module.Finite (Algebra.adjoin k {t}) (integralClosure (Algebra.adjoin k {t}) Φ) :=
  have := transcendental_extension_finite_dimensional ht
  have := adjoin_single_is_pir (k := k) t
  have : CharZero k⟮t⟯ := charZero_of_injective_algebraMap (algebraMap k _).injective
  ⟨integralClosure.isDedekindDomain _ k⟮t⟯ Φ,
    integralClosure.isFractionRing_of_finite_extension k⟮t⟯ Φ, IsIntegralClosure.finite _ k⟮t⟯ Φ _⟩

theorem root_yields_valid_vector (O : ValuationSubring Φ) (hk : ∀ c : k, algebraMap k Φ c ∈ O) (hO : O ≠ ⊤) :
    ∃ v : surjective_valuation_structure k Φ, ∀ u, u ∈ O ↔ v.valuation_bound_by_exp u 0 := by
  obtain ⟨t, ht, hm⟩ : ∃ t : Φ, Transcendental k t ∧ t ∈ O := by
    obtain ⟨t, ht, -⟩ := transcendental_extension_class_derivation_conductor_valuation.out (k := k) (Φ := Φ)
    exact (O.mem_or_inv_mem t).elim (fun h => ⟨t, ht, h⟩) fun h =>
      ⟨_, fun h' => ht (IsAlgebraic.inv_iff.1 h'), h⟩
  obtain ⟨_, _, -⟩ := integral_closure_dedekind_finite ht
  obtain ⟨P, hP⟩ := valuation_subring_height_one_correspondence_derivation_conductor_valuation (B := integralClosure (Algebra.adjoin k {t}) Φ) O
    (fun b => integral_element_in_valuation_ring_mv O (adjoin_elements_in_valuation_subring O hk hm) b.2) hO
  exact ⟨valuation_from_height_one (k_in_integral_closure_range t) P, fun u => (hP u).trans (surjective_valuation_structure.zero_iff_val_le_one (valuation_from_height_one _ P)).symm⟩

theorem surjective_valuation_structure.eq_of_le_and_rev_le {v w : surjective_valuation_structure k Φ} (h : ∀ u, v.valuation_bound_by_exp u 0 → w.valuation_bound_by_exp u 0) : v = w := surjective_valuation_structure.valuation_unique_by_support h

theorem surjective_valuation_structure.valuation_shift_to_positive (v : surjective_valuation_structure k Φ) {u : Φ} (hu : v.valuation_bound_by_exp u 0) : ∃ c : k, v.valuation_bound_by_exp (u - algebraMap k Φ c) 1 := by
  by_contra! h
  have ht : Transcendental k u := transcendental_iff_not_in_k.2 fun c e => h c (by simp [e])
  obtain ⟨_, _, _⟩ := integral_closure_dedekind_finite ht
  obtain ⟨P, hP⟩ := v.valuation_from_dedekind_domain_classification (k_in_integral_closure_range u) fun b => v.integral_element_preserves_valuation_support hu b.2
  obtain ⟨⟨r, hr⟩, h1, h2⟩ := (Submodule.ne_bot_iff _).1
    (mt (Ideal.eq_bot_of_comap_eq_bot (R := Algebra.adjoin k {u})) P.ne_bot)
  have h3 : v.val r < 1 := by
    rw [hP]
    exact (P.valuation_lt_one_iff_mem (K := Φ) _).2 h1
  obtain ⟨f, rfl⟩ := (Algebra.adjoin_singleton_eq_range_aeval k u).le hr
  have pair_zero_eq_encode_decode_state : f ≠ 0 := fun h0 => h2 (Subtype.ext (by simp [h0]))
  refine h3.ne ?_
  change v.val (Polynomial.aeval u f) = 1
  rw [(IsAlgClosed.splits f).eq_prod_roots, map_mul, map_mul, Polynomial.aeval_C,
    v.const _ (by simpa using pair_zero_eq_encode_decode_state), one_mul, map_multiset_prod, map_multiset_prod]
  refine Multiset.prod_eq_one fun x hx => ?_
  simp only [Multiset.map_map, Multiset.mem_map] at hx
  obtain ⟨c, -, rfl⟩ := hx
  simpa using le_antisymm (v.zero_iff_val_le_one.1 (hu.sub_2 (v.algebraMap_val_nonneg c))) (not_lt.1 (v.val_lt_one_iff_val_pos.not.1 (h c)))

theorem integral_iff_valuation_subring {t : Φ} (ht : Transcendental k t) (u : Φ) :
    IsIntegral (Algebra.adjoin k {t}) u ↔ ∀ v : surjective_valuation_structure k Φ, v.valuation_bound_by_exp t 0 → v.valuation_bound_by_exp u 0 := by
  refine ⟨fun hu v fatou_component => v.integral_element_preserves_valuation_support fatou_component hu, fun h => ?_⟩
  obtain ⟨_, _, -⟩ := integral_closure_dedekind_finite ht
  obtain ⟨b, rfl⟩ := IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one
    (R := integralClosure (Algebra.adjoin k {t}) Φ) Φ u fun P =>
      (surjective_valuation_structure.zero_iff_val_le_one (valuation_from_height_one (k_in_integral_closure_range t) P)).1 (h _ ((surjective_valuation_structure.zero_iff_val_le_one _).2
        (P.valuation_le_one (K := Φ) (algebraMap (Algebra.adjoin k {t}) _
          ⟨t, Algebra.self_mem_adjoin_singleton k t⟩))))
  exact b.2

theorem surjective_valuation_structure.valuation_fraction_decomposition (v : surjective_valuation_structure k Φ) {t u : Φ} (ht : Transcendental k t) (fatou_component : v.valuation_bound_by_exp t 0) (hu : v.valuation_bound_by_exp u 0) :
    ∃ b s : Φ, IsIntegral (Algebra.adjoin k {t}) b ∧ IsIntegral (Algebra.adjoin k {t}) s ∧ v.valuation_bound_by_exp (s - 1) 1 ∧
      u * s = b := by
  obtain ⟨_, _, -⟩ := integral_closure_dedekind_finite ht
  obtain ⟨P, hP⟩ := v.valuation_from_dedekind_domain_classification (k_in_integral_closure_range t) fun b => v.integral_element_preserves_valuation_support fatou_component b.2
  obtain ⟨b, s, e⟩ := P.exists_primeCompl_mul_eq_of_integer u
    ((surjective_valuation_structure.zero_iff_val_le_one (valuation_from_height_one (k_in_integral_closure_range t) P)).1 (hP ▸ hu))
  obtain ⟨c, hc⟩ := v.valuation_shift_to_positive (v.integral_element_preserves_valuation_support fatou_component s.1.2)
  have c0 : c ≠ 0 := fun h => s.2 ((P.valuation_lt_one_iff_mem (K := Φ) _).1 (by
    rw [h, map_zero, sub_zero, v.val_lt_one_iff_val_pos, hP] at hc
    exact hc))
  have hi : IsIntegral (Algebra.adjoin k {t}) (algebraMap k Φ c⁻¹) :=
    isIntegral_algebraMap (x := algebraMap k (Algebra.adjoin k {t}) c⁻¹)
  refine ⟨_, _, hi.mul b.2, hi.mul s.1.2, ?_, (mul_left_comm _ _ _).trans (congrArg _ e)⟩
  simpa [mul_sub, c0] using (v.algebraMap_val_nonneg c⁻¹).mul hc

theorem multivariate_valuation_existence {ι : Type} (y : ι → Φ) (x : ι → k) (hy : ∃ i, Transcendental k (y i))
    (h : ∀ A : MvPolynomial ι k, MvPolynomial.aeval y A = 0 → MvPolynomial.eval x A = 0) :
    ∃ v : surjective_valuation_structure k Φ, ∀ i, v.valuation_bound_by_exp (y i - algebraMap k Φ (x i)) 1 := by
  let f : MvPolynomial ι k →+* Φ := (MvPolynomial.aeval y).toRingHom
  obtain ⟨O, h1, h2⟩ := ((RingHom.ker (MvPolynomial.eval x)).map
      f.rangeRestrict).image_subset_nonunits_valuationSubring fun h0 => by
    obtain ⟨A, large_exponent_constant, degree_formula_local_embedding_approximation⟩ := (Ideal.mem_map_iff_of_surjective _ f.rangeRestrict_surjective).1
      ((Ideal.eq_top_iff_one _).1 h0)
    have unit_shift_lemma : MvPolynomial.aeval y A = 1 := congrArg Subtype.val degree_formula_local_embedding_approximation
    simpa [RingHom.mem_ker.1 large_exponent_constant] using h (A - 1) (by simp [unit_shift_lemma])
  have h3 : ∀ i, y i - algebraMap k Φ (x i) = 0 ∨ (y i - algebraMap k Φ (x i))⁻¹ ∉ O := fun i =>
    O.mem_nonunits_iff_or.1 (h2 ⟨_, Ideal.mem_map_of_mem _
      (x := MvPolynomial.X i - MvPolynomial.C (x i)) (by simp), (map_sub f _ _).trans (by simp [f])⟩)
  obtain ⟨v, fatou_component⟩ := root_yields_valid_vector O (fun c => h1 ⟨MvPolynomial.C c, by simp [f]⟩) fun h0 =>
    let ⟨i, hi⟩ := hy
    (h3 i).elim (sub_ne_zero.2 (transcendental_iff_not_in_k.1 hi _)) fun h => h (h0.ge trivial)
  refine ⟨v, fun i => v.le_valuation_iff_general.2 ((h3 i).imp id fun h => ?_)⟩
  rw [fatou_component, v.le_valuation_iff_general, not_or, v.valuation_inv_eq_neg] at h
  omega

open scoped algebraAdjoinAdjoin in
theorem linear_independent_integral_basis {t : Φ} (ht : Transcendental k t) :
    ∃ ω : Fin (max_fiber_cardinality k t) → Φ, (∀ j, IsIntegral (Algebra.adjoin k {t}) (ω j)) ∧
      LinearIndependent k fun p : ℕ × Fin (max_fiber_cardinality k t) => t ^ p.1 * ω p.2 := by
  have := transcendental_extension_finite_dimensional ht
  obtain ⟨s, b, hb⟩ := FiniteDimensional.exists_is_basis_integral (Algebra.adjoin k {t}) k⟮t⟯ Φ
  let e : s ≃ Fin (max_fiber_cardinality k t) := Fintype.equivFinOfCardEq (Module.finrank_eq_card_basis b).symm
  have h1 : LinearIndependent k fun n : ℕ => AdjoinSimple.gen k t ^ n :=
    .of_comp k⟮t⟯.val.toLinearMap (by
      simpa [Function.comp_def] using (Polynomial.basisMonomials k).linearIndependent.map'
        (Polynomial.aeval t).toLinearMap (LinearMap.ker_eq_bot.2 (transcendental_iff_injective.1 ht)))
  exact ⟨b ∘ e.symm, fun j => hb _,
    linearIndependent_smul h1 (b.linearIndependent.comp _ e.symm.injective)⟩

theorem surjective_valuation_structure.three_term_max_bound (v : surjective_valuation_structure k Φ) (M : ℕ) : ∀ u, v.valuation_bound_by_exp u 0 →
    ∃ a : Fin M → k, v.valuation_bound_by_exp (u - ∑ j, a j • v.pair_AD_satisfies ^ (j : ℕ)) M := by
  induction M with
  | zero => exact fun u hu => ⟨0, by simpa using hu⟩
  | succ M ih =>
    intro u hu
    obtain ⟨c, hc⟩ := v.valuation_shift_to_positive hu
    obtain ⟨a, ha⟩ := ih _ (by simpa using hc.mul (v.at_valuation v.pair_AD_satisfies⁻¹))
    refine ⟨Fin.cons c a, ?_⟩
    convert ha.mul (v.at_valuation v.pair_AD_satisfies) using 1
    · rw [sub_mul, inv_mul_cancel_right₀ v.preimage_of_exp_neg_one_ne_zero, Finset.sum_mul, Fin.sum_univ_succ, sub_sub]
      simp [Algebra.smul_def, pow_succ, mul_assoc]
    · simp

theorem valuation_linear_combination_nonzero {ι : Type} [Fintype ι] (m : ι → Φ) (S : Finset (surjective_valuation_structure k Φ)) (M : ℕ)
    (hm : ∀ v ∈ S, ∀ i, v.valuation_bound_by_exp (m i) 0) (h : M * S.card < Fintype.card ι) :
    ∃ c : ι → k, c ≠ 0 ∧ ∀ v ∈ S, v.valuation_bound_by_exp (∑ i, c i • m i) M := by
  choose a ha using fun (v : S) i => v.1.three_term_max_bound M (m i) (hm v v.2 i)
  obtain ⟨c, hc, i, hi⟩ := (Fintype.not_linearIndependent_iff (R := k)
    (v := fun i (p : Fin M × S) => a p.2 i p.1)).1 fun h' =>
      h.not_ge (by simpa using h'.fintype_card_le_finrank)
  refine ⟨c, fun h0 => hi (congrFun h0 i), fun v fatou_component => ?_⟩
  have h1 : ∀ j, ∑ i, c i * a ⟨v, fatou_component⟩ i j = 0 := fun j => by simpa using congrFun hc (j, ⟨v, fatou_component⟩)
  convert surjective_valuation_structure.valuation_bound_by_exp.growth_bound_finset_sum (s := Finset.univ) fun i _ => (ha ⟨v, fatou_component⟩ i).smul (c i) using 1
  simp only [smul_sub, Finset.sum_sub_distrib, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp [← Finset.sum_smul, h1]

end E291425
