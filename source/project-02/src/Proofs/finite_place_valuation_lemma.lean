import Proofs.discriminant_conductor_bound

noncomputable section

namespace bounded_height_framework.height_bound_conjectures_2.adelic_structure

open NumberField Height Module Polynomial

lemma log_abs_norm_nonneg_discriminant_height_main {F : Type} [Field F] [NumberField F] (w : FinitePlace F) :
    0 ≤ Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) :=
  Real.log_natCast_nonneg _

lemma finite_place_measure_basic_props {F : Type} [Field F] [NumberField F] (S T : Set (FinitePlace F)) :
    0 ≤ sum_log_abs_norm_places S ∧ (T.Finite → S ⊆ T → sum_log_abs_norm_places S ≤ sum_log_abs_norm_places T) := by
  refine ⟨finsum_nonneg fun w => finsum_nonneg fun _ => log_abs_norm_nonneg_discriminant_height_main w,
    fun hT hST => ?_⟩
  have hS := hT.subset hST
  unfold sum_log_abs_norm_places
  rw [finsum_mem_eq_finite_toFinset_sum _ hS, finsum_mem_eq_finite_toFinset_sum _ hT]
  exact Finset.sum_le_sum_of_subset_of_nonneg (by simpa using hST)
    fun w _ _ => log_abs_norm_nonneg_discriminant_height_main w

lemma injective_image_is_finite {F : Type} [Field F] [NumberField F] (d : ℕ) (y : Fin d → F)
    (hy : Function.Injective y) : (minimal_difference_places y).Finite := by
  have hfin : (⋃ p : Fin d × Fin d,
      {w : FinitePlace F | p.1 ≠ p.2 ∧ w (y p.1 - y p.2) ≠ 1}).Finite := by
    refine Set.finite_iUnion fun p => ?_
    by_cases hp : p.1 = p.2
    · simp [hp]
    · have kernel_nonzero : y p.1 - y p.2 ≠ 0 := sub_ne_zero.mpr (hy.ne hp)
      have h := FinitePlace.hasFiniteMulSupport (K := F) kernel_nonzero
      exact Set.Finite.subset h fun w hw => hw.2
  refine hfin.subset fun w hw => ?_
  obtain ⟨i, j, a, b, hij, hlt⟩ := hw
  by_contra hnot
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_and, not_not] at hnot
  have h1 : w (y i - y j) = 1 := hnot (i, j) hij
  by_cases hab : a = b
  · subst hab
    rw [sub_self, map_zero] at hlt
    exact absurd hlt (not_lt.mpr (apply_nonneg w _))
  · rw [h1, hnot (a, b) hab] at hlt
    exact lt_irrefl _ hlt

lemma place_extension_valuation_power {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L]
    [Algebra F L] (w : FinitePlace F) (v : FinitePlace L) (frame_derivative_formula : v ∈ gen_set_at_j L {w}) (x : F) :
    ∃ n : ℕ, 0 < n ∧ v (algebraMap F L x) = w x ^ n := by
  obtain ⟨w', hw', h⟩ := frame_derivative_formula
  rw [Set.mem_singleton_iff] at hw'
  subst hw'
  have : v.maximalIdeal.asIdeal.LiesOver w'.maximalIdeal.asIdeal := ⟨h.symm⟩
  refine ⟨_, mul_pos (v.maximalIdeal.asIdeal.ramificationIdx_pos (𝓞 F))
    (v.maximalIdeal.asIdeal.inertiaDeg_pos (𝓞 F)), ?_⟩
  have key := FinitePlace.equivHeightOneSpectrum_symm_apply_algebraMap w'.maximalIdeal
    v.maximalIdeal x
  have e1 : FinitePlace.equivHeightOneSpectrum.symm v.maximalIdeal = v :=
    FinitePlace.equivHeightOneSpectrum.symm_apply_apply v
  have e2 : FinitePlace.equivHeightOneSpectrum.symm w'.maximalIdeal = w' :=
    FinitePlace.equivHeightOneSpectrum.symm_apply_apply w'
  rw [e1, e2] at key
  exact key

lemma place_extension_unit_iff {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L]
    [Algebra F L] (w : FinitePlace F) (v : FinitePlace L) (frame_derivative_formula : v ∈ gen_set_at_j L {w}) (x : F) :
    (v (algebraMap F L x) ≤ 1 ↔ w x ≤ 1) ∧ (v (algebraMap F L x) = 1 ↔ w x = 1) := by
  obtain ⟨n, hn, h⟩ := place_extension_valuation_power w v frame_derivative_formula x
  rw [h]
  exact ⟨pow_le_one_iff_of_nonneg (apply_nonneg w x) hn.ne',
    pow_eq_one_iff_of_nonneg (apply_nonneg w x) hn.ne'⟩

lemma places_over_all_is_all {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L]
    [Algebra F L] : gen_set_at_j L (Set.univ : Set (FinitePlace F)) = Set.univ := by
  refine Set.eq_univ_of_forall fun v =>
    ⟨FinitePlace.mk (v.maximalIdeal.under (𝓞 F)), Set.mem_univ _, ?_⟩
  rw [FinitePlace.maximalIdeal_mk]
  rfl

lemma places_over_finite_is_finite {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L]
    [Algebra F L] (S : Set (FinitePlace F)) (hS : S.Finite) : (gen_set_at_j L S).Finite := by
  have hsub : gen_set_at_j L S ⊆ ⋃ w ∈ S, gen_set_at_j L {w} := fun v ⟨w, hw, h⟩ =>
    Set.mem_biUnion hw ⟨w, rfl, h⟩
  refine Set.Finite.subset (hS.biUnion fun w _ => ?_) hsub
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot w.maximalIdeal.ne_bot
  have h_nonempty_6 : algebraMap F L (algebraMap (𝓞 F) F x) ≠ 0 := by
    rw [ne_eq, map_eq_zero_iff _ (algebraMap F L).injective,
      map_eq_zero_iff _ (IsFractionRing.injective (𝓞 F) F)]
    exact hx0
  have hw : w (algebraMap (𝓞 F) F x) < 1 := by
    rw [← FinitePlace.norm_embedding_eq]
    exact (FinitePlace.norm_lt_one_iff_mem (R := 𝓞 F) (K := F) (v := w.maximalIdeal) x).mpr hx
  have h := FinitePlace.hasFiniteMulSupport (K := L) h_nonempty_6
  refine Set.Finite.subset h fun v frame_derivative_formula => ?_
  exact fun h1 => hw.ne ((place_extension_unit_iff w v frame_derivative_formula _).2.mp h1)

def prime_from_finite_place (w : FinitePlace ℚ) : ℕ :=
  Rat.HeightOneSpectrum.natGenerator w.maximalIdeal

lemma prime_from_place_injective : Function.Injective prime_from_finite_place :=
  fun _ _ h => FinitePlace.maximalIdeal_injective
    (Rat.HeightOneSpectrum.primesEquiv.injective (Subtype.ext h))

lemma place_lt_one_iff_dvd (w : FinitePlace ℚ) (m : ℤ) :
    w (m : ℚ) < 1 ↔ prime_from_finite_place w ∣ m.natAbs := by
  have h1 : (m : ℚ) = algebraMap (𝓞 ℚ) ℚ (m : 𝓞 ℚ) := (map_intCast _ m).symm
  have h2 : (m : 𝓞 ℚ) ∈ w.maximalIdeal.asIdeal ↔
      m ∈ w.maximalIdeal.asIdeal.map (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)) := by
    rw [← Ideal.apply_mem_of_equiv_iff (f := Rat.IsIntegralClosure.intEquiv (𝓞 ℚ))
      (x := (m : 𝓞 ℚ)), map_intCast, Int.cast_id]
  rw [h1, ← FinitePlace.norm_embedding_eq,
    FinitePlace.norm_lt_one_iff_mem (R := 𝓞 ℚ) (K := ℚ) (v := w.maximalIdeal), h2,
    prime_from_finite_place, Rat.HeightOneSpectrum.natGenerator_dvd_iff, Int.natCast_natAbs]
  rcases abs_choice m with h | h <;> simp [h]

lemma abs_norm_eq_prime (w : FinitePlace ℚ) :
    Ideal.absNorm w.maximalIdeal.asIdeal = prime_from_finite_place w := by
  rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, prime_from_finite_place,
    Nat.card_congr (Ideal.quotientEquiv w.maximalIdeal.asIdeal
      (Ideal.span {((Rat.HeightOneSpectrum.natGenerator w.maximalIdeal : ℕ) : ℤ)})
      (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ))
      (by rw [Rat.HeightOneSpectrum.span_natGenerator]; rfl)).toEquiv]
  exact Int.card_ideal_quot _

lemma places_dividing_m_finite_and_measure (m : ℤ) (hm : m ≠ 0) :
    {w : FinitePlace ℚ | w m < 1}.Finite ∧
      sum_log_abs_norm_places {w : FinitePlace ℚ | w m < 1} = Real.log (max_distance m) := by
  have hS : {w : FinitePlace ℚ | w m < 1} =
      prime_from_finite_place ⁻¹' (m.natAbs.primeFactors : Set ℕ) := by
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Finset.mem_coe, Nat.mem_primeFactors,
      place_lt_one_iff_dvd]
    exact ⟨fun h => ⟨Rat.HeightOneSpectrum.prime_natGenerator _, h, Int.natAbs_ne_zero.mpr hm⟩,
      fun h => h.2.1⟩
  have himage : prime_from_finite_place ''
      (prime_from_finite_place ⁻¹' (m.natAbs.primeFactors : Set ℕ)) = m.natAbs.primeFactors := by
    refine Set.image_preimage_eq_of_subset fun p hp => ?_
    have hp' : p.Prime := Nat.prime_of_mem_primeFactors hp
    obtain ⟨v, frame_derivative_formula⟩ := (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).surjective ⟨p, hp'⟩
    refine ⟨FinitePlace.mk v, ?_⟩
    rw [prime_from_finite_place, FinitePlace.maximalIdeal_mk]
    exact congrArg Subtype.val frame_derivative_formula
  rw [hS]
  refine ⟨Set.Finite.preimage prime_from_place_injective.injOn (Finset.finite_toSet _), ?_⟩
  have key := finsum_mem_image (f := fun n : ℕ => Real.log (n : ℝ))
    (prime_from_place_injective.injOn
      (s := prime_from_finite_place ⁻¹' (m.natAbs.primeFactors : Set ℕ)))
  rw [himage, finsum_mem_coe_finset] at key
  unfold sum_log_abs_norm_places max_distance
  rw [Real.log_prod fun p hp => by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero,
    key]
  refine finsum_congr fun w => finsum_congr fun _ => ?_
  rw [abs_norm_eq_prime]

theorem main_result_140 : conductor_properties_conjecture := by
  refine ⟨fun F _ _ S T => finite_place_measure_basic_props S T,
    fun F _ _ d y hy => injective_image_is_finite d y hy,
    fun F L _ _ _ _ _ => ⟨places_over_all_is_all, fun S hS => places_over_finite_is_finite S hS,
      fun w v frame_derivative_formula x => place_extension_unit_iff w v frame_derivative_formula x⟩,
    fun m hm => places_dividing_m_finite_and_measure m hm⟩

end bounded_height_framework.height_bound_conjectures_2.adelic_structure
