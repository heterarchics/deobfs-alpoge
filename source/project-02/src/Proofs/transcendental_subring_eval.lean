import Proofs.flat_derivation_extension

namespace bounded_height_framework.reduced_basis_valuation.derivation_extension_lattice_reduction.exponential_series_and_frame_derivations

open PowerSeries

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F]

variable (Ω) in
noncomputable def eval_term (φ : F →+* PowerSeries F) : Subring (PowerSeries F) :=
  Subring.closure (Set.range (PowerSeries.map (algebraMap Ω F)) ∪ Set.range φ)

theorem injective_map_preserves_subfield {K : Type} [Field K] {ι : PowerSeries F →+* K} (hι : Function.Injective ι)
    {E : Subfield K} {ψ : F →+* PowerSeries F}
    (sym_implies : ∀ p, ι (PowerSeries.map (algebraMap Ω F) p) ∈ E) (hψ : ∀ f, ι (ψ f) ∈ E) {g : PowerSeries F}
    (hg : ∃ u ∈ eval_term Ω ψ, ∃ v ∈ eval_term Ω ψ, v ≠ 0 ∧ g * v = u) : ι g ∈ E := by
  obtain ⟨u, hu, v, frame_derivative_formula, cons_le_sum_pairs, huv⟩ := hg
  have hle : eval_term Ω ψ ≤ E.toSubring.comap ι :=
    Subring.closure_le.mpr (Set.union_subset (Set.range_subset_iff.mpr sym_implies)
      (Set.range_subset_iff.mpr hψ))
  have h_iota_v_ne_zero : ι v ≠ 0 := (map_ne_zero_iff ι hι).mpr cons_le_sum_pairs
  have : ι g = ι u / ι v := by rw [eq_div_iff h_iota_v_ne_zero, ← map_mul, huv]
  rw [this]
  exact E.div_mem (hle hu) (hle frame_derivative_formula)

theorem transcendental_eval_nonzero {x : F} (hx : Transcendental Ω x) {p : Polynomial (PowerSeries Ω)}
    (hp : p ≠ 0) : p.eval₂ (PowerSeries.map (algebraMap Ω F)) (PowerSeries.C x) ≠ 0 := by
  classical
  obtain ⟨k, hk⟩ : ∃ k, p.coeff k ≠ 0 := by
    by_contra h
    push Not at h
    exact hp (Polynomial.ext fun k => by simp [h k])
  obtain ⟨n, hn⟩ : ∃ n, PowerSeries.coeff n (p.coeff k) ≠ 0 := by
    by_contra h
    push Not at h
    exact hk (PowerSeries.ext fun n => by simp [h n])
  let q : Polynomial Ω := ∑ i ∈ p.support, Polynomial.monomial i (PowerSeries.coeff n (p.coeff i))
  have hq : q ≠ 0 := by
    intro h0
    have := congrArg (Polynomial.coeff · k) h0
    simp only [q, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial,
      Polynomial.coeff_zero] at this
    exact hn (by simpa [hk] using this)
  intro h
  apply hx
  refine ⟨q, hq, ?_⟩
  have := congrArg (PowerSeries.coeff n) h
  rw [Polynomial.eval₂_eq_sum, Polynomial.sum_def, map_sum] at this
  simp only [q, map_sum, Polynomial.aeval_monomial]
  simpa [← map_pow, PowerSeries.coeff_mul_C, PowerSeries.coeff_map] using this

theorem complex_algebra_map_is_constant [Algebra ℂ Ω] (valuation_data_structure_valuation_geometric_conditions : Ω →+* PowerSeries Ω) (bad_set : F →+* PowerSeries F)
    (hd : ∀ c, bad_set (algebraMap Ω F c) = PowerSeries.map (algebraMap Ω F) (valuation_data_structure_valuation_geometric_conditions c))
    (hC : ∀ z : ℂ, valuation_data_structure_valuation_geometric_conditions (algebraMap ℂ Ω z) = PowerSeries.C (algebraMap ℂ Ω z))
    (x : F) (hx : Transcendental Ω x)
    (h1 : ∀ f, ∃ u ∈ eval_term Ω (PowerSeries.C (R := F)), ∃ v ∈ eval_term Ω (PowerSeries.C (R := F)),
      v ≠ 0 ∧ bad_set f * v = u)
    (h2 : ∀ f, ∃ u ∈ eval_term Ω bad_set, ∃ v ∈ eval_term Ω bad_set, v ≠ 0 ∧ PowerSeries.C f * v = u) :
    ∀ μ ∈ finite_set_of_pullbacks Ω F, valuation_data_structure_valuation_geometric_conditions μ = PowerSeries.C μ := by
  classical
  intro μ hμ
  let L := FractionRing (PowerSeries Ω)
  let K := AlgebraicClosure (FractionRing (PowerSeries F))
  let ι : PowerSeries F →+* K :=
    (algebraMap (FractionRing (PowerSeries F)) K).comp (algebraMap (PowerSeries F) _)
  have hι : Function.Injective ι := (algebraMap (FractionRing (PowerSeries F)) K).injective.comp
    (IsFractionRing.injective (PowerSeries F) (FractionRing (PowerSeries F)))
  let φ : PowerSeries Ω →+* PowerSeries F := PowerSeries.map (algebraMap Ω F)
  have hφ : Function.Injective φ := PowerSeries.map_injective _ (algebraMap Ω F).injective
  let _ : Algebra L K := (IsFractionRing.lift (A := PowerSeries Ω) (K := L) (g := ι.comp φ)
    (hι.comp hφ)).toAlgebra
  have hLK : ∀ p, algebraMap L K (algebraMap (PowerSeries Ω) L p) = ι (φ p) := fun p =>
    IsFractionRing.lift_algebraMap _ p
  let Ω'' := algebraicClosure L K
  have _ : IsAlgClosed Ω'' := IsAlgClosure.isAlgClosed L
  let ρ : PowerSeries Ω →+* Ω'' := (algebraMap L Ω'').comp (algebraMap _ L)
  have hρ : Function.Injective ρ := (algebraMap L Ω'').injective.comp
    (IsFractionRing.injective (PowerSeries Ω) L)
  have h_power_eq : ∀ p, (ρ p : K) = ι (φ p) := hLK
  let _ : Algebra ℂ Ω'' := (ρ.comp ((PowerSeries.C (R := Ω)).comp (algebraMap ℂ Ω))).toAlgebra
  let i : Ω →ₐ[ℂ] Ω'' := { ρ.comp PowerSeries.C with commutes' := fun _ => rfl }
  let e : Ω →ₐ[ℂ] Ω'' := { ρ.comp valuation_data_structure_valuation_geometric_conditions with
    commutes' := fun z => by
      change ρ (valuation_data_structure_valuation_geometric_conditions (algebraMap ℂ Ω z)) = ρ (PowerSeries.C (algebraMap ℂ Ω z))
      rw [hC] }
  have key : ∀ (ψ : F →+* PowerSeries F) (g : PowerSeries F),
      (∃ u ∈ eval_term Ω ψ, ∃ v ∈ eval_term Ω ψ, v ≠ 0 ∧ g * v = u) →
      ι g ∈ IntermediateField.adjoin Ω'' (Set.range (ι.comp ψ)) := fun ψ g hg =>
    injective_map_preserves_subfield (E := (IntermediateField.adjoin Ω'' (Set.range (ι.comp ψ))).toSubfield) hι
      (fun p => by rw [← h_power_eq]; exact IntermediateField.algebraMap_mem _ (ρ p))
      (fun f => IntermediateField.subset_adjoin _ _ ⟨f, rfl⟩) hg
  let adjoin_result := IntermediateField.adjoin Ω'' (Set.range (ι.comp (PowerSeries.C (R := F))))
  let j : F →+* adjoin_result := (ι.comp PowerSeries.C).codRestrict adjoin_result
    fun f => IntermediateField.subset_adjoin _ _ ⟨f, rfl⟩
  let j' : F →+* adjoin_result := (ι.comp bad_set).codRestrict adjoin_result fun f => key PowerSeries.C (bad_set f) (h1 f)
  have coordinate_growth_bound : Transcendental Ω'' (j x) := by
    have t1 : Transcendental L (ι (PowerSeries.C x)) := by
      rintro ⟨p, hp, hpx⟩
      have hq := IsLocalization.integerNormalization_eval₂_eq_zero (nonZeroDivisors (PowerSeries Ω))
        (algebraMap L K) p hpx
      have hcomp : (algebraMap L K).comp (algebraMap (PowerSeries Ω) L) = ι.comp φ :=
        RingHom.ext hLK
      rw [hcomp, ← Polynomial.hom_eval₂] at hq
      exact transcendental_eval_nonzero hx (mt IsFractionRing.integerNormalization_eq_zero_iff.mp hp)
        (hι (hq.trans (map_zero ι).symm))
    have t2 : Transcendental Ω'' (ι (PowerSeries.C x)) :=
      (Algebra.IsAlgebraic.transcendental_iff L Ω'').mp t1
    exact (transcendental_algebraMap_iff (A := K) (algebraMap adjoin_result K).injective).mp t2
  have hj : compatible_field_extension i.toRingHom j := by
    refine ⟨fun a => ?_, ?_, ⟨x, coordinate_growth_bound⟩⟩
    · apply Subtype.ext
      change ι (PowerSeries.C (algebraMap Ω F a)) = (ρ (PowerSeries.C a) : K)
      rw [h_power_eq, PowerSeries.map_C]
    · apply IntermediateField.lift_injective adjoin_result
      rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, ← Set.range_comp]
      rfl
  have bounded_annihilator_existence : IntermediateField.adjoin Ω'' (Set.range j') = ⊤ := by
    apply IntermediateField.lift_injective adjoin_result
    rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, ← Set.range_comp]
    apply le_antisymm
    · exact IntermediateField.adjoin_le_iff.mpr (Set.range_subset_iff.mpr fun f => (j' f).2)
    · refine IntermediateField.adjoin_le_iff.mpr (Set.range_subset_iff.mpr fun f => ?_)
      exact key bad_set _ (h2 f)
  have hj' : compatible_field_extension e.toRingHom j' := by
    refine ⟨fun a => ?_, bounded_annihilator_existence, ?_⟩
    · apply Subtype.ext
      change ι (bad_set (algebraMap Ω F a)) = (ρ (valuation_data_structure_valuation_geometric_conditions a) : K)
      rw [h_power_eq, hd]
    · by_contra kernel_nonzero
      push Not at kernel_nonzero
      have _ : Algebra.IsAlgebraic Ω'' (IntermediateField.adjoin Ω'' (Set.range j')) :=
        IntermediateField.isAlgebraic_adjoin fun _ ⟨f, hf⟩ => hf ▸
          (not_not.mp (kernel_nonzero f)).isIntegral
      have hmem : j x ∈ IntermediateField.adjoin Ω'' (Set.range j') := bounded_annihilator_existence ▸ trivial
      exact coordinate_growth_bound (IntermediateField.isAlgebraic_iff.mp
        (Algebra.IsAlgebraic.isAlgebraic (⟨j x, hmem⟩ : IntermediateField.adjoin Ω'' (Set.range j'))))
  have := hμ Ω'' adjoin_result i e j j' hj hj'
  exact (hρ this).symm

end bounded_height_framework.reduced_basis_valuation.derivation_extension_lattice_reduction.exponential_series_and_frame_derivations
