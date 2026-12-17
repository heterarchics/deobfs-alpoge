module
public import Proofs.valuation_subring_extension
public import Mathlib.FieldTheory.LinearDisjoint
public import Mathlib.FieldTheory.PrimitiveElement
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.NumberTheory.RamificationInertia.Valuation

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.gaussian_theta_transformations.smooth_frame_approximation_height_bounds.valuation_subring_main_results
open Polynomial NumberField IsDedekindDomain

section derivation_extension_lattice_reduction
variable {L K Ω : Type} [Field L] [Field K] [Algebra L K] [Field Ω] [Algebra K Ω] [Algebra L Ω]
  [IsScalarTower L K Ω]

private theorem minpoly_degree_le_under_range_condition (hK : ∀ x : K, IsAlgebraic L x → x ∈ Set.range (algebraMap L K))
    {α : Ω} (hα : IsIntegral L α) : (minpoly L α).natDegree ≤ (minpoly K α).natDegree := by
  have h_is_integral_15 : IsIntegral K α := hα.tower_top
  have hl := integralClosure.mem_lifts_of_monic_of_dvd_map K (minpoly.monic hα)
    (minpoly.monic h_is_integral_15) (minpoly.dvd_map_of_isScalarTower L K α)
  have hl' : minpoly K α ∈ lifts (algebraMap L K) := by
    rw [lifts_iff_coeff_lifts] at hl ⊢
    intro n
    obtain ⟨c, hc⟩ := hl n
    refine hK _ ?_
    rw [← hc]
    exact c.2.isAlgebraic
  obtain ⟨q, hq⟩ := (mem_lifts _).1 hl'
  have zero_character_bounded_denominator : q ≠ 0 := by
    rintro rfl
    rw [Polynomial.map_zero] at hq
    exact minpoly.ne_zero h_is_integral_15 hq.symm
  have h_aeval_zero_15 : aeval α q = 0 := by
    rw [← aeval_map_algebraMap K, hq, minpoly.aeval]
  calc (minpoly L α).natDegree ≤ q.natDegree := natDegree_le_of_dvd (minpoly.dvd L α h_aeval_zero_15) zero_character_bounded_denominator
    _ = (minpoly K α).natDegree := by
      rw [← hq, natDegree_map_eq_of_injective (algebraMap L K).injective]

private theorem linear_disjoint_under_range_condition [CharZero L]
    (hK : ∀ x : K, IsAlgebraic L x → x ∈ Set.range (algebraMap L K)) (E : IntermediateField L Ω)
    [FiniteDimensional L E] : E.LinearDisjoint K := by
  let pb := Field.powerBasisOfFiniteOfSeparable L E
  refine IntermediateField.LinearDisjoint.of_basis_left pb.basis ?_
  have hint : IsIntegral L ((pb.gen : E) : Ω) := (IsIntegral.of_finite L pb.gen).map E.val
  have hle : pb.dim ≤ (minpoly K ((pb.gen : E) : Ω)).natDegree := by
    rw [← pb.natDegree_minpoly, IntermediateField.minpoly_eq]
    exact minpoly_degree_le_under_range_condition hK hint
  convert (linearIndependent_pow (K := K) ((pb.gen : E) : Ω)).comp (Fin.castLE hle)
    (Fin.castLE_injective hle) using 1
  funext i
  simp [pb.basis_eq_pow]

private theorem adjoin_decomposition_valuation_specialization_derivations (E : IntermediateField L Ω) [FiniteDimensional L E] {x : Ω}
    (hx : x ∈ IntermediateField.adjoin E (Set.range (algebraMap K Ω))) :
    ∃ (n : ℕ) (e : Fin n → E) (y : Fin n → K), x = ∑ i, (e i : Ω) * algebraMap K Ω (y i) := by
  have halg : ∀ z ∈ (E : Set Ω), IsAlgebraic K z := fun z hz =>
    (((IsIntegral.of_finite L (⟨z, hz⟩ : E)).map E.val).tower_top (A := K)).isAlgebraic
  have hT := IntermediateField.adjoin_toSubalgebra_of_isAlgebraic halg
  have h_prod_ne_zero : x ∈ IntermediateField.adjoin K (E : Set Ω) := by
    induction hx using IntermediateField.adjoin_induction with
    | mem z hz =>
      obtain ⟨y, rfl⟩ := hz
      exact IntermediateField.algebraMap_mem _ y
    | algebraMap e => exact IntermediateField.subset_adjoin K _ e.2
    | add _ _ _ _ h₁ h₂ => exact add_mem h₁ h₂
    | inv _ _ h => exact inv_mem h
    | mul _ _ _ _ h₁ h₂ => exact mul_mem h₁ h₂
  have hxA : x ∈ Subalgebra.toSubmodule (Algebra.adjoin K (E : Set Ω)) := by
    rw [← hT]
    exact h_prod_ne_zero
  have hsub : (Submonoid.closure (E : Set Ω) : Set Ω) ⊆ E := fun z hz => by
    induction hz using Submonoid.closure_induction with
    | mem z h => exact h
    | one => exact one_mem E
    | mul _ _ _ _ h₁ h₂ => exact mul_mem h₁ h₂
  rw [Algebra.adjoin_eq_span] at hxA
  obtain ⟨n, f, g, hfg⟩ := Submodule.mem_span_set'.1 (Submodule.span_mono hsub hxA)
  refine ⟨n, fun i => ⟨g i, (g i).2⟩, f, ?_⟩
  rw [← hfg]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Algebra.smul_def, mul_comm]

end derivation_extension_lattice_reduction

public theorem height_one_spectrum_extension_public : height_one_spectrum_extension_property := by
  intro L K _ _ _ _ w N hN hK
  classical
  obtain ⟨π, hπ⟩ := w.valuation_exists_uniformizer L
  have pi_ne_zero_2 : π ≠ 0 := by
    rintro rfl; rw [map_zero] at hπ; exact WithZero.exp_ne_zero hπ.symm
  have h_level_bound_2 : w.valuation L π < 1 := by
    rw [hπ, ← WithZero.exp_zero, WithZero.exp_lt_exp]; norm_num
  have h_extra_29 : ∀ c : L, w.valuation L c < 1 → w.valuation L c ≤ w.valuation L π := by
    intro c hc
    by_cases h0 : w.valuation L c = 0
    · rw [h0]; exact zero_le'
    · rw [← WithZero.exp_log h0, ← WithZero.exp_zero, WithZero.exp_lt_exp] at hc
      rw [hπ, ← WithZero.exp_log h0, WithZero.exp_le_exp]
      omega
  let Ω := AlgebraicClosure K
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap L Ω π) hN
  have h_all_integral : IsIntegral L α :=
    ⟨X ^ N - C π, monic_X_pow_sub_C _ hN.ne', by simp [eval₂_sub, eval₂_X_pow, eval₂_C, hα]⟩
  let E := IntermediateField.adjoin L {α}
  haveI : FiniteDimensional L E := IntermediateField.adjoin.finiteDimensional h_all_integral
  haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap L E).injective
  haveI : FiniteDimensional ℚ E := Module.Finite.trans L E
  haveI : NumberField E := ⟨⟩
  let h_potential := IntermediateField.adjoin E (Set.range (algebraMap K Ω))
  let φ : K →+* h_potential := (algebraMap K Ω).codRestrict h_potential (fun y => IntermediateField.subset_adjoin _ _ ⟨y, rfl⟩)
  have hsum : ∀ x : h_potential, ∃ (n : ℕ) (e : Fin n → E) (y : Fin n → K),
      x = ∑ i, algebraMap E h_potential (e i) * φ (y i) := by
    intro x
    obtain ⟨n, e, y, h⟩ := adjoin_decomposition_valuation_specialization_derivations E x.2
    refine ⟨n, e, y, Subtype.ext ?_⟩
    rw [h]
    push_cast
    rfl
  have hcomp : commuting_square_compatible (algebraMap L E) (algebraMap L K) (algebraMap E h_potential) φ := by
    refine ⟨?_, ?_, ?_⟩
    · ext l
      show algebraMap K Ω (algebraMap L K l) = ((algebraMap L E l : E) : Ω)
      rw [← IsScalarTower.algebraMap_apply]
      rfl
    · rw [toAlgebra_algebraMap, toAlgebra_algebraMap]
      intro n x hx
      exact LinearIndependent.of_comp h_potential.val.toLinearMap
        ((linear_disjoint_under_range_condition hK E).linearIndependent_right' hx)
    · rw [eq_top_iff]
      intro x _
      obtain ⟨n, e, y, rfl⟩ := hsum x
      exact sum_mem fun i _ => mul_mem (Subfield.subset_closure (Or.inl ⟨_, rfl⟩))
        (Subfield.subset_closure (Or.inr ⟨_, rfl⟩))
  letI : Algebra K h_potential := φ.toAlgebra
  haveI : w.asIdeal.IsMaximal := w.isMaximal
  obtain ⟨Q, h_q_maximal_2, max_ideal_lies_over⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 E) w.asIdeal
  have h_log_height_nonneg_2 : Q ≠ ⊥ := by
    rintro rfl
    apply w.ne_bot
    rw [max_ideal_lies_over.over]
    exact Ideal.comap_bot_of_injective _ (FaithfulSMul.algebraMap_injective (𝓞 L) (𝓞 E))
  let w' : HeightOneSpectrum (𝓞 E) := ⟨Q, h_q_maximal_2.isPrime, h_log_height_nonneg_2⟩
  haveI : w'.asIdeal.LiesOver w.asIdeal := max_ideal_lies_over
  have h_covering_5 : compatible_valuations w w' := fun c => by
    rw [← HeightOneSpectrum.valuation_liesOver E w w' c]
    exact pow_lt_one_iff
      (Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver w'.asIdeal w.ne_bot)
  let t : E := ⟨α, IntermediateField.mem_adjoin_simple_self L α⟩
  have ht : t ^ N = algebraMap L E π := Subtype.ext (by rw [SubmonoidClass.coe_pow]; exact hα)
  set t' : h_potential := algebraMap E h_potential t with ht'
  have complex_sign_to_zmod2 : ∀ p : L[X], ((aeval t' (p.map (algebraMap L K)) : h_potential) : Ω) = aeval α p := by
    intro p
    rw [aeval_def, aeval_def]
    have h1 := Polynomial.hom_eval₂ (p.map (algebraMap L K)) (algebraMap K h_potential) (h_potential.val : h_potential →+* Ω) t'
    have h2 : (h_potential.val : h_potential →+* Ω).comp (algebraMap K h_potential) = algebraMap K Ω := RingHom.ext fun _ => rfl
    rw [h2] at h1
    refine h1.trans ?_
    rw [eval₂_map, ← IsScalarTower.algebraMap_eq L K Ω]
    rfl
  have hgen : IntermediateField.adjoin K {t'} = ⊤ := by
    rw [eq_top_iff]
    intro x _
    obtain ⟨n, e, y, rfl⟩ := hsum x
    refine sum_mem fun i _ => mul_mem ?_ (IntermediateField.algebraMap_mem _ (y i))
    obtain ⟨r, s, hrs⟩ := (IntermediateField.mem_adjoin_simple_iff L (e i : Ω)).1 (e i).2
    have hmem : ∀ p : L[X], aeval t' (p.map (algebraMap L K)) ∈ IntermediateField.adjoin K {t'} :=
      fun p => IntermediateField.algebra_adjoin_le_adjoin K _ (Polynomial.aeval_mem_adjoin_singleton K t')
    by_cases hs : aeval α s = 0
    · have he : algebraMap E h_potential (e i) = 0 := by
        apply Subtype.ext
        show ((e i : E) : Ω) = 0
        rw [hrs, hs, div_zero]
      rw [he]
      exact zero_mem _
    · have hB : aeval t' (s.map (algebraMap L K)) ≠ 0 := fun h => hs (by rw [← complex_sign_to_zmod2, h]; rfl)
      have he : algebraMap E h_potential (e i) = aeval t' (r.map (algebraMap L K)) / aeval t' (s.map (algebraMap L K)) := by
        rw [eq_div_iff hB]
        apply Subtype.ext
        rw [MulMemClass.coe_mul, complex_sign_to_zmod2, complex_sign_to_zmod2]
        show ((e i : E) : Ω) * aeval α s = aeval α r
        rw [hrs, div_mul_cancel₀ _ hs]
      rw [he]
      exact div_mem (hmem r) (hmem s)
  exact ⟨E, h_potential, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, w', π, t,
    hcomp, h_covering_5, pi_ne_zero_2, h_level_bound_2, h_extra_29, ht, hgen⟩

end bounded_height_framework_2.gaussian_theta_transformations.smooth_frame_approximation_height_bounds.valuation_subring_main_results
