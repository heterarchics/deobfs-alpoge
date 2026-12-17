module

public import Proofs.integral_covering_existence
public import Proofs.derivation_jacobian_etale

@[expose] public section

noncomputable section

namespace bounded_height_framework.V.extended_scheme_height_properties

open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding tale_chart_data

variable {K : Type} [Field K]

section section_x

variable {k : Type} [Field k] [Algebra k K] {B : Subalgebra k K} {q : PrimeSpectrum B}

private theorem mem_integral_closure_of_mem_B {w : K} (hw : w ∈ B) : w ∈ subalgebra_localization_denominators B q :=
  ⟨1, fun h => q.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h), by simpa using hw⟩

private theorem inverse_of_nonzero_in_integral_closure {t : B} (ht : t ∉ q.asIdeal) : (t : K)⁻¹ ∈ subalgebra_localization_denominators B q := by
  have height_of_finite_family_nonneg : (t : K) ≠ 0 := fun h => ht (by
    have : t = 0 := Subtype.ext h
    rw [this]; exact q.asIdeal.zero_mem)
  exact ⟨t, ht, by rw [mul_inv_cancel₀ height_of_finite_family_nonneg]; exact B.one_mem⟩

private theorem integral_closure_mul_closed_kahler_differential_scheme_theory {a b : K} (ha : a ∈ subalgebra_localization_denominators B q) (hb : b ∈ subalgebra_localization_denominators B q) :
    a * b ∈ subalgebra_localization_denominators B q := by
  obtain ⟨s, hs, hsa⟩ := ha
  obtain ⟨t, ht, product_valuation_bound_relation_valuation_construction⟩ := hb
  refine ⟨s * t, q.isPrime.mul_notMem hs ht, ?_⟩
  have := B.mul_mem hsa product_valuation_bound_relation_valuation_construction
  simpa [mul_mul_mul_comm] using this

private theorem integral_closure_add_closed {a b : K} (ha : a ∈ subalgebra_localization_denominators B q) (hb : b ∈ subalgebra_localization_denominators B q) :
    a + b ∈ subalgebra_localization_denominators B q := by
  obtain ⟨s, hs, hsa⟩ := ha
  obtain ⟨t, ht, product_valuation_bound_relation_valuation_construction⟩ := hb
  refine ⟨s * t, q.isPrime.mul_notMem hs ht, ?_⟩
  have := B.add_mem (B.mul_mem t.2 hsa) (B.mul_mem s.2 product_valuation_bound_relation_valuation_construction)
  convert this using 1
  push_cast
  ring

private theorem neg_mem_localization {a : K} (ha : a ∈ subalgebra_localization_denominators B q) : -a ∈ subalgebra_localization_denominators B q := by
  obtain ⟨s, hs, hsa⟩ := ha
  exact ⟨s, hs, by simpa using B.neg_mem hsa⟩

end section_x

private def subalgebra_fraction_subfield {k : Type} [Field k] [Algebra k K] (B : Subalgebra k K) :
    Subfield K where
  carrier := {w | ∃ a s : K, a ∈ B ∧ s ∈ B ∧ s ≠ 0 ∧ w = a / s}
  mul_mem' := by
    rintro _ _ ⟨a, s, ha, hs, hs0, rfl⟩ ⟨b, t, hb, ht, height_of_finite_family_nonneg, rfl⟩
    exact ⟨a * b, s * t, B.mul_mem ha hb, B.mul_mem hs ht, mul_ne_zero hs0 height_of_finite_family_nonneg,
      div_mul_div_comm a s b t⟩
  one_mem' := ⟨1, 1, B.one_mem, B.one_mem, one_ne_zero, by simp⟩
  add_mem' := by
    rintro _ _ ⟨a, s, ha, hs, hs0, rfl⟩ ⟨b, t, hb, ht, height_of_finite_family_nonneg, rfl⟩
    exact ⟨a * t + s * b, s * t, B.add_mem (B.mul_mem ha ht) (B.mul_mem hs hb),
      B.mul_mem hs ht, mul_ne_zero hs0 height_of_finite_family_nonneg, div_add_div a b hs0 height_of_finite_family_nonneg⟩
  zero_mem' := ⟨0, 1, B.zero_mem, B.one_mem, one_ne_zero, by simp⟩
  neg_mem' := by
    rintro _ ⟨a, s, ha, hs, hs0, rfl⟩
    exact ⟨-a, s, B.neg_mem ha, hs, hs0, (neg_div s a).symm⟩
  inv_mem' := by
    rintro _ ⟨a, s, ha, hs, hs0, rfl⟩
    by_cases ha0 : a = 0
    · exact ⟨0, 1, B.zero_mem, B.one_mem, one_ne_zero, by simp [ha0]⟩
    · exact ⟨s, a, hs, ha, ha0, inv_div a s⟩

variable [CharZero K] {n : ℕ} {y : Fin 0 → K}


section Differentials

variable {k : Type} [Field k] [Algebra k K]

private theorem kaehler_differential_span_adjoin (A : tale_chart_data y n) {w : K}
    (hw : w ∈ Algebra.adjoin k (Set.range A.x)) :
    ∃ c : Fin n → K, (∀ i, c i ∈ Algebra.adjoin k (Set.range A.x)) ∧
      KaehlerDifferential.D k K w = ∑ i, c i • KaehlerDifferential.D k K (A.x (.inl i)) := by
  classical
  set B := Algebra.adjoin k (Set.range A.x)
  induction hw using Algebra.adjoin_induction with
  | mem w hw =>
    obtain ⟨m, rfl⟩ := hw
    rcases m with l | j
    · refine ⟨Pi.single l 1, fun i => ?_, ?_⟩
      · by_cases h : i = l
        · subst h; simp
        · simp [h]
      · simp [Pi.single_apply]
    · refine ⟨fun l => aeval (Sum.elim y A.x) (inverse_jacobian_coefficient A j l), fun l => ?_,
        derivation_via_inverse_jacobian _ A j⟩
      refine aeval_in_subring_derivation_jacobian_etale (B := B.toSubring) _ (fun m => ?_) _
      rcases m with i | m
      · exact i.elim0
      · exact Algebra.subset_adjoin ⟨m, rfl⟩
  | algebraMap r => exact ⟨0, fun _ => B.zero_mem, by simp⟩
  | add a b _ _ ha hb =>
    obtain ⟨c, hc, hca⟩ := ha
    obtain ⟨d, hd, hdb⟩ := hb
    exact ⟨c + d, fun i => B.add_mem (hc i) (hd i), by
      simp [hca, hdb, add_smul, Finset.sum_add_distrib]⟩
  | mul a b ha' hb' ha hb =>
    obtain ⟨c, hc, hca⟩ := ha
    obtain ⟨d, hd, hdb⟩ := hb
    refine ⟨fun i => a * d i + b * c i, fun i => B.add_mem (B.mul_mem ha' (hd i))
      (B.mul_mem hb' (hc i)), ?_⟩
    rw [Derivation.leibniz, hca, hdb]
    simp [add_smul, mul_smul, Finset.sum_add_distrib, Finset.smul_sum]

private theorem kaehler_differential_span_localization (A : tale_chart_data y n)
    (q : PrimeSpectrum (Algebra.adjoin k (Set.range A.x))) {w : K}
    (hw : w ∈ subalgebra_localization_denominators (Algebra.adjoin k (Set.range A.x)) q) :
    ∃ c : Fin n → K, (∀ i, c i ∈ subalgebra_localization_denominators (Algebra.adjoin k (Set.range A.x)) q) ∧
      KaehlerDifferential.D k K w = ∑ i, c i • KaehlerDifferential.D k K (A.x (.inl i)) := by
  obtain ⟨t, ht, h_const_apply⟩ := hw
  have height_of_finite_family_nonneg : (t : K) ≠ 0 := fun h => ht (by
    have : t = 0 := Subtype.ext h
    rw [this]; exact q.asIdeal.zero_mem)
  obtain ⟨c, hc, hca⟩ := kaehler_differential_span_adjoin A h_const_apply
  obtain ⟨d, hd, hdt⟩ := kaehler_differential_span_adjoin A t.2
  refine ⟨fun i => (t : K)⁻¹ * (c i - w * d i), fun i => integral_closure_mul_closed_kahler_differential_scheme_theory (inverse_of_nonzero_in_integral_closure ht)
    (by
      rw [sub_eq_add_neg]
      exact integral_closure_add_closed (mem_integral_closure_of_mem_B (hc i))
        (neg_mem_localization (integral_closure_mul_closed_kahler_differential_scheme_theory ⟨t, ht, h_const_apply⟩ (mem_integral_closure_of_mem_B (hd i))))), ?_⟩
  · have h := Derivation.leibniz (KaehlerDifferential.D k K) (t : K) w
    rw [hca, hdt] at h
    have key : KaehlerDifferential.D k K w = (t : K)⁻¹ • ((t : K) • KaehlerDifferential.D k K w) :=
      by rw [smul_smul, inv_mul_cancel₀ height_of_finite_family_nonneg, one_smul]
    rw [key, eq_sub_of_add_eq h.symm]
    simp only [sub_eq_add_neg, mul_add, add_smul, Finset.sum_add_distrib, smul_add,
      Finset.smul_sum, mul_smul, mul_neg, neg_smul, Finset.sum_neg_distrib, smul_neg]

end Differentials

theorem kaehler_differential_generation_kahler_differential_scheme_theory_3 : kaehler_differential_generation_kahler_differential_scheme_theory_2 := by
  classical
  intro k K _ _ _ _ _ n y A pred_trace
  have hloc : ∀ q, ∀ w ∈ subalgebra_localization_denominators (Algebra.adjoin k (Set.range A.x)) q, ∃ c : Fin n → K,
      (∀ i, c i ∈ subalgebra_localization_denominators (Algebra.adjoin k (Set.range A.x)) q) ∧
        KaehlerDifferential.D k K w = ∑ i, c i • KaehlerDifferential.D k K (A.x (.inl i)) :=
    fun q w hw => kaehler_differential_span_localization A q hw
  refine ⟨⟨?_, fun w => ?_, fun q => localization_at_prime_is_regular_derivation_jacobian_etale k A pred_trace q, fun q =>
    ⟨fun l => A.x (.inl l), fun l => mem_integral_closure_of_mem_B (Algebra.subset_adjoin ⟨_, rfl⟩),
      hloc q⟩⟩, hloc⟩
  · exact ⟨Finset.univ.image A.x, by simp⟩
  · refine subfield_generated_by_top A.top (subalgebra_fraction_subfield (Algebra.adjoin k (Set.range A.x))) ?_ w
    rintro (i | m)
    · exact i.elim0
    · exact ⟨A.x m, 1, Algebra.subset_adjoin ⟨m, rfl⟩, one_mem _, one_ne_zero, (div_one _).symm⟩

end bounded_height_framework.V.extended_scheme_height_properties
