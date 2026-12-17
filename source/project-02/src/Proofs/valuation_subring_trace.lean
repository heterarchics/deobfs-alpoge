import Proofs.aeval_coefficient_evaluation
import Mathlib.RingTheory.Polynomial.IsIntegral

noncomputable section
namespace bounded_height_framework.filter_structure_shift_lift_convexity.discriminant_resultant_valuation_subring
open valuation_derivation_degree.V Polynomial Module IntermediateField
open scoped Polynomial.Bivariate

variable {K L : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field L] [Algebra K L] [transcendence_cone_data K L]

omit [IsAlgClosed K] [CharZero K] [transcendence_cone_data K L] in
theorem top_valuation_subring_to_subring_is_top : (⊤ : ValuationSubring K).toSubring = ⊤ := by
  ext x
  simp

theorem trace_in_gen_valuation_subring (h : has_property_valuation_ring_axioms_5) (W : ValuationSubring K) (hW : ∀ q : ℚ, (q : K) ∈ W) {f : L}
    (hf : Transcendental K f) {y : L} (hy : y ∈ integral_closure_gen_valuation_ring_axioms W.toSubring f) :
    ((Algebra.trace K⟮f⟯ L y : K⟮f⟯) : L) ∈ gen W.toSubring {f} := by
  have hc := h.closure K L W hW f hf
  obtain ⟨p, hp, hpW⟩ := hc.2.2.2.2.2.1 y hy
  have hp' : ((Algebra.trace K⟮f⟯ L y : K⟮f⟯) : L) = aeval f p := hp
  rw [hp']
  exact aeval_in_span (Set.mem_singleton f) hpW

theorem trace_in_gen_top_subring (h : has_property_valuation_ring_axioms_5) {f : L} (hf : Transcendental K f) {y : L}
    (hy : y ∈ integral_closure_gen_valuation_ring_axioms (⊤ : Subring K) f) :
    ((Algebra.trace K⟮f⟯ L y : K⟮f⟯) : L) ∈ gen (⊤ : Subring K) {f} := by
  rw [← top_valuation_subring_to_subring_is_top] at hy ⊢
  exact trace_in_gen_valuation_subring h ⊤ (fun _ => trivial) hf hy

theorem integral_element_poly_coefficients_in_W (h : has_property_valuation_ring_axioms_5) (W : ValuationSubring K) (hW : ∀ q : ℚ, (q : K) ∈ W) {f : L}
    (hf : Transcendental K f) (c : K⟮f⟯) (hc : (c : L) ∈ integral_closure_gen_valuation_ring_axioms W.toSubring f) :
    ∃ p : K[X], (∀ j, p.coeff j ∈ W) ∧ aeval f p = (c : L) := by
  have := finite_dimensional_adjoin_transcendental_valuation_derivation_degree hf
  obtain ⟨p, hp, hpW⟩ := (h.closure K L W hW f hf).2.2.2.2.2.1 _ hc
  have hp' : ((Algebra.trace K⟮f⟯ L (algebraMap K⟮f⟯ L c) : K⟮f⟯) : L) = aeval f p := hp
  rw [Algebra.trace_algebraMap] at hp'
  have hn : (finrank K⟮f⟯ L : K) ≠ 0 := Nat.cast_ne_zero.2 finrank_pos.ne'
  have hi : (finrank K⟮f⟯ L : K)⁻¹ ∈ W := by simpa using hW ((finrank K⟮f⟯ L : ℚ)⁻¹)
  refine ⟨Polynomial.C (finrank K⟮f⟯ L : K)⁻¹ * p, fun j => ?_, ?_⟩
  · rw [coeff_C_mul]
    exact W.mul_mem _ _ hi (hpW j)
  · have e : ((finrank K⟮f⟯ L • c : K⟮f⟯) : L) = algebraMap K L (finrank K⟮f⟯ L : K) * (c : L) := by
      rw [map_natCast, ← nsmul_eq_mul]
      exact map_nsmul (algebraMap K⟮f⟯ L) _ c
    rw [map_mul, aeval_C, ← hp', e, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hn, map_one, one_mul]

omit [IsAlgClosed K] [CharZero K] in
theorem minpoly_coefficients_in_integral_closure (R : Subring K) {f : L} (hf : Transcendental K f) {z : L} (hz : z ∈ integral_closure_gen_valuation_ring_axioms R f) (i : ℕ) :
    (((minpoly K⟮f⟯ z).coeff i : K⟮f⟯) : L) ∈ integral_closure_gen_valuation_ring_axioms R f := by
  have := finite_dimensional_adjoin_transcendental_valuation_derivation_degree hf
  obtain ⟨p, hp, hpz⟩ := mem_adjoin_iff_isIntegral_valuation_ring_axioms.1 hz
  have hle : gen R {f} ≤ K⟮f⟯.toSubring :=
    gen_le_iff.2 ⟨fun a _ => K⟮f⟯.algebraMap_mem a, fun x hx => by
      rw [Set.mem_singleton_iff.1 hx]; exact mem_adjoin_simple_self K f⟩
  let ι : gen R {f} →+* K⟮f⟯ := (gen R {f}).subtype.codRestrict K⟮f⟯ fun x => hle x.2
  have hι : (algebraMap K⟮f⟯ L).comp ι = algebraMap (gen R {f}) L := RingHom.ext fun _ => rfl
  have h1 : minpoly K⟮f⟯ z ∣ p.map ι := minpoly.dvd _ _ (by rw [aeval_def, eval₂_map, hι]; exact hpz)
  have h2 := Polynomial.map_dvd (algebraMap K⟮f⟯ L) h1
  rw [Polynomial.map_map, hι] at h2
  have h3 := isIntegral_coeff_of_dvd p _ hp
    ((minpoly.monic (Algebra.IsIntegral.isIntegral z)).map (algebraMap K⟮f⟯ L)) h2 i
  rw [coeff_map] at h3
  exact mem_adjoin_iff_isIntegral_valuation_ring_axioms.2 h3

theorem bivariate_poly_factor_of_minpoly (h : has_property_valuation_ring_axioms_5) (W : ValuationSubring K) (hW : ∀ q : ℚ, (q : K) ∈ W) {f : L}
    (hf : Transcendental K f) {z : L} (hz : z ∈ integral_closure_gen_valuation_ring_axioms W.toSubring f) :
    ∃ G : K[X][Y], G.Monic ∧ (∀ i j, (G.coeff i).coeff j ∈ W) ∧
      G.map (aeval f).toRingHom = (minpoly K⟮f⟯ z).map (algebraMap K⟮f⟯ L) := by
  have := finite_dimensional_adjoin_transcendental_valuation_derivation_degree hf
  have key := fun i => integral_element_poly_coefficients_in_W h W hW hf _ (minpoly_coefficients_in_integral_closure W.toSubring hf hz i)
  have hm := (minpoly.monic (Algebra.IsIntegral.isIntegral (R := K⟮f⟯) z)).map (algebraMap K⟮f⟯ L)
  have hl : (minpoly K⟮f⟯ z).map (algebraMap K⟮f⟯ L) ∈ lifts (aeval f : K[X] →ₐ[K] L).toRingHom := by
    rw [lifts_iff_coeff_lifts]
    intro i
    obtain ⟨p, -, hp⟩ := key i
    exact ⟨p, by rw [coeff_map]; exact hp⟩
  obtain ⟨G, hG, -, measurable_g⟩ := lifts_and_degree_eq_and_monic hl hm
  refine ⟨G, measurable_g, fun i j => ?_, hG⟩
  obtain ⟨p, hpW, hp⟩ := key i
  have e : aeval f (G.coeff i) = aeval f p := by
    have := congrArg (fun g => Polynomial.coeff g i) hG
    simp only [coeff_map] at this
    rw [hp]
    exact this
  rw [transcendental_iff_injective.1 hf e]
  exact hpW j

theorem filter_indices_by_bool (h : has_property_valuation_ring_axioms_5) (W : ValuationSubring K) (hW : ∀ q : ℚ, (q : K) ∈ W) {f : L} {m : ℕ}
    {Q : Fin m → place_type_measure_minkowski_constructions K L} (ν : counting_bound_axioms W f Q) (hν : ν.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation) (j : Fin m) :
    (Q j).1 f ≤ 1 ∧ (Q j).ev f ∈ W := by
  have hB := h.basic K L W hW
  obtain ⟨a, ha, ho⟩ := hν.1 (ν.log_val_sum_bound j) (.inr ⟨j, rfl⟩)
  have a_not_mem_w : a ∈ W := (W.valuation_le_one_iff a).1 ha.le
  obtain ⟨hab, hb⟩ := hB.2.2.2.1 (ν.log_val_sum_bound j)
  obtain ⟨h_log_deriv_2, hQ⟩ := hB.2.2.2.2 (Q j)
  have h_f_property : f ∈ (ν.log_val_sum_bound j).1.V := (ν.log_sum_in_factorization j).1
  have h1 : f - algebraMap K L a ∈ (ν.log_val_sum_bound j).ring :=
    (hb _).2.1.2 ⟨sub_mem h_f_property (((ν.log_val_sum_bound j).1.above a).2 a_not_mem_w), (place_type_measure_minkowski_constructions.valuation_le_one_implies_int_val_nonneg _ _).1 (by rw [ho]; norm_num)⟩
  have h2 : f ∈ (ν.log_val_sum_bound j).ring := by simpa using add_mem h1 ((hab a).2 a_not_mem_w)
  have hfc : f ∈ integral_closure_gen_valuation_ring_axioms W.toSubring f :=
    mem_adjoin_iff_isIntegral_valuation_ring_axioms.2 (isIntegral_algebraMap (x := (⟨f, mem_gen_of_mem_set (Set.mem_singleton f)⟩ : gen W.toSubring {f})))
  have h3 : f ∈ (ν.log_val_sum_bound j).center_subring f :=
    Subring.subset_closure ⟨f, by simp, h2, 1, one_mem _, map_one _, by rwa [one_mul]⟩
  rw [ν.centre j] at h3
  exact (hQ f).2.1.1 ((h.valuation_subring_set K L W hW f ν.tr _ h_log_deriv_2).2.2.1 h3)

end bounded_height_framework.filter_structure_shift_lift_convexity.discriminant_resultant_valuation_subring
