import Proofs.transcendental_derivation_data
import Proofs.divisor_module_valuation

noncomputable section
namespace multivariate_polynomial_homogeneous.house_gauss_norm_bounds
open bounded_height_framework bounded_height_framework.height_bound_transcendence
open NumberField Polynomial IntermediateField Module WithZero bounded_height_framework.D

variable {Ω : Type} [Field Ω] [Algebra algebraic_closure_Q_galois_stabilizer_arithmetic Ω]

private theorem valuation_ring_exists_height_bound_transcendence (C : step_function_structure_matrix_step_filtration_foundations Ω) : valuation_derivation_degree.V.transcendental_extension_class_valuation_derivation_degree algebraic_closure_Q_galois_stabilizer_arithmetic Ω := ⟨⟨C.t, C.transcendental, C.finite⟩⟩

private theorem ideal_generated_by_t (C : step_function_structure_matrix_step_filtration_foundations Ω) (b : algebraic_closure_Q_galois_stabilizer_arithmetic) : algebraic_closure_Q_galois_stabilizer_arithmetic⟮C.t - algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω b⟯ = algebraic_closure_Q_galois_stabilizer_arithmetic⟮C.t⟯ := by
  apply le_antisymm <;> rw [adjoin_simple_le_iff]
  · exact sub_mem (mem_adjoin_simple_self algebraic_closure_Q_galois_stabilizer_arithmetic C.t) (IntermediateField.algebraMap_mem _ b)
  · simpa using add_mem (mem_adjoin_simple_self algebraic_closure_Q_galois_stabilizer_arithmetic (C.t - algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω b))
      (IntermediateField.algebraMap_mem algebraic_closure_Q_galois_stabilizer_arithmetic⟮C.t - algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω b⟯ b)

private theorem transcendental_shift_house_gauss_norm_bounds (C : step_function_structure_matrix_step_filtration_foundations Ω) (b : algebraic_closure_Q_galois_stabilizer_arithmetic) :
    Transcendental algebraic_closure_Q_galois_stabilizer_arithmetic (C.t - algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω b) := by
  have := valuation_ring_exists_height_bound_transcendence C
  rw [valuation_derivation_degree.V.transcendental_iff_not_in_range]
  rintro ⟨a, h⟩
  exact (valuation_derivation_degree.V.transcendental_iff_not_in_range.1 C.transcendental) ⟨a + b, by rw [map_add, h, sub_add_cancel]⟩

private theorem valuation_degree_equals_invariant (C : step_function_structure_matrix_step_filtration_foundations Ω) (b : algebraic_closure_Q_galois_stabilizer_arithmetic) :
    (valuation_derivation_degree.V.monomial_weight algebraic_closure_Q_galois_stabilizer_arithmetic (C.t - algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω b))⁺.degree = C.adjoin_finite_rank := by
  have := valuation_ring_exists_height_bound_transcendence C
  rw [valuation_derivation_degree.V.transcendental_positive_degree (transcendental_shift_house_gauss_norm_bounds C b)]
  exact_mod_cast congrArg (fun L : IntermediateField algebraic_closure_Q_galois_stabilizer_arithmetic Ω => finrank L Ω) (ideal_generated_by_t C b)

private theorem over_valuation_gives_multiplicity (C : step_function_structure_matrix_step_filtration_foundations Ω) {v : valuation_derivation_degree.V.place_type_measure_minkowski_constructions algebraic_closure_Q_galois_stabilizer_arithmetic Ω} {b : algebraic_closure_Q_galois_stabilizer_arithmetic} {e : ℕ} (h : C.Over v b e) :
    (valuation_derivation_degree.V.monomial_weight algebraic_closure_Q_galois_stabilizer_arithmetic (C.t - algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω b))⁺ v = e := by
  have := valuation_ring_exists_height_bound_transcendence C
  change (valuation_derivation_degree.V.monomial_weight algebraic_closure_Q_galois_stabilizer_arithmetic (C.t - algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω b) v)⁺ = e
  rw [valuation_derivation_degree.V.valuation_of_element, valuation_derivation_degree.V.valuation_component_from_exp_value h.2, neg_neg, posPart_eq_self.2 (Int.natCast_nonneg e)]

private theorem finset_sum_le_degree_of_nonneg_house_gauss_norm_bounds {X : Type} {D : X →₀ ℤ} (hD : 0 ≤ D) (S : Finset X) :
    ∑ x ∈ S, D x ≤ D.degree := by
  rw [← Finset.sum_filter_ne_zero, Finsupp.degree]
  exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun x hx => Finsupp.mem_support_iff.2 (Finset.mem_filter.1 hx).2)
    fun x _ _ => hD x

theorem valuation_finiteness_statement_house_gauss_norm_bounds : valuation_finiteness_statement_height_bound_transcendence := by
  intro Ω _ _ C
  have := valuation_ring_exists_height_bound_transcendence C
  change (∀ v : valuation_derivation_degree.V.place_type_measure_minkowski_constructions algebraic_closure_Q_galois_stabilizer_arithmetic Ω, v.1 C.t ≤ 1 → ∃ b e, C.Over v b e) ∧
    (∀ (v : valuation_derivation_degree.V.place_type_measure_minkowski_constructions algebraic_closure_Q_galois_stabilizer_arithmetic Ω) b e, C.Over v b e → e ≤ C.adjoin_finite_rank) ∧
    (∀ b, {v : valuation_derivation_degree.V.place_type_measure_minkowski_constructions algebraic_closure_Q_galois_stabilizer_arithmetic Ω | ∃ e, C.Over v b e}.encard ≤ C.adjoin_finite_rank) ∧
    ∀ w : Ω, (∀ v : valuation_derivation_degree.V.place_type_measure_minkowski_constructions algebraic_closure_Q_galois_stabilizer_arithmetic Ω, v.1 C.t ≤ 1 → v.1 w ≤ 1) → IsIntegral (Algebra.adjoin algebraic_closure_Q_galois_stabilizer_arithmetic {C.t}) w
  refine ⟨fun P boolean_component_weight => ?_, fun v b e h => ?_, fun b => ?_, fun w hw => ?_⟩
  · have hb := P.valuation_sub_algebra_map_lt_one (f := C.t) boolean_component_weight
    have h0 : C.t - algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω (P.ev C.t) ≠ 0 := fun e =>
      transcendental_shift_house_gauss_norm_bounds C (P.ev C.t) (e ▸ isAlgebraic_zero)
    have hpos := (P.int_valuation_of_residue_char_positive h0).2 hb
    refine ⟨P.ev C.t, (P.to_fin_conversion (C.t - algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω (P.ev C.t))).toNat, by omega, ?_⟩
    rw [P.v_as_polynomial_in_V h0, Int.toNat_of_nonneg hpos.le]
  · have hle := finset_sum_le_degree_of_nonneg_house_gauss_norm_bounds (posPart_nonneg (valuation_derivation_degree.V.monomial_weight algebraic_closure_Q_galois_stabilizer_arithmetic (C.t - algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω b))) {v}
    rw [Finset.sum_singleton, over_valuation_gives_multiplicity C h, valuation_degree_equals_invariant] at hle
    exact_mod_cast hle
  · set D := (valuation_derivation_degree.V.monomial_weight algebraic_closure_Q_galois_stabilizer_arithmetic (C.t - algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω b))⁺ with hD
    have hsub : {v : valuation_derivation_degree.V.place_type_measure_minkowski_constructions algebraic_closure_Q_galois_stabilizer_arithmetic Ω | ∃ e, C.Over v b e} ⊆ (D.support : Set (valuation_derivation_degree.V.place_type_measure_minkowski_constructions algebraic_closure_Q_galois_stabilizer_arithmetic Ω)) := by
      rintro v ⟨e, h⟩
      rw [Finset.mem_coe, Finsupp.mem_support_iff, hD, over_valuation_gives_multiplicity C h]
      exact_mod_cast h.1.ne'
    have hfin := D.support.finite_toSet.subset hsub
    rw [hfin.encard_eq_coe_toFinset_card]
    have hle := finset_sum_le_degree_of_nonneg_house_gauss_norm_bounds (posPart_nonneg (valuation_derivation_degree.V.monomial_weight algebraic_closure_Q_galois_stabilizer_arithmetic (C.t - algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω b))) hfin.toFinset
    rw [valuation_degree_equals_invariant] at hle
    have hcard : (hfin.toFinset.card : ℤ) ≤ ∑ v ∈ hfin.toFinset, D v := by
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
      refine Finset.sum_le_sum fun v boolean_component_weight => ?_
      obtain ⟨e, h⟩ := hfin.mem_toFinset.1 boolean_component_weight
      rw [hD, over_valuation_gives_multiplicity C h]
      exact_mod_cast h.1
    exact_mod_cast hcard.trans hle
  · exact valuation_derivation_degree.V.integral_criterion_via_places _ (fun P hP =>
        hw P (hP _ (Algebra.self_mem_adjoin_singleton algebraic_closure_Q_galois_stabilizer_arithmetic C.t)))
      ⟨C.t, Algebra.self_mem_adjoin_singleton algebraic_closure_Q_galois_stabilizer_arithmetic C.t, C.transcendental⟩

end multivariate_polynomial_homogeneous.house_gauss_norm_bounds
