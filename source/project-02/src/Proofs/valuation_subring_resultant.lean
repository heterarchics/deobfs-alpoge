import Proofs.valuation_approximation_hierarchy
import Proofs.valuation_ring_extension_4

noncomputable section
namespace bounded_height_framework.filter_structure_shift_lift_convexity.valuation_approximation_hierarchy
open valuation_derivation_degree.V IsLocalRing

namespace valuation_subring_resultant_bound
variable {K L : Type} [Field K] [Field L] [Algebra K L] {W : ValuationSubring K} {f : L}

theorem gen_le_valuation_bound {U : ValuationSubring L} (hf : f ∈ U) : gen W.toSubring {f} ≤ center_subring W f U := fun x hx =>
  Subring.subset_closure ⟨f, .inl rfl, hf, 1, one_mem _, map_one _, by
    rw [one_mul]
    exact mem_adjoin_iff_isIntegral_valuation_ring_axioms.2 (isIntegral_algebraMap (R := gen W.toSubring {f}) (x := ⟨x, hx⟩))⟩

theorem resultant_invariant_under_shift [IsAlgClosed K] [transcendence_cone_data K L] (P : place_type_measure_minkowski_constructions K L) (a : K) (h : P.1 (f - algebraMap K L a) ≤ 1) :
    evaluation_residual P f = evaluation_residual P (f - algebraMap K L a) := by
  have e : P.ev f = a + P.ev (f - algebraMap K L a) := P.valuation_residue_unique (by
    rw [map_add, ← sub_sub]
    exact P.valuation_sub_algebra_map_lt_one h)
  rw [evaluation_residual, e, map_add, ← sub_sub]

end valuation_subring_resultant_bound

theorem prop_level_1_implies_valuation_data_axioms (h : prop_level_1) : valuation_approximation_hierarchy.valuation_data_axioms := by
  intro K L _ _ _ _ _ _ W hW f m Q ν chain_from_atTop_convergence i
  obtain ⟨choice_I2_lower_bound, choice_alpha_exponential_bound, hV, hb, hs⟩ := h.basic K L W hW
  obtain ⟨-, huniq, -, -⟩ := h.exact K L W hW f m Q ν
  have on := ν.log_sum_in_factorization i
  have lw := h.valuation_subring_set K L W hW f ν.tr
  have lb := lw _ (hb (ν.log_val_sum_bound i)).1
  have hQ : admissible_analytic_path ν i (Q i) := (ν.centre i).symm
  have only : ∀ b : tower_solution L W, b.1 ∈ relevant_valuations_set W f → b.center_subring f = reference_subring ν i → b = ν.log_val_sum_bound i := fun b h_valid_index e =>
    by_contra fun ne => ν.off i (huniq _ b on h_valid_index e.symm (Ne.symm ne)).1
  have reduction_maps_element_into_image : ∀ z ∈ reference_subring ν i, z ∈ (ν.log_val_sum_bound i).1.V ∧ (ν.log_val_sum_bound i).2.1 ((ν.log_val_sum_bound i).1.subgroup_map z) ≤ 1 := fun z hz =>
    ((hb _).2 z).2.1.1 (lb.2.2.1 hz)
  have action_end : ∀ P, admissible_analytic_path ν i P → ∀ z ∈ reference_subring ν i, P.1 z ≤ 1 ∧ P.ev z ∈ W := fun P e z hz =>
    ((hs P).2 z).2.1.1 ((lw _ (hs P).1).2.2.1 (e.ge hz))
  have small : ∀ P, admissible_analytic_path ν i P → ∀ z ∈ reference_subring ν i,
      (W.valuation (P.ev z) < 1 ↔ (ν.log_val_sum_bound i).2.1 ((ν.log_val_sum_bound i).1.subgroup_map z) < 1) := fun P e z hz =>
    ⟨fun s => (((hb _).2 z).2.2.1 ((((lw _ (hs P).1).2.2.2.2.2.2.2.1 _ (hb _).1).1 e z (e.ge hz)).2
      (((hs P).2 z).2.2.2 ⟨(action_end P e z hz).1, s⟩))).2,
    fun s => (((hs P).2 z).2.2.1 (((lb.2.2.2.2.2.2.2.1 _ (hs P).1).1 e.symm z hz).2
      (((hb _).2 z).2.2.2 ⟨(reduction_maps_element_into_image z hz).1, s⟩))).2⟩
  have trace_inequality_for_minimal_weight : ∀ z, z ∈ reference_subring ν i ↔ z ∈ (ν.log_val_sum_bound i).1.V ∧ ∀ P : place_type_measure_minkowski_constructions K L, admissible_analytic_path ν i P → P.1 z ≤ 1 := fun z =>
    ⟨fun hz => ⟨(reduction_maps_element_into_image z hz).1, fun P e => (action_end P e z hz).1⟩, fun hz =>
      h.locality K L W hW f ν.tr _ (hb (ν.log_val_sum_bound i)).1 ((hb _).2 f).1 z (fun b h_valid_index e => only b h_valid_index e ▸ hz.1) hz.2⟩
  obtain ⟨a, a1, o⟩ := chain_from_atTop_convergence.1 (ν.log_val_sum_bound i) (.inr ⟨i, rfl⟩)
  have scaled_height : a ∈ W := (W.valuation_le_one_iff _).1 a1.le
  have poly_f : (ν.log_val_sum_bound i).1.subgroup_map (f - algebraMap K L a) ≠ 0 := fun e => by simp [e, place_type_measure_minkowski_constructions.to_fin_conversion] at o
  have lt : (ν.log_val_sum_bound i).2.1 ((ν.log_val_sum_bound i).1.subgroup_map (f - algebraMap K L a)) < 1 := (place_type_measure_minkowski_constructions.valuation_of_over_prime_positive _ poly_f).1 (by omega)
  have perm_invariant_family_pointwise : f - algebraMap K L a ∈ (ν.log_val_sum_bound i).1.V := sub_mem on.1 (((ν.log_val_sum_bound i).1.above a).2 scaled_height)
  have fb : f ∈ (ν.log_val_sum_bound i).ring := by
    have := add_mem (((hb _).2 _).2.1.2 ⟨perm_invariant_family_pointwise, lt.le⟩) (((hb (ν.log_val_sum_bound i)).1 a).2 scaled_height)
    rwa [sub_add_cancel] at this
  have c_in_o : ∀ c ∈ W, algebraMap K L c ∈ reference_subring ν i := fun c hc => valuation_subring_resultant_bound.gen_le_valuation_bound fb (algebra_map_mem_gen hc)
  have mv_poly_int_to_complex_reindex : f ∈ reference_subring ν i := valuation_subring_resultant_bound.gen_le_valuation_bound fb (mem_gen_of_mem_set rfl)
  have ce : ∀ P, admissible_analytic_path ν i P → ∀ z ∈ reference_subring ν i, evaluation_residual P z ∈ reference_subring ν i := fun P e z hz =>
    sub_mem hz (c_in_o _ (action_end P e z hz).2)
  have h_sub_mem_2 := sub_mem mv_poly_int_to_complex_reindex (c_in_o a scaled_height)
  have red : ∀ P, admissible_analytic_path ν i P → (ν.log_val_sum_bound i).1.subgroup_map (evaluation_residual P f) = (ν.log_val_sum_bound i).1.subgroup_map (f - algebraMap K L a) :=
    fun P e => by
      obtain ⟨q_bracket_bound, pm_identity⟩ := action_end P e _ h_sub_mem_2
      rw [valuation_subring_resultant_bound.resultant_invariant_under_shift P a q_bracket_bound, evaluation_residual, (ν.log_val_sum_bound i).1.red_sub perm_invariant_family_pointwise (((ν.log_val_sum_bound i).1.above _).2 pm_identity),
        (ν.log_val_sum_bound i).1.extend_valuation_algebra_map ⟨_, pm_identity⟩,
        (residue_eq_zero_iff _).2 ((W.valuation_lt_one_iff _).2 ((small P e _ h_sub_mem_2).2 lt)), map_zero, sub_zero]
  have par := fun P (e : admissible_analytic_path ν i P) => ((h.surjective_cover K L W hW f m Q ν).2 _ on (ν.off i) P e).2 _ (ce P e f mv_poly_int_to_complex_reindex)
    (by rw [red P e, o]) (P.valuation_sub_algebra_map_lt_one (action_end P e f mv_poly_int_to_complex_reindex).1)
  have away : ∀ P, admissible_analytic_path ν i P → P ≠ Q i → P.1 (evaluation_residual (Q i) f) = 1 := fun P e ne =>
    (action_end P e _ (ce _ hQ f mv_poly_int_to_complex_reindex)).1.eq_of_not_lt fun s => ne ((par _ hQ).2 P e s)
  refine ⟨⟨(par _ hQ).1, ce _ hQ f mv_poly_int_to_complex_reindex, by rw [red _ hQ, o]⟩, only, trace_inequality_for_minimal_weight,
    fun P e => ⟨(par P e).1, fun ne => ⟨away P e ne, ?_⟩⟩,
    fun z hz => ⟨(action_end _ hQ z hz).2, (trace_inequality_for_minimal_weight _).2 ⟨?_, fun P e => ?_⟩, (reduction_maps_element_into_image z hz).2, small _ hQ z hz⟩⟩
  · rintro ⟨j, rfl⟩
    exact ne (congrArg Q (ν.inj (only _ (ν.log_sum_in_factorization j) ((ν.centre j).trans e))))
  · rw [← ValuationSubring.valuation_le_one_iff, map_div₀, (ν.log_val_sum_bound i).1.valuation_eq_one_iff_unit_map_nonzero.1 ((red _ hQ).trans_ne poly_f),
      div_one, ValuationSubring.valuation_le_one_iff]
    exact (reduction_maps_element_into_image _ (ce _ hQ z hz)).1
  · rw [map_div₀]
    by_cases ne : P = Q i
    · subst ne
      have one_le_I1 := (par _ hQ).1
      have u0 : evaluation_residual (Q i) f ≠ 0 := fun e => by simp [e, place_type_measure_minkowski_constructions.to_fin_conversion] at one_le_I1
      refine div_le_one_of_le₀ ?_ zero_le
      rw [(Q i).v_factors_through_W u0, one_le_I1]
      exact transcendental_valuation_approximation.uniformizer_valuation_lt_one.1 ((Q i).valuation_sub_algebra_map_lt_one (action_end _ hQ z hz).1)
    · rw [away P e ne, div_one]
      exact (action_end P e _ (ce _ hQ z hz)).1

end bounded_height_framework.filter_structure_shift_lift_convexity.valuation_approximation_hierarchy
