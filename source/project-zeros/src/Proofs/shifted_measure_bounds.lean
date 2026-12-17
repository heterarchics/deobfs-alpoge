module
public import Proofs.unit_sub_shift_inequality
import Proofs.shift_monotone_convexity
import Proofs.measurable_weight_convexity
import Proofs.submodule_relation_lattice

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal

noncomputable section

namespace spectral_character_approximation.matroid_extension.measure_shift_properties

open entropy_decomposition_determinant spectral_character_approximation.matroid_extension

variable {T : ring_like_structure_on_relation} {ι : Type} [Fintype ι]

namespace shifted_measure_bounds

theorem unit_in_cone : T.o ∈ T.C Unit := by
  have h := T.pointwise_bound Unit (T.o_in_C_unit Unit)
  rwa [entropy_decomposition_determinant.ring_like_structure_on_relation.sub_pow_unit_eq_id] at h

theorem shifted_measure_upper_bound {Λ : T.Sub Unit} (hΛ : Λ ∈ T.C Unit) {E : ℝ} (hb : T.main_estimates_and_descent Λ E) (a : ℝ) :
    T.power_2 (a + E) (T.o.pow ι) ≤ T.power_2 a (Λ.pow ι) := by
  have h_pow_in_circ : T.o.pow ι ∈ T.C ι := T.pointwise_bound ι (T.o_in_C_unit ι)
  have h_log_height_5 : Λ.pow ι ∈ T.C ι := entropy_decomposition_determinant.ring_like_structure_on_relation.pow_mem_closed hΛ
  rw [entropy_decomposition_determinant.ring_like_structure_on_relation.add_apply_2 a E h_pow_in_circ]
  refine (entropy_decomposition_determinant.ring_like_structure_on_relation.strict_mono_iff a (T.power_in_span_2 E _ h_pow_in_circ) h_log_height_5).mpr ?_
  rw [entropy_decomposition_determinant.ring_like_structure_on_relation.translate_pow_commutes E unit_in_cone]
  exact entropy_decomposition_determinant.matroid_structure_entropy_decomposition_determinant_4.Sub.sub_pow_mono hb.1

theorem shifted_measure_lower_bound {Λ : T.Sub Unit} (hΛ : Λ ∈ T.C Unit) {E : ℝ} (hb : T.main_estimates_and_descent Λ E) (a : ℝ) :
    T.power_2 a (Λ.pow ι) ≤ T.power_2 (a + -E) (T.o.pow ι) := by
  have h_pow_in_circ : T.o.pow ι ∈ T.C ι := T.pointwise_bound ι (T.o_in_C_unit ι)
  have h_log_height_5 : Λ.pow ι ∈ T.C ι := entropy_decomposition_determinant.ring_like_structure_on_relation.pow_mem_closed hΛ
  rw [entropy_decomposition_determinant.ring_like_structure_on_relation.add_apply_2 a (-E) h_pow_in_circ]
  refine (entropy_decomposition_determinant.ring_like_structure_on_relation.strict_mono_iff a h_log_height_5 (T.power_in_span_2 (-E) _ h_pow_in_circ)).mpr ?_
  rw [entropy_decomposition_determinant.ring_like_structure_on_relation.translate_pow_commutes (-E) unit_in_cone]
  exact entropy_decomposition_determinant.matroid_structure_entropy_decomposition_determinant_4.Sub.sub_pow_mono hb.2

theorem scaled_rel_toReal_equality {A B : T.Sub ι} (hA : A ∈ T.C ι) (hB : B ∈ T.C ι) {c : ℝ} (hc : 0 ≤ c)
    (hBA : B ≤ A) (hAB : T.power_2 c A ≤ B) (hfA : T.rel A (T.power_2 c A) ≠ ∞) (hfB : T.rel B (T.power_2 c B) ≠ ∞) :
    (T.rel B (T.power_2 c B)).toReal = (T.rel A (T.power_2 c A)).toReal := by
  have power_shift_le_2 : T.power_2 c B ≤ T.power_2 c A := (entropy_decomposition_determinant.ring_like_structure_on_relation.strict_mono_iff c hB hA).mpr hBA
  have b_le_g_sub_u : T.power_2 c B ≤ B := T.infl_bound_via c hc B hB
  have h_single_le_sum : T.power_2 c A ≤ A := T.infl_bound_via c hc A hA
  have hAB' : T.rel A B ≠ ∞ := ne_top_of_le_ne_top hfA (ultrafilter_limit_completeness.rel_antitone_right_submodule_relation_properties _ A hAB)
  have derivation_pair_in_closure : T.rel B A = 0 := T.rel_zero_of_le hBA
  have total_scale : T.rel (T.power_2 c B) B = 0 := T.rel_zero_of_le b_le_g_sub_u
  have power_p_minus_one_in_closure : T.rel (T.power_2 c A) A = 0 := T.rel_zero_of_le h_single_le_sum
  have four_vector_interleave : T.rel (T.power_2 c B) (T.power_2 c A) = 0 := T.rel_zero_of_le power_shift_le_2
  have r1 : T.rel (T.power_2 c A) (T.power_2 c B) = T.rel A B := entropy_decomposition_determinant.ring_like_structure_on_relation.rel_scaled_by_t c hA hB
  have e1 := entropy_decomposition_determinant.ring_like_structure_on_relation.distance_additivity (S := A) (S' := B) (U := T.power_2 c B) hAB' (by rw [derivation_pair_in_closure]; exact ENNReal.zero_ne_top)
    hfB (by rw [total_scale]; exact ENNReal.zero_ne_top)
  have e2 := entropy_decomposition_determinant.ring_like_structure_on_relation.distance_additivity (S := A) (S' := T.power_2 c A) (U := T.power_2 c B) hfA
    (by rw [power_p_minus_one_in_closure]; exact ENNReal.zero_ne_top) (by rw [r1]; exact hAB') (by rw [four_vector_interleave]; exact ENNReal.zero_ne_top)
  simp only [entropy_decomposition_determinant.ring_like_structure_on_relation.top_index, derivation_pair_in_closure, total_scale, power_p_minus_one_in_closure, four_vector_interleave, r1, ENNReal.toReal_zero, sub_zero] at e1 e2
  linarith

end shifted_measure_bounds

open shifted_measure_bounds

variable {Λ : T.Sub Unit}

theorem restricted_measure_properties (h : is_unit_sub T Λ) {E : ℝ} (hE : 0 ≤ E) (hb : T.main_estimates_and_descent Λ E) {S : T.Sub ι}
    (hS : T.is_admissible_sub S) :
    (T.make_from_power Λ h).is_admissible_sub (Λ.pow ι ⊓ T.power_2 (-E) S) ∧ (T.make_from_power Λ h).rank_in_subset (Λ.pow ι ⊓ T.power_2 (-E) S) = T.rank_in_subset S := by
  obtain ⟨hSC, hSo, hSt⟩ := hS
  have h_valuation_eq : T.o.pow ι ∈ T.C ι := T.pointwise_bound ι (T.o_in_C_unit ι)
  have lambda_in_t : Λ ∈ T.C Unit := T.pointwise_bound Unit h.1
  have hQ : Λ.pow ι ∈ T.C ι := entropy_decomposition_determinant.ring_like_structure_on_relation.pow_mem_closed lambda_in_t
  have one_point_weighted_sum_probabilistic_independence_bounds : T.power_2 (-E) S ∈ T.C ι := T.power_in_span_2 (-E) S hSC
  have hX : Λ.pow ι ⊓ T.power_2 (-E) S ∈ T.C ι := (T.C ι).inf_mem hQ one_point_weighted_sum_probabilistic_independence_bounds
  have hpure : (T.make_from_power Λ h).is_admissible_sub (Λ.pow ι ⊓ T.power_2 (-E) S) := by
    refine ⟨hX, inf_le_left, fun t ht => ?_⟩
    show Λ.pow ι ⊓ T.power_2 (-E) S ⊓ T.power_2 t (Λ.pow ι) = T.power_2 t (Λ.pow ι ⊓ T.power_2 (-E) S)
    have key := congrArg (T.power_2 (-E)) (hSt t ht)
    rw [entropy_decomposition_determinant.ring_like_structure_on_relation.inf_shift_lift_convexity (-E) hSC (T.power_in_span_2 t _ h_valuation_eq), ← entropy_decomposition_determinant.ring_like_structure_on_relation.add_apply_2 (-E) t h_valuation_eq,
      ← entropy_decomposition_determinant.ring_like_structure_on_relation.add_apply_2 (-E) t hSC, show -E + t = t + -E by ring] at key
    have prime_le_pb : T.power_2 t (Λ.pow ι) ≤ Λ.pow ι := T.infl_bound_via t ht _ hQ
    have bound_monotone_exponent : T.power_2 t (Λ.pow ι) ≤ T.power_2 (t + -E) (T.o.pow ι) := shifted_measure_lower_bound lambda_in_t hb t
    rw [entropy_decomposition_determinant.ring_like_structure_on_relation.inf_shift_lift_convexity t hQ one_point_weighted_sum_probabilistic_independence_bounds, ← entropy_decomposition_determinant.ring_like_structure_on_relation.add_apply_2 t (-E) hSC, ← key]
    apply le_antisymm
    · exact le_inf inf_le_right (le_inf (inf_le_left.trans inf_le_right) (inf_le_right.trans bound_monotone_exponent))
    · exact le_inf (le_inf (inf_le_left.trans prime_le_pb) (inf_le_right.trans inf_le_left)) inf_le_left
  refine ⟨hpure, ?_⟩
  set c : ℝ := 2 * E + 1 with h_c_def_4
  have hc : 0 ≤ c := by rw [h_c_def_4]; linarith
  have hcpos : 0 < c := by rw [h_c_def_4]; linarith
  have x_le_shift : T.rel (Λ.pow ι ⊓ T.power_2 (-E) S) (T.power_2 c (Λ.pow ι ⊓ T.power_2 (-E) S)) =
      ENNReal.ofReal (c * (T.make_from_power Λ h).rank_in_subset (Λ.pow ι ⊓ T.power_2 (-E) S)) :=
    entropy_decomposition_determinant.ring_like_structure_on_relation.is_admissible_sub.rel_scaled_by_t hpure hc
  have map_r_eq_s : T.rel S (T.power_2 c S) = ENNReal.ofReal (c * T.rank_in_subset S) :=
    entropy_decomposition_determinant.ring_like_structure_on_relation.is_admissible_sub.rel_scaled_by_t ⟨hSC, hSo, hSt⟩ hc
  have hz_property : T.rel (T.power_2 (-E) S) (T.power_2 c (T.power_2 (-E) S)) = T.rel S (T.power_2 c S) := by
    rw [← entropy_decomposition_determinant.ring_like_structure_on_relation.add_apply_2 c (-E) hSC, add_comm c (-E), entropy_decomposition_determinant.ring_like_structure_on_relation.add_apply_2 (-E) c hSC,
      entropy_decomposition_determinant.ring_like_structure_on_relation.rel_scaled_by_t (-E) hSC (T.power_in_span_2 c S hSC)]
  have hsq : T.power_2 c (T.power_2 (-E) S) ≤ Λ.pow ι ⊓ T.power_2 (-E) S := by
    refine le_inf ?_ (T.infl_bound_via c hc _ one_point_weighted_sum_probabilistic_independence_bounds)
    rw [← entropy_decomposition_determinant.ring_like_structure_on_relation.add_apply_2 c (-E) hSC]
    calc T.power_2 (c + -E) S ≤ T.power_2 (c + -E) (T.o.pow ι) := (entropy_decomposition_determinant.ring_like_structure_on_relation.strict_mono_iff _ hSC h_valuation_eq).mpr hSo
      _ ≤ T.power_2 (0 + E) (T.o.pow ι) := entropy_decomposition_determinant.ring_like_structure_on_relation.antitone_in_time (by rw [h_c_def_4]; linarith) h_valuation_eq
      _ ≤ T.power_2 0 (Λ.pow ι) := shifted_measure_upper_bound lambda_in_t hb 0
      _ = Λ.pow ι := entropy_decomposition_determinant.ring_like_structure_on_relation.shift_zero_eq_id_shift_lift_convexity hQ
  have heq := scaled_rel_toReal_equality one_point_weighted_sum_probabilistic_independence_bounds hX hc inf_le_right hsq
    (by rw [hz_property, map_r_eq_s]; exact ENNReal.ofReal_ne_top) (by rw [x_le_shift]; exact ENNReal.ofReal_ne_top)
  rw [x_le_shift, hz_property, map_r_eq_s] at heq
  have h0 : 0 ≤ (T.make_from_power Λ h).rank_in_subset (Λ.pow ι ⊓ T.power_2 (-E) S) := ENNReal.toReal_nonneg
  have h1 : 0 ≤ T.rank_in_subset S := ENNReal.toReal_nonneg
  rw [ENNReal.toReal_ofReal (mul_nonneg hc h0), ENNReal.toReal_ofReal (mul_nonneg hc h1)] at heq
  exact mul_left_cancel₀ hcpos.ne' heq

end spectral_character_approximation.matroid_extension.measure_shift_properties
