import Proofs.derivation_localization

noncomputable section
namespace bounded_height_framework.filter_structure_shift_lift_convexity.derivation_valuation_approximation
open valuation_derivation_degree.V IsLocalRing Polynomial IntermediateField Module valuation_approximation_integral_closure
open scoped Classical Polynomial.Bivariate
set_option linter.unusedSectionVars false

variable {K L : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field L] [Algebra K L] [transcendence_cone_data K L]
  {W : ValuationSubring K} [H : valuation_system_axioms W] {f x y z : L} {U U' : ValuationSubring L} {b b' : tower_solution L W} {V : lifted_valuation L W}
  {m : ℕ} {Q : Fin m → place_type_measure_minkowski_constructions K L} (ν : counting_bound_axioms W f Q)

theorem height_inv_eq_derivation_valuation_approximation (hf : Transcendental K f) : relevant_valuations_set W f⁻¹ = relevant_valuations_set W f := (H.h.closure K L W H.rat f hf).2.2.1

theorem summable_inverse_shift (T : ν.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation) : ∃ ν' : counting_bound_axioms W f⁻¹ Q, ν'.N = ν.N ∧ ν'.log_val_sum_bound = ν.log_val_sum_bound ∧ ν'.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation := by
  obtain ⟨ν', h1, h2⟩ := (H.h.exact K L W H.rat f m Q ν).2.2.2
  have u {V : lifted_valuation L W} (hV : V ∈ relevant_valuations_set W f) : V.subgroup_map f ≠ 0 := by simpa using nonvanishing_of_difference_under_valuation hV 0
  refine ⟨ν', h1, h2, fun b s => ?_, fun b hb => ?_⟩
  · rw [h1, h2] at s
    have hb : b.1 ∈ relevant_valuations_set W f := s.elim (ν.on b) fun ⟨j, e⟩ => e ▸ ν.log_sum_in_factorization j
    obtain ⟨a, a1, o⟩ := T.1 b s
    refine ⟨a⁻¹, by simp [a1], ?_⟩
    lift a to W using (W.valuation_le_one_iff _).1 a1.le
    have a0 : residue W a ≠ 0 := by rw [Ne, residue_eq_zero_iff, W.valuation_lt_one_iff, a1]; exact lt_irrefl _
    have a2 := b.2.2.2 _ a0
    have a3 : algebraMap _ b.1.residue_field_of_lift (residue W a) ≠ 0 := by simpa using a0
    have a_le_t_minus_invR_times_J_with_Q := b.1.valuation_eq_one_iff_unit_map_nonzero.1 (b.1.extend_valuation_algebra_map a ▸ a3)
    rw [valuation_sub_algebra_map_valuation_approximation_integral_closure hb.1] at o
    have f1 := (b.2.1.map_eq_of_sub_lt ((unit_valuation_properties_valuation_approximation_integral_closure o).2.2.trans_eq a2.symm)).trans a2
    rw [map_inv₀, b.1.red_sub (height_inv_eq_derivation_valuation_approximation (W := W) ν.tr ▸ hb :).1 (instance_size_le_iff.1 (by simp [a_le_t_minus_invR_times_J_with_Q])), b.1.red_inv_val_eq_one a_le_t_minus_invR_times_J_with_Q,
      b.1.red_inv_val_eq_one (b.1.valuation_eq_one_iff_unit_map_nonzero.1 (u hb)), b.1.extend_valuation_algebra_map, inv_sub_inv (u hb) a3, ← o]
    exact valuation_congruence_derivation_valuation_approximation (by rw [map_div₀, map_mul, f1, a2, mul_one, div_one, Valuation.map_sub_swap])
  · rw [height_inv_eq_derivation_valuation_approximation ν.tr] at hb
    rw [b.1.red_inv_val_eq_one (b.1.valuation_eq_one_iff_unit_map_nonzero.1 (u hb)), ← zpow_neg_one, place_type_measure_minkowski_constructions.valuation_int_pow_scales, neg_one_mul, abs_neg]
    exact T.2 b hb

variable {d : Derivation K L L} {C : valuation_finsupp_type K L}

theorem divisor_equiv_exists (T : ν.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation) (hd : d ≠ 0) (hC : derivation_valuation_condition_valuation_derivation_degree d C) (hU : weighted_homogeneous_support_condition W U) (s : ∀ x, ¬ row_op_closed_property K U x) :
    ∃ l, good_element_structure_derivation_valuation_approximation ν d C (center_subring W f U) l := by
  rcases U.mem_or_inv_mem f with hr | hr
  · obtain ⟨b, z, a, G, h, c, e⟩ := basis_change_preserves_F ν T hU (s _) hr
    exact ⟨_, e ▸ good_element_exists ν c T hd hC⟩
  · obtain ⟨ν', h1, h2, T'⟩ := summable_inverse_shift ν T
    obtain ⟨b, z, a, G, h, c, e⟩ := basis_change_preserves_F ν' T' hU (s _) hr
    obtain ⟨g1, g2, galois_factor_multiplicative⟩ := good_element_exists ν' c T' hd hC
    rw [e, inv_f_eq ν.tr hU] at g2 galois_factor_multiplicative
    refine ⟨_, g1, fun P i => g2 P ((inv_f_eq ν.tr (valuation_le_one_implies_le_w W P)).trans i), fun b' hb i => ?_⟩
    rw [← h1, ← h2]
    exact galois_factor_multiplicative b' (height_inv_eq_derivation_valuation_approximation (W := W) ν.tr ▸ hb :) ((inv_f_eq ν.tr (valuation_subring_from_ball b')).trans i)

def residue_field_coefficient_map (V : lifted_valuation L W) (b : tower_solution L W) : valuation_finsupp_type (ResidueField W) V.residue_field_of_lift := if h : b.1 = V then scaled_y0 (h ▸ b.2) else 0

theorem residue_field_coefficient_self_one : residue_field_coefficient_map b.1 b' b.2 = if b' = b then 1 else 0 := by
  obtain ⟨V, P⟩ := b
  obtain ⟨V', P'⟩ := b'
  rcases eq_or_ne V' V with rfl | n
  · simp [residue_field_coefficient_map, Finsupp.single_apply]
  · simp [residue_field_coefficient_map, n]

theorem residue_field_coefficient_degree : (residue_field_coefficient_map V b).degree = if b.1 = V then 1 else 0 := by
  rw [residue_field_coefficient_map]; split_ifs <;> simp

theorem existence_of_curve_with_degree_bound (T : ν.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation) (hd : d ≠ 0) (hC : derivation_valuation_condition_valuation_derivation_degree d C) : ∃ c : tangent_data W f,
    c.D = C + ∑ j, scaled_y0 (Q j) + monomial_weight K (d f) ∧ ∀ V ∈ relevant_valuations_set W f, (c.E V).degree = 2 * V.g - 2 + ν.total_count V := by
  have (V : lifted_valuation L W) : ∃ δ E, V ∈ relevant_valuations_set W f → derivation_full_space_bound d f V δ ∧ derivation_valuation_condition_valuation_derivation_degree δ E := by
    by_cases hV : V ∈ relevant_valuations_set W f
    · obtain ⟨δ, -, D⟩ := existence_of_compatible_residue_derivation hd hV
      exact ⟨δ, _, fun _ => ⟨D, (existence_of_witness_for_nonzero_derivation D.1).choose_spec⟩⟩
    · exact ⟨0, 0, fun i => (hV i).elim⟩
  choose δ E hE using this
  have g (U) (hU : weighted_homogeneous_support_condition W U) (s) := Classical.epsilon_spec (divisor_equiv_exists ν T hd hC hU s)
  refine ⟨⟨fun O => Classical.epsilon (fun l => good_element_structure_derivation_valuation_approximation ν d C O l) / d f, _,
    fun V => E V + ∑ b ∈ ν.N, residue_field_coefficient_map V b + ∑ j, residue_field_coefficient_map V (ν.log_val_sum_bound j),
    fun b hb => (g _ (valuation_subring_from_ball b) (not_transcendental_in_ball b)).stdBasis_x ν hd hb rfl, fun P => ?_, fun b hb => ?_⟩,
    rfl, fun V hV => ?_⟩
  · have k := g _ (valuation_le_one_implies_le_w W P) (not_integral_at W P)
    rw [valuation_div_subtracts _ k.ne (nonzero_derivation_nonzero_on_transcendental_valuation_derivation_degree hd ν.tr), k.lifted_polynomial P rfl, Finsupp.add_apply, valuation_of_element]; ring
  · refine Eq.trans ?_ (congrArg Neg.neg ((g _ (valuation_subring_from_ball b) (not_transcendental_in_ball b)).closed b hb rfl f _ (hE _ hb).1).2).symm
    simp only [Finsupp.add_apply, Finsupp.finsetSum_apply, residue_field_coefficient_self_one, (hE _ hb).2 b.2, Finset.sum_ite_eq']
    ring
  · simp only [map_add, map_sum, residue_field_coefficient_degree, ((hE V hV).2.defect_bound_expression (hE V hV).1.1).degree_2.1, Finset.sum_boole, add_assoc]
    rfl

end bounded_height_framework.filter_structure_shift_lift_convexity.derivation_valuation_approximation

namespace bounded_height_framework.filter_structure_shift_lift_convexity
open valuation_approximation_integral_closure derivation_valuation_approximation

theorem trivial_prop_from_hypothesis (h : has_property_valuation_ring_axioms_4) : chart_data_matrix_quadratic_forms := by
  intro K L _ _ _ _ _ _ W hW f m Q ν T d C hd hC
  have := good_valuation_subring_intro L h.tohas_property_valuation_ring_axioms_3 hW
  exact ⟨summable_inverse_shift ν T, existence_of_curve_with_degree_bound ν T hd hC, fun k η hη U hU s hr => derivation_quotient_in_ring_derivation_valuation_approximation ν T hd hC hη hU s hr⟩

end bounded_height_framework.filter_structure_shift_lift_convexity
