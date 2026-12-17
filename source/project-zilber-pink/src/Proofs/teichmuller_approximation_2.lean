module
public import Proofs.step_function_translation_bound
public import Proofs.complementary_subtower_exists
public import Proofs.tower_sum_decomposition

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.fibre_parallel_approximation
open normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K]
  [IsAlgClosed K]

section indexing_map_density_and_fiber_bounds
omit [CharP K p] [IsAlgClosed K]
theorem embed_zero_teichmuller_lift_aggregation : proportional_entries_from (K := K) p (0 : ZMod p) = (0 : K) :=
  congrArg _ (map_zero _)
theorem embed_one_teichmuller_lift_aggregation : proportional_entries_from (K := K) p (1 : ZMod p) = (1 : K) :=
  congrArg _ (map_one _)
theorem ring_hom_preserves_infinity : proportional_entries_from (K := K) p OnePoint.infty = OnePoint.infty := rfl

open Classical in
def onepoint_image_finset_probabilistic_independence_bounds : Finset (OnePoint (ZMod p)) := {((0 : ZMod p) : OnePoint _), ((1 : ZMod p) : OnePoint _), OnePoint.infty}

theorem onepoint_image_card_eq_k : (onepoint_image_finset_probabilistic_independence_bounds p).card = 3 := by
  simp [onepoint_image_finset_probabilistic_independence_bounds]

open Classical in
theorem map_of_set_eq_explicit_three : (onepoint_image_finset_probabilistic_independence_bounds p).map (proportional_entries_from (K := K) p) =
    {((0 : K) : OnePoint K), ((1 : K) : OnePoint K), OnePoint.infty} := by
  simp [onepoint_image_finset_probabilistic_independence_bounds, embed_zero_teichmuller_lift_aggregation, embed_one_teichmuller_lift_aggregation, ring_hom_preserves_infinity]
end indexing_map_density_and_fiber_bounds

theorem exists_approximating_structure {L : OnePoint K → filtration_structure_filtration_weight_decomposition M} (hL : separated_section_structure p L) (ha : vanishing_on_special_points p L) (j : ℕ) :
    ∃ S : sl2f_structure M, (∀ y, triple_collinearity L y → ∀ a, S.filter_structure_shift_lift_convexity (y.step a)) ∧
      (∀ i : ℤ, S.toorthogonal_decomposition_probabilistic_independence_bounds.upper_tail_sup i = (L (0 : K)).step (i / p ^ j)) ∧
      (∀ i : ℤ, (S.toorthogonal_decomposition_probabilistic_independence_bounds.upper_tail_sup i).sub_map_by_endomorphism (S.u 1) = (L (1 : K)).step (i / p ^ j)) ∧
      ∀ i : ℤ, S.toorthogonal_decomposition_probabilistic_independence_bounds.lower_tail_sup i = (L OnePoint.infty).step (-(i / p ^ j)) := by
  have a₀ := embed_zero_teichmuller_lift_aggregation (K := K) p ▸ ha (0 : ZMod p)
  have a₁ := embed_one_teichmuller_lift_aggregation (K := K) p ▸ ha (1 : ZMod p)
  have orthogonal_pair_l := embed_zero_teichmuller_lift_aggregation (K := K) p ▸ hL.weight_inverse_exists (0 : ZMod p) OnePoint.infty (OnePoint.coe_ne_infty _)
  have o₁ := embed_one_teichmuller_lift_aggregation (K := K) p ▸ hL.weight_inverse_exists (1 : ZMod p) OnePoint.infty (OnePoint.coe_ne_infty _)
  have h_ring_hom_preserves := embed_zero_teichmuller_lift_aggregation (K := K) p ▸ embed_one_teichmuller_lift_aggregation (K := K) p ▸ hL.weight_inverse_exists (1 : ZMod p) (0 : ZMod p) (by simp)
  obtain ⟨G, ge, lt, lift_matrix_invariance⟩ := existence_of_graded_object orthogonal_pair_l
    (one_div_pos.2 (pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) j))
  simp only [mul_one_div] at ge lt
  have valuation_lt_of_unit_mul := fun i : ℤ => lt i (a₀ _)
  let P : ℤ → M.Sub Unit := fun i => (L (1 : K)).step (i / p ^ j)
  have anti : Antitone P := (L (1 : K)).anti.comp_monotone fun _ _ h => by gcongr
  have k := hL.local_contribution p ha j G fun i => ⟨ge i, valuation_lt_of_unit_mul i⟩
  obtain ⟨k₁, k₂⟩ := antitone_P_translation_inequality G P anti fun n i => by
    simpa [P, sub_div] using k n (i / p ^ j)
  obtain ⟨S, h_s_upper_bound, hu, hst⟩ := exists_complementary_subtower G P anti (fun i => by rw [valuation_lt_of_unit_mul]; exact o₁.is_compl (a₁ _))
    (fun i => by rw [ge, Int.cast_neg, neg_div]; exact h_ring_hom_preserves.is_compl (a₁ _)) k₁ k₂
  obtain ⟨S', rfl⟩ := S.exists_extension_of_S
  subst h_s_upper_bound
  refine ⟨S', fun y hy a => hst _ (fun i => lift_matrix_invariance _ (hy.2.1 a) i) (fun i => ?_) (fun i => ?_), ge, hu, valuation_lt_of_unit_mul⟩
  · rw [valuation_lt_of_unit_mul]
    exact (o₁.equality_characterization _).1 (hy.2.2 a) _ (a₁ _)
  · rw [ge, Int.cast_neg, neg_div]
    exact (h_ring_hom_preserves.equality_characterization _).1 (hy.1 a).symm _ (a₁ _)

theorem dist_scaled_bound_fibre_parallel_approximation_3 {L : Type*} [valued_complete_lattice L] {x w : step_function_structure_entropy_decomposition_determinant L} {Q : ℝ≥0} (hQ : 0 < Q)
    (h : ∀ a, w.step a = x.step ((⌈a - 1 / 2⌉ : ℤ) / Q)) : dist (Q⁻¹ • w) x ≤ 1 / 2 * √(lift_sum_formula L) / Q := by
  have hQ' : (0 : ℝ) < Q := hQ
  have step : ∀ a, (Q⁻¹ • w).step a = x.step ((⌈a * Q - 1 / 2⌉ : ℤ) / Q) := fun a => by
    rw [step_function_structure_entropy_decomposition_determinant.smul_step_eq_apply (inv_ne_zero hQ.ne'), h, NNReal.coe_inv, div_inv_eq_mul]
  have e : ∀ a : ℝ, (a - 1 / (2 * Q)) * Q = a * Q - 1 / 2 := fun a => by field_simp
  refine (step_function_structure_entropy_decomposition_determinant.mutual_approx_bound (δ := 1 / (2 * Q)) (by positivity) (fun a => ?_) (fun a => ?_)).trans_eq (by ring)
  all_goals simp only [step, step_function_structure_entropy_decomposition_determinant.shift_step_eq_translate]
  · refine x.anti ((le_div_iff₀ hQ').2 ?_)
    linarith [e a, Int.le_ceil (a * Q - 1 / 2)]
  · refine x.anti ((div_le_iff₀ hQ').2 ?_)
    linarith [e a, Int.ceil_lt_add_one ((a - 1 / (2 * Q)) * Q - 1 / 2)]

omit [IsAlgClosed K] in
theorem step_zero_in_structure (S : filtered_module_structure M) (a : ℝ) : S.filter_structure_shift_lift_convexity ((0 : filtration_structure_filtration_weight_decomposition M).step a) := by
  rw [step_function_structure_entropy_decomposition_determinant.zero_step_in_distinguished_subset]
  split_ifs <;> simp [filtered_module_structure.filter_structure_shift_lift_convexity, Stab, matroid_structure_entropy_decomposition_determinant_4.Sub.submodule_map_bot_is_bot]

theorem identity_on_mapped_points (S : sl2f_structure M) (s : OnePoint (ZMod p)) :
    limit_of_frobenius_twists p ((onepoint_image_finset_probabilistic_independence_bounds p).map (proportional_entries_from p)) S.sl2f_apply_one_point (proportional_entries_from p s) = S.sl2f_apply_one_point (proportional_entries_from p s) := by
  have h := S.P_equals_G_nonzero_q p (onepoint_image_finset_probabilistic_independence_bounds p) (fun _ => 0) (fun _ _ a => step_zero_in_structure S.tofiltered_module_structure a) (fun _ => 1) (fun _ => 1)
    (fun _ _ => rfl) s
  obtain ⟨d, φ⟩ := formula_large_card (onepoint_image_finset_probabilistic_independence_bounds p) 1 (by norm_num [onepoint_image_card_eq_k]) le_rfl
  have d₁ : limiting_density (onepoint_image_finset_probabilistic_independence_bounds p) (fun _ => (1 : ℝ≥0)) = 1 := by norm_num [onepoint_image_card_eq_k] at d; exact d
  rw [d₁, show stabilization_map_probabilistic_independence_bounds_3 (onepoint_image_finset_probabilistic_independence_bounds p) (fun _ => (1 : ℝ≥0)) = id from
    φ (by rw [show limit_delta_constant_weight (onepoint_image_finset_probabilistic_independence_bounds p) 1 = 1 from d₁]; exact one_pos)] at h
  simpa only [one_smul, op_zero_right, P_at_zero_equals_zero, id_eq] using h

theorem scaled_identity (S : sl2f_structure M) (j : ℕ) (s : OnePoint (ZMod p)) :
    limit_of_frobenius_twists p ((onepoint_image_finset_probabilistic_independence_bounds p).map (proportional_entries_from p)) (fun v => ((p : ℝ≥0) ^ j)⁻¹ • S.sl2f_apply_one_point v) (proportional_entries_from p s) =
      ((p : ℝ≥0) ^ j)⁻¹ • S.sl2f_apply_one_point (proportional_entries_from p s) := by
  have hq : (p : ℝ≥0) ^ j ≠ 0 := pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  have h := sum_scaling_zmod p (fun v => ((p : ℝ≥0) ^ j)⁻¹ • S.sl2f_apply_one_point v) (proportional_entries_from p s) (onepoint_image_finset_probabilistic_independence_bounds p) j
  simp only [smul_inv_smul₀ hq, (frobenius_lift_fixed_point p j s).1, identity_on_mapped_points] at h
  rw [h, inv_smul_smul₀ hq]

theorem exists_extension_of_S {L : OnePoint K → filtration_structure_filtration_weight_decomposition M} (hL : separated_section_structure p L) (ha : vanishing_on_special_points p L) (j : ℕ) :
    ∃ S : sl2f_structure M, (∀ y, triple_collinearity L y → ∀ a, S.filter_structure_shift_lift_convexity (y.step a)) ∧
      ∀ s, dist (((p : ℝ≥0) ^ j)⁻¹ • S.sl2f_apply_one_point (proportional_entries_from p s)) (L (proportional_entries_from p s)) ≤ 3 / 2 * √M.lift_sum_formula / p ^ j := by
  obtain ⟨S, u_range_countable, ge, u, lt⟩ := exists_approximating_structure p hL ha j
  refine ⟨S, u_range_countable, fun s => ?_⟩
  have flag : ∀ x w : filtration_structure_filtration_weight_decomposition M, (∀ a, w.step a = x.step (⌈a - 1 / 2⌉ / p ^ j)) →
      dist (((p : ℝ≥0) ^ j)⁻¹ • w) x ≤ 1 / 2 * √M.lift_sum_formula / p ^ j := fun x w hw => by
    have := dist_scaled_bound_fibre_parallel_approximation_3 (pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) j) fun a => by simpa using hw a
    rwa [show lift_sum_formula (lattice_relation_data M) = M.lift_sum_formula from finite_strict_complete_distance.val_eq_M_val, NNReal.coe_pow, NNReal.coe_natCast] at this
  have node : ∀ v ∈ (onepoint_image_finset_probabilistic_independence_bounds p).map (proportional_entries_from (K := K) p),
      dist (((p : ℝ≥0) ^ j)⁻¹ • S.sl2f_apply_one_point v) (L v) ≤ 1 / 2 * √M.lift_sum_formula / p ^ j := fun v boolean_component_weight => by
    simp only [map_of_set_eq_explicit_three, Finset.mem_insert, Finset.mem_singleton] at boolean_component_weight
    rcases boolean_component_weight with rfl | rfl | rfl <;> refine flag _ _ fun a => ?_
    · rw [S.map_zero_is]; exact ge _
    · rw [S.step_at_one_formula, u]
    · rw [S.map_infinity_is_wprime]
      show S.toorthogonal_decomposition_probabilistic_independence_bounds.lower_tail_sup (-⌈a - 1 / 2⌉) = _
      rw [lt, Int.cast_neg, neg_div, neg_neg]
  have e₂ := hL.lift_to_non_T_sigma s
  rw [← map_of_set_eq_explicit_three (K := K) p] at e₂
  rw [← scaled_identity, ← e₂]
  refine (sum_dist_le_sum_dist p _ _ _ _).trans ((Finset.sum_le_card_nsmul _ _ _ node).trans_eq ?_)
  rw [Finset.card_map, onepoint_image_card_eq_k, nsmul_eq_mul]
  push_cast
  ring
end entropy_decomposition_determinant.probabilistic_independence_bounds.fibre_parallel_approximation
