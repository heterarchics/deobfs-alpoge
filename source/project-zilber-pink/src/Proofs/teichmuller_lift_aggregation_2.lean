module
public import Proofs.projective_line_exceptional_set
import all Proofs.orthogonal_lift_decomposition_2
import all Proofs.convex_combination_truncation

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.module_map_teichmuller.teichmuller_lift_aggregation
open _root_.entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space probabilistic_independence_bounds sc_teichmuller_lift
variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {j : ℕ} {D : dense_data_structure W} {η l : ℝ} {G : divisibility_structure W j}
  [W.IsDense] {O : valuation_lift_structure D η l G} (h : probabilistic_independence_bounds.valid_params_probabilistic_independence_bounds p η l) (hG : good_function_structure_probabilistic_independence_bounds D η l j G) {c : ℝ≥0}
  {γ : ℝ → ℝ≥0} {q : divisibility_structure W (j + 1)}

abbrev teichmuller_lift_zero_teichmuller_lift_aggregation (p j : ℕ) : saturation_set → ZMod (p ^ (j + 1)) := lift_to_zmod_p_pow (apply_group_element_at_index (1 : transfer_structure_congruence p j) 0)
abbrev teichmuller_lift_one_teichmuller_lift_aggregation (p j : ℕ) : saturation_set → ZMod (p ^ (j + 1)) := lift_to_zmod_p_pow (apply_group_element_at_index (1 : transfer_structure_congruence p j) 1)

theorem at_zero_teichmuller_lift_aggregation (X Y : saturation_set → ZMod (p ^ (j + 1))) :
    one_point_linear_combo X Y ((0 : ZMod p) : OnePoint (ZMod p)) = X := by
  funext; simp [one_point_linear_combo]

theorem at_one_teichmuller_lift_aggregation (X Y : saturation_set → ZMod (p ^ (j + 1))) :
    one_point_linear_combo X Y ((1 : ZMod p) : OnePoint (ZMod p)) = fun ω => X ω + Y ω := by
  funext; simp [one_point_linear_combo, ZMod.val_one]

theorem zero_identity : lifted_point_value j ((0 : ZMod p) : OnePoint (ZMod p)) = reduce_mod_p_probabilistic_independence_bounds_3 (apply_group_element_at_index (1 : transfer_structure_congruence p j) 0) := by
  show reduce_mod_p_probabilistic_independence_bounds_3 (apply_group_element_at_index (1 : transfer_structure_congruence p j) 0) + (0 : ZMod p) • reduce_mod_p_probabilistic_independence_bounds_3 (apply_group_element_at_index (1 : transfer_structure_congruence p j) 1) = _
  rw [zero_smul, add_zero]

include h hG
theorem lift_construction_z (hq : O.Lift c γ q) {s : OnePoint (positive_valuation_set p)} (hs : s ∉ three_point_finset p ∨ ∃ t, proportional_entries_from p t = s) :
    let z := one_point_case_split_module_map_teichmuller (q (teichmuller_lift_zero_teichmuller_lift_aggregation p j)) (q (fun ω => teichmuller_lift_zero_teichmuller_lift_aggregation p j ω + teichmuller_lift_one_teichmuller_lift_aggregation p j ω) ⊞₂ c • G.up (j + 1) (teichmuller_lift_one_teichmuller_lift_aggregation p j))
      (q (teichmuller_lift_one_teichmuller_lift_aggregation p j))
    limit_of_frobenius_twists p (three_point_finset p) z s ∈ closure_approximable_set G 1 ∧
      O.to_onnf_abbrev (limit_of_frobenius_twists p (three_point_finset p) z s) = tnf_from_lift O γ s ⊞₂ (c + c) • V' O 1 := by
  have hP : integral_data (1 : transfer_structure_congruence p j) := rfl
  have h₀ := lift_eval_at_zero_teichmuller_lift_aggregation h hG hq 1
  rw [← zero_identity] at h₀
  have h₁ := lift_eval_at_j_plus_one h hG hq hP ((1 : ZMod p) : OnePoint (ZMod p))
  simp only [scaled_grid_construction, scaled_ker_projection, at_one_teichmuller_lift_aggregation] at h₁
  exact base_structure_exists h hG hq.is_orthogonal_to_span_generalized hP h₀ h₁ (lift_eval_at_one h hG hq 1) (add_zero _) (by rw [zero_add]) hs

theorem lift_construction_z_alt (hq : O.Lift c γ q) {s : OnePoint (positive_valuation_set p)} (hs : s ∉ three_point_finset p ∨ ∃ t, proportional_entries_from p t = s) :
    let z := one_point_case_split_module_map_teichmuller (q (teichmuller_lift_zero_teichmuller_lift_aggregation p j) ⊞₂ c • G.up (j + 1) (teichmuller_lift_one_teichmuller_lift_aggregation p j)) (q fun ω => teichmuller_lift_zero_teichmuller_lift_aggregation p j ω + teichmuller_lift_one_teichmuller_lift_aggregation p j ω)
      (q (teichmuller_lift_one_teichmuller_lift_aggregation p j))
    limit_of_frobenius_twists p (three_point_finset p) z s ∈ closure_approximable_set G 1 ∧
      O.to_onnf_abbrev (limit_of_frobenius_twists p (three_point_finset p) z s) = tnf_from_lift O γ s ⊞₂ (c + c) • V' O 1 := by
  obtain ⟨g, e₀, e₁, b₀, b₁, hP⟩ := exists_compatible_lift_orthogonal_lift_decomposition (1 : transfer_structure_congruence p j) ((1 : ZMod p) : OnePoint (ZMod p))
  have h₀ := lift_eval_at_j_plus_one h hG hq hP ((0 : ZMod p) : OnePoint (ZMod p))
  simp only [scaled_grid_construction, scaled_ker_projection, at_zero_teichmuller_lift_aggregation] at h₀
  have h₁ := lift_eval_at_zero_teichmuller_lift_aggregation h hG hq g
  rw [b₀, e₀, at_one_teichmuller_lift_aggregation] at h₁
  have h₂ := lift_eval_at_one h hG hq g
  rw [b₁, e₁] at h₂
  exact base_structure_exists h hG hq.is_orthogonal_to_span_generalized hP h₀ h₁ h₂ (add_zero _) (by rw [add_zero]) hs

theorem lift_construction_u (hq : O.Lift c γ q) (s : ZMod p) :
    let u := (q (teichmuller_lift_zero_teichmuller_lift_aggregation p j) ⊞₂ q (teichmuller_lift_one_teichmuller_lift_aggregation p j)) ⊞₂ scaled_grid_construction q (fun E => c • G.up (j + 1) E) 1 s
    u ∈ closure_approximable_set G 1 ∧
      O.to_onnf_abbrev u = O.Z.F (γ + γ) (lifted_point_value j s) ⊞₂ O.Z.F γ (lifted_point_value j OnePoint.infty) ⊞₂ (c + c) • V' O 1 := by
  intro u
  obtain ⟨h_basis_ext_2, h_indep_8, ind⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 (single_update_comb_eq (teichmuller_pair_is_unit (1 : transfer_structure_congruence p j))
    (s : OnePoint (ZMod p))).1
  have power_series_homogenized_eval := O.lift_zero_scalar h hG c
  have h_eq_q := hq.box h hG hq
  have shift := Le.entropy_scalar_mult hq.Z_is_equivalence.eqv hq.Z_is_equivalence.eqv (hq.mono h hG hq le_rfl fun _ _ => le_rfl) s.val
    (teichmuller_pair_is_unit 1)
  simp only [nsmul_eq_mul] at shift
  have swap := (pythagorean_indep_families ind (hq.Z_is_equivalence.valid_implies_well_formed _ h_basis_ext_2) (hq.Z_is_equivalence.valid_implies_well_formed _ h_basis_ext_2) (h_eq_q.Z_is_equivalence.valid_implies_well_formed _ h_basis_ext_2)
    (hq.Z_is_equivalence.eqv.span_implies h_basis_ext_2) (hq.Z_is_equivalence.eqv.span_implies h_basis_ext_2) (hq.Z_is_equivalence.eqv.span_implies h_indep_8) (power_series_homogenized_eval.Z_is_equivalence.eqv.span_implies h_indep_8)).2.2
  have e : u = scaled_grid_construction (fun E => q E ⊞₂ q E) (fun E => q E ⊞₂ c • G.up (j + 1) E) 1 s := by
    show (q (teichmuller_lift_zero_teichmuller_lift_aggregation p j) ⊞₂ q (teichmuller_lift_one_teichmuller_lift_aggregation p j)) ⊞₂ _ = _
    rw [← shift]
    exact swap
  obtain ⟨hu, hgr⟩ := lift_decomposition_orthogonal_lift_decomposition h hG h_eq_q (hq.box h hG power_series_homogenized_eval) 1 s
  rw [e, hgr, add_zero]
  exact ⟨modular_pair_constructions.relation_implies_membership_modular_pair_constructions hu, rfl⟩

theorem zmod_let_gamma (s : ZMod p) :
    let γ := (lo η l).toNNReal • interval_indicator_probabilistic_independence_bounds_3 η l
    dist (Z_F_family O γ 1 (exceptional_set_three_points p) s) (O.Z.F (γ + γ) (lifted_point_value j s) ⊞₂ O.Z.F γ (lifted_point_value j OnePoint.infty)) ^ 2 ≤
      2 * (η * l) ^ 2 * log_ratio_expr η := by
  intro γ
  have eta_pos := h.eta_pos
  have eta_lt_quarter := h.eta_lt_quarter
  have choice_q_H_pi_bound := h.height_one_inv_le_two
  have hγ : measurable_bdd_above_on_Ico p γ := (indicator_measure_property η l).smul _
  have ratio : 1 ≤ (1 + η / 2) / (1 - η / 4) := by rw [le_div_iff₀ (by linarith)]; linarith
  have w_is_grade_zero : 0 ≤ log_ratio_expr η := Real.log_nonneg ratio
  have hk : 2 * Real.exp (log_ratio_expr η) ≤ ((exceptional_set_three_points p).card : ℝ) * ((1 : ℝ≥0) : ℝ) := by
    rw [projective_line_card, log_ratio_expr, Real.exp_log (by linarith), NNReal.coe_one, mul_one, ← mul_div_assoc,
      div_le_iff₀ (by linarith)]
    push_cast
    linarith
  have e : ∀ μ, (γ μ : ℝ) = lo η l * (1 : ℝ≥0) * interval_indicator_probabilistic_independence_bounds_3 η l μ := fun μ => by
    simp [γ, Real.coe_toNNReal _ (lo_pos_and_le_upper h).le]
  have pa := fun μ => gamma_properties_under_bound h le_rfl hk e μ
  have bound : ∀ {a a' d}, d ≠ 0 → measurable_bdd_above_on_Ico p a → measurable_bdd_above_on_Ico p a' →
      (∀ μ, |(a μ : ℝ) - a' μ| = |(μ - lo η l) * (interval_indicator_probabilistic_independence_bounds_3 η l μ : ℝ)|) →
      dist (O.Z.F a d) (O.Z.F a' d) ^ 2 ≤ (η * l) ^ 2 * log_ratio_expr η := fun hd ha ha' eq => by
    have b := distance_upper_bound_orthogonal_lift_decomposition O.Z (O.measure_m_equals_opaque_constant h hG) h hd ha ha' (c := η * l)
      (mul_pos eta_pos (by linarith)).le fun μ _ => (eq μ).trans_le <| by
      by_cases hw : μ ∈ holds_for_small_eta η l
      · rw [indicator_function_on_set_equals_one hw, NNReal.coe_one, mul_one, mul_one, abs_of_nonneg (by linarith [hw.1])]
        linarith [hw.2, mul_pos eta_pos (by linarith : (0 : ℝ) < l),
          show hi_expand η l - lo η l = 3 * η * l / 4 by simp only [hi_expand, lo]; ring]
      · simp [indicator_function_off_set_equals_zero hw]
    simpa [mul_pow, Real.sq_sqrt w_is_grade_zero] using pow_le_pow_left₀ dist_nonneg b 2
  have hd := linear_indep_pair_under_involution (independence_of_family_from_finset (1 : transfer_structure_congruence p j)) (s : OnePoint (ZMod p))
  rw [zmod2_sign_decomposition_as_binary_convolution (O := O) hγ 1 (exceptional_set_three_points p) (fun μ _ => (pa μ).1) (s : OnePoint (ZMod p))]
  have lift_additivity_formula := orthogonal_decomposition_of_distance O.Z hd (iterate_preserves_property_orthogonal_lift_decomposition hγ (exceptional_set_three_points p).card) (transform_preserves_property_orthogonal_lift_decomposition hγ)
    (hγ.add hγ) hγ
  refine (le_of_eq lift_additivity_formula).trans
    ((add_le_add (bound (hd.ne_zero 0) (iterate_preserves_property_orthogonal_lift_decomposition hγ _) (hγ.add hγ) fun μ => ?_)
      (bound (hd.ne_zero 1) (transform_preserves_property_orthogonal_lift_decomposition hγ) hγ fun μ => ?_)).trans (le_of_eq (by ring)))
  · rw [(pa μ).2.1, Pi.add_apply, NNReal.coe_add, e μ, projective_line_card, ← abs_neg]
    congr 1
    push_cast
    ring
  · rw [(pa μ).2.2, e μ]
    congr 1
    push_cast
    ring

theorem lift_y_construction (hq : O.Lift (lo η l).toNNReal ((lo η l).toNNReal • interval_indicator_probabilistic_independence_bounds_3 η l) q) (s : ZMod p) :
    let y : divisibility_structure W (j + 1) := fun E => (lo η l).toNNReal • G.up (j + 1) E
    dist (limit_of_frobenius_twists p (three_point_finset p)
        (one_point_case_split_module_map_teichmuller (q (teichmuller_lift_zero_teichmuller_lift_aggregation p j)) (q (fun ω => teichmuller_lift_zero_teichmuller_lift_aggregation p j ω + teichmuller_lift_one_teichmuller_lift_aggregation p j ω) ⊞₂ y (teichmuller_lift_one_teichmuller_lift_aggregation p j)) (q (teichmuller_lift_one_teichmuller_lift_aggregation p j))) (proportional_entries_from p s))
      ((q (teichmuller_lift_zero_teichmuller_lift_aggregation p j) ⊞₂ q (teichmuller_lift_one_teichmuller_lift_aggregation p j)) ⊞₂ scaled_grid_construction q y 1 s) ^ 2 ≤ 2 * (η * l) ^ 2 * log_ratio_expr η := by
  intro y
  have hγ : measurable_bdd_above_on_Ico p ((lo η l).toNNReal • interval_indicator_probabilistic_independence_bounds_3 η l) := (indicator_measure_property η l).smul _
  obtain ⟨m₁, g₁⟩ := lift_construction_z h hG hq (s := proportional_entries_from p (s : OnePoint (ZMod p))) (Or.inr ⟨_, rfl⟩)
  obtain ⟨m₂, g₂⟩ := lift_construction_u h hG hq s
  rw [← O.O_dist_eq h hG m₁ m₂, g₁, g₂, tnf_eq]
  have T := sc_teichmuller_lift.iterate_R_ge_two O h hG 1
  rw [T.shift_preserves_distance_orthogonal_shift_algebra (Z_F_family_admissible (O := O) h hG hγ 1 (exceptional_set_three_points p) s) (T.relation_closed_under_addition
    (admissibility_of_Z_F O h hG 1 (hγ.add hγ) (group_homomorphism_evaluation_nonzero 1 (s : OnePoint (ZMod p))))
    (admissibility_of_Z_F O h hG 1 hγ (group_homomorphism_evaluation_nonzero 1 OnePoint.infty)))]
  exact zmod_let_gamma h hG s

end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.module_map_teichmuller.teichmuller_lift_aggregation
