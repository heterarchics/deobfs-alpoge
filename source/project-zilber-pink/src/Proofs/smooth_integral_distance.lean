module

public import Proofs.probabilistic_independence_bounds_7

public import Proofs.uniform_random_variable_equiv

namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.admissible_data_probabilistic_independence_bounds
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds.admissible_data_probabilistic_independence_bounds (X weight_inverse_exists)
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.admissible_data_probabilistic_independence_bounds
namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds (finprod_singleton basis_vector_is_finite_support)
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds
namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds
open _root_.entropy_decomposition_determinant _root_.entropy_decomposition_determinant.probabilistic_independence_bounds

open normed_smul_metric_space katet_metric_space scaled_grid_lattice digit_extraction_teichmuller_units

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {j : ℕ} {D : dense_data_structure W} {η l : ℝ} {G : divisibility_structure W j}

section section_name_52

variable {γ γ' : ℝ → ℝ≥0} {m : Measure ℝ} [IsFiniteMeasure m] (hm : m (Set.Ico 1 (p : ℝ))ᶜ = 0)

include hm

omit [Fact p.Prime] in
theorem measurable_bdd_above_on_Ico.smooth_function_integrable (hγ : measurable_bdd_above_on_Ico p γ) : Integrable (fun μ => (γ μ : ℝ)) m := by
  obtain ⟨C, hC⟩ := hγ.2
  exact Integrable.of_bound hγ.1.coe_nnreal_real.aestronglyMeasurable C
    ((show ∀ᵐ μ ∂m, μ ∈ Set.Ico 1 (p : ℝ) from hm).mono fun μ hμ => by simpa using hC ⟨μ, hμ, rfl⟩)

theorem measurable_bdd_above_on_Ico.sq_diff_integral_expansion_probabilistic_independence_bounds_3 (hγ : measurable_bdd_above_on_Ico p γ) (hγ' : measurable_bdd_above_on_Ico p γ') :
    ∫ μ, ((γ μ : ℝ) - γ' μ) ^ 2 ∂m =
    ∫ μ, (γ μ * γ μ : ℝ) ∂m + ∫ μ, (γ' μ * γ' μ : ℝ) ∂m - 2 * ∫ μ, (γ μ * γ' μ : ℝ) ∂m := by
  have i : ∀ {δ δ' : ℝ → ℝ≥0}, measurable_bdd_above_on_Ico p δ → measurable_bdd_above_on_Ico p δ' →
      Integrable (fun μ => (δ μ : ℝ) * δ' μ) m := fun h h' => by
    simpa using measurable_bdd_above_on_Ico.smooth_function_integrable hm (h.mul h')
  rw [← integral_add (i hγ hγ) (i hγ' hγ'), ← integral_const_mul, ← integral_sub]
  · congr 1 with μ; ring
  · exact (i hγ hγ).add (i hγ' hγ')
  · exact (i hγ hγ').const_mul 2

end section_name_52

namespace admissible_data_probabilistic_independence_bounds
open _root_.entropy_decomposition_determinant.probabilistic_independence_bounds.admissible_data_probabilistic_independence_bounds

variable {M : finite_strict_complete_distance.{0} (positive_valuation_set p)} (B : admissible_data_probabilistic_independence_bounds p M) {γ γ' : ℝ → ℝ≥0} (hγ : measurable_bdd_above_on_Ico p γ)
  (hγ' : measurable_bdd_above_on_Ico p γ')

theorem B_F_zero_is_zero {d} (hd : d ≠ 0) : B.F 0 d = 0 := by
  simpa [normed_smul_metric_space.zero_smul_eq_zero_normed_cone_structure_3] using B.f_map_smul (measurable_bdd_above_on_Ico.const 1) 0 hd

include hγ hγ'

theorem dist_B_F_sq_equals_integral {d} (hd : d ≠ 0) :
    dist (B.F γ d) (B.F γ' d) ^ 2 = ∫ μ, ((γ μ : ℝ) - γ' μ) ^ 2 ∂B.m := by
  rw [dist_sq_expansion_normed_cone_structure, ← norm_sq_eq_sq_norm, ← norm_sq_eq_sq_norm, B.f_f_inner_product hγ hγ hd, B.f_f_inner_product hγ' hγ' hd, B.f_f_inner_product hγ hγ' hd,
    measurable_bdd_above_on_Ico.sq_diff_integral_expansion_probabilistic_independence_bounds_3 B.measure_complement_ico_zero hγ hγ']

end admissible_data_probabilistic_independence_bounds

theorem digit_extraction_teichmuller_units.linear_independent_single_plus_c_single (c : ZMod p) : LinearIndependent (ZMod p)
    ![(Finsupp.single 0 1 + c • Finsupp.single 1 1 : finsupp_zmod_p p), Finsupp.single 1 1] := by
  refine LinearIndependent.pair_iff.2 fun s t hst => ?_
  have h0 := congrArg (fun f => f 0) hst; have h1 := congrArg (fun f => f 1) hst
  simp at h0 h1
  exact ⟨h0, by simpa [h0] using h1⟩

theorem admissible_data_probabilistic_independence_bounds.B_F_dom_subtraction {M : finite_strict_complete_distance.{0} (positive_valuation_set p)} (B : admissible_data_probabilistic_independence_bounds p M) {γ γ' : ℝ → ℝ≥0} (hγ : measurable_bdd_above_on_Ico p γ)
    (hγ' : measurable_bdd_above_on_Ico p γ') (le : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ μ ≤ γ' μ) :
    B.F γ (Finsupp.single 0 1 + Finsupp.single 1 1) ⊞₂ B.F γ' (Finsupp.single 1 1) =
      B.F γ (Finsupp.single 0 1) ⊞₂ B.F γ' (Finsupp.single 1 1) := by
  set a : finsupp_zmod_p p := Finsupp.single 0 1
  set b : finsupp_zmod_p p := Finsupp.single 1 1
  have e1 : b ≠ 0 := by simp [b]
  have hδ := hγ'.sub_2 hγ.1
  have eq : B.F γ' b = B.F γ b ⊞₂ B.F (γ' - γ) b := by
    rw [← B.f_map_add hγ hδ e1]
    exact B.B_F_congr_on_Ico hγ' (hγ.add hδ) ((show ∀ᵐ μ ∂B.m, μ ∈ Set.Ico 1 (p : ℝ) from B.measure_complement_ico_zero).mono
      fun μ hμ => by simp [add_tsub_cancel_of_le (le μ hμ)]) e1
  have fin : is_nonzero_vanishing_eventually p (dual_eval_map p 1 - dual_eval_map p 0) :=
    ⟨fun h0 => by simpa [e, dual_eval_map] using LinearMap.congr_fun h0 (e p 1),
      (eventually_gt_atTop 1).mono fun m hm => by simp [show 1 ≠ m by omega, show 0 ≠ m by omega]⟩
  obtain ⟨K, f, k, -⟩ := B.flat_commutes_with_sumSumSumComm ![a + b, b]
    ![dual_eval_map p 0, dual_eval_map p 1 - dual_eval_map p 0] (fun α => by fin_cases α <;> simp [basis_vector_is_finite_support, fin])
    fun α β => by fin_cases α <;> fin_cases β <;> simp [dual_eval_map, a, b]
  obtain ⟨K', f', k', -⟩ := B.flat_commutes_with_sumSumSumComm ![a, b]
    ![dual_eval_map p 0, dual_eval_map p 1] (fun α => by fin_cases α <;> simp [basis_vector_is_finite_support])
    fun α β => by fin_cases α <;> fin_cases β <;> simp [dual_eval_map, a, b]
  rw [eq, ← f.shift_associativity (show B.F γ (a + b) ∈ K from (k γ 0 hγ).1)
    (show B.F γ b ∈ K from (k γ 1 hγ).1)
    (show B.F (γ' - γ) b ∈ K from (k _ 1 hδ).1),
    B.f_add_indep_swap hγ (by simpa [a, b] using linear_independent_single_plus_c_single (p := p) 1),
    f'.shift_associativity (show B.F γ a ∈ K' from (k' γ 0 hγ).1)
      (show B.F γ b ∈ K' from (k' γ 1 hγ).1)
      (show B.F (γ' - γ) b ∈ K' from (k' _ 1 hδ).1)]

private theorem row_update_single {X : Type} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X] {n n' x y : X}
    (h : n ⊞₂ n' = 0) (hx : normed_smul_metric_space.valid_params_probabilistic_independence_bounds n n' x) (hy : normed_smul_metric_space.valid_params_probabilistic_independence_bounds n n' y) (hx0 : fin_sum_inclusion n x = 0)
    (hy0 : fin_sum_inclusion n y = 0) (a b : ℝ≥0) :
    fin_sum_inclusion (a • n ⊞₂ x) (b • n ⊞₂ y) = a * b * fin_sum_inclusion n n + fin_sum_inclusion x y ∧
      (a • n ⊞₂ x) ⊞₂ (b • n ⊞₂ y) = (a + b) • n ⊞₂ (x ⊞₂ y) := by
  have hn := zero_mem_congruence_set_proved h
  have combined_property_of_iterated_f := ((hn.smul a).box h hx).relation_smul_left b
  refine ⟨?_, ?_⟩
  · rw [op_commutativity (b • n), valid_params_probabilistic_independence_bounds.additive_pairing (antipodal_smul h b) (hy.relation_smul_left b) combined_property_of_iterated_f, hermitian_trace_form_symmetric _ y,
      hermitian_trace_form_symmetric _ (b • n), op_commutativity (a • n),
      valid_params_probabilistic_independence_bounds.additive_pairing (antipodal_smul h a) (hx.relation_smul_left a) (hy.relation_smul_left a),
      valid_params_probabilistic_independence_bounds.additive_pairing (antipodal_smul h a) (hx.relation_smul_left a) ((hn.smul b).relation_smul_left a)]
    simp only [inner_smul_left_nnreal, inner_smul_right_normed_cone_structure]
    rw [hermitian_trace_form_symmetric y n, hy0, hx0, hermitian_trace_form_symmetric y x]
    ring
  · rw [op_commutativity (b • n) y, ← valid_params_probabilistic_independence_bounds.shift_associativity (antipodal_smul h b) combined_property_of_iterated_f (hy.relation_smul_left b), op_commutativity (a • n) x,
      op_commutativity (x ⊞₂ a • n) y, ← valid_params_probabilistic_independence_bounds.shift_associativity (antipodal_smul h a) (hy.relation_smul_left a) (hx.relation_smul_left a),
      (valid_params_probabilistic_independence_bounds.scalar_multiple_compatibility h (hy.box h hx) a b).1, op_commutativity (y ⊞₂ x), op_commutativity y x]

private theorem smul_add_distrib_orthogonal {X : Type} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X] {n n' x y : X}
    (h : n ⊞₂ n' = 0) (hx : normed_smul_metric_space.valid_params_probabilistic_independence_bounds n n' x) (hy : normed_smul_metric_space.valid_params_probabilistic_independence_bounds n n' y) (hx0 : fin_sum_inclusion n x = 0)
    (hy0 : fin_sum_inclusion n y = 0) (a : ℝ≥0) : (a • n ⊞₂ x) ⊞₂ y = a • n ⊞₂ (x ⊞₂ y) := by
  simpa [normed_smul_metric_space.zero_smul_eq_zero_normed_cone_structure_3] using (row_update_single h hx hy hx0 hy0 a 0).2

namespace valuation_lift_structure

variable [W.IsDense] (O : valuation_lift_structure D η l G) (h : valid_params_probabilistic_independence_bounds p η l) (hG : good_function_structure_probabilistic_independence_bounds D η l j G) {g : transfer_structure_congruence p j}

def is_orthogonal_family (g : transfer_structure_congruence p j) (y : O.T.N.F) : Prop :=
  ∀ i, normed_smul_metric_space.valid_params_probabilistic_independence_bounds (O.G' (apply_group_element_at_index g i)) (O.low_truncation_spectral_lift_constructions g i) y ∧ fin_sum_inclusion (O.G' (apply_group_element_at_index g i)) y = 0

omit [W.IsDense] in
theorem O_map_smul (c : ℝ≥0) (u : W.M.F) : O.to_onnf_abbrev (c • u) = c • O.to_onnf_abbrev u := O.T.O_map_smul c u

include h hG

section closure_approximable_set

variable {u u' : W.M.F} (hu : u ∈ closure_approximable_set G g) (hu' : u' ∈ closure_approximable_set G g)

include hu hu'

theorem O_map_add : O.to_onnf_abbrev (u ⊞₂ u') = O.to_onnf_abbrev u ⊞₂ O.to_onnf_abbrev u' := (box_map_isometry_preserves_structure h hG O.T hu hu').2.1

theorem O_preserves_dist : fin_sum_inclusion (O.to_onnf_abbrev u) (O.to_onnf_abbrev u') = fin_sum_inclusion u u' := (box_map_isometry_preserves_structure h hG O.T hu hu').2.2

theorem O_dist_eq : dist (O.to_onnf_abbrev u) (O.to_onnf_abbrev u') = dist u u' := (box_map_isometry_preserves_structure h hG O.T hu hu').1

theorem O_injective (e : O.to_onnf_abbrev u = O.to_onnf_abbrev u') : u = u' := by
  rw [← dist_eq_zero, ← O.O_dist_eq h hG hu hu', e, dist_self]

end closure_approximable_set

omit O in
theorem G_up_self_dist {L : saturation_set → ZMod (p ^ (j + 1))} (hL : proper_analytic_action_data L) :
    fin_sum_inclusion (G.up (j + 1) L) (G.up (j + 1) L) = j * log_ratio_expr η := by
  rw [norm_sq_eq_sq_norm, divisibility_structure.up, hG.norm_sq_of_G_eq_j_times_v h (hL.comp (reduction_injective_probabilistic_independence_bounds j.le_succ))]

omit O in
theorem G_up_lift (g : transfer_structure_congruence p j) (i : ℕ) :
    eventually_approximation_probabilistic_independence_bounds G g (Finsupp.single i (1 : ℝ≥0)) (G.up (j + 1) (lift_to_zmod_p_pow (apply_group_element_at_index g i))) := by
  simpa using (single_element_decomposition h hG g i 1).2

omit O in
theorem W_lift (g : transfer_structure_congruence p j) (i : ℕ) :
    eventually_approximation_probabilistic_independence_bounds G g (Finsupp.single i (1 : ℝ≥0)) (gamma_condition W (lift_to_zmod_p_pow (apply_group_element_at_index g i))) := by
  simpa [mf_from_embedding_finsupp, finprod_singleton, (is_property_of_construction g i).top, tag_of, Real.toNNReal_of_nonpos, normed_smul_metric_space.zero_smul_eq_zero_normed_cone_structure_3]
    using canonical_lift_is_in_box h hG g (Finsupp.single i 1)

theorem g_prime_self_inner_product (g : transfer_structure_congruence p j) (i : ℕ) : fin_sum_inclusion (O.G' (apply_group_element_at_index g i)) (O.G' (apply_group_element_at_index g i)) = j * log_ratio_expr η := by
  rw [norm_sq_eq_sq_norm, O.quadratic_form_invariant_under_O, ← norm_sq_eq_sq_norm, G_up_self_dist h hG (teichmuller_lift_component_is_unit g i)]

private theorem distinct_generators_orthogonal {g : transfer_structure_congruence p j} {k i : ℕ} (hk : k ≠ i) :
    normed_smul_metric_space.valid_params_probabilistic_independence_bounds (O.G' (apply_group_element_at_index g i)) (O.low_truncation_spectral_lift_constructions g i) (O.G' (apply_group_element_at_index g k)) ∧
      fin_sum_inclusion (O.G' (apply_group_element_at_index g i)) (O.G' (apply_group_element_at_index g k)) = 0 := by
  obtain ⟨weight_inverse_exists, off⟩ := O.relation_and_orthogonality_of_G_prime h hG g i
  obtain ⟨iterate_f_bound, e⟩ := off _ ((hG.G_up_properties h j.le_succ).1.eqv.equiv_dense_separation g hk.symm)
  exact ⟨(weight_inverse_exists.bilinear_form_tau_equivalence _).1 iterate_f_bound, e⟩

theorem z_construction_satisfies_condition (g : transfer_structure_congruence p j) {γ} (hγ : measurable_bdd_above_on_Ico p γ) {d} (hd : d ≠ 0) : O.is_orthogonal_family g (O.Z.F γ d) := by
  intro i
  obtain ⟨weight_inverse_exists, -⟩ := O.relation_and_orthogonality_of_G_prime h hG g i
  obtain ⟨k, e⟩ := O.valuation_zero_on_filtration h hG hγ g i hd
  have par : normed_smul_metric_space.valid_params_probabilistic_independence_bounds _ _ _ := (weight_inverse_exists.bilinear_form_tau_equivalence _).1 k
  exact ⟨par, by rw [normed_smul_metric_space.valid_params_probabilistic_independence_bounds, hermitian_trace_form_symmetric _ (O.low_truncation_spectral_lift_constructions g i), e, add_zero] at par; rwa [hermitian_trace_form_symmetric]⟩

theorem set_nonempty_spectral_lift_constructions (g : transfer_structure_congruence p j) : convex_cone_with_addition {y | O.is_orthogonal_family g y} := by
  have weight_inverse_exists := O.relation_G_prime_and h hG g
  exact ⟨fun i => ⟨relation_at_zero _ _, inner_zero_right_normed_cone_structure_3 _⟩,
    fun c y hy i => ⟨(hy i).1.smul c, by rw [inner_smul_right_normed_cone_structure, (hy i).2, mul_zero]⟩,
    fun y hy y' hy' i => ⟨(hy i).1.box (weight_inverse_exists i) (hy' i).1, by
      rw [valid_params_probabilistic_independence_bounds.bilinear_addition_formula (weight_inverse_exists i) (hy i).1 (hy' i).1, (hy i).2, (hy' i).2, add_zero]⟩⟩

theorem inner_product_decomposition_spectral_lift_constructions {y y' : O.T.N.F} (hy : O.is_orthogonal_family g y) (hy' : O.is_orthogonal_family g y') (a b a' b' : ℝ≥0) :
    let x := a • O.G' (apply_group_element_at_index g 0) ⊞₂ b • O.G' (apply_group_element_at_index g 1)
    let x' := a' • O.G' (apply_group_element_at_index g 0) ⊞₂ b' • O.G' (apply_group_element_at_index g 1)
    fin_sum_inclusion (x ⊞₂ y) (x' ⊞₂ y') = fin_sum_inclusion x x' + fin_sum_inclusion y y' ∧
      (x ⊞₂ y) ⊞₂ (x' ⊞₂ y') = (x ⊞₂ x') ⊞₂ (y ⊞₂ y') := by
  dsimp only
  have orthogonal_pair_l : O.G' (apply_group_element_at_index g 0) ⊞₂ O.low_truncation_spectral_lift_constructions g 0 = 0 := O.relation_G_prime_and h hG g 0
  have q := O.distinct_generators_orthogonal h hG (g := g) one_ne_zero
  have z : ∀ c : ℝ≥0, fin_sum_inclusion (O.G' (apply_group_element_at_index g 0)) (c • O.G' (apply_group_element_at_index g 1)) = 0 := fun c => by
    rw [inner_smul_right_normed_cone_structure, q.2, mul_zero]
  have P : ∀ c {w}, normed_smul_metric_space.valid_params_probabilistic_independence_bounds (O.G' (apply_group_element_at_index g 0)) (O.low_truncation_spectral_lift_constructions g 0) w → fin_sum_inclusion (O.G' (apply_group_element_at_index g 0)) w = 0 →
      normed_smul_metric_space.valid_params_probabilistic_independence_bounds (O.G' (apply_group_element_at_index g 0)) (O.low_truncation_spectral_lift_constructions g 0) (c • O.G' (apply_group_element_at_index g 1) ⊞₂ w) ∧
        fin_sum_inclusion (O.G' (apply_group_element_at_index g 0)) (c • O.G' (apply_group_element_at_index g 1) ⊞₂ w) = 0 := fun c w hw hw0 =>
    ⟨(q.1.smul c).box orthogonal_pair_l hw, by rw [valid_params_probabilistic_independence_bounds.bilinear_addition_formula orthogonal_pair_l (q.1.smul c) hw, z, hw0, add_zero]⟩
  have Y := P b (hy 0).1 (hy 0).2
  have Y' := P b' (hy' 0).1 (hy' 0).2
  have l₀ := row_update_single orthogonal_pair_l Y.1 Y'.1 Y.2 Y'.2 a a'
  have l₁ := row_update_single (O.relation_G_prime_and h hG g 1) (hy 1).1 (hy' 1).1 (hy 1).2 (hy' 1).2 b b'
  have lx := row_update_single orthogonal_pair_l (q.1.smul b) (q.1.smul b') (z b) (z b') a a'
  rw [smul_add_distrib_orthogonal orthogonal_pair_l (q.1.smul b) (hy 0).1 (z b) (hy 0).2,
    smul_add_distrib_orthogonal orthogonal_pair_l (q.1.smul b') (hy' 0).1 (z b') (hy' 0).2]
  refine ⟨by rw [l₀.1, l₁.1, lx.1, inner_smul_left_nnreal, inner_smul_right_normed_cone_structure]; ring, ?_⟩
  rw [l₀.2, l₁.2, lx.2, op_smul_add, smul_add_distrib_orthogonal orthogonal_pair_l (q.1.smul _) ((hy 0).1.box orthogonal_pair_l (hy' 0).1) (z _)
    (by rw [valid_params_probabilistic_independence_bounds.bilinear_addition_formula orthogonal_pair_l (hy 0).1 (hy' 0).1, (hy 0).2, (hy' 0).2, add_zero])]

theorem inner_product_and_addition_formula {y y' : O.T.N.F} (hy : O.is_orthogonal_family g y) (hy' : O.is_orthogonal_family g y') (a a' : ℝ≥0) :
    fin_sum_inclusion (a • O.G' (apply_group_element_at_index g 0) ⊞₂ y) (a' • O.G' (apply_group_element_at_index g 0) ⊞₂ y') = a * a' * (j * log_ratio_expr η) + fin_sum_inclusion y y' ∧
    (a • O.G' (apply_group_element_at_index g 0) ⊞₂ y) ⊞₂ (a' • O.G' (apply_group_element_at_index g 0) ⊞₂ y') =
      (a + a') • O.G' (apply_group_element_at_index g 0) ⊞₂ (y ⊞₂ y') := by
  obtain ⟨e₁, e₂⟩ := O.inner_product_decomposition_spectral_lift_constructions h hG hy hy' a 0 a' 0
  simp only [normed_smul_metric_space.zero_smul_eq_zero_normed_cone_structure_3, op_zero_right, inner_smul_left_nnreal, inner_smul_right_normed_cone_structure, op_smul_add,
    O.g_prime_self_inner_product h hG] at e₁ e₂
  exact ⟨by rw [e₁]; ring, e₂⟩

theorem cross_index_addition_formula {y y' : O.T.N.F} (hy : O.is_orthogonal_family g y) (hy' : O.is_orthogonal_family g y') (a b : ℝ≥0) :
    (a • O.G' (apply_group_element_at_index g 0) ⊞₂ y) ⊞₂ (b • O.G' (apply_group_element_at_index g 1) ⊞₂ y') =
      (a • O.G' (apply_group_element_at_index g 0) ⊞₂ b • O.G' (apply_group_element_at_index g 1)) ⊞₂ (y ⊞₂ y') := by
  simpa [normed_smul_metric_space.zero_smul_eq_zero_normed_cone_structure_3] using (O.inner_product_decomposition_spectral_lift_constructions h hG hy hy' a 0 0 b).2

end valuation_lift_structure

end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds
