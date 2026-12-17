import Proofs.sieve_bilinear_implication
import Proofs.q_power_monotonicity
import Proofs.axiom_conjunction_holds

section

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space
open bounded_height_framework.E (integer_valued_function realizes_L twisted_all_steps_in_complement transformed_process)
open bounded_height_framework.E.ultrafilter_data (canonical_choice separates_points_by_algebra_maps indicator_at_offset)
open bounded_height_framework.G (partition_block is_norm_on_R2)

variable {A : masking_structure} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : growth_data_sorting_network_permutation_bounds A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}

omit [DecidableEq ι] in
private theorem injection_from_false_to_sum_inr (hR : decomposition_structure_properties K dep τ) :
    separates_points_by_algebra_maps (fun β : partition_block dep => pair_def K dep τ (β, false)) fun β => (Sum.inr (β, true) : connected_decomposition_group_action K dep) := by
  refine ⟨fun β β' h => congrArg Prod.fst (hR.fin3_embedding_injective h), fun β β' => ?_⟩
  change index_split_def K dep β (threshold_count K τ (G.partition_block.fst_2 β)) ≠ _
  exact hR.h_no_split_inr β β' _

omit [DecidableEq ι] in
private theorem evaluation_agreement_on_sum_components (hR : decomposition_structure_properties K dep τ) (ω : ι → ℝ≥0) (β : partition_block dep)
    (h : ω (G.partition_block.fst_2 β) = τ (G.partition_block.fst_2 β)) :
    (fun j => (index_two K dep τ + coefficient_extended_true K dep τ ω) (pair_def K dep τ (β, false), j)) =
      fun j => (index_two K dep τ + coefficient_extended_true K dep τ ω) (Sum.inr (β, true), j) := by
  funext j
  have h₁ : coefficient_extended_true K dep τ ω (pair_def K dep τ (β, false), j) = 0 := (hR.coeff_extended_eq_true ω).1 (β, false) j
  change index_two K dep τ (pair_def K dep τ (β, false), j) + coefficient_extended_true K dep τ ω (pair_def K dep τ (β, false), j) =
    0 + sc_nnreal K dep τ ω ((β, true), j)
  rw [h₁, hR.opaque_zero_le β j]
  simp [sc_nnreal, h]

theorem structural_property_holds : prop_implication_chain_a_sieve_bilinear_intersection_axioms := by
  intro filtration_from_base prop_d_main_chain prop_e_bilinear h_sieve_axioms prop_i_approx_dist A n ι _ _ K dep τ hK hS R q m hg ω z g hz hoff
  have hR := filtration_from_base K dep τ hK hS
  have L := prop_d_main_chain K hK R.Z (K.prodLift_x (connected_decomposition_group_action K dep))
  have height_bound_bilinear := (prop_e_bilinear K).1 (connected_decomposition_group_action K dep)
  have hloc := R.indexed_family_indep.1
  have h2 : 1 + 1 ≤ K.Q ^ 60 :=
    le_trans (by norm_num) (le_trans hK.q_lower_bound (Nat.le_self_pow (by norm_num) _))
  have reduction_coordinate_height_dichotomy : 3 + 3 ≤ K.Q ^ 59 :=
    le_trans (by norm_num) (le_trans hK.q_lower_bound (Nat.le_self_pow (by norm_num) _))
  set top : partition_block dep → connected_decomposition_group_action K dep := fun β => pair_def K dep τ (β, false)
  set bot : partition_block dep → connected_decomposition_group_action K dep := fun β => Sum.inr (β, true)
  have hsep : separates_points_by_algebra_maps top bot := injection_from_false_to_sum_inr hR
  have h_index_eq : ∀ β, has_int_sieve_bilinear_intersection_axioms_3.int (top β) = false ∧ has_int_sieve_bilinear_intersection_axioms_3.int (bot β) = true :=
    fun β => ⟨hR.kind.2 (β, false), rfl⟩
  have h_bounded_support : K.circuit_decomposition_def R.Z (K.prodLift_x _) (index_two K dep τ + coefficient_extended_true K dep τ ω) (R.y₀ ⊞₂ R.Θ ω)
      (K.scaled_lambda 60 + K.scaled_lambda 60 + 1) 100 (1 + 1 + 1) :=
    L.box _ _ _ _ _ _ _ _ _ R.lie_algebra_data_3 (R.lie_algebra_bound ω) h2
  have w_lie_algebra_data : K.circuit_decomposition_def R.Z (extend_weight_by_correction top bot (fun _ => (0 : A.computable_with_exp_bound)) (K.prodLift_x _)) (index_two K dep τ + coefficient_extended_true K dep τ ω)
      (R.y₀ ⊞₂ R.Θ ω) (K.scaled_lambda 60 + K.scaled_lambda 60 + 1) (99 + 1) (1 + 1 + 1) :=
    (L.shear_map top bot _ _ _ _ _ _ hsep fun _ => Or.inl rfl).2 h_bounded_support
  have pullback_pos_def_instance := (height_bound_bilinear.shear_map top bot (fun β => z (G.partition_block.fst_2 β)) hsep).2.2 h_index_eq fun _ => 0
  have h_y_bound : twisted_all_steps_in_complement (transformed_process g R.Z) (canonical_choice (build_index_map K dep τ z) R.Z) (((1 : ℕ) : ℝ) * K.π) := by
    rwa [Nat.cast_one, one_mul]
  have L₀ := prop_d_main_chain K hK R.Z (extend_weight_by_correction top bot (fun _ => (0 : A.computable_with_exp_bound)) (K.prodLift_x (connected_decomposition_group_action K dep)))
  have int_to_zmod_reduction := L₀.carry R.Z (build_index_map K dep τ z) _ g _ _ _ 99 1 _ hloc h_y_bound pullback_pos_def_instance w_lie_algebra_data
  have derivation_int_unique : K.circuit_decomposition_def R.Z (K.prodLift_x _) (index_two K dep τ + coefficient_extended_true K dep τ ω) (g • (R.y₀ ⊞₂ R.Θ ω))
      (K.scaled_lambda 60 + K.scaled_lambda 60 + 1) 99 (1 + 1 + 1) := by
    refine (L.shear_map top bot _ _ _ _ _ _ hsep fun β => ?_).1 int_to_zmod_reduction
    by_cases h : ω (G.partition_block.fst_2 β) = τ (G.partition_block.fst_2 β)
    · refine Or.inr fun l => le_of_eq ?_
      exact congrArg (fun f => tag_of f l) (evaluation_agreement_on_sum_components hR ω β h)
    · refine Or.inl ?_
      simp [hz _ h, growth_data_sorting_network_permutation_bounds.val]
  have flat_case_split : K.S.good_tuple_structure_truncated_gauge_approximation R.Z ((10 : ℕ) * K.π) :=
    ((h_sieve_axioms K hK).2 R.Z (S_bound K dep) R.indexed_family_indep hR.card.1).1 (fun α => (hR.size α).2) 10 (by norm_num)
  have hd := prop_i_approx_dist K hK R.Z _ _ _ _ _ _ _ 99 100 _ _ flat_case_split derivation_int_unique h_bounded_support (by norm_num) (by norm_num) reduction_coordinate_height_dichotomy
  have one_le := hK.w_ge_one_bounded (i := 60) (by norm_num)
  have diagonal_neg_x : dist (g • (R.y₀ ⊞₂ R.Θ ω)) (R.y₀ ⊞₂ R.Θ ω) ≤ 7 * K.scaled_lambda 60 := by
    have := (abs_le.1 hd.1).2
    rw [hd.2.2.2.2, sub_zero] at this
    linarith
  have hν : dist (g • R.step_matrix_sub q m ω) (R.step_matrix_sub q m ω) ≤ m * (7 * K.scaled_lambda 60) := by
    unfold construction_data_main_estimates_and_descent.step_matrix_sub
    rw [← (A.embed_equivariant q g ((m : ℝ≥0) • (R.y₀ ⊞₂ R.Θ ω)) 0 chain_of_boxes.o).1]
    refine ((A.prime_subgroup q).embed_is_lipschitz _ _).trans ?_
    rw [admissible_structure_entropy_decomposition_determinant.action_commutes_with_smul, ← admissible_structure_entropy_decomposition_determinant.admissible_smul_unfold, normed_smul_metric_space.dist_smul_eq_smul_dist_normed_cone_structure, NNReal.coe_natCast]
    exact mul_le_mul_of_nonneg_left diagonal_neg_x (Nat.cast_nonneg m)
  have nonvanishing_log_representation : 0 ≤ Real.log (q : ℕ) := Real.log_nonneg (by exact_mod_cast q.2.one_lt.le)
  have h_support_finite_2 : m * Real.log (q : ℕ) ≤ K.L := hg.hi.trans (by linarith [hK.root_in_subfield.1])
  have hfin : K.L * (7 * K.scaled_lambda 60) ≤ K.scaled_lambda 10 * K.J := by
    have e₁ := hK.w_strict_shrink (i := 10) (j := 73) (by norm_num)
    have e₂ := hK.w_pos 73
    have e₃ := growth_data_sorting_network_permutation_bounds.parameter_bounds_structure.L_w_shift_by_13 (K := K) 60
    have left_kernel_of_one_minus_eps := hK.j_positive
    calc K.L * (7 * K.scaled_lambda 60) = 7 * (K.scaled_lambda 73 * K.J) := by rw [← e₃]; ring
      _ ≤ 100 * K.scaled_lambda 73 * K.J := by nlinarith
      _ ≤ K.scaled_lambda 10 * K.J := mul_le_mul_of_nonneg_right e₁ left_kernel_of_one_minus_eps.le
  calc Real.log (q : ℕ) * dist (g • R.step_matrix_sub q m ω) (R.step_matrix_sub q m ω)
      ≤ Real.log (q : ℕ) * (m * (7 * K.scaled_lambda 60)) := mul_le_mul_of_nonneg_left hν nonvanishing_log_representation
    _ = (m * Real.log (q : ℕ)) * (7 * K.scaled_lambda 60) := by ring
    _ ≤ K.L * (7 * K.scaled_lambda 60) := mul_le_mul_of_nonneg_right h_support_finite_2 (by linarith)
    _ ≤ K.scaled_lambda 10 * K.J := hfin

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions
open bounded_height_framework.E (integer_valued_function twisted_all_steps_in_complement transformed_process)
open bounded_height_framework.E.ultrafilter_data (canonical_choice separates_points_by_algebra_maps)
open bounded_height_framework.G (partition_block is_norm_on_R2)

variable {A : masking_structure} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : growth_data_sorting_network_permutation_bounds A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}

private theorem valuation_log_bound_main_estimates_and_descent (hN : K.parameter_bounds_structure) (hS : monomial_kind K dep τ) (hR : decomposition_structure_properties K dep τ)
    {R : construction_data_main_estimates_and_descent K dep τ} {q : Nat.Primes} {m : ℕ} (hg : good_function_structure_probabilistic_independence_bounds R q m) (l : ι) :
    τ l * K.J ≤ (m * threshold_count K τ l : ℕ) * Real.log (q : ℕ) ∧
      (m * threshold_count K τ l : ℕ) * Real.log (q : ℕ) ≤ 2 * K.J := by
  obtain ⟨-, -, h3, h4⟩ := hR.ideal_span_implies_ker_membership l
  have hcast : ((m * threshold_count K τ l : ℕ) : ℝ) * Real.log (q : ℕ) =
      (threshold_count K τ l : ℝ) * ((m : ℝ) * Real.log (q : ℕ)) := by
    push_cast; ring
  rw [hcast]
  have hlo := hg.lo
  have hhi := hg.hi
  have h_weight_eq := hN.root_in_subfield.1
  have hp : (100 : ℝ) ≤ (K.Q : ℝ) ^ 13 := by
    simpa using hN.hundred_times_pow_Q_le_pow_Q (i := 0) (j := 13) (by norm_num)
  have hpL : (K.Q : ℝ) ^ 13 * K.L = K.J := hN.q_pow_thirteen_times_l_equals_j
  have hb : (K.Q : ℝ) ^ 13 * (K.J / (K.Q : ℝ) ^ 60) = K.J / (K.Q : ℝ) ^ 47 :=
    hN.pow_Q_shift_div K.J (by norm_num)
  have hb2 : 100 * (K.J / (K.Q : ℝ) ^ 47) ≤ K.L :=
    hN.div_pow_Q_antitone hN.j_positive.le (i := 13) (j := 47) (by norm_num)
  have ha0 : 0 ≤ K.J / (K.Q : ℝ) ^ 60 := div_nonneg hN.j_positive.le (hN.q_pow_pos 60).le
  have l_pos : 0 ≤ K.L := hN.L_pos.le
  have height_of_finite_family_nonneg : (0 : ℝ) ≤ τ l := (τ l).coe_nonneg
  have height_eq_one_when_in_ring : (τ l : ℝ) ≤ 1 := by exact_mod_cast hS.tau l
  have h_threshold_count_nonneg : (0 : ℝ) ≤ threshold_count K τ l := Nat.cast_nonneg _
  generalize K.J / (K.Q : ℝ) ^ 60 = a at *
  generalize K.J / (K.Q : ℝ) ^ 47 = b at *
  generalize (K.Q : ℝ) ^ 13 = p at *
  generalize (m : ℝ) * Real.log (q : ℕ) = x at *
  generalize (threshold_count K τ l : ℝ) = r at *
  generalize (τ l : ℝ) = t at *
  have corollary_Q : 0 ≤ b := by rw [← hb]; exact mul_nonneg (by linarith) ha0
  have hab : a ≤ b := by rw [← hb]; exact le_mul_of_one_le_left ha0 (by linarith)
  have h_analytic_on_ball : 0 ≤ K.L - a := by linarith
  constructor
  · have e1 : t * (p * K.L) = t * K.J := by rw [hpL]
    have e2 : t * (p * a) = t * b := by rw [hb]
    nlinarith [mul_le_mul_of_nonneg_left hlo h_threshold_count_nonneg, mul_le_mul_of_nonneg_right h3 h_analytic_on_ball,
      mul_le_of_le_one_left corollary_Q height_eq_one_when_in_ring]
  · have htp : t * p ≤ p := mul_le_of_le_one_left (by linarith) height_eq_one_when_in_ring
    have hxL : x ≤ K.L := by linarith
    nlinarith [mul_le_mul_of_nonneg_left hxL h_threshold_count_nonneg,
      mul_le_mul_of_nonneg_right (h4.trans (by linarith) : r ≤ p + 2) l_pos,
      mul_le_mul_of_nonneg_right hp l_pos]

omit [DecidableEq ι] in
private theorem injection_into_extended_index_set (hR : decomposition_structure_properties K dep τ) :
    separates_points_by_algebra_maps (fun β : partition_block dep => pair_def K dep τ (β, false)) fun β => (Sum.inr (β, true) : connected_decomposition_group_action K dep) := by
  refine ⟨fun β β' h => (Prod.mk.inj (hR.fin3_embedding_injective h)).1, fun β β' h => ?_⟩
  exact Bool.false_ne_true (Prod.mk.inj (hR.fin3_embedding_injective
    (show pair_def K dep τ (β, false) = pair_def K dep τ (β', true) from h))).2

private theorem exponential_bound_on_coefficients (hN : K.parameter_bounds_structure) (hR : decomposition_structure_properties K dep τ) {R : construction_data_main_estimates_and_descent K dep τ}
    {q : Nat.Primes} {m : ℕ} (hg : good_function_structure_probabilistic_independence_bounds R q m) {z : ι → K.C → ℤ}
    (hz : coefficient_growth_bound_sieve_bilinear_intersection_axioms K q (fun l => m * threshold_count K τ l) 2 z) (β : partition_block dep) (I : K.C) :
    |(z (G.partition_block.fst_2 β) I : ℝ)| * Real.exp (S_bound K dep (Sum.inr (β, true)) + 2 * K.x * K.r + K.growth_rate_param) ≤
      Real.exp (S_bound K dep (pair_def K dep τ (β, false))) := by
  have hX : S_bound K dep (Sum.inr (β, true)) = K.growth_rate_param := rfl
  have hW : S_bound K dep (pair_def K dep τ (β, false)) = K.bound_value + (threshold_count K τ (G.partition_block.fst_2 β) : ℕ) * K.L :=
    hR.weight_formula β _ (hR.ideal_span_implies_ker_membership _).2.1
  rw [hX, hW]
  have hq : (0 : ℝ) < ((q : ℕ) : ℝ) := Nat.cast_pos.2 q.2.pos
  have h_weight_eq := hN.root_in_subfield.1
  have hzs := hN.root_in_subfield.2.2.2.1
  have hhi := hg.hi
  have hr0 : (0 : ℝ) ≤ (threshold_count K τ (G.partition_block.fst_2 β) : ℕ) := Nat.cast_nonneg _
  have house_pow_le_pow_house : ((q : ℕ) : ℝ) ^ (m * threshold_count K τ (G.partition_block.fst_2 β)) ≤
      Real.exp ((threshold_count K τ (G.partition_block.fst_2 β) : ℕ) * K.L) := by
    rw [← Real.exp_log (pow_pos hq _), Real.log_pow, Real.exp_le_exp]
    push_cast
    have h1 : (threshold_count K τ (G.partition_block.fst_2 β) : ℝ) * ((m : ℝ) * Real.log (q : ℕ)) ≤
        (threshold_count K τ (G.partition_block.fst_2 β) : ℝ) * K.L :=
      mul_le_mul_of_nonneg_left (by linarith) (by exact_mod_cast hr0)
    linarith
  have hz' : |(z (G.partition_block.fst_2 β) I : ℝ)| ≤
      2 * (((q : ℕ) : ℝ) ^ (m * threshold_count K τ (G.partition_block.fst_2 β)) * Real.exp (K.J / (K.Q : ℝ) ^ 12)) := by
    exact_mod_cast hz (G.partition_block.fst_2 β) I
  have h2 : (2 : ℝ) ≤ Real.exp K.growth_rate_param := by linarith [Real.add_one_le_exp K.growth_rate_param]
  calc |(z (G.partition_block.fst_2 β) I : ℝ)| * Real.exp (K.growth_rate_param + 2 * K.x * K.r + K.growth_rate_param)
      ≤ Real.exp K.growth_rate_param * (Real.exp ((threshold_count K τ (G.partition_block.fst_2 β) : ℕ) * K.L) *
          Real.exp (K.J / (K.Q : ℝ) ^ 12)) * Real.exp (K.growth_rate_param + 2 * K.x * K.r + K.growth_rate_param) :=
        mul_le_mul_of_nonneg_right (hz'.trans (mul_le_mul h2
          (mul_le_mul_of_nonneg_right house_pow_le_pow_house (Real.exp_pos _).le) (by positivity)
          (Real.exp_pos _).le)) (Real.exp_pos _).le
    _ = Real.exp (K.growth_rate_param + (threshold_count K τ (G.partition_block.fst_2 β) : ℕ) * K.L + K.J / (K.Q : ℝ) ^ 12 +
          (K.growth_rate_param + 2 * K.x * K.r + K.growth_rate_param)) := by
        simp only [Real.exp_add]; ring
    _ ≤ Real.exp (K.bound_value + (threshold_count K τ (G.partition_block.fst_2 β) : ℕ) * K.L) := Real.exp_le_exp.2 (by linarith)

private theorem pi_approximation_property (hN : K.parameter_bounds_structure) (Z : connected_decomposition_group_action K dep × K.C → integer_valued_function) :
    twisted_all_steps_in_complement (transformed_process 1 Z) (canonical_choice (build_index_map K dep τ 0) Z) K.π := by
  have e1 : transformed_process 1 Z = Z := rfl
  have e2 : canonical_choice (build_index_map K dep τ 0) Z = Z := by
    funext x ω
    simp [canonical_choice, build_index_map, add_boundary_correction]
  rw [e1, e2]
  simp [twisted_all_steps_in_complement, entropy_decomposition_determinant.probabilistic_independence_bounds.probability_x, hN.normalized_squared_norm.1.le]

private theorem transfer_approximation_to_subspace (h_intro_48 : decomposition_compatibility_properties K dep τ) {R : construction_data_main_estimates_and_descent K dep τ} {g : exists_renaming_subgroup}
    {z : ι → K.C → ℤ} {p : ℝ} (h : twisted_all_steps_in_complement (transformed_process g R.Z) (canonical_choice (build_index_map K dep τ z) R.Z) p) :
    twisted_all_steps_in_complement (transformed_process g R.F) (canonical_choice (lift_z_with_pair K dep z) R.F) p := by
  have is_unit_preserved_under_ring_map := bounded_height_framework.E.all_axioms_conjunction_holds.2.2.2.2.1 _ _ _ h
    (fun (α : is_norm_on_R2 dep × K.C) v => v (Prod.map (pair_def K dep τ) id α))
  have e : canonical_choice (lift_z_with_pair K dep z) R.F =
      fun α ω => canonical_choice (build_index_map K dep τ z) R.Z (Prod.map (pair_def K dep τ) id α) ω := by
    funext α ω
    exact (congrFun (h_intro_48.embed_compat z fun x => R.Z x ω) α).symm
  rw [e]
  exact is_unit_preserved_under_ring_map

theorem prop_implication_chain_b_holds_main_estimates_and_descent : prop_implication_chain_b_sieve_bilinear_intersection_axioms := by
  intro h_intro_44 h_finite_dim_field b_mul_m_eq_one A n ι _ _ K dep τ hN hS R q m hg
  have hR := h_intro_44 K dep τ hN hS
  have h_intro_48 := h_finite_dim_field K dep τ hN hS
  refine ⟨fun l => valuation_log_bound_main_estimates_and_descent hN hS hR hg l, ?_⟩
  have hex : ∀ z : ι → K.C → ℤ, ∃ g : exists_renaming_subgroup, coefficient_growth_bound_sieve_bilinear_intersection_axioms K q (fun l => m * threshold_count K τ l) 2 z →
      twisted_all_steps_in_complement (transformed_process g R.Z) (canonical_choice (build_index_map K dep τ z) R.Z) K.π := by
    intro z
    by_cases hz : coefficient_growth_bound_sieve_bilinear_intersection_axioms K q (fun l => m * threshold_count K τ l) 2 z
    · obtain ⟨g, hg'⟩ := ((b_mul_m_eq_one K hN).2 R.Z (S_bound K dep) R.indexed_family_indep hR.card.1).2.2
        (fun β : partition_block dep => pair_def K dep τ (β, false)) (fun β => Sum.inr (β, true))
        (fun β => z (G.partition_block.fst_2 β)) (injection_into_extended_index_set hR) (exponential_bound_on_coefficients hN hR hg hz)
      refine ⟨g, fun _ => ?_⟩
      unfold twisted_all_steps_in_complement at hg' ⊢
      exact hg'.trans (by linarith [hN.normalized_squared_norm.1])
    · exact ⟨1, fun h => absurd h hz⟩
  classical
  refine ⟨fun z => if z = 0 then 1 else Classical.choose (hex z), by simp, fun z hz => ?_⟩
  have key : twisted_all_steps_in_complement (transformed_process (if z = 0 then 1 else Classical.choose (hex z)) R.Z)
      (canonical_choice (build_index_map K dep τ z) R.Z) K.π := by
    split_ifs with h0
    · subst h0
      exact pi_approximation_property hN R.Z
    · exact Classical.choose_spec (hex z) hz
  exact ⟨key, transfer_approximation_to_subspace h_intro_48 key⟩

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space NumberField height_bound_monomial_system
open bounded_height_framework.G (partition_block is_norm_on_R2)
open entropy_decomposition_determinant.module_map_teichmuller (boolean_formula)

theorem prop_implication_chain_c_holds : prop_implication_chain_c_sieve_bilinear_intersection_axioms := by
  intro existence_special_eigenvector height_bound_bilinear A n ι _ _ K dep
  refine ⟨fun z s t b => ?_, fun U x hU => ?_⟩
  · intro P hP E hE h hh
    have hL := existence_special_eigenvector K.S P (module_element_from_integers K dep z) E hP (((height_bound_bilinear K).2 dep z z).2.2.2.2.1 P) hE
    change ((A.project_x P).act.hom h).app Unit ((K.S.scaled_y0 (module_element_from_integers K dep z) (G.wt dep s t) P E).step b) =
      (K.S.scaled_y0 (module_element_from_integers K dep z) (G.wt dep s t) P E).step b
    rw [← admissible_structure_entropy_decomposition_determinant.admissible_smul_step_commutes, ← admissible_structure_entropy_decomposition_determinant.admissible_smul_unfold, hL.fix _ h hh]
  · intro P hP E hE h hh
    induction x with
    | atom i => exact hU i P hP E hE h hh
    | sup x y ihx ihy =>
      change ((A.project_x P).act.hom h).app Unit (x.eval _ ⊔ y.eval _) = x.eval _ ⊔ y.eval _
      rw [matroid_structure_entropy_decomposition_determinant_2.Hom.hom_map_sup_hom_submodule_lattice_action_2, ihx, ihy]
    | inf x y ihx ihy =>
      change ((A.project_x P).act.hom h).app Unit (x.eval _ ⊓ y.eval _) = x.eval _ ⊓ y.eval _
      rw [matroid_structure_entropy_decomposition_determinant_2.Hom.hom_map_inf_hom_submodule_lattice_action_2, ihx, ihy]

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space
open bounded_height_framework.G (partition_block is_norm_on_R2)

theorem opaque_implication_chain_main : prop_hypothesis_chain_4 := by
  intro prop_chain_e_2 filtration_from_base weight_bound_from_filtration key_implies_structure_holds _ h_sieve_axioms prop_i_approx_dist A n ι _ _ K dep τ a hK hS N s t y
    hN hst hrp
  have cl_plus_aj_bound := a.power_param N s t y hN hst hrp
  have hmid : K.approx_condition_D y := (key_implies_structure_holds K hK).mid (K.Q ^ 10) y hrp.1 le_rfl
  have h_total_coeff := (prop_chain_e_2 K.S a.F).rep _ _ y _ _ _ hrp.2
  have uniform_approx : K.S.symmetric_fixed_point_exists a.F y (N * K.scaled_lambda 50) (10 * K.π) ((K.Q : ℝ) ^ 10 * K.μ) := by
    push_cast at h_total_coeff
    exact h_total_coeff
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have left_kernel_of_one_minus_eps := hK.j_positive
  have is_homogeneous := hK.lam_at_least_1
  have frame_e1_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant := hK.w_pos 10
  have h_k_pos_2 := hK.w_pos 40
  have h_antitone_le := hK.w_pos 50
  have he0 : 0 ≤ (N : ℝ) * K.scaled_lambda 50 := mul_nonneg (Nat.cast_nonneg N) h_antitone_le.le
  have htop := a.top y (N * K.scaled_lambda 50) hmid he0 uniform_approx
  unfold masking_structure.dual_weighted_def at htop
  have weighted_monomial_function := ((h_sieve_axioms K hK).2 a.F a.canonical_lift_to_function a.indexed_family_indep (filtration_from_base K dep τ hK hS).card.2.2).1
    (fun α => (a.size α).2) 10 (by norm_num)
  have hc : K.Q ^ 10 + K.Q ^ 10 ≤ K.Q ^ 59 := by
    calc K.Q ^ 10 + K.Q ^ 10 = 2 * K.Q ^ 10 := by ring
      _ ≤ 100 * K.Q ^ 10 := Nat.mul_le_mul_right _ (by norm_num)
      _ ≤ K.Q ^ 59 := hK.hundred_times_pow_Q_le_pow_Q_nat (show 10 <        59 by norm_num)
  have h_red := (prop_i_approx_dist K hK a.F _ _ _ y y _ _ 10 10 (K.Q ^ 10) (K.Q ^ 10) weighted_monomial_function hrp hrp le_rfl le_rfl
    hc).2.2.1
  have hX : norm_from_origin y.shift_by_neg_mean ≤ N * (9 / 10 * K.Q * K.lam) + N * K.scaled_lambda 50 := by
    have hw := ((weight_bound_from_filtration K dep τ hK hS).weight_bound_4 N s t hst).1
    have := (abs_le.1 h_red).2
    linarith
  have hQe : (K.Q : ℝ) * K.scaled_lambda 10 = K.scaled_lambda 9 := hK.Q_mul_succ_parameter_inequalities_extended 9
  have q_pow_scaled_lambda : (K.Q : ℝ) ^ 11 * K.scaled_lambda 50 = K.scaled_lambda 39 := hK.pow_Q_shift (by norm_num)
  have scaled_lambda_le_2 : K.scaled_lambda 50 ≤ K.lam := by
    have := hK.w_antitone (show 0 ≤ 50 by norm_num)
    rwa [growth_data_sorting_network_permutation_bounds.parameter_bounds_structure.zero_index_equals_lambda] at this
  have weight_bound_via_dp_holds := hK.w_strict_shrink (show 9 < 10 by norm_num)
  have strict_shrink := hK.w_strict_shrink (show 9 < 39 by norm_num)
  have h_strict_shrink := hK.w_strict_shrink (show 9 < 40 by norm_num)
  have hP0 : 0 ≤ (N : ℝ) * K.J * K.lam :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg N) left_kernel_of_one_minus_eps.le) (zero_le_one.trans is_homogeneous)
  have hP1 : K.J ≤ (N : ℝ) * K.J * K.lam := by
    have h1 : 1 ≤ (N : ℝ) * K.lam := one_le_mul_of_one_le_of_one_le hN1 is_homogeneous
    calc K.J = K.J * 1 := (mul_one _).symm
      _ ≤ K.J * ((N : ℝ) * K.lam) := mul_le_mul_of_nonneg_left h1 left_kernel_of_one_minus_eps.le
      _ = (N : ℝ) * K.J * K.lam := by ring
  have a1 : K.scaled_lambda 10 * K.J * norm_from_origin y.shift_by_neg_mean ≤
      K.scaled_lambda 10 * K.J * (N * (9 / 10 * K.Q * K.lam) + N * K.scaled_lambda 50) :=
    mul_le_mul_of_nonneg_left hX (mul_nonneg frame_e1_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant.le left_kernel_of_one_minus_eps.le)
  have a2 : K.scaled_lambda 10 * K.J * (N * K.scaled_lambda 50) ≤ K.scaled_lambda 10 * ((N : ℝ) * K.J * K.lam) :=
    calc K.scaled_lambda 10 * K.J * (N * K.scaled_lambda 50) = (K.scaled_lambda 10 * K.J * N) * K.scaled_lambda 50 := by ring
      _ ≤ (K.scaled_lambda 10 * K.J * N) * K.lam :=
        mul_le_mul_of_nonneg_left scaled_lambda_le_2 (mul_nonneg (mul_nonneg frame_e1_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant.le left_kernel_of_one_minus_eps.le) (Nat.cast_nonneg N))
      _ = K.scaled_lambda 10 * ((N : ℝ) * K.J * K.lam) := by ring
  have a3 : K.scaled_lambda 10 * K.J * (N * (9 / 10 * K.Q * K.lam)) =
      9 / 10 * K.scaled_lambda 9 * ((N : ℝ) * K.J * K.lam) := by
    rw [← hQe]; ring
  have a_le_t_minus_invR_times_J_with_Q : (K.Q : ℝ) ^ 11 * K.lam * K.J * (N * K.scaled_lambda 50) =
      K.scaled_lambda 39 * ((N : ℝ) * K.J * K.lam) := by
    rw [← q_pow_scaled_lambda]; ring
  have ackermann_bound_by_A : K.scaled_lambda 40 * K.J ≤ K.scaled_lambda 40 * ((N : ℝ) * K.J * K.lam) :=
    mul_le_mul_of_nonneg_left hP1 h_k_pos_2.le
  have nine_le_witness := mul_le_mul_of_nonneg_right weight_bound_via_dp_holds hP0
  have h_mul_le_mul_9 := mul_le_mul_of_nonneg_right strict_shrink hP0
  have h_mul_le_7 := mul_le_mul_of_nonneg_right h_strict_shrink hP0
  have implies_nine_le := mul_nonneg (hK.w_pos 9).le hP0
  linarith

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space NumberField height_bound_monomial_system
open bounded_height_framework.G (partition_block is_norm_on_R2)

theorem trivial_instance_main_estimates_and_descent : implication_chain_b_sieve_bilinear_intersection_axioms := by
  intro scaled_level_bound_from_approximation step_property_witness_weighted_valuation valuation_subalgebra_mul_closed A n ι _ _ K dep τ a hK _ w x b hx h_red hD
  have diophantine_approximation_property_matrix_quadratic_form_bounds := step_property_witness_weighted_valuation K hK
  have basis_diagonalization := valuation_subalgebra_mul_closed K hK a.F (K.prodLift_x (is_norm_on_R2 dep))
  have SL := scaled_level_bound_from_approximation K.S a.F
  obtain ⟨h_measure_bound_3, hL2, h_pow_pos_3, h_ceil_bound⟩ := hK.ceil_4_bounds_parameter_inequalities_extended
  set L : ℕ := ⌈K.scaled_lambda 4⌉₊
  have hx1 : K.good_sequence_condition_witness_weighted_valuation 1 x := hx.1
  obtain ⟨hfin, almost_every, rep_zero_witness⟩ := hx1
  obtain ⟨⟨hrf, lead_neq_r, ball_in_set⟩, hrn, -, c, hc1, norm_inv_two_complex_le_one, h_k_g_snd⟩ :=
    K.S.f_is_additive.twist.min_formula a.q a.Λ x (1 * K.ρ) L ⌊b⌋ a.atom_2 hfin almost_every h_pow_pos_3
  set r := measure_minkowski_constructions.parameter_conditions.epsilon_index ((⌊b⌋ : ℤ) : ℝ) (L : ℝ≥0) x
  have norm_inv_two_real_le_one : K.good_sequence_condition_witness_weighted_valuation 2 r := by
    unfold growth_data_sorting_network_permutation_bounds.good_sequence_condition_witness_weighted_valuation
    refine ⟨hrf, lead_neq_r.mono (by omega), ?_⟩
    have h0 := hK.D0_pos
    push_cast at rep_zero_witness ⊢
    linarith
  have q_pow_ten_ge_two : 2 ≤ K.Q ^ 10 :=
    le_trans (by norm_num) (hK.q_lower_bound.trans (Nat.le_self_pow (by norm_num) _))
  have h_card_bound_4 : K.approx_condition_D r := diophantine_approximation_property_matrix_quadratic_form_bounds.mid 2 r norm_inv_two_real_le_one q_pow_ten_ge_two
  have h_scaled_bound_2 := basis_diagonalization.scaled_level_bound_from_approximation w x (K.scaled_lambda 60) 100 1 hx
  have h_cone_extension := SL.comp x (K.scaled_lambda 60) ((100 : ℕ) * K.π) ((1 : ℕ) * K.μ)
    (parameter_conditions.clamp_below ((⌊b⌋ : ℤ) : ℝ) (L : ℝ≥0)) (parameter_conditions.clamp_below_monotone _ _) (parameter_conditions.clamp_below_is_lipschitz _ _) h_scaled_bound_2
  have hπ := hK.normalized_squared_norm.1
  have hμ := hK.lift_mu_nonneg
  have aeval_ne_zero := hK.q_pow_ge_one 10
  have h_approx_5 : K.S.symmetric_fixed_point_exists a.F r (K.scaled_lambda 60) (10 * K.π) ((K.Q : ℝ) ^ 10 * K.μ) :=
    SL.mono r _ _ _ _ _ _ h_cone_extension le_rfl (by push_cast; linarith) (by push_cast; nlinarith)
  have htop := a.top r (K.scaled_lambda 60) h_card_bound_4 (hK.w_pos 60).le h_approx_5
  have left_kernel_of_one_minus_eps := hK.j_positive
  have is_homogeneous := hK.lam_at_least_1
  have h_compat : 0 ≤ K.lam * K.J := by positivity
  have bilinear_vanishing_main_implication : (K.Q : ℝ) * K.scaled_lambda 10 = K.scaled_lambda 9 := hK.Q_mul_succ_parameter_inequalities_extended 9
  have h_power_shift_3 : (K.Q : ℝ) ^ 11 * K.scaled_lambda 60 = K.scaled_lambda 49 := hK.pow_Q_shift (a := 11) (i := 49) (j := 60) rfl
  have opaque_ten_hypothesis_implication_chain : K.scaled_lambda 4 * K.scaled_lambda 4 = K.scaled_lambda 8 * K.lam := growth_data_sorting_network_permutation_bounds.parameter_bounds_structure.w_product_formula (K := K) 4 4
  have poly_bound_theta_40 := hK.w_strict_shrink (i := 9) (j := 40) (by norm_num)
  have h_strict_shrink_2 := hK.w_strict_shrink (i := 9) (j := 49) (by norm_num)
  have pair_descent := hK.w_strict_shrink (i := 8) (j := 9) (by norm_num)
  have pow_four_le_two_pow := hK.w_pos 4
  have h_w_pos_2 := hK.w_pos 10
  have hk_w_pos := hK.w_pos 40
  have t1 : K.scaled_lambda 10 * K.J * norm_from_origin r.shift_by_neg_mean ≤ K.scaled_lambda 9 * (K.lam * K.J) := by
    calc K.scaled_lambda 10 * K.J * norm_from_origin r.shift_by_neg_mean ≤ K.scaled_lambda 10 * K.J * (K.Q * K.lam) :=
          mul_le_mul_of_nonneg_left (hrn.trans h_red) (by positivity)
      _ = (K.Q * K.scaled_lambda 10) * (K.lam * K.J) := by ring
      _ = K.scaled_lambda 9 * (K.lam * K.J) := by rw [bilinear_vanishing_main_implication]
  have t2 : (K.Q : ℝ) ^ 11 * K.lam * K.J * K.scaled_lambda 60 = K.scaled_lambda 49 * (K.lam * K.J) := by
    rw [← h_power_shift_3]; ring
  have bound_on_bind_one_pow_lie_lattice_entry_bounds : K.scaled_lambda 40 * K.J ≤ K.scaled_lambda 40 * (K.lam * K.J) := by
    have := mul_le_mul_of_nonneg_left is_homogeneous (mul_nonneg hk_w_pos.le left_kernel_of_one_minus_eps.le)
    nlinarith
  have symplectic_action_implies_matrix_en : K.scaled_lambda 49 * (K.lam * K.J) + K.scaled_lambda 40 * (K.lam * K.J) ≤ K.scaled_lambda 9 * (K.lam * K.J) := by
    nlinarith
  have height_decrease_and_nor_bound_conclusion : 4 * (K.scaled_lambda 9 * (K.lam * K.J)) ≤ K.scaled_lambda 8 * (K.lam * K.J) := by nlinarith
  have sieve_error_bound_3 : -A.dual_weighted_def a.q a.Λ r + A.dual_weighted_def a.q a.Λ x ≤ K.scaled_lambda 8 * (K.lam * K.J) := by
    have hD' : A.dual_weighted_def a.q a.Λ x ≤ 2 * (K.scaled_lambda 9 * (K.lam * K.J)) := by linarith
    linarith
  refine ⟨c, ?_, ?_, ?_⟩
  · have h1 : (⌊b⌋ : ℝ) + 1 ≤ (c : ℝ) := by exact_mod_cast Int.add_one_le_iff.2 hc1
    linarith [Int.lt_floor_add_one b]
  · have h1 : (c : ℝ) ≤ (⌊b⌋ : ℝ) + (L : ℝ) := by exact_mod_cast norm_inv_two_complex_le_one
    linarith [Int.floor_le b]
  · by_contra! hlt
    have h_l_pos : (0 : ℝ) < L := by exact_mod_cast h_pow_pos_3
    have h1 : (L : ℝ) * A.submodule_e a.q a.Λ (x.step c) < (L : ℝ) * (-(K.scaled_lambda 4 * K.J)) :=
      mul_lt_mul_of_pos_left hlt h_l_pos
    have h2 : (L : ℝ) * (-(K.scaled_lambda 4 * K.J)) ≤ K.scaled_lambda 4 * (-(K.scaled_lambda 4 * K.J)) :=
      mul_le_mul_of_nonpos_right h_measure_bound_3 (by nlinarith)
    have h3 : K.scaled_lambda 4 * (-(K.scaled_lambda 4 * K.J)) = -(K.scaled_lambda 8 * (K.lam * K.J)) := by
      rw [show K.scaled_lambda 4 * (-(K.scaled_lambda 4 * K.J)) = -((K.scaled_lambda 4 * K.scaled_lambda 4) * K.J) by ring, opaque_ten_hypothesis_implication_chain]; ring
    linarith

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent

end

end
