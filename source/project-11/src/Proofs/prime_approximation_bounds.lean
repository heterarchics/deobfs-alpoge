import Proofs.diophantine_evaluation_bounds
import Proofs.step0_approximation
import Proofs.diophantine_tower_projection
import Proofs.coefficient_update_bounds
import Proofs.ring_hom_instances
import Proofs.diophantine_weight_bounds
import Proofs.diophantine_approx_lattice

open scoped NNReal BigOperators
noncomputable section
namespace multivariate_polynomial_homogeneous.scale_params
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space bounded_height_framework
open bounded_height_framework.G (partition_block is_norm_on_R2)
open entropy_decomposition_determinant.module_map_teichmuller (boolean_formula)
open entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup (expression_node_count)

private theorem rel_bounded_zero_one_diophantine_approximation_construction (A : adelic_structure) (q : Nat.Primes) (S T : A.M.Sub Unit) :
    0 ≤ valued_lattice.rel S T ∧ valued_lattice.rel S T ≤ 1 :=
  ⟨sub_nonneg.2 (valued_lattice.strict.monotone inf_le_left),
    (sub_le_self _ (step_function_structure_entropy_decomposition_determinant.unit_padic_valuation_nonneg _)).trans ((step_function_structure_entropy_decomposition_determinant.val_le_top _).trans_eq (A.pl q).sub_unit_has_trivial_valuation)⟩

private theorem bounded_by_one_diophantine_approximation_construction (A : adelic_structure) (q : Nat.Primes) (T : A.M.Sub Unit) :
    norm_from_origin (step_function_structure_entropy_decomposition_determinant.ite_one_zero T).shift_by_neg_mean ≤ 1 := by
  have hm := (A.pl q).sub_unit_has_trivial_valuation
  have hsq : norm_from_origin (step_function_structure_entropy_decomposition_determinant.ite_one_zero T) ^ 2 ≤ 1 :=
    (step_function_structure_entropy_decomposition_determinant.norm_sq_of_L_eq_val T).trans_le ((step_function_structure_entropy_decomposition_determinant.val_le_top T).trans_eq hm)
  exact (step_function_structure_entropy_decomposition_determinant.proj_norm_le_norm_orthogonal_pair_lattice_steps_2 hm (step_function_structure_entropy_decomposition_determinant.ite_one_zero T)).trans ((sq_le_one_iff₀ (norm_nonneg_normed_cone_structure_2 _)).1 hsq)

namespace construction_data_diophantine_approximation_construction.representation_data_step_approximation_galois
variable {A : adelic_structure} {d : entropy_structure A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : parameter_data_structure d n} {dep : ι → ℕ} {τ : ι → ℝ≥0} {a : construction_data_diophantine_approximation_construction K dep τ}
  (V : a.representation_data_step_approximation_galois)

private theorem key_inequality_K (h : K.parameter_constraints_decaying_lambda_parameters) :
    4 + 2 * (K.decaying_lambda 3 * K.J) + 2 * (K.decaying_lambda 10 * K.J) + K.decaying_lambda 10 * K.J +
      K.J * (2 * K.decaying_lambda 60 + 1 + 2 * K.decaying_lambda 10) + 2 * K.decaying_lambda 4 * K.J ≤
        K.decaying_lambda 2 * K.J := by
  have left_kernel_of_one_minus_eps := h.J_ge_one
  have h_div_le_self := h.ge_one_bounded (i := 60) le_rfl
  have h₁ := h.gap_exceeds_100 (i := 2) (j := 3) (by norm_num)
  have h₂ := h.gap_exceeds_100 (i := 3) (j := 4) (by norm_num)
  have h₃ := h.gap_exceeds_100 (i := 4) (j := 10) (by norm_num)
  have h₄ := h.gap_exceeds_100 (i := 10) (j := 60) (by norm_num)
  have hsum : 2 * K.decaying_lambda 3 + 2 * K.decaying_lambda 4 + 5 * K.decaying_lambda 10 + 7 * K.decaying_lambda 60 ≤
      K.decaying_lambda 2 := by
    linarith [h.pos_constant_q_pow_bounds_2 60]
  nlinarith [mul_le_mul_of_nonneg_right hsum (zero_le_one.trans left_kernel_of_one_minus_eps),
    mul_nonneg (sub_nonneg.2 h_div_le_self) (zero_le_one.trans left_kernel_of_one_minus_eps)]

theorem supremum_distance_bound (h : K.parameter_constraints_decaying_lambda_parameters) (hs : valid_dependency_structure K dep τ) (z : ι → ℤ) (ω : ι → ℝ≥0)
    (γ : ℝ) (x x' : boolean_formula (G.step_data_module_map_teichmuller dep (ι → ℤ))) (hz : a.valid_params_structure z) (intro_2 : a.weight_optimality ω)
    (hω : ∀ l, ω l ≤ 1) (h_gamma_cond : ∀ l, ω l ≠ τ l → z l = 0) (hx : x.holds_free_lattice_evaluation a.valid_pair_condition_step_approximation_galois)
    (hx' : x'.holds_free_lattice_evaluation a.valid_pair_condition_step_approximation_galois) (hw : expression_node_count x + expression_node_count x' ≤ K.Q)
    (h_eq_identity : ∀ β, x.eval V.sub_from ≤ V.sub_from ⟨0, 0, Pi.single β 1, 0⟩)
    (third_component_3 : (x.eval V.sub_from ⊔ x'.eval V.sub_from) ⊓
      V.sub_from ⟨0, 0, fun β => ω (G.partition_block.fst_2 β), γ⟩ ≤ x'.eval V.sub_from) :
    bilinear_lipschitz_energy.pairing_function A a.q (x.eval V.sub_from) (x'.eval V.sub_from) ≤
      γ * K.sqrt_kappa_prime * K.J * valued_lattice.rel (x.eval V.sub_from) (x'.eval V.sub_from) -
        a.phi_function z (x.eval V.sub_from) - a.phi_function 0 (x'.eval V.sub_from) +
        K.decaying_lambda 2 * K.J := by
  obtain ⟨p, h_prime_3, h_p_exists, p_exists⟩ := intro_2
  set S := x.eval V.sub_from
  set T := x'.eval V.sub_from
  set c : partition_block dep → ℝ≥0 := fun β => ω (G.partition_block.fst_2 β)
  have left_kernel_of_one_minus_eps : 0 ≤ K.J := h.j_positive.le
  have hc : ∀ β, c β ≤ 1 := fun β => hω _
  obtain ⟨y', hyy', hsub⟩ := V.rep_approximation_step0 h hs c hc
  have hrep := (V.rep_spec 0 c fun β => ⟨zero_le, hc β⟩).2.1
  set y := V.rep 0 c
  have hS : A.sub_module_closure_inductive S := (V.eval_of_support_subset h hs x hx (le_of_add_le_left hw)).1
  have hT : A.sub_module_closure_inductive T := (V.eval_of_support_subset h hs x' hx' (le_of_add_le_right hw)).1
  have ideal_restriction_norm_bound : ∀ U, bilinear_lipschitz_energy.phi_function d a.q a.Λ U + K.J * inner_product_form (step_function_structure_entropy_decomposition_determinant.ite_one_zero U).shift_by_neg_mean y.shift_by_neg_mean - K.decaying_lambda
      10 * K.J ≤
      bilinear_lipschitz_energy.phi_function d a.q p U := by
    intro U
    have ball_bounded_prop := (h_p_exists _ (hrep.mono h (h.antitone_constant_q_pow_bounds (by norm_num)) (by norm_num)
      (h.Q_pow_nat_ge_one 10))).2 (step_function_structure_entropy_decomposition_determinant.ite_one_zero U)
    have hΛ := (bilinear_lipschitz_energy.all_hypotheses_bundle_holds.partial_sum_in_set A d a.q a.Λ a.atom_2).1 U 1
    have hp := (bilinear_lipschitz_energy.all_hypotheses_bundle_holds.partial_sum_in_set A d a.q p h_prime_3).1 U 1
    simp only [bilinear_lipschitz_energy.dual_function, one_smul, NNReal.coe_one, one_mul] at hΛ hp
    have hn := mul_le_mul_of_nonneg_left (bounded_by_one_diophantine_approximation_construction A a.q U)
      (mul_nonneg (h.pos_constant_q_pow_bounds_2 10).le left_kernel_of_one_minus_eps)
    linarith
  have bound_monotone_exponent : ∀ U, U = S ⊔ T ∨ U = S ⊓ T →
      bilinear_lipschitz_energy.phi_function d a.q p U ≤ K.J * inner_product_form (step_function_structure_entropy_decomposition_determinant.ite_one_zero U).shift_by_neg_mean y.shift_by_neg_mean + K.decaying_lambda 3 * K.J := by
    rintro U (rfl | rfl)
    · exact V.evaluation_bound_with_weights h hs ω p (x ⊔ x') hω h_prime_3 h_p_exists ⟨hx, hx'⟩ hw
    · exact V.evaluation_bound_with_weights h hs ω p (x ⊓ x') hω h_prime_3 h_p_exists ⟨hx, hx'⟩ hw
  have hgy : dist (a.move z • y) y ≤ 2 * K.decaying_lambda 60 + 1 := by
    have sigma_moves_point := (hrep.smul h (a.move z) a.indexed_family_indep.1).decrease_index_under_perturbation h (a.move_image_compatibility z hz)
    have hframe : K.representative_condition a.frame (G.wt dep 0 c) (a.move z • y) (K.decaying_lambda 60) 99 1 := by
      have := (parameter_data_structure.shift_preserves_predicate (K := K) a.frame z 0 c 1 (a.move z • y)
        (K.decaying_lambda 60) 99 1 fun β => Or.inl zero_le).1
        (by rwa [one_smul])
      rwa [one_smul] at this
    have weighted_monomial_function := (parameter_data_structure.level_bound_and_transfer_existence h (Z' := a.frame) 1 a.indexed_family_indep (fun α => (a.size α).2)
      (card_bound_Q15 h hs).2.2).2.1
    have hQ : 1 + 1 ≤ K.Q ^ 59 := by
      have := h.Q_pow_gap_exceeds_100_nat (i := 0) (j := 59) (by norm_num)
      rw [pow_zero] at this
      omega
    have hd := hframe.approximation_distance_estimates h weighted_monomial_function hrep (by norm_num) (by norm_num) hQ
    rw [hd.2.2.2.2, sub_zero] at hd
    linarith [(abs_le.1 hd.1).2]
  have h_inf_le_t : (S ⊔ T) ⊓ y.step (V.level 0 c γ) ≤ T := by
    have e : V.sub_from ⟨0, 0, c, γ⟩ = y.step (V.level 0 c γ) := by
      simp only [sub_from, a.move_zero_eq_zero]
      exact A.act.one Unit _
    rw [← e]
    exact third_component_3
  have hIB := multivariate_polynomial_homogeneous.scale_params.supremum_distance_bound d hS hT h_prime_3 left_kernel_of_one_minus_eps h_inf_le_t (hsub _ h_eq_identity) bound_monotone_exponent ideal_restriction_norm_bound
    (p_exists z hz h_gamma_cond)
  obtain ⟨hr0, hr1⟩ := rel_bounded_zero_one_diophantine_approximation_construction A a.q S T
  have has_fderiv_at : a.phi_function 0 T = bilinear_lipschitz_energy.phi_function d a.q a.Λ T :=
      by simp [phi_function, a.move_zero_eq_zero]
  have relation_val_eq : a.phi_function z S = bilinear_lipschitz_energy.phi_function d a.q (a.move z • a.Λ) S := rfl
  have h_pos_zero_two := (V.sqrt_kappa_level_bound 0 c γ).2
  have hA : K.J * (V.level 0 c γ : ℝ) * valued_lattice.rel S T ≤
      γ * K.sqrt_kappa_prime * K.J * valued_lattice.rel S T + 2 * K.decaying_lambda 4 * K.J := by
    have h₁ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h_pos_zero_two left_kernel_of_one_minus_eps) hr0
    have h₂ := mul_le_of_le_one_right
      (mul_nonneg (mul_nonneg zero_le_two (h.pos_constant_q_pow_bounds_2 4).le) left_kernel_of_one_minus_eps) hr1
    nlinarith
  have hB := mul_le_mul_of_nonneg_left
    (add_le_add hgy (mul_le_mul_of_nonneg_left hyy' zero_le_two)) left_kernel_of_one_minus_eps
  rw [has_fderiv_at, relation_val_eq]
  linarith [key_inequality_K h, hIB]

private theorem list_product_property_transfer (S : siegel_lemma_data_multivariate_polynomial_homogeneous d n) {α : Type} (sz : α → ℕ) (c : ℝ)
    (r : α → Nat.Primes → Prop) :
    ∀ l : List α, (∀ x ∈ l, S.def_finite_exception_set (sz x * c) (r x)) →
      S.def_finite_exception_set ((l.map sz).sum * c) fun P => ∀ x ∈ l, r x P := by
  obtain ⟨-, -, -, -, -, -, -, hmono, hand, -, -, cubic_diophantine_bound_for_helper_fn, -⟩ := hypotheses_bundle_holds
  intro l
  induction l with
  | nil =>
    intro _
    refine hmono S 0 _ _ _ (cubic_diophantine_bound_for_helper_fn S (fun _ => True) fun _ _ => trivial) (by simp) ?_
    simp
  | cons x l ih =>
    intro hl
    refine hmono S _ _ _ _ (hand S _ _ _ _ (hl x List.mem_cons_self)
      (ih fun y hy => hl y (List.mem_cons_of_mem _ hy))) (by simp [add_mul]) ?_
    rintro P - ⟨hx, hl⟩ y hy
    rcases List.mem_cons.1 hy with rfl | hy
    exacts [hx, hl y hy]

theorem existence_good_prime_approximation (h : K.parameter_constraints_decaying_lambda_parameters) (hs : valid_dependency_structure K dep τ)
    (𝒲 : List (boolean_formula (G.step_data_module_map_teichmuller dep (ι → ℤ)))) (M : ℤ) (cubic_diophantine_bound_for_helper_fn : ∀ x ∈ 𝒲, x.holds_free_lattice_evaluation a.valid_pair_condition_step_approximation_galois)
    (hw : (𝒲.map expression_node_count).sum ≤ K.Q) (hM : M ≠ 0) (place_log_norm_bound : |(M : ℝ)| ≤ Real.exp (K.Q * K.J)) :
    ∃ P ∈ K.level.prime_count_in_range, P ≠ a.q ∧ ¬ ((P : ℕ) : ℤ) ∣ M ∧
      ∃ E : is_norm_on_R2 dep → product_finite_type → ZMod ((P : ℕ) ^ n), uniform_random_variable (fun ω α => E α ω) ∧ ∀ x ∈ 𝒲,
        |valued_lattice.val (x.eval V.sub_from) -
          valued_lattice.val (x.eval fun i => a.build_step_family i.y i.s i.t (i.β * K.sqrt_kappa_prime) P E)| ≤
            expression_node_count x * (6 / (K.Q : ℝ) ^ 4) := by
  obtain ⟨-, -, -, -, -, -, -, hmono, hand, -, hex, -, -, hdvd, -⟩ := hypotheses_bundle_holds
  have hμ : 0 ≤ K.μ := h.lattice_mu_nonneg
  have h_intro_18 : ∀ x ∈ 𝒲, K.level.def_finite_exception_set (expression_node_count x * (4 * K.μ)) fun P => P ≠ a.q ∧
      ∀ E, approximation_by_modular_encoding ((P : ℕ) ^ n) a.frame E (90 * K.π) →
        valued_lattice.join_meet_val_diff (A.red P (x.eval V.sub_from))
          (x.eval fun i => a.build_step_family i.y i.s i.t (i.β * K.sqrt_kappa_prime) P E) ≤
            expression_node_count x * (5 / (K.Q : ℝ) ^ 4 + 1 / (K.Q : ℝ) ^ 60) := by
    intro x hx
    have hle : expression_node_count x ≤ K.Q :=
      (List.le_sum_of_mem (List.mem_map_of_mem hx)).trans hw
    have h_sub_ne_zero := h.Q_pow_gap_exceeds_100_nat (i := 1) (j := 9) (by norm_num)
    have log_height_upper_bound_height_bounds_and_monotonicity : expression_node_count x * (3 + 1) ≤ K.Q ^ 9 := by rw [pow_one] at h_sub_ne_zero; omega
    have pred_trace := construction_data_diophantine_approximation_construction.bounded_approximation_property_step_approximation_galois.eval h hs V.sub_from
      (fun i => a.build_step_family i.y i.s i.t (i.β * K.sqrt_kappa_prime)) (5 / (K.Q : ℝ) ^ 4) 3 x
      ((cubic_diophantine_bound_for_helper_fn x hx).mono fun i hi => (V.representation_evaluation_approximation h hs i hi).2) log_height_upper_bound_height_bounds_and_monotonicity
    exact hmono K.level _ _ _ _ pred_trace.2.2 (le_of_eq (by push_cast; ring)) fun P _ hP => hP
  have weighted_monomial_function := (parameter_data_structure.level_bound_and_transfer_existence h (Z' := a.frame) 1 a.indexed_family_indep (fun α => (a.size α).2)
    (card_bound_Q15 h hs).2.2).1
  have kernel_nonzero : K.level.def_finite_exception_set 1
      fun P => P ≠ a.q := ⟨{a.q}, by simp, fun P _ hP => by simpa using hP⟩
  have hcard : ((𝒲.map expression_node_count).sum : ℝ) * (4 * K.μ) + 2 * (K.Q * K.J) + 1 + 0 <
      K.level.prime_count_in_range.card := by
    refine h.x_lt_card_of_le_q60_mu ?_
    have h₁ : ((𝒲.map expression_node_count).sum : ℝ) * (4 * K.μ) ≤ K.Q * (4 * K.μ) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hw) (by linarith)
    have h₂ : (K.Q : ℝ) * K.J ≤ K.μ := by
      have := mul_le_mul_of_nonneg_right (h.Q_pow_monotone (i := 1) (j := 20) (by norm_num))
        h.j_positive.le
      rw [pow_one] at this
      exact this.trans h.q_pow_20_times_J_le_mu
    have h₃ := h.Q_pow_gap_exceeds_100 (i := 1) (j := 60) (by norm_num)
    rw [pow_one] at h₃
    have h₄ : (4 * (K.Q : ℝ) + 3) * K.μ ≤ (K.Q : ℝ) ^ 60 * K.μ :=
      mul_le_mul_of_nonneg_right (by linarith [h.Q_lower_bound_100]) hμ
    linarith [h.mu_at_least_one_constant_q_pow_bounds]
  obtain ⟨P, h_meromorphic_entries, ⟨⟨h_first_component_2, eq_inv_right⟩, h_pow_bound_3⟩, E, hE⟩ := hex K.level _ _
    (hand K.level _ _ _ _ (hand K.level _ _ _ _
      (hand K.level _ _ _ _ (list_product_property_transfer K.level expression_node_count (4 * K.μ) _ 𝒲 h_intro_18)
        (hdvd K.level M (K.Q * K.J) hM place_log_norm_bound)) kernel_nonzero) weighted_monomial_function) hcard
  refine ⟨P, h_meromorphic_entries, h_pow_bound_3, eq_inv_right.1, E, hE.1, fun x hx => ?_⟩
  have hd := (h_first_component_2 x hx).2 E ⟨hE.1, hE.2.trans (by linarith [h.normalized_squared_norm.1])⟩
  have hQ : 1 / (K.Q : ℝ) ^ 60 ≤ 1 / (K.Q : ℝ) ^ 4 :=
    one_div_le_one_div_of_le (h.Q_pow_positive 4) (h.Q_pow_monotone (by norm_num))
  have complex_sign_to_zmod2 : valued_lattice.val (A.red P (x.eval V.sub_from)) = valued_lattice.val (x.eval V.sub_from) :=
    A.preserves_lattice_configuration_box_element P _
  rw [← complex_sign_to_zmod2]
  refine (valued_lattice.abs_val_diff_le_dist_modular_lattice_metric_2 _ _).trans (hd.trans ?_)
  have reduction_coordinate_height_dichotomy : (6 : ℝ) / (K.Q : ℝ) ^ 4 = 5 / (K.Q : ℝ) ^ 4 + 1 / (K.Q : ℝ) ^ 4 := by ring
  exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)

end construction_data_diophantine_approximation_construction.representation_data_step_approximation_galois

end multivariate_polynomial_homogeneous.scale_params
