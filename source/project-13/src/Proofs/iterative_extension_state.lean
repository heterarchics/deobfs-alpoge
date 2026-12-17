import Proofs.sieve_bilinear_implication
import Proofs.q_power_monotonicity
import Proofs.submodule_vanishing_filter
import Proofs.pi_submodule_lattice
import Proofs.convolution_step_sums
import Proofs.orthogonal_pair_projection
import Proofs.telescoping_integral_bounds
import Proofs.step_function_structure
import Proofs.step_function_copair_integral
import Proofs.sup_convolution_lattice
import Proofs.step_function_construction
import Proofs.normed_cone_structure_laws
import Proofs.step_diff_embedding_bounds
import Proofs.lattice_ball_norm_bound
import Proofs.axiom_conjunction_holds
import Proofs.measure_total_variation

section

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space NumberField height_bound_monomial_system
open bounded_height_framework.E (integer_valued_function realizes_L)

namespace decomposition_data_entropy_decomposition_determinant

structure partial_rref_form (A : masking_structure) (n : ℕ) where
  V : Type
  R : Type
  fintype_v : Fintype V
  decidable_eq_val : DecidableEq V
  fintype_ring : Fintype R
  decidable_eq_r : DecidableEq R
  Z : V → integer_valued_function
  z : V → ℝ
  w : R → V → A.computable_with_exp_bound
  a : R × Fin n → ℝ≥0
  y : A.M.F
  e : ℝ
  c : ℕ

attribute [local instance] partial_rref_form.fintype_v partial_rref_form.decidable_eq_val partial_rref_form.fintype_ring partial_rref_form.decidable_eq_r

variable {A : masking_structure} {n : ℕ}

def combined_condition_predicate (K : growth_data_sorting_network_permutation_bounds A n) (s : partial_rref_form A n) (p : exists_renaming_subgroup × (s.V → integer_valued_function)) : Prop :=
  realizes_L (Sum.elim s.Z p.2) (Sum.elim s.z s.z) 0 ∧
    K.circuit_decomposition_def (Sum.elim s.Z p.2) (sum_elim_weight s.w s.w) (sum_type_weight s.a s.a) (s.y ⊞₂ p.1 • s.y)
      (2 * s.e + 1) 100 (2 * s.c + 1) ∧
    weighted_distance K.S (sum_type_weight s.a s.a) 0 = √2 * weighted_distance K.S s.a 0

open Classical in
def matrix_selector (K : growth_data_sorting_network_permutation_bounds A n) (s : partial_rref_form A n) : exists_renaming_subgroup × (s.V → integer_valued_function) :=
  if h : ∃ p, combined_condition_predicate K s p then h.choose else (1, s.Z)

theorem pick_extension_satisfies_condition {K : growth_data_sorting_network_permutation_bounds A n} {s : partial_rref_form A n} (h : ∃ p, combined_condition_predicate K s p) :
    combined_condition_predicate K s (matrix_selector K s) := by
  unfold matrix_selector
  split
  · next h' => exact h'.choose_spec
  · contradiction

def next (K : growth_data_sorting_network_permutation_bounds A n) (s : partial_rref_form A n) : partial_rref_form A n where
  V := s.V ⊕ s.V
  R := s.R ⊕ s.R
  fintype_v := inferInstance
  decidable_eq_val := inferInstance
  fintype_ring := inferInstance
  decidable_eq_r := inferInstance
  Z := Sum.elim s.Z (matrix_selector K s).2
  z := Sum.elim s.z s.z
  w := sum_elim_weight s.w s.w
  a := sum_type_weight s.a s.a
  y := s.y ⊞₂ (matrix_selector K s).1 • s.y
  e := 2 * s.e + 1
  c := 2 * s.c + 1

def iterate_next (K : growth_data_sorting_network_permutation_bounds A n) (s₀ : partial_rref_form A n) : ℕ → partial_rref_form A n
  | 0 => s₀
  | l + 1 => next K (iterate_next K s₀ l)

structure state_invariant_iterative_extension_state_invariant_2 (K : growth_data_sorting_network_permutation_bounds A n) (N : ℕ) (g : ℝ) (l : ℕ) (s : partial_rref_form A n) : Prop where
  indexed_family_indep : realizes_L s.Z s.z 0
  size : ∀ α, K.growth_rate_param ≤ s.z α
  card : Fintype.card s.V ≤ 2 ^ l * N
  rep : K.circuit_decomposition_def s.Z s.w s.a s.y s.e 100 s.c
  err : s.e + 1 = 2 ^ l * (K.scaled_lambda 60 + 1)
  complexity_card_filter : s.c + 1 = 2 ^ (l + 1)
  gram : weighted_distance K.S s.a 0 = √2 ^ l * g

theorem bound_power_of_two {K : growth_data_sorting_network_permutation_bounds A n} (hK : K.parameter_bounds_structure) {l : ℕ} (hl : l ≤ K.j₀) :
    2 ^ (l + 1) ≤ 4 * K.Q ^ 42 := by
  have h₁ : 2 ^ l ≤ 2 ^ K.j₀ := Nat.pow_le_pow_right (by norm_num) hl
  rw [pow_succ]
  linarith [hK.depth.2.1]

theorem invariant_step {K : growth_data_sorting_network_permutation_bounds A n} (hK : K.parameter_bounds_structure) (hD : bilinear_extension_sum_injection_lemmas) {N : ℕ} {g : ℝ} {l : ℕ}
    {s : partial_rref_form A n} (hl : l < K.j₀) (I : state_invariant_iterative_extension_state_invariant_2 K N g l s) :
    state_invariant_iterative_extension_state_invariant_2 K N g (l + 1) (next K s) := by
  have hc : 2 * s.c ≤ K.Q ^ 60 := by
    have h₁ : 2 ^ (l + 1 + 1) ≤ 4 * K.Q ^ 42 := bound_power_of_two hK hl
    have h₂ := hK.hundred_times_pow_Q_le_pow_Q_nat (i := 42) (j := 60) (by norm_num)
    have h₃ : 2 ^ (l + 1 + 1) = 2 * 2 ^ (l + 1) := by rw [pow_succ, mul_comm]
    linarith [I.complexity_card_filter]
  obtain ⟨g', Z', h_trans_basis, hrep, gram_det_result⟩ := hD K hK s.Z s.z s.w s.a s.y s.e 100 s.c I.indexed_family_indep I.rep hc
  obtain ⟨h₁, h₂, h₃⟩ := pick_extension_satisfies_condition ⟨(g', Z'), h_trans_basis, hrep, gram_det_result⟩
  refine ⟨h₁, ?_, ?_, h₂, ?_, ?_, ?_⟩
  · rintro (α | α) <;> exact I.size α
  · change Fintype.card (s.V ⊕ s.V) ≤ 2 ^ (l + 1) * N
    rw [Fintype.card_sum, pow_succ]
    linarith [I.card]
  · change 2 * s.e + 1 + 1 = 2 ^ (l + 1) * (K.scaled_lambda 60 + 1)
    rw [pow_succ]
    linear_combination 2 * I.err
  · change 2 * s.c + 1 + 1 = 2 ^ (l + 1 + 1)
    rw [pow_succ 2 (l + 1)]
    linarith [I.complexity_card_filter]
  · change weighted_distance K.S (sum_type_weight s.a s.a) 0 = √2 ^ (l + 1) * g
    rw [h₃, I.gram, pow_succ]
    ring

theorem invariant_iteration {K : growth_data_sorting_network_permutation_bounds A n} (hK : K.parameter_bounds_structure) (hD : bilinear_extension_sum_injection_lemmas) {N : ℕ} {g : ℝ} {s₀ : partial_rref_form A n}
    (h₀ : state_invariant_iterative_extension_state_invariant_2 K N g 0 s₀) : ∀ l ≤ K.j₀, state_invariant_iterative_extension_state_invariant_2 K N g l (iterate_next K s₀ l)
  | 0, _ => h₀
  | l + 1, hl => invariant_step hK hD hl (invariant_iteration hK hD h₀ l (Nat.le_of_succ_le hl))

theorem final_bound_iterative_extension_state_invariant_2 {K : growth_data_sorting_network_permutation_bounds A n} (hK : K.parameter_bounds_structure) (hM : all_kernels_are_good) (hB : exponential_pi_parameter_bounds) (hR : approximation_stability_and_error_bounds)
    {N : ℕ} (hN : N ≤ K.Q ^ 15 * 2 ^ K.r) {g : ℝ} {l : ℕ} {s : partial_rref_form A n} (hl : l ≤ K.j₀)
    (I : state_invariant_iterative_extension_state_invariant_2 K N g l s) :
    K.good_sequence_condition_witness_weighted_valuation (K.Q ^ 43) s.y ∧ norm_from_origin s.y.shift_by_neg_mean ≤ √2 ^ l * g + 2 ^ l * (2 * K.scaled_lambda 60) := by
  have h₄ := bound_power_of_two hK hl
  have h_indep_e4_e3 := hK.hundred_times_pow_Q_le_pow_Q_nat (i := 42) (j := 43) (by norm_num)
  have pow_le_pow_2 := hK.hundred_times_pow_Q_le_pow_Q_nat (i := 42) (j := 59) (by norm_num)
  have h_q_pow_le := hK.hundred_times_pow_Q_le_pow_Q_nat (i := 57) (j := 60) (by norm_num)
  have fiber_count_indexed := I.complexity_card_filter
  refine ⟨(hM K hK).mono s.c _ s.y I.rep.1 (by linarith), ?_⟩
  have hcard : Fintype.card s.V ≤ K.Q ^ 60 * 2 ^ K.r := by
    have h₁ : 2 ^ l ≤ 2 ^ K.j₀ := Nat.pow_le_pow_right (by norm_num) hl
    calc Fintype.card s.V ≤ 2 ^ l * N := I.card
      _ ≤ 2 ^ K.j₀ * (K.Q ^ 15 * 2 ^ K.r) := Nat.mul_le_mul h₁ hN
      _ ≤ 2 * K.Q ^ 42 * (K.Q ^ 15 * 2 ^ K.r) := Nat.mul_le_mul_right _ hK.depth.2.1
      _ = 2 * K.Q ^ 57 * 2 ^ K.r := by ring
      _ ≤ K.Q ^ 60 * 2 ^ K.r := Nat.mul_le_mul_right _ (by linarith [Nat.zero_le (K.Q ^ 57)])
  have weighted_monomial_function := ((hB K hK).1 s.Z s.z 10 I.indexed_family_indep I.size hcard (by norm_num)).1
  have h_red := (hR K hK s.Z s.w s.a s.a s.y s.y s.e s.e 100 100 s.c s.c weighted_monomial_function I.rep I.rep
    (by norm_num) (by norm_num) (by linarith)).2.2.1
  have positive_definite_lattice_reduction_holds := hK.w_ge_one_bounded (i := 60) le_rfl
  have h2 : (0 : ℝ) ≤ 2 ^ l := by positivity
  have hmul := mul_le_mul_of_nonneg_left positive_definite_lattice_reduction_holds h2
  have h_sum_bound_3 := I.err
  rw [I.gram] at h_red
  linarith [(abs_sub_le_iff.1 h_red).1]

end decomposition_data_entropy_decomposition_determinant

open decomposition_data_entropy_decomposition_determinant in
theorem main_theorem_main_estimates_and_descent_3 : partition_extension_structure := by
  intro hM _ hB hR hD A n K hK 𝒜 σ _ _ _ _ Z z w a y h_trans_basis hsize hcard hrep
  let s₀ : partial_rref_form A n := ⟨𝒜, σ, inferInstance, inferInstance, inferInstance, inferInstance,
    Z, z, w, a, y, K.scaled_lambda 60, 1⟩
  have h₀ : state_invariant_iterative_extension_state_invariant_2 K (K.Q ^ 15 * 2 ^ K.r) (weighted_distance K.S a 0) 0 s₀ :=
    ⟨h_trans_basis, hsize, by simpa using hcard, hrep, by simp [s₀], by simp [s₀], by simp [s₀]⟩
  refine ⟨fun l => (iterate_next K s₀ l).y, fun l => (matrix_selector K (iterate_next K s₀ l)).1, rfl, fun _ => rfl, ?_⟩
  intro l hl
  exact final_bound_iterative_extension_state_invariant_2 hK hM hB hR le_rfl hl (invariant_iteration hK hD h₀ l hl)

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent

end

end

section

open scoped NNReal
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
open bounded_height_framework.E.ultrafilter_data (indicator_at_offset canonical_choice)
open bounded_height_framework.E (integer_valued_function twisted_all_steps_in_complement transformed_process)
open entropy_decomposition_determinant normed_smul_metric_space

private theorem addition_preserves_step_function_norm {L : Type*} [valued_complete_lattice L] (u v : step_function_structure_entropy_decomposition_determinant L) : u.shift_by_neg_mean ⊞₂ v.shift_by_neg_mean = (u ⊞₂ v).shift_by_neg_mean := by
  rw [step_function_structure_entropy_decomposition_determinant.shift_by_neg_mean, step_function_structure_entropy_decomposition_determinant.shift_by_neg_mean, step_function_structure_entropy_decomposition_determinant.shift_by_neg_mean, step_function_structure_entropy_decomposition_determinant.shift_join_commute, normed_smul_metric_space.add2_comm, step_function_structure_entropy_decomposition_determinant.shift_join_commute, normed_smul_metric_space.add2_comm,
    step_function_structure_entropy_decomposition_determinant.shift_add_compose_orthogonal_pair_lattice_steps, step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, neg_add_rev]

private theorem real_inequality_bound_main_estimates_and_descent_3 {a v e s k δ : ℝ} (a0 : 0 ≤ a) (v0 : 0 ≤ v) (e0 : 0 ≤ e) (e1 : e ≤ 1)
    (drop_first_var_aeval : 0 ≤ k)
    (δ0 : 0 ≤ δ) (global_presentation_existence_conjecture_trivial : v ^ 2 = a ^ 2 + k ^ 2 * e ^ 2 + 2 * (k * s)) (hcs : s ≤ e * a) :
    -a ^ 2 + δ * a + v * a + δ * v ≤ k * s + k ^ 2 / 2 + δ * (2 * a + k) := by
  have homomorphism_lift_via_surjection : k * s ≤ k * (e * a) := mul_le_mul_of_nonneg_left hcs drop_first_var_aeval
  have h1 : v ^ 2 ≤ (a + k * e) ^ 2 := by nlinarith
  have kronecker_delta_index : 0 ≤ a + k * e := add_nonneg a0 (mul_nonneg drop_first_var_aeval e0)
  have h2 : v ≤ a + k * e := by nlinarith
  have val_transform_under_rational_map : k * e ≤ k := mul_le_of_le_one_right drop_first_var_aeval e1
  have e2_intertwining : k ^ 2 * e ^ 2 ≤ k ^ 2 := mul_le_of_le_one_right (sq_nonneg k) (pow_le_one₀ e0 e1)
  have h_delta_v_le : δ * v ≤ δ * (a + k) := mul_le_mul_of_nonneg_left (by linarith) δ0
  nlinarith [sq_nonneg (v - a)]

theorem height_pair_bound_prop : prop_p_height_pair_bound := by
  intro A C J δ X Y q Λ p x T R k hB hR hk hx hxR hT hΛ hp left_kernel_of_one_minus_eps hδ hdist hb hX hY
  show (k : ℝ) * A.submodule_e q p T ≤ X + Y + C * R * Real.log (2 * R) +
    J * (k * inner_product_form (step_function_structure_entropy_decomposition_determinant.ite_one_zero T).shift_by_neg_mean x.shift_by_neg_mean + (k : ℝ) ^ 2 / 2 + δ * (2 * norm_from_origin x.shift_by_neg_mean + k))
  have hX' : -A.dual_weighted_def q Λ (x ⊞₂ (k : ℝ≥0) • step_function_structure_entropy_decomposition_determinant.ite_one_zero T) ≤ X := hX
  have hY' : A.dual_weighted_def q Λ x ≤ Y := hY
  have log_dist_bound : Real.log q * dist p Λ ≤ J * (norm_from_origin x.shift_by_neg_mean + δ) := hdist
  have hb' : Real.log q * (A.prime_subgroup q).b x Λ + J * norm_from_origin x.shift_by_neg_mean ^ 2 - δ * J * norm_from_origin x.shift_by_neg_mean ≤
      Real.log q * (A.prime_subgroup q).b x p := by
    rw [← dist_self_eq_norm_sq]; exact hb
  have hI : A.finite_step_range_condition ((k : ℝ≥0) • step_function_structure_entropy_decomposition_determinant.ite_one_zero T) := (masking_structure.finite_step_range_condition.ite_one_zero hT).smul _
  have hIR : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations ((k : ℝ≥0) • step_function_structure_entropy_decomposition_determinant.ite_one_zero T) R :=
    ((measure_minkowski_constructions.step_refinement_convolution.unit_sub_eval_eq_one T).smul k).mono (by simpa using hk)
  have hind : A.dual_weighted_def q p ((k : ℝ≥0) • step_function_structure_entropy_decomposition_determinant.ite_one_zero T) = -((k : ℝ) * A.submodule_e q p T) := by
    rw [hB.ind q p T (k : ℝ≥0) hp, NNReal.coe_natCast]
  have height_product_bound_height_invariance_and_dependence : A.dual_weighted_def q p (x ⊞₂ (k : ℝ≥0) • step_function_structure_entropy_decomposition_determinant.ite_one_zero T) ≤
      A.dual_weighted_def q p x + A.dual_weighted_def q p ((k : ℝ≥0) • step_function_structure_entropy_decomposition_determinant.ite_one_zero T) + C * R * Real.log (2 * R) :=
    hB.box q p x ((k : ℝ≥0) • step_function_structure_entropy_decomposition_determinant.ite_one_zero T) R hp hR hx hI hxR hIR
  have hlip : |A.dual_weighted_def q p (x ⊞₂ (k : ℝ≥0) • step_function_structure_entropy_decomposition_determinant.ite_one_zero T) - A.dual_weighted_def q Λ (x ⊞₂ (k : ℝ≥0) • step_function_structure_entropy_decomposition_determinant.ite_one_zero T)| ≤
      Real.log q * (norm_from_origin (x ⊞₂ (k : ℝ≥0) • step_function_structure_entropy_decomposition_determinant.ite_one_zero T).shift_by_neg_mean * dist p Λ) :=
    (hB.realized_L_lipschitz q p Λ hp hΛ).2.1 _
  have h_abs_le_lower := (abs_le.1 hlip).1
  have hxp : A.dual_weighted_def q p x = A.dual_weighted_def q Λ x + Real.log q * ((A.prime_subgroup q).b x Λ - (A.prime_subgroup q).b x p) := by
    unfold masking_structure.dual_weighted_def; ring
  have e1 : norm_from_origin (step_function_structure_entropy_decomposition_determinant.ite_one_zero T).shift_by_neg_mean ≤ 1 := by
    have hm : entropy_decomposition_determinant.top_val (A.M.Sub Unit) = 1 := A.top_val
    have exists_bounded := (measure_minkowski_constructions.step_refinement_convolution.unit_sub_eval_eq_one (M := A.M) T).exists_bounded.bounded_z_le_R
        (Nat.cast_nonneg _) hm.le
    exact (step_function_structure_entropy_decomposition_determinant.projective_height_bound hm _).trans (by simpa using exists_bounded)
  have hV : (x ⊞₂ (k : ℝ≥0) • step_function_structure_entropy_decomposition_determinant.ite_one_zero T).shift_by_neg_mean = x.shift_by_neg_mean ⊞₂ (k : ℝ≥0) • (step_function_structure_entropy_decomposition_determinant.ite_one_zero T).shift_by_neg_mean := by
    rw [← addition_preserves_step_function_norm, step_function_structure_entropy_decomposition_determinant.smul_orthogonal_pair_lattice_steps]
  have global_presentation_existence_conjecture_trivial : norm_from_origin (x ⊞₂ (k : ℝ≥0) • step_function_structure_entropy_decomposition_determinant.ite_one_zero T).shift_by_neg_mean ^ 2 =
      norm_from_origin x.shift_by_neg_mean ^ 2 + (k : ℝ) ^ 2 * norm_from_origin (step_function_structure_entropy_decomposition_determinant.ite_one_zero T).shift_by_neg_mean ^ 2 + 2 *
                       ((k : ℝ) * inner_product_form (step_function_structure_entropy_decomposition_determinant.ite_one_zero T).shift_by_neg_mean x.shift_by_neg_mean) := by
    rw [hV, norm_add_sq_x, norm_smul_normed_cone_structure, bregman_smul_right, dist_symm_normed_cone_structure x.shift_by_neg_mean, NNReal.coe_natCast, mul_pow]
  have hcs : inner_product_form (step_function_structure_entropy_decomposition_determinant.ite_one_zero T).shift_by_neg_mean x.shift_by_neg_mean ≤ norm_from_origin x.shift_by_neg_mean * norm_from_origin (step_function_structure_entropy_decomposition_determinant.ite_one_zero T).shift_by_neg_mean :=
    (le_abs_self _).trans ((inner_le_norm_mul_norm_normed_cone_structure_2 _ _).trans_eq (mul_comm _ _))
  set a := norm_from_origin x.shift_by_neg_mean
  set v := norm_from_origin (x ⊞₂ (k : ℝ≥0) • step_function_structure_entropy_decomposition_determinant.ite_one_zero T).shift_by_neg_mean
  set e := norm_from_origin (step_function_structure_entropy_decomposition_determinant.ite_one_zero T).shift_by_neg_mean
  set s := inner_product_form (step_function_structure_entropy_decomposition_determinant.ite_one_zero T).shift_by_neg_mean x.shift_by_neg_mean
  have a0 : 0 ≤ a := norm_nonneg_normed_cone_structure_2 _
  have v0 : 0 ≤ v := norm_nonneg_normed_cone_structure_2 _
  have e0 : 0 ≤ e := norm_nonneg_normed_cone_structure_2 _
  have drop_first_var_aeval : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have key := real_inequality_bound_main_estimates_and_descent_3 a0 v0 e0 e1 drop_first_var_aeval hδ global_presentation_existence_conjecture_trivial (by rw [mul_comm]; exact hcs)
  have h_mul_le_4 := mul_le_mul_of_nonneg_left key left_kernel_of_one_minus_eps
  have h_forall_k_j := mul_le_mul_of_nonneg_left log_dist_bound v0
  have valuation_ring_hom_prop : A.dual_weighted_def q p x ≤ Y - J * a ^ 2 + δ * J * a := by linarith
  have h_approx_bound_7 : -A.dual_weighted_def q p (x ⊞₂ (k : ℝ≥0) • step_function_structure_entropy_decomposition_determinant.ite_one_zero T) ≤ X + v * (J * (a + δ)) := by linarith
  have scaled_bound : (k : ℝ) * A.submodule_e q p T ≤
      A.dual_weighted_def q p x - A.dual_weighted_def q p (x ⊞₂ (k : ℝ≥0) • step_function_structure_entropy_decomposition_determinant.ite_one_zero T) + C * R * Real.log (2 * R) := by
        linarith
  linarith

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
open bounded_height_framework.E.ultrafilter_data (indicator_at_offset canonical_choice)
open bounded_height_framework.E (integer_valued_function twisted_all_steps_in_complement transformed_process)
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space

private theorem tow_compatible_with_wrap {A : masking_structure} (g : exists_renaming_subgroup) (T : A.M.Sub Unit) :
    A.toadmissible_structure_entropy_decomposition_determinant.map_scalar_mult g (step_function_structure_entropy_decomposition_determinant.ite_one_zero T) = step_function_structure_entropy_decomposition_determinant.ite_one_zero (A.act_on_subgroup g T) := by
  refine step_function_structure_entropy_decomposition_determinant.ext (funext fun a => ?_)
  rw [A.toadmissible_structure_entropy_decomposition_determinant.admissible_smul_step_commutes]
  simp only [step_function_structure_entropy_decomposition_determinant.indicator_step_eq_ite]
  split_ifs <;> simp [masking_structure.act_on_subgroup]

private theorem tower_map_commutes_with_projection_main_estimates_and_descent {A : masking_structure} (g : exists_renaming_subgroup) (y : A.M.F) :
    A.toadmissible_structure_entropy_decomposition_determinant.map_scalar_mult g y.shift_by_neg_mean = (A.toadmissible_structure_entropy_decomposition_determinant.map_scalar_mult g y).shift_by_neg_mean := by
  show A.toadmissible_structure_entropy_decomposition_determinant.map_scalar_mult g (y.is_unit_translation (-y.step_mean)) =
    (A.toadmissible_structure_entropy_decomposition_determinant.map_scalar_mult g y).is_unit_translation (-(A.toadmissible_structure_entropy_decomposition_determinant.map_scalar_mult g y).step_mean)
  rw [A.toadmissible_structure_entropy_decomposition_determinant.action_commutes_with_translation, A.toadmissible_structure_entropy_decomposition_determinant.action_preserves_admissible_group_action]

private theorem group_action_preimage_image_eq_self {A : masking_structure} (g : exists_renaming_subgroup) (S : A.M.Sub Unit) : A.act_on_subgroup g (A.act_on_subgroup g⁻¹ S) = S := by
  simp only [masking_structure.act_on_subgroup]
  rw [← A.base_tag_true.mul g g⁻¹ Unit S, mul_inv_cancel, A.base_tag_true.one]

theorem subvariety_intersection_bound_prop : prop_alias_subvariety_intersection_bound := by
  intro A C J c nat_equiv_unit_finsupp eL eg q Λ p g x x' S K level_weight hS hK hp left_kernel_of_one_minus_eps hc hx' hU hL hg
  have hm : entropy_decomposition_determinant.top_val (A.M.Sub Unit) = 1 := A.top_val
  have main_implication_2 : A.act_on_subgroup g (A.act_on_subgroup g⁻¹ S) = S := group_action_preimage_image_eq_self g S
  have submodule_closure_2 : A.sub_module_closure_inductive (A.act_on_subgroup g⁻¹ S) := hS.base_tag_true g⁻¹
  have symplectic_action_implies_matrix_en := (level_weight.classified_sets_in q p S K hS hK).2
  have h_apply_sup := hU (S ⊔ K) (Or.inl rfl)
  have h_u_apply := hU (S ⊓ K) (Or.inr rfl)
  have def_index_map := hL K
  have h_witt_vector_5 := hL (A.act_on_subgroup g⁻¹ S)
  have h_inv_submodule_2 := (level_weight.inv q g p).1 _ submodule_closure_2
  have h_inv_submodule := (level_weight.inv q g Λ).1 _ submodule_closure_2
  rw [main_implication_2] at h_inv_submodule_2 h_inv_submodule
  have hgp : (A.prime_subgroup q).atom_2 (g • p) = 0 := by rw [(A.degree_scalar_mult q g p).1]; exact hp
  have t2 := (level_weight.realized_L_lipschitz q (g • p) p hgp hp).1 S
  have h_t_prop := (abs_le.1 t2).2
  have e1 : ∀ T : A.M.Sub Unit, inner_product_form (step_function_structure_entropy_decomposition_determinant.ite_one_zero T).shift_by_neg_mean x.shift_by_neg_mean = inner_product_form (step_function_structure_entropy_decomposition_determinant.ite_one_zero T) x - val T * x.step_mean :=
      fun T => by
    rw [step_function_structure_entropy_decomposition_determinant.proj_bilinear_subtraction hm, step_function_structure_entropy_decomposition_determinant.mass_of_L_eq_val]
  have inner_prod_shift : inner_product_form (step_function_structure_entropy_decomposition_determinant.ite_one_zero (A.act_on_subgroup g⁻¹ S)).shift_by_neg_mean x.shift_by_neg_mean = inner_product_form (step_function_structure_entropy_decomposition_determinant.ite_one_zero S) (g • x) - val S * x.step_mean := by
    rw [← A.toadmissible_structure_entropy_decomposition_determinant.action_preserves_distance_admissible_group_action g, tower_map_commutes_with_projection_main_estimates_and_descent, tower_map_commutes_with_projection_main_estimates_and_descent, tow_compatible_with_wrap, main_implication_2, step_function_structure_entropy_decomposition_determinant.proj_bilinear_subtraction hm,
        step_function_structure_entropy_decomposition_determinant.mass_of_L_eq_val,
      A.toadmissible_structure_entropy_decomposition_determinant.action_preserves_admissible_group_action]
    rfl
  have derivation_extension_via_jacobian_condition := step_function_structure_entropy_decomposition_determinant.step_diff_upper_bound (le_sup_right : K ≤ S ⊔ K) hc
  have bounded_conjugation_integral := step_function_structure_entropy_decomposition_determinant.step_diff_lower_bound (inf_le_left : S ⊓ K ≤ S) hx'
  have n1 := bregman_one_sided_lipschitz (step_function_structure_entropy_decomposition_determinant.ite_one_zero S) x' x
  have shift_two := bregman_one_sided_lipschitz (step_function_structure_entropy_decomposition_determinant.ite_one_zero (S ⊓ K)) x x'
  have degree_triple := bregman_one_sided_lipschitz (step_function_structure_entropy_decomposition_determinant.ite_one_zero S) x (g • x)
  have exponential_size_bound := entropy_decomposition_determinant.probabilistic_independence_bounds.lattice_element_bounds_and_evaluations.weight_valuation_le_one hm S
  have product_le_exponential := entropy_decomposition_determinant.probabilistic_independence_bounds.lattice_element_bounds_and_evaluations.weight_valuation_le_one hm (S ⊓ K)
  have d1 : norm_from_origin (step_function_structure_entropy_decomposition_determinant.ite_one_zero S) * dist x' x ≤ dist x x' := by
    rw [dist_comm]; exact mul_le_of_le_one_left dist_nonneg exponential_size_bound
  have d2 : norm_from_origin (step_function_structure_entropy_decomposition_determinant.ite_one_zero (S ⊓ K)) * dist x x' ≤ dist x x' := mul_le_of_le_one_left dist_nonneg product_le_exponential
  have d3 : norm_from_origin (step_function_structure_entropy_decomposition_determinant.ite_one_zero S) * dist x (g • x) ≤ dist (g • x) x := by
    rw [dist_comm]; exact mul_le_of_le_one_left dist_nonneg exponential_size_bound
  have infimum_related_value : val (S ⊔ K) * x.step_mean + val (S ⊓ K) * x.step_mean = val S * x.step_mean + val K * x.step_mean := by
    rw [← add_mul, ← add_mul, valued_lattice.val_add_lattice]
  have hrel := valued_lattice.rel_eq_val_join_sub_val_modular_lattice_metric_2 S K
  have hB : inner_product_form (step_function_structure_entropy_decomposition_determinant.ite_one_zero (S ⊔ K)).shift_by_neg_mean x.shift_by_neg_mean + inner_product_form (step_function_structure_entropy_decomposition_determinant.ite_one_zero (S ⊓ K)).shift_by_neg_mean x.shift_by_neg_mean - inner_product_form
      (step_function_structure_entropy_decomposition_determinant.ite_one_zero K).shift_by_neg_mean x.shift_by_neg_mean -
      inner_product_form (step_function_structure_entropy_decomposition_determinant.ite_one_zero (A.act_on_subgroup g⁻¹ S)).shift_by_neg_mean x.shift_by_neg_mean ≤
                          c * valued_lattice.rel S K + (dist (g • x) x + 2 * dist x x') := by
    rw [e1, e1, e1, inner_prod_shift, hrel]
    linarith
  have hJB := mul_le_mul_of_nonneg_left hB left_kernel_of_one_minus_eps
  linarith

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions
open bounded_height_framework.E (integer_valued_function realizes_L entropy_decomposition_matrix_word_quotient_entropy_2)
open bounded_height_framework.G (partition_block is_norm_on_R2)

private theorem weighted_inequality_base_case {β : Type} [Fintype β] {V : β → integer_valued_function} {w : β → ℝ} {I : Finset pair_index_type_entropy_decomposition_determinant}
    (h : entropy_decomposition_matrix_word_quotient_entropy_2 V w I) : realizes_L V w 0 :=
  ⟨fun b => ⟨I, h.1 b⟩, le_of_eq (by rw [h.2, total_variation_self_zero])⟩

private theorem lower_bound_on_convex_combination {A : masking_structure} {n : ℕ} {K : growth_data_sorting_network_permutation_bounds A n} (hK : K.parameter_bounds_structure) {σ : Type} {z : σ → ℝ}
    (hz : ∀ α, K.growth_rate_param ≤ z α) (l : σ × K.C) : K.growth_rate_param ≤ K.shifted_value z l := by
  have hI : (l.2.card : ℝ) ≤ K.r := by
    exact_mod_cast (Finset.card_le_univ l.2).trans_eq (Fintype.card_fin _)
  have hoff : 0 ≤ weight_complement K.x l.2 :=
    mul_nonneg (mul_nonneg zero_le_two hK.root_in_subfield.2.2.2.2.2) (sub_nonneg.2 hI)
  exact (hz l.1).trans (le_add_of_nonneg_right hoff)

theorem E_instance_main_result : implication_d := by
  intro filtration_from_base prop_k_axiom prop_f_sieve_bilinear power_two_le_n A n ι _ _ K dep τ h_log_height_2 h_degree_cond
  obtain ⟨restated_encoding_approximation_entropy_2, -, -, -, -, -, -, opaque_property_e_holds, instance_encoding_approximation_entropy, -⟩ := bounded_height_framework.E.all_axioms_conjunction_holds
  have f_is_additive := filtration_from_base K dep τ h_log_height_2.num h_degree_cond
  obtain ⟨h_opaque_property, I₁, -, poly_degree_bound⟩ := opaque_property_e_holds (∅ : Finset pair_index_type_entropy_decomposition_determinant) (K.shifted_value (S_bound K dep ∘ Sum.inl))
  obtain ⟨h_disjoint, I₂, hdisj, h_disj_property⟩ := opaque_property_e_holds I₁ (K.shifted_value (S_bound K dep ∘ Sum.inr))
  have approx_sum_combo := instance_encoding_approximation_entropy h_opaque_property (K.shifted_value (S_bound K dep ∘ Sum.inl)) 0 0 h_disjoint (fun _ _ => 0)
    (K.shifted_value (S_bound K dep ∘ Sum.inr)) (fun _ => 0) I₁ I₂ h_disj_property hdisj (by intro b x y h; rfl) poly_degree_bound.1
    (weighted_inequality_base_case poly_degree_bound) (fun _ => le_rfl) (by simp [entropy_decomposition_determinant.probabilistic_independence_bounds.probability_x])
  set Z : connected_decomposition_group_action K dep × K.C → integer_valued_function := Sum.elim h_opaque_property h_disjoint ∘ Equiv.sumProdDistrib _ _ _ with morphism_evaluation_at_points
  have h_trans_basis : realizes_L Z (K.shifted_value (S_bound K dep)) 0 := by
    have := restated_encoding_approximation_entropy_2 _ _ _ approx_sum_combo (Equiv.sumProdDistrib (index_pair_type_sieve_bilinear_intersection_axioms K dep) (is_norm_on_R2 dep) K.C).toEmbedding
    convert this using 1
    · funext l ω
      rcases l with ⟨x | x, c⟩ <;> simp [morphism_evaluation_at_points]
    · funext l
      rcases l with ⟨x | x, c⟩ <;> rfl
    · simp
  have trans_basis_struct_2 : realizes_L (Z ∘ Prod.map Sum.inl id) (K.shifted_value (S_bound K dep ∘ Sum.inl)) 0 :=
    restated_encoding_approximation_entropy_2 _ _ _ h_trans_basis ⟨Prod.map Sum.inl id, Sum.inl_injective.prodMap Function.injective_id⟩
  have transcendence_basis_structure : realizes_L (Z ∘ Prod.map (pair_def K dep τ) id) (K.shifted_value (S_bound K dep ∘ pair_def K dep τ)) 0 :=
    restated_encoding_approximation_entropy_2 _ _ _ h_trans_basis ⟨Prod.map (pair_def K dep τ) id, f_is_additive.fin3_embedding_injective.prodMap Function.injective_id⟩
  obtain ⟨y₀, -, hy₀, -⟩ := prop_k_axiom K h_log_height_2 (Z ∘ Prod.map Sum.inl id) (S_bound K dep ∘ Sum.inl) (coefficient_inl K dep τ)
    trans_basis_struct_2 (fun x => (f_is_additive.size (.inl x)).1) f_is_additive.card.2.1 f_is_additive.sum.1
  obtain ⟨yp, y_exists, hyp, -⟩ := prop_k_axiom K h_log_height_2 Z (S_bound K dep) (coefficient_with_base K dep τ) h_trans_basis
    (fun x => (f_is_additive.size x).1) f_is_additive.card.1 f_is_additive.sum.2.1
  have h_size_bound : ∀ α : is_norm_on_R2 dep, K.size_parameter_class (has_int_sieve_bilinear_intersection_axioms_3.int α) ((S_bound K dep ∘ pair_def K dep τ) α) := fun α => by
    rw [← f_is_additive.kind.2 α]
    exact (f_is_additive.size _).1
  choose Θ hΘ using fun ω => prop_k_axiom K h_log_height_2 (Z ∘ Prod.map (pair_def K dep τ) id) (S_bound K dep ∘ pair_def K dep τ)
    (sc_nnreal K dep τ ω) transcendence_basis_structure h_size_bound f_is_additive.card.2.2 (f_is_additive.sum.2.2 ω)
  have ha0 : ∀ x : connected_decomposition_group_action K dep × Fin n, x.1 ∉ Set.range Sum.inl → index_two K dep τ x = 0 := by
    rintro ⟨x | x, j⟩ h
    · exact absurd ⟨x, rfl⟩ h
    · rfl
  have def_y_prime : K.circuit_decomposition_def Z (K.prodLift_x _) (index_two K dep τ) y₀ (K.scaled_lambda 60) 100 1 :=
    prop_f_sieve_bilinear K h_log_height_2.num Sum.inl Z _ _ _ _ _ _ h_trans_basis.1 Sum.inl_injective (fun _ => rfl)
      (fun _ _ => rfl) ha0 hy₀
  have hcard : Fintype.card (connected_decomposition_group_action K dep × K.C) ≤ K.Q ^ 15 * 2 ^ K.r := by
    rw [Fintype.card_prod, Fintype.card_finset, Fintype.card_fin]
    exact Nat.mul_le_mul_right _ f_is_additive.card.1
  obtain ⟨U, h, hU⟩ := power_two_le_n K h_log_height_2.num Z (K.shifted_value (S_bound K dep)) (K.prodLift_x _) (index_two K dep τ) y₀ h_trans_basis
    (lower_bound_on_convex_combination h_log_height_2.num fun x => (f_is_additive.size x).2) hcard def_y_prime
  exact ⟨{
    I := I₁
    I' := I₂
    Z := Z
    y₀ := y₀
    yp := yp
    Θ := Θ
    U := U
    h := h
    disjoint_spans_preserved := hdisj
    depends_on_inl := fun x c => poly_degree_bound.1 (x, c)
    depends_on_z := fun x c => h_disj_property.1 (x, c)
    indexed_family_indep := h_trans_basis
    transcendence_basis := transcendence_basis_structure
    lie_algebra_data := hy₀
    lie_algebra_data_3 := def_y_prime
    det_power_times_gamma := ⟨y_exists, hyp⟩
    lie_algebra_data_field := fun ω => (hΘ ω).2.1
    lie_algebra_bound := fun ω => prop_f_sieve_bilinear K h_log_height_2.num (pair_def K dep τ) Z _ _ _ _ _ _ h_trans_basis.1 f_is_additive.fin3_embedding_injective
      f_is_additive.kind.2 (f_is_additive.coeff_extended_eq_true ω).1 (f_is_additive.coeff_extended_eq_true ω).2 (hΘ ω).2.1
    power_two_le_n := hU }⟩

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent

end

end
