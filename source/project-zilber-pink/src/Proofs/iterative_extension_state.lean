import Proofs.sieve_bilinear_implication_chain
import Proofs.q_power_monotonicity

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
  w : R → V → A.main_hypotheses_bundle_automorphic_transfer_framework_2
  a : R × Fin n → ℝ≥0
  y : A.M.F
  e : ℝ
  c : ℕ

attribute [local instance] partial_rref_form.fintype_v partial_rref_form.decidable_eq_val partial_rref_form.fintype_ring partial_rref_form.decidable_eq_r

variable {A : masking_structure} {n : ℕ}

def combined_condition_predicate (K : growth_data_sorting_network_permutation_bounds A n) (s : partial_rref_form A n) (p : exists_renaming_subgroup × (s.V → integer_valued_function)) : Prop :=
  realizes_L (Sum.elim s.Z p.2) (Sum.elim s.z s.z) 0 ∧
    K.lie_algebra_data (Sum.elim s.Z p.2) (sum_elim_weight s.w s.w) (sum_elim_coeff s.a s.a) (s.y ⊞₂ p.1 • s.y)
      (2 * s.e + 1) 100 (2 * s.c + 1) ∧
    h_mu_property K.S (sum_elim_coeff s.a s.a) 0 = √2 * h_mu_property K.S s.a 0

open Classical in
def one_point_case_split_teichmuller_lift_aggregation (K : growth_data_sorting_network_permutation_bounds A n) (s : partial_rref_form A n) : exists_renaming_subgroup × (s.V → integer_valued_function) :=
  if h : ∃ p, combined_condition_predicate K s p then h.choose else (1, s.Z)

theorem pick_extension_satisfies_condition {K : growth_data_sorting_network_permutation_bounds A n} {s : partial_rref_form A n} (h : ∃ p, combined_condition_predicate K s p) :
    combined_condition_predicate K s (one_point_case_split_teichmuller_lift_aggregation K s) := by
  unfold one_point_case_split_teichmuller_lift_aggregation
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
  Z := Sum.elim s.Z (one_point_case_split_teichmuller_lift_aggregation K s).2
  z := Sum.elim s.z s.z
  w := sum_elim_weight s.w s.w
  a := sum_elim_coeff s.a s.a
  y := s.y ⊞₂ (one_point_case_split_teichmuller_lift_aggregation K s).1 • s.y
  e := 2 * s.e + 1
  c := 2 * s.c + 1

def iterate_next (K : growth_data_sorting_network_permutation_bounds A n) (s₀ : partial_rref_form A n) : ℕ → partial_rref_form A n
  | 0 => s₀
  | l + 1 => next K (iterate_next K s₀ l)

structure state_invariant_iterative_extension_state_invariant_2 (K : growth_data_sorting_network_permutation_bounds A n) (N : ℕ) (g : ℝ) (l : ℕ) (s : partial_rref_form A n) : Prop where
  indexed_family_indep : realizes_L s.Z s.z 0
  size : ∀ α, K.growth_rate_param ≤ s.z α
  card : Fintype.card s.V ≤ 2 ^ l * N
  rep : K.lie_algebra_data s.Z s.w s.a s.y s.e 100 s.c
  err : s.e + 1 = 2 ^ l * (K.scaled_lambda 60 + 1)
  finsupp_of_tuple : s.c + 1 = 2 ^ (l + 1)
  gram : h_mu_property K.S s.a 0 = √2 ^ l * g

theorem two_pow_le_V_pow {K : growth_data_sorting_network_permutation_bounds A n} (hK : K.parameter_constraints_scaled_element_existence) {l : ℕ} (hl : l ≤ K.j₀) :
    2 ^ (l + 1) ≤ 4 * K.Q ^ 42 := by
  have h₁ : 2 ^ l ≤ 2 ^ K.j₀ := Nat.pow_le_pow_right (by norm_num) hl
  rw [pow_succ]
  linarith [hK.depth.2.1]

theorem invariant_step {K : growth_data_sorting_network_permutation_bounds A n} (hK : K.parameter_constraints_scaled_element_existence) (hD : doubling_approximation_via_group_element) {N : ℕ} {g : ℝ} {l : ℕ}
    {s : partial_rref_form A n} (hl : l < K.j₀) (I : state_invariant_iterative_extension_state_invariant_2 K N g l s) :
    state_invariant_iterative_extension_state_invariant_2 K N g (l + 1) (next K s) := by
  have hc : 2 * s.c ≤ K.Q ^ 60 := by
    have h₁ : 2 ^ (l + 1 + 1) ≤ 4 * K.Q ^ 42 := two_pow_le_V_pow hK hl
    have h₂ := hK.hundred_q_pow_i_le_q_pow_j_nat (i := 42) (j := 60) (by norm_num)
    have h₃ : 2 ^ (l + 1 + 1) = 2 * 2 ^ (l + 1) := by rw [pow_succ, mul_comm]
    linarith [I.finsupp_of_tuple]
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
    linarith [I.finsupp_of_tuple]
  · change h_mu_property K.S (sum_elim_coeff s.a s.a) 0 = √2 ^ (l + 1) * g
    rw [h₃, I.gram, pow_succ]
    ring

theorem invariant_iteration {K : growth_data_sorting_network_permutation_bounds A n} (hK : K.parameter_constraints_scaled_element_existence) (hD : doubling_approximation_via_group_element) {N : ℕ} {g : ℝ} {s₀ : partial_rref_form A n}
    (h₀ : state_invariant_iterative_extension_state_invariant_2 K N g 0 s₀) : ∀ l ≤ K.j₀, state_invariant_iterative_extension_state_invariant_2 K N g l (iterate_next K s₀ l)
  | 0, _ => h₀
  | l + 1, hl => invariant_step hK hD hl (invariant_iteration hK hD h₀ l (Nat.le_of_succ_le hl))

theorem final_bound_iterative_extension_state_invariant_2 {K : growth_data_sorting_network_permutation_bounds A n} (hK : K.parameter_constraints_scaled_element_existence) (hM : all_kernels_are_good) (hB : main_approximation_existence_statement) (hR : approximation_distance_and_norm_bounds)
    {N : ℕ} (hN : N ≤ K.Q ^ 15 * 2 ^ K.r) {g : ℝ} {l : ℕ} {s : partial_rref_form A n} (hl : l ≤ K.j₀)
    (I : state_invariant_iterative_extension_state_invariant_2 K N g l s) :
    K.good_sequence_condition_witness_weighted_valuation (K.Q ^ 43) s.y ∧ p_adic_norm_formula s.y.is_rat_of ≤ √2 ^ l * g + 2 ^ l * (2 * K.scaled_lambda 60) := by
  have h₄ := two_pow_le_V_pow hK hl
  have h_indep_e4_e3 := hK.hundred_q_pow_i_le_q_pow_j_nat (i := 42) (j := 43) (by norm_num)
  have pow_le_pow_7 := hK.hundred_q_pow_i_le_q_pow_j_nat (i := 42) (j := 59) (by norm_num)
  have h_q_pow_le := hK.hundred_q_pow_i_le_q_pow_j_nat (i := 57) (j := 60) (by norm_num)
  have fiber_count_indexed := I.finsupp_of_tuple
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
  have h_sum_bound_4 := I.err
  rw [I.gram] at h_red
  linarith [(abs_sub_le_iff.1 h_red).1]

end decomposition_data_entropy_decomposition_determinant

open decomposition_data_entropy_decomposition_determinant in
theorem main_theorem_main_estimates_and_descent_3 : disjoint_partition_structure := by
  intro hM _ hB hR hD A n K hK 𝒜 σ _ _ _ _ Z z w a y h_trans_basis hsize hcard hrep
  let s₀ : partial_rref_form A n := ⟨𝒜, σ, inferInstance, inferInstance, inferInstance, inferInstance,
    Z, z, w, a, y, K.scaled_lambda 60, 1⟩
  have h₀ : state_invariant_iterative_extension_state_invariant_2 K (K.Q ^ 15 * 2 ^ K.r) (h_mu_property K.S a 0) 0 s₀ :=
    ⟨h_trans_basis, hsize, by simpa using hcard, hrep, by simp [s₀], by simp [s₀], by simp [s₀]⟩
  refine ⟨fun l => (iterate_next K s₀ l).y, fun l => (one_point_case_split_teichmuller_lift_aggregation K (iterate_next K s₀ l)).1, rfl, fun _ => rfl, ?_⟩
  intro l hl
  exact final_bound_iterative_extension_state_invariant_2 hK hM hB hR le_rfl hl (invariant_iteration hK hD h₀ l hl)

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
