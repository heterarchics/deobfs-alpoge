module

public import Proofs.norm_lattice_join

@[expose] public section

open Filter Module Submodule
open scoped NNReal
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.Top
open normed_smul_metric_space
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M : finite_strict_complete_distance.{0} K} {a : group_action_on_matroid (eventually_basis_fixing_subgroup p) M}
  {Q : single_map_equivalence_data a}
def step_integral (Q : single_map_equivalence_data a) (B : multiplicative_submultiplicative p) : M.F := haveI : Nonempty M.F := ⟨0⟩; Classical.epsilon (greedy_basis_inductive Q B)

variable {B B' C : multiplicative_submultiplicative p} {ξ : M.F} {d : finsupp_zmod_p p}
theorem epsilon_choice_satisfies_predicate (Q : single_map_equivalence_data a) (B : multiplicative_submultiplicative p) [FiniteDimensional (ZMod p) B] : greedy_basis_inductive Q B (step_integral Q B) :=
  Classical.epsilon_spec (exists_good_vector Q B)

variable (hQ : Q.support_function_maximizer_membership)
include hQ
theorem epsilon_choice_bot_is_zero : step_integral Q ⊥ = 0 := (epsilon_choice_satisfies_predicate Q ⊥).lift_ae_eq_implies_eq hQ .bot
theorem quadratic_form_extension [FiniteDimensional (ZMod p) B] (hd : d ∉ B) :
    step_integral Q (row_update_single d ⊔ B) = Q.F d ⊞₂ step_integral Q B := by
  exact (epsilon_choice_satisfies_predicate Q _).lift_ae_eq_implies_eq hQ ((epsilon_choice_satisfies_predicate Q B).step hd)
theorem quadratic_form_singleton (hd : d ≠ 0) : step_integral Q (row_update_single d) = Q.F d := by
  simpa [epsilon_choice_bot_is_zero hQ] using quadratic_form_extension hQ (B := ⊥) (by simpa using hd)
theorem quadratic_form_map_equivariance (g : eventually_basis_fixing_subgroup p) (B : multiplicative_submultiplicative p) [FiniteDimensional (ZMod p) B] :
    a.to_module_map g (step_integral Q B) = step_integral Q (B.map g.1.toLinearMap) := by
  exact ((epsilon_choice_satisfies_predicate Q B).map g).lift_ae_eq_implies_eq hQ (epsilon_choice_satisfies_predicate Q _)
theorem quadratic_form_norm_squared (B : multiplicative_submultiplicative p) [FiniteDimensional (ZMod p) B] :
    p_adic_norm_formula (step_integral Q B) ^ 2 = e_is_idempotent Q * finrank (ZMod p) B := (epsilon_choice_satisfies_predicate Q B).norm_sq_of_G_eq_j_times_v hQ
theorem subspace_min_bound [FiniteDimensional (ZMod p) B] (le : C ≤ B) {t : ℝ}
    (ht : ∀ u ∈ B, u ≠ 0 → t ≤ fin_sum_inclusion ξ (Q.F u)) :
    fin_sum_inclusion ξ (step_integral Q C) - t * finrank (ZMod p) C ≤ fin_sum_inclusion ξ (step_integral Q B) - t * finrank (ZMod p) B := by
  refine induction_from_shifted_base (P := fun D => fin_sum_inclusion ξ (step_integral Q C) - t * finrank (ZMod p) C ≤
    fin_sum_inclusion ξ (step_integral Q D) - t * finrank (ZMod p) D) le le_rfl fun D d derivation_basis_derivation_wronskian_galois_invariance d_a_param lifted_derivation ih => ?_
  have := Submodule.finiteDimensional_of_le derivation_basis_derivation_wronskian_galois_invariance
  rw [quadratic_form_extension hQ lifted_derivation, adjoin_vector_increases_dim_by_one lifted_derivation]
  linarith [additive_pairing ξ (Q.F d) (step_integral Q D), ht d d_a_param (not_in_basis_implies_nonzero lifted_derivation)]
theorem subspace_pairing_value [FiniteDimensional (ZMod p) B] (le : C ≤ B) :
    fin_sum_inclusion (step_integral Q C) (step_integral Q B) = e_is_idempotent Q * finrank (ZMod p) C := by
  have := Submodule.finiteDimensional_of_le le
  have lines := (epsilon_choice_satisfies_predicate Q B).bound_from_predicate hQ
  have up := subspace_min_bound hQ le lines
  rw [norm_sq_eq_sq_norm, quadratic_form_norm_squared hQ, sub_self] at up
  linarith [(epsilon_choice_satisfies_predicate Q C).metric_inequality_base_case fun u hu u0 => lines u (le hu) u0, hermitian_trace_form_symmetric (step_integral Q C) (step_integral Q B)]
theorem rank_bound_via_submodule_product_inequality [FiniteDimensional (ZMod p) B] [FiniteDimensional (ZMod p) B'] (le : C ≤ B)
    (le' : C ≤ B') : e_is_idempotent Q * finrank (ZMod p) C ≤ fin_sum_inclusion (step_integral Q B) (step_integral Q B') := by
  have h := subspace_min_bound hQ le' (ξ := step_integral Q B) (t := 0) fun u _ u0 =>
    (hermitian_trace_form_symmetric _ _).trans_ge ((epsilon_choice_satisfies_predicate Q B).good_vector_norm_nonneg u0)
  linarith [subspace_pairing_value hQ le, hermitian_trace_form_symmetric (step_integral Q C) (step_integral Q B)]
theorem relation_holds_on_finset_span {n n' : M.F} (h : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair n n') (hk : ∀ i, step_function_structure_entropy_decomposition_determinant.good_matrix_predicate n n' (Q.F (e p i)))
    (s : Finset ℕ) : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate n n' (step_integral Q (submodule_finite_support_basis p s)) := by
  induction s using Finset.induction_on with
  | empty => rw [supported_empty_is_bot_epsilon_choice_greedy_basis_3, epsilon_choice_bot_is_zero hQ]; exact (h.bilinear_form_tau_equivalence _).2 (relation_at_zero _ _)
  | insert i s hi ih =>
    rw [supported_insert_decomposition, quadratic_form_extension hQ (basis_mem_supported_iff.not.2 hi)]
    exact (h.bilinear_form_tau_equivalence _).2 (valid_params_probabilistic_independence_bounds.box h ((h.bilinear_form_tau_equivalence _).1 (hk i)) ((h.bilinear_form_tau_equivalence _).1 ih))
omit hQ in
theorem eval_zero_on_generator {G : full_equivalence_data a} (h : Q.bounded_pairwise_condition G) (i : ℕ) : G.pairwise_condition_abbreviation 0 (Q.F (e p i)) := by
  obtain hi | hi := lt_or_ge i 2
  · interval_cases i; exacts [h.1, h.2]
  let g := swap_as_eventually_basis_fixing_element p 1 i
  have ⟨e0, s0⟩ : g.1 (e p 0) = e p 0 ∧ twist_by_subgroup_element g (dual_eval_map p 0) = dual_eval_map p 0 := by
    simp [g, swap_as_eventually_basis_fixing_element, Equiv.swap_apply_of_ne_of_ne zero_ne_one (by omega : 0 ≠ i)]
  rw [twist_by_subgroup_element] at s0
  have e1 : g.1 (e p 1) = e p i := by simp [g, swap_as_eventually_basis_fixing_element]
  change step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (G.F (e p 0)) (G.H (dual_eval_map p 0)) _
  rw [← e0, ← s0, ← e1, ← G.module_map_equiv g _ (basis_ne_zero_x 0), ← G.module_map_eq g _ (basis_vector_is_finite_support 0),
    ← Q.module_map_equiv g _ (basis_ne_zero_x 1)]
  exact (preserves_relation_matroid_filtration_valuation_3 _ _).2 h.2

end entropy_decomposition_determinant.probabilistic_independence_bounds.Top
