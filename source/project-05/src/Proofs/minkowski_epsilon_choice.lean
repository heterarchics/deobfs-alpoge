module

public import Proofs.quadratic_form_distance

@[expose] public section

open Filter Module Submodule
open scoped NNReal
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.Top
open normed_smul_metric_space
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M : finite_strict_complete_distance.{0} K} {a : group_action_on_matroid (eventually_basis_fixing_subgroup p) M} {Q : single_map_equivalence_data a}

def step_integral (Q : single_map_equivalence_data a) (B : multiplicative_submultiplicative p) : M.F := haveI : Nonempty M.F := ⟨0⟩; Classical.epsilon (greedy_basis_inductive Q B)

variable {B B' C : multiplicative_submultiplicative p} {ξ : M.F} {d : finsupp_zmod_p p}
theorem epsilon_choice_satisfies_predicate (Q : single_map_equivalence_data a) (B : multiplicative_submultiplicative p) [FiniteDimensional (ZMod p) B] : greedy_basis_inductive Q B (step_integral Q B) :=
  Classical.epsilon_spec (greedy_exists Q B)

variable (hQ : Q.support_function_maximizer_membership)
include hQ
theorem epsilon_choice_bot_is_zero : step_integral Q ⊥ = 0 := (epsilon_choice_satisfies_predicate Q ⊥).unique_2 hQ .bot
theorem epsilon_choice_sup_decomposition [FiniteDimensional (ZMod p) B] (hd : d ∉ B) : step_integral Q (span_single d ⊔ B) = Q.F d ⊞₂ step_integral Q B :=
  (epsilon_choice_satisfies_predicate Q _).unique_2 hQ ((epsilon_choice_satisfies_predicate Q B).step hd)
theorem epsilon_choice_span_single (hd : d ≠ 0) : step_integral Q (span_single d) = Q.F d := by
  simpa [epsilon_choice_bot_is_zero hQ] using epsilon_choice_sup_decomposition hQ (B := ⊥) (d := d) (by simpa using hd)
theorem epsilon_choice_equivariance (g : eventually_basis_fixing_subgroup p) (B : multiplicative_submultiplicative p) [FiniteDimensional (ZMod p) B] :
    a.to_module_map g (step_integral Q B) = step_integral Q (B.map g.1.toLinearMap) := ((epsilon_choice_satisfies_predicate Q B).map g).unique_2 hQ (epsilon_choice_satisfies_predicate Q _)
theorem discriminant_of_epsilon_choice (B : multiplicative_submultiplicative p) [FiniteDimensional (ZMod p) B] : norm_from_origin (step_integral Q B) ^ 2 = product_matroid Q * finrank (ZMod p) B :=
  (epsilon_choice_satisfies_predicate Q B).rep_norm_squared hQ
theorem epsilon_choice_monotonicity_bound [FiniteDimensional (ZMod p) B] (le : C ≤ B) {t : ℝ} (ht : ∀ u ∈ B, u ≠ 0 → t ≤ inner_product_form ξ (Q.F u)) :
    inner_product_form ξ (step_integral Q C) - t * finrank (ZMod p) C ≤ inner_product_form ξ (step_integral Q B) - t * finrank (ZMod p) B := by
  refine weight_induction_step (P := fun D => _ ≤ inner_product_form ξ (step_integral Q D) - t * finrank (ZMod p) D) le le_rfl
    fun D d hD hd hd' ih => ?_
  have := finiteDimensional_of_le hD
  rw [epsilon_choice_sup_decomposition hQ hd', span_outside_dim_increases_by_one hd']
  linarith [inner_add_le_right ξ (Q.F d) (step_integral Q D), ht d hd (not_in_span_implies_nonzero hd')]
theorem distance_between_epsilon_choices [FiniteDimensional (ZMod p) B] (le : C ≤ B) :
    inner_product_form (step_integral Q C) (step_integral Q B) = product_matroid Q * finrank (ZMod p) C := by
  have := finiteDimensional_of_le le
  have lines := (epsilon_choice_satisfies_predicate Q B).greedy_minimality hQ
  have up := epsilon_choice_monotonicity_bound hQ le lines
  rw [dist_self_eq_norm_sq, discriminant_of_epsilon_choice hQ] at up
  rw [dist_symm_normed_cone_structure]
  exact le_antisymm (by linarith) ((epsilon_choice_satisfies_predicate Q C).greedy_norm_lower_bound fun u hu => lines u (le hu))
theorem lower_bound_distance_epsilon_choices [FiniteDimensional (ZMod p) B] [FiniteDimensional (ZMod p) B'] (le : C ≤ B) (le' : C ≤ B') :
    product_matroid Q * finrank (ZMod p) C ≤ inner_product_form (step_integral Q B) (step_integral Q B') := by
  have up := epsilon_choice_monotonicity_bound hQ le' (t := 0) fun u _ hu => dist_symm_normed_cone_structure (Q.F u) _ ▸ (epsilon_choice_satisfies_predicate Q B).greedy_nonneg_pairing hu
  rw [dist_symm_normed_cone_structure, distance_between_epsilon_choices hQ le] at up
  linarith
theorem epsilon_choice_preserves_relation {n n' : M.F} (h : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair n n') (hk : ∀ i, step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels n n' (Q.F (e p i))) (s : Finset ℕ) :
    step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels n n' (step_integral Q (mv_polynomial_var_image p s)) := by
  induction s using Finset.induction_on with
  | empty => rw [supported_empty_is_bot_epsilon_choice_greedy_basis_2, epsilon_choice_bot_is_zero hQ]; exact h.mirror_eq_alternate_char.2 (dist_relation_zero _ _)
  | insert i s hi ih =>
    rw [supported_insert_decompose, epsilon_choice_sup_decomposition hQ (mt mem_span_single_iff_mem_finset.1 hi)]
    exact h.mirror_add (hk i) ih

omit hQ in
theorem valuation_nonneg_at_zero {G : full_equivalence_data a} (h : Q.bounded_pairwise_condition G) (i : ℕ) : G.pairwise_condition_abbreviation 0 (Q.F (e p i)) := by
  obtain rfl | hi := eq_or_ne i 0
  · exact h.1
  have fix : Equiv.swap 1 i 0 = 0 := Equiv.swap_apply_of_ne_of_ne zero_ne_one hi.symm
  have indicator_weighted_sum_circuit_complexity_encoding := (isometry_preserves_ternary_relation_iff (a.hom (swap_as_eventually_basis_fixing_element p 1 i)) (a.log_cubed_bound _ Unit)).2 h.2
  rw [← group_action_on_matroid.to_module_map, ← group_action_on_matroid.to_module_map, ← group_action_on_matroid.to_module_map, G.module_map_equiv _ _ (basis_ne_zero_x 0), G.module_map_eq _ _ (dual_basis_finite_support 0),
    Q.module_map_equiv _ _ (basis_ne_zero_x 1)] at indicator_weighted_sum_circuit_complexity_encoding
  have form : finite_support_shift (swap_as_eventually_basis_fixing_element p 1 i) (dual_eval_map p 0) = dual_eval_map p 0 := by rw [swap_as_eventually_basis_fixing_element, perm_action_on_coeff, fix]
  rw [finite_support_shift] at form
  rwa [form, swap_as_eventually_basis_fixing_element, perm_action_on_basis_probabilistic_independence_bounds, perm_action_on_basis_probabilistic_independence_bounds, fix, Equiv.swap_apply_left] at indicator_weighted_sum_circuit_complexity_encoding

end entropy_decomposition_determinant.probabilistic_independence_bounds.Top
