import Proofs.prime_sum_tree_bounds

open scoped NNReal BigOperators

noncomputable section

namespace multivariate_polynomial_homogeneous.gaussian_prime_sum_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space valued_lattice

private theorem red_val_eq_val (A : adelic_structure) (P : Nat.Primes) (U : A.M.Sub Unit) :
    val (A.red P U) = val U :=
  A.preserves_lattice_configuration_box_element P U

private theorem red_join_sub_bound (A : adelic_structure) (d : entropy_structure A) (P : Nat.Primes)
    {U U' : A.M.Sub Unit} (h : A.sub_module_closure_inductive U) (h' : A.sub_module_closure_inductive U') :
    val (A.red P (U ⊔ U')) - val (A.red P U ⊔ A.red P U') ≤ A.prime_join_defect P U U' := by
  have fin := adelic_structure.smith_invariant_finite_of_valuation_finite P
    (d.summable (Matrix.fromCols (1 : Matrix Unit Unit ℤ) 1) _ (adelic_structure.vanishing_product h h'))
  have cast : ∀ (K : Type) [CommRing K],
      matrix_map_int_to_ring K (Matrix.fromCols (1 : Matrix Unit Unit ℤ) (1 : Matrix Unit Unit ℤ)) =
        Matrix.fromCols 1 1 :=
    fun K _ => by ext i (j | j) <;> simp
  obtain ⟨le, index⟩ := A.transfer_map_matrix_compatibility P (Matrix.fromCols (1 : Matrix Unit Unit ℤ) 1) (adelic_structure.sub_equiv_congr U U')
  have bound := ENNReal.toReal_mono fin index
  rw [finite_strict_complete_distance.rel_toReal_eq_rank_sub le, ← adelic_structure.smith_invariant_to_real, ← adelic_structure.adic_val_eq_smith_invariant_identity] at bound
  simpa only [adelic_structure.sub_equiv_congr, cast, A.transfer_map_commutes_with_sup, matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_fromCols, matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_one,
    finite_strict_complete_distance.val_unfold] using bound

theorem main_result_8 : reduction_preserves_lattice_ops := by
  intro A d P U U' h h'
  have bound := red_join_sub_bound A d P h h'
  rw [dist_comm_modular_lattice_metric_2, dist_eq_rank_sub ((A.red P).mono.le_map_sup U U'),
    dist_eq_rank_sub ((A.red P).mono.map_inf_le U U')]
  have := val_add_lattice U U'
  have := val_add_lattice (A.red P U) (A.red P U')
  simp only [red_val_eq_val] at *
  constructor <;> linarith

private theorem subadditivity_join {L : Type*} [Lattice L] [valued_lattice L] (a a' b b' : L) :
    join_meet_val_diff (a ⊔ a') (b ⊔ b') ≤ join_meet_val_diff a b + join_meet_val_diff a' b' := by
  have := dist_sup_le_dist a' b' b
  rw [sup_comm a', sup_comm b'] at this
  linarith [triangle_inequality_relation (a ⊔ a') (b ⊔ a') (b ⊔ b'), dist_sup_le_dist a b a']

private theorem subadditivity_meet {L : Type*} [Lattice L] [valued_lattice L] (a a' b b' : L) :
    join_meet_val_diff (a ⊓ a') (b ⊓ b') ≤ join_meet_val_diff a b + join_meet_val_diff a' b' := by
  have := dist_inf_le_dist a' b' b
  rw [inf_comm a', inf_comm b'] at this
  linarith [triangle_inequality_relation (a ⊓ a') (b ⊓ a') (b ⊓ b'), dist_inf_le_dist a b a']

private theorem eval_of_support_subset (A : adelic_structure) {α : Type} (f : α → A.M.Sub Unit) (x : boolean_formula α)
    (hx : x.holds_free_lattice_evaluation fun a => A.sub_module_closure_inductive (f a)) : A.sub_module_closure_inductive (x.eval f) := by
  induction x with
  | atom a => exact hx
  | sup x y ihx ihy => exact adelic_structure.vanishing_sup (ihx hx.1) (ihy hx.2)
  | inf x y ihx ihy => exact adelic_structure.vanishing_inter (ihx hx.1) (ihy hx.2)

theorem reduction_eval_triangle_ineq_main : reduction_eval_triangle_ineq := by
  intro A d P α f V x hx
  induction x with
  | atom a => simp [boolean_formula.eval, tree_evaluate, tree_pairwise_interaction]
  | sup x y ihx ihy =>
    have e := (main_result_8 A d P _ _ (eval_of_support_subset A f x hx.1) (eval_of_support_subset A f y hx.2)).1
    simp only [boolean_formula.eval, tree_evaluate, tree_pairwise_interaction]
    linarith [ihx hx.1, ihy hx.2, subadditivity_join (A.red P (x.eval f)) (A.red P (y.eval f))
      (x.eval V) (y.eval V), triangle_inequality_relation (A.red P (x.eval f ⊔ y.eval f))
      (A.red P (x.eval f) ⊔ A.red P (y.eval f)) (x.eval V ⊔ y.eval V)]
  | inf x y ihx ihy =>
    have e := (main_result_8 A d P _ _ (eval_of_support_subset A f x hx.1) (eval_of_support_subset A f y hx.2)).2
    simp only [boolean_formula.eval, tree_evaluate, tree_pairwise_interaction]
    linarith [ihx hx.1, ihy hx.2, subadditivity_meet (A.red P (x.eval f)) (A.red P (y.eval f))
      (x.eval V) (y.eval V), triangle_inequality_relation (A.red P (x.eval f ⊓ y.eval f))
      (A.red P (x.eval f) ⊓ A.red P (y.eval f)) (x.eval V ⊓ y.eval V)]

theorem reduction_eval_exceptional_primes_main : reduction_eval_exceptional_primes := by
  intro A d α f D η x hx hη
  obtain ⟨B, hB, hP⟩ := reduction_exceptional_primes_equivalence A d α f D η x hx hη
  exact ⟨B, hB, fun P theta_in_nonunits V => (reduction_eval_triangle_ineq_main A d P α f V x (hx.mono fun _ h => h.1)).trans
    (add_le_add le_rfl (hP P theta_in_nonunits))⟩

end multivariate_polynomial_homogeneous.gaussian_prime_sum_bounds
