module

public import Proofs.gaussian_step_distance_bounds
import Proofs.matrix_det_submodule_weight

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace bounded_height_framework.E.strong_approximation_and_wronskian_axioms_bundle
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space valued_lattice

private theorem red_preserves_val_on_valid_units (A : adelic_structure) (P : Nat.Primes) (U : A.M.Sub Unit) : val (A.red P U) = val U := A.preserves_lattice_configuration_box_element P U

private theorem reduction_join_subadditivity (A : adelic_structure) (d : entropy_structure A) (P : Nat.Primes) {U U' : A.M.Sub Unit}
    (h : A.sub_module_closure_inductive U) (h' : A.sub_module_closure_inductive U') :
    val (A.red P (U ⊔ U')) - val (A.red P U ⊔ A.red P U') ≤ A.prime_join_defect P U U' := by
  have fin := adelic_structure.smith_invariant_finite_of_valuation_finite P
    (d.summable (Matrix.fromCols (1 : Matrix Unit Unit ℤ) 1) _ (adelic_structure.vanishing_product h h'))
  have cast : ∀ (K : Type) [CommRing K],
      matrix_map_int_to_ring K (Matrix.fromCols (1 : Matrix Unit Unit ℤ) (1 : Matrix Unit Unit ℤ)) = Matrix.fromCols 1 1 :=
    fun K _ => by ext i (j | j) <;> simp
  obtain ⟨le, index⟩ := A.transfer_map_matrix_compatibility P (Matrix.fromCols (1 : Matrix Unit Unit ℤ) 1) (adelic_structure.sub_equiv_congr U U')
  have bound := ENNReal.toReal_mono fin index
  rw [finite_strict_complete_distance.rel_toReal_eq_rank_sub le, ← adelic_structure.smith_invariant_to_real, ← adelic_structure.adic_val_eq_smith_invariant_identity] at bound
  simpa only [adelic_structure.sub_equiv_congr, cast, A.transfer_map_commutes_with_sup, matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_fromCols, matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_one, finite_strict_complete_distance.val_unfold] using bound

theorem submodule_double_orthogonal_complement_equality : local_term_lattice_bound := by
  intro A d P U U' h h'
  have bound := reduction_join_subadditivity A d P h h'
  rw [dist_comm_modular_lattice_metric_2, dist_eq_rank_sub ((A.red P).mono.le_map_sup U U'), dist_eq_rank_sub ((A.red P).mono.map_inf_le U U')]
  refine ⟨bound, ?_⟩
  have above := val_add_lattice U U'
  have below := val_add_lattice (A.red P U) (A.red P U')
  simp only [red_preserves_val_on_valid_units] at bound below ⊢
  linarith

private theorem distance_join_sup_subadditivity {L : Type*} [Lattice L] [valued_lattice L] (a a' b b' : L) :
    join_meet_val_diff (a ⊔ a') (b ⊔ b') ≤ join_meet_val_diff a b + join_meet_val_diff a' b' := by
  have right := dist_sup_le_dist a' b' b
  rw [sup_comm a', sup_comm b'] at right
  linarith [triangle_inequality_relation (a ⊔ a') (b ⊔ a') (b ⊔ b'), dist_sup_le_dist a b a']

private theorem distance_meet_subadditivity {L : Type*} [Lattice L] [valued_lattice L] (a a' b b' : L) :
    join_meet_val_diff (a ⊓ a') (b ⊓ b') ≤ join_meet_val_diff a b + join_meet_val_diff a' b' := by
  have right := dist_inf_le_dist a' b' b
  rw [inf_comm a', inf_comm b'] at right
  linarith [triangle_inequality_relation (a ⊓ a') (b ⊓ a') (b ⊓ b'), dist_inf_le_dist a b a']

private theorem eval_preserves_admissibility (A : adelic_structure) {α : Type} (f : α → A.M.Sub Unit) (x : boolean_formula α)
    (hx : x.holds_free_lattice_evaluation (fun a => A.sub_module_closure_inductive (f a))) : A.sub_module_closure_inductive (x.eval f) := by
  induction x with
  | atom a => exact hx
  | sup x y ih ih' => exact adelic_structure.vanishing_sup (ih hx.1) (ih' hx.2)
  | inf x y ih ih' => exact adelic_structure.vanishing_inter (ih hx.1) (ih' hx.2)

theorem double_orthogonal_implies_valuation_exponent : orthogonal_complement_implies_valuation_condition := by
  intro hR1 A d P α f V x hx
  induction x with
  | atom a =>
    show join_meet_val_diff (A.red P (f a)) (V a) ≤ join_meet_val_diff (A.red P (f a)) (V a) + 0
    linarith
  | sup x y ih ih' =>
    have e := hR1 A d P (x.eval f) (y.eval f) (eval_preserves_admissibility A f x hx.1) (eval_preserves_admissibility A f y hx.2)
    have t := triangle_inequality_relation (A.red P (x.eval f ⊔ y.eval f)) (A.red P (x.eval f) ⊔ A.red P (y.eval f))
      (x.eval V ⊔ y.eval V)
    have s := distance_join_sup_subadditivity (A.red P (x.eval f)) (A.red P (y.eval f)) (x.eval V) (y.eval V)
    have choice_I2_lower_bound := ih hx.1
    have choice_alpha_exponential_bound := ih' hx.2
    show join_meet_val_diff (A.red P (x.eval f ⊔ y.eval f)) (x.eval V ⊔ y.eval V) ≤
      (tree_sum_eval (fun a => join_meet_val_diff (A.red P (f a)) (V a)) x + tree_sum_eval (fun a => join_meet_val_diff (A.red P (f a)) (V a)) y) +
      (tree_local_correction_sum A P f x + tree_local_correction_sum A P f y + A.prime_join_defect P (x.eval f) (y.eval f))
    linarith [e.1]
  | inf x y ih ih' =>
    have e := hR1 A d P (x.eval f) (y.eval f) (eval_preserves_admissibility A f x hx.1) (eval_preserves_admissibility A f y hx.2)
    have t := triangle_inequality_relation (A.red P (x.eval f ⊓ y.eval f)) (A.red P (x.eval f) ⊓ A.red P (y.eval f))
      (x.eval V ⊓ y.eval V)
    have s := distance_meet_subadditivity (A.red P (x.eval f)) (A.red P (y.eval f)) (x.eval V) (y.eval V)
    have choice_I2_lower_bound := ih hx.1
    have choice_alpha_exponential_bound := ih' hx.2
    show join_meet_val_diff (A.red P (x.eval f ⊓ y.eval f)) (x.eval V ⊓ y.eval V) ≤
      (tree_sum_eval (fun a => join_meet_val_diff (A.red P (f a)) (V a)) x + tree_sum_eval (fun a => join_meet_val_diff (A.red P (f a)) (V a)) y) +
      (tree_local_correction_sum A P f x + tree_local_correction_sum A P f y + A.prime_join_defect P (x.eval f) (y.eval f))
    linarith [e.2]

end bounded_height_framework.E.strong_approximation_and_wronskian_axioms_bundle
