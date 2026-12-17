module

public import Proofs.lift_factorization
public import Proofs.lift_scaling_approximation

@[expose] public section

open scoped NNReal
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {D : dense_data_structure W} {η l : ℝ}

def good_step_condition (D : dense_data_structure W) (η l : ℝ) {j : ℕ} (G : reduction_structure_residue_map_module_structure W j) (G' q : reduction_structure_residue_map_module_structure W (j + 1)) : Prop :=
  ∃ O : valuation_lift_structure D η l G, O.Lift 1 (interval_indicator_probabilistic_independence_bounds_2 η l) G' ∧ O.Lift (residue_field_of_W η l) (teichmuller_product η l) q ∧ ∀ ρ : ℝ≥0, 1 ≤ ρ → ∀ L, uniform_random_variable L →
    dist (closed_under W l.toNNReal (fun E => ρ • q E) L) (l.toNNReal • G' L) ^ 2 ≤ l ^ 2 / ρ

variable [W.IsDense]
theorem exists_good_step (h : sieve_parameter_conditions p η l) {j : ℕ} {G : reduction_structure_residue_map_module_structure W j} (hG : good_function_structure_probabilistic_independence_bounds D η l j G) :
    ∃ G' q, good_function_structure_probabilistic_independence_bounds D η l (j + 1) G' ∧ good_step_condition D η l G G' q := by
  obtain ⟨O⟩ := nonempty_extension_exists_probabilistic_independence_bounds h hG
  have hf : O.Lift l.toNNReal (Set.univ.indicator fun _ => l.toNNReal) fun E => l.toNNReal • lift_one_plus G E := by
    have := (O.lift_one_one_map h hG).smul h hG l.toNNReal
    convert this using 1
    · simp
    · funext μ; simp
  obtain ⟨q, hq, -⟩ := O.lift_factorization_property h hG MeasurableSet.univ (Set.subset_univ _) hf
  obtain ⟨G', hG', hρ⟩ := O.lift_approximation_bound_probabilistic_independence_bounds_2 h hG hq
  exact ⟨G', q, hG'.support_constraint h hG, O, hG', hq, hρ⟩

structure step_finite_decomposition (D : dense_data_structure W) (η l : ℝ) where
  G : ∀ j, reduction_structure_residue_map_module_structure W j
  q : ∀ j, reduction_structure_residue_map_module_structure W (j + 1)
  zero : G 0 = fun _ => 0
  good : ∀ j, good_function_structure_probabilistic_independence_bounds D η l j (G j)
  step : ∀ j, good_step_condition D η l (G j) (G (j + 1)) (q j)

theorem sorted_enumeration_exists (h : sieve_parameter_conditions p η l) : Nonempty (step_finite_decomposition D η l) := by
  choose iterate_99 q hg hs using fun (j : ℕ) (G : {G : reduction_structure_residue_map_module_structure W j // good_function_structure_probabilistic_independence_bounds D η l j G}) => exists_good_step h G.2
  let S : ∀ j, {G : reduction_structure_residue_map_module_structure W j // good_function_structure_probabilistic_independence_bounds D η l j G} := fun j =>
    Nat.rec ⟨fun _ => 0, trivial_orthogonality_case h⟩ (fun j G => ⟨iterate_99 j G, hg j G⟩) j
  exact ⟨⟨fun j => (S j).1, fun j => q j (S j), rfl, fun j => (S j).2, fun j => hs j (S j)⟩⟩

end entropy_decomposition_determinant.probabilistic_independence_bounds
