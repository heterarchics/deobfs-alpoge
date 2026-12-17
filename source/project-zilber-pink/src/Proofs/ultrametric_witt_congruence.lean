import Proofs.witt_vector_properties

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.pair_nonvanishing_indexed_family
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant.module_map_teichmuller (sub_equiv_mapped_inductive witt_congruence_pair transported_element)

private theorem ultrametric_separation (lim : p_adic_separation_and_convergence) {p : ℕ} [Fact p.Prime] {M : finite_strict_complete_distance.{0} (probabilistic_independence_bounds.positive_valuation_set p)} {x y : M.F}
    (C : ℝ) (h : ∀ ε > 0, witt_congruence_pair x y (C * ε)) : x = y := by
  have hp : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  refine (lim p M fun _ => x).2.1 x y ⟨0, .of_forall fun D => witt_congruence_pair.identity_2 x (by simp)⟩ ⟨C, .of_forall fun D => ?_⟩
  have e := h (1 / (p : ℝ) ^ D) (by positivity)
  rwa [mul_one_div] at e

private theorem ultrametric_scalar_mul {p : ℕ} [Fact p.Prime] {M : finite_strict_complete_distance.{0} (probabilistic_independence_bounds.positive_valuation_set p)} {x y : M.F} {c : ℝ} (t : ℝ≥0) (h : witt_congruence_pair x y c) : witt_congruence_pair (t • x) (t • y) (t * c) := by
  rcases eq_or_ne t 0 with rfl | ht
  · rw [normed_smul_metric_space.zero_smul_eq_zero_normed_cone_structure_3, normed_smul_metric_space.zero_smul_eq_zero_normed_cone_structure_3]
    exact witt_congruence_pair.identity_2 _ (by simp)
  have tpos : (0 : ℝ) < t := by positivity
  refine ⟨fun a => ?_, fun a => ?_⟩ <;> rw [step_function_structure_entropy_decomposition_determinant.smul_step_eq_apply ht, step_function_structure_entropy_decomposition_determinant.smul_step_eq_apply ht]
  · convert h.1 (a / t) using 2
    field_simp
  · convert h.2 (a / t) using 2
    field_simp

private theorem identity_matrix_nonvanishing {p : ℕ} [Fact p.Prime] {σ : Type} [Fintype σ] [DecidableEq σ] :
    matrix_factorization_of_submodule (1 : Matrix σ σ (witt_vector_over_Zp p)) := by
  have e : (fun α l => ((1 : Matrix σ σ (witt_vector_over_Zp p)) α l).coeff 0) = fun α => Pi.basisFun (probabilistic_independence_bounds.positive_valuation_set p) σ α := by
    ext α l
    simp [Matrix.one_apply, Pi.single_apply, eq_comm]
    split_ifs <;> simp
  unfold matrix_factorization_of_submodule
  rw [e]
  exact (Pi.basisFun _ _).linearIndependent

theorem witt_vector_congruence_property_holds : witt_vector_congruence_property := by
  intro lim p _ _ W n ζ ξ κ _ _ ex rule tr
  obtain ⟨κ₁, l, z⟩ := ex.zeta
  classical
  refine ⟨fun {A σ} _ _ _ Z w a b one_point_weighted_sum_probabilistic_independence_bounds hw => ?_, fun {A σ} _ _ _ Z w t a one_point_weighted_sum_probabilistic_independence_bounds hw => ?_⟩
  · obtain ⟨E, hE, Z_satisfies_relation⟩ := tr (I := Fin 3) (τ := fun _ => σ) Z w (fun _ => 1) ![a, b, a + b] one_point_weighted_sum_probabilistic_independence_bounds hw
      fun _ => identity_matrix_nonvanishing
    refine ultrametric_separation lim 3 fun ε hε => ?_
    obtain ⟨Φ, Ψ, hΦ, hΨ, -, hN⟩ := Z_satisfies_relation ε hε
    have n0 := hN 0
    have n1 := hN 1
    have shift_two := hN 2
    simp only [Matrix.one_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, rule.base E _ hE, z.add E a b hE] at n0 n1 shift_two
    rw [transported_element, finite_strict_complete_distance.map_preserves_addition_matroid_filtration_valuation] at shift_two
    have := shift_two.symm.trans (n0.box n1)
    exact this.mono (by linarith)
  · obtain ⟨E, hE, Z_satisfies_relation⟩ := tr (I := Fin 2) (τ := fun _ => σ) Z w (fun _ => 1) ![a, t • a] one_point_weighted_sum_probabilistic_independence_bounds hw
      fun _ => identity_matrix_nonvanishing
    refine ultrametric_separation lim (1 + t) fun ε hε => ?_
    obtain ⟨Φ, Ψ, hΦ, hΨ, -, hN⟩ := Z_satisfies_relation ε hε
    have n0 := hN 0
    have n1 := hN 1
    simp only [Matrix.one_mul, Matrix.cons_val_zero, Matrix.cons_val_one, rule.base E _ hE,
      z.smul E t a hE] at n0 n1
    rw [transported_element, finite_strict_complete_distance.map_preserves_smul] at n1
    have := n1.symm.trans (ultrametric_scalar_mul t n0)
    exact this.mono (by nlinarith)

end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.pair_nonvanishing_indexed_family
