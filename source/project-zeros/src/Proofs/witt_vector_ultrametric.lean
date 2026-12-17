module

public import Proofs.witt_vector_teichmuller_axioms
public import Proofs.normed_lattice_inner_product
public import Proofs.cotorsion_add_identities
public import Proofs.zeta_measure_existence
public import Proofs.probabilistic_independence
public import Proofs.step_function_symmetry
public import Proofs.normed_cone_structure
public import Proofs.complete_metric_smul_module
public import Proofs.cone_isometry_preservation

@[expose] public section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.witt_vector_p_adic_framework.witt_vector_fundamentals.witt_vector_teichmuller_main_properties
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space spectral_character_approximation.witt_vector_p_adic_framework
open entropy_decomposition_determinant.module_map_teichmuller (sub_equiv_mapped_inductive corner_distance_structure transported_element)

private theorem ultrametric_separation (lim : p_adic_separation_and_convergence) {p : ℕ} [Fact p.Prime] {M : finite_strict_complete_distance.{0} (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)} {x y : M.F}
    (C : ℝ) (h : ∀ ε > 0, corner_distance_structure x y (C * ε)) : x = y := by
  have hp : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  refine (lim p M fun _ => x).2.1 x y ⟨0, .of_forall fun D => corner_distance_structure.norm_self_le x (by simp)⟩ ⟨C, .of_forall fun D => ?_⟩
  have e := h (1 / (p : ℝ) ^ D) (by positivity)
  rwa [mul_one_div] at e

private theorem ultrametric_scalar_mul {p : ℕ} [Fact p.Prime] {M : finite_strict_complete_distance.{0} (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)} {x y : M.F} {c : ℝ} (t : ℝ≥0) (h : corner_distance_structure x y c) : corner_distance_structure (t • x) (t • y) (t * c) := by
  rcases eq_or_ne t 0 with rfl | ht
  · rw [normed_smul_metric_space.zero_smul_eq_zero_normed_cone_structure_3, normed_smul_metric_space.zero_smul_eq_zero_normed_cone_structure_3]
    exact corner_distance_structure.norm_self_le _ (by simp)
  have tpos : (0 : ℝ) < t := by positivity
  refine ⟨fun a => ?_, fun a => ?_⟩ <;> rw [step_function_structure_entropy_decomposition_determinant.smul_step_eq_apply ht, step_function_structure_entropy_decomposition_determinant.smul_step_eq_apply ht]
  · convert h.1 (a / t) using 2
    field_simp
  · convert h.2 (a / t) using 2
    field_simp

private theorem identity_matrix_is_dual_frame {p : ℕ} [Fact p.Prime] {σ : Type} [Fintype σ] [DecidableEq σ] :
    matrix_linear_independent (1 : Matrix σ σ (witt_vector_over_Zp p)) := by
  have e : (fun α l => ((1 : Matrix σ σ (witt_vector_over_Zp p)) α l).coeff 0) = fun α => Pi.basisFun (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) σ α := by
    ext α l
    simp [Matrix.one_apply, Pi.single_apply, eq_comm]
    split_ifs <;> simp
  unfold matrix_linear_independent
  rw [e]
  exact (Pi.basisFun _ _).linearIndependent

theorem witt_vector_congruence_property_holds : witt_vector_congruence_property := by
  intro lim p _ _ W n ζ ξ κ _ _ ex rule tr
  obtain ⟨κ₁, l, z⟩ := ex.zeta
  classical
  refine ⟨fun {A σ} _ _ _ Z w a b one_point_weighted_sum_probabilistic_independence_bounds hw => ?_, fun {A σ} _ _ _ Z w t a one_point_weighted_sum_probabilistic_independence_bounds hw => ?_⟩
  · obtain ⟨E, hE, Z_satisfies_relation⟩ := tr (I := Fin 3) (τ := fun _ => σ) Z w (fun _ => 1) ![a, b, a + b] one_point_weighted_sum_probabilistic_independence_bounds hw
      fun _ => identity_matrix_is_dual_frame
    refine ultrametric_separation lim 3 fun ε hε => ?_
    obtain ⟨Φ, Ψ, hΦ, hΨ, -, hN⟩ := Z_satisfies_relation ε hε
    have n0 := hN 0
    have n1 := hN 1
    have composite_ceil := hN 2
    simp only [Matrix.one_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, rule.base E _ hE, z.add E a b hE] at n0 n1 composite_ceil
    rw [transported_element, finite_strict_complete_distance.map_preserves_addition_matroid_filtration_valuation] at composite_ceil
    have := composite_ceil.symm.trans (n0.box n1)
    exact this.mono (by linarith)
  · obtain ⟨E, hE, Z_satisfies_relation⟩ := tr (I := Fin 2) (τ := fun _ => σ) Z w (fun _ => 1) ![a, t • a] one_point_weighted_sum_probabilistic_independence_bounds hw
      fun _ => identity_matrix_is_dual_frame
    refine ultrametric_separation lim (1 + t) fun ε hε => ?_
    obtain ⟨Φ, Ψ, hΦ, hΨ, -, hN⟩ := Z_satisfies_relation ε hε
    have n0 := hN 0
    have n1 := hN 1
    simp only [Matrix.one_mul, Matrix.cons_val_zero, Matrix.cons_val_one, rule.base E _ hE,
      z.smul E t a hE] at n0 n1
    rw [transported_element, finite_strict_complete_distance.map_preserves_smul] at n1
    have := n1.symm.trans (ultrametric_scalar_mul t n0)
    exact this.mono (by nlinarith)

end spectral_character_approximation.witt_vector_p_adic_framework.witt_vector_fundamentals.witt_vector_teichmuller_main_properties
