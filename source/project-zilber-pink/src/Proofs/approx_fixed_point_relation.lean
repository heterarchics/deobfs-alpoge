import Proofs.scaled_factorization_equivariance
import Proofs.ackermann_valuation_transfer
import Proofs.bounded_function_subalgebra
import Proofs.theta_series_fiber

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace fast_growing_bounds_algebraic.pair_factorization_definitions.isderm_structure
open almost_complex_lattice_automorphic almost_complex_lattice_automorphic.data_bundle_almost_complex_lattice_automorphic MvPolynomial K
open matrix_entrywise_analytic_complex_structure_analytic_matrices.P (vector_x group_action_preserves_subset action_composition_group_action_height_bounds_2 int_matrix_mul_compat_complex zero_mem_V)
variable {κ μ ι : Type} {N k j e b : ℕ}

theorem index_var {P : MvPolynomial ι ℂ} {x : ι → ℂ} {a : ℂ} (h : ∀ s : ℂ, s ≠ 0 → eval (s • x) P = s ^ e * a) :
    eval x (homogeneousComponent e P) = a := by
  have q := congrArg (·.coeff e) (Polynomial.eq_of_infinite_eval_eq
    (∑ i ∈ Finset.range (P.totalDegree + 1), Polynomial.monomial i (eval x (homogeneousComponent i P))) (Polynomial.monomial e a)
    ((Set.finite_singleton 0).infinite_compl.mono fun s s0 => by
      rw [Set.mem_setOf, Polynomial.eval_monomial, mul_comm, ← h s s0, Polynomial.eval_finset_sum]
      refine (Finset.sum_congr rfl fun i _ => ?_).trans ((map_sum _ _ _).symm.trans (congrArg _ (sum_homogeneousComponent P)))
      rw [Polynomial.eval_monomial, theta_series_lie_algebra.hom_preserves_smul (homogeneousComponent_isHomogeneous i P), mul_comm]))
  simp only [Polynomial.finset_sum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq', if_true] at q
  split_ifs at q with m
  · exact q
  · rw [homogeneousComponent_eq_zero _ _ (by simpa using m), map_zero, q]
theorem scaling_homogeneity_of_relation_group_axioms_and_factorization (𝒯 : Finset (Finset κ)) (s : ℂ) (x : κ → ℂ) (v : μ → ℂ) : evaluate_over_D 𝒯 j (s • x) (s ^ j • v) = s ^ (j + 1) • evaluate_over_D 𝒯 j x v := by
  ext ⟨p, i | a⟩ <;> simp only [evaluate_over_D, Sum.elim_inl, Sum.elim_inr, Pi.smul_apply, smul_eq_mul] <;> ring
theorem aeval_sub_2 (Ψ : MvPolynomial (κ ⊕ Option μ) ℂ) (f : κ → ι) (T : MvPolynomial ι ℂ) (t : μ → ℂ) (z : ι → ℂ) :
    eval z (aeval (Sum.elim (fun i => X (f i)) fun o => o.elim T fun a => C (t a)) Ψ) = ev Ψ (z ∘ f) (eval z T) t := by
  unfold ev
  induction Ψ using MvPolynomial.induction_on with
  | C c => simp
  | add p q u v => simp only [map_add, u, v]
  | mul_X p i u => simp only [map_mul, u]; rcases i with i | _ | i <;> simp
section
variable {D : data_bundle_almost_complex_lattice_automorphic} {u : vec_2 D.n ℝ → Fin N → μ → ℂ} {α β : gl_int D.n} {p q r : Fin N} (cn : matrix_entrywise_analytic_complex_structure_analytic_matrices.image_density_property) (a : preserves_structure D.L D.y₀ β)
include cn a
theorem transitivity_of (h : projector_pair_structure D k u α p q) (h' : projector_pair_structure D k u β q r) : projector_pair_structure D k u (α * β) p r := fun y m => by
  rw [action_composition_group_action_height_bounds_2, h _ (group_action_preserves_subset a m), h' y m, int_matrix_mul_compat_complex, (vector_x cn a m).2.1, smul_smul, mul_pow]
theorem opaque_relation_output_uniqueness (i : Function.Injective (u D.y₀)) (h : projector_pair_structure D k u β p q) (h' : projector_pair_structure D k u β p r) : q = r :=
  i (smul_right_injective _ (pow_ne_zero k (vector_x cn a zero_mem_V).1) ((h _ zero_mem_V).symm.trans (h' _ zero_mem_V)))
theorem inverse_cancels (h : projector_pair_structure D k u β⁻¹ p q) : projector_pair_structure D k u β q p := fun y m => by
  have e := h _ (group_action_preserves_subset a m)
  rw [← action_composition_group_action_height_bounds_2, inv_mul_cancel, matrix_entrywise_analytic_complex_structure_analytic_matrices.P.gl_rep_one] at e
  rw [e, smul_smul, ← mul_pow, mul_comm, ← (vector_x cn a m).2.1, ← int_matrix_mul_compat_complex, inv_mul_cancel, show matrix_entrywise_analytic_complex_structure_analytic_matrices.integer_cast_bound_at_level D 1 = 1 from Matrix.map_one _ Int.cast_zero Int.cast_one,
    matrix_entrywise_analytic_complex_structure_analytic_matrices.P.unit_element_one cn m, one_pow, one_smul]
omit a in
theorem one_one_id : projector_pair_structure D k u 1 p p := fun y m => by
  rw [matrix_entrywise_analytic_complex_structure_analytic_matrices.P.gl_rep_one, show matrix_entrywise_analytic_complex_structure_analytic_matrices.integer_cast_bound_at_level D 1 = 1 from Matrix.map_one _ Int.cast_zero Int.cast_one, matrix_entrywise_analytic_complex_structure_analytic_matrices.P.unit_element_one cn m, one_pow, one_smul]
end
variable {r m : ℕ} (B : growth_param_conditions b) (l : r + j + N + m ≤ b) {Y : Set (Fin r → ℂ)} (d : complex_invariance b (· ∈ Y))
include B l d
theorem vanishing_evaluation_structural_factorization (𝒯 : Finset (Finset (Fin r))) {Φ : MvPolynomial (Fin r ⊕ Option (Fin m)) ℂ} (h : analytic_path_structure b Φ) :
    complex_invariance (A 1 b) fun z : {p // {p} ∈ 𝒯} × (Fin r ⊕ Fin m) → ℂ => ∃ (c : ℂ) (x : Fin r → ℂ) (v : Fin m → ℂ), c ≠ 0 ∧ x ∈ Y ∧
      (∀ w : Fin r ⊕ Option (Fin m) → ℂ, (∀ i, w (.inl i) = x i) → w (.inr none) = ∑ a, w (.inr (some a)) * v a → eval w Φ = 0) ∧
      ∀ p : {p // {p} ∈ 𝒯}, (∀ i, z (p, .inl i) = c * (x p ^ j * x i)) ∧ ∀ a, z (p, .inr a) = c * (x p * v a) := by
  have : sc_reaches_class (iterated_ack_right_bound B) r 0 := ⟨by change _ ≤ b; omega⟩
  have : sc_reaches_class (iterated_ack_right_bound B) m 0 := ⟨by change _ ≤ b; omega⟩
  have : sc_reaches_class (iterated_ack_right_bound B) j 0 := ⟨by change _ ≤ b; omega⟩
  have := (class_bounded_equivalence.of_exists_and_bound (s := iterated_ack_right_bound B) d).comp
  have := transcendental_witness.mv_polynomial_eval (s := iterated_ack_right_bound B) h
  exact valuation_bound_implies_coverage B
theorem factorization_product_formula_relation_group_axioms_and_factorization : complex_invariance (A 1 b) fun c : monic_weighted_homogeneous_structure (Fin r ⊕ Option (Fin m)) (N * (j + 1)) → ℂ => ∀ x : Fin r → ℂ, x ∈ Y → ∃ u : Fin N → Fin m → ℂ,
    (∀ p q, u p = u q → p = q) ∧ ∀ (s : ℂ) (w : Fin r ⊕ Option (Fin m) → ℂ), s ≠ 0 → (∀ i, w (.inl i) = s * x i) →
      eval w (perm_cond_apply c) = ∏ q, (w (.inr none) - ∑ a, w (.inr (some a)) * (s ^ j * u q a)) := by
  have : sc_reaches_class (iterated_ack_right_bound B) r 0 := ⟨by change _ ≤ b; omega⟩
  have : sc_reaches_class (iterated_ack_right_bound B) m 0 := ⟨by change _ ≤ b; omega⟩
  have : sc_reaches_class (iterated_ack_right_bound B) j 0 := ⟨by change _ ≤ b; omega⟩
  have : sc_reaches_class (iterated_ack_right_bound B) N 0 := ⟨by change _ ≤ b; omega⟩
  have := (class_bounded_equivalence.of_exists_and_bound (s := iterated_ack_right_bound B) d).comp
  exact valuation_bound_implies_coverage B
end fast_growing_bounds_algebraic.pair_factorization_definitions.isderm_structure
