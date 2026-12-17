import Proofs.homogeneous_ideal_approximation
import Proofs.ackermann_valuation_transfer
import Proofs.bordered_det_interpolation
import Proofs.level3_conjugation_embedding

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace fast_growing_bounds_algebraic.irreducible_triple_structure.iterate_growth_properties
open almost_complex_lattice_automorphic fast_growing_bounds_algebraic.K Matrix MvPolynomial almost_complex_lattice_automorphic.smoothness_elimination_density.K almost_complex_lattice_automorphic.descent_approximation_framework.filtered_ring_approximation
open matrix_determinant_diophantine_approximation (poly_degree_bound_structure)

theorem homogeneous_eval_scalar_mul {κ : Type} {P : MvPolynomial κ ℂ} {j : ℕ} (h : P.IsHomogeneous j) (t : ℂ) (x : κ → ℂ) : eval (t • x) P = t ^ j * eval x P :=
  W.scaled_power_adjoin_integral.linear_bound_by_E (RingHom.id ℂ) h t x
theorem zmod_char_group_homomorphism : list_extension_existence := fun Y κ _ S s d R b n l h => by
  classical
  choose t t0 ta using fun y : S => (h y y.2).2
  obtain ⟨x, hx⟩ : ∃ x : S → κ → ℂ, ∀ y, x y = t y • s y := ⟨_, fun _ => rfl⟩
  have : sc_reaches_class (iterated_ack_right_bound b) (Fintype.card κ) 0 := ⟨n⟩
  have : sc_reaches_class (iterated_ack_right_bound b) d 0 := ⟨l⟩
  have : ∀ y, algebraic_element ℂ (iterated_ack_right_bound b) (x y) 0 := fun y => ⟨fun i => hx y ▸ ta y i.1⟩
  have k : complex_invariance (A 1 R) fun p : κ → ℂ => ∀ j : ℕ, j ≤ d → ∀ c : monic_weighted_homogeneous_structure κ d → ℂ, (∀ m, c m ≠ 0 → Finsupp.weight 1 (monomial_to_poly m) = j) →
      (∀ y, eval (x y) (perm_cond_apply c) = 0) → eval p (perm_cond_apply c) = 0 := valuation_bound_implies_coverage b
  intro _ p _ p' e H j hj P hP v
  have q := truncation_inverse_of_bounded_degree (hP.totalDegree_le.trans hj)
  refine q ▸ k () p () p' e (fun j hj c u v => ?_) j hj _ (fun m a => hP a) fun y => ?_
  · have hc : (perm_cond_apply c).IsHomogeneous j := fun μ a => by
      obtain ⟨m, rfl⟩ : μ ∈ Set.range (monomial_to_poly : monic_weighted_homogeneous_structure κ d → _) := by_contra fun z => a (coeff_of_truncation_vanishes c z)
      exact u m (mv_polynomial_coeff_extraction_bounded_complex_field_properties c m ▸ a)
    refine H j hj _ hc fun y hy => ?_
    have := v ⟨y, hy⟩
    rw [hx, homogeneous_eval_scalar_mul hc] at this
    exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ (t0 _))
  · rw [q, hx, homogeneous_eval_scalar_mul hP, v y y.2, mul_zero]

variable {D : data_bundle_almost_complex_lattice_automorphic} {Γ : Subgroup (gl_int D.n)} {k j : ℕ} {κ : Type} {s : vec_2 D.n ℝ → κ → ℂ}
theorem eval_homogeneous_degree_mul (h : ∀ i, poly_degree_bound_structure D Γ 1 k (s · i)) {P : MvPolynomial κ ℂ} (hP : P.IsHomogeneous j) : poly_degree_bound_structure D Γ 1 (k * j) fun y => eval (s y) P := by
  refine equivariant_function_characterization_filtered_ring_approximation.2 ⟨?_, fun γ hγ y hy => ?_⟩
  · clear hP
    induction P using MvPolynomial.induction_on with
    | C r => simpa using (show (fun _ => r) ∈ D.tempered_analytic_functions from (matrix_entrywise_analytic_complex_structure_analytic_matrices.P.symplectic_family_condition D).algebraMap_mem _)
    | add p q hp hq => simp only [map_add]; exact (matrix_entrywise_analytic_complex_structure_analytic_matrices.P.symplectic_family_condition D).add_mem hp hq
    | mul_X p o hp => simp only [map_mul, eval_X]; exact (matrix_entrywise_analytic_complex_structure_analytic_matrices.P.symplectic_family_condition D).mul_mem hp (equivariant_function_characterization_filtered_ring_approximation.1 (h o)).1
  · rw [show s (multiplicative_action_instance γ y) = D.twisted_determinant (matrix_entrywise_analytic_complex_structure_analytic_matrices.integer_cast_bound_at_level D γ) y ^ k • s y from funext fun i => (equivariant_function_characterization_filtered_ring_approximation.1 (h i)).2 γ hγ y hy, homogeneous_eval_scalar_mul hP, pow_mul]
theorem minimal_primes_degree_bound (commutator_x : smoothness_elimination_density.m_def_5) {f g : vec_2 D.n ℝ → ℂ} (h : D.smooth_decay_condition f) (h' : D.smooth_decay_condition g) (e : ∀ y ∈ D.X, f y * g y = 0) :
    (∀ y ∈ D.X, f y = 0) ∨ ∀ y ∈ D.X, g y = 0 := by
  obtain ⟨β, hβ⟩ := (commutator_x D).1
  obtain ⟨cd, c⟩ := smoothness_elimination_density.K.ex commutator_x hβ
  exact c.minimal_primes_degree_bound h h' e
theorem matrix_vanishing_hypotheses_result : matrix_vanishing_hypotheses_chain := fun commutator_x zero_set_degree_bound_degree_bounds_and_linear_dependence D Γ k κ _ s Δ d R S sum_x_coords b n l hd fs inverse_determinant_scalar ind ap bounded_vanishing_extends => by
  have H := zero_set_degree_bound_degree_bounds_and_linear_dependence (W.derivation_as_end D) (Δ * (k + 1) ^ W.derivation_as_end D) _ κ D.X s
    (fun j j' P P' a a' e => minimal_primes_degree_bound commutator_x (eval_homogeneous_degree_mul fs a).1.1 (eval_homogeneous_degree_mul fs a').1.1 fun y hy => (map_mul _ _ _).symm.trans (e y hy))
    (fun j m P a i => (inverse_determinant_scalar (k * j) m (fun y i => eval (s y) (P i)) (fun i => eval_homogeneous_degree_mul fs (a i)) i).trans (by
      rw [mul_assoc, ← mul_pow]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by nlinarith) _))) ind
  intro _ p _ p' e z
  exact H p' fun j hj P hP v => zmod_char_group_homomorphism _ κ S s d R b n l ap () p () p' e
    (fun j hj P hP v => z j P hP (bounded_vanishing_extends j hj _ (eval_homogeneous_degree_mul fs hP) v)) j (hj.trans hd) P hP fun y hy => v y (sum_x_coords hy)

end fast_growing_bounds_algebraic.irreducible_triple_structure.iterate_growth_properties
