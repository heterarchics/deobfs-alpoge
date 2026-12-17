import Proofs.ackermann_valuation_transfer
import Proofs.ackermann_growth_bounds

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace fast_growing_bounds_algebraic.transcendence_flatness_framework.subspace_data_structure
open MvPolynomial gl_scaling_invariance fast_growing_bounds_algebraic.K
variable {ι 𝓕 : Type} [Fintype ι] [DecidableEq ι] {R N j : ℕ}
theorem leaf_2 {β : Type} [derivation_basis_structure ℂ β] (B : growth_param_conditions R) (c : to_lex_ordering ℂ β ≤ R) {S : β → Prop} (h : complex_invariance R fun x : Unit × β => S x.2) {x} (hx : S x) :
    ∃ x, S x ∧ coordinate_integrality ℂ (A 1 (A 2 R)) x :=
  have c0 : ∀ x, to_lex_ordering ℂ Unit ≤ x := fun x => Fintype.card_empty.trans_le x.zero_le
  (holds_free_lattice_evaluation.main_K_tensor_ranking_instance _ _ _ B (c0 _) c _ h () () x hx).1.imp fun _ k => ⟨k.1, holds_free_lattice_evaluation.bounded_field_operations_property_holds.1 _ _ _ (tower_one_lower_bound B) (c0 _) (base_three_property_automorphism_valuation_transfer c) _ _ nofun k.2⟩
def automorphic_data_structure_automorphic_equivariance_bounds (Z : (ι → ℂ) → Prop) (p₀ : ι → ℂ) (φ : 𝓕 → ι → MvPolynomial ι ℂ) (b : Fin (N + 1) → ι) (P : MvPolynomial ι ℂ)
    (Q : ι → Fin (N + 1) → MvPolynomial ι ℂ) : Prop := eval p₀ P = 1 ∧ ∀ p, Z p → (∀ f r, ∑ t, eval p (φ f t) * eval p (Q t r) = 0) ∧
  ∀ s r, eval p (Q (b s) r) = if s = r then eval p P else 0
theorem witt_trunc_lift {Z : (ι → ℂ) → Prop} {p₀ : ι → ℂ} {φ : 𝓕 → ι → MvPolynomial ι ℂ} {b : Fin (N + 1) → ι} {P : MvPolynomial ι ℂ}
    {Q : ι → Fin (N + 1) → MvPolynomial ι ℂ} (B : growth_param_conditions R) (n : Fintype.card ι ≤ R) (n' : N ≤ R) (l : j ≤ R) (h : complex_invariance R Z) (a : ∀ t, vanishing_ideal_cone_geometry R (p₀ t))
    (u : ∀ f t, analytic_path_structure R (φ f t)) (d : P.totalDegree ≤ j ∧ ∀ t r, totalDegree (Q t r) ≤ j) (s : automorphic_data_structure_automorphic_equivariance_bounds Z p₀ φ b P Q) :
    ∃ P Q, (analytic_path_structure (A 4 R) P ∧ ∀ t r, analytic_path_structure (A 4 R) (Q t r)) ∧ automorphic_data_structure_automorphic_equivariance_bounds Z p₀ φ b P Q := by
  have : sc_reaches_class (iterated_ack_right_bound B) (Fintype.card ι) 0 := ⟨n⟩
  have : sc_reaches_class (iterated_ack_right_bound B) N 0 := ⟨n'⟩
  have : sc_reaches_class (iterated_ack_right_bound B) j 0 := ⟨l⟩
  obtain ⟨x, x1, c0_prime_bound⟩ := leaf_2 (β := Option (ι × Fin (N + 1)) → monic_weighted_homogeneous_structure ι j → ℂ) (tower_one_lower_bound B) (ackermann_bound_index_leq_A1 B _)
    (S := fun x => automorphic_data_structure_automorphic_equivariance_bounds Z p₀ φ b (perm_cond_apply (x none)) fun t r => perm_cond_apply (x (some (t, r)))) (by
      have := (class_bounded_equivalence.of_exists_and_bound (s := iterated_ack_right_bound B) h).comp
      have : algebraic_element ℂ (iterated_ack_right_bound B) p₀ 0 := ⟨fun t => a t.1⟩
      have := fun f t => transcendental_witness.mv_polynomial_eval (s := iterated_ack_right_bound B) (u f t)
      unfold automorphic_data_structure_automorphic_equivariance_bounds
      exact valuation_bound_implies_coverage B) (x := fun o m => (o.elim P fun q => Q q.1 q.2).coeff (monomial_to_poly m)) (by
        simpa only [Option.elim, truncation_inverse_of_bounded_degree d.1, fun t r => truncation_inverse_of_bounded_degree (d.2 t r)] using s)
  rw [A_composition_law_bounded_growth_height_transcendence, A_composition_law_bounded_growth_height_transcendence] at c0_prime_bound
  have embed_to_r_vector : ∀ o, analytic_path_structure (A 4 R) (perm_cond_apply (x o)) := fun o => coefficients_bounded_implies_height_bound (fun m => c0_prime_bound (o, m, ())) (filter_mul_step B (base_three_property_automorphism_valuation_transfer n) (base_three_property_automorphism_valuation_transfer l))
  exact ⟨_, _, ⟨embed_to_r_vector none, fun _ _ => embed_to_r_vector _⟩, x1⟩
end fast_growing_bounds_algebraic.transcendence_flatness_framework.subspace_data_structure
