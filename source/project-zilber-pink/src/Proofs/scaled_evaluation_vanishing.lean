import Proofs.shimura_motivic_growth_conditions
import Proofs.homogeneous_poly_bounds

set_option autoImplicit false
noncomputable section
namespace diophantine_approximation_bounds_7.direct_sum_decomposition
open MvPolynomial almost_complex_lattice_automorphic
variable {A κ : Type} [Fintype κ] (Y : Set A) (θ : A → κ → ℂ)
def scaled_evaluation_set (b : ℕ) (u : A → ℂ) : Set (κ ⊕ Unit → ℂ) := good_tuple_structure_polynomial_representation_and_determinant_solvers.small_nats_distinct_mod_p_private (Sum.elim (fun _ => 1) fun _ : Unit => b) (fun x => Sum.elim (θ x) fun _ => u x) Y
def base_change_data (h : MvPolynomial κ ℂ) (b : ℕ) (u : A → ℂ) : Prop := height_bound_condition_valuation_equivalence_asymptotics Y θ b u ∧ (vanishingIdeal ℂ (scaled_evaluation_set Y θ b u)).IsPrime ∧
  ∀ z ∈ zeroLocus ℂ (vanishingIdeal ℂ (scaled_evaluation_set Y θ b u)), eval (z ∘ Sum.inl) h ≠ 0 → z ∈ scaled_evaluation_set Y θ b u
variable {Y θ} {b d : ℕ} {u : A → ℂ}
omit [Fintype κ] in
theorem membership_characterization_bounded_height_polynomials_and_eigenform_existence {z} : z ∈ scaled_evaluation_set Y θ b u ↔ ∃ s : ℂ, s ≠ 0 ∧ ∃ x ∈ Y, z = Sum.elim (s • θ x) fun _ => s ^ b * u x := by
  simp [scaled_evaluation_set, good_tuple_structure_polynomial_representation_and_determinant_solvers.small_nats_distinct_mod_p_private, funext_iff]
def dependence_transfer_lemma : Prop := ∀ (A κ : Type) [Fintype κ] (Y : Set A) (θ : A → κ → ℂ) b (u : A → ℂ) h Δ p, fast_growing_bounds_algebraic.B.approximation_structure_probabilistic_independence_bounds Y θ Δ → p ∈ Y → eval (θ p) h ≠ 0 → θ p ≠ 0 → 0 < b →
  (∀ c, base_change_data Y θ h 1 (θ · c)) → (∀ L : MvPolynomial κ ℂ, L.IsHomogeneous b → base_change_data Y θ h b fun x => u x + eval (θ x) L) → u p ≠ 0 →
    ∃ P, approximation_growth_bounds.complex_structure_matrix Set.univ (Δ * b) P ∧ eval (θ p) P ≠ 0 ∧ ∀ x ∈ Y, u x = 0 → eval (θ x) P = 0
end diophantine_approximation_bounds_7.direct_sum_decomposition
