module

public import Proofs.truncated_product_moment
public import Proofs.independent_family_props

@[expose] public section

noncomputable section
open scoped NumberField

namespace spectral_character_approximation.lattice_approximation_and_height_bounds.backward_iteration
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
  {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ}

def backward_iteration_2 (G : field_data_structure_field_valuation_galois b c) (t : 𝓞 L) (y : ∀ k : ℕ, vec_mod_q D (G.modulus_exponent_shifted k)) : ℕ → 𝓞 L
  | 0 => t
  | j + 1 => lift_vec_to_O b (basis_repr_to_zmod b (G.modulus_exponent_shifted (G.n - (j + 1)))
      (lift_vec_to_O b (y (G.n - (j + 1))) + G.π (G.n - (j + 1)) * backward_iteration_2 G t y j))

theorem backward_iter_matches_g_eval (G : field_data_structure_field_valuation_galois b c) (top : product_finite_type → 𝓞 L) (ω : product_finite_type) (j : ℕ) :
    G.generic_lift_sequence top j ω = backward_iteration_2 G (top ω) (fun k => G.X k ω) j := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [field_data_structure_field_valuation_galois.generic_lift_sequence, backward_iteration_2, ih]

theorem backward_iter_tail_independence (G : field_data_structure_field_valuation_galois b c) (t : 𝓞 L) {y y' : ∀ k : ℕ, vec_mod_q D (G.modulus_exponent_shifted k)} {j : ℕ} (hj : j ≤ G.n)
    (h : ∀ m, G.n - j ≤ m → m < G.n → y m = y' m) : backward_iteration_2 G t y j = backward_iteration_2 G t y' j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have h' : ∀ m, G.n - j ≤ m → m < G.n → y m = y' m := fun m h1 h2 => h m (by omega) h2
    simp only [backward_iteration_2, ih (by omega) h', h (G.n - (j + 1)) le_rfl (by omega)]

theorem backward_iter_unfold (G : field_data_structure_field_valuation_galois b c) (t : 𝓞 L) (y : ∀ k : ℕ, vec_mod_q D (G.modulus_exponent_shifted k)) {k : ℕ} (hk : k < G.n) :
    backward_iteration_2 G t y (G.n - k) = lift_vec_to_O b (basis_repr_to_zmod b (G.modulus_exponent_shifted k) (lift_vec_to_O b (y k) + G.π k * backward_iteration_2 G t y (G.n - (k + 1)))) := by
  obtain ⟨j, hj⟩ : ∃ j, G.n - k = j + 1 := ⟨G.n - k - 1, by omega⟩
  have hk' : k = G.n - (j + 1) := by omega
  have hj' : G.n - (k + 1) = j := by omega
  rw [hj, hj']
  subst hk'
  rfl

theorem backward_iter_norm_identity (G : field_data_structure_field_valuation_galois b c) (t : 𝓞 L) (y : ∀ k : ℕ, vec_mod_q D (G.modulus_exponent_shifted k)) {k : ℕ} (hk : k < G.n) :
    basis_repr_to_zmod b (G.modulus_exponent_shifted k) (backward_iteration_2 G t y (G.n - k)) = y k + basis_repr_to_zmod b (G.modulus_exponent_shifted k) (G.π k * backward_iteration_2 G t y (G.n - (k + 1))) := by
  rw [backward_iter_unfold G t y hk, coeff_reduction_divisor, encode_additive, coeff_reduction_divisor]

def extend_seq_by_zero (G : field_data_structure_field_valuation_galois b c) (x : (k : Fin G.n) → vec_mod_q D (G.modulus_exponent_shifted k)) : ∀ k : ℕ, vec_mod_q D (G.modulus_exponent_shifted k) :=
  fun k => if h : k < G.n then x ⟨k, h⟩ else 0

def transform_state (G : field_data_structure_field_valuation_galois b c) (t : 𝓞 L) (x : (k : Fin G.n) → vec_mod_q D (G.modulus_exponent_shifted k)) : (k : Fin G.n) → vec_mod_q D (G.modulus_exponent_shifted k) :=
  fun k => basis_repr_to_zmod b (G.modulus_exponent_shifted k) (backward_iteration_2 G t (extend_seq_by_zero G x) (G.n - k))

theorem transform_state_injective (G : field_data_structure_field_valuation_galois b c) (t : 𝓞 L) : Function.Injective (transform_state G t) := by
  intro x x' hx
  have key : ∀ k : Fin G.n, backward_iteration_2 G t (extend_seq_by_zero G x) (G.n - k) = backward_iteration_2 G t (extend_seq_by_zero G x') (G.n - k) := by
    intro k
    have e := congrFun hx k
    simp only [transform_state, backward_iter_unfold G t _ k.2, coeff_reduction_divisor] at e ⊢
    rw [e]
  have F_a_relation : ∀ k : Fin G.n,
      backward_iteration_2 G t (extend_seq_by_zero G x) (G.n - (k + 1)) = backward_iteration_2 G t (extend_seq_by_zero G x') (G.n - (k + 1)) := by
    intro k
    by_cases hk : (k : ℕ) + 1 < G.n
    · exact key ⟨k + 1, hk⟩
    · have h0 : G.n - (k + 1) = 0 := by omega
      rw [h0]
      rfl
  funext k
  have e := congrFun hx k
  simp only [transform_state] at e
  rw [backward_iter_norm_identity G t (extend_seq_by_zero G x) k.2, backward_iter_norm_identity G t (extend_seq_by_zero G x') k.2, F_a_relation k] at e
  have e' := add_right_cancel e
  simpa [extend_seq_by_zero, k.2] using e'

end spectral_character_approximation.lattice_approximation_and_height_bounds.backward_iteration

namespace spectral_character_approximation.lattice_approximation_and_height_bounds.span_finset_pairwise_properties
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation spectral_character_approximation.lattice_approximation_and_height_bounds spectral_character_approximation.lattice_approximation_and_height_bounds.recursive_approximation_distance

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem small_solution_existence_span_finset_pairwise_properties (w : main_construction_data_additive_combinatorics_sieve L) (G : field_data_structure_field_valuation_galois (w.basis_poly_term 1) w.supported_by_K_only)
    (weakly_in_subalgebra : product_finite_type → vec_mod_q w.D (((G.q₀ : ℕ) ^ (2 * G.e * G.n) * G.R' : ℕ))) (mul_inv_cancel_2 : weakly_in_subalgebra = G.R ∨ ∃ j < G.N, weakly_in_subalgebra = G.sign_order_encard_bounds j)
    (c' : ℤ) : uniform_random_variable fun o (k : Fin G.n) => basis_repr_to_zmod (w.basis_poly_term 1) (G.modulus_exponent_shifted k) (G.small (quotient_mod_v w c' weakly_in_subalgebra) k o) := by
  classical
  let E : product_finite_type → ((k : Fin G.n) → vec_mod_q w.D (G.modulus_exponent_shifted k)) := fun ω k => G.X k ω
  have hU : entropy_decomposition_determinant.probabilistic_independence_bounds.uniform_random_variable (entropy_decomposition_determinant.probabilistic_independence_bounds.shifted_pair E (fun ω => (G.Z ω, G.R ω, fun j : Fin G.N => (G.sign_order_encard_bounds j ω, G.polynomial_closure j ω)))) := G.unit_interval_measure
  obtain ⟨hE, -, hI⟩ := entropy_decomposition_determinant.probabilistic_independence_bounds.indep_pair_iff_probabilistic_independence_bounds_3.1 hU
  have h_ae_linear : entropy_decomposition_determinant.probabilistic_independence_bounds.Indep E weakly_in_subalgebra := by
    refine entropy_decomposition_determinant.probabilistic_independence_bounds.Indep.mono hI (entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure.indep_self E) ?_
    intro ω ω' h
    rcases mul_inv_cancel_2 with rfl | ⟨j, hj, rfl⟩
    · exact congrArg (fun t => t.2.1) h
    · exact congrArg (fun t => (t.2.2 ⟨j, hj⟩).1) h
  let e : vec_mod_q w.D ((G.q₀ : ℕ) ^ (2 * G.e * G.n) * G.R') →
      ((k : Fin G.n) → vec_mod_q w.D (G.modulus_exponent_shifted k)) ≃ ((k : Fin G.n) → vec_mod_q w.D (G.modulus_exponent_shifted k)) := fun z =>
    Equiv.ofBijective (backward_iteration.transform_state G ((c' : 𝓞 L) * lift_vec_to_O (w.basis_poly_term 1) z))
      (backward_iteration.transform_state_injective G _).bijective_of_finite
  have h_approx_cond_14 := (entropy_decomposition_determinant.probabilistic_independence_bounds.Indep.rel_update hE h_ae_linear e).1
  convert h_approx_cond_14 using 1
  funext o k
  show basis_repr_to_zmod (w.basis_poly_term 1) (G.modulus_exponent_shifted k) (G.small (quotient_mod_v w c' weakly_in_subalgebra) k o) =
    backward_iteration.transform_state G ((c' : 𝓞 L) * lift_vec_to_O (w.basis_poly_term 1) (weakly_in_subalgebra o)) (E o) k
  simp only [backward_iteration.transform_state, field_data_structure_field_valuation_galois.small, backward_iteration.backward_iter_matches_g_eval]
  congr 1
  exact backward_iteration.backward_iter_tail_independence G _ (by omega) (fun m _ hm => by simp [backward_iteration.extend_seq_by_zero, hm, E])

end spectral_character_approximation.lattice_approximation_and_height_bounds.span_finset_pairwise_properties
