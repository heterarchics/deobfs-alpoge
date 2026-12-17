import Proofs.empty_module_29
import Proofs.primitive_root_unity
import Proofs.quadratic_fourier_lattice
import Proofs.twisted_pair_action
import Proofs.padic_unit_norm
import Proofs.padic_norm_integral_element
import Proofs.finite_aut_orbit_range
import Proofs.valuation_subring_surjective
import Proofs.hilbert_degree_inequality
import Proofs.lift_exponential_property
import Proofs.lattice_norm_geometry
import Proofs.eigenform_lattice_structure
import Proofs.matrix_product_identity
import Proofs.standard_etale_chart

namespace generic_point_structure.big_o_power

open galois_stabilizer_arithmetic group_action_lifting vanishing_ideal_cone_geometry ring_automorphism_lifting.K Matrix
variable {n : Type} [Fintype n] [DecidableEq n]
variable {M : field_structure_def} [NumberField M] {E : ℚ → algebraic_closure_Q_galois_stabilizer_arithmetic} {θ : pair_of_rational_vectors n → algebraic_closure_Q_galois_stabilizer_arithmetic} {Φ : stabilizer_of_intermediate_field M →* AddMonoid.End (pair_of_rational_vectors n ⧸ growth_condition_transcendence_degree_bounds_6 n)}
  {e₀ : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ} {Ω : Matrix n n ℂ} {c : ℂ} {l : ℕ}

theorem coefficient_nonzero_theta_product_identities (m : noetherian_condition e₀ Ω c E θ) : c ≠ 0 := by
  obtain ⟨j, hj⟩ := nonvanishing_gaussian_shift m.sg le_rfl
  obtain ⟨b, -, hb⟩ := hj 0
  rw [zero_add, m.coefficient_true_branch] at hb
  exact left_ne_zero_of_mul hb

theorem theta_product_identity_theta_product_identities (m : noetherian_condition e₀ Ω c E θ) (a : Fin 4 → pair_of_rational_vectors n) :
    2 ^ Fintype.card n * ∏ i, θ (a i - (2 : ℚ)⁻¹ • ∑ j, a j) =
      ∑ b : extended_index_type_sieve_bilinear_intersection_axioms n 2, E (cross_term_matrix (project_to_tail b) (∑ j, a j)) * ∏ i, θ (a i + project_to_tail b) := by
  have : _ * ∏ i : Fin 4, _ = ∑ b, _ * ∏ i : Fin 4, _ := matrix_product_sum_identity m.sg two_ne_zero a
  simp only [m.coefficient_true_branch, ← m.ex, Pi.zero_apply, zero_add, Finset.prod_mul_distrib, Finset.prod_const,
    mul_left_comm _ (c ^ _), ← Finset.mul_sum] at this
  refine e₀.injective ?_
  simpa only [map_mul, map_pow, map_ofNat, map_prod, map_sum, Nat.cast_ofNat] using
    mul_left_cancel₀ (pow_ne_zero _ (coefficient_nonzero_theta_product_identities m)) this

end generic_point_structure.big_o_power
