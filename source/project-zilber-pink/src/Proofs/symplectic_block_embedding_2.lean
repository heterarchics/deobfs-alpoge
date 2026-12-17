import Proofs.symplectic_block_embedding
import Proofs.growth_bound_predicates_2
import Proofs.cardinality_existence_bounds
import Proofs.bounded_complexity_conjecture
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.Sc]
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.T
open Matrix Complex matrix_quadratic_form_bounds
open matrix_quadratic_form_bounds.torus_fourier_theta_series hiding map_ofReal_formula over_morphism_component_properties cast_vec_int_to_rat
open W (bounded_integral_element_conjecture_hypothesis_coercions nonvanishing_up_to_scalar)
open W.matrix_determinant_and_nullspace
variable {g : ℕ} {τ : triplet_structure g} {s : ℂ} {B : ℝ}
theorem base_implies_symplectic_block_embedding (base : fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.divisibility_base_property) : conjecture_8_statement := fun g => by
  obtain ⟨M₀, m0, H⟩ := base g 1 one_pos
  refine ⟨M₀, m0, fun M hM hd => ?_⟩
  obtain ⟨-, 𝒯, b⟩ := H M hM hd
  have pm := fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.shift_le_x.relation_monotone_zero_level (fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.cardinality_existence_bounds.perm_2 g M)
  refine ⟨⟨8 * M ^ 2 * Fintype.card (Equiv.Perm (separating_model_data g M)), by have := Fintype.card_pos (α := Equiv.Perm (separating_model_data g M)); positivity,
    fun δ s τ hτ _ h => ?_⟩, fun δ h => Subgroup.subset_closure fun τ hτ => ?_⟩
  · obtain ⟨π, ζ, integer_matrix_one, -, total_scale⟩ := b.mono δ
    obtain ⟨t, t2, sum_bounded_by_next_growth⟩ := total_scale _ hτ
    obtain ⟨i, hi⟩ := nonzero_coordinate_exists_symplectic_block_embedding b hτ
    have k : ∀ k : ℕ, (s ^ (8 * M ^ 2)) ^ k * rational_theta_series M τ ((π ^ k : Equiv.Perm _) i) ^ (8 * M ^ 2) =
        (t ^ (8 * M ^ 2)) ^ k * rational_theta_series M τ i ^ (8 * M ^ 2) := fun k => by
      induction k with
      | zero => simp
      | succ k ih =>
        have := congrArg (· ^ (8 * M ^ 2)) (sum_bounded_by_next_growth ((π ^ k : Equiv.Perm _) i))
        simp only [h, Pi.smul_apply, smul_eq_mul, mul_pow, integer_matrix_one, mul_one] at this
        rw [pow_succ' π, Equiv.Perm.mul_apply, pow_succ, mul_assoc, this, mul_left_comm, ih, pow_succ' _ k, mul_assoc]
    have := k (Fintype.card (Equiv.Perm (separating_model_data g M)))
    rw [pow_card_eq_one, Equiv.Perm.one_apply, mul_left_inj' (pow_ne_zero _ hi)] at this
    rw [pow_mul', pow_mul, this, pow_mul _ (8 * M ^ 2), ← t2]
    ring
  · obtain ⟨κ, kappa_injective, v⟩ := (conj_equiv_refl_under_invariance period_domain_axiom_holds_matrix_quadratic_form_bounds helper_lemma δ hτ (norm_preservation_mod_2N period_domain_axiom_holds_matrix_quadratic_form_bounds (Or.inl h))).val
    refine ⟨κ⁻¹, inv_ne_zero kappa_injective, funext fun c => ?_⟩
    obtain ⟨n, hn⟩ := compatible_complex_real_algebra_structure.matrix_action_mod_n h (compatible_complex_real_algebra_structure.nat_seq_to_real_seq c)
    have := v M _ (by positivity) dvd_rfl (compatible_complex_real_algebra_structure.nat_seq_to_real_seq c)
    rw [hn, show ((2 * M ^ 2 : ℕ) : ℤ) • n = ((2 * M : ℕ) : ℤ) • (M : ℤ) • n by rw [smul_smul]; congr 1; push_cast; ring,
      compatible_complex_real_algebra_structure.theta_shift_identity_galois_descent_theta_functions _ _ _ hM, ← compatible_complex_real_algebra_structure.coefficient_sum_formula, ← compatible_complex_real_algebra_structure.coefficient_sum_formula, number_theoretic_transfer.closure_transfer_across_spans, smul_dotProduct, smul_eq_mul, Int.cast_mul, Int.cast_natCast,
      mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 hM.ne'), exp_int_one, one_mul, RingEquiv.refl_apply] at this
    rw [Pi.smul_apply, this, smul_eq_mul, inv_mul_cancel_left₀ kappa_injective]
end almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.T
