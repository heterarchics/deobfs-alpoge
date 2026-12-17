import Proofs.iterated_power_inequalities
import Proofs.approximation_valuation_bounds
import Proofs.submodule_height_bounds
import Proofs.galois_orbit_specialization
import Proofs.bounded_commuting_symplectic
import Proofs.rational_bounded_decomposition
import Proofs.adjoint_lie_algebra_2

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.approximation_valuation_bounds
open almost_complex_lattice_automorphic Matrix automorphic_forms_lie_algebra.B almost_complex_lattice_automorphic.L
open matrix_quadratic_form_bounds (matrix_over fin_g_coproduct omega_is_good toR int_matrix_to_real_matrix_quadratic_form_bounds)
attribute [local irreducible] fast_growing_bounds_algebraic.A
variable {ι : Type} [Fintype ι] {a b : ℕ}
theorem relation_weakening {f : ι → ℤ} (h : ∀ i, |f i| ≤ a) : |∑ i, f i| ≤ (Fintype.card ι * a : ℕ) :=
  (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun i _ => h i).trans_eq (by simp))
theorem abs_mul_le_mul_abs {x y : ℤ} (h : |x| ≤ a) (k : |y| ≤ b) : |x * y| ≤ (a * b : ℕ) :=
  (abs_mul _ _).trans_le ((mul_le_mul h k (abs_nonneg _) (Nat.cast_nonneg _)).trans_eq (Nat.cast_mul a b).symm)
theorem col_span_le_submodule {M N : Matrix ι ι ℤ} (h : ∀ i j, |M i j| ≤ a) (k : ∀ i j, |N i j| ≤ b) (i j) :
    |(M * N) i j| ≤ (Fintype.card ι * (a * b) : ℕ) := relation_weakening fun l => abs_mul_le_mul_abs (h i l) (k l j)
theorem factorial_clears_denominator_bound_approximation_valuation_bounds_2 {q : ℚ} (h : rational_bounded_by a q) : ∃ m : ℤ, (m : ℚ) = a.factorial * q ∧ |m| ≤ (a.factorial * a : ℕ) := by
  obtain ⟨e, he⟩ := Nat.dvd_factorial q.den_pos h.2
  exact ⟨e * q.num, by rw [he]; push_cast; rw [mul_right_comm, Rat.den_mul_eq_num, mul_comm], abs_mul_le_mul_abs ((Nat.abs_cast e).trans_le
    (Nat.cast_le.2 (he ▸ Nat.le_mul_of_pos_left e q.den_pos))) ((Int.natCast_natAbs _).ge.trans (Nat.cast_le.2 h.1))⟩

theorem val (map_compose_law : prop_diophantine_approximation_bound) : main_axiom_system := by
  rintro D g m c R ⟨f_preserves_bound, ⟨nR, -⟩, -⟩ ⟨seq_E6_toM, -, h1, h2⟩ τ p_lifts_to_ring y ⟨⟨hy, cm⟩, al⟩
  replace f_preserves_bound : growth_param_conditions R := f_preserves_bound
  choose K matrix_right_inverse matrix_left_inverse using fun i p q => factorial_clears_denominator_bound_approximation_valuation_bounds_2 (h1 i p q)
  choose Z integer_matrix_one total_scale using fun i p q => factorial_clears_denominator_bound_approximation_valuation_bounds_2 (h2 i p q)
  have f_i_nonzero : (R.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 R.factorial_ne_zero
  have : R ≤ R := le_rfl
  have : A 9 R ≤ A 9 R := le_rfl
  have : Fintype.card (Fin D.n) ≤ R := (Fintype.card_fin _).trans_le nR
  have : Fintype.card (fin_g_coproduct g) ≤ A 1 R := by rw [Fintype.card_sum, Fintype.card_fin]; exact by repeat' first | exact fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.up ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide) | with_reducible first | apply fast_growing_bounds_algebraic.gl_scaling_invariance.ad f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.nat_poly_bound_growth_bound_predicates f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.A_factorial_bound f_preserves_bound
  let U : Set (matrix_over g ℤ) := {M | (∃ x ∈ D.minimal_sub_object y, ∃ w, omega_is_good M = continuous_linear_map_pi_proj ℚ c x + low_level_map_evaluation_maps_and_complement_decomposition_3 ℚ c w) ∧ ∀ p q, |M p q| ≤ A 12 R}
  have mapped_G_satisfies_condition : ∀ M ∈ U, ∀ M' ∈ U, M * M' = M' * M := by
    rintro M ⟨⟨x, u, w, e⟩, -⟩ M' ⟨⟨x', u', w', e'⟩, -⟩
    refine matrix_quadratic_form_bounds.gaussian_sum_period_domain.T.intEmbed_injective ?_
    rw [matrix_quadratic_form_bounds.gaussian_sum_period_domain.T.int_to_rat_mul, matrix_quadratic_form_bounds.gaussian_sum_period_domain.T.int_to_rat_mul, e, e']
    exact (Commute.add_left (Commute.add_right (sub_eq_zero.1 ((rho_map_preserves_commutator c x x').symm.trans (by
      rw [mem_iff_ad_zero.1 (transfer_structure_congruence.p_adic_density_averaging.bottom_iff_le_closure.1 cm u') x u, map_zero]))) (rho_z_commute c w' x).symm) ((rho_z_commute c w x').add_right (z_map_self_commute c w w'))).eq
  have sp : matrix_quadratic_form_bounds.cast_to_complex (τ y) ∈ Submodule.span ℝ ((fun M : matrix_over g ℤ => M.map (Int.cast : ℤ → ℝ)) '' U) := by
    generalize e : Submodule.span ℝ ((fun M : matrix_over g ℤ => M.map (Int.cast : ℤ → ℝ)) '' U) = W
    have k : ∀ M ∈ U, ∀ X : matrix_over g ℝ, (∀ p q, (M p q : ℝ) = R.factorial * X p q) → X ∈ W := fun M u X h =>
      (W.smul_mem_iff f_i_nonzero).1 (e ▸ Submodule.subset_span ⟨M, u, Matrix.ext h⟩)
    rw [(p_lifts_to_ring y hy).2]
    refine add_mem (W.smul_mem _ ((real_span_le_iff (W := W.comap (continuous_linear_map_pi_proj ℝ c))).2 (fun x u => ?_) (projection_satisfies_relation hy).2.2)) (sum_mem fun i _ => W.smul_mem _
      (k (of (Z i)) ⟨⟨0, zero_mem _, Pi.single i R.factorial, Matrix.ext fun p q => ?_⟩, fun p q => (total_scale i p q).trans
        (Int.ofNat_le.2 (by repeat' first | exact fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.up ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide) | with_reducible first | apply fast_growing_bounds_algebraic.gl_scaling_invariance.ad f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.nat_poly_bound_growth_bound_predicates f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.A_factorial_bound f_preserves_bound))⟩ _ fun p q => (Rat.cast_intCast _).symm.trans ((congrArg _ (integer_matrix_one i p q)).trans (by push_cast; rfl))))
    · have := transfer_structure_congruence.integral_lift_result.lift_equiv (W := (W.restrictScalars ℚ).comap (Fintype.linearCombination ℚ fun i => toR (c.ρ i)))
        (map_compose_law D R y f_preserves_bound nR al cm) (fun a u l => k (of fun p q => ∑ i, a i * K i p q) ⟨⟨_, Submodule.smul_mem _ (R.factorial : ℚ) u, 0,
          Matrix.ext fun p q => by simp [omega_is_good, rho_linear_map_apply, Matrix.sum_apply, matrix_right_inverse, cast_vec_int_to_rat, Finset.mul_sum, mul_left_comm]⟩, fun p q =>
          (relation_weakening fun i => abs_mul_le_mul_abs (l i) (matrix_left_inverse i p q)).trans (Int.ofNat_le.2 (by repeat' first | exact fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.up ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide) | with_reducible first | apply fast_growing_bounds_algebraic.gl_scaling_invariance.ad f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.nat_poly_bound_growth_bound_predicates f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.A_factorial_bound f_preserves_bound))⟩ _ fun p q => by
            have := fun i => congrArg (Rat.cast : ℚ → ℝ) (matrix_right_inverse i p q)
            push_cast at this
            simp [Fintype.linearCombination_apply, Matrix.sum_apply, this, cast_vec_int_to_rat, toR, Finset.mul_sum, mul_left_comm, Rat.smul_def]) u
      rw [Submodule.mem_comap, rho_linear_map_apply]
      simp only [int_to_rat_coe, Rat.cast_smul_eq_qsmul]
      exact this
    · rw [map_zero, zero_add, low_level_map_evaluation_maps_and_complement_decomposition_3, Fintype.linearCombination_apply_single]
      exact integer_matrix_one i p q
  have j : ∀ p q, |J (Fin g) ℤ p q| ≤ (1 : ℕ) := by
    rintro (p | p) (q | q) <;> simp [J, one_apply] <;> split_ifs <;> simp
  refine ⟨(p_lifts_to_ring y hy).1.1, U, fun M u => ⟨mapped_G_satisfies_condition M u, (Commute.span_left (by
    rintro _ ⟨M', u', rfl⟩
    exact (matrix_quadratic_form_bounds.gaussian_sum_period_domain.T.determinant_mul_lie_lattice_entry_bounds _ _).symm.trans ((congrArg int_matrix_to_real_matrix_quadratic_form_bounds (mapped_G_satisfies_condition M' u' M u)).trans (matrix_quadratic_form_bounds.gaussian_sum_period_domain.T.determinant_mul_lie_lattice_entry_bounds _ _))) _ sp).eq, (neg_le_abs _).trans
      ((relation_weakening fun p => col_span_le_submodule (col_span_le_submodule (col_span_le_submodule j (N := Mᵀ) fun p q => u.2 q p) j) u.2 p p).trans (Int.ofNat_le.2 ?_))⟩, sp⟩
  have : A 12 R ≤ A 12 R := le_rfl
  exact by repeat' first | exact fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.up ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide) | with_reducible first | apply fast_growing_bounds_algebraic.gl_scaling_invariance.ad f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.nat_poly_bound_growth_bound_predicates f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.A_factorial_bound f_preserves_bound
end fast_growing_bounds_algebraic.approximation_valuation_bounds
