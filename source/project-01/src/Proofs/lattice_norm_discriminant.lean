import Proofs.empty_module_29
import Proofs.primitive_root_unity
import Proofs.quadratic_fourier_lattice
import Proofs.lattice_norm_geometry
import Proofs.gauss_sum_quadratic_forms
import Proofs.eigenvalue_quotient_action
import Proofs.theta_lattice_bounds

set_option linter.unusedSectionVars false
open Module Matrix ring_automorphism_lifting.K vanishing_ideal_cone_geometry galois_stabilizer_arithmetic
noncomputable section
namespace lattice_reindexing_linear_maps.K.dual_basis_structure_galois_valuation_descent

variable {g r : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

theorem scalar_mul_mem_lattice {m : ℕ} (b : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) m) : m • project_to_tail b ∈ growth_condition_transcendence_degree_bounds_6 (Fin g) := by
  rcases eq_or_ne m 0 with rfl | h
  · rw [zero_smul]; exact zero_mem _
  have : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.2 h
  refine mem_lattice_iff_pair.2 ⟨(fun i => (b.1 i : ℕ), fun i => (b.2 i : ℕ)), ?_⟩
  ext i <;> simp [pair_to_lattice_element, project_to_tail] <;> field_simp

theorem div_mul_mem_lattice {m k : ℕ} (d : m ∣ k) {a : pair_of_rational_vectors (Fin g)} (h : m • a ∈ growth_condition_transcendence_degree_bounds_6 _) : k • a ∈ growth_condition_transcendence_degree_bounds_6 _ := by
  obtain ⟨c, rfl⟩ := d
  rw [mul_comm, mul_smul]
  exact nsmul_mem h _

theorem norm_invariant_under_translation_analytic_bounds_quadratic_forms (s : symmetric_positive_definite_imaginary Ω) (x : V (Fin g)) (l) : ‖relation_data_fast_growing_bounds_algebraic Ω (x + lattice_span l)‖ = ‖relation_data_fast_growing_bounds_algebraic Ω x‖ := by
  rw [gaussian_shift_formula_vanishing_ideal_cone_geometry s, norm_mul, ← Complex.ofReal_intCast, ← Complex.ofReal_sub, ex_norm_one_complex_exponential_fundamentals, one_mul]

theorem nonzero_discriminant_condition (d : 2 ∣ r) (z : r ≠ 0) (s : symmetric_positive_definite_imaginary Ω) : bounded_matrix_structure (fin_function_fin_equiv_combinatorics r Ω · ≠ 0) := by
  intro b
  obtain ⟨c, hc⟩ := Function.ne_iff.1 (s.vector_x_one_ne_zero even_two two_ne_zero ((2 : ℝ)⁻¹ • replace_form (project_to_tail b)))
  have h1 : relation_data_fast_growing_bounds_algebraic Ω (replace_form (project_to_tail b + project_to_tail c)) ≠ 0 := by
    simp only [ring_automorphism_lifting.K.to_int_finsupp, sqrt_eight_lambda_eta, Pi.zero_apply, Nat.cast_ofNat] at hc
    rw [smul_inv_smul₀ two_ne_zero] at hc
    rw [norm_additive_on_lattice, map_preserves_torsion_element c]
    exact right_ne_zero_of_mul hc
  obtain ⟨i, l, e⟩ := decomposition_of_scalar_multiple z (b := project_to_tail b + project_to_tail c) (by
    rw [smul_add]; exact add_mem (scalar_mul_mem_lattice b) (div_mul_mem_lattice d (scalar_mul_mem_lattice c)))
  refine ⟨i, ?_, ?_⟩
  · rw [show project_to_tail i - project_to_tail b = project_to_tail c - pair_to_lattice_element l by rw [sub_eq_sub_iff_add_eq_add, ← e, add_comm], smul_sub]
    exact sub_mem (div_mul_mem_lattice (by norm_num) (scalar_mul_mem_lattice c)) (nsmul_mem (mem_lattice_iff_pair.2 ⟨l, rfl⟩) _)
  · rw [e, norm_additive_on_lattice, map_pair_preserves_structure, ← norm_ne_zero_iff, norm_invariant_under_translation_analytic_bounds_quadratic_forms s, norm_ne_zero_iff] at h1
    exact h1

theorem norm_bound_by_discriminant (z : r ≠ 0) (s : symmetric_positive_definite_imaginary Ω) {a : pair_of_rational_vectors (Fin g)} (h : r • a ∈ growth_condition_transcendence_degree_bounds_6 _) : ‖relation_data_fast_growing_bounds_algebraic Ω (replace_form a)‖ ≤ ‖fin_function_fin_equiv_combinatorics r Ω‖ := by
  obtain ⟨i, l, rfl⟩ := decomposition_of_scalar_multiple z h
  rw [norm_additive_on_lattice, map_pair_preserves_structure, norm_invariant_under_translation_analytic_bounds_quadratic_forms s]
  exact norm_le_pi_norm (fin_function_fin_equiv_combinatorics r Ω) i

theorem exists_maximal_norm_element_analytic_bounds_quadratic_forms (s : symmetric_positive_definite_imaginary Ω) : ∃ x, 1 ≤ ‖relation_data_fast_growing_bounds_algebraic Ω x‖ ∧ ∀ y, ‖relation_data_fast_growing_bounds_algebraic Ω y‖ ≤ ‖relation_data_fast_growing_bounds_algebraic Ω x‖ := by
  obtain ⟨K, nat_index_eq, pair_two_eq_add⟩ := compact_fundamental_domain_vanishing_ideal_cone_geometry (n := Fin g)
  obtain ⟨x, -, hx⟩ := nat_index_eq.exists_isMaxOn ((pair_two_eq_add 0).imp fun _ h => h.1)
    s.c_prime_is_valid.continuous_2.norm.continuousOn
  have all : ∀ y, ‖relation_data_fast_growing_bounds_algebraic Ω y‖ ≤ ‖relation_data_fast_growing_bounds_algebraic Ω x‖ := fun y => by
    obtain ⟨u, hu, l, rfl⟩ := pair_two_eq_add y
    rw [norm_invariant_under_translation_analytic_bounds_quadratic_forms s]
    exact hx hu
  refine ⟨x, ?_, all⟩
  have h := periodic_function_fourier.co_one_formula s 0
  have z : periodic_function_fourier.continuous_inner_product_composition (0 : Fin g → ℤ) = 0 := funext fun i => by simp [periodic_function_fourier.continuous_inner_product_composition]
  simp only [periodic_function_fourier.co, periodic_function_fourier.zero_periodic_function_fourier, z, zero_dotProduct, mul_zero, add_zero, neg_zero, complex_exp_at_zero_equals_one,
    one_mul] at h
  have := MeasureTheory.norm_setIntegral_le_of_norm_le_const (μ := MeasureTheory.volume)
    (s := periodic_function_fourier.box_set (0 : Fin g → ℝ)) (f := fun y => relation_data_fast_growing_bounds_algebraic Ω (0, y)) (C := ‖relation_data_fast_growing_bounds_algebraic Ω x‖)
    (by rw [periodic_function_fourier.atom_2]; simp) fun y _ => all _
  rw [h] at this
  simpa [MeasureTheory.measureReal_def, periodic_function_fourier.atom_2] using this

theorem low (d : 2 ∣ r) (z : r ≠ 0) (s : symmetric_positive_definite_imaginary Ω) : 1 ≤ 2 ^ g * ‖fin_function_fin_equiv_combinatorics r Ω‖ := by
  obtain ⟨x, x1, hx⟩ := exists_maximal_norm_element_analytic_bounds_quadratic_forms s
  obtain ⟨c, hc⟩ := (linear_form_preservation s two_ne_zero).differentiable_division_holds
  have theta_nonvanishing_bound := norm_nonneg (fin_function_fin_equiv_combinatorics r Ω)
  set N := ‖fin_function_fin_equiv_combinatorics r Ω‖ with hN
  set S := ‖relation_data_fast_growing_bounds_algebraic Ω x‖
  have key : ∀ a : pair_of_rational_vectors (Fin g), 2 ^ g * ‖relation_data_fast_growing_bounds_algebraic Ω (replace_form a)‖ ^ 4 ≤ 2 ^ g * (2 ^ g * (N ^ 3 * S)) := fun a => by
    have h := congrArg norm (hc ![0, (2 : ℚ) • a, 0, 0])
    have e : ((2 : ℕ) : ℚ)⁻¹ • ∑ j : Fin (2 * 2), ![0, (2 : ℚ) • a, 0, 0] j = a := by
      simp [Fin.sum_univ_four, smul_smul]
    have ev := (linear_form_preservation s two_ne_zero).even a
    rw [e, Fin.prod_univ_four] at h
    simp only [Matrix.cons_val, zero_sub, two_smul, add_sub_cancel_right, ev, norm_mul, norm_pow,
      Fintype.card_fin, Nat.cast_ofNat, Complex.norm_ofNat] at h
    refine (le_of_eq (by rw [← h]; ring)).trans ((norm_sum_le _ _).trans
      ((Finset.sum_le_card_nsmul _ _ (N ^ 3 * S) fun b _ => ?_).trans (le_of_eq ?_)))
    · have t := norm_bound_by_discriminant z s (div_mul_mem_lattice d (scalar_mul_mem_lattice b))
      rw [norm_mul, ← Complex.ofReal_ratCast, ex_norm_one_complex_exponential_fundamentals, one_mul, Fin.prod_univ_four]
      simp only [Matrix.cons_val, zero_add, norm_mul]
      have := hx (replace_form (a + a + project_to_tail b))
      calc _ ≤ N * S * N * N := by gcongr
        _ = _ := by ring
    · simp [mul_assoc]
  have cl : IsClosed {y : V (Fin g) | 2 ^ g * ‖relation_data_fast_growing_bounds_algebraic Ω y‖ ^ 4 ≤ 2 ^ g * (2 ^ g * (N ^ 3 * S))} :=
    isClosed_le (continuous_const.mul (s.c_prime_is_valid.continuous_2.norm.pow 4)) continuous_const
  have h1 : 2 ^ g * S ^ 4 ≤ 2 ^ g * (2 ^ g * (N ^ 3 * S)) :=
    (cl.closure_subset_iff.2 (by rintro _ ⟨a, -, rfl⟩; exact key a)) (dense_torsion_image le_rfl x)
  have h2 := le_of_mul_le_mul_left h1 (by positivity)
  rw [← mul_assoc, pow_succ] at h2
  have h3 := (one_le_pow₀ x1).trans (le_of_mul_le_mul_right h2 (by positivity))
  have p : (1 : ℝ) ≤ 2 ^ g := one_le_pow₀ one_le_two
  by_contra! H
  have : N ≤ 1 := by nlinarith
  have : N ^ 3 ≤ N := pow_le_of_le_one theta_nonvanishing_bound this (by norm_num)
  nlinarith

end lattice_reindexing_linear_maps.K.dual_basis_structure_galois_valuation_descent

end
