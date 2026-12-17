import Proofs.subvariety_filtration
import Proofs.theta_transformation_formula

set_option autoImplicit false
noncomputable section
namespace matrix_quadratic_form_bounds.compatible_complex_real_algebra_structure
open Matrix Complex matrix_quadratic_form_bounds.number_theoretic_transfer matrix_quadratic_form_bounds.torus_fourier_theta_series

theorem quartic_sum_expansion_identity {g h : ℕ} (h0 : 0 < h) {τ : triplet_structure g} (hτ : τ ∈ symm_implies g) (a b c d y : lie_algebra_basis_structure g)
    (e : a + b + c + d + (2 : ℤ) • y = 0) : 2 ^ g * (complex_span_of_rational_lattice h τ a * complex_span_of_rational_lattice h τ b * complex_span_of_rational_lattice h τ c * complex_span_of_rational_lattice h τ d) =
    ∑ m : fin_g_coproduct g → Fin 2, complex_exponential_at_rational h (4 * h ^ 2 * 0 + 2 * h * closure_transfer_across_spans y (unit_factor_of_two m)) * (complex_span_of_rational_lattice h τ (a + y + (h : ℤ) • unit_factor_of_two m) *
      complex_span_of_rational_lattice h τ (b + y + (h : ℤ) • unit_factor_of_two m) * complex_span_of_rational_lattice h τ (c + y + (h : ℤ) • unit_factor_of_two m) * complex_span_of_rational_lattice h τ (d + y + (h : ℤ) • unit_factor_of_two m)) := by
  have : (h : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h0.ne'
  have u : ∀ a, complex_span_of_rational_lattice h τ a = base_scale_factor τ ((2 * h : ℂ)⁻¹ • cast_vec_int_to_rat a) := fun a => (avg_eq_smul_inv τ a _).trans (by push_cast; rfl)
  have v : ∀ a m : lie_algebra_basis_structure g, (2 * h : ℂ)⁻¹ • cast_vec_int_to_rat (a + (h : ℤ) • m) = (2 * h : ℂ)⁻¹ • cast_vec_int_to_rat a + (2 : ℂ)⁻¹ • cast_vec_int_to_rat m := fun a m => by
    rw [map_add, int_vec_to_complex_smul, smul_add, smul_smul]; congr 2; push_cast; field_simp
  · simp only [u, v]
    simp only [map_add, smul_add]
    rw [base_case_trivial_2 hτ (y := (2 * h : ℂ)⁻¹ • cast_vec_int_to_rat y) (by
      simp only [← smul_add, ← map_add]; rw [add_assoc _ y, ← two_smul ℤ y, e, map_zero, smul_zero])]
    refine Finset.sum_congr rfl fun m _ => congrArg (· * _) ?_
    rw [sesquilinear_form_smul_left_torus_fourier_theta_series, bilinear_form_agreement_galois_descent_theta_functions, complex_exponential_at_rational]; congr 1; push_cast; field_simp; ring

theorem exponential_identity_even {h : ℕ} (h0 : 0 < h) (n : ℤ) : ∃ k : ℕ, complex_exponential_at_rational h n = epsilon_M (2 * h) ^ k := by
  have : (h : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h0.ne'
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg n (show (8 * h ^ 2 : ℤ) ≠ 0 by positivity))
  refine ⟨k, ?_⟩
  rw [← Int.emod_add_mul_ediv n (8 * h ^ 2), hk, complex_exponential_at_rational, epsilon_M, ex, ex, ← exp_nat_mul, exp_eq_exp_iff_exists_int]
  refine ⟨n / (8 * h ^ 2), ?_⟩
  generalize n / (8 * h ^ 2) = q
  push_cast
  field_simp
  ring

end matrix_quadratic_form_bounds.compatible_complex_real_algebra_structure

namespace approximation_growth_bounds.U.zilber_pink_proof
open matrix_quadratic_form_bounds matrix_quadratic_form_bounds.number_theoretic_transfer matrix_quadratic_form_bounds.compatible_complex_real_algebra_structure

theorem zilber_pink_proved : zilber_pink_proof := by
  rintro g _ _ h0 ⟨f, rfl⟩ ⟨t, rfl⟩
  have t0 := Nat.pos_of_mul_pos_left h0
  have f_i_nonzero : 0 < f := Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_right h0)
  refine ⟨fun c => ⟨fun i => ⟨c i * t, Nat.mul_lt_mul_of_pos_right (c i).2 t0⟩, fun τ => congrArg (coefficient_true_branch τ)
    (funext fun i => by push_cast; field_simp)⟩, ?_⟩
  rw [mul_assoc]
  have h0 := Nat.mul_pos f_i_nonzero t0
  generalize f * t = h at h0
  intro x
  have p : (0 : ℤ) < 2 * h := by positivity
  have nu : ∀ τ (c : separating_model_data g (2 * h)), rational_theta_series (2 * h) τ c = complex_span_of_rational_lattice h τ fun i => (c i : ℕ) := fun τ c =>
    congrArg (coefficient_true_branch τ) (funext fun i => by push_cast; rfl)
  have dec : ∀ w : lie_algebra_basis_structure g, ∃ (r : separating_model_data g (2 * h)) (n : lie_algebra_basis_structure g), w = (fun i => ((r i : ℕ) : ℤ)) + (2 * h : ℤ) • n := fun w =>
    ⟨fun i => ⟨(w i % (2 * h)).toNat, by have := Int.emod_lt_of_pos (w i) p; omega⟩, fun i => w i / (2 * h),
      funext fun i => by simp [Int.emod_nonneg _ p.ne', Int.emod_add_mul_ediv]⟩
  let a : lie_algebra_basis_structure g := fun i => (x i : ℕ)
  choose r n e using fun m => dec (a + a + (h : ℤ) • unit_factor_of_two m)
  choose k hk using exponential_identity_even h0
  refine ⟨fun m => k (4 * h ^ 2 * 0 + 2 * h * closure_transfer_across_spans a (unit_factor_of_two m)) + k (4 * h ^ 2 * reindexed_product_function (n m) + 2 * h * closure_transfer_across_spans (n m) fun i =>
    (r m i : ℕ)), r, fun m i => ⟨m i * f, Nat.mul_lt_mul_of_pos_right (m i).2 f_i_nonzero⟩, fun τ hτ => ?_⟩
  have S := (transcendence_basis_derivation_transfer_holds g h h0 τ hτ).1
  have := quartic_sum_expansion_identity h0 hτ a (-a) (-a) (-a) a (by rw [two_smul]; abel)
  rw [S.even] at this
  refine (congrArg _ (by rw [nu]; ring)).trans (this.trans (Finset.sum_congr rfl fun m _ => ?_))
  rw [e, S.affine_transform, neg_add_cancel, zero_add, pow_add, ← hk, ← hk, nu, show complex_span_of_rational_lattice h τ ((h : ℤ) • unit_factor_of_two m) = rational_theta_series (2 * f) τ
    fun i => ⟨m i * f, Nat.mul_lt_mul_of_pos_right (m i).2 f_i_nonzero⟩ from congrArg (coefficient_true_branch τ) (funext fun i => by
      simp only [unit_factor_of_two, Pi.smul_apply, smul_eq_mul]; push_cast; field_simp)]
  ring

end approximation_growth_bounds.U.zilber_pink_proof
