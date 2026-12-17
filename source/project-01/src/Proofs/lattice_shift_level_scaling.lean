import Proofs.message_encoding_function

namespace matrix_quadratic_forms_2.height_approximation_main.surjectivity_of_witness_map

open ring_automorphism_lifting.K vanishing_ideal_cone_geometry galois_stabilizer_spec

variable {g : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

theorem scaling_by_four_lattice_shift (h : symmetric_positive_definite_imaginary Ω) (a : V (Fin g)) (l : (Fin g → ℤ) × (Fin g → ℤ)) :
    to_int_finsupp 4 Ω (4 • (a + lattice_span l)) = ex (256 * sym a (lattice_span l)) • to_int_finsupp 4 Ω (4 • a) := by
  have e1 : 4 • lattice_span l = lattice_span (4 • l) := by
    ext i <;> simp [lattice_span]
  have e2 : ∀ x : V (Fin g), 4 • x = (4 : ℝ) • x := fun x => by
    rw [← Nat.cast_smul_eq_nsmul ℝ]; norm_num
  rw [smul_add, e1, h.gaussian_even_power_shift (m := 4) (by decide) (4 • a) (4 • l), ← e1, e2 a, e2 (lattice_span l),
    sym_smul_left_complex_exponential_fundamentals_3, sym_smul_right_complex_exponential_fundamentals_3]
  congr 2
  push_cast; ring

theorem level_4_to_256 (h : symmetric_positive_definite_imaginary Ω) (b : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) 4) : structure_differentiable_at_zero Ω 256 fun a => to_int_finsupp 4 Ω (4 • a) b := by
  obtain ⟨f, hf, e⟩ := h.c_prime_is_valid.sqrt_eight_lambda_eta h (scaled_y0 b)
  refine ⟨fun z => f ((16 : ℂ) • z), by fun_prop, fun a => ?_⟩
  have h_smul_four_a : ((4 : ℕ) : ℝ) • (4 • a) = (16 : ℝ) • a := by
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul]; norm_num
  simp only [to_int_finsupp]
  rw [h_smul_four_a, e, Prod.smul_fst, real_to_complex_smul, omega_form_smul, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, smul_eq_mul]
  congr 2
  push_cast; ring

end matrix_quadratic_forms_2.height_approximation_main.surjectivity_of_witness_map
