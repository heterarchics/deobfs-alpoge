import Proofs.empty_module_29
import Proofs.primitive_root_unity
import Proofs.quadratic_fourier_lattice
import Proofs.quadratic_form_matrix_bounds
import Proofs.integer_vector_preservation
import Proofs.lattice_norm_discriminant

set_option linter.unusedSectionVars false
open Module Matrix ring_automorphism_lifting.K vanishing_ideal_cone_geometry galois_stabilizer_arithmetic
noncomputable section
namespace lattice_reindexing_linear_maps.K.dual_basis_structure_galois_valuation_descent

variable {g r : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

theorem imaginary_part_conjugation_analytic_bounds_quadratic_forms (Ω : Matrix (Fin g) (Fin g) ℂ) (U : Matrix (Fin g) (Fin g) ℤ) :
    ((U.map Int.cast)ᵀ * Ω * U.map Int.cast : Matrix _ _ ℂ).map Complex.im =
      (U.map Int.cast)ᵀ * Ω.map Complex.im * U.map Int.cast := by
  ext i j
  simp [Matrix.mul_apply, Complex.im_sum, Complex.re_sum]

theorem matrix_reduction_bounded_imaginary (d : 2 ∣ r) (z : r ≠ 0) (s : symmetric_positive_definite_imaginary Ω) : ∃ Ω' M, symmetric_positive_definite_imaginary Ω' ∧ monomial_map_structure M ∧ fin_function_fin_equiv_combinatorics r Ω' = M (fin_function_fin_equiv_combinatorics r Ω) ∧
    Ω'.map Complex.im = Ω.map Complex.im ∧ ∀ i j, |(Ω' i j).re| ≤ 1 / 2 := by
  have b : (Matrix.of fun i j => -round (Ω i j).re : Matrix (Fin g) (Fin g) ℤ).IsSymm := by
    ext i j
    simp [s.1.apply i j]
  obtain ⟨h, M, m, e⟩ := lattice_invariant_existence d z s b
  refine ⟨_, M, h, m, e, ?_, fun i j => ?_⟩
  · ext i j
    simp
  · have := abs_sub_round (Ω i j).re
    simpa [sub_eq_add_neg] using this

theorem matrix_reduction_minimality (d : 2 ∣ r) (z : r ≠ 0) (s : symmetric_positive_definite_imaginary Ω) : ∃ (Ω' : _) (c : ℂ) (M : _), symmetric_positive_definite_imaginary Ω' ∧ monomial_map_structure M ∧ c ≠ 0 ∧
    fin_function_fin_equiv_combinatorics r Ω' = c • M (fin_function_fin_equiv_combinatorics r Ω) ∧ ∀ (Ω'' : _) (c' : ℂ) (M' : _), symmetric_positive_definite_imaginary Ω'' → monomial_map_structure M' → c' ≠ 0 →
      fin_function_fin_equiv_combinatorics r Ω'' = c' • M' (fin_function_fin_equiv_combinatorics r Ω') → 10 ≤ 11 * ‖c'‖ := by
  set N : Set ℝ := {t | ∃ (Ω' : _) (c : ℂ) (M : _), symmetric_positive_definite_imaginary Ω' ∧ monomial_map_structure M ∧ c ≠ 0 ∧
    fin_function_fin_equiv_combinatorics r Ω' = c • M (fin_function_fin_equiv_combinatorics r Ω) ∧ t = ‖fin_function_fin_equiv_combinatorics r Ω'‖} with hN
  have ne : N.Nonempty := ⟨_, Ω, 1, 1, s, monomial_map_structure.one_2, one_ne_zero, by simp, rfl⟩
  have p : (0 : ℝ) < 2 ^ g := by positivity
  have lb : ∀ t ∈ N, (2 ^ g : ℝ)⁻¹ ≤ t := by
    rintro _ ⟨Ω', c, M, s', -, -, -, rfl⟩
    rw [inv_le_iff_one_le_mul₀' p]
    exact low d z s'
  have mollified_bound : BddBelow N := ⟨_, lb⟩
  have pos : 0 < sInf N := lt_of_lt_of_le (inv_pos.2 p) (le_csInf ne lb)
  obtain ⟨t, ⟨Ω', c, M, s', m, c0, e, rfl⟩, lt⟩ :=
    exists_lt_of_csInf_lt ne (show sInf N < 11 / 10 * sInf N by linarith)
  refine ⟨Ω', c, M, s', m, c0, e, fun Ω'' c' M' s'' m' h_obtained_3 e' => ?_⟩
  have h : sInf N ≤ ‖fin_function_fin_equiv_combinatorics r Ω''‖ := csInf_le mollified_bound ⟨Ω'', c' * c, M' * M, s'', m'.mul m, mul_ne_zero h_obtained_3 c0, by
    rw [e', e]; simp [smul_smul], rfl⟩
  rw [e', norm_smul, m'.norm z] at h
  have := norm_nonneg c'
  by_contra k
  push Not at k
  nlinarith [mul_le_mul_of_nonneg_left lt.le this]

theorem reduce (d : 2 ∣ r) (z : r ≠ 0) (s : symmetric_positive_definite_imaginary Ω) :
    ∃ (Ω' : _) (c : ℂ) (M : _), reduction_structure_residue_map_module_structure Ω' ∧ monomial_map_structure M ∧ c ≠ 0 ∧ fin_function_fin_equiv_combinatorics r Ω = c • M (fin_function_fin_equiv_combinatorics r Ω') := by
  obtain ⟨Ω₁, c, M, s₁, m, c0, e, h⟩ := matrix_reduction_minimality d z s
  have hs : (Ω₁.map Complex.im).IsSymm := s₁.1.map _
  obtain ⟨U, u, k⟩ := quadratic_form_bound_diagonal_condition g (Ω₁.map Complex.im) hs (1 / 2) (by norm_num) (fun U u i => by
    obtain ⟨s₂, M₂, m₂, e₂⟩ := positive_definite_with_rational_decomposition d z s₁ u
    obtain ⟨alg_closed_field, M₃, s₃, m₃, e₃, i₃, r₃⟩ := matrix_reduction_bounded_imaginary d z s₂
    obtain ⟨h_inv_map_eq_id, c₄, M₄, s₄, m₄, n₄, h_inverse_eq_id, e₄⟩ := diagonal_entry_scaling_existence d z s₃ i
    have := h h_inv_map_eq_id c₄ (M₄ * M₃ * M₂) s₄ ((m₄.mul m₃).mul m₂) h_inverse_eq_id (by rw [e₄, e₃, e₂]; rfl)
    rw [← imaginary_part_conjugation_analytic_bounds_quadratic_forms, ← i₃, Matrix.map_apply]
    have p : 0 < (alg_closed_field i i).im := s₃.2.diag_pos (i := i)
    have q : ‖alg_closed_field i i‖ ^ 2 = (alg_closed_field i i).re ^ 2 + (alg_closed_field i i).im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have a : 4 / 5 ≤ ‖alg_closed_field i i‖ := by nlinarith
    have b := abs_le.1 (r₃ i i)
    by_contra k
    push Not at k
    nlinarith)
  obtain ⟨s₂, M₂, m₂, e₂⟩ := positive_definite_with_rational_decomposition d z s₁ u
  obtain ⟨alg_closed_field, M₃, s₃, m₃, e₃, i₃, r₃⟩ := matrix_reduction_bounded_imaginary d z s₂
  obtain ⟨M', m', e'⟩ := ((m₃.mul m₂).mul m).inv_2 z
  refine ⟨alg_closed_field, c⁻¹, M', ⟨⟨s₃, fun x => ?_⟩, fun i j => (r₃ i j).trans (by norm_num)⟩, m', inv_ne_zero c0, ?_⟩
  · have := k x
    rw [i₃, imaginary_part_conjugation_analytic_bounds_quadratic_forms]
    push_cast
    linarith
  · have : M' (M₃ (M₂ (M (fin_function_fin_equiv_combinatorics r Ω)))) = fin_function_fin_equiv_combinatorics r Ω := congrArg (fun F : End ℂ _ => F (fin_function_fin_equiv_combinatorics r Ω)) e'
    rw [e₃, e₂, e]
    simp [this, smul_smul, c0]

end lattice_reindexing_linear_maps.K.dual_basis_structure_galois_valuation_descent

end
