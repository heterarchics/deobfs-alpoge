import Mathlib
import Proofs.germ_transcendence_foundation
import Proofs.complex_transcendence_extension
import Proofs.discriminant_cusp_form
import Proofs.sl2_matrix_divisibility
import Proofs.bounded_height_exponent_2
import Proofs.bounded_height_exponent

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ideal_geometry_conjectures.Z.hecke_matrix_bounds

theorem complex_linear_identity_hecke_matrix_bounds (a b c d x y u v : ℝ) (hasFDeriv_re_of_hasDerivAt : a * x + b = c * (u * x - v * y) + d * u)
    (hasFDeriv_im_of_hasDerivAt : a * y = c * (u * y + v * x) + d * v) :
    v * ((c * x + d) ^ 2 + (c * y) ^ 2) = (a * d - b * c) * y := by
  linear_combination (-(c * x + d)) * hasFDeriv_im_of_hasDerivAt + (c * y) * hasFDeriv_re_of_hasDerivAt

theorem nonzero_integer_abs_ge_one {c : ℝ} (h : ∃ m : ℤ, c = m) (hc : c ≠ 0) : 1 ≤ |c| := by
  obtain ⟨m, rfl⟩ := h
  have hm : m ≠ 0 := by exact_mod_cast hc
  have h1 : (1 : ℤ) ≤ |m| := Int.one_le_abs hm
  have h2 : ((1 : ℤ) : ℝ) ≤ ((|m| : ℤ) : ℝ) := by exact_mod_cast h1
  simpa [Int.cast_abs] using h2

theorem integer_matrix_coefficient_bound (a b c d x y u v : ℝ) (ha : ∃ m : ℤ, a = m) (hb : ∃ m : ℤ, b = m)
    (hc : ∃ m : ℤ, c = m) (hd : ∃ m : ℤ, d = m) (hN : 0 < a * d - b * c)
    (hx : |x| ≤ 1 / 2) (hu : |u| ≤ 1 / 2) (hy : 4 / 5 ≤ y) (boolean_component_weight : 4 / 5 ≤ v)
    (hasFDeriv_re_of_hasDerivAt : a * x + b = c * (u * x - v * y) + d * u)
    (hasFDeriv_im_of_hasDerivAt : a * y = c * (u * y + v * x) + d * v) :
    |a| ≤ 10 * (a * d - b * c) ^ 2 ∧ |b| ≤ 10 * (a * d - b * c) ^ 2 ∧
      |c| ≤ 10 * (a * d - b * c) ^ 2 ∧ |d| ≤ 10 * (a * d - b * c) ^ 2 := by
  have hN1 : 1 ≤ a * d - b * c := by
    obtain ⟨admissible_from_relation, rfl⟩ := ha
    obtain ⟨graded_alg_hom_iterated, rfl⟩ := hb
    obtain ⟨map_ofReal_formula, rfl⟩ := hc
    obtain ⟨product_height, rfl⟩ := hd
    have e : (admissible_from_relation : ℝ) * product_height - graded_alg_hom_iterated * map_ofReal_formula = ((admissible_from_relation * product_height - graded_alg_hom_iterated * map_ofReal_formula : ℤ) : ℝ) := by push_cast; ring
    rw [e] at hN ⊢
    have h0 : (0 : ℤ) < admissible_from_relation * product_height - graded_alg_hom_iterated * map_ofReal_formula := by exact_mod_cast hN
    have h1 : (1 : ℤ) ≤ admissible_from_relation * product_height - graded_alg_hom_iterated * map_ofReal_formula := h0
    exact_mod_cast h1
  have hy0 : 0 < y := by linarith
  have cons_le_sum_pairs : 0 < v := by linarith
  have K1 := complex_linear_identity_hecke_matrix_bounds a b c d x y u v hasFDeriv_re_of_hasDerivAt hasFDeriv_im_of_hasDerivAt
  have K2 := complex_linear_identity_hecke_matrix_bounds d (-b) (-c) a u v x y (by linear_combination -hasFDeriv_re_of_hasDerivAt) (by linear_combination -hasFDeriv_im_of_hasDerivAt)
  generalize card_def_2 : a * d - b * c = N at *
  have hNN : N ≤ N ^ 2 := by
    have h := mul_le_mul_of_nonneg_left hN1 hN.le
    rw [mul_one] at h; rw [sq]; exact h
  have main_conclusion_with_diophantine : y * ((a - c * u) ^ 2 + (c * v) ^ 2) = N * v := by
    have e : d * a - -b * -c = N := by rw [← card_def_2]; ring
    rw [← e, ← K2]; ring
  by_cases hc0 : c = 0
  · subst hc0
    have hN' : N = a * d := by rw [← card_def_2]; ring
    have ha0 : a ≠ 0 := by intro h; rw [h, zero_mul] at hN'; linarith
    have moller_character_formula : d ≠ 0 := by intro h; rw [h, mul_zero] at hN'; linarith
    have imaginary_part_inequality := nonzero_integer_abs_ge_one ha ha0
    have moller_column_decomposition := nonzero_integer_abs_ge_one hd moller_character_formula
    have h_abs_a_d_eq_n : |a| * |d| = N := by rw [← abs_mul, ← hN']; exact abs_of_pos hN
    have haN : |a| ≤ N := by
      have := le_mul_of_one_le_right (abs_nonneg a) moller_column_decomposition; linarith only [this, h_abs_a_d_eq_n]
    have term_vespqb : |d| ≤ N := by
      have := le_mul_of_one_le_left (abs_nonneg d) imaginary_part_inequality; linarith only [this, h_abs_a_d_eq_n]
    have hb' : b = d * u - a * x := by linarith
    have h_b_le_n : |b| ≤ N := by
      rw [hb']
      calc |d * u - a * x| ≤ |d * u| + |a * x| := abs_sub _ _
        _ = |d| * |u| + |a| * |x| := by rw [abs_mul, abs_mul]
        _ ≤ |d| * (1 / 2) + |a| * (1 / 2) := by gcongr
        _ ≤ N := by linarith only [haN, term_vespqb]
    refine ⟨by linarith only [haN, hNN, hN1], by linarith only [h_b_le_n, hNN, hN1], ?_,
      by linarith only [term_vespqb, hNN, hN1]⟩
    simp only [abs_zero]; positivity
  · have hc1 := nonzero_integer_abs_ge_one hc hc0
    have norm_inv_two_complex_le_one : 1 ≤ c ^ 2 := by
      rw [← sq_abs, sq]; exact one_le_mul_of_one_le_of_one_le hc1 hc1
    have hcc : |c| ≤ c ^ 2 := by
      rw [← sq_abs, sq]; exact le_mul_of_one_le_left (abs_nonneg c) hc1
    have A1 : v * c ^ 2 * y * y ≤ N * y := by
      have e : v * c ^ 2 * y * y = N * y - v * (c * x + d) ^ 2 := by rw [← K1]; ring
      have := mul_nonneg cons_le_sum_pairs.le (sq_nonneg (c * x + d))
      linarith only [e, this]
    have A2 : v * c ^ 2 * y ≤ N := le_of_mul_le_mul_right A1 hy0
    have hyv : y * v ≤ N := by
      have h := mul_le_mul_of_nonneg_left norm_inv_two_complex_le_one (mul_pos hy0 cons_le_sum_pairs).le
      have e : y * v * c ^ 2 = v * c ^ 2 * y := by ring
      linarith only [h, e, A2]
    have h_lower_bound_2 : 16 / 25 ≤ y * v := by
      have h := mul_le_mul hy boolean_component_weight (by norm_num) hy0.le
      linarith only [h]
    have h_sq_le_two_n : c ^ 2 ≤ 2 * N := by
      have h1 := mul_le_mul_of_nonneg_left h_lower_bound_2 (sq_nonneg c)
      have e : c ^ 2 * (y * v) = v * c ^ 2 * y := by ring
      linarith
    have h_n_inl : 0 ≤ N := by linarith
    have h_19 : y ≤ 5 / 4 * N := by
      have h1 := mul_le_mul_of_nonneg_left boolean_component_weight hy0.le
      linarith
    have h_weight_cond_3 : v ≤ 5 / 4 * N := by
      have h1 := mul_le_mul_of_nonneg_left hy cons_le_sum_pairs.le
      linarith
    have eventually_property_c_at_top : (2 * N) ^ 2 = 4 * N ^ 2 := by ring
    have poly_q : (c * x + d) ^ 2 ≤ (2 * N) ^ 2 := by
      have h0 : v * (c * x + d) ^ 2 ≤ N * y := by
        have e : v * (c * x + d) ^ 2 = N * y - v * (c * y) ^ 2 := by rw [← K1]; ring
        have := mul_nonneg cons_le_sum_pairs.le (sq_nonneg (c * y))
        linarith
      have h1 := mul_le_mul_of_nonneg_right boolean_component_weight (sq_nonneg (c * x + d))
      have h2 := mul_le_mul_of_nonneg_left h_19 h_n_inl
      have e : N * (5 / 4 * N) = 5 / 4 * N ^ 2 := by ring
      rw [eventually_property_c_at_top]; have := sq_nonneg N; linarith
    have lie_adjoint_and_bilinear_forms : (a - c * u) ^ 2 ≤ (2 * N) ^ 2 := by
      have h0 : y * (a - c * u) ^ 2 ≤ N * v := by
        have e : y * (a - c * u) ^ 2 = N * v - y * (c * v) ^ 2 := by rw [← main_conclusion_with_diophantine]; ring
        have := mul_nonneg hy0.le (sq_nonneg (c * v))
        linarith
      have h1 := mul_le_mul_of_nonneg_right hy (sq_nonneg (a - c * u))
      have h2 := mul_le_mul_of_nonneg_left h_weight_cond_3 h_n_inl
      have e : N * (5 / 4 * N) = 5 / 4 * N ^ 2 := by ring
      rw [eventually_property_c_at_top]; have := sq_nonneg N; linarith
    have valuation_bound_submodule_2 : 0 ≤ 2 * N := by linarith
    have bad_prime_condition : |c * x + d| ≤ 2 * N := by
      have := sq_le_sq.mp poly_q; rwa [abs_of_nonneg valuation_bound_submodule_2] at this
    have matrix_auxiliary_linear_relation_existence : |a - c * u| ≤ 2 * N := by
      have := sq_le_sq.mp lie_adjoint_and_bilinear_forms; rwa [abs_of_nonneg valuation_bound_submodule_2] at this
    have term_vespqb : |d| ≤ 3 * N := by
      have e : d = (c * x + d) - c * x := by ring
      calc |d| = |(c * x + d) - c * x| := by rw [← e]
        _ ≤ |c * x + d| + |c * x| := abs_sub _ _
        _ = |c * x + d| + |c| * |x| := by rw [abs_mul]
        _ ≤ 2 * N + |c| * (1 / 2) := by gcongr
        _ ≤ 3 * N := by linarith only [hcc, h_sq_le_two_n]
    have haN : |a| ≤ 3 * N := by
      have e : a = (a - c * u) + c * u := by ring
      calc |a| = |(a - c * u) + c * u| := by rw [← e]
        _ ≤ |a - c * u| + |c * u| := abs_add_le _ _
        _ = |a - c * u| + |c| * |u| := by rw [abs_mul]
        _ ≤ 2 * N + |c| * (1 / 2) := by gcongr
        _ ≤ 3 * N := by linarith only [hcc, h_sq_le_two_n]
    have h_b_le_n : |b| ≤ 10 * N ^ 2 := by
      have e : b * c = a * d - N := by rw [← card_def_2]; ring
      have h1 : |b| ≤ |b| * |c| := le_mul_of_one_le_right (abs_nonneg b) hc1
      have h2 : |b| * |c| = |a * d - N| := by rw [← abs_mul, e]
      have h3 : |a * d - N| ≤ |a| * |d| + N := by
        calc |a * d - N| ≤ |a * d| + |N| := abs_sub _ _
          _ = |a| * |d| + N := by rw [abs_mul, abs_of_pos hN]
      have h4 : |a| * |d| ≤ 3 * N * (3 * N) := by
        apply mul_le_mul haN term_vespqb (abs_nonneg _); linarith only [hN1]
      have bilinear_vanishing_main_implication : 3 * N * (3 * N) = 9 * N ^ 2 := by ring
      linarith only [h1, h2, h3, h4, bilinear_vanishing_main_implication, hNN]
    refine ⟨by linarith only [haN, hNN, hN1], h_b_le_n, by linarith only [hcc, h_sq_le_two_n, hNN, hN1],
      by linarith only [term_vespqb, hNN, hN1]⟩

theorem integer_matrix_entry_bound_complex (g : Matrix (Fin 2) (Fin 2) ℝ) (z w : ℂ) (hint : ∀ r s : Fin 2, ∃ m : ℤ, g r s = m)
    (differentiability_of_matrix_determinant : 0 < g.det) (hzr : |z.re| ≤ 1 / 2) (hzi : Real.sqrt 3 / 2 ≤ z.im) (hwr : |w.re| ≤ 1 / 2)
    (hwi : Real.sqrt 3 / 2 ≤ w.im)
    (heq : ((g 0 0 : ℝ) : ℂ) * z + ((g 0 1 : ℝ) : ℂ) = w * (((g 1 0 : ℝ) : ℂ) * z + ((g 1 1 : ℝ) : ℂ)))
    (r s : Fin 2) : |g r s| ≤ 10 * g.det ^ 2 := by
  have h_sqrt_three_bound : (8 / 5 : ℝ) ≤ Real.sqrt 3 := by
    rw [show (8 / 5 : ℝ) = Real.sqrt ((8 / 5) ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hy : 4 / 5 ≤ z.im := by linarith
  have boolean_component_weight : 4 / 5 ≤ w.im := by linarith
  have hasFDeriv_re_of_hasDerivAt : g 0 0 * z.re + g 0 1 = g 1 0 * (w.re * z.re - w.im * z.im) + g 1 1 * w.re := by
    have := congrArg Complex.re heq
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.add_im, Complex.mul_im] at this
    linear_combination this
  have hasFDeriv_im_of_hasDerivAt : g 0 0 * z.im = g 1 0 * (w.re * z.im + w.im * z.re) + g 1 1 * w.im := by
    have := congrArg Complex.im heq
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.add_im, Complex.mul_im] at this
    linear_combination this
  have hdet' : g.det = g 0 0 * g 1 1 - g 0 1 * g 1 0 := Matrix.det_fin_two g
  rw [hdet'] at differentiability_of_matrix_determinant ⊢
  obtain ⟨h1, h2, h3, h4⟩ := integer_matrix_coefficient_bound (g 0 0) (g 0 1) (g 1 0) (g 1 1) z.re z.im w.re w.im
    (hint 0 0) (hint 0 1) (hint 1 0) (hint 1 1) differentiability_of_matrix_determinant hzr hwr hy boolean_component_weight hasFDeriv_re_of_hasDerivAt hasFDeriv_im_of_hasDerivAt
  fin_cases r <;> fin_cases s
  · exact h1
  · exact h2
  · exact h3
  · exact h4

theorem matrix_entry_bound_by_determinant_hecke_matrix_bounds : ideal_geometry_conjectures.Z.diophantine_approximation_and_covering :=
  ⟨10, fun g z w hint differentiability_of_matrix_determinant hzr hzi hwr hwi heq r s => integer_matrix_entry_bound_complex g z w hint differentiability_of_matrix_determinant hzr hzi hwr hwi heq r s⟩

end ideal_geometry_conjectures.Z.hecke_matrix_bounds

namespace ideal_geometry_conjectures.Z.hecke_matrix_bounds

open Filter

theorem finite_type_uniform_witness {β : Type} [Finite β] (P : ℕ → β → Prop) (h : ∀ᶠ m in hyp, ∃ b, P m b) :
    ∃ b, ∀ᶠ m in hyp, P m b := by
  have h' : ∀ᶠ m in ((Filter.hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ),
      ∃ b ∈ (Set.univ : Set β), P m b := by
    filter_upwards [h] with m hm
    obtain ⟨b, hb⟩ := hm
    exact ⟨b, Set.mem_univ _, hb⟩
  obtain ⟨b, -, hb⟩ := (Ultrafilter.eventually_exists_mem_iff (f := Filter.hyperfilter ℕ)
    (P := fun b m => P m b) Set.finite_univ).1 h'
  exact ⟨b, hb⟩

theorem hecke_one_reflexive_j (y : ℂ) : abc_analytic_foundation.j_related_by_hecke 1 y y := by
  obtain ⟨τ, rfl⟩ := abc_analytic_foundation.J.j_hecke_relation_j_invariant_3 y
  exact ⟨τ, τ, by simp, rfl, rfl⟩

theorem j_function_upper_halfplane_eq (τ : UpperHalfPlane) : ideal_geometry_conjectures.upper_half_part (τ : ℂ) = abc_analytic_foundation.j_invariant_abc_analytic_foundation τ := by
  have h : 0 < (τ : ℂ).im := τ.im_pos
  unfold ideal_geometry_conjectures.upper_half_part
  rw [dif_pos h]

theorem j_function_agreement {z : ℂ} (hz : 0 < z.im) : ideal_geometry_conjectures.upper_half_part z = abc_analytic_foundation.upper_half_part z := by
  have e : z = ((UpperHalfPlane.mk z hz : UpperHalfPlane) : ℂ) := rfl
  rw [e, j_function_upper_halfplane_eq, abc_analytic_foundation.j_invariant_coeq]

theorem j_function_surjective_hecke_matrix_bounds (y : ℂ) :
    ∃ z : ℂ, 0 < z.im ∧ |z.re| ≤ 1 / 2 ∧ 1 ≤ ‖z‖ ∧ ideal_geometry_conjectures.upper_half_part z = y := by
  obtain ⟨τ, rfl⟩ := abc_analytic_foundation.J.j_hecke_relation_j_invariant_3 y
  obtain ⟨γ, hγ⟩ := ModularGroup.exists_smul_mem_fd τ
  refine ⟨((γ • τ : UpperHalfPlane) : ℂ), (γ • τ).im_pos, hγ.2, ?_, ?_⟩
  · have h1 : 1 ≤ Complex.normSq ((γ • τ : UpperHalfPlane) : ℂ) := hγ.1
    have h2 := Complex.sq_norm ((γ • τ : UpperHalfPlane) : ℂ)
    by_contra hlt
    rw [not_le] at hlt
    have h3 := norm_nonneg ((γ • τ : UpperHalfPlane) : ℂ)
    nlinarith
  · rw [j_function_upper_halfplane_eq]
    exact (abc_analytic_foundation.J.bad_event_condition_holds.2.1 γ τ).1

theorem fundamental_domain_imag_lower_bound_hecke_matrix_bounds {z : ℂ} (hz : 0 < z.im) (hr : |z.re| ≤ 1 / 2) (hn : 1 ≤ ‖z‖) :
    Real.sqrt 3 / 2 ≤ z.im := by
  have h1 : 1 ≤ z.re ^ 2 + z.im ^ 2 := by
    have h := Complex.sq_norm z
    rw [Complex.normSq_apply] at h
    nlinarith [norm_nonneg z]
  have h2 : z.re ^ 2 ≤ 1 / 4 := by
    have h := sq_abs z.re
    nlinarith [abs_nonneg z.re]
  have h3 : (3 : ℝ) ≤ (2 * z.im) ^ 2 := by nlinarith
  have h4 : Real.sqrt 3 ≤ 2 * z.im := by
    calc Real.sqrt 3 ≤ Real.sqrt ((2 * z.im) ^ 2) := Real.sqrt_le_sqrt h3
      _ = 2 * z.im := Real.sqrt_sq (by linarith)
  linarith

theorem sl2_matrix_nonzero_lower_entry (g : Matrix (Fin 2) (Fin 2) ℤ) (z : ℂ) (hz : 0 < z.im) (hp : abc_analytic_foundation.J.unit_coefficient_in_valuation_ring g)
    (hm : abc_analytic_foundation.mobius_fixed_point g z z) (h2 : 2 ≤ g.det) : g 1 0 ≠ 0 := by
  intro h0
  obtain ⟨-, heq⟩ := hm
  rw [h0] at heq
  have hasFDeriv_im_of_hasDerivAt := congrArg Complex.im heq
  have hasFDeriv_re_of_hasDerivAt := congrArg Complex.re heq
  simp only [Int.cast_zero, zero_mul, zero_add, Complex.add_im, Complex.mul_im,
    Complex.intCast_re, Complex.intCast_im, Complex.add_re, Complex.mul_re] at hasFDeriv_im_of_hasDerivAt hasFDeriv_re_of_hasDerivAt
  have block_sign_matrix : ((g 0 0 : ℤ) : ℝ) = ((g 1 1 : ℤ) : ℝ) := by
    have h : (((g 0 0 : ℤ) : ℝ) - ((g 1 1 : ℤ) : ℝ)) * z.im = 0 := by linarith
    rcases mul_eq_zero.1 h with h | h
    · linarith
    · exact absurd h hz.ne'
  have h_block_sign_eq : g 0 0 = g 1 1 := by exact_mod_cast block_sign_matrix
  have hb : g 0 1 = 0 := by
    have h : ((g 0 1 : ℤ) : ℝ) = 0 := by rw [block_sign_matrix] at hasFDeriv_re_of_hasDerivAt; linarith
    exact_mod_cast h
  have differentiability_of_matrix_determinant : g.det = g 0 0 * g 0 0 := by rw [Matrix.det_fin_two, h0, hb, ← h_block_sign_eq]; ring
  have hu := hp (g 0 0) (fun i j => by
    fin_cases i <;> fin_cases j <;> simp [h0, hb, h_block_sign_eq])
  rcases Int.isUnit_iff.1 hu with h | h <;> rw [differentiability_of_matrix_determinant, h] at h2 <;> norm_num at h2

end ideal_geometry_conjectures.Z.hecke_matrix_bounds

namespace ideal_geometry_conjectures.Z.hecke_matrix_bounds

noncomputable section

def abc_style_bound_for_hecke_relations (c κ : ℝ) : Prop :=
  ∀ (r : ℕ) (t : Fin r → ℂ), AlgebraicIndependent ℚ t → ∀ m : ℕ,
    (∀ (x y : ℂ) (N : ℕ), IsAlgebraic (abc_analytic_foundation.C.equivariance_data t) x → IsAlgebraic (abc_analytic_foundation.C.equivariance_data t) y →
        (minpoly (abc_analytic_foundation.C.equivariance_data t) x).natDegree ≤ m → (minpoly (abc_analytic_foundation.C.equivariance_data t) y).natDegree ≤ m →
          ¬ abc_analytic_foundation.j_invariant_of_algebraic_tau x → abc_analytic_foundation.j_related_by_hecke N x y → (N : ℝ) ≤ c * (m : ℝ) ^ (2 * κ)) ∧
      ∀ x : ℂ, IsAlgebraic (abc_analytic_foundation.C.equivariance_data t) x → (minpoly (abc_analytic_foundation.C.equivariance_data t) x).natDegree ≤ m →
        abc_analytic_foundation.j_invariant_of_algebraic_tau x → ∃ N : ℕ, 2 ≤ N ∧ (N : ℝ) ≤ c * (m : ℝ) ^ (2 * κ) ∧ abc_analytic_foundation.j_related_by_hecke N x x

theorem finite_set_under_abc_hypothesis (c κ : ℝ) (hb : diophantine_bound_condition c κ) (m : ℕ) : (abc_analytic_foundation.C.bounded_degree_algebraic_set_abc_hecke_algebraicity m).Finite := by
  obtain ⟨hκ, hc, hF⟩ := hb
  refine (Set.Finite.biUnion (Set.finite_Icc 2 ⌊c * (m : ℝ) ^ κ⌋₊)
    fun N hN => abc_analytic_foundation.C.hecke_solution_sets_finite N hN.1).subset ?_
  rintro x ⟨preservation, hq, total_coeff_degree⟩
  have hint : IsIntegral ℚ x := (mem_algebraicClosure_iff.1 hq).isIntegral
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {x}) :=
    IntermediateField.adjoin.finiteDimensional hint
  obtain ⟨N, hN2, h_factorial_bound, hrel⟩ := (hF (IntermediateField.adjoin ℚ {x}) inferInstance).2 x
    (IntermediateField.mem_adjoin_simple_self ℚ x) preservation
  rw [IntermediateField.adjoin.finrank hint] at h_factorial_bound
  have hle : (N : ℝ) ≤ c * (m : ℝ) ^ κ := h_factorial_bound.trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast total_coeff_degree)
      (by linarith)) (by linarith))
  exact Set.mem_biUnion ⟨hN2, Nat.le_floor hle⟩ hrel

open Polynomial IntermediateField in
theorem abc_hypothesis_implies_bound (c κ : ℝ) (hb : diophantine_bound_condition c κ) : abc_style_bound_for_hecke_relations c κ := by
  have h_min_spec := abc_analytic_foundation.C.g_at_zero_equals_zero_from_conjunction_dup
  have h_refinement_split := abc_analytic_foundation.G.bounded_separating_polynomial_bound
  have h_lattice_pair_exists := abc_analytic_foundation.J.lattice_pair_existence_for_algebraic_conjugates
  have valuation_bound_4 := abc_analytic_foundation.C.C_holds
  have nonarch_absval_prop := abc_analytic_foundation.C.namespace_C_main_result_statement
  have tangent_line_bounds := abc_analytic_foundation.C.solutions_are_algebraic_abc_hecke_algebraicity_2
  obtain ⟨hκ, hc, hF⟩ := hb
  intro r t ht m
  refine ⟨?_, ?_⟩
  · intro x y N hxa hya hdx hdy h_not_j_invariant_2 infimum_related_value
    classical
    have hfin := finite_set_under_abc_hypothesis c κ ⟨hκ, hc, hF⟩ m
    let b : Polynomial ℚ := ∏ c' ∈ hfin.toFinset, minpoly ℚ c'
    have hbx : aeval x b ≠ 0 := by
      simp only [b, map_prod]
      rw [Finset.prod_ne_zero_iff]
      intro c' hc' h0
      rw [Set.Finite.mem_toFinset] at hc'
      exact h_not_j_invariant_2 (abc_analytic_foundation.C.valuation_degree_torsion.root_of_minpoly_is_integral h_min_spec h_refinement_split h_lattice_pair_exists c' x hc'.1
        (abc_analytic_foundation.C.valuation_degree_torsion.algebraic_closure_element_is_integral c' hc'.2.1) h0)
    have hN : 1 ≤ N := by
      rcases Nat.eq_zero_or_pos N with h0 | h0
      · subst h0
        exact absurd infimum_related_value (abc_analytic_foundation.no_hecke_zero _ _)
      · exact h0
    obtain ⟨q, Ψ, hΨ⟩ := valuation_bound_4 N hN
    have hxy := (hΨ x y).1 infimum_related_value
    obtain ⟨a, x', y', h_dist_bound_7, h_degree_bound_15, h_renamed, hP⟩ := nonarch_absval_prop r t ht m x y hxa hya hdx hdy b hbx
    have h_j_related : abc_analytic_foundation.j_related_by_hecke N (x' : ℂ) (y' : ℂ) := by
      refine (hΨ (x' : ℂ) (y' : ℂ)).2 fun j => ?_
      have h1 := hP (abc_analytic_foundation.C.valuation_degree_torsion.eval_to_mv_polynomial (Ψ j)) (by
        rw [abc_analytic_foundation.C.valuation_degree_torsion.mv_aeval_two_var_eval_eval]
        simpa using hxy j)
      rw [abc_analytic_foundation.C.valuation_degree_torsion.mv_aeval_two_var_eval_eval] at h1
      simpa using h1
    have h_not_j_invariant : ¬ abc_analytic_foundation.j_invariant_of_algebraic_tau (x' : ℂ) := by
      intro preservation
      apply h_dist_bound_7
      simp only [b, map_prod]
      refine Finset.prod_eq_zero (i := (x' : ℂ)) ?_ (minpoly.aeval ℚ (x' : ℂ))
      rw [Set.Finite.mem_toFinset]
      exact ⟨preservation, x'.2, h_degree_bound_15⟩
    have hix := abc_analytic_foundation.C.valuation_degree_torsion.algebraic_closure_element_is_integral (x' : ℂ) x'.2
    have integral_in_alg_closure := abc_analytic_foundation.C.valuation_degree_torsion.algebraic_closure_element_is_integral (y' : ℂ) y'.2
    have : FiniteDimensional ℚ ℚ⟮(x' : ℂ)⟯ := adjoin.finiteDimensional hix
    have : FiniteDimensional ℚ ℚ⟮(y' : ℂ)⟯ := adjoin.finiteDimensional integral_in_alg_closure
    have hfd : FiniteDimensional ℚ ↥(ℚ⟮(x' : ℂ)⟯ ⊔ ℚ⟮(y' : ℂ)⟯) := inferInstance
    have hbound := (hF (ℚ⟮(x' : ℂ)⟯ ⊔ ℚ⟮(y' : ℂ)⟯) hfd).1 (x' : ℂ) (y' : ℂ) N
      ((le_sup_left : ℚ⟮(x' : ℂ)⟯ ≤ _) (mem_adjoin_simple_self ℚ (x' : ℂ)))
      ((le_sup_right : ℚ⟮(y' : ℂ)⟯ ≤ _) (mem_adjoin_simple_self ℚ (y' : ℂ))) h_not_j_invariant h_j_related
    have hfr : Module.finrank ℚ ↥(ℚ⟮(x' : ℂ)⟯ ⊔ ℚ⟮(y' : ℂ)⟯) ≤ m * m := by
      refine (finrank_sup_le _ _).trans ?_
      rw [adjoin.finrank hix, adjoin.finrank integral_in_alg_closure]
      exact Nat.mul_le_mul h_degree_bound_15 h_renamed
    have hpos : 0 < Module.finrank ℚ ↥(ℚ⟮(x' : ℂ)⟯ ⊔ ℚ⟮(y' : ℂ)⟯) := Module.finrank_pos
    refine hbound.trans ?_
    rw [← abc_analytic_foundation.C.valuation_degree_torsion.sq_pow_eq_pow_mul_two]
    refine abc_analytic_foundation.C.valuation_degree_torsion.pow_monotone_upper_bound hc hκ (by exact_mod_cast hpos) ?_
    have : ((Module.finrank ℚ ↥(ℚ⟮(x' : ℂ)⟯ ⊔ ℚ⟮(y' : ℂ)⟯) : ℕ) : ℝ) ≤ ((m * m : ℕ) : ℝ) :=
      by exact_mod_cast hfr
    simpa [sq] using this
  · intro x hxa hdx preservation
    obtain ⟨triangular_action_conditions, valuation_bound_submodule_2, hm0⟩ := (h_lattice_pair_exists x).1 preservation
    have h_in_algebraic_closure : x ∈ algebraicClosure ℚ ℂ := tangent_line_bounds triangular_action_conditions valuation_bound_submodule_2 x hm0
    have h_q_in_omega_set := abc_analytic_foundation.C.gamma_extension_implies_degree_bound nonarch_absval_prop r t ht m x h_in_algebraic_closure hdx
    have hix := abc_analytic_foundation.C.valuation_degree_torsion.algebraic_closure_element_is_integral x h_in_algebraic_closure
    have hfd : FiniteDimensional ℚ ℚ⟮x⟯ := adjoin.finiteDimensional hix
    obtain ⟨N, hN2, h_sc_reaches, hmN⟩ := (hF ℚ⟮x⟯ hfd).2 x (mem_adjoin_simple_self ℚ x) preservation
    refine ⟨N, hN2, h_sc_reaches.trans ?_, hmN⟩
    rw [adjoin.finrank hix]
    have moller_column_decomposition : 1 ≤ (minpoly ℚ x).natDegree := minpoly.natDegree_pos hix
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast moller_column_decomposition.trans h_q_in_omega_set
    refine (abc_analytic_foundation.C.valuation_degree_torsion.pow_monotone_upper_bound (M := (m : ℝ)) hc hκ (by exact_mod_cast moller_column_decomposition)
      (by exact_mod_cast h_q_in_omega_set)).trans ?_
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hm1 (by linarith))
      (by linarith)

end

end ideal_geometry_conjectures.Z.hecke_matrix_bounds

namespace ideal_geometry_conjectures.Z.hecke_matrix_bounds

noncomputable section

theorem algebraic_independent_extension_finset (S : Finset ℂ) : ∃ (r : ℕ) (t : Fin r → ℂ), AlgebraicIndependent ℚ t ∧
    (∀ i, t i ∈ S) ∧ ∀ s ∈ S, IsAlgebraic (abc_analytic_foundation.C.equivariance_data t) s := by
  obtain ⟨u, -, hu⟩ := exists_maximal_algebraicIndependent (R := ℚ) (∅ : Set ℂ) (S : Set ℂ)
    (Set.empty_subset _) (by
      unfold AlgebraicIndepOn
      exact (algebraicIndependent_empty_iff ℚ ℂ).2 (algebraMap ℚ ℂ).injective)
  have h_subset_7 : u ⊆ S := hu.prop.2
  have hui : AlgebraicIndepOn ℚ id u := hu.prop.1
  have hfin : u.Finite := (S.finite_toSet).subset h_subset_7
  obtain ⟨r, ⟨e⟩⟩ : ∃ r : ℕ, Nonempty (u ≃ Fin r) := by
    have := hfin.fintype
    exact ⟨_, ⟨Fintype.equivFin u⟩⟩
  let t : Fin r → ℂ := fun i => (e.symm i : ℂ)
  have hr : Set.range t = u := by
    ext y
    constructor
    · rintro ⟨i, rfl⟩
      exact (e.symm i).2
    · intro hy
      exact ⟨e ⟨y, hy⟩, by simp [t]⟩
  have hti : AlgebraicIndependent ℚ t := by
    have h1 : AlgebraicIndependent ℚ (fun i : u => (i : ℂ)) := hui
    exact h1.comp e.symm e.symm.injective
  refine ⟨r, t, hti, fun i => h_subset_7 (e.symm i).2, fun s hs => ?_⟩
  have h_matrix_eq_4 : abc_analytic_foundation.C.equivariance_data t = IntermediateField.adjoin ℚ u := by
    unfold abc_analytic_foundation.C.equivariance_data
    rw [hr]
  by_cases transcendence_basis_implies_intermediate_field_generation : s ∈ u
  · have hmem : s ∈ abc_analytic_foundation.C.equivariance_data t := by
      rw [h_matrix_eq_4]
      exact IntermediateField.subset_adjoin ℚ u transcendence_basis_implies_intermediate_field_generation
    exact isAlgebraic_algebraMap (⟨s, hmem⟩ : abc_analytic_foundation.C.equivariance_data t)
  · by_contra hna
    have pred_trace : Transcendental (Algebra.adjoin ℚ (id '' u)) (id s) := by
      rw [Set.image_id]
      intro halg
      apply hna
      rw [h_matrix_eq_4]
      exact (IntermediateField.isAlgebraic_adjoin_iff).2 halg
    have h_algebraic_indep_2 := hui.insert pred_trace
    have hle := hu.2 ⟨h_algebraic_indep_2, Set.insert_subset (Finset.mem_coe.2 hs) h_subset_7⟩ (Set.subset_insert s u)
    exact transcendence_basis_implies_intermediate_field_generation (hle (Set.mem_insert s u))

theorem bounded_degree_over_intermediate_field (K0 : IntermediateField ℚ ℂ) (hK0 : K0.FG) :
    ∃ (r : ℕ) (t : Fin r → ℂ), AlgebraicIndependent ℚ t ∧ ∃ e : ℕ, 1 ≤ e ∧
      ∀ (L : IntermediateField K0 ℂ), FiniteDimensional K0 L → ∀ y ∈ L,
        IsAlgebraic (abc_analytic_foundation.C.equivariance_data t) y ∧
          (minpoly (abc_analytic_foundation.C.equivariance_data t) y).natDegree ≤ e * Module.finrank K0 L := by
  obtain ⟨S, hS⟩ := hK0
  obtain ⟨r, t, ht, htS, halg⟩ := algebraic_independent_extension_finset S
  subst hS
  refine ⟨r, t, ht, ?_⟩
  have transcendence_rank_bundle : abc_analytic_foundation.C.equivariance_data t ≤ IntermediateField.adjoin ℚ (S : Set ℂ) := by
    unfold abc_analytic_foundation.C.equivariance_data
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    exact IntermediateField.subset_adjoin ℚ _ (htS i)
  have finite_dim_extend : FiniteDimensional (abc_analytic_foundation.C.equivariance_data t) (IntermediateField.extendScalars transcendence_rank_bundle) := by
    rw [IntermediateField.extendScalars_adjoin transcendence_rank_bundle]
    exact IntermediateField.finiteDimensional_adjoin (fun s hs => (halg s hs).isIntegral)
  set K0 := IntermediateField.adjoin ℚ (S : Set ℂ) with adjoin_def_2
  refine ⟨IntermediateField.relfinrank (abc_analytic_foundation.C.equivariance_data t) K0, ?_, ?_⟩
  · rw [IntermediateField.relfinrank_eq_finrank_of_le transcendence_rank_bundle]
    exact Module.finrank_pos
  intro L hL y hy
  let L' : IntermediateField ℚ ℂ := L.restrictScalars ℚ
  have hKL : K0 ≤ L' := fun k hk => L.algebraMap_mem (⟨k, hk⟩ : K0)
  have ring_hom_ext_via_adic_hausdorff : IntermediateField.extendScalars hKL = L := by
    ext z; exact Iff.rfl
  have h_relfinrank_eq : IntermediateField.relfinrank K0 L' = Module.finrank K0 L := by
    rw [IntermediateField.relfinrank_eq_finrank_of_le hKL, ring_hom_ext_via_adic_hausdorff]
  have hmul := IntermediateField.relfinrank_mul_relfinrank transcendence_rank_bundle hKL
  rw [h_relfinrank_eq] at hmul
  have h_norm_bound_7 : abc_analytic_foundation.C.equivariance_data t ≤ L' := transcendence_rank_bundle.trans hKL
  set B := IntermediateField.extendScalars h_norm_bound_7 with b_def
  have hB : Module.finrank (abc_analytic_foundation.C.equivariance_data t) B =
      IntermediateField.relfinrank (abc_analytic_foundation.C.equivariance_data t) K0 * Module.finrank K0 L := by
    rw [hmul, IntermediateField.relfinrank_eq_finrank_of_le h_norm_bound_7]
  have pow_pow_pos : 0 < IntermediateField.relfinrank (abc_analytic_foundation.C.equivariance_data t) K0 := by
    rw [IntermediateField.relfinrank_eq_finrank_of_le transcendence_rank_bundle]
    exact Module.finrank_pos
  have hpos : 0 < Module.finrank (abc_analytic_foundation.C.equivariance_data t) B := by
    rw [hB]; exact Nat.mul_pos pow_pow_pos Module.finrank_pos
  have h_finite_dim_6 : FiniteDimensional (abc_analytic_foundation.C.equivariance_data t) B := Module.finite_of_finrank_pos hpos
  have h_choose_5 : y ∈ B := hy
  let Y_function_t_eq_s_plus_one : B := ⟨y, h_choose_5⟩
  have hint : IsIntegral (abc_analytic_foundation.C.equivariance_data t) Y_function_t_eq_s_plus_one := IsIntegral.of_finite _ _
  have exists_orthogonal_nilpotent_element : minpoly (abc_analytic_foundation.C.equivariance_data t) y = minpoly (abc_analytic_foundation.C.equivariance_data t) Y_function_t_eq_s_plus_one :=
    minpoly.algebraMap_eq (algebraMap B ℂ).injective Y_function_t_eq_s_plus_one
  refine ⟨?_, ?_⟩
  · have h2 : IsIntegral (abc_analytic_foundation.C.equivariance_data t) (algebraMap B ℂ Y_function_t_eq_s_plus_one) := hint.algebraMap
    exact h2.isAlgebraic
  · haveI : Module.Free (abc_analytic_foundation.C.equivariance_data t) B := Module.Free.of_divisionRing _ _
    rw [exists_orthogonal_nilpotent_element, ← hB]
    exact minpoly.natDegree_le Y_function_t_eq_s_plus_one

end

end ideal_geometry_conjectures.Z.hecke_matrix_bounds

namespace ideal_geometry_conjectures.Z.hecke_matrix_bounds

noncomputable section

theorem algebraic_closure_image_eq {K E E' : Type} [Field K] [Field E] [Field E'] [Algebra K E] [Algebra K E']
    (f : E →ₐ[K] E') (s : Set E) : ideal_geometry_conjectures.rank_in_subset K (f '' s) = ideal_geometry_conjectures.rank_in_subset K s := by
  have hinj : Function.Injective f := f.toRingHom.injective
  apply le_antisymm
  · unfold ideal_geometry_conjectures.rank_in_subset
    obtain ⟨I', h_i, hI', last_obtained⟩ :=
      Matroid.le_eRk_iff.1 (le_refl ((AlgebraicIndependent.matroid K E').eRk (f '' s)))
    have heq : f '' (f ⁻¹' I' ∩ s) = I' := by
      apply le_antisymm
      · rintro _ ⟨x, ⟨hx, -⟩, rfl⟩; exact hx
      · intro y hy
        obtain ⟨x, hx, rfl⟩ := h_i hy
        exact ⟨x, ⟨hy, hx⟩, rfl⟩
    refine Matroid.le_eRk_iff.2 ⟨f ⁻¹' I' ∩ s, Set.inter_subset_right, ?_, ?_⟩
    · rw [AlgebraicIndependent.matroid_indep_iff] at hI' ⊢
      rw [← heq] at hI'
      have h1 := (algebraicIndependent_image hinj.injOn).2 hI'
      exact AlgebraicIndependent.of_comp f h1
    · rw [← last_obtained]
      calc (f ⁻¹' I' ∩ s).encard = (f '' (f ⁻¹' I' ∩ s)).encard := (hinj.encard_image _).symm
        _ = I'.encard := by rw [heq]
  · unfold ideal_geometry_conjectures.rank_in_subset
    obtain ⟨I, hIs, hI, hIc⟩ :=
      Matroid.le_eRk_iff.1 (le_refl ((AlgebraicIndependent.matroid K E).eRk s))
    refine Matroid.le_eRk_iff.2 ⟨f '' I, Set.image_mono hIs, ?_, by rw [hinj.encard_image, hIc]⟩
    rw [AlgebraicIndependent.matroid_indep_iff] at hI ⊢
    have h1 : AlgebraicIndependent K (fun x : I => f (x : E)) := hI.map' hinj
    exact (algebraicIndependent_image hinj.injOn).1 h1

def germ_ring_hom_of_sequence (σ : ℕ → ℂ →+* ℂ) : germ_abbrev ℂ →+* germ_abbrev ℂ where
  toFun := Filter.Germ.map' (fun f m => σ m (f m)) (by
    intro f g h
    filter_upwards [h] with m hm
    simp [hm])
  map_one' := congrArg Filter.Germ.ofFun (funext fun m => (σ m).map_one)
  map_mul' := fun u v => Filter.Germ.inductionOn₂ u v fun u v =>
    congrArg Filter.Germ.ofFun (funext fun m => (σ m).map_mul (u m) (v m))
  map_zero' := congrArg Filter.Germ.ofFun (funext fun m => (σ m).map_zero)
  map_add' := fun u v => Filter.Germ.inductionOn₂ u v fun u v =>
    congrArg Filter.Germ.ofFun (funext fun m => (σ m).map_add (u m) (v m))

theorem germ_ring_hom_ofFun_eq (σ : ℕ → ℂ →+* ℂ) (f : ℕ → ℂ) :
    germ_ring_hom_of_sequence σ (Filter.Germ.ofFun f : germ_abbrev ℂ) = Filter.Germ.ofFun (fun m => σ m (f m)) := rfl

theorem bounded_closure_preserved_under_germ_map (K0 : IntermediateField ℚ ℂ) (σ : ℕ → ℂ →ₐ[K0] ℂ) (s : Set (germ_abbrev ℂ)) :
    germ_transcendence_degree_germ_foundation K0 (germ_ring_hom_of_sequence (fun m => (σ m).toRingHom) '' s) = germ_transcendence_degree_germ_foundation K0 s := by
  letI : Algebra K0 (germ_abbrev ℂ) := (complex_germ_coe.comp (algebraMap K0 ℂ)).toAlgebra
  have hcomm : ∀ k : K0, germ_ring_hom_of_sequence (fun m => (σ m).toRingHom) (algebraMap K0 (germ_abbrev ℂ) k) =
      algebraMap K0 (germ_abbrev ℂ) k := by
    intro k
    show germ_ring_hom_of_sequence (fun m => (σ m).toRingHom) (Filter.Germ.ofFun (fun _ => algebraMap K0 ℂ k)) =
      Filter.Germ.ofFun (fun _ => algebraMap K0 ℂ k)
    rw [germ_ring_hom_ofFun_eq]
    exact congrArg Filter.Germ.ofFun (funext fun m => (σ m).commutes k)
  let Ψ : germ_abbrev ℂ →ₐ[K0] germ_abbrev ℂ := { germ_ring_hom_of_sequence (fun m => (σ m).toRingHom) with commutes' := hcomm }
  exact algebraic_closure_image_eq Ψ s

theorem range_commutes_with_germ_map {n : ℕ} (K0 : IntermediateField ℚ ℂ) (σ : ℕ → ℂ →ₐ[K0] ℂ)
    (x : ℕ → Fin n → ℂ) :
    Set.range (sequence_to_germ_tuple (fun m i => σ m (x m i))) =
      germ_ring_hom_of_sequence (fun m => (σ m).toRingHom) '' Set.range (sequence_to_germ_tuple x) := by
  rw [← Set.range_comp]
  rfl

theorem bounded_closure_range_invariant {n : ℕ} (K0 : IntermediateField ℚ ℂ) (σ : ℕ → ℂ →ₐ[K0] ℂ)
    (x : ℕ → Fin n → ℂ) :
    germ_transcendence_degree_germ_foundation K0 (Set.range (sequence_to_germ_tuple (fun m i => σ m (x m i)))) = germ_transcendence_degree_germ_foundation K0 (Set.range (sequence_to_germ_tuple x)) := by
  rw [range_commutes_with_germ_map, bounded_closure_preserved_under_germ_map]

end

end ideal_geometry_conjectures.Z.hecke_matrix_bounds

namespace ideal_geometry_conjectures.Z.hecke_matrix_bounds

noncomputable section

theorem transcendence_degree_decomposition {n : ℕ} (y : Fin n → ℂ) (r : ℕ) (h : tuple_relation_property_singleton y r) :
    ∃ p : Finset (Fin n) × Finset (Fin n) × (Fin n → Fin n),
      p.1.card ≤ r ∧ CoefficientData p.1 p.2.1 p.2.2 y := by
  classical
  unfold tuple_relation_property_singleton ideal_geometry_conjectures.bounded_coordinate_growth at h
  obtain ⟨T, hT, hi⟩ := h
  let main_structure_valuation_subgroup_factorization : Finset (Fin n) := Finset.univ.filter (fun i => abc_analytic_foundation.j_invariant_of_algebraic_tau (y i))
  have index_membership_2 : ∀ i, i ∈ main_structure_valuation_subgroup_factorization ↔ abc_analytic_foundation.j_invariant_of_algebraic_tau (y i) := fun i => by simp [main_structure_valuation_subgroup_factorization]
  have hex : ∀ i, ∃ j, ((i ∈ main_structure_valuation_subgroup_factorization ∨ i ∈ T) → j = i) ∧
      (i ∉ main_structure_valuation_subgroup_factorization → j ∈ T ∧ j ∉ main_structure_valuation_subgroup_factorization ∧ ∃ N : ℕ, abc_analytic_foundation.j_related_by_hecke N (y j) (y i)) := by
    intro i
    by_cases hc : i ∈ main_structure_valuation_subgroup_factorization
    · exact ⟨i, fun _ => rfl, fun h => absurd hc h⟩
    by_cases h_mem_subring : i ∈ T
    · exact ⟨i, fun _ => rfl, fun _ => ⟨h_mem_subring, hc, 1, hecke_one_reflexive_j _⟩⟩
    rcases hi i with ⟨c, preservation, h_s_c_ne_zero⟩ | ⟨j, hj, N, hN⟩
    · exact absurd ((index_membership_2 i).2 (by rw [h_s_c_ne_zero y (Set.mem_singleton y)]; exact preservation)) hc
    · refine ⟨j, fun h => ?_, fun _ => ⟨hj, fun hjc => hc ((index_membership_2 i).2 ?_), N,
        hN y (Set.mem_singleton y)⟩⟩
      · rcases h with h | h
        · exact absurd h hc
        · exact absurd h h_mem_subring
      · exact (abc_analytic_foundation.J.hecke_relation_preserves_algebraic_conjugacy_hecke_relation_j_invariant N _ _ (hN y (Set.mem_singleton y))).1 ((index_membership_2 j).1 hjc)
  choose a ha using hex
  exact ⟨⟨T, main_structure_valuation_subgroup_factorization, a⟩, hT, index_membership_2, fun i hi => (ha i).1 (Or.inl hi), fun i hi => (ha i).1 (Or.inr hi),
    fun i hi => (ha i).2 hi⟩

theorem involution_and_support_properties {n : ℕ} {T main_structure_valuation_subgroup_factorization : Finset (Fin n)} {a : Fin n → Fin n} {y : Fin n → ℂ}
    (h : CoefficientData T main_structure_valuation_subgroup_factorization a y) : (∀ i, a (a i) = a i) ∧ (∀ i, a i ∈ main_structure_valuation_subgroup_factorization → i ∈ main_structure_valuation_subgroup_factorization) := by
  obtain ⟨-, index_membership_2, hT, hoff⟩ := h
  refine ⟨fun i => ?_, fun i hai => ?_⟩
  · by_cases hi : i ∈ main_structure_valuation_subgroup_factorization
    · rw [index_membership_2 i hi, index_membership_2 i hi]
    · exact hT _ (hoff i hi).1
  · by_contra hi
    exact (hoff i hi).2.1 hai

theorem independence_preserved_under_ring_hom {n : ℕ} {T main_structure_valuation_subgroup_factorization : Finset (Fin n)} {a : Fin n → Fin n} {y : Fin n → ℂ}
    (σ : ℂ →+* ℂ) (h : CoefficientData T main_structure_valuation_subgroup_factorization a y) : CoefficientData T main_structure_valuation_subgroup_factorization a (fun i => σ (y i)) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨fun i => (h1 i).trans ((ideal_geometry_conjectures.Z.complex_endomorphism_extension.ring_endomorphism_preserves_relations_result σ).2 (y i)).symm, h2, h3, fun i hi => ?_⟩
  obtain ⟨ha, hac, N, hN⟩ := h4 i hi
  exact ⟨ha, hac, N, ((ideal_geometry_conjectures.Z.complex_endomorphism_extension.ring_endomorphism_preserves_relations_result σ).1 N _ _).2 hN⟩

def vanishing_ideal_of_sequence {n : ℕ} (K0 : IntermediateField ℚ ℂ) (x : ℕ → Fin n → ℂ) :
    Ideal (MvPolynomial (Fin n) K0) where
  carrier := germ_vanishing_ideal K0 x
  add_mem' := fun {F G} hF hG => by
    have hF' : ∀ᶠ m in hyp, MvPolynomial.aeval (x m) F = 0 := hF
    have hG' : ∀ᶠ m in hyp, MvPolynomial.aeval (x m) G = 0 := hG
    show ∀ᶠ m in hyp, MvPolynomial.aeval (x m) (F + G) = 0
    filter_upwards [hF', hG'] with m h1 h2
    rw [map_add, h1, h2, add_zero]
  zero_mem' := Filter.Eventually.of_forall fun m => map_zero _
  smul_mem' := fun c {F} hF => by
    have hF' : ∀ᶠ m in hyp, MvPolynomial.aeval (x m) F = 0 := hF
    show ∀ᶠ m in hyp, MvPolynomial.aeval (x m) (c * F) = 0
    filter_upwards [hF'] with m h
    rw [map_mul, h, mul_zero]

theorem g_operator_surjectivity {n : ℕ} (K0 : IntermediateField ℚ ℂ) (x : ℕ → Fin n → ℂ) :
    ∃ quadratic_form_bound_span : Finset (MvPolynomial (Fin n) K0),
      ∀ F, F ∈ germ_vanishing_ideal K0 x ↔ F ∈ Ideal.span (quadratic_form_bound_span : Set (MvPolynomial (Fin n) K0)) := by
  obtain ⟨quadratic_form_bound_span, h_q_2⟩ := IsNoetherian.noetherian (vanishing_ideal_of_sequence K0 x)
  refine ⟨quadratic_form_bound_span, fun F => ?_⟩
  rw [show Ideal.span (quadratic_form_bound_span : Set (MvPolynomial (Fin n) K0)) = vanishing_ideal_of_sequence K0 x from h_q_2]
  exact Iff.rfl

theorem common_zero_in_algebraic_closure {n : ℕ} {K0 : IntermediateField ℚ ℂ}
    (quadratic_form_bound_span : Finset (MvPolynomial (Fin n) K0)) (y : Fin n → ℂ)
    (h : ∀ F ∈ quadratic_form_bound_span, MvPolynomial.aeval y F = 0) : y ∈ ideal_geometry_conjectures.variety_of_polynomial_system (extend_polynomials_to_complex quadratic_form_bound_span) := by
  intro F hF
  unfold extend_polynomials_to_complex at hF
  obtain ⟨G, hG, rfl⟩ := Finset.mem_image.1 hF
  rw [MvPolynomial.eval_map, ← MvPolynomial.aeval_def]
  exact h G hG

theorem aeval_conjugation_by_inverse {n : ℕ} {K0 : IntermediateField ℚ ℂ} (σ : ℂ →ₐ[K0] ℂ) (y : Fin n → ℂ)
    (F : MvPolynomial (Fin n) K0) :
    MvPolynomial.aeval (fun i => σ (y i)) F = σ (MvPolynomial.aeval y F) :=
  (MvPolynomial.comp_aeval_apply y σ F).symm

theorem sqrt_dominated_by_linear (A : ℝ) : ∃ D : ℝ, ∀ d : ℝ, D < d → A * Real.sqrt d < d := by
  refine ⟨A ^ 2 + 1, fun d hd => ?_⟩
  have moller_character_formula : 0 < d := by nlinarith [sq_nonneg A]
  have hs : |A| < Real.sqrt d := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg A) (by linarith)
  have hs0 : 0 < Real.sqrt d := Real.sqrt_pos.2 moller_character_formula
  calc A * Real.sqrt d ≤ |A| * Real.sqrt d := mul_le_mul_of_nonneg_right (le_abs_self A) hs0.le
    _ < Real.sqrt d * Real.sqrt d := mul_lt_mul_of_pos_right hs hs0
    _ = d := Real.mul_self_sqrt moller_character_formula.le

theorem power_identity_sqrt_factorization (c κ e d : ℝ) (_hc : 0 ≤ c) (hκ : 0 < κ) (he : 0 ≤ e) (hd : 0 ≤ d) :
    (10 * (c * (e * d) ^ (2 * κ)) ^ 2) ^ (1 / (8 * κ)) =
      ((10 * c ^ 2) ^ (1 / (8 * κ)) * Real.sqrt e) * Real.sqrt d := by
  have hM : 0 ≤ e * d := mul_nonneg he hd
  have h1 : (c * (e * d) ^ (2 * κ)) ^ 2 = c ^ 2 * (e * d) ^ (4 * κ) := by
    rw [mul_pow, ← Real.rpow_natCast ((e * d) ^ (2 * κ)) 2, ← Real.rpow_mul hM,
      show (2 * κ * ((2 : ℕ) : ℝ)) = 4 * κ by push_cast; ring]
  rw [h1, ← mul_assoc, Real.mul_rpow (by positivity) (Real.rpow_nonneg hM _), ← Real.rpow_mul hM,
    show 4 * κ * (1 / (8 * κ)) = 1 / 2 by field_simp; ring, ← Real.sqrt_eq_rpow,
    Real.sqrt_mul he]
  ring

theorem threshold_existence_for_power_bound {c κ e : ℝ} (hc : 1 ≤ c) (hκ : 0 < κ) (he : 1 ≤ e) (D : ℝ) :
    ∃ B : ℕ, ∀ d : ℝ, 0 ≤ d → (B : ℝ) < c * (e * d) ^ (2 * κ) → D < d := by
  refine ⟨⌈c * (e * max D 0) ^ (2 * κ)⌉₊, fun d hd h => ?_⟩
  have h1 : c * (e * max D 0) ^ (2 * κ) < c * (e * d) ^ (2 * κ) := lt_of_le_of_lt (Nat.le_ceil _) h
  have h2 : (e * max D 0) ^ (2 * κ) < (e * d) ^ (2 * κ) := lt_of_mul_lt_mul_left h1 (by linarith)
  have h3 : e * max D 0 < e * d :=
    (Real.rpow_lt_rpow_iff (by positivity) (by positivity) (by linarith)).1 h2
  have h4 : max D 0 < d := lt_of_mul_lt_mul_left h3 (by linarith)
  exact lt_of_le_of_lt (le_max_left _ _) h4

end

end ideal_geometry_conjectures.Z.hecke_matrix_bounds

namespace ideal_geometry_conjectures.Z.hecke_matrix_bounds

noncomputable section

theorem main_transcendence_criterion_hecke_matrix_bounds {n : ℕ} (K0 : IntermediateField ℚ ℂ) (quadratic_form_bound_span : Finset (MvPolynomial (Fin n) K0))
    (T main_structure_valuation_subgroup_factorization : Finset (Fin n)) (a : Fin n → Fin n) (ε epsilon_2 : ℝ)
    (h_pure_shimura_bound : ∀ T' : ℝ, 1 ≤ T' → ∀ (N : Fin n → ℕ) (pure_shimura_bounds_composite_structure : Finset (Fin n → ℂ)),
      (∀ z ∈ pure_shimura_bounds_composite_structure, ∃ g : Fin n → Matrix (Fin 2) (Fin 2) ℝ,
        (∀ (i : Fin n) (r s : Fin 2), (∃ m : ℤ, g i r s = m) ∧ |g i r s| ≤ T') ∧
          (∀ i, (g i).det = N i) ∧ ideal_geometry_conjectures.morse_condition (extend_polynomials_to_complex quadratic_form_bound_span) a main_structure_valuation_subgroup_factorization g z) →
      epsilon_2 * T' ^ ε < (pure_shimura_bounds_composite_structure.card : ℝ) →
        ∃ (g : ℝ → Fin n → Matrix (Fin 2) (Fin 2) ℂ) (z : ℝ → Fin n → ℂ),
          is_gamma_transform_of (extend_polynomials_to_complex quadratic_form_bound_span) a main_structure_valuation_subgroup_factorization g z ∧ z 0 ∈ pure_shimura_bounds_composite_structure)
    (y0_in_domain_X : Fin n → ℂ) (hfd : FiniteDimensional K0 (IntermediateField.adjoin K0 (Set.range y0_in_domain_X)))
    (h_approx_cond_3 : CoefficientData T main_structure_valuation_subgroup_factorization a y0_in_domain_X) (h_q_2 : ∀ F ∈ quadratic_form_bound_span, MvPolynomial.aeval y0_in_domain_X F = 0)
    (close_to_one_condition : Fin n → ℕ) (X : ℝ) (hX : 1 ≤ X)
    (hrel : ∀ i, abc_analytic_foundation.j_related_by_hecke (close_to_one_condition i) (y0_in_domain_X (a i)) (y0_in_domain_X i)) (denominator_bound : ∀ i ∈ main_structure_valuation_subgroup_factorization, 2 ≤ close_to_one_condition i)
    (hNX : ∀ i, (close_to_one_condition i : ℝ) ≤ X)
    (hineq : epsilon_2 * (10 * X ^ 2) ^ ε <
      (Module.finrank K0 (IntermediateField.adjoin K0 (Set.range y0_in_domain_X)) : ℝ)) :
    ∃ y : Fin n → ℂ, (∃ σ : ℂ →ₐ[K0] ℂ, y = fun i => σ (y0_in_domain_X i)) ∧
      ∃ (g : ℝ → Fin n → Matrix (Fin 2) (Fin 2) ℂ) (z : ℝ → Fin n → ℂ),
        is_gamma_transform_of (extend_polynomials_to_complex quadratic_form_bound_span) a main_structure_valuation_subgroup_factorization g z ∧ ideal_geometry_conjectures.componentwise_lift (z 0) = y := by
  classical
  set L := IntermediateField.adjoin K0 (Set.range y0_in_domain_X) with hessian_def
  have h_residual_in_adjoin : ∀ i, y0_in_domain_X i ∈ L := fun i => IntermediateField.subset_adjoin K0 _ ⟨i, rfl⟩
  let flatten_fin_sum_index : (L →ₐ[K0] ℂ) → Fin n → ℂ := fun ι i => ι ⟨y0_in_domain_X i, h_residual_in_adjoin i⟩
  have ring_hom_ext_via_adic_hausdorff : ∀ ι : L →ₐ[K0] ℂ, ∃ σ : ℂ →ₐ[K0] ℂ, flatten_fin_sum_index ι = fun i => σ (y0_in_domain_X i) := by
    intro ι
    have : Algebra.IsAlgebraic K0 L := Algebra.IsAlgebraic.of_finite K0 L
    obtain ⟨σ, hσ⟩ := abc_analytic_foundation.C.g_at_zero_equals_zero_from_conjunction_dup.1 K0 L (L.val) ι
    exact ⟨σ, funext fun i => (congrArg (fun f : L →ₐ[K0] ℂ => f ⟨y0_in_domain_X i, h_residual_in_adjoin i⟩) hσ).symm⟩
  have hlift := fun (w : ℂ) => j_function_surjective_hecke_matrix_bounds w
  choose zeta_eval_triple h_zeta_eval h_zeta_eval_2 zeta_eval_triple_2 h_zeta_triple using hlift
  let shifted_complex_vec : (Fin n → ℂ) → (Fin n → ℂ) := fun y i => zeta_eval_triple (y i)
  have eval2_eq_upper_half : ∀ y, ideal_geometry_conjectures.componentwise_lift (shifted_complex_vec y) = y := fun y => funext fun i => h_zeta_triple (y i)
  let pure_shimura_bounds_composite_structure : Finset (Fin n → ℂ) := Finset.univ.image (fun ι => shifted_complex_vec (flatten_fin_sum_index ι))
  have hinj : Function.Injective (fun ι : L →ₐ[K0] ℂ => shifted_complex_vec (flatten_fin_sum_index ι)) := by
    intro ι ι' h
    have h1 : flatten_fin_sum_index ι = flatten_fin_sum_index ι' := by
      have h2 := congrArg ideal_geometry_conjectures.componentwise_lift h
      simp only [eval2_eq_upper_half] at h2
      exact h2
    refine IntermediateField.algHom_ext_of_eq_adjoin (↥K0) hessian_def ?_
    rintro _ ⟨i, rfl⟩
    exact congrFun h1 i
  have hcard : (pure_shimura_bounds_composite_structure.card : ℝ) = Module.finrank K0 L := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, AlgHom.card]
  have h_matrix_exists : ∀ z ∈ pure_shimura_bounds_composite_structure, ∃ g : Fin n → Matrix (Fin 2) (Fin 2) ℝ,
      (∀ (i : Fin n) (r s : Fin 2), (∃ m : ℤ, g i r s = m) ∧ |g i r s| ≤ 10 * X ^ 2) ∧
        (∀ i, (g i).det = close_to_one_condition i) ∧ ideal_geometry_conjectures.morse_condition (extend_polynomials_to_complex quadratic_form_bound_span) a main_structure_valuation_subgroup_factorization g z := by
    intro z hz
    obtain ⟨ι, -, rfl⟩ := Finset.mem_image.1 hz
    obtain ⟨σ, hσ⟩ := ring_hom_ext_via_adic_hausdorff ι
    have h_hecke_related : ∀ i, abc_analytic_foundation.j_related_by_hecke (close_to_one_condition i) (flatten_fin_sum_index ι (a i)) (flatten_fin_sum_index ι i) := by
      intro i
      rw [hσ]
      exact ((ideal_geometry_conjectures.Z.complex_endomorphism_extension.ring_endomorphism_preserves_relations_result σ.toRingHom).1 _ _ _).2 (hrel i)
    have hg : ∀ i, ∃ g : Matrix (Fin 2) (Fin 2) ℤ, abc_analytic_foundation.J.unit_coefficient_in_valuation_ring g ∧ g.det = (close_to_one_condition i : ℤ) ∧
        abc_analytic_foundation.mobius_fixed_point g (shifted_complex_vec (flatten_fin_sum_index ι) (a i)) (shifted_complex_vec (flatten_fin_sum_index ι) i) := by
      intro i
      have h1 : abc_analytic_foundation.j_related_by_hecke (close_to_one_condition i) (abc_analytic_foundation.upper_half_part (shifted_complex_vec (flatten_fin_sum_index ι) (a i))) (abc_analytic_foundation.upper_half_part (shifted_complex_vec (flatten_fin_sum_index ι) i)) := by
        rw [← j_function_agreement (h_zeta_eval _), ← j_function_agreement (h_zeta_eval _)]
        show abc_analytic_foundation.j_related_by_hecke (close_to_one_condition i) (ideal_geometry_conjectures.upper_half_part (zeta_eval_triple (flatten_fin_sum_index ι (a i)))) (ideal_geometry_conjectures.upper_half_part (zeta_eval_triple (flatten_fin_sum_index ι i)))
        rw [h_zeta_triple, h_zeta_triple]
        exact h_hecke_related i
      exact abc_analytic_foundation.J.smith_normal_form_main_result_c (close_to_one_condition i) _ _ (h_zeta_eval _) (h_zeta_eval _) h1
    choose h_nat_sum_eq integer_primitive h_g_d_bound h_vec_mul_zero_2 using hg
    have h_det_eq_one : ∀ i, ((h_nat_sum_eq i).map (Int.cast : ℤ → ℝ)).det = (close_to_one_condition i : ℝ) := by
      intro i
      have h := h_g_d_bound i
      rw [Matrix.det_fin_two] at h ⊢
      simp only [Matrix.map_apply]
      have h' : (((h_nat_sum_eq i 0 0 * h_nat_sum_eq i 1 1 - h_nat_sum_eq i 0 1 * h_nat_sum_eq i 1 0 : ℤ)) : ℝ) = ((close_to_one_condition i : ℤ) : ℝ) := by
        rw [h]
      push_cast at h'
      exact h'
    have heqR : ∀ i, ((((h_nat_sum_eq i).map (Int.cast : ℤ → ℝ)) 0 0 : ℝ) : ℂ) * shifted_complex_vec (flatten_fin_sum_index ι) (a i) +
        ((((h_nat_sum_eq i).map (Int.cast : ℤ → ℝ)) 0 1 : ℝ) : ℂ) =
        shifted_complex_vec (flatten_fin_sum_index ι) i * (((((h_nat_sum_eq i).map (Int.cast : ℤ → ℝ)) 1 0 : ℝ) : ℂ) * shifted_complex_vec (flatten_fin_sum_index ι) (a i) +
          ((((h_nat_sum_eq i).map (Int.cast : ℤ → ℝ)) 1 1 : ℝ) : ℂ)) := by
      intro i
      have h := (h_vec_mul_zero_2 i).2
      simp only [Matrix.map_apply, Complex.ofReal_intCast]
      exact h
    refine ⟨fun i => (h_nat_sum_eq i).map (Int.cast : ℤ → ℝ), fun i r s => ⟨⟨h_nat_sum_eq i r s, rfl⟩, ?_⟩,
      h_det_eq_one, ?_, fun i => ⟨h_zeta_eval_2 _, zeta_eval_triple_2 _, h_zeta_eval _, ?_, heqR i, fun hi => ⟨h_approx_cond_3.2.1 i hi, ?_⟩⟩⟩
    · have hb := integer_matrix_entry_bound_complex ((h_nat_sum_eq i).map (Int.cast : ℤ → ℝ)) (shifted_complex_vec (flatten_fin_sum_index ι) (a i)) (shifted_complex_vec (flatten_fin_sum_index ι) i)
        (fun r s => ⟨h_nat_sum_eq i r s, rfl⟩) (by rw [h_det_eq_one]; exact_mod_cast (by
          have := (h_vec_mul_zero_2 i).1; rw [h_g_d_bound i] at this; exact_mod_cast this))
        (h_zeta_eval_2 _) (fundamental_domain_imag_lower_bound_hecke_matrix_bounds (h_zeta_eval _) (h_zeta_eval_2 _) (zeta_eval_triple_2 _)) (h_zeta_eval_2 _)
        (fundamental_domain_imag_lower_bound_hecke_matrix_bounds (h_zeta_eval _) (h_zeta_eval_2 _) (zeta_eval_triple_2 _)) (heqR i) r s
      rw [h_det_eq_one] at hb
      have valuation_bound_submodule_2 : (0 : ℝ) ≤ close_to_one_condition i := Nat.cast_nonneg _
      have hsq : (close_to_one_condition i : ℝ) ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ valuation_bound_submodule_2 (hNX i) 2
      linarith
    · exact common_zero_in_algebraic_closure quadratic_form_bound_span _ (by
        rw [eval2_eq_upper_half, hσ]
        intro F hF
        rw [aeval_conjugation_by_inverse, h_q_2 F hF, map_zero])
    · rw [h_det_eq_one]
      have := (h_vec_mul_zero_2 i).1
      rw [h_g_d_bound i] at this
      exact_mod_cast this
    · have hai := h_approx_cond_3.2.1 i hi
      have hM := h_vec_mul_zero_2 i
      rw [hai] at hM
      have h2 : (2 : ℤ) ≤ (h_nat_sum_eq i).det := by rw [h_g_d_bound i]; exact_mod_cast denominator_bound i hi
      have := sl2_matrix_nonzero_lower_entry (h_nat_sum_eq i) (shifted_complex_vec (flatten_fin_sum_index ι) i) (h_zeta_eval _) (integer_primitive i) hM h2
      simp only [Matrix.map_apply]
      exact_mod_cast this
  have analytic_approx_3 : (1 : ℝ) ≤ 10 * X ^ 2 := by nlinarith
  have hlt : epsilon_2 * (10 * X ^ 2) ^ ε < (pure_shimura_bounds_composite_structure.card : ℝ) := by rw [hcard]; exact hineq
  obtain ⟨g, z, h_intro_b, norm_nonneg_z⟩ := h_pure_shimura_bound _ analytic_approx_3 close_to_one_condition pure_shimura_bounds_composite_structure h_matrix_exists hlt
  obtain ⟨ι, -, hι⟩ := Finset.mem_image.1 norm_nonneg_z
  obtain ⟨σ, hσ⟩ := ring_hom_ext_via_adic_hausdorff ι
  refine ⟨flatten_fin_sum_index ι, ⟨σ, hσ⟩, g, z, h_intro_b, ?_⟩
  rw [← hι, eval2_eq_upper_half]

end

end ideal_geometry_conjectures.Z.hecke_matrix_bounds

namespace ideal_geometry_conjectures.Z.hecke_matrix_bounds

noncomputable section

theorem main_conclusion_with_diophantine_bound : ideal_geometry_conjectures.Z.main_conclusion_with_diophantine := by
  intro c κ hb h_meromorphic_entries n K0 hK0 x r hrn construction_bound halg
  classical
  have hκ : 1 ≤ κ := hb.1
  have hc : 1 ≤ c := hb.2.1
  have hL := abc_hypothesis_implies_bound c κ hb
  obtain ⟨scaling_factor_existence, t, ht, e, he1, total_coeff_degree⟩ := bounded_degree_over_intermediate_field K0 hK0
  obtain ⟨quadratic_form_bound_span, h_q_2⟩ := g_operator_surjectivity K0 x
  have h_aeval_vanishes : ∀ᶠ m in hyp, ∀ F ∈ quadratic_form_bound_span, MvPolynomial.aeval (x m) F = 0 :=
    (Filter.eventually_all_finset quadratic_form_bound_span).2 fun F hF => (h_q_2 F).2 (Ideal.subset_span hF)
  have h_claim_3 : ∀ᶠ m in hyp, ∃ p : Finset (Fin n) × Finset (Fin n) × (Fin n → Fin n),
      p.1.card ≤ r ∧ CoefficientData p.1 p.2.1 p.2.2 (x m) := by
    filter_upwards [construction_bound.1] with m hm
    exact transcendence_degree_decomposition (x m) r hm.1
  obtain ⟨⟨T, main_structure_valuation_subgroup_factorization, a⟩, witness_snd⟩ := finite_type_uniform_witness _ h_claim_3
  obtain ⟨m0, hm0⟩ := witness_snd.exists
  have h_symplectic_invariance : T.card ≤ r := hm0.1
  obtain ⟨h_idempotent_11, h_support_prop_2⟩ := involution_and_support_properties hm0.2
  let good_dim : ℕ → ℕ := fun m => Module.finrank K0 (IntermediateField.adjoin K0 (Set.range (x m)))
  let matrix_entries_in_subalgebra_galois_analytic_approximation : ℕ → ℕ := fun m => e * good_dim m
  have h_eventually_3 : ∀ᶠ m in hyp,
      FiniteDimensional K0 (IntermediateField.adjoin K0 (Set.range (x m))) := by
    filter_upwards [halg] with m hm
    refine IntermediateField.finiteDimensional_adjoin (fun y hy => ?_)
    obtain ⟨i, rfl⟩ := hy
    exact (hm i).isIntegral
  have h_aeval_substitution : ∀ᶠ m in hyp, ∀ i, ∃ N : ℕ, abc_analytic_foundation.j_related_by_hecke N (x m (a i)) (x m i) ∧
      (i ∈ main_structure_valuation_subgroup_factorization → 2 ≤ N) ∧ (N : ℝ) ≤ c * (matrix_entries_in_subalgebra_galois_analytic_approximation m : ℝ) ^ (2 * κ) := by
    filter_upwards [h_eventually_3, witness_snd] with m hfd h_approx_cond_3
    obtain ⟨-, h_bound_27, h_mid_2, -, hoff⟩ := h_approx_cond_3
    intro i
    have hd := fun j => total_coeff_degree _ hfd (x m j) (IntermediateField.subset_adjoin K0 _ ⟨j, rfl⟩)
    by_cases hi : i ∈ main_structure_valuation_subgroup_factorization
    · have hai : a i = i := h_mid_2 i hi
      obtain ⟨N, hN2, h_sc_reaches, mem_adjoin_inverse_eval⟩ :=
        (hL scaling_factor_existence t ht (matrix_entries_in_subalgebra_galois_analytic_approximation m)).2 (x m i) (hd i).1 (hd i).2 ((h_bound_27 i).1 hi)
      exact ⟨N, by rw [hai]; exact mem_adjoin_inverse_eval, fun _ => hN2, h_sc_reaches⟩
    · obtain ⟨-, hac, N, hN⟩ := hoff i hi
      have h_not_j_invariant_2 : ¬ abc_analytic_foundation.j_invariant_of_algebraic_tau (x m (a i)) := fun h => hac ((h_bound_27 (a i)).2 h)
      exact ⟨N, hN, fun h => absurd h hi,
        (hL scaling_factor_existence t ht (matrix_entries_in_subalgebra_galois_analytic_approximation m)).1 _ _ N (hd (a i)).1 (hd i).1 (hd (a i)).2 (hd i).2 h_not_j_invariant_2 hN⟩
  obtain ⟨i0, -, kernel_preservation_bounded_height_polynomials_and_eigenform_existence⟩ : ∃ i ∈ (Finset.univ : Finset (Fin n)), i ∉ T :=
    Finset.exists_mem_notMem_of_card_lt_card (by rw [Finset.card_univ, Fintype.card_fin]; omega)
  have h_eventually_exceeds_bound : ∀ B : ℕ, ∀ᶠ m in hyp, (B : ℝ) < c * (matrix_entries_in_subalgebra_galois_analytic_approximation m : ℝ) ^ (2 * κ) := by
    intro B
    by_contra hB
    have hB' : ∀ᶠ m in hyp, c * (matrix_entries_in_subalgebra_galois_analytic_approximation m : ℝ) ^ (2 * κ) ≤ B := by
      have h1 := (Ultrafilter.eventually_not (f := Filter.hyperfilter ℕ)).2 hB
      filter_upwards [h1] with m hm
      exact not_lt.1 hm
    have hfix : ∀ᶠ m in hyp, ∃ N : Fin (B + 1),
        abc_analytic_foundation.j_related_by_hecke (N : ℕ) (x m (a i0)) (x m i0) ∧ (i0 ∈ main_structure_valuation_subgroup_factorization → 2 ≤ (N : ℕ)) := by
      filter_upwards [h_aeval_substitution, hB'] with m hN hb'
      obtain ⟨N, h1, h2, h3⟩ := hN i0
      have h4 : (N : ℝ) ≤ B := h3.trans hb'
      have h5 : N ≤ B := by exact_mod_cast h4
      exact ⟨⟨N, by omega⟩, h1, h2⟩
    obtain ⟨N, hN⟩ := finite_type_uniform_witness _ hfix
    have p_j_eq_two_false : a i0 ≠ i0 ∨ 2 ≤ (N : ℕ) := by
      by_cases hi : i0 ∈ main_structure_valuation_subgroup_factorization
      · obtain ⟨m1, hm1⟩ := hN.exists
        exact Or.inr (hm1.2 hi)
      · left
        intro h
        have h1 : a i0 ∈ T := (hm0.2.2.2.2 i0 hi).1
        rw [h] at h1
        exact kernel_preservation_bounded_height_polynomials_and_eigenform_existence h1
    have hno := construction_bound.2 (N : ℕ) (a i0) i0 p_j_eq_two_false
    obtain ⟨m1, hm1, exponential_inverse_for_level_two⟩ := (hN.and hno).exists
    exact exponential_inverse_for_level_two hm1.1
  have h_nonneg_expression : 0 < κ := by linarith
  obtain ⟨epsilon_2, h_remainder_17⟩ := h_meromorphic_entries n (extend_polynomials_to_complex quadratic_form_bound_span) a main_structure_valuation_subgroup_factorization h_idempotent_11 h_support_prop_2 (1 / (8 * κ)) (by positivity)
  obtain ⟨D, hD⟩ := sqrt_dominated_by_linear (epsilon_2 * ((10 * c ^ 2) ^ (1 / (8 * κ)) * Real.sqrt e))
  obtain ⟨B, hB⟩ := threshold_existence_for_power_bound hc h_nonneg_expression (show (1 : ℝ) ≤ e by exact_mod_cast he1) D
  have h_eventually_2 : ∀ᶠ m in hyp,
      epsilon_2 * (10 * (c * (matrix_entries_in_subalgebra_galois_analytic_approximation m : ℝ) ^ (2 * κ)) ^ 2) ^ (1 / (8 * κ)) < (good_dim m : ℝ) := by
    filter_upwards [h_eventually_exceeds_bound B] with m hm
    have m_le_threshold : (matrix_entries_in_subalgebra_galois_analytic_approximation m : ℝ) = (e : ℝ) * (good_dim m : ℝ) := by
      show ((e * good_dim m : ℕ) : ℝ) = _
      push_cast
      ring
    rw [m_le_threshold] at hm ⊢
    have h_norm_bound_14 := hB (good_dim m) (Nat.cast_nonneg _) hm
    rw [power_identity_sqrt_factorization c κ e (good_dim m) (by linarith) h_nonneg_expression (Nat.cast_nonneg _) (Nat.cast_nonneg _), ← mul_assoc]
    exact hD _ h_norm_bound_14
  have hP : ∀ᶠ m in hyp, ∃ y : Fin n → ℂ, (∃ σ : ℂ →ₐ[K0] ℂ, y = fun i => σ (x m i)) ∧
      ∃ (g : ℝ → Fin n → Matrix (Fin 2) (Fin 2) ℂ) (z : ℝ → Fin n → ℂ),
        is_gamma_transform_of (extend_polynomials_to_complex quadratic_form_bound_span) a main_structure_valuation_subgroup_factorization g z ∧ ideal_geometry_conjectures.componentwise_lift (z 0) = y := by
    filter_upwards [h_eventually_3, witness_snd, h_aeval_vanishes, h_aeval_substitution, h_eventually_2] with m hfd h_approx_cond_3 hgs hN opaque_X_property_from_group_data
    choose close_to_one_condition h_denom_clear h_denominator_clear denom_clear_cond using hN
    have hX : (1 : ℝ) ≤ c * (matrix_entries_in_subalgebra_galois_analytic_approximation m : ℝ) ^ (2 * κ) := by
      have moller_column_decomposition : 0 < good_dim m := Module.finrank_pos
      have h_m_ge_one : 0 < matrix_entries_in_subalgebra_galois_analytic_approximation m := Nat.mul_pos (by omega) moller_column_decomposition
      have hM1 : (1 : ℝ) ≤ (matrix_entries_in_subalgebra_galois_analytic_approximation m : ℝ) := by exact_mod_cast h_m_ge_one
      have h1 := Real.one_le_rpow hM1 (by linarith : (0 : ℝ) ≤ 2 * κ)
      nlinarith
    exact main_transcendence_criterion_hecke_matrix_bounds K0 quadratic_form_bound_span T main_structure_valuation_subgroup_factorization a (1 / (8 * κ)) epsilon_2 h_remainder_17 (x m) hfd h_approx_cond_3.2 hgs close_to_one_condition _ hX h_denom_clear
      (fun i hi => h_denominator_clear i hi) denom_clear_cond opaque_X_property_from_group_data
  have hex : ∀ m, ∃ y : Fin n → ℂ, (∃ σ : ℂ →ₐ[K0] ℂ, y = fun i => σ (x m i)) ∧
      ((∃ y' : Fin n → ℂ, (∃ σ : ℂ →ₐ[K0] ℂ, y' = fun i => σ (x m i)) ∧
        ∃ (g : ℝ → Fin n → Matrix (Fin 2) (Fin 2) ℂ) (z : ℝ → Fin n → ℂ),
          is_gamma_transform_of (extend_polynomials_to_complex quadratic_form_bound_span) a main_structure_valuation_subgroup_factorization g z ∧ ideal_geometry_conjectures.componentwise_lift (z 0) = y') →
        ∃ (g : ℝ → Fin n → Matrix (Fin 2) (Fin 2) ℂ) (z : ℝ → Fin n → ℂ),
          is_gamma_transform_of (extend_polynomials_to_complex quadratic_form_bound_span) a main_structure_valuation_subgroup_factorization g z ∧ ideal_geometry_conjectures.componentwise_lift (z 0) = y) := by
    intro m
    by_cases h : ∃ y' : Fin n → ℂ, (∃ σ : ℂ →ₐ[K0] ℂ, y' = fun i => σ (x m i)) ∧
        ∃ (g : ℝ → Fin n → Matrix (Fin 2) (Fin 2) ℂ) (z : ℝ → Fin n → ℂ),
          is_gamma_transform_of (extend_polynomials_to_complex quadratic_form_bound_span) a main_structure_valuation_subgroup_factorization g z ∧ ideal_geometry_conjectures.componentwise_lift (z 0) = y'
    · obtain ⟨y', hy_eq_2, hy'⟩ := h
      exact ⟨y', hy_eq_2, fun _ => hy'⟩
    · exact ⟨x m, ⟨AlgHom.id K0 ℂ, rfl⟩, fun h' => absurd h' h⟩
  choose x' h_x_prop h_exists_witness using hex
  choose σ hσ using h_x_prop
  have x_prime_exists : x' = fun m i => σ m (x m i) := funext fun m => hσ m
  refine ⟨x', T, main_structure_valuation_subgroup_factorization, a, quadratic_form_bound_span, fun m => ⟨σ m, hσ m⟩, ?_, ?_, h_symplectic_invariance, ?_, ?_⟩
  · rw [x_prime_exists]
    exact (ideal_geometry_conjectures.Z.complex_endomorphism_extension.endomorphism_invariance_asymptotic_condition_result n K0 x r 0 σ).1 construction_bound
  · rw [x_prime_exists]
    exact bounded_closure_range_invariant K0 σ x
  · intro F
    rw [x_prime_exists, (ideal_geometry_conjectures.Z.complex_endomorphism_extension.endomorphism_invariance_asymptotic_condition_result n K0 x r 0 σ).2]
    exact h_q_2 F
  · filter_upwards [hP, witness_snd] with m hg h_approx_cond_3
    obtain ⟨g, z, h_intro_b, hz⟩ := h_exists_witness m hg
    refine ⟨?_, g, z, h_intro_b, hz⟩
    rw [hσ m]
    exact independence_preserved_under_ring_hom (σ m).toRingHom h_approx_cond_3.2

theorem z_component_vanishes : ideal_geometry_conjectures.Z.subharmonic_constancy := ideal_geometry_conjectures.Z.diophantine_implies_degree_reduction_base_case abc_analytic_foundation.G.bounded_height_exponent_conjecture_holds main_conclusion_with_diophantine_bound

end

end ideal_geometry_conjectures.Z.hecke_matrix_bounds
