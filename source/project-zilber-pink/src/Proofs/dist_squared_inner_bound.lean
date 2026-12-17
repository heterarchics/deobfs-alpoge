import Proofs.lattice_approximation_construction_2

open scoped NNReal
noncomputable section
namespace bounded_height_framework.E.lattice_approximation_construction
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.probabilistic_independence_bounds.weighted_triple_approximation normed_smul_metric_space

namespace bounded_antitone_word

theorem dist_xi_zeta_bound {K : Type} [Field K] {W : admissible_structure_entropy_decomposition_determinant K} {u v : W.M.F} {d : ℝ}
    (h : p_adic_norm_formula v ^ 2 - d * p_adic_norm_formula v ≤ fin_sum_inclusion v u) : dist u v ^ 2 ≤ p_adic_norm_formula u ^ 2 - p_adic_norm_formula v ^ 2 + 2 * d * p_adic_norm_formula v := by
  rw [fin_sum_inclusion, dist_comm] at h
  linarith

end bounded_antitone_word

open bounded_antitone_word in
theorem sandwich_eq_four_smul : bounded_antitone_word := by
  intro p _ _ W _ j l d η η' ν D L L' y h h' hw hw' hy hlo bound_monotone_exponent hν E hE
  set a := p_adic_norm_formula (L.G j E)
  set b := p_adic_norm_formula (L'.G j E)
  have ha : a ^ 2 = j * log_ratio_expr η := (L.good j).norm_sq_of_G_eq_j_times_v h hE
  have hb : b ^ 2 = j * log_ratio_expr η' := (L'.good j).norm_sq_of_G_eq_j_times_v h' hE
  have ha0 : 0 ≤ a := dist_nonneg
  have corollary_Q : 0 ≤ b := dist_nonneg
  have imaginary_part_inequality : a ≤ 1 := by nlinarith
  have hb1 : b ≤ 1 := by nlinarith
  have hl : (0 : ℝ) ≤ l := l.2
  have hn := energy_inequality_under_approximation hy (modular_pair_constructions.scalar_mult_preserves_equidistribution (L.good j).Z_is_equivalence l) bound_monotone_exponent hE
  rw [norm_smul_nnreal] at hn
  have hp0 : p_adic_norm_formula (proj_onto_set (y E)) ≤ ν := hν E hE
  have quadratic_form_real_part_nonnegativity : 0 ≤ p_adic_norm_formula (y E) := dist_nonneg
  have hp1 : 0 ≤ p_adic_norm_formula (proj_onto_set (y E)) := dist_nonneg
  have hip := quadratic_bound_via_local_section (modular_pair_constructions.scalar_mult_preserves_equidistribution (L'.good j).Z_is_equivalence l) (((L'.good j).eval_le_constant_bound h').smul l) hE.1
    (f := id) hE (hy.span_implies hE) (delta_approx_iff_pointwise.1 hlo E hE)
  have hd : dist (y E) (l • L'.G j E) ^ 2 ≤ p_adic_norm_formula (y E) ^ 2 - (l * b) ^ 2 + 2 * d * (l * b) := by
    simpa only [Function.id_comp, norm_smul_nnreal] using dist_xi_zeta_bound hip
  obtain ⟨E', h_k_exists_3, ind⟩ := integer_module_rank_bound (ZMod (p ^ j)) hE.1
  have moller_character_formula : 0 ≤ d := dist_nonneg.trans (hlo E' E (indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨h_k_exists_3, hE, ind⟩))
  have hsq : p_adic_norm_formula (y E) ^ 2 ≤ (l * a + ν + d) ^ 2 := pow_le_pow_left₀ quadratic_form_real_part_nonnegativity (by linarith) 2
  have matrix_right_inverse : 0 ≤ l * (d + ν) * (1 - a) := mul_nonneg (mul_nonneg hl (by linarith)) (by linarith)
  have matrix_left_inverse : 0 ≤ l * d * (1 - b) := mul_nonneg (mul_nonneg hl moller_character_formula) (by linarith)
  have unit_shift_lemma : 0 ≤ l * ν := mul_nonneg hl (by linarith)
  rw [mul_sub, ← ha, ← hb]
  nlinarith

end bounded_height_framework.E.lattice_approximation_construction
