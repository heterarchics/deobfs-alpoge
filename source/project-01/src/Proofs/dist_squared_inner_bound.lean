import Proofs.lattice_approximation_construction_2

open scoped NNReal
noncomputable section
namespace bounded_height_framework_2.E.lattice_approximation_construction
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.probabilistic_independence_bounds.weighted_triple_approximation normed_smul_metric_space

namespace dist_squared_norm_bounds

theorem dist_xi_zeta_bound {K : Type} [Field K] {W : admissible_structure_entropy_decomposition_determinant K} {u v : W.M.F} {d : ℝ}
    (h : hermitian_norm v ^ 2 - d * hermitian_norm v ≤ inner_product_def v u) : dist u v ^ 2 ≤ hermitian_norm u ^ 2 - hermitian_norm v ^ 2 + 2 * d * hermitian_norm v := by
  rw [inner_product_def, dist_comm] at h
  linarith

end dist_squared_norm_bounds

open dist_squared_norm_bounds in
theorem sandwich_eq_four_smul : dist_squared_norm_bounds := by
  intro p _ _ W _ j l d η η' ν D L L' y h h' hw hw' hy hlo homogeneous_poly_norm_bound_variety_ideal_tools hν E hE
  set a := hermitian_norm (L.G j E)
  set b := hermitian_norm (L'.G j E)
  have ha : a ^ 2 = j * eval_option_pl_u η := (L.good j).rep_norm_squared h hE
  have hb : b ^ 2 = j * eval_option_pl_u η' := (L'.good j).rep_norm_squared h' hE
  have ha0 : 0 ≤ a := dist_nonneg
  have corollary_Q : 0 ≤ b := dist_nonneg
  have imaginary_part_inequality : a ≤ 1 := by nlinarith
  have hb1 : b ≤ 1 := by nlinarith
  have hl : (0 : ℝ) ≤ l := l.2
  have hn := equiv_entropy_bound hy (modular_pair_constructions.equiv_smul_nonneg (L.good j).Z_equiv l) homogeneous_poly_norm_bound_variety_ideal_tools hE
  rw [gauss_valuation_smul] at hn
  have hp0 : hermitian_norm (proj_onto_special_set (y E)) ≤ ν := hν E hE
  have quadratic_form_real_part_nonnegativity : 0 ≤ hermitian_norm (y E) := dist_nonneg
  have hp1 : 0 ≤ hermitian_norm (proj_onto_special_set (y E)) := dist_nonneg
  have hip := le_variance_inequality (modular_pair_constructions.equiv_smul_nonneg (L'.good j).Z_equiv l) (((L'.good j).G_le_W h').smul l) hE.1
    (f := id) hE (hy.holds_operator_norm_indicator_properties hE) (approx_iff_eventwise.1 hlo E hE)
  have hd : dist (y E) (l • L'.G j E) ^ 2 ≤ hermitian_norm (y E) ^ 2 - (l * b) ^ 2 + 2 * d * (l * b) := by
    simpa only [Function.id_comp, gauss_valuation_smul] using dist_xi_zeta_bound hip
  obtain ⟨E', h_k_exists_2, ind⟩ := integer_module_rank_bound (ZMod (p ^ j)) hE.1
  have moller_character_formula : 0 ≤ d := dist_nonneg.trans (hlo E' E (indep_pair_iff_probabilistic_independence_bounds_2.2 ⟨h_k_exists_2, hE, ind⟩))
  have hsq : hermitian_norm (y E) ^ 2 ≤ (l * a + ν + d) ^ 2 := pow_le_pow_left₀ quadratic_form_real_part_nonnegativity (by linarith) 2
  have nat_index_eq : 0 ≤ l * (d + ν) * (1 - a) := mul_nonneg (mul_nonneg hl (by linarith)) (by linarith)
  have pair_two_eq_add : 0 ≤ l * d * (1 - b) := mul_nonneg (mul_nonneg hl moller_character_formula) (by linarith)
  have pair_three_eq_mul : 0 ≤ l * ν := mul_nonneg hl (by linarith)
  rw [mul_sub, ← ha, ← hb]
  nlinarith

end bounded_height_framework_2.E.lattice_approximation_construction
