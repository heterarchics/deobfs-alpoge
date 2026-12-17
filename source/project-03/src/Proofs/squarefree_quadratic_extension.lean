module
public import Proofs.degree6_transcendental

@[expose] public section

noncomputable section

namespace valuation_height_bounds_3.quadratic_field_height_bounds

open Polynomial Module valuation_height_bounds_3.heights_valuations_kahler

private theorem squarefree_not_perfect_square {f g : ℚ[X]} (hf : Squarefree f) (hd : 0 < f.natDegree) :
    g ^ 2 ≠ f := by
  rintro rfl
  rw [natDegree_pow, natDegree_eq_zero_of_isUnit (hf g (sq g).symm.dvd)] at hd
  exact hd.false

private theorem squarefree_implies_irreducible_quadratic_extension {f : ℚ[X]} (hf : Squarefree f) (hd : 0 < f.natDegree) :
    Irreducible (X ^ 2 - C f : ℚ[X][X]) := by
  have hm : (X ^ 2 - C f : ℚ[X][X]).Monic := monic_X_pow_sub_C f two_ne_zero
  have h2 : (X ^ 2 - C f : ℚ[X][X]).natDegree = 2 := natDegree_X_pow_sub_C
  rw [hm.irreducible_iff_roots_eq_zero_of_degree_le_three h2.ge (by rw [h2]; norm_num)]
  refine Multiset.eq_zero_of_forall_notMem fun g hg => ?_
  rw [mem_roots hm.ne_zero, IsRoot, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at hg
  exact squarefree_not_perfect_square hf hd hg

private theorem degree_six_quadratic_extension_bivariate_bound {f : ℚ[X]} (hf : f.natDegree = 6) :
    bounded_bivariate_polynomial (X ^ 2 - C f : ℚ[X][X]) 6 := by
  refine ⟨by rw [natDegree_X_pow_sub_C]; norm_num, fun i => ?_⟩
  rw [coeff_sub, coeff_X_pow, coeff_C]
  split_ifs <;> simp_all

private theorem quadratic_extension_zero_set_equals_root_graph (f : ℚ[X]) :
    {p : ℚ × ℚ | (X ^ 2 - C f : ℚ[X][X]).evalEval p.1 p.2 = 0} = mth_root_graph_set 2 f := by
  ext p
  simp [mth_root_graph_set, sub_eq_zero, evalEval_C]

theorem collatz_from_degree6_holds : collatz_from_degree6_hypotheses := by
  intro h_intro_g h_intro_var_3 G h_param_15 f hf hsq
  have hd : 0 < f.natDegree := by omega
  obtain ⟨K, _, _, t, y, hm⟩ := h_intro_g ℚ (X ^ 2 - C f) (squarefree_implies_irreducible_quadratic_extension hsq hd)
    (by rw [natDegree_X_pow_sub_C]; norm_num)
  obtain ⟨hc, hg⟩ := h_intro_var_3 ℚ K f t y hsq hf hm
  have h := h_param_15 6 ℚ K (X ^ 2 - C f) t y hc hg hm (degree_six_quadratic_extension_bivariate_bound hf)
    (monic_X_pow_sub_C f two_ne_zero).isPrimitive
  rwa [quadratic_extension_zero_set_equals_root_graph, finrank_self] at h

end valuation_height_bounds_3.quadratic_field_height_bounds
