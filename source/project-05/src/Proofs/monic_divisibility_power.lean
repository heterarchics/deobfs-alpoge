module
public import Proofs.power_values_separable_poly
public import Proofs.poly_radical_factorization
public import Proofs.discriminant_root_divisibility

public section

namespace valuation_height_bounds_4.algebraic_height_bounds

open Polynomial

private lemma monic_divisibility_power {f g : ℤ[X]} {r : ℕ} (hf : f.Monic) (total_coeff_degree : f.natDegree = r)
    (hg : g.Monic) (hg1 : g.natDegree = 1) (hfg : f ∣ g ^ r) :
    f = (X + C (g.coeff 0)) ^ r := by
  obtain ⟨q, hq⟩ := hfg
  have hqm : q.Monic := hf.of_mul_monic_left (hq ▸ hg.pow r)
  have h_fourth_component_3 : q.natDegree = 0 := by
    have := congr_arg natDegree hq
    rw [hg.natDegree_pow, hf.natDegree_mul hqm, hg1, total_coeff_degree] at this
    omega
  rw [← hg.eq_X_add_C hg1, hq, eq_one_of_monic_natDegree_zero hqm h_fourth_component_3, mul_one]

theorem main_result_consequence_pair_two : consequence_pair_2 := by
  intro G hG r hr f hf total_coeff_degree house_pow_le_pow_house
  obtain ⟨g, hg, hg1, hgd, hgf, hfg⟩ := opaque_theorem_placeholder f hf (by omega)
  rw [total_coeff_degree] at hfg
  rcases hg1.eq_or_lt with h1 | h2
  · exact ⟨g.coeff 0, monic_divisibility_power hf total_coeff_degree hg h1.symm hfg⟩
  exfalso
  have hgr : g.natDegree ≤ r := total_coeff_degree ▸ natDegree_le_of_dvd hgf hf.ne_zero
  refine hG r g 1 hg.isPrimitive hg1 hgr hgd one_ne_zero (one_dvd _) fun i hi => ?_
  obtain ⟨y, hy⟩ := house_pow_le_pow_house i hi
  rw [one_mul, hg.leadingCoeff, one_mul]
  by_cases hfi : f.eval (i : ℤ) = 0
  · left
    have := eval_dvd (x := (i : ℤ)) hfg
    rw [hfi, zero_dvd_iff, eval_pow] at this
    exact pow_eq_zero_iff (by omega) |>.1 this
  · exact Or.inr (eval_divisibility_condition_proved r f g _ y hg h2 hgd total_coeff_degree hgf hfg hy hfi)

end valuation_height_bounds_4.algebraic_height_bounds
