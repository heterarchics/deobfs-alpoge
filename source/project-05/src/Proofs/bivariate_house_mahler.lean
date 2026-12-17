import Proofs.height_bound_substitution

noncomputable section
namespace bounded_height_framework.height_bound_framework
open MvPolynomial NumberField bounded_height_framework.height_bound_monomial_system

namespace bivariate_house_mahler_bounds
variable {F : Type} [Field F]

theorem eval_two_var_mvpoly_expansion (G : MvPolynomial (Fin 2) (𝓞 F)) (x y : 𝓞 F) :
    ((eval_two_var_poly G x y : 𝓞 F) : F) =
      ∑ m ∈ G.support, (G.coeff m : F) * ((x : F) ^ m 0 * (y : F) ^ m 1) := by
  rw [eval_two_var_poly, eval_eq']
  simp [Fin.prod_univ_two]

theorem homogeneous_bivariate_degree_sum_bivariate_house_mahler_bounds {R : Type} [CommRing R] {q : ℕ} {G : MvPolynomial (Fin 2) R}
    (hG : G.IsHomogeneous q) {m : Fin 2 →₀ ℕ} (hm : m ∈ G.support) : m 0 + m 1 = q := by
  have h := hG.degree_eq_sum_deg_support hm
  rw [Finset.sum_subset (Finset.subset_univ _)
    (fun i _ hi => Finsupp.notMem_support_iff.mp hi)] at h
  simpa [Fin.sum_univ_two] using h.symm

theorem mv_poly_support_card_bound_height_and_support_cardinality_bounds {R : Type} [CommRing R] {q : ℕ} {G : MvPolynomial (Fin 2) R}
    (hG : G.IsHomogeneous q) : G.support.card ≤ q + 1 := by
  have h := Finset.card_le_card_of_injOn (fun m : Fin 2 →₀ ℕ => m 1) (t := Finset.range (q + 1))
    (fun m hm => by
      have := homogeneous_bivariate_degree_sum_bivariate_house_mahler_bounds hG hm
      simp only [Finset.coe_range, Set.mem_Iio]
      omega)
    (fun m hm m' hm' hmm => by
      have h1 := homogeneous_bivariate_degree_sum_bivariate_house_mahler_bounds hG hm
      have h2 := homogeneous_bivariate_degree_sum_bivariate_house_mahler_bounds hG hm'
      simp only at hmm
      ext i
      fin_cases i <;> simp <;> omega)
  simpa using h

variable [NumberField F]

theorem house_bound_by_exp {c : 𝓞 F} {B : ℝ} (h : log_house c ≤ B) : house (c : F) ≤ Real.exp B := by
  rw [log_house, Real.log_le_iff_le_exp (lt_of_lt_of_le one_pos (le_max_left _ _))] at h
  exact le_trans (le_max_right _ _) h

theorem house_eval_homogeneous_bound_bivariate_house_mahler_bounds {q : ℕ} {G : MvPolynomial (Fin 2) (𝓞 F)} {B : ℝ} (x y : 𝓞 F)
    (hG : G.IsHomogeneous q) (hB : ∀ i, log_house (G.coeff i) ≤ B) :
    house ((eval_two_var_poly G x y : 𝓞 F) : F) ≤
      (q + 1) * (Real.exp B * max 1 (max (house (x : F)) (house (y : F))) ^ q) := by
  set M := max 1 (max (house (x : F)) (house (y : F)))
  have h_extra_50 : house (x : F) ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
  have is_step_fn : house (y : F) ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
  have log_height_bound : ∀ m ∈ G.support,
      house ((G.coeff m : F) * ((x : F) ^ m 0 * (y : F) ^ m 1)) ≤ Real.exp B * M ^ q := by
    intro m hm
    rw [← bivariate_house_mahler_bounds.homogeneous_bivariate_degree_sum_bivariate_house_mahler_bounds hG hm, pow_add]
    refine le_trans (house_mul_le _ _) (mul_le_mul (house_bound_by_exp (hB m)) ?_
      (house_nonneg _) (Real.exp_pos B).le)
    refine le_trans (house_mul_le _ _) (mul_le_mul ?_ ?_ (house_nonneg _) (by positivity))
    · exact le_trans (house_pow _ _).le (pow_le_pow_left₀ (house_nonneg _) h_extra_50 _)
    · exact le_trans (house_pow _ _).le (pow_le_pow_left₀ (house_nonneg _) is_step_fn _)
  rw [eval_two_var_mvpoly_expansion]
  refine le_trans (house_sum_le_sum_house _ _) (le_trans (Finset.sum_le_card_nsmul _ _ _ log_height_bound) ?_)
  rw [nsmul_eq_mul]
  gcongr
  exact_mod_cast mv_poly_support_card_bound_height_and_support_cardinality_bounds hG

theorem log_max_one_abs_le_height (x y : 𝓞 F) :
    Real.log (max 1 (max (house (x : F)) (house (y : F)))) ≤ max (log_house x) (log_house y) := by
  rcases le_total (house (x : F)) (house (y : F)) with h | h
  · rw [max_eq_right h]
    exact le_max_right _ _
  · rw [max_eq_left h]
    exact le_max_left _ _

end bivariate_house_mahler_bounds

open bivariate_house_mahler_bounds in
theorem main_theorem_15 : bivariate_house_mahler_bounds := by
  intro F _ _ q G B x y hG hB0 hB
  set M := max 1 (max (house (x : F)) (house (y : F)))
  have hM : 1 ≤ M := le_max_left _ _
  have hq : (1 : ℝ) ≤ q + 1 := by linarith [(Nat.cast_nonneg q : (0 : ℝ) ≤ q)]
  have h_det_norm_lower_bound : 1 ≤ (q + 1) * (Real.exp B * M ^ q) :=
    one_le_mul_of_one_le_of_one_le hq
      (one_le_mul_of_one_le_of_one_le (Real.one_le_exp hB0) (one_le_pow₀ hM))
  have hle : max 1 (house ((eval_two_var_poly G x y : 𝓞 F) : F)) ≤ (q + 1) * (Real.exp B * M ^ q) :=
    max_le h_det_norm_lower_bound (house_eval_homogeneous_bound_bivariate_house_mahler_bounds x y hG hB)
  have nonvanishing_log_representation := Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) hle
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_exp, Real.log_pow] at nonvanishing_log_representation
  have q_in_span_2 : (q : ℝ) * Real.log M ≤ q * max (log_house x) (log_house y) :=
    mul_le_mul_of_nonneg_left (log_max_one_abs_le_height x y) (Nat.cast_nonneg q)
  have boolean_component_weight : log_house (eval_two_var_poly G x y) = Real.log (max 1 (house ((eval_two_var_poly G x y : 𝓞 F) : F))) := rfl
  linarith
end bounded_height_framework.height_bound_framework
