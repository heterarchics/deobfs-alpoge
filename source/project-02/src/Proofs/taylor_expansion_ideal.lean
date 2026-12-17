import Proofs.hensel_dvr_implications

noncomputable section

open MvPolynomial

namespace bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main.weight_filtration

variable {A : Type*} [CommRing A]

private lemma eval_pderiv_mul_X (ξ : Fin 3 → A) (p : MvPolynomial (Fin 3) A) (k l : Fin 3) :
    eval ξ (pderiv k (p * X l)) = eval ξ (pderiv k p) * ξ l + if k = l then eval ξ p else 0 := by
  rw [pderiv_mul, pderiv_X]
  by_cases h : k = l
  · subst h; simp
  · simp [h, Ne.symm h]

private lemma sum_u_pderiv_mul_X (ξ u : Fin 3 → A) (p : MvPolynomial (Fin 3) A) (l : Fin 3) :
    ∑ k, u k * eval ξ (pderiv k (p * X l)) =
      (∑ k, u k * eval ξ (pderiv k p)) * ξ l + u l * eval ξ p := by
  simp only [eval_pderiv_mul_X, mul_add, Finset.sum_add_distrib, Finset.sum_mul, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  congr 1
  exact Finset.sum_congr rfl fun k _ => by ring

private lemma double_sum_pderiv_mul_X (ξ u : Fin 3 → A) (p : MvPolynomial (Fin 3) A) (l : Fin 3) :
    ∑ j, ∑ k, u j * u k * eval ξ (pderiv j (pderiv k (p * X l))) =
      (∑ j, ∑ k, u j * u k * eval ξ (pderiv j (pderiv k p))) * ξ l +
        2 * u l * ∑ k, u k * eval ξ (pderiv k p) := by
  have h : ∀ j k, eval ξ (pderiv j (pderiv k (p * X l))) =
      eval ξ (pderiv j (pderiv k p)) * ξ l + (if j = l then eval ξ (pderiv k p) else 0) +
        (if k = l then eval ξ (pderiv j p) else 0) := by
    intro j k
    simp only [pderiv_mul, pderiv_X, Pi.single_apply, map_add]
    split_ifs <;> subst_vars <;> simp_all
  simp only [h]
  fin_cases l <;> simp [Fin.sum_univ_three] <;> ring

theorem eval_linear_approx_mod_s (p : MvPolynomial (Fin 3) A) (ξ u : Fin 3 → A) (s : A) :
    eval (ξ + s • u) p - eval ξ p ∈ Ideal.span {s} := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    rw [map_add, map_add, add_sub_add_comm]
    exact add_mem hp hq
  | mul_X p j hp =>
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 hp
    refine Ideal.mem_span_singleton'.2 ⟨c * (ξ j + s * u j) + eval ξ p * u j, ?_⟩
    have hj : (ξ + s • u) j = ξ j + s * u j := rfl
    simp only [map_mul, eval_X, hj]
    linear_combination (ξ j + s * u j) * hc

theorem eval_quadratic_approx_mod_s_sq (p : MvPolynomial (Fin 3) A) (ξ u : Fin 3 → A) (s : A) :
    eval (ξ + s • u) p - eval ξ p - s * ∑ k, u k * eval ξ (pderiv k p) ∈ Ideal.span {s ^ 2} := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    have e : eval (ξ + s • u) (p + q) - eval ξ (p + q) - s * ∑ k, u k * eval ξ (pderiv k (p + q)) =
        (eval (ξ + s • u) p - eval ξ p - s * ∑ k, u k * eval ξ (pderiv k p)) +
          (eval (ξ + s • u) q - eval ξ q - s * ∑ k, u k * eval ξ (pderiv k q)) := by
      simp only [map_add, mul_add, Finset.sum_add_distrib]; ring
    rw [e]; exact add_mem hp hq
  | mul_X p j hp =>
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 hp
    obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.1 (eval_linear_approx_mod_s p ξ u s)
    refine Ideal.mem_span_singleton'.2 ⟨c * ξ j + u j * d, ?_⟩
    rw [sum_u_pderiv_mul_X]
    have hj : (ξ + s • u) j = ξ j + s * u j := rfl
    simp only [map_mul, eval_X, hj]
    linear_combination (ξ j) * hc + (s * u j) * hd

theorem eval_cubic_approx_mod_s_cube (p : MvPolynomial (Fin 3) A) (ξ u : Fin 3 → A) (s : A) :
    2 * eval (ξ + s • u) p - 2 * eval ξ p - 2 * s * ∑ k, u k * eval ξ (pderiv k p)
      - s ^ 2 * ∑ j, ∑ k, u j * u k * eval ξ (pderiv j (pderiv k p)) ∈ Ideal.span {s ^ 3} := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    have e : 2 * eval (ξ + s • u) (p + q) - 2 * eval ξ (p + q) -
          2 * s * ∑ k, u k * eval ξ (pderiv k (p + q)) -
          s ^ 2 * ∑ j, ∑ k, u j * u k * eval ξ (pderiv j (pderiv k (p + q))) =
        (2 * eval (ξ + s • u) p - 2 * eval ξ p - 2 * s * ∑ k, u k * eval ξ (pderiv k p)
          - s ^ 2 * ∑ j, ∑ k, u j * u k * eval ξ (pderiv j (pderiv k p))) +
        (2 * eval (ξ + s • u) q - 2 * eval ξ q - 2 * s * ∑ k, u k * eval ξ (pderiv k q)
          - s ^ 2 * ∑ j, ∑ k, u j * u k * eval ξ (pderiv j (pderiv k q))) := by
      simp only [map_add, mul_add, Finset.sum_add_distrib]; ring
    rw [e]; exact add_mem hp hq
  | mul_X p j hp =>
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 hp
    obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.1 (eval_quadratic_approx_mod_s_sq p ξ u s)
    refine Ideal.mem_span_singleton'.2 ⟨c * ξ j + 2 * u j * d, ?_⟩
    rw [sum_u_pderiv_mul_X, double_sum_pderiv_mul_X]
    have hj : (ξ + s • u) j = ξ j + s * u j := rfl
    simp only [map_mul, eval_X, hj]
    linear_combination (ξ j) * hc + (2 * s * u j) * hd

end bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main.weight_filtration
