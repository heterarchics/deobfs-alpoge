module
public import Proofs.integral_criterion_algebra_homs

public section

namespace bounded_height_framework_2.gaussian_theta_transformations

open Polynomial

private theorem product_distance_lower_bound (ε : ℝ) (hε : 0 ≤ ε) (z : ℂ) (s : Multiset ℂ)
    (hs : ∀ ρ ∈ s, ε ≤ ‖z - ρ‖) :
    ε ^ Multiset.card s ≤ ‖(s.map fun ρ => z - ρ).prod‖ := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.card_cons, Multiset.map_cons, Multiset.prod_cons, norm_mul, pow_succ']
    exact mul_le_mul (hs a (Multiset.mem_cons_self a s))
      (ih fun ρ hρ => hs ρ (Multiset.mem_cons_of_mem hρ)) (pow_nonneg hε _) (norm_nonneg _)

private theorem monic_eval_as_product (p : ℂ[X]) (hp : p.Monic) (z : ℂ) :
    p.eval z = (p.roots.map fun ρ => z - ρ).prod := by
  have h := prod_multiset_X_sub_C_of_monic_of_roots_card_eq hp
    IsAlgClosed.card_roots_eq_natDegree
  calc p.eval z = ((p.roots.map fun a => X - C a).prod).eval z := by rw [h]
    _ = (p.roots.map fun ρ => z - ρ).prod := by
      rw [eval_multiset_prod, Multiset.map_map]
      simp only [Function.comp_def, eval_sub, eval_X, eval_C]

private theorem eval_norm_upper_bound (p : ℂ[X]) (n : ℕ) (hn : p.natDegree ≤ n) (δ : ℝ)
    (hc : ∀ i, ‖p.coeff i‖ ≤ δ) (z : ℂ) :
    ‖p.eval z‖ ≤ δ * ∑ i ∈ Finset.range (n + 1), ‖z‖ ^ i := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hn), Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_right (hc i) (pow_nonneg (norm_nonneg _) _)

theorem roots_continuous_in_coefficients_gaussian_theta_transformations_2 : roots_continuous_in_coefficients_gaussian_theta_transformations_3 := by
  intro q _ z hz ε hε
  have hS0 : 0 ≤ ∑ i ∈ Finset.range (q.natDegree + 1), ‖z‖ ^ i :=
    Finset.sum_nonneg fun i _ => pow_nonneg (norm_nonneg _) _
  refine ⟨ε ^ q.natDegree / (1 + ∑ i ∈ Finset.range (q.natDegree + 1), ‖z‖ ^ i),
    div_pos (pow_pos hε _) (by linarith), ?_⟩
  intro q' hq' total_coeff_degree hc
  by_contra hno
  push Not at hno
  have h_integrable_10 : ∀ ρ ∈ q'.roots, ε ≤ ‖z - ρ‖ := by
    intro ρ hρ
    rw [norm_sub_rev]
    exact hno ρ ((mem_roots hq'.ne_zero).1 hρ)
  have ideal_restriction_norm_bound : ε ^ q.natDegree ≤ ‖q'.eval z‖ := by
    rw [monic_eval_as_product q' hq' z, ← total_coeff_degree, ← IsAlgClosed.card_roots_eq_natDegree]
    exact product_distance_lower_bound ε hε.le z _ h_integrable_10
  have homogeneous_poly_norm_bound_variety_ideal_tools : ‖q'.eval z‖ ≤ ε ^ q.natDegree /
      (1 + ∑ i ∈ Finset.range (q.natDegree + 1), ‖z‖ ^ i) *
      ∑ i ∈ Finset.range (q.natDegree + 1), ‖z‖ ^ i := by
    have hdiff : q'.eval z = (q' - q).eval z := by rw [eval_sub, hz.eq_zero, sub_zero]
    rw [hdiff]
    refine eval_norm_upper_bound _ _ ?_ _ (fun i => ?_) z
    · exact (natDegree_sub_le _ _).trans (by rw [total_coeff_degree, max_self])
    · rw [coeff_sub]
      exact (hc i).le
  have hlt : ε ^ q.natDegree / (1 + ∑ i ∈ Finset.range (q.natDegree + 1), ‖z‖ ^ i) *
      ∑ i ∈ Finset.range (q.natDegree + 1), ‖z‖ ^ i < ε ^ q.natDegree := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
    nlinarith [pow_pos hε q.natDegree]
  linarith

end bounded_height_framework_2.gaussian_theta_transformations
