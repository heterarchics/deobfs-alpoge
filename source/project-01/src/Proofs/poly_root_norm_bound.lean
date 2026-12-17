module
public import Mathlib

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.base_hypotheses_spectral_sl2_analytic_3

private lemma homogeneous_poly_eval_norm_bound {ι : Type*} [Fintype ι] {p : MvPolynomial ι ℂ} {n : ℕ}
    (hp : p.IsHomogeneous n) (w : ι → ℂ) :
    ‖MvPolynomial.eval w p‖ ≤ (∑ s ∈ p.support, ‖p.coeff s‖) * ‖w‖ ^ n := by
  rw [MvPolynomial.eval_eq, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun s hs => ?_)
  rw [norm_mul]
  gcongr
  have total_coeff_degree : ∑ j ∈ s.support, s j = n := by
    rw [← hp (MvPolynomial.mem_support_iff.mp hs), Finsupp.weight_apply]
    simp [Finsupp.sum]
  rw [← total_coeff_degree, ← Finset.prod_pow_eq_pow_sum, norm_prod]
  refine Finset.prod_le_prod₀ (fun j _ => norm_nonneg (w j ^ s j)) fun j _ => ?_
  rw [norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm w j) _

theorem root_magnitude_bound_by_norm {ι : Type*} [Fintype ι] (m : ℕ) (Q : ℕ → MvPolynomial ι ℂ)
    (hQ : ∀ i, (Q i).IsHomogeneous i) : ∃ C : ℝ, ∀ (w : ι → ℂ) (z : ℂ),
      z ^ m + ∑ i ∈ Finset.range m, MvPolynomial.eval w (Q (m - i)) * z ^ i = 0 → ‖z‖ ≤ C * ‖w‖ := by
  set B : ℕ → ℝ := fun j => ∑ s ∈ (Q j).support, ‖(Q j).coeff s‖
  have hB0 : ∀ j, 0 ≤ B j := fun j => Finset.sum_nonneg fun _ _ => norm_nonneg _
  set S := ∑ i ∈ Finset.range m, B (m - i) with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun j _ => hB0 _
  refine ⟨1 + S, fun w z hz => ?_⟩
  by_contra hlt
  rw [not_le] at hlt
  have hW : 0 ≤ ‖w‖ := norm_nonneg _
  have hR : 0 < ‖z‖ := lt_of_le_of_lt (by positivity) hlt
  have spectrum_map_comp_4 : 1 ≤ 1 + S := by linarith
  have obtain_decomp : ‖z‖ ^ m ≤ ∑ i ∈ Finset.range m, B (m - i) * ‖w‖ ^ (m - i) * ‖z‖ ^ i := by
    have h : z ^ m = -∑ i ∈ Finset.range m, MvPolynomial.eval w (Q (m - i)) * z ^ i :=
      eq_neg_of_add_eq_zero_left hz
    calc ‖z‖ ^ m = ‖z ^ m‖ := (norm_pow z m).symm
      _ = ‖∑ i ∈ Finset.range m, MvPolynomial.eval w (Q (m - i)) * z ^ i‖ := by rw [h, norm_neg]
      _ ≤ ∑ i ∈ Finset.range m, ‖MvPolynomial.eval w (Q (m - i)) * z ^ i‖ := norm_sum_le _ _
      _ ≤ _ := Finset.sum_le_sum fun i _ => by
          rw [norm_mul, norm_pow]
          exact mul_le_mul_of_nonneg_right (homogeneous_poly_eval_norm_bound (hQ _) w) (by positivity)
  have log_height_bound_2 : ∀ i ∈ Finset.range m,
      (1 + S) * (B (m - i) * ‖w‖ ^ (m - i) * ‖z‖ ^ i) ≤ B (m - i) * ‖z‖ ^ m := by
    intro i hi
    have hi' : i < m := Finset.mem_range.mp hi
    have h1 : (1 + S) * ‖w‖ ^ (m - i) ≤ ‖z‖ ^ (m - i) := by
      calc (1 + S) * ‖w‖ ^ (m - i) ≤ (1 + S) ^ (m - i) * ‖w‖ ^ (m - i) :=
            mul_le_mul_of_nonneg_right (le_self_pow₀ spectrum_map_comp_4 (by omega)) (pow_nonneg hW _)
        _ = ((1 + S) * ‖w‖) ^ (m - i) := (mul_pow _ _ _).symm
        _ ≤ ‖z‖ ^ (m - i) := pow_le_pow_left₀ (by positivity) hlt.le _
    calc (1 + S) * (B (m - i) * ‖w‖ ^ (m - i) * ‖z‖ ^ i)
        = B (m - i) * ((1 + S) * ‖w‖ ^ (m - i)) * ‖z‖ ^ i := by ring
      _ ≤ B (m - i) * ‖z‖ ^ (m - i) * ‖z‖ ^ i := by gcongr
      _ = B (m - i) * ‖z‖ ^ m := by rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hi'.le]
  have hpos : 0 < ‖z‖ ^ m := pow_pos hR m
  have key : (1 + S) * ‖z‖ ^ m ≤ S * ‖z‖ ^ m := by
    calc (1 + S) * ‖z‖ ^ m
        ≤ (1 + S) * ∑ i ∈ Finset.range m, B (m - i) * ‖w‖ ^ (m - i) * ‖z‖ ^ i := by gcongr
      _ = ∑ i ∈ Finset.range m, (1 + S) * (B (m - i) * ‖w‖ ^ (m - i) * ‖z‖ ^ i) := Finset.mul_sum _ _ _
      _ ≤ ∑ i ∈ Finset.range m, B (m - i) * ‖z‖ ^ m := Finset.sum_le_sum log_height_bound_2
      _ = S * ‖z‖ ^ m := by rw [hS, Finset.sum_mul]
  nlinarith

end bounded_height_framework_2.base_hypotheses_spectral_sl2_analytic_3
