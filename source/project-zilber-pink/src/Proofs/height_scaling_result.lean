module
public import Proofs.separable_polynomial_height_bounds

@[expose] public section

noncomputable section
namespace bounded_height_framework.height_bound_conjectures.Frame.measure_minkowski_constructions
open Polynomial NumberField Height Module bounded_height_framework.height_bound_conjectures.Frame

namespace frame_height_fundamental

theorem logHeight_scales_by_finite_rank (hB : log_height_scaling_frame_height_scaling) (F L : Type) [Field F] [NumberField F] [Field L]
    [NumberField L] [Algebra F L] (x : F) :
    logHeight₁ (algebraMap F L x) = finrank F L * logHeight₁ x := by
  rw [logHeight₁_eq_logHeight, logHeight₁_eq_logHeight, ← hB F L ![x, 1]]
  congr 1
  funext i
  fin_cases i <;> simp

theorem polynomial_height_nonneg {F : Type} [Field F] [NumberField F] (g : F[X]) : 0 ≤ frame_height g :=
  div_nonneg (logHeight_nonneg _) (Nat.cast_nonneg _)

theorem product_eval_at_root_is_zero {L : Type} [Field L] {M : ℕ} (e : Fin M → L) (i : Fin M) :
    (∏ j, (X - C (e j))).eval (e i) = 0 := by
  rw [eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)

end frame_height_fundamental

open frame_height_fundamental in
theorem main_theorem : frame_height_fundamental := by
  intro hS hC hB hM hE M hM3
  obtain ⟨A', hA'⟩ := hS M hM3
  set B := max A' 0
  have hB0 : 0 ≤ B := le_max_right _ _
  have hAB : A' ≤ B := le_max_left _ _
  refine ⟨M * B + M * Real.log 2 + B + 1, ?_⟩
  intro F _ _ f h_nat_degree_bound_3 total_coeff_degree hsep h0 h1 η hη h_cc_nonzero eta_le_one_2
  subst total_coeff_degree
  obtain ⟨L, _, _, _, e, he, hfe⟩ := hE F f h_nat_degree_bound_3 hsep
  set k : ℕ := finrank F L with hk
  have : FiniteDimensional F L := Module.Finite.of_restrictScalars_finite ℚ F L
  have h_k_pos : (0 : ℝ) < k := by exact_mod_cast Module.finrank_pos
  have tower_degree_lower_bound : (finrank ℚ L : ℝ) = finrank ℚ F * k := by
    rw [hk, ← Module.finrank_mul_finrank ℚ F L]; push_cast; ring
  have h_eta_nonneg_4 : 0 ≤ η := (polynomial_height_nonneg f).trans hη
  have hd : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  have h_log_two_nonneg : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  have h_degree_nonneg_2 : (0 : ℝ) ≤ f.natDegree := Nat.cast_nonneg _
  have complex_sign_to_zmod2 : ∀ x : F, (∏ j, (X - C (e j))).eval (algebraMap F L x) = algebraMap F L (f.eval x) := by
    intro x; rw [← hfe, eval_map_apply]
  have bounded_integral_power_and_root : ∀ x : F, f.eval x ≠ 0 → ∀ j, e j ≠ algebraMap F L x := by
    intro x hx j hj
    have := product_eval_at_root_is_zero e j
    rw [hj, complex_sign_to_zmod2] at this
    exact hx ((map_eq_zero_iff _ (algebraMap F L).injective).1 this)
  have h_approx_cond_3 : frame_height (∏ j, (X - C (e j))) ≤ k * η := by
    rw [← hfe, (hM F L).1]; exact mul_le_mul_of_nonneg_left hη h_k_pos.le
  have existence_special_eigenvector : ∀ t : F, frame_height_of_polynomial_at_point (∏ j, (X - C (e j))) (algebraMap F L t) = k * frame_height_of_polynomial_at_point f t := by
    intro t; rw [← hfe, (hM F L).2]
  have h_height_bound_30 : frame_height_of_polynomial_at_point (∏ j, (X - C (e j))) 0 ≤ k * η := by
    rw [← map_zero (algebraMap F L), existence_special_eigenvector]; exact mul_le_mul_of_nonneg_left h_cc_nonzero h_k_pos.le
  have frame_height_bound : frame_height_of_polynomial_at_point (∏ j, (X - C (e j))) 1 ≤ k * η := by
    rw [← map_one (algebraMap F L), existence_special_eigenvector]; exact mul_le_mul_of_nonneg_left eta_le_one_2 h_k_pos.le
  have he0 : ∀ j, e j ≠ 0 := fun j => by simpa using bounded_integral_power_and_root 0 h0 j
  have he1 : ∀ j, e j ≠ 1 := fun j => by simpa using bounded_integral_power_and_root 1 h1 j
  obtain ⟨hroots, h_roots⟩ := hA' L e he he0 he1 (k * η) h_approx_cond_3 h_height_bound_30 frame_height_bound
  constructor
  · intro i
    have hci := hC L e i
    rw [← hfe, coeff_map, logHeight_scales_by_finite_rank hB] at hci
    have hsum : ∑ j, logHeight₁ (e j) ≤ f.natDegree * (A' * (finrank ℚ L + k * η)) := by
      calc ∑ j, logHeight₁ (e j) ≤ ∑ _j : Fin f.natDegree, A' * (finrank ℚ L + k * η) :=
            Finset.sum_le_sum fun j _ => hroots j
        _ = _ := by simp
    have log_bound_2 : k * logHeight₁ (f.coeff i) ≤
        k * (f.natDegree * A' * (finrank ℚ F + η) + f.natDegree * finrank ℚ F * Real.log 2) := by
      rw [tower_degree_lower_bound] at hci hsum
      linarith
    have hc := le_of_mul_le_mul_left log_bound_2 h_k_pos
    have hx : 0 ≤ (finrank ℚ F : ℝ) + η := by linarith
    have h_coeff_eq_15 : f.natDegree * A' * (finrank ℚ F + η) ≤ f.natDegree * B * (finrank ℚ F + η) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hAB h_degree_nonneg_2) hx
    have h2' : f.natDegree * finrank ℚ F * Real.log 2 ≤ f.natDegree * Real.log 2 * (finrank ℚ F + η) := by
      nlinarith [mul_nonneg h_degree_nonneg_2 h_log_two_nonneg]
    nlinarith [mul_nonneg (add_nonneg hB0 zero_le_one) hx]
  · intro t ht
    have h := h_roots (algebraMap F L t) (bounded_integral_power_and_root t ht)
    rw [logHeight_scales_by_finite_rank hB, existence_special_eigenvector, tower_degree_lower_bound] at h
    have log_bound_2 : k * logHeight₁ t ≤ k * (A' * (finrank ℚ F + η + frame_height_of_polynomial_at_point f t)) := by linarith
    have hc := le_of_mul_le_mul_left log_bound_2 h_k_pos
    have hx : 0 ≤ (finrank ℚ F : ℝ) + η + frame_height_of_polynomial_at_point f t := by
      linarith [polynomial_height_nonneg (inverse_taylor_reversed f t), show frame_height_of_polynomial_at_point f t = frame_height (inverse_taylor_reversed f t) from rfl]
    have hBA : A' ≤ f.natDegree * B + f.natDegree * Real.log 2 + B + 1 := by
      nlinarith [mul_nonneg h_degree_nonneg_2 hB0, mul_nonneg h_degree_nonneg_2 h_log_two_nonneg]
    exact hc.trans (mul_le_mul_of_nonneg_right hBA hx)

end bounded_height_framework.height_bound_conjectures.Frame.measure_minkowski_constructions
