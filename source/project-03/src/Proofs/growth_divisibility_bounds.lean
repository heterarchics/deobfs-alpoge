module
public import Proofs.graded_reduction_bound

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations.simultaneous_vanishing_lift

open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.bounded_integral_presentation Fintype
open scoped Nat TensorProduct

private lemma pow_le_G_of_le_B {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {x k : ℕ} (hk : k ≤ x + 2) : (x + 2) ^ k ≤ G x :=
  (Nat.pow_le_pow_right (by omega) hk).trans (hG.2 x)

private lemma linear_lower_bound_from_growth {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (x : ℕ) : 2 * x + 2 ≤ G x :=
  le_trans (by nlinarith) (pow_le_G_of_le_B hG (x := x) (k := 2) (by omega))

private lemma quadratic_cubic_lower_bound_from_growth {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (x : ℕ) : 2 * x ^ 2 ≤ G x ∧ x ^ 3 ≤ G x := by
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · simp
  · have h := pow_le_G_of_le_B hG (x := x) (k := 3) (by omega)
    exact ⟨le_trans (by nlinarith) h, le_trans (Nat.pow_le_pow_left (by omega) 3) h⟩

private lemma factorial_lower_bound_from_growth {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (x : ℕ) : x ! ≤ G x :=
  (Nat.factorial_le_pow x).trans <| (Nat.pow_le_pow_left (by omega) x).trans <|
    (Nat.pow_le_pow_right (by omega) (by omega : x ≤ x + 2)).trans (hG.2 x)

theorem lifted_growth_divisibility_bound {G G' : ℕ → ℕ} (h_iso : Lift G G') {g s N option_condition rank helper_composition_qt N₀ : ℕ} (hgs : g ≤ s)
    (hN : N ∣ (G s)!) (ht_result : option_condition ∣ (G s)!) (hrank : rank ≤ G s) (group_convolution_form : helper_composition_qt ≤ G s) (hN₀ : N₀ ∣ N) :
    (g + rank) * (helper_composition_qt + 2 + (g - 1)) ≤ G' s ∧
      max (max (bounding_factorial_expression G s N option_condition) (max N₀ N)) ((g + rank) * (helper_composition_qt + 2 + (g - 1)) + s * s) ≤ G' s := by
  obtain ⟨hG, h_iterate_bound_28⟩ := h_iso
  have hle : ∀ x, x ≤ G x := fun x => by have := linear_lower_bound_from_growth hG x; omega
  have is_match_at : ∀ {m n : ℕ}, m ≤ n → G^[m] s ≤ G^[n] s := fun h =>
    Function.monotone_iterate_of_id_le (fun x => hle x) h s
  have z_sub_x_ne_zero : G^[8] s ≤ G' s := (is_match_at (by norm_num)).trans (h_iterate_bound_28 s)
  have boolean_component_weight : 2 * G s + 2 ≤ G^[2] s := linear_lower_bound_from_growth hG (G s)
  have hs : s ≤ G s := hle s
  have hW : (g + rank) * (helper_composition_qt + 2 + (g - 1)) ≤ G^[2] s * G^[2] s :=
    Nat.mul_le_mul (by omega) (by omega)
  have hss : s * s ≤ G^[2] s * G^[2] s := Nat.mul_le_mul (by omega) (by omega)
  have hWs : (g + rank) * (helper_composition_qt + 2 + (g - 1)) + s * s ≤ G^[8] s := by
    have h3 : 2 * G^[2] s ^ 2 ≤ G^[3] s := (quadratic_cubic_lower_bound_from_growth hG (G^[2] s)).1
    calc _ ≤ G^[2] s * G^[2] s + G^[2] s * G^[2] s := Nat.add_le_add hW hss
      _ = 2 * G^[2] s ^ 2 := by ring
      _ ≤ G^[3] s := h3
      _ ≤ G^[8] s := is_match_at (by norm_num)
  have hfac : 0 < (G s)! := Nat.factorial_pos _
  have h_factorial_bound_3 : N ≤ (G s)! := Nat.le_of_dvd hfac hN
  have h_option_le_factorial : option_condition ≤ (G s)! := Nat.le_of_dvd hfac ht_result
  have h_pos_n : 0 < N := Nat.pos_of_ne_zero fun h => by
    subst h; exact hfac.ne' (zero_dvd_iff.1 hN)
  have n0_le_n : N₀ ≤ N := Nat.le_of_dvd h_pos_n hN₀
  have bilinear_form_add_left_pointwise_product_bilinear_shift : (G s)! ≤ G^[7] s := (factorial_lower_bound_from_growth hG (G s)).trans (is_match_at (by norm_num : 2 ≤ 7))
  have hc : G (2 * G (G (2 * G s ^ 2))) ≤ G^[6] s := by
    have h1 : 2 * G s ^ 2 ≤ G^[2] s := (quadratic_cubic_lower_bound_from_growth hG (G s)).1
    have h2 : G (G (2 * G s ^ 2)) ≤ G^[4] s := hG.1 (hG.1 h1)
    have h5 : 2 * G^[4] s ≤ G^[5] s := le_trans (by omega) (linear_lower_bound_from_growth hG (G^[4] s))
    exact hG.1 ((Nat.mul_le_mul_left 2 h2).trans h5)
  have hcf : (G (2 * G (G (2 * G s ^ 2))))! ≤ G^[7] s := (factorial_lower_bound_from_growth hG _).trans (hG.1 hc)
  have h_main_bound_3 : bounding_factorial_expression G s N option_condition ≤ G^[8] s := by
    have hy : G^[7] s ^ 3 ≤ G^[8] s := (quadratic_cubic_lower_bound_from_growth hG (G^[7] s)).2
    calc bounding_factorial_expression G s N option_condition ≤ G^[7] s * G^[7] s * G^[7] s := by
          unfold bounding_factorial_expression
          exact Nat.mul_le_mul (Nat.mul_le_mul (h_factorial_bound_3.trans bilinear_form_add_left_pointwise_product_bilinear_shift) (h_option_le_factorial.trans bilinear_form_add_left_pointwise_product_bilinear_shift)) hcf
      _ = G^[7] s ^ 3 := by ring
      _ ≤ G^[8] s := hy
  have h_factorial_le_iter : (G s)! ≤ G^[8] s := bilinear_form_add_left_pointwise_product_bilinear_shift.trans (is_match_at (by norm_num))
  refine ⟨(le_trans (Nat.le_add_right _ _) hWs).trans z_sub_x_ne_zero, ?_⟩
  exact (max_le (max_le h_main_bound_3 (max_le (n0_le_n.trans (h_factorial_bound_3.trans h_factorial_le_iter)) (h_factorial_bound_3.trans h_factorial_le_iter))) hWs).trans z_sub_x_ne_zero

end bounded_height_framework.gaussian_theta_transformations.simultaneous_vanishing_lift
