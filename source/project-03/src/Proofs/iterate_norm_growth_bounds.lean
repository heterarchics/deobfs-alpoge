import Proofs.matrix_entry_complexity
import Proofs.fast_growing_iterate_bounds

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations.single_map_equivalence_data.lift_implies_another_property

open MvPolynomial Matrix bounded_height_framework.gaussian_theta_transformations bounded_height_framework.gaussian_theta_transformations.single_map_equivalence_data matrix_quadratic_forms multivariable_power_series_bounds ring_automorphism_lifting.K bounded_height_framework.V.algebraic_independence_bounding
open scoped Nat

variable {g M s D : ℕ}

section step_finite_decomposition
variable {G : ℕ → ℕ} {b : ℕ}

private theorem add_le' (h : good_function_structure_probabilistic_independence_bounds G) {i j x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[j] b) :
    x + y ≤ G^[max i j + 1] b :=
  h.norm_add_le_of_le_padic_norm_bounds_and_embeddings (h.up hx (le_max_left i j)) (h.up hy (le_max_right i j))

private theorem mul_le' (h : good_function_structure_probabilistic_independence_bounds G) {i j x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[j] b) :
    x * y ≤ G^[max i j + 1] b :=
  h.dual_scalar_mul_le (h.up hx (le_max_left i j)) (h.up hy (le_max_right i j))

private theorem iterate_pow_le (h : good_function_structure_probabilistic_independence_bounds G) {i j x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[j] b) :
    x ^ y ≤ G^[max i j + 1] b :=
  h.two_pow_q_le_C (h.up hx (le_max_left i j)) (h.up hy (le_max_right i j))

theorem tower_ninety_nine_bounds (h : good_function_structure_probabilistic_independence_bounds G) (hg : g ≤ b) (hM : M ≤ b) :
    (M ^ g * M ^ g) ^ g ≤ G^[99] b ∧ complexity_bound_g g ≤ G^[99] b ∧
      g ! * (M * 12 ^ (4 * (g + 1)! * g)) ^ g ≤ G^[99] b := by
  have hg0 : g ≤ G^[0] b := by rw [Function.iterate_zero_apply]; exact hg
  have omega1_relation : M ≤ G^[0] b := by rw [Function.iterate_zero_apply]; exact hM
  have hc : ∀ c ≤ 1000, c ≤ G^[2] b := fun c hc => hc.trans (h.thousand_le_double_iterate b)
  have hσ := (sym2_card_le_g_sq g).trans (mul_le' h hg0 hg0)
  have hMg := iterate_pow_le h omega1_relation hg0
  have hK := mul_le' h (hc 4 (by norm_num)) (h.factorial_le_iterate_succ_iterate_growth_coefficient (add_le' h hg0 (hc 1 (by norm_num))))
  have h12 := iterate_pow_le h (hc 12 (by norm_num)) (mul_le' h hK hg0)
  have ha := iterate_pow_le h (mul_le' h hMg hMg) hg0
  have hb : complexity_bound_g g ≤ _ := add_le' h (mul_le' h hg0 (add_le' h (add_le' h (hc 1 (by norm_num))
    (mul_le' h (hc 2 (by norm_num)) hg0)) hσ)) (h.factorial_le_iterate_succ_iterate_growth_coefficient hg0)
  have hd := mul_le' h (h.factorial_le_iterate_succ_iterate_growth_coefficient hg0) (iterate_pow_le h (mul_le' h omega1_relation h12) hg0)
  exact ⟨h.up ha (by norm_num), h.up hb (by norm_num), h.up hd (by norm_num)⟩

theorem extended_tower_ninety_nine_bounds (h : good_function_structure_probabilistic_independence_bounds G) (hg : g ≤ b) (hM : M ≤ b) (hs : s ≤ b) (hD : D ≤ b) :
    ((M ^ g * M ^ g) * (M ^ g * M ^ g)) ^ s * (s * (M ^ g * M ^ g) ^ g * g) ^ D ≤ G^[99] b ∧
      s * (complexity_bound_g_D g D + Fintype.card (Sym2 (Fin g))) ≤ G^[99] b ∧
      ((g + 1) ^ D * ((g ! * (M * 12 ^ (4 * (g + 1)! * g)) ^ g) ^ D *
        (2 ^ D * ((M * D + 1) ^ D * 12 ^ (4 * (g + 1)! * g)) ^ 2))) ^ s ≤ G^[99] b := by
  have hg0 : g ≤ G^[0] b := by rw [Function.iterate_zero_apply]; exact hg
  have omega1_relation : M ≤ G^[0] b := by rw [Function.iterate_zero_apply]; exact hM
  have hs0 : s ≤ G^[0] b := by rw [Function.iterate_zero_apply]; exact hs
  have hD0 : D ≤ G^[0] b := by rw [Function.iterate_zero_apply]; exact hD
  have hc : ∀ c ≤ 1000, c ≤ G^[2] b := fun c hc => hc.trans (h.thousand_le_double_iterate b)
  have hσ := (sym2_card_le_g_sq g).trans (mul_le' h hg0 hg0)
  have hMg := iterate_pow_le h omega1_relation hg0
  have m_le_m_sq := mul_le' h hMg hMg
  have hK := mul_le' h (hc 4 (by norm_num)) (h.factorial_le_iterate_succ_iterate_growth_coefficient (add_le' h hg0 (hc 1 (by norm_num))))
  have h12 := iterate_pow_le h (hc 12 (by norm_num)) (mul_le' h hK hg0)
  have h_validity : complexity_bound_g g ≤ G^[7] b := by
    exact add_le' h (mul_le' h hg0 (add_le' h (add_le' h (hc 1 (by norm_num)) (mul_le' h (hc 2 (by norm_num)) hg0))
      hσ)) (h.factorial_le_iterate_succ_iterate_growth_coefficient hg0)
  have hg1 := add_le' h hg0 (hc 1 (by norm_num))
  have h_n_ne_zero := mul_le' h (h.factorial_le_iterate_succ_iterate_growth_coefficient hg0) (iterate_pow_le h (mul_le' h omega1_relation h12) hg0)
  have ha := mul_le' h (iterate_pow_le h (mul_le' h m_le_m_sq m_le_m_sq) hs0) (iterate_pow_le h (mul_le' h (mul_le' h hs0
    (iterate_pow_le h m_le_m_sq hg0)) hg0) hD0)
  have hf : complexity_bound_g_D g D ≤ _ := add_le' h (add_le' h (add_le' h (mul_le' h hD0 (add_le' h h_validity hσ))
      (add_le' h (add_le' h (mul_le' h (hc 2 (by norm_num)) (add_le' h hD0 (mul_le' h (hc 2 (by norm_num)) hg0))) hσ)
        (h.two_pow_le_next_iterate hD0))) hσ) (iterate_pow_le h hg1 hD0)
  have hb := mul_le' h hs0 (add_le' h hf hσ)
  have hd := iterate_pow_le h (mul_le' h (iterate_pow_le h hg1 hD0) (mul_le' h (iterate_pow_le h h_n_ne_zero hD0)
      (mul_le' h (h.two_pow_le_next_iterate hD0) (iterate_pow_le h (mul_le' h (iterate_pow_le h (add_le' h (mul_le' h omega1_relation hD0)
        (hc 1 (by norm_num))) hD0) h12) (hc 2 (by norm_num)))))) hs0
  exact ⟨h.up ha (by norm_num), h.up hb (by norm_num), h.up hd (by norm_num)⟩

end step_finite_decomposition

theorem card_fin_to_matrix_bound : Fintype.card (Fin g → even_indexed_pair_type g M) ≤ (M ^ g * M ^ g) ^ g := by
  rw [Fintype.card_fun, Fintype.card_fin]
  exact Nat.pow_le_pow_left ((Fintype.card_subtype_le _).trans_eq (by simp [Fintype.card_prod, Fintype.card_fun])) g

theorem card_product_type_bound : Fintype.card ((Fin s → derivation_rank_kernel_structure g M × derivation_rank_kernel_structure g M) ×
    (Fin D → Fin s × (Fin g → even_indexed_pair_type g M) × Fin g)) ≤
    ((M ^ g * M ^ g) * (M ^ g * M ^ g)) ^ s * (s * (M ^ g * M ^ g) ^ g * g) ^ D := by
  have hE : Nat.card (even_indexed_pair_type g M) ≤ M ^ g * M ^ g := by
    rw [Nat.card_eq_fintype_card]
    exact (Fintype.card_subtype_le _).trans_eq (by simp [Fintype.card_prod, Fintype.card_fun])
  rw [← Nat.card_eq_fintype_card]
  simp only [Nat.card_prod, Nat.card_fun, Nat.card_fin]
  rw [show s * (M ^ g * M ^ g) ^ g * g = s * ((M ^ g * M ^ g) ^ g * g) by ring]
  gcongr

theorem scalar_matrix_determinant_identity (τ : Matrix (Fin g) (Fin g) ℂ) (E : Fin g → even_indexed_pair_type g M) :
    (M : ℂ) ^ g * evaluated_family M τ E = (of fun i k => (M : ℂ) * eval_even_pair τ (E i) k).det := by
  have e : (of fun i k => (M : ℂ) * eval_even_pair τ (E i) k) = (M : ℂ) • of fun i k => eval_even_pair τ (E i) k := by
    ext i k
    rfl
  rw [e, det_smul, Fintype.card_fin]
  rfl

theorem lift_dominates_opaque_bound {G G' : ℕ → ℕ} (hG : Lift G G') (hM : 0 < M) :
    bounded_nonvanishing_structure M (evaluated_family (g := g) M) (M ^ g) (G' (g + M)) := by
  obtain ⟨h1, h2, h3⟩ := tower_ninety_nine_bounds hG.1 (b := g + M) (Nat.le_add_right g M) (Nat.le_add_left M g)
  refine ⟨pow_pos hM g, ?_, fun E => ?_, fun Ω _ sym_implies E => ?_⟩
  · exact (Fintype.card_congr' rfl).trans_le (card_fin_to_matrix_bound.trans (h1.trans (hG.2 _)))
  · have h := bounded_order_power_series_expansion.det (H := {ξ | symmetric_positive_definite_imaginary (scaled_symmetric_matrix M ξ)}) (A := 1 + 2 * g)
      (F := fun ξ => of fun i k => (M : ℂ) * eval_even_pair (scaled_symmetric_matrix M ξ) (E i) k) fun i k => linear_form_bound_step (E i) k
    rw [Fintype.card_fin] at h
    refine (h.mono (h2.trans (hG.2 _))).congr fun ξ _ => ?_
    rw [Nat.cast_pow, scalar_matrix_determinant_identity]
  · rw [Nat.cast_pow, scalar_matrix_determinant_identity]
    refine (matrix_determinant_norm_bound_padic_norm_bounds_and_embeddings _ fun i k => norm_bound_linear_map_norm_growth_and_determinant_bounds (K := 4 * (g + 1)!) (by positivity) sym_implies _ _).trans ?_
    exact_mod_cast h3.trans (hG.2 _)

theorem lift_dominates_extended_bound (hH : theta_shifted_eval) {G G' : ℕ → ℕ} (hG : Lift G G') (hM : 0 < M) :
    bounded_nonvanishing_structure M (fun τ => product_over_groups (g := g) (M := M) (s := s) (D := D) τ) (M ^ (g * D))
      (G' (g + M + s + D)) := by
  obtain ⟨h1, h2, h3⟩ := extended_tower_ninety_nine_bounds hG.1 (g := g) (M := M) (s := s) (D := D) (b := g + M + s + D) (by omega) (by omega) (by omega) (by omega)
  refine ⟨pow_pos hM _, ?_, fun q => ?_, fun Ω pow_pos_hm sym_implies q => ?_⟩
  · exact (Fintype.card_congr' rfl).trans_le (card_product_type_bound.trans (h1.trans (hG.2 _)))
  · have h := bounded_order_power_series_expansion.finset_prod_x (H := {ξ | symmetric_positive_definite_imaginary (scaled_symmetric_matrix M ξ)}) (s := Finset.univ) fun j _ => product_form_bound q j
    rw [Finset.card_univ, Fintype.card_fin] at h
    refine (h.mono (h2.trans (hG.2 _))).congr fun ξ hξ => ?_
    rw [Nat.cast_pow, matrix_power_times_product_identity hH hξ]
  · rw [Nat.cast_pow, matrix_power_times_product_identity hH pow_pos_hm, norm_prod]
    calc ∏ j, ‖matrix_entry_expansion q j Ω‖ ≤ ∏ _j : Fin s, ((g : ℝ) + 1) ^ D * ((g ! * ((M : ℝ) * 12 ^ (4 * (g + 1)! * g)) ^ g) ^ D *
          (2 ^ D * (((M : ℝ) * D + 1) ^ D * 12 ^ (4 * (g + 1)! * g)) ^ 2)) := by
          gcongr with j
          exact norm_bound_product_component hM (by positivity) (by exact_mod_cast sym_implies) q j
      _ ≤ _ := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          exact_mod_cast h3.trans (hG.2 _)

end bounded_height_framework.gaussian_theta_transformations.single_map_equivalence_data.lift_implies_another_property

namespace bounded_height_framework.gaussian_theta_transformations.single_map_equivalence_data

open bounded_height_framework.gaussian_theta_transformations.single_map_equivalence_data.lift_implies_another_property

theorem tower_instance : lift_implies_another_property := fun hH _ _ hG _ _ hM =>
  ⟨lift_dominates_opaque_bound hG hM, fun _ _ => lift_dominates_extended_bound hH hG hM⟩

end bounded_height_framework.gaussian_theta_transformations.single_map_equivalence_data
