import Proofs.diophantine_approximation_transfer

namespace bounded_height_framework_2.V.four_distinct_indices
open MvPolynomial NumberField diophantine_approximation_height_bounds Height bounded_height_framework_2.V.primcodable_structure bounded_height_framework_2.One
open Fintype (card)

namespace height_and_growth_bounds

theorem ht_eq_logHeight (q : ℚ) : ht q = logHeight₁ q := by
  simp [ht, Module.finrank_self]

theorem n_le_opaque_fn (h n : ℕ) : n ≤ is_scalar_tower_map h n := by
  induction h with
  | zero => exact le_rfl
  | succ h ih => exact ih.trans Nat.lt_two_pow_self.le

theorem bounded_algebraic_dependence_degree_monotone {σ F : Type} [CommRing F] {e e' : ℕ} {t : σ → F} (h : has_small_degree_annihilator e t) (he : e ≤ e') :
    has_small_degree_annihilator e' t := by
  obtain ⟨H, hH, ⟨hd, hc⟩, hz⟩ := h
  exact ⟨H, hH, ⟨hd.trans he, hc.trans (Nat.pow_le_pow_right two_pos he)⟩, hz⟩

theorem one_if_vanishing {σ F : Type} [CommRing F] {t : σ → F} {s : σ} (hs : t s = 0) : has_small_degree_annihilator 1 t := by
  refine ⟨X s, X_ne_zero s, ⟨(totalDegree_X s).le, ?_⟩, by simpa using hs⟩
  simp [support_X]

theorem monotone_bound_height_and_growth_bounds {σ ι : Type} [Fintype σ] [DecidableEq σ] {x : ι → ℚ} {V : Matrix σ ι ℚ} {G G' : ℝ}
    (h : green_function_bound x V G) (hG : G' ≤ G) : green_function_bound x V G' := by
  obtain ⟨S, o, o', h1, h2, h3⟩ := h
  exact ⟨S, o, o', h1, hG.trans h2, h3⟩

theorem polynomial_exponential_growth_bound_height_and_growth_bounds (g : ℕ) :
    (g + 1 + 1) * (2 * (20000 * (g + 1) ^ 4) + 2 ^ g + 10 * (g + 1) + 20) ≤ 2 ^ (48 * (g + 1)) := by
  have hP : g + 1 < 2 ^ (g + 1) := Nat.lt_two_pow_self
  have h_n_ge_four : (g + 1) ^ 4 ≤ (2 ^ (g + 1)) ^ 4 := Nat.pow_le_pow_left hP.le 4
  have hg : 2 ^ g ≤ 2 ^ (g + 1) := Nat.pow_le_pow_right two_pos (Nat.le_succ g)
  have h_fourth_chosen : 2 ^ (g + 1) ≤ (2 ^ (g + 1)) ^ 4 := Nat.le_self_pow (by norm_num) _
  have pow_k_eq_16 : 2 ^ 16 ≤ (2 ^ (g + 1)) ^ 16 := Nat.pow_le_pow_left (by omega) 16
  rw [mul_comm 48, pow_mul]
  generalize 2 ^ (g + 1) = P at *
  generalize hQ : P ^ 4 = Q at *
  have hP1 : 1 ≤ P := by omega
  calc (g + 1 + 1) * (2 * (20000 * (g + 1) ^ 4) + 2 ^ g + 10 * (g + 1) + 20)
      ≤ P * (40000 * Q + P + 30 * P) := Nat.mul_le_mul (by omega) (by omega)
    _ ≤ P * (P ^ 16 * Q) := Nat.mul_le_mul_left _ (by nlinarith)
    _ = P ^ 21 := by rw [← hQ]; ring
    _ ≤ P ^ 48 := Nat.pow_le_pow_right hP1 (by norm_num)

theorem cubic_quartic_polynomial_bound (g : ℕ) :
    100 * (g + 1) * (g + 1 + 1) ^ 2 * (48 * (g + 1) + (g + 1) + 1) ≤ 20000 * (g + 1) ^ 4 := by
  have h1 : (g + 1 + 1) ^ 2 ≤ 4 * (g + 1) ^ 2 :=
    calc (g + 1 + 1) ^ 2 ≤ (2 * (g + 1)) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      _ = 4 * (g + 1) ^ 2 := by ring
  calc 100 * (g + 1) * (g + 1 + 1) ^ 2 * (48 * (g + 1) + (g + 1) + 1)
      ≤ 100 * (g + 1) * (4 * (g + 1) ^ 2) * (50 * (g + 1)) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) (by omega)
    _ = 20000 * (g + 1) ^ 4 := by ring

theorem tower_iterate_bound_height_and_growth_bounds (intro_hypothesis_2 : growth_hierarchy_axioms_number_field_approximation_and_witt_vectors) (a g : ℕ) (hga : g ≤ a) :
    (g + 1) ^ g * (tower_growth_function_number_field_approximation_and_witt_vectors a)^[9] ((tower_growth_function_number_field_approximation_and_witt_vectors a)^[9] (2 ^ 2 ^ g)) ≤ ((tower_growth_function_number_field_approximation_and_witt_vectors a)^[9 ^ 9])^[3 * (g + 1) + 3] (2 * 2 ^ 2 ^ g) ∧
      4 ≤ ((tower_growth_function_number_field_approximation_and_witt_vectors a)^[9 ^ 9])^[3 * (g + 1) + 3] (2 * 2 ^ 2 ^ g) := by
  obtain ⟨hF, -, hG⟩ := intro_hypothesis_2 a
  obtain ⟨hmono, house_pow_le_pow_house, H_product_rule, -⟩ := hG _ hF
  have hg2 : g < 2 ^ g := Nat.lt_two_pow_self
  have hg0 : 2 ^ g ≤ 2 ^ 2 ^ g := Nat.pow_le_pow_right two_pos hg2.le
  have h_pow_le_pow_11 : 2 ≤ 2 ^ 2 ^ g := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ 2 ^ g := Nat.pow_le_pow_right two_pos (Nat.one_le_two_pow)
  rw [← Function.iterate_add_apply, ← Function.iterate_mul]
  have hx : (g + 1) ^ g ≤ (tower_growth_function_number_field_approximation_and_witt_vectors a)^[1] (2 ^ 2 ^ g) :=
    house_pow_le_pow_house 0 _ _ _ (by simp only [Function.iterate_zero, id]; linarith) (by nlinarith)
  have h_tower_growth : (g + 1) ^ g ≤ (tower_growth_function_number_field_approximation_and_witt_vectors a)^[18] (2 ^ 2 ^ g) := hx.trans (hmono 1 18 _ _ (by norm_num) le_rfl)
  have hxy : 1000 * ((g + 1) ^ g + (tower_growth_function_number_field_approximation_and_witt_vectors a)^[18] (2 ^ 2 ^ g) + (g + 1) ^ g * (tower_growth_function_number_field_approximation_and_witt_vectors a)^[18] (2 ^ 2 ^ g) + 1) ≤
      (tower_growth_function_number_field_approximation_and_witt_vectors a)^[19] (2 ^ 2 ^ g) := (H_product_rule 18 _ _ _ h_tower_growth le_rfl).1
  have hN : 19 ≤ 9 ^ 9 * (3 * (g + 1) + 3) :=
    le_trans (by norm_num : 19 ≤ 9 ^ 9) (Nat.le_mul_of_pos_right _ (by omega))
  have hlast := hmono 19 _ _ (2 * 2 ^ 2 ^ g) hN (Nat.le_mul_of_pos_left _ two_pos)
  have h4 := hmono 0 (9 ^ 9 * (3 * (g + 1) + 3)) (2 * 2 ^ 2 ^ g) (2 * 2 ^ 2 ^ g) (Nat.zero_le _) le_rfl
  rw [Function.iterate_zero_apply] at h4
  refine ⟨?_, le_trans (by linarith) h4⟩
  have h_tower_growth_2 : (g + 1) ^ g * (tower_growth_function_number_field_approximation_and_witt_vectors a)^[18] (2 ^ 2 ^ g) ≤ (tower_growth_function_number_field_approximation_and_witt_vectors a)^[19] (2 ^ 2 ^ g) := by
    refine le_trans ?_ hxy
    refine le_trans ?_ (Nat.le_mul_of_pos_left _ (by norm_num))
    exact Nat.le_succ_of_le (Nat.le_add_left _ _)
  exact h_tower_growth_2.trans hlast

theorem exp_tower_inequality {c Z : ℕ} (g : ℕ) (hc : c ≤ Z) (morphism_evaluation_at_points : 4 ≤ Z) :
    c * (1 + 2 ^ Z ^ (2 * (g + 1) + 2)) ≤ 2 ^ Z ^ (2 * g + 5) := by
  have hW : Z ≤ Z ^ (2 * (g + 1) + 2) := Nat.le_self_pow (by omega) Z
  have norm_inv_two_complex_le_one : c ≤ 2 ^ Z := hc.trans Nat.lt_two_pow_self.le
  have h1 : 1 + 2 ^ Z ^ (2 * (g + 1) + 2) ≤ 2 ^ (Z ^ (2 * (g + 1) + 2) + 1) := by
    rw [pow_succ (2 : ℕ) (Z ^ (2 * (g + 1) + 2))]
    have := Nat.one_le_two_pow (n := Z ^ (2 * (g + 1) + 2))
    linarith
  have he : Z ^ (2 * g + 5) = Z ^ (2 * (g + 1) + 2) * Z := by
    rw [show 2 * g + 5 = (2 * (g + 1) + 2) + 1 by ring, pow_succ]
  calc c * (1 + 2 ^ Z ^ (2 * (g + 1) + 2)) ≤ 2 ^ Z * 2 ^ (Z ^ (2 * (g + 1) + 2) + 1) := Nat.mul_le_mul norm_inv_two_complex_le_one h1
    _ = 2 ^ (Z + (Z ^ (2 * (g + 1) + 2) + 1)) := (pow_add _ _ _).symm
    _ ≤ 2 ^ Z ^ (2 * g + 5) := Nat.pow_le_pow_right two_pos (by rw [he]; nlinarith)

end height_and_growth_bounds

open height_and_growth_bounds in
theorem final_assembly_main_theorem : height_and_growth_bounds := by
  intro intro_hypothesis_2 h_intro_19 h_extra_param_2 h_w_exists_3 h_defect_term_2 join_meet_defect h_root_intro h_sigma_bound_2 g σ ν _ _ _ _ ρ hcard hρ x v hx
  beta_reduce
  have hE : 2 ^ (((tower_growth_function_number_field_approximation_and_witt_vectors (2 ^ (20000 * (g + 1) ^ 4 + 1)))^[9 ^ 9])^[3 * (g + 1) + 3] (2 * 2 ^ 2 ^ g)) ^ (2 * g + 5) ≤
      is_scalar_tower_map 3 (10 ^ 15 * (g + 1) ^ 5) := h_root_intro g
  have hga : g ≤ 2 ^ (20000 * (g + 1) ^ 4 + 1) := by
    have : g + 1 ≤ (g + 1) ^ 4 := Nat.le_self_pow (by norm_num) _
    exact Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right two_pos (by omega))
  obtain ⟨h_intro_36, iterate_height_growth_2⟩ := tower_iterate_bound_height_and_growth_bounds intro_hypothesis_2 _ g hga
  generalize morphism_evaluation_at_points : ((tower_growth_function_number_field_approximation_and_witt_vectors (2 ^ (20000 * (g + 1) ^ 4 + 1)))^[9 ^ 9])^[3 * (g + 1) + 3] (2 * 2 ^ 2 ^ g) = Z at hE h_intro_36 iterate_height_growth_2
  have h_eval_factorization : 10 ^ 15 * (g + 1) ^ 5 ≤ is_scalar_tower_map 3 (10 ^ 15 * (g + 1) ^ 5) := n_le_opaque_fn _ _
  have hcs : card σ + card ν ≤ g := by rw [Fintype.card_sum] at hcard; exact hcard
  have hg0 : g ≤ 2 ^ 2 ^ g := Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right two_pos Nat.lt_two_pow_self.le)
  by_cases h0 : ∃ s, x (.inl s) = 0
  · left
    obtain ⟨s, hs⟩ := h0
    refine bounded_algebraic_dependence_degree_monotone (one_if_vanishing (t := x ∘ .inl) (s := s) hs) ?_
    have : 1 ≤ (g + 1) ^ 5 := Nat.one_le_pow _ _ (by omega)
    omega
  push Not at h0
  have h_alg_indep_apply : 0 ≤ ∑ l, logHeight₁ (x l) := Finset.sum_nonneg fun _ _ => zero_le_logHeight₁ _
  by_cases h_det_norm_lower_bound : ((2 ^ Z ^ (2 * (g + 1) + 2) : ℕ) : ℝ) ≤ ∑ l, logHeight₁ (x l)
  · by_cases cubic_diophantine_bound_for_helper_fn : ∀ (a : InfinitePlace ℚ → σ → σ ⊕ ν) (b : FinitePlace ℚ → σ → σ ⊕ ν),
        (∀ w, cauchy_determinant x v (a w) ≠ 0) → (∀ w, cauchy_determinant x v (b w) ≠ 0) →
        height_sum_diophantine_approximation_framework_2_2 (cauchy_determinant x v) (fun I s => x (I s)) a b ≤
          (1 / (g + 1) : ℝ) * ∑ l, logHeight₁ (x l) + (is_scalar_tower_map 3 (10 ^ 15 * (g + 1) ^ 5) : ℕ)
    · exact Or.inr cubic_diophantine_bound_for_helper_fn
    left
    push Not at cubic_diophantine_bound_for_helper_fn
    obtain ⟨a, b, ha, hb, hlt⟩ := cubic_diophantine_bound_for_helper_fn
    obtain ⟨ρ', x', v', f, h_one_le_rho, h_eventually_all, h_log_height_nonneg, hxl, hH, hf⟩ := join_meet_defect (2 ^ 2 ^ g) σ ν ρ x v (by positivity) hρ hx h0
    have gamma_reduced_eq := h_defect_term_2 σ (σ ⊕ ν) (σ ⊕ Fin (card ν + 1)) x v x' v' f a b hf ha hb
    have pfaffian_as_determinant_of_submatrix : ((card σ ^ 2 : ℕ) : ℝ) ≤ (is_scalar_tower_map 3 (10 ^ 15 * (g + 1) ^ 5) : ℕ) := by
      have h1 : card σ ^ 2 ≤ (g + 1) ^ 5 :=
        (Nat.pow_le_pow_left (by omega) 2).trans (Nat.pow_le_pow_right (by omega) (by norm_num))
      exact_mod_cast h1.trans ((Nat.le_mul_of_pos_left _ (by positivity)).trans h_eval_factorization)
    have cl_plus_aj_bound : (∑ l, logHeight₁ (x' l)) / ((g + 1 : ℕ) : ℝ) ≤
        height_sum_diophantine_approximation_framework_2_2 (cauchy_determinant x v) (fun I s => x (I s)) a b - (card σ : ℝ) ^ 2 := by
      rw [hH]
      have : (∑ l, logHeight₁ (x l)) / ((g + 1 : ℕ) : ℝ) = (1 / (g + 1) : ℝ) * ∑ l, logHeight₁ (x l) := by
        push_cast; ring
      push_cast at pfaffian_as_determinant_of_submatrix
      linarith
    have hV := h_sigma_bound_2 (2 ^ (20000 * (g + 1) ^ 4 + 1)) σ (card ν + 1) (g + 1) (g + 1) (2 ^ g) (20000 * (g + 1) ^ 4)
      (48 * (g + 1)) (2 * 2 ^ 2 ^ g) ρ' x' v' (by omega) (by omega) (by omega) h_one_le_rho (polynomial_exponential_growth_bound_height_and_growth_bounds g) (cubic_quartic_polynomial_bound g)
      le_rfl h_log_height_nonneg h_eventually_all (by rw [morphism_evaluation_at_points, hH]; exact h_det_norm_lower_bound) (monotone_bound_height_and_growth_bounds gamma_reduced_eq (by exact_mod_cast cl_plus_aj_bound))
    rw [morphism_evaluation_at_points, hxl] at hV
    refine bounded_algebraic_dependence_degree_monotone hV ((Nat.pow_le_pow_right two_pos (Nat.le_self_pow (by omega) Z)).trans hE)
  · right
    intro a b ha hb
    push Not at h_det_norm_lower_bound
    have reduce_polynomial_identity_to_S : matrix_reduction_relation (2 ^ (20000 * (g + 1) ^ 4 + 1)) (tower_growth_function_number_field_approximation_and_witt_vectors (2 ^ (20000 * (g + 1) ^ 4 + 1)))
        (tower_growth_function_number_field_approximation_and_witt_vectors (2 ^ (20000 * (g + 1) ^ 4 + 1)))^[9] := ⟨(intro_hypothesis_2 _).1, fun _ => le_rfl⟩
    have a_mem_q := h_w_exists_3 _ _ _ reduce_polynomial_identity_to_S (2 ^ 2 ^ g) σ ν ℚ ρ x v (hcard.trans hg0) hρ hx
    have det_ratio_eq : ∀ β : σ → σ ⊕ ν, logHeight₁ (cauchy_determinant x v β) ≤
        (((tower_growth_function_number_field_approximation_and_witt_vectors (2 ^ (20000 * (g + 1) ^ 4 + 1)))^[9] ((tower_growth_function_number_field_approximation_and_witt_vectors (2 ^ (20000 * (g + 1) ^ 4 + 1)))^[9] (2 ^ 2 ^ g)) : ℕ) :
          ℝ) * (1 + ∑ l, logHeight₁ (x l)) := fun β => by
      have := h_extra_param_2 _ _ _ reduce_polynomial_identity_to_S _ ℚ (σ ⊕ ν) x _ (a_mem_q.2.2 β)
      simpa only [ht_eq_logHeight] using this
    have card_lt_bound : card (σ → σ ⊕ ν) ≤ (g + 1) ^ g := by
      rw [Fintype.card_fun, Fintype.card_sum]
      exact (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
    have hfin := exp_tower_inequality g h_intro_36 iterate_height_growth_2
    have hnum : ((card (σ → σ ⊕ ν) : ℕ) : ℝ) *
        ((((tower_growth_function_number_field_approximation_and_witt_vectors (2 ^ (20000 * (g + 1) ^ 4 + 1)))^[9] ((tower_growth_function_number_field_approximation_and_witt_vectors (2 ^ (20000 * (g + 1) ^ 4 + 1)))^[9] (2 ^ 2 ^ g)) : ℕ) :
          ℝ) * (1 + ∑ l, logHeight₁ (x l))) ≤ (is_scalar_tower_map 3 (10 ^ 15 * (g + 1) ^ 5) : ℕ) := by
      have hc : ((card (σ → σ ⊕ ν) : ℕ) : ℝ) ≤ ((g + 1) ^ g : ℕ) := by exact_mod_cast card_lt_bound
      have h_nonlattice_tuple : (((g + 1) ^ g * (tower_growth_function_number_field_approximation_and_witt_vectors (2 ^ (20000 * (g + 1) ^ 4 + 1)))^[9]
          ((tower_growth_function_number_field_approximation_and_witt_vectors (2 ^ (20000 * (g + 1) ^ 4 + 1)))^[9] (2 ^ 2 ^ g)) * (1 + 2 ^ Z ^ (2 * (g + 1) + 2)) : ℕ) : ℝ) ≤
          (is_scalar_tower_map 3 (10 ^ 15 * (g + 1) ^ 5) : ℕ) := Nat.cast_le.mpr (hfin.trans hE)
      push_cast at h_nonlattice_tuple h_det_norm_lower_bound hc ⊢
      have h_cell_property := h_det_norm_lower_bound.le
      calc _ ≤ ((g : ℝ) + 1) ^ g * ((((tower_growth_function_number_field_approximation_and_witt_vectors (2 ^ (20000 * (g + 1) ^ 4 + 1)))^[9]
            ((tower_growth_function_number_field_approximation_and_witt_vectors (2 ^ (20000 * (g + 1) ^ 4 + 1)))^[9] (2 ^ 2 ^ g)) : ℕ) : ℝ) * (1 + 2 ^ Z ^ (2 * (g + 1) + 2))) := by
            refine mul_le_mul hc (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _))
              (mul_nonneg (Nat.cast_nonneg _) (by linarith)) (pow_nonneg (by linarith) _)
        _ ≤ _ := by linarith
    calc height_sum_diophantine_approximation_framework_2_2 (cauchy_determinant x v) (fun I s => x (I s)) a b ≤ ∑ β, logHeight₁ (cauchy_determinant x v β) :=
          h_intro_19 ℚ (σ → σ ⊕ ν) σ _ _ a b
      _ ≤ ∑ _β : σ → σ ⊕ ν, (((tower_growth_function_number_field_approximation_and_witt_vectors (2 ^ (20000 * (g + 1) ^ 4 + 1)))^[9]
            ((tower_growth_function_number_field_approximation_and_witt_vectors (2 ^ (20000 * (g + 1) ^ 4 + 1)))^[9] (2 ^ 2 ^ g)) : ℕ) : ℝ) * (1 + ∑ l, logHeight₁ (x l)) :=
          Finset.sum_le_sum fun β _ => det_ratio_eq β
      _ = ((card (σ → σ ⊕ ν) : ℕ) : ℝ) * ((((tower_growth_function_number_field_approximation_and_witt_vectors (2 ^ (20000 * (g + 1) ^ 4 + 1)))^[9]
            ((tower_growth_function_number_field_approximation_and_witt_vectors (2 ^ (20000 * (g + 1) ^ 4 + 1)))^[9] (2 ^ 2 ^ g)) : ℕ) : ℝ) * (1 + ∑ l, logHeight₁ (x l))) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ (is_scalar_tower_map 3 (10 ^ 15 * (g + 1) ^ 5) : ℕ) := hnum
      _ ≤ (1 / (g + 1) : ℝ) * ∑ l, logHeight₁ (x l) + (is_scalar_tower_map 3 (10 ^ 15 * (g + 1) ^ 5) : ℕ) := by
          have : 0 ≤ (1 / (g + 1) : ℝ) * ∑ l, logHeight₁ (x l) :=
            mul_nonneg (div_nonneg zero_le_one (by linarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)])) h_alg_indep_apply
          linarith

end bounded_height_framework_2.V.four_distinct_indices
