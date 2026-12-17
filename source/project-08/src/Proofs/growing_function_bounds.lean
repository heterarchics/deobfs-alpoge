module

public import Proofs.height_bound_conjecture

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.algebraic_independence_bounding.constructible_set_conclusion_bundle

open diophantine_approximation_height_bounds NumberField Height MvPolynomial Module

private theorem eval_vanishes_monotone {σ F : Type} [CommRing F] {e e' : ℕ} {t : σ → F} (he : e ≤ e')
    (h : has_small_degree_annihilator e t) : has_small_degree_annihilator e' t := by
  obtain ⟨H, hH, ⟨total_coeff_degree, hsum⟩, ht⟩ := h
  exact ⟨H, hH, ⟨total_coeff_degree.trans he, hsum.trans (Nat.pow_le_pow_right two_pos he)⟩, ht⟩

private theorem lt_iterate_self {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (n : ℕ) : n < G n :=
  Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (by omega) (Nat.le_self_pow (by omega) (n + 2))) (hG.2 n)

private theorem iterate_monotone_teichmuller_lift_construction_3 {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {i j : ℕ} (hij : i ≤ j) (b : ℕ) :
    G^[i] b ≤ G^[j] b :=
  Function.monotone_iterate_of_id_le (fun n => (lt_iterate_self hG n).le) hij b

private theorem lift_G_bound {G G' : ℕ → ℕ} (hL : Lift G G') {g d N : ℕ} (hN : N ≤ (g + 1) ^ g) :
    N * d * G (G g) * (1 + G (g + d)) ≤ G' (g + d) := by
  obtain ⟨hG, hG'⟩ := hL
  set b := g + d
  have hb := lt_iterate_self hG b
  have approx_comap_prop := lt_iterate_self hG (G b)
  have hN' : N ≤ G (G b) := hN.trans <| (Nat.pow_le_pow_left (by omega) g).trans <|
    (Nat.pow_le_pow_right (by omega) (by omega)).trans <| (hG.2 b).trans approx_comap_prop.le
  have h_thousand_le : G (G g) ≤ G (G b) := hG.1 (hG.1 (by omega))
  set c := G (G b)
  calc N * d * G (G g) * (1 + G b) ≤ c * c * c * c := by gcongr <;> omega
    _ ≤ (c + 2) ^ (c + 2) := by
      rw [show c * c * c * c = c ^ 4 by ring]
      exact (Nat.pow_le_pow_left (by omega) 4).trans (Nat.pow_le_pow_right (by omega) (by omega))
    _ ≤ G^[3] b := hG.2 c
    _ ≤ G' b := (iterate_monotone_teichmuller_lift_construction_3 hG (by norm_num) b).trans        (hG' b)

theorem main_result_15 : implication_chain_step_1 := by
  intro formally_smooth G G' hL hQ hT hN g σ ν _ _ _ _ ρ hcard hρ F _ _ x v boolean_component_weight
  set D := 1 + Real.log |(discr F : ℝ)|
  have hD : 1 ≤ D := le_add_of_nonneg_right (Real.log_nonneg (by
    have := Int.one_le_abs (discr_ne_zero F)
    exact_mod_cast this))
  have hsum : 0 ≤ (1 / (g + 1) : ℝ) * ∑ l, logHeight₁ (x l) :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun l _ => zero_le_logHeight₁ _)
  rcases le_or_gt ((G (g + finrank ℚ F) : ℝ) * D) (∑ l, ht (x l)) with h_det_norm_lower_bound | h_j_bound_2
  · by_cases h_zero_condition : height_bound_condition_height_bound_generator_system g x v
    · have h_iso : G g ≤ G' g := (iterate_monotone_teichmuller_lift_construction_3 hL.1 (i := 1) (by norm_num) g).trans (hL.2 g)
      exact .inl (eval_vanishes_monotone h_iso (hN g σ ν ρ hcard hρ F x v boolean_component_weight h_zero_condition h_det_norm_lower_bound))
    refine .inr fun a b ha hb => ?_
    have := not_lt.1 fun h => h_zero_condition ⟨a, b, ha, hb, h⟩
    have : (0 : ℝ) ≤ shifted_bound_function_algebraic_independence_bounding G' g (finrank ℚ F) * D := by positivity
    linarith
  refine .inr fun a b ha hb => ?_
  set d := finrank ℚ F
  have hd : (0 : ℝ) < d := by exact_mod_cast finrank_pos
  have det_ratio_eq (I : σ → σ ⊕ ν) :
      logHeight₁ (cauchy_determinant x v I) ≤ d * (G (G g) * (1 + ∑ l, ht (x l))) := by
    have := hQ (G g) F (σ ⊕ ν) x _ ((hT g σ ν F ρ x v hcard hρ boolean_component_weight).2.2 I)
    rwa [ht, div_le_iff₀ hd, mul_comm] at this
  have h_factorization_8 : Fintype.card (σ → σ ⊕ ν) ≤ (g + 1) ^ g := by
    rw [Fintype.card_fun]
    exact (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega)
      ((Fintype.card_le_of_embedding (Function.Embedding.inl)).trans hcard))
  have logHeight_nat_bound : ((Fintype.card (σ → σ ⊕ ν) * d * G (G g) * (1 + G (g + d)) : ℕ) : ℝ) ≤
      shifted_bound_function_algebraic_independence_bounding G' g d := by exact_mod_cast lift_G_bound hL h_factorization_8
  push_cast at logHeight_nat_bound
  have existence_special_eigenvector : 1 + ∑ l, ht (x l) ≤ (1 + G (g + d)) * D := by nlinarith
  calc height_sum_diophantine_approximation_framework_2_2 (cauchy_determinant x v) (fun I s => x (I s)) a b
      ≤ ∑ I : σ → σ ⊕ ν, logHeight₁ (cauchy_determinant x v I) := formally_smooth F _ σ _ _ a b
    _ ≤ Fintype.card (σ → σ ⊕ ν) * (d * (G (G g) * (1 + ∑ l, ht (x l)))) := by
      refine (Finset.sum_le_sum fun I _ => det_ratio_eq I).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
    _ ≤ Fintype.card (σ → σ ⊕ ν) * (d * (G (G g) * ((1 + G (g + d)) * D))) := by gcongr
    _ ≤ shifted_bound_function_algebraic_independence_bounding G' g d * D := by nlinarith
    _ ≤ _ := by linarith

end bounded_height_framework.V.algebraic_independence_bounding.constructible_set_conclusion_bundle
