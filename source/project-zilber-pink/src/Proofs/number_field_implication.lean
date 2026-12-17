import Mathlib
import Proofs.weighted_zero_count

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace zero_count_main.L

open Finset

theorem opaque_implication_chain_number_field : master_axioms → one_step_reduction → heat_kernel_expansion := by
  classical
  intro alg step c K m ι A μ _ _ _ S κ ρ L H valid_params_probabilistic_independence_bounds F pt P hs hb hm hκ height_zero_real r1
  induction m generalizing ι μ S L H valid_params_probabilistic_independence_bounds F pt P with
  | zero =>
    rcases P.eq_empty_or_nonempty with rfl | hP
    · exact ⟨∅, ⟨subset_rfl, by simp⟩, ⊥, by simp, by simp⟩
    obtain ⟨b, -, P', h1, h2⟩ := alg.2.1 _ _ P (P.image pt) (fun a b => pt a = b)
      (fun a ha => ⟨_, mem_image_of_mem _ ha, rfl⟩) hP
    have h3 := (K.out hs.1).2.2.2.2.2 H (P.image pt) hs.2.1 (forall_mem_image.2 fun a ha =>
      ⟨fun i => (hs.2.2 a ha).1 i (by simp [card_eq_zero.1 hm]), (hs.2.2 a ha).2⟩)
    exact ⟨P', ⟨h1.1, h1.2.trans (by gcongr; simpa using h3)⟩, Submodule.span ℝ {fun l => F l b},
      (finrank_span_le_card _).trans (by simp), fun a ha => ⟨_, Submodule.mem_span_singleton_self _,
        fun l => by simp [h2 a ha]; positivity⟩⟩
  | succ m ih =>
    rcases P.eq_empty_or_nonempty with rfl | hP
    · exact ⟨∅, ⟨subset_rfl, by simp⟩, ⊥, by simp, by simp⟩
    obtain ⟨L', H', h_finset_2, F', nonvanishing_specialization_derivation_wronskian_galois_invariance, P', h1, h2, h3, h4, h5⟩ := step c K ι A μ S κ ρ L H valid_params_probabilistic_independence_bounds F pt P hs hb
      (card_pos.1 (by omega)) hκ height_zero_real r1 hP
    obtain ⟨P'', reduction_coordinate_height_dichotomy, V, h7, z_sub_x_ne_zero⟩ := ih _ _ _ L' H' h_finset_2 F' nonvanishing_specialization_derivation_wronskian_galois_invariance P' h2 h3 (by omega)
      (hκ.trans Nat.lt_two_pow_self)
    rw [show iterated_power_tower_bounded_height_finiteness (m + c) (2 ^ S) = iterated_power_tower_bounded_height_finiteness (m + 1 + c) S from (alg.2.2 (m + c) 1 S 0).1.trans
      (by rw [add_right_comm])] at reduction_coordinate_height_dichotomy z_sub_x_ne_zero
    have h_sub_ne_zero : (iterated_power_tower_bounded_height_finiteness 2 S : ℝ) ≤ iterated_power_tower_bounded_height_finiteness (m + 1 + c) S := by
      exact_mod_cast (alg.2.2 _ _ S S).2.1 (K.two.trans (Nat.le_add_left _ _)) le_rfl
    have eval_sum_result : (1 : ℝ) ≤ iterated_power_tower_bounded_height_finiteness 2 S := by exact_mod_cast Nat.one_le_two_pow
    generalize (iterated_power_tower_bounded_height_finiteness (m + 1 + c) S : ℝ) = X at *
    have hd_one_one : 0 < X := by linarith
    refine ⟨P'', ⟨reduction_coordinate_height_dichotomy.1.trans h1.1, h1.2.trans ((mul_le_mul (div_le_div_of_nonneg_right h_sub_ne_zero (by positivity))
      reduction_coordinate_height_dichotomy.2 (by positivity) (by positivity)).trans_eq (by field_simp; ring))⟩, LinearMap.range (∑ i : Fin (κ + 1),
        LinearMap.funLeft ℝ ℝ (Prod.mk i) ∘ₗ V.subtype ∘ₗ LinearMap.proj (φ := fun _ => V) i),
      (LinearMap.finrank_range_le _).trans ?_, fun a ha => ?_⟩
    · rw [Module.finrank_pi_fintype, sum_const, card_fin, pow_succ']
      exact Nat.mul_le_mul_left _ h7
    obtain ⟨b, bound_iterated, k_leq_R_bound⟩ := h5 a (reduction_coordinate_height_dichotomy.1 ha)
    obtain ⟨v, boolean_component_weight, h12⟩ := z_sub_x_ne_zero a ha
    refine ⟨_, ⟨fun i => b i • ⟨v, boolean_component_weight⟩, rfl⟩, fun l => (abs_sub_le _ _ _).trans ((add_le_add (k_leq_R_bound l)
      (?_ : _ ≤ X * ((2 * X) ^ m * ρ ^ (κ + 1)))).trans ?_)⟩
    · simp only [LinearMap.sum_apply, Finset.sum_apply, ← sum_sub_distrib]
      refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => ?_).trans ((sum_mul _ _ _).ge.trans
        (mul_le_mul_of_nonneg_right (bound_iterated.trans h_sub_ne_zero) (by positivity))))
      change |_ - b i * v (i, l)| ≤ _
      rw [← mul_sub, abs_mul]
      exact mul_le_mul_of_nonneg_left (h12 _) (abs_nonneg _)
    · have h13 := mul_le_mul_of_nonneg_right (h_sub_ne_zero.trans (le_mul_of_one_le_right hd_one_one.le
        (one_le_pow₀ (n := m) (by linarith : 1 ≤ 2 * X)))) (pow_pos height_zero_real (κ + 1)).le
      rw [pow_succ (2 * X)]
      generalize (2 * X) ^ m = Y at *
      generalize ρ ^ (κ + 1) = r at *
      linarith

end zero_count_main.L
