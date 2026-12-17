import Proofs.derivation_height_bundle
import Proofs.vandermonde_log_bounds
import Proofs.padic_norm_finite_bounds
import Proofs.fast_growing_iterate_bounds

noncomputable section

namespace bounded_height_framework.height_conjecture_bundle

open diophantine_approximation_height_bounds NumberField Height MvPolynomial Module bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.adelic_transcendence_setup.weighted_family
open Fintype (card)

open height_conjecture_bundle in
theorem lift_preserves_height_degree_equivalence : lift_preserves_property_g_height_conjecture_bundle := by
  intro shift_span_pair_third G G' hGG' hLP h_theta_transform g ι F _ _ _ x hι hd hx
  have hG := hGG'.1
  have moller_character_formula : 0 < finrank ℚ F := Module.finrank_pos
  have hg1 : 1 ≤ g := moller_character_formula.trans_le hd
  obtain ⟨s, hsG, u, hT, hSp, -, local_smoothness_2⟩ := h_theta_transform g ι F x hι hd hx
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : ℝ, (∑ l, ht (x l)) / ((g : ℝ) + 1) = Λ := ⟨_, rfl⟩
  rw [hΛ] at local_smoothness_2
  obtain ⟨n, hn, hV0⟩ := extend_norm_condition_via_submodule u g hι
  obtain ⟨V, hV⟩ : ∃ V : ι → F, ∀ l, V l = ∑ a : Fin s, (n : F) ^ (a : ℕ) * u a l := ⟨_, fun _ => rfl⟩
  refine ⟨V, fun p hp hp0 => ?_, fun l => ?_, fun aI vanishing_ideal_sum => ?_⟩
  ·
    have h := fun a => hT a p hp hp0
    unfold one_point_from_gamma at h ⊢
    simp only [hV, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [show ∑ l, (n : F) ^ (a : ℕ) * u a l * aeval x (pderiv l p) =
        (n : F) ^ (a : ℕ) * ∑ l, u a l * aeval x (pderiv l p) by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring, h a, mul_zero]
  ·
    by_cases hc : ∃ a, u a l ≠ 0
    · exact Or.inl (by rw [hV]; exact hV0 l hc)
    · right
      rcases hSp 1 hg1 (fun _ => l) with hE | h_l_exists
      · have h1 : G g ≤ G^[1] g := by rw [Function.iterate_one]
        have h2 := Lift.le hGG' (hG.iterate_bound_apply_g h1) (by norm_num)
        exact ((hLP (G g) F (x l)).2 hE).trans (by exact_mod_cast h2)
      · exfalso
        obtain ⟨a, ha⟩ := Function.ne_iff.1 (h_l_exists.ne_zero 0)
        exact hc ⟨a, by simpa using ha⟩
  obtain ⟨h_perturbation, perturbation_weight, h_last_9, h_obtain_6⟩ := shift_span_pair_third F
  have kernel_nonzero : (finrank ℚ F : ℝ) ≠ 0 := by positivity
  have h_norm_nonzero : 0 ≤ Λ := by
    rw [← hΛ]
    refine div_nonneg (Finset.sum_nonneg fun l _ => ?_) (by positivity)
    unfold ht
    positivity
  have hD : 0 ≤ Real.log |(discr F : ℝ)| :=
    Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))
  set B : ℝ := ((s : ℝ) + 1) * ((g : ℝ) * s + 1) ^ s with hB
  have hB1 : 1 ≤ B := one_le_mul_of_one_le_of_one_le (by linarith [(Nat.cast_nonneg s : (0 : ℝ) ≤ s)])
    (one_le_pow₀ (by nlinarith [(Nat.cast_nonneg s : (0 : ℝ) ≤ s), (Nat.cast_nonneg g : (0 : ℝ) ≤ g)]))
  have hnB : ∀ a : Fin s, (n : ℝ) ^ (a : ℕ) ≤ ((g : ℝ) * s + 1) ^ s := fun a => by
    have hn' : (n : ℝ) ≤ (g : ℝ) * s + 1 := by exact_mod_cast (by omega : n ≤ g * s + 1)
    calc (n : ℝ) ^ (a : ℕ) ≤ ((g : ℝ) * s + 1) ^ (a : ℕ) := pow_le_pow_left₀ (Nat.cast_nonneg _) hn' _
      _ ≤ ((g : ℝ) * s + 1) ^ s := pow_le_pow_right₀ (by nlinarith [(Nat.cast_nonneg s : (0 : ℝ) ≤ s),
          (Nat.cast_nonneg g : (0 : ℝ) ≤ g)]) a.2.le
  have hinf : ∀ v : InfinitePlace F, Real.log (v (V (aI v) / x (aI v))) ≤ Real.log B + Λ := fun v => by
    refine log_le_log_B_plus_exponent (by positivity) hB1 h_norm_nonzero ?_
    have e : V (aI v) / x (aI v) = ∑ a : Fin s, (n : F) ^ (a : ℕ) * (u a (aI v) / x (aI v)) := by
      rw [hV, Finset.sum_div]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [e]
    calc v (∑ a : Fin s, (n : F) ^ (a : ℕ) * (u a (aI v) / x (aI v)))
        ≤ ∑ a : Fin s, v ((n : F) ^ (a : ℕ) * (u a (aI v) / x (aI v))) := v.1.sum_le _ _
      _ ≤ ∑ _a : Fin s, ((g : ℝ) * s + 1) ^ s * Real.exp Λ := Finset.sum_le_sum fun a _ => by
          rw [map_mul, map_pow, InfinitePlace.map_natCast]
          exact mul_le_mul (hnB a) (local_smoothness_2.1 v a (aI v)) (by positivity) (by positivity)
      _ = s * (((g : ℝ) * s + 1) ^ s * Real.exp Λ) := by simp
      _ ≤ B * Real.exp Λ := by
          rw [hB, mul_assoc]
          exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  simp only [height_sum_diophantine_approximation_framework_2_2]
  refine le_trans (add_le_add (Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (hinf v) (Nat.cast_nonneg _))
    (finsum_monotone_bound hD h_obtain_6 fun w => ?_)) ?_
  ·
    obtain ⟨quadratic_form_real_part_nonnegativity, hwr, h_log_le_transfer, hlt⟩ := h_last_9 w
    haveI := Fact.mk (h_perturbation w).2
    have hwq : w (((h_perturbation w : ℕ) : ℚ) : F) < 1 := by
      rw [hwr, padicNorm.padicNorm_p_of_prime]
      push_cast
      exact pow_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ (by exact_mod_cast (h_perturbation w).2.one_lt)) quadratic_form_real_part_nonnegativity.ne'
    rw [Rat.cast_natCast] at hwq
    obtain ⟨ρ, h_rho_le_q, norm_rho_w_lt⟩ := local_smoothness_2.2 (h_perturbation w)
    obtain ⟨c, hc1, norm_inv_two_complex_le_one, hc3⟩ := norm_rho_w_lt w hwq (vanishing_ideal_sum w)
    have hN1 : (1 : ℝ) ≤ Ideal.absNorm w.maximalIdeal.asIdeal := by
      exact_mod_cast Nat.one_le_iff_ne_zero.2 fun h => w.maximalIdeal.ne_bot (Ideal.absNorm_eq_zero_iff.1 h)
    have h_val_integrality : (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) ≤ ((h_perturbation w : ℕ) : ℝ) ^ perturbation_weight w := by exact_mod_cast h_log_le_transfer
    have logHeight_nat_bound : ∀ a : Fin s, w ((n : F) ^ (a : ℕ)) ≤ 1 := fun a => by
      rw [map_pow]
      refine pow_le_one₀ (by positivity) ?_
      have := matrix_height_transfer.padic_power_le_one hwr (x := (n : ℚ)) (by exact_mod_cast padicNorm.of_nat (p := (h_perturbation w : ℕ)) n)
      rwa [Rat.cast_natCast] at this
    have h_one_le_rho : ∀ a, w ((ρ a : ℚ) : F) ≤ ((h_perturbation w : ℕ) : ℝ) ^ perturbation_weight w := fun a => by
      rw [hwr]
      exact pow_le_pow_left₀ (by exact_mod_cast padicNorm.nonneg _) (by exact_mod_cast h_rho_le_q a) _
    have e : V (vanishing_ideal_sum w) / x (vanishing_ideal_sum w) = ∑ a : Fin s, (n : F) ^ (a : ℕ) * (u a (vanishing_ideal_sum w) / x (vanishing_ideal_sum w) - c * ρ a) +
        c * ∑ a : Fin s, (n : F) ^ (a : ℕ) * (ρ a : F) := by
      rw [hV, Finset.sum_div, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    have hy : w (V (vanishing_ideal_sum w) / x (vanishing_ideal_sum w)) ≤ max 1 (w c * ((h_perturbation w : ℕ) : ℝ) ^ perturbation_weight w) := by
      rw [e]
      refine (w.add_le _ _).trans (max_le_max ?_ ?_)
      · refine matrix_height_transfer.norm_sum_le_sup w _ _ zero_le_one fun a _ => ?_
        rw [map_mul]
        exact mul_le_one₀ (logHeight_nat_bound a) (by positivity) (hc3 a)
      · rw [map_mul]
        refine mul_le_mul_of_nonneg_left (matrix_height_transfer.norm_sum_le_sup w _ _ (by positivity) fun a _ => ?_) (by positivity)
        rw [map_mul]
        calc w ((n : F) ^ (a : ℕ)) * w ((ρ a : ℚ) : F) ≤ 1 * ((h_perturbation w : ℕ) : ℝ) ^ perturbation_weight w :=
              mul_le_mul (logHeight_nat_bound a) (h_one_le_rho a) (by positivity) zero_le_one
          _ = _ := one_mul _
    try beta_reduce
    rw [← Real.log_pow]
    exact log_sup_main_estimate _ (by positivity) hy (by positivity) hc1 hN1 h_val_integrality fun hp =>
      hlt c (norm_inv_two_complex_le_one (by by_contra h'; exact hp ⟨(), h'⟩))
  ·
    have h_b_le_n : g * ((s + 1) * (g * s + 1) ^ s) ≤ G' g := by
      have s1 : s ≤ G^[1] g := by rw [Function.iterate_one]; exact hsG
      have g1 : g ≤ G^[1] g := hG.le_iterate_self 1 g
      have g_image_finset : g * s ≤ G^[1 + 1] g := hG.entropy_subadditive g1 s1
      have hypothesis_chain_for_unipotent_case_group_action_estimates : 1 ≤ G^[1 + 1] g := le_trans hg1 (hG.le_iterate_self _ g)
      have adjoin_eq_insert_range : g * s + 1 ≤ G^[1 + 1 + 1] g := hG.c_plus_8_le_C g_image_finset hypothesis_chain_for_unipotent_case_group_action_estimates
      have s2 : s ≤ G^[1 + 1] g := hG.up s1 (by norm_num)
      have main_result_assembly_reduction_mod_ideal_transfer : s + 1 ≤ G^[1 + 1 + 1] g := hG.c_plus_8_le_C s2 hypothesis_chain_for_unipotent_case_group_action_estimates
      have main_theorem_chain_2_main_implication_chains : s ≤ G^[1 + 1 + 1] g := hG.up s1 (by norm_num)
      have power_2 : (g * s + 1) ^ s ≤ G^[1 + 1 + 1 + 1] g := hG.two_pow_q_le_C adjoin_eq_insert_range main_theorem_chain_2_main_implication_chains
      have main_theorem_67 : s + 1 ≤ G^[1 + 1 + 1 + 1] g := hG.up main_result_assembly_reduction_mod_ideal_transfer (by norm_num)
      have pr : (s + 1) * (g * s + 1) ^ s ≤ G^[1 + 1 + 1 + 1 + 1] g := hG.entropy_subadditive main_theorem_67 power_2
      have integer_null_vector_existence_result : g ≤ G^[1 + 1 + 1 + 1 + 1] g := hG.le_iterate_self _ g
      exact Lift.le hGG' (hG.entropy_subadditive integer_null_vector_existence_result pr) (by norm_num)
    have hbound : (g : ℝ) * B ≤ G' g := by rw [hB]; exact_mod_cast h_b_le_n
    have aeval_homogeneous_scaling_span_integrality_transcendence : ∑ v : InfinitePlace F, (v.mult : ℝ) * (Real.log B + Λ) = finrank ℚ F * (Real.log B + Λ) := by
      rw [← Finset.sum_mul]
      congr 1
      exact_mod_cast InfinitePlace.sum_mult_eq
    have log_rank_bound : (finrank ℚ F : ℝ) * Λ = (∑ l, logHeight₁ (x l)) / ((g : ℝ) + 1) := by
      rw [← hΛ, ← mul_div_assoc, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun l _ => by unfold ht; field_simp
    have log_b_nonneg : Real.log B ≤ B := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
    have main_theorem_assembly_3 : (finrank ℚ F : ℝ) ≤ g := by exact_mod_cast hd
    have d_le_b : (finrank ℚ F : ℝ) * Real.log B ≤ g * B :=
      mul_le_mul main_theorem_assembly_3 log_b_nonneg (Real.log_nonneg hB1) (Nat.cast_nonneg _)
    rw [aeval_homogeneous_scaling_span_integrality_transcendence, mul_add, log_rank_bound]
    linarith

end bounded_height_framework.height_conjecture_bundle
