module
public import Proofs.rational_approximation_predicate
public import Proofs.rational_approximation
public import Proofs.product_distance_bound
public import Proofs.coboundary_entropy

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open scoped NNReal BigOperators
namespace additive_combinatorics_sieve.sieve_entropy_norm_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.normed_smul_metric_space

theorem entropy_bound_zmod {κ : Type} [Fintype κ] [DecidableEq κ] {q : ℕ} [NeZero q] (L : κ → saturation_set → ZMod q)
    (hL : proper_analytic_action_data fun ω k => L k ω) (Ω : κ → ℕ) :
    H (fun ω k => (L k ω).val / Ω k) ≤ Fintype.card κ * Real.log q := by
  have h1 : H (fun ω k => (L k ω).val / Ω k) ≤ H (fun ω k => L k ω) :=
    entropy_deterministic_map hL.1 (fun ω ω' h => by
      funext k
      have := congrFun h k
      simp only [this])
  refine h1.trans (le_of_eq ?_)
  rw [hL.H]
  simp [Fintype.card_fun, ZMod.card, Real.log_pow]

theorem entropy_bound_product_index {σ : Type} [Fintype σ] [DecidableEq σ] {N q : ℕ} [NeZero q] (L : σ × Fin N → saturation_set → ZMod q)
    (hL : proper_analytic_action_data fun ω k => L k ω) (Ω : σ → ℕ) {z : ℝ} (hq : Real.log q ≤ z) :
    H (fun ω (k : σ × Fin N) => (L k ω).val / Ω k.1) ≤ Fintype.card σ * N * z := by
  refine (entropy_bound_zmod L hL (fun k => Ω k.1)).trans ?_
  rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
  exact mul_le_mul_of_nonneg_left hq (by positivity)

theorem sum_preserves_vanishing_sieve_entropy_norm_bounds {A : matroid_structure_entropy_decomposition_determinant_3} {κ : Type} [Fintype κ] (S : κ → A.M.F) (F : A.M.F) (t : ℝ≥0)
    (hS : ∀ k, (S k).step_mean = 0) (hF : F.step_mean = 0) : (span_of_finset_pairwise Finset.univ S ⊞₂ t • F).step_mean = 0 := by
  rw [step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, step_function_structure_entropy_decomposition_determinant.rho_uniform_decomposition, hF, mul_zero, add_zero]
  unfold span_of_finset_pairwise
  generalize (Finset.univ : Finset κ).toList = l
  induction l with
  | nil => exact step_function_structure_entropy_decomposition_determinant.F_map_mean_zero
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons]
    rw [step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, hS i, ih, add_zero]

theorem tower_approximation_bound (w : main_construction_data_additive_combinatorics_sieve) {Γ : Type} {Z : saturation_set → Γ} (one_point_weighted_sum_probabilistic_independence_bounds : Loc Z) (r : ℝ≥0) {K z T T' N R δ : ℝ}
    {m : ℕ} (h_intro_var_36 : H Z ≤ K * z) (hK1 : 1 ≤ K) (hK : K ≤ T * N) (norm_nonneg_z : 0 ≤ z) (hypothesis_z : z ≤ T) (hT : 100 ≤ T)
    (hN1 : 1 ≤ N) (hR1 : 1 ≤ R) (hT' : T' = T ^ 20) (hδ : δ = T'⁻¹) (hr1 : 1 ≤ (r : ℝ))
    (norm_inv_two_real_le_one : (r : ℝ) ≤ 2 * T ^ 3) (hm : 2 ≤ m) :
    w.approximation_sequence (r • gamma_condition w.A.toadmissible_structure_entropy_decomposition_determinant Z) ((N * R * T') ^ m) (r * (2000 * (Real.sqrt (K * z) + 2))) δ := by
  have h_valuation_power : 0 ≤ K * z := mul_nonneg (by linarith) norm_nonneg_z
  obtain ⟨s, hs⟩ : ∃ s, s = Real.sqrt (K * z) := ⟨_, rfl⟩
  rw [← hs]
  have hs0 : 0 ≤ s := hs ▸ Real.sqrt_nonneg _
  have hsq : s ^ 2 = K * z := hs ▸ Real.sq_sqrt h_valuation_power
  have hM1 : 1 ≤ s + 1 := by linarith
  have h_house_bound_11 : H Z ≤ (s + 1) ^ 2 := by nlinarith
  have analytic_approx_3 : 1 ≤ T := by linarith
  have valuation_bound_12 : 1 ≤ T' := by rw [hT']; exact one_le_pow₀ analytic_approx_3
  have h_delta : 0 < δ := by rw [hδ]; positivity
  have hδ1 : δ ≤ 1 := by rw [hδ]; exact inv_le_one_of_one_le₀ valuation_bound_12
  have hr0 : (0 : ℝ) < r := by linarith
  have hδr : 0 < δ / r := div_pos h_delta hr0
  have delta_over_r_le_one : δ / r ≤ 1 := (div_le_one hr0).mpr (hδ1.trans hr1)
  have hA := main_construction_data_additive_combinatorics_sieve.approximation_sequence.smul w (local_field_predicate_bound w one_point_weighted_sum_probabilistic_independence_bounds hM1 hδr delta_over_r_le_one h_house_bound_11) r
  refine main_construction_data_additive_combinatorics_sieve.approximation_sequence.mono w hA ?_ ?_ ?_
  · have hz' : K * z ≤ T * N * T := by
      have := mul_le_mul hK hypothesis_z norm_nonneg_z (by positivity)
      linarith
    have hsle : s ≤ K * z + 1 := by nlinarith
    have hM2 : (s + 1) ^ 2 ≤ 4 * T ^ 2 * N := by nlinarith
    have e1 : (r : ℝ) * (10 * (s + 1) ^ 2 / (δ / r)) = 10 * (r : ℝ) ^ 2 * (s + 1) ^ 2 * T' := by
      rw [hδ]; field_simp
    have h_iterate_sum_bound : (160 : ℝ) ≤ T ^ 12 := le_trans (by nlinarith : (160 : ℝ) ≤ T ^ 2) (pow_le_pow_right₀ analytic_approx_3 (by norm_num))
    have h_product_bound_8 : 1 ≤ N * R * T' :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hN1 hR1) valuation_bound_12
    rw [e1]
    calc 10 * (r : ℝ) ^ 2 * (s + 1) ^ 2 * T' ≤ 10 * (2 * T ^ 3) ^ 2 * (4 * T ^ 2 * N) * T' := by gcongr
      _ = (160 * T ^ 8) * (N * T') := by ring
      _ ≤ (N * T') * (N * T') := by
          have h : 160 * T ^ 8 ≤ N * T' := by
            rw [hT']
            calc 160 * T ^ 8 ≤ T ^ 12 * T ^ 8 := by gcongr
              _ = T ^ 20 := by ring
              _ ≤ N * T ^ 20 := le_mul_of_one_le_left (by positivity) hN1
          exact mul_le_mul_of_nonneg_right h (by positivity)
      _ ≤ (N * R * T') ^ 2 := by
          rw [sq]
          have : N * T' ≤ N * R * T' := by
            have h := mul_le_mul_of_nonneg_left hR1 (by linarith : (0 : ℝ) ≤ N)
            nlinarith
          exact mul_le_mul this this (by positivity) (by positivity)
      _ ≤ (N * R * T') ^ m := pow_le_pow_right₀ h_product_bound_8 hm
  · exact le_of_eq (by ring)
  · exact le_of_eq (by field_simp)

theorem subadditivity_of_seminorm {X : Type} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X] (x y : X) :
    p_adic_norm_formula (x ⊞₂ y) ≤ p_adic_norm_formula x + p_adic_norm_formula y := by
  have h := shift_preserves_distance_orthogonal_shift_algebra x y (0 : X) 0
  have h0 : (0 : X) ⊞₂ 0 = 0 := by simp
  rw [h0] at h
  exact h

theorem norm_finset_sum_triangle {A : matroid_structure_entropy_decomposition_determinant_3} {κ : Type} (s : Finset κ) (S : κ → A.M.F) :
    p_adic_norm_formula (span_of_finset_pairwise s S) ≤ ∑ k ∈ s, p_adic_norm_formula (S k) := by
  unfold span_of_finset_pairwise
  rw [← Finset.sum_map_toList]
  generalize s.toList = l
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (subadditivity_of_seminorm _ _).trans (add_le_add le_rfl ih)

theorem norm_bound_of_sum_shifted {A : matroid_structure_entropy_decomposition_determinant_3} {κ : Type} [Fintype κ] (S : κ → A.M.F) (F : A.M.F) (r : ℝ≥0) {K z T : ℝ}
    (hS : ∀ k, p_adic_norm_formula (S k) ≤ 2 * Real.sqrt (2 * T)) (hF : p_adic_norm_formula F ^ 2 ≤ K * z) (hcard : (Fintype.card κ : ℝ) = K)
    (hK1 : 1 ≤ K) (norm_nonneg_z : 0 ≤ z) (hypothesis_z : z ≤ T) (hT : 100 ≤ T) (norm_inv_two_real_le_one : (r : ℝ) ≤ 2 * T ^ 3)
    (h_sieve_weight_2 : (span_of_finset_pairwise Finset.univ S ⊞₂ (2 * r) • F).step_mean = 0) :
    p_adic_norm_formula (span_of_finset_pairwise Finset.univ S ⊞₂ (2 * r) • F).is_rat_of ≤ 10 * T ^ 4 * K := by
  rw [zero_coboundary_is_identity h_sieve_weight_2]
  have analytic_approx_3 : 1 ≤ T := by linarith
  have hsum : ∑ k, p_adic_norm_formula (S k) ≤ K * (2 * Real.sqrt (2 * T)) := by
    calc ∑ k, p_adic_norm_formula (S k) ≤ ∑ _k : κ, 2 * Real.sqrt (2 * T) := Finset.sum_le_sum fun k _ => hS k
      _ = K * (2 * Real.sqrt (2 * T)) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
  have h_sum_bound_22 : Real.sqrt (2 * T) ≤ 2 * T := by
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith
  have opaque_proposition_trivial_proof_2 : 1 ≤ K * T := one_le_mul_of_one_le_of_one_le hK1 analytic_approx_3
  have hFn : p_adic_norm_formula F ≤ K * T := by
    have h1 : K * z ≤ (K * T) ^ 2 := by
      have : K * z ≤ K * T := mul_le_mul_of_nonneg_left hypothesis_z (by linarith)
      nlinarith
    exact (pow_le_pow_iff_left₀ (norm_nonneg_normed_cone_structure_3 _) (by linarith) (by norm_num)).mp (hF.trans h1)
  have implies_chain_step : (4 : ℝ) ≤ T ^ 3 := le_trans (by linarith) (le_self_pow₀ analytic_approx_3 (by norm_num))
  have cumulative_implication_4 : 4 * T ≤ T ^ 4 := by
    calc 4 * T ≤ T ^ 3 * T := mul_le_mul_of_nonneg_right implies_chain_step (by linarith)
      _ = T ^ 4 := by ring
  have hr0 : (0 : ℝ) ≤ r := r.2
  calc p_adic_norm_formula (span_of_finset_pairwise Finset.univ S ⊞₂ (2 * r) • F) ≤ p_adic_norm_formula (span_of_finset_pairwise Finset.univ S) + p_adic_norm_formula ((2 * r) • F) := subadditivity_of_seminorm _ _
    _ = p_adic_norm_formula (span_of_finset_pairwise Finset.univ S) + 2 * r * p_adic_norm_formula F := by rw [norm_smul_nnreal]; push_cast; ring
    _ ≤ K * (2 * (2 * T)) + 2 * (2 * T ^ 3) * (K * T) := by
        have h1 : p_adic_norm_formula (span_of_finset_pairwise Finset.univ S) ≤ K * (2 * (2 * T)) :=
          (norm_finset_sum_triangle _ _).trans (hsum.trans (mul_le_mul_of_nonneg_left (by linarith) (by linarith)))
        have h2 : 2 * (r : ℝ) * p_adic_norm_formula F ≤ 2 * (2 * T ^ 3) * (K * T) :=
          mul_le_mul (by linarith) hFn (norm_nonneg_normed_cone_structure_3 _) (by positivity)
        linarith
    _ = K * (4 * T) + 4 * T ^ 4 * K := by ring
    _ ≤ K * T ^ 4 + 4 * T ^ 4 * K := by gcongr
    _ ≤ 10 * T ^ 4 * K := by nlinarith [pow_nonneg (show (0 : ℝ) ≤ T by linarith) 4]

end additive_combinatorics_sieve.sieve_entropy_norm_bounds
