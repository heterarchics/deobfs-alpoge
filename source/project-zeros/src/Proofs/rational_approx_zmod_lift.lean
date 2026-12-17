module

public import Proofs.zmod_lift_equidistribution
public import Proofs.predicate_height_bounds
import Proofs.rational_approximation_bounds_5
import Proofs.rational_approx_sum
import Proofs.zmod_lift_independence
import Proofs.entropy_dependence_restriction
import Proofs.independent_family_props
import Proofs.admissible_density_projection
import Proofs.rat_approximation_projection

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.sieve_equidistribution.rational_approximation_lift

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.Filter spectral_character_approximation.matrix_word_data spectral_character_approximation.sieve_equidistribution

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve}

private theorem rational_approximation_sum_private {S ε upper_bound_nnreal term_index_type δ K : ℝ} (ω : prime_weight_structure) (hS : 100 ≤ S) (hε : 1 / S ≤ ε)
    (hε₁ : ε ≤ 1) (hΛ : S ^ 10 ≤ ω.Λ) (h_pos_product_3 : 0 ≤ upper_bound_nnreal) (cartan_nonneg : 0 ≤ term_index_type) (hK0 : 0 ≤ K) (hRs : upper_bound_nnreal ≤ S)
    (hBs : term_index_type ≤ S) (l : List w.A.M.F) (hl : ∀ x ∈ l, ∃ s, IsRat w.d s upper_bound_nnreal term_index_type ∧ dist s x ≤ δ)
    (l_eq_x : (l.length : ℝ) * (upper_bound_nnreal + ε) ≤ S) (valuation_bound_10 : (l.length : ℝ) * (term_index_type + K) ≤ S)
    (hK : 10 ^ 4 * ((l.length : ℝ) * (upper_bound_nnreal + ε) + 1) * Real.log S ≤ K) :
    ∃ u, IsRat w.d u (l.length * (upper_bound_nnreal + ε)) (l.length * (term_index_type + K)) ∧
      dist u (l.foldr (· ⊞₂ ·) 0) ≤ l.length * (δ + ε) := by
  have hε0 : 0 ≤ ε := le_trans (by positivity) hε
  have hL : 0 ≤ Real.log S := Real.log_nonneg (by linarith)
  induction l with
  | nil => exact ⟨0, by simpa using IsRat.zero_2 w.f_prime_additive, by simp⟩
  | cons x t ih =>
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at l_eq_x valuation_bound_10 hK ⊢
    have height_of_finite_family_nonneg : (0 : ℝ) ≤ t.length := Nat.cast_nonneg _
    obtain ⟨s, hs, theorem_aux⟩ := hl x (by simp)
    have h_bound_product : 10 ^ 4 * ((t.length : ℝ) * (upper_bound_nnreal + ε) + 1) * Real.log S ≤ K :=
      le_trans (by gcongr; nlinarith) hK
    obtain ⟨u', hu', hud⟩ := ih (fun y hy => hl y (by simp [hy])) (by nlinarith) (by nlinarith) h_bound_product
    obtain ⟨u, hu, hd, -⟩ := rational_approximation_sum_existence w.f_prime_additive ω hS hε hε₁ hRs (by nlinarith) hBs (by nlinarith) hΛ
      hs hu'
    refine ⟨u, hu.mono (by nlinarith) ?_, ?_⟩
    · have : 10 ^ 4 * (upper_bound_nnreal + (t.length : ℝ) * (upper_bound_nnreal + ε) + 1) * Real.log S ≤ K :=
        le_trans (by gcongr; nlinarith) hK
      nlinarith
    · simp only [List.foldr_cons]
      have h1 := normed_smul_metric_space.op_lipschitz s u' x (t.foldr (· ⊞₂ ·) 0)
      have h2 := dist_triangle u (s ⊞₂ u') (x ⊞₂ t.foldr (· ⊞₂ ·) 0)
      nlinarith

private theorem property_of_swap {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ}
    {q q' : Φ × Fin (r + 1) → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] (v : option_int_type) :
    uniform_fiber_cardinality fun a : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) => add_int_to_zmod a.2 (apply_sieve_equidistribution v (lift a.1)) := by
  intro c
  have e : {a : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) // add_int_to_zmod a.2 (apply_sieve_equidistribution v (lift a.1)) = c} ≃
      (∀ α, ZMod (q' α)) :=
    { toFun := fun a => a.1.1
      invFun := fun d => ⟨(d, fun α => c α - ((apply_sieve_equidistribution v (lift d) α : ℤ) : ZMod (q α))), by
        funext α; simp only [add_int_to_zmod]; ring⟩
      left_inv := fun a => by
        obtain ⟨⟨d, x⟩, h⟩ := a
        apply Subtype.ext
        simp only [Prod.mk.injEq, true_and]
        funext α
        have h' := congrFun h α
        simp only [add_int_to_zmod] at h'
        rw [← h']
        ring
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod]

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} {q q' : Φ × Fin (r + 1) → ℕ}
  [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]

theorem update_under_extension {S S₁ δ : ℝ} (hr : parameter_constraints_predicate_height_bounds S S₁ δ) (v : option_int_type) (ρ₀ : ℝ≥0) (hρ : (r : ℝ) + ρ₀ ≤ S₁)
    {σ : ℝ} (hσ : 1 ≤ σ) (h_growth_2 : σ ≤ S₁) (hH : Real.log (∏ α, (q α : ℝ)) ≤ σ ^ 2)
    {Y : approximation_data_field_sieve_construction w (∀ α, ZMod (q α))} {R D o : ℝ}
    (hR : R + 20 * (r + ρ₀ + 1) * σ * (1 + Real.log (σ / δ)) + r + 1 ≤ S₁)
    (hD : D + (r + 1) * S₁ ^ 6 * Real.log S ≤ S / 10 ^ 9) (h : shift_invariance_bounds Y R D o) :
    shift_invariance_bounds (mk_lifted_product_field (q' := q') v ρ₀ Y) (R + 20 * (r + ρ₀ + 1) * σ * (1 + Real.log (σ / δ)) + r + 1)
      (D + (r + 1) * S₁ ^ 6 * Real.log S) (o + (2 * (r + ρ₀) + r + 1) * δ) := by
  intro X hX
  show w.approximation_sequence (lifted_mean_field v ρ₀ Y X) _ _ _
  obtain ⟨ω, hΛ⟩ := hr.leaf_x
  have hS := hr.s_lower_bound_2
  have hS₁ := hr.h_height_lower_bound_2
  have h_s1_le_s := hr.s_one_le_s
  have hr_2 := hr.s1_pow_eight_le_s
  have h_delta_nonneg_3 : 0 < δ := lt_of_lt_of_le (by positivity) hr.delta_lower_bound
  have hδ1 := hr.delta_le_one_3
  have h_delta_bound_3 : (0 : ℝ) ≤ ρ₀ := NNReal.coe_nonneg ρ₀
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have h_s1_nonneg : (0 : ℝ) ≤ S₁ := by linarith
  have hS0 : (0 : ℝ) ≤ S := by linarith
  have s1_sq_le_s : S₁ ^ 2 ≤ S := le_trans (pow_le_pow_right₀ (by linarith) (by norm_num)) hr_2
  have h_sq_ge_self_2 : S₁ ≤ S₁ ^ 2 := by nlinarith
  have h_s_le_sq : S ≤ S ^ 2 := by nlinarith
  have det_diophantine : (10 : ℝ) ^ 6 ≤ S ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hS 3
    norm_num at this ⊢; linarith
  have h_four_le_s1 : (10 : ℝ) ^ 6 ≤ S₁ ^ 4 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 10 ^ 9) hS₁ 4
    norm_num at this ⊢; linarith
  have s1_pow_log_nonneg : 10 ^ 6 * S₁ ^ 2 ≤ S₁ ^ 6 := by
    have := mul_le_mul_of_nonneg_right h_four_le_s1 (pow_nonneg h_s1_nonneg 2)
    calc 10 ^ 6 * S₁ ^ 2 ≤ S₁ ^ 4 * S₁ ^ 2 := this
      _ = S₁ ^ 6 := by ring
  have complexification_tensor_lift : 1 ≤ Real.log S := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  have l_pos : 0 ≤ Real.log S := by linarith
  have h_finrank_le_s : Real.log S ≤ S := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have h_sigma_decomposition : σ / δ ≤ S₁ ^ 2 := by
    rw [div_le_iff₀ h_delta_nonneg_3]
    have : 1 ≤ S₁ * δ := by
      have h_delta_g_le := hr.delta_lower_bound
      rw [div_le_iff₀ (by linarith)] at h_delta_g_le
      linarith
    have h2 := mul_le_mul_of_nonneg_left this h_s1_nonneg
    calc σ ≤ S₁ * 1 := by linarith
      _ ≤ S₁ * (S₁ * δ) := h2
      _ = S₁ ^ 2 * δ := by ring
  have log_nonneg_6 : 0 ≤ Real.log (σ / δ) := Real.log_nonneg (by rw [le_div_iff₀ h_delta_nonneg_3]; linarith)
  set upper_bound_nnreal := 20 * σ * (1 + Real.log (σ / δ)) with hRs
  set term_index_type := 2000 * (σ + 1) with hBs
  have h_pos_product_3 : 0 ≤ upper_bound_nnreal := by rw [hRs]; positivity
  have cartan_nonneg : 0 ≤ term_index_type := by rw [hBs]; linarith
  have cartan_matrix_bound_3 : term_index_type ≤ 4000 * S₁ := by rw [hBs]; linarith
  set T := S ^ 5 with hT
  set ε := 1 / T with hε
  have cumulative_implication : 10 ^ 6 * S ^ 2 ≤ T := by
    have := mul_le_mul_of_nonneg_right det_diophantine (pow_nonneg hS0 2)
    calc 10 ^ 6 * S ^ 2 ≤ S ^ 3 * S ^ 2 := this
      _ = T := by rw [hT]; ring
  have h_sc_lower_bound : 100 ≤ T := by linarith
  have h_lambda_nonneg_2 : T ^ 10 ≤ ω.Λ := by
    rw [hT, ← pow_mul]
    exact le_trans (pow_le_pow_right₀ (by linarith) (by norm_num)) hΛ
  have hε0 : 0 < ε := by rw [hε]; positivity
  have hεδ : 2 * ε ≤ δ := by
    have h1 : 2 * ε ≤ 1 / S := by
      rw [hε, ← mul_div_assoc, mul_one, div_le_div_iff₀ (by linarith) (by linarith)]
      linarith
    exact h1.trans ((one_div_le_one_div_of_le (by linarith) h_s1_le_s).trans hr.delta_lower_bound)
  have epsilon_minus_one_mem : ε ≤ 1 := by linarith
  have h_le_smul_symm : Real.log T = 5 * Real.log S := by rw [hT, Real.log_pow]; norm_num
  set K := 10 ^ 4 * (S₁ + 1) * Real.log T with hK
  have replace_constant_result : S₁ * Real.log S ≤ S₁ ^ 2 * Real.log S := mul_le_mul_of_nonneg_right h_sq_ge_self_2 l_pos
  have hK0 : 0 ≤ K := by rw [hK, h_le_smul_symm]; positivity
  have k_upper_bound : K ≤ 10 ^ 5 * (S₁ * Real.log S) := by
    have h1 : Real.log S ≤ S₁ * Real.log S := le_mul_of_one_le_left l_pos (by linarith)
    rw [hK, h_le_smul_symm]; linarith
  have k_subset_s : K ≤ 10 ^ 5 * S ^ 2 := by
    have h1 : S₁ * Real.log S ≤ S * S := mul_le_mul (by linarith) h_finrank_le_s l_pos hS0
    have h2 : S * S = S ^ 2 := by ring
    linarith
  have hu : uniform_random_variable fun o => add_int_to_zmod (X o).2 (apply_sieve_equidistribution v (lift (X o).1)) := hX.comp (property_of_swap v)
  obtain ⟨y₀, hy₀, hd₀⟩ := h _ hu
  have r_nonneg : 0 ≤ R := field_lifting_and_implicit_function.IsRat.step_function_radius_nonneg hy₀
  have hrR : (0 : ℝ) ≤ r * upper_bound_nnreal := mul_nonneg hr0 h_pos_product_3
  have h_rho_bound_7 : (0 : ℝ) ≤ ρ₀ * upper_bound_nnreal := mul_nonneg h_delta_bound_3 h_pos_product_3
  have h_sum_le_s1 : R + (r * upper_bound_nnreal + ρ₀ * upper_bound_nnreal + upper_bound_nnreal) + r + 1 ≤ S₁ := by
    have : 20 * (r + ρ₀ + 1) * σ * (1 + Real.log (σ / δ)) = r * upper_bound_nnreal + ρ₀ * upper_bound_nnreal + upper_bound_nnreal := by rw [hRs]; ring
    linarith
  have hrε : r * ε ≤ r := mul_le_of_le_one_right hr0 epsilon_minus_one_mem
  have h_mul_distrib : (r : ℝ) * (upper_bound_nnreal + ε) = r * upper_bound_nnreal + r * ε := by ring
  have r_le_s1 : (r : ℝ) ≤ S₁ := by linarith
  have h_rho_le_s1 : (ρ₀ : ℝ) ≤ S₁ := by linarith
  have hL2 : Loc fun o => (X o).2 := hX.1.comp Prod.snd
  have h_coeff_vanishes_2 : H (fun o => (X o).2) ≤ σ ^ 2 := by
    refine (additive_combinatorics_sieve.entropy_upper_bound_log_card hL2).trans (le_trans (le_of_eq ?_) hH)
    rw [Fintype.card_pi]
    simp only [ZMod.card]
    push_cast
    rfl
  have h_inv_hermitian : ∀ i, H (fun o => restrict_zmod_family i (X o).2) ≤ σ ^ 2 := fun i =>
    (entropy_deterministic_map hL2 (fun a b hab => by simp only [hab])).trans h_coeff_vanishes_2
  obtain ⟨s₀, hs₀, approximation_witness, -⟩ := rational_approximation_of_family w.f_prime_additive hL2 hσ h_delta_nonneg_3 hδ1 h_coeff_vanishes_2
  have p_adic_instances : (r : ℝ) * (term_index_type + K) ≤ 2 * 10 ^ 5 * S ^ 2 := by
    have h1 : term_index_type + K ≤ 2 * 10 ^ 5 * (S₁ * S) := by
      have h2 : S₁ * Real.log S ≤ S₁ * S := mul_le_mul_of_nonneg_left h_finrank_le_s h_s1_nonneg
      have h3 : S₁ ≤ S₁ * S := le_mul_of_one_le_right h_s1_nonneg (by linarith)
      linarith
    calc (r : ℝ) * (term_index_type + K) ≤ S₁ * (2 * 10 ^ 5 * (S₁ * S)) :=
          mul_le_mul r_le_s1 h1 (by positivity) h_s1_nonneg
      _ = 2 * 10 ^ 5 * (S₁ ^ 2 * S) := by ring
      _ ≤ 2 * 10 ^ 5 * (S * S) := by gcongr
      _ = 2 * 10 ^ 5 * S ^ 2 := by ring
  have valuation_bound_10 : (r : ℝ) * (term_index_type + K) ≤ T := by linarith
  have hlen : ((((Finset.range r).toList.map
      (fun i => kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => restrict_zmod_family i (X o).2)).length : ℕ) : ℝ) = r := by
    rw [List.length_map, Finset.length_toList, Finset.card_range]
  have h_foldr_zero := rational_approximation_sum_private (w := w) (δ := δ) (K := K) ω h_sc_lower_bound (le_of_eq hε.symm) epsilon_minus_one_mem h_lambda_nonneg_2
    h_pos_product_3 cartan_nonneg hK0 (by linarith) (by linarith)
    ((Finset.range r).toList.map (fun i => kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => restrict_zmod_family i (X o).2))
    (by
      intro x hx
      rw [List.mem_map] at hx
      obtain ⟨i, -, rfl⟩ := hx
      obtain ⟨s, hs, theorem_aux, -⟩ := rational_approximation_of_family w.f_prime_additive (hX.1.comp fun a => restrict_zmod_family i a.2) hσ h_delta_nonneg_3 hδ1 (h_inv_hermitian i)
      exact ⟨s, hs, theorem_aux⟩)
    (by rw [hlen]; linarith) (by rw [hlen]; exact valuation_bound_10)
    (by rw [hlen, hK]; gcongr; all_goals linarith)
  rw [hlen] at h_foldr_zero
  obtain ⟨u₁, hu₁, h_u_eq⟩ := h_foldr_zero
  have hspec_applied := IsRat.smul w.f_prime_additive hs₀ ρ₀
  have rho_le_iterate : (ρ₀ : ℝ) * term_index_type ≤ 4000 * S := by
    have h1 := mul_le_mul h_rho_le_s1 cartan_matrix_bound_3 cartan_nonneg h_s1_nonneg
    have h2 : S₁ * (4000 * S₁) = 4000 * S₁ ^ 2 := by ring
    linarith
  obtain ⟨sum_problem_instance_parameters, hu₂, h_approx_bound_5, -⟩ := rational_approximation_sum_existence w.f_prime_additive ω h_sc_lower_bound (le_of_eq hε.symm) epsilon_minus_one_mem (by linarith)
    (by linarith) valuation_bound_10 (by linarith) h_lambda_nonneg_2 hu₁ hspec_applied
  have hb1 : 10 ^ 4 * (r * (upper_bound_nnreal + ε) + ρ₀ * upper_bound_nnreal + 1) * Real.log T ≤ K := by
    rw [hK]; gcongr; all_goals linarith
  have hb2 : 10 ^ 4 * (R + (r * (upper_bound_nnreal + ε) + ρ₀ * upper_bound_nnreal + ε) + 1) * Real.log T ≤ K := by
    rw [hK]; gcongr; all_goals linarith
  have h_linear_bound_6 : r * (term_index_type + K) + ρ₀ * term_index_type + K ≤ T := by linarith
  have h_d_in_adjoin : D ≤ T := by
    have : 0 ≤ (r + 1) * S₁ ^ 6 * Real.log S := by positivity
    linarith
  obtain ⟨u₃, hu₃, h_approx_bound_3, -⟩ := rational_approximation_sum_existence w.f_prime_additive ω h_sc_lower_bound (le_of_eq hε.symm) epsilon_minus_one_mem (by linarith)
    (by linarith) h_d_in_adjoin (by linarith) h_lambda_nonneg_2 hy₀ hu₂
  refine ⟨u₃, hu₃.mono ?_ ?_, ?_⟩
  · have : 20 * (r + ρ₀ + 1) * σ * (1 + Real.log (σ / δ)) = r * upper_bound_nnreal + ρ₀ * upper_bound_nnreal + upper_bound_nnreal := by rw [hRs]; ring
    rw [this]
    linarith
  · have hA1 : term_index_type + K ≤ S₁ ^ 6 * Real.log S := by
      have h1 : S₁ ≤ S₁ * Real.log S := le_mul_of_one_le_right h_s1_nonneg complexification_tensor_lift
      have h2 := mul_le_mul_of_nonneg_right s1_pow_log_nonneg l_pos
      linarith
    have hA2 : ρ₀ * term_index_type + 2 * K ≤ S₁ ^ 6 * Real.log S := by
      have h1 := mul_le_mul h_rho_le_s1 cartan_matrix_bound_3 cartan_nonneg h_s1_nonneg
      have h3 : S₁ ^ 2 ≤ S₁ ^ 2 * Real.log S := le_mul_of_one_le_right (by positivity) complexification_tensor_lift
      have h2 := mul_le_mul_of_nonneg_right s1_pow_log_nonneg l_pos
      have h4 : S₁ * (4000 * S₁) = 4000 * S₁ ^ 2 := by ring
      have h5 : 0 ≤ S₁ ^ 2 * Real.log S := by positivity
      linarith
    have coeff_map_2 := mul_le_mul_of_nonneg_left hA1 hr0
    linarith
  · have h1 := normed_smul_metric_space.op_lipschitz y₀ sum_problem_instance_parameters (Y.Y fun o => add_int_to_zmod (X o).2 (apply_sieve_equidistribution v (lift (X o).1)))
      (span_of_finset_pairwise (Finset.range r) (fun i => kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => restrict_zmod_family i (X o).2) ⊞₂
        ρ₀ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => (X o).2)
    have h2 := normed_smul_metric_space.op_lipschitz u₁ (ρ₀ • s₀)
      (span_of_finset_pairwise (Finset.range r) (fun i => kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => restrict_zmod_family i (X o).2))
      (ρ₀ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => (X o).2)
    rw [normed_smul_metric_space.dist_smul_nnreal] at h2
    have h3 := mul_le_mul_of_nonneg_left approximation_witness h_delta_bound_3
    have h4 := dist_triangle u₃ (y₀ ⊞₂ sum_problem_instance_parameters) ((Y.Y fun o => add_int_to_zmod (X o).2 (apply_sieve_equidistribution v (lift (X o).1))) ⊞₂
      (span_of_finset_pairwise (Finset.range r) (fun i => kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => restrict_zmod_family i (X o).2) ⊞₂
        ρ₀ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => (X o).2))
    have h5 := dist_triangle sum_problem_instance_parameters (u₁ ⊞₂ ρ₀ • s₀)
      (span_of_finset_pairwise (Finset.range r) (fun i => kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => restrict_zmod_family i (X o).2) ⊞₂
        ρ₀ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => (X o).2)
    have hbF : span_of_finset_pairwise (Finset.range r) (fun i => kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => restrict_zmod_family i (X o).2) =
        ((Finset.range r).toList.map (fun i => kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => restrict_zmod_family i (X o).2)).foldr
          (· ⊞₂ ·) 0 := rfl
    rw [← hbF] at h_u_eq
    have reduction_coordinate_height_dichotomy := mul_le_mul_of_nonneg_left hεδ hr0
    have h7 : 0 ≤ (r : ℝ) * δ := mul_nonneg hr0 h_delta_nonneg_3.le
    have z_sub_x_ne_zero : 0 ≤ (ρ₀ : ℝ) * δ := mul_nonneg h_delta_bound_3 h_delta_nonneg_3.le
    show dist u₃ ((Y.Y fun o => add_int_to_zmod (X o).2 (apply_sieve_equidistribution v (lift (X o).1))) ⊞₂
      (span_of_finset_pairwise (Finset.range r) (fun i => kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => restrict_zmod_family i (X o).2) ⊞₂
        ρ₀ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => (X o).2)) ≤ _
    linarith

end spectral_character_approximation.sieve_equidistribution.rational_approximation_lift
