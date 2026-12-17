module
public import Proofs.zmod_tuple_bijections

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.Filter.entropy_cardinality_bounds

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.Filter

theorem entropy_bound_by_log_card_entropy_cardinality_bounds {Γ : Type} [Fintype Γ] {Z : product_finite_type → Γ} (h : Loc Z) :
    H Z ≤ Real.log (Fintype.card Γ) := by
  obtain ⟨I, hI⟩ := h
  rw [entropy_depends_on_restriction hI]
  exact gl_index_type.entropy_upper_bound_log_card _

theorem integer_interval_card_bound (pairwise_ord_bounded : ℝ) :
    ((Finset.Icc (-⌊pairwise_ord_bounded⌋) ⌊pairwise_ord_bounded⌋).card : ℝ) ≤ 2 * max pairwise_ord_bounded 0 + 1 := by
  rw [Int.card_Icc]
  rcases le_or_gt 0 ⌊pairwise_ord_bounded⌋ with hF | hF
  · have e : (((⌊pairwise_ord_bounded⌋ + 1 - -⌊pairwise_ord_bounded⌋).toNat : ℕ) : ℤ) = 2 * ⌊pairwise_ord_bounded⌋ + 1 := by
      rw [Int.toNat_of_nonneg (by omega)]; ring
    have e' : (((⌊pairwise_ord_bounded⌋ + 1 - -⌊pairwise_ord_bounded⌋).toNat : ℕ) : ℝ) = 2 * (⌊pairwise_ord_bounded⌋ : ℝ) + 1 := by
      rw [← Int.cast_natCast, e]; push_cast; ring
    rw [e']
    have h1 := Int.floor_le pairwise_ord_bounded
    have h2 := le_max_left pairwise_ord_bounded 0
    linarith
  · rw [Int.toNat_eq_zero.mpr (by omega)]
    simp only [Nat.cast_zero]
    have := le_max_right pairwise_ord_bounded 0
    linarith

theorem log_bound_by_quadratic (pairwise_ord_bounded Θ : ℝ) (nonvanishing_log_representation : Real.log pairwise_ord_bounded ≤ Θ ^ 2) :
    Real.log (2 * max pairwise_ord_bounded 0 + 1) ≤ Θ ^ 2 + 2 := by
  have hΘ := sq_nonneg Θ
  rcases le_or_gt pairwise_ord_bounded 1 with h1 | h1
  · have h0 := le_max_right pairwise_ord_bounded 0
    have hpos : 0 < 2 * max pairwise_ord_bounded 0 + 1 := by linarith
    have hle : max pairwise_ord_bounded 0 ≤ 1 := max_le h1 zero_le_one
    have := Real.log_le_sub_one_of_pos hpos
    linarith
  · have hm : max pairwise_ord_bounded 0 = pairwise_ord_bounded := max_eq_left (by linarith)
    rw [hm]
    have r_nonneg : 0 < pairwise_ord_bounded := by linarith
    have h3 : 2 * pairwise_ord_bounded + 1 ≤ 3 * pairwise_ord_bounded := by linarith
    have h4 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
    calc Real.log (2 * pairwise_ord_bounded + 1) ≤ Real.log (3 * pairwise_ord_bounded) := Real.log_le_log (by linarith) h3
      _ = Real.log 3 + Real.log pairwise_ord_bounded := Real.log_mul (by norm_num) r_nonneg.ne'
      _ ≤ Θ ^ 2 + 2 := by linarith

theorem card_bound_injective_eval {κ m N : ℕ} [NeZero N] (𝓔 : Finset (is_norm_on_R2 κ m → ℤ))
    (hinj : Function.Injective (lifted_eval 𝓔 N)) (pairwise_ord_bounded : ℝ) (hR : ∀ x α, |(lifted_eval 𝓔 N x α : ℝ)| ≤ pairwise_ord_bounded) :
    Fintype.card (lifted_state 𝓔 N) ≤ (Finset.Icc (-⌊pairwise_ord_bounded⌋) ⌊pairwise_ord_bounded⌋).card ^ (κ * (m + 1)) := by
  classical
  have hmem : ∀ x α, lifted_eval 𝓔 N x α ∈ Finset.Icc (-⌊pairwise_ord_bounded⌋) ⌊pairwise_ord_bounded⌋ := by
    intro x α
    have h := abs_le.mp (hR x α)
    rw [Finset.mem_Icc]
    constructor
    · have h' : ((-lifted_eval 𝓔 N x α : ℤ) : ℝ) ≤ pairwise_ord_bounded := by push_cast; linarith [h.1]
      have := Int.le_floor.mpr h'
      omega
    · exact Int.le_floor.mpr h.2
  let g : lifted_state 𝓔 N → (is_norm_on_R2 κ m → ↥(Finset.Icc (-⌊pairwise_ord_bounded⌋) ⌊pairwise_ord_bounded⌋)) := fun x α => ⟨lifted_eval 𝓔 N x α, hmem x α⟩
  have hg : Function.Injective g := by
    intro x y hxy
    apply hinj
    funext α
    exact congrArg Subtype.val (congrFun hxy α)
  calc Fintype.card (lifted_state 𝓔 N) ≤ Fintype.card (is_norm_on_R2 κ m → ↥(Finset.Icc (-⌊pairwise_ord_bounded⌋) ⌊pairwise_ord_bounded⌋)) :=
        Fintype.card_le_of_injective g hg
    _ = (Finset.Icc (-⌊pairwise_ord_bounded⌋) ⌊pairwise_ord_bounded⌋).card ^ (κ * (m + 1)) := by
        rw [Fintype.card_fun, Fintype.card_coe, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

theorem main_entropy_bound_existence : ∃ c : ℕ, ∀ (C : ℕ) (sc : sieve_parameter_context) (g : Parameters) (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0)
    (i₀ kl uniform_zero_bound : ℕ), lifting_structure_weighted_triple_approximation C c sc g ε Θ r κ m N ϖ i₀ kl uniform_zero_bound →
    ∀ 𝓔 : Finset (is_norm_on_R2 κ m → ℤ), Function.Injective (lifted_eval 𝓔 N) →
    ∀ pairwise_ord_bounded : ℝ, (∀ x α, |(lifted_eval 𝓔 N x α : ℝ)| ≤ pairwise_ord_bounded) → Real.log pairwise_ord_bounded ≤ Θ ^ 2 →
    ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)], (∀ i, Real.log (Q i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
      (∀ Z : product_finite_type → lifted_state 𝓔 N, Loc Z → H Z ≤ sc.T ^ (1 / 900 : ℝ)) ∧
      (∀ Z : product_finite_type → ultrametric_germ_davenport (κ := κ) Q, Loc Z → H Z ≤ sc.T ^ (1 / 900 : ℝ)) := by
  refine ⟨18000, ?_⟩
  intro C sc g ε Θ r κ m N _ ϖ i₀ kl uniform_zero_bound hS 𝓔 hinj pairwise_ord_bounded hR nonvanishing_log_representation Q _ hQ
  have hΘ : (100 : ℝ) ≤ Θ := hS.hundred_le_Theta
  have hT : Θ ^ 18000 ≤ sc.T := hS.theta_power_le_threshold
  have valuation_subring_integral : 0 ≤ sc.T := le_trans (by norm_num) sc.sc_T_lower_bound
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = sc.T ^ ((1 : ℝ) / 9000) := ⟨_, rfl⟩
  have hu0 : 0 ≤ u := by rw [hu]; positivity
  have hensel_iteration_witness : Θ ^ 2 ≤ u := by
    have h1 : ((Θ ^ 2) ^ (9000 : ℕ)) ^ (((9000 : ℕ) : ℝ)⁻¹) = Θ ^ 2 :=
      Real.pow_rpow_inv_natCast (by positivity) (by norm_num)
    have h2 : ((Θ ^ 2) ^ (9000 : ℕ)) ^ (((9000 : ℕ) : ℝ)⁻¹) ≤ sc.T ^ (((9000 : ℕ) : ℝ)⁻¹) :=
      Real.rpow_le_rpow (by positivity)
        (by calc (Θ ^ 2) ^ (9000 : ℕ) = Θ ^ 18000 := by ring
              _ ≤ sc.T := hT) (by positivity)
    rw [h1] at h2
    rw [hu]
    convert h2 using 2
    norm_num
  have hu1 : 1 ≤ u := le_trans (by nlinarith) hensel_iteration_witness
  have h_pow_eq_2 : sc.T ^ (1 / 900 : ℝ) = u ^ 10 := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul valuation_subring_integral]; norm_num
  have h_finrank_bound_4 : sc.T ^ (1 / 1000 : ℝ) = u ^ 9 := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul valuation_subring_integral]; norm_num
  have hK : ((κ * (m + 1) : ℕ) : ℝ) ≤ Θ * (Θ + 1) := by
    push_cast
    have hm : (m : ℝ) ≤ Θ := le_trans (by exact_mod_cast hS.m_le_r) hS.r_le
    exact mul_le_mul hS.kappa_le_theta_3 (by linarith) (by positivity) (by linarith)
  refine ⟨fun Z one_point_weighted_sum_probabilistic_independence_bounds => ?_, fun Z one_point_weighted_sum_probabilistic_independence_bounds => ?_⟩
  · refine (entropy_bound_by_log_card_entropy_cardinality_bounds one_point_weighted_sum_probabilistic_independence_bounds).trans ?_
    rw [h_pow_eq_2]
    have hB := integer_interval_card_bound pairwise_ord_bounded
    have hc := card_bound_injective_eval 𝓔 hinj pairwise_ord_bounded hR
    have valuation_bound_10 := log_bound_by_quadratic pairwise_ord_bounded Θ nonvanishing_log_representation
    have h_log_card_bound_4 : Real.log (Fintype.card (lifted_state 𝓔 N)) ≤ ((κ * (m + 1) : ℕ) : ℝ) * (Θ ^ 2 + 2) := by
      rcases Nat.eq_zero_or_pos (Fintype.card (lifted_state 𝓔 N)) with h0 | h0
      · rw [h0, Nat.cast_zero, Real.log_zero]; positivity
      · have hcR : (Fintype.card (lifted_state 𝓔 N) : ℝ) ≤ (2 * max pairwise_ord_bounded 0 + 1) ^ (κ * (m + 1)) := by
          calc (Fintype.card (lifted_state 𝓔 N) : ℝ)
              ≤ (((Finset.Icc (-⌊pairwise_ord_bounded⌋) ⌊pairwise_ord_bounded⌋).card ^ (κ * (m + 1)) : ℕ) : ℝ) := by exact_mod_cast hc
            _ = ((Finset.Icc (-⌊pairwise_ord_bounded⌋) ⌊pairwise_ord_bounded⌋).card : ℝ) ^ (κ * (m + 1)) := by push_cast; ring
            _ ≤ _ := pow_le_pow_left₀ (by positivity) hB _
        calc Real.log (Fintype.card (lifted_state 𝓔 N)) ≤ Real.log ((2 * max pairwise_ord_bounded 0 + 1) ^ (κ * (m + 1))) :=
              Real.log_le_log (by exact_mod_cast h0) hcR
          _ = ((κ * (m + 1) : ℕ) : ℝ) * Real.log (2 * max pairwise_ord_bounded 0 + 1) := Real.log_pow _ _
          _ ≤ _ := mul_le_mul_of_nonneg_left valuation_bound_10 (by positivity)
    have ha : Θ + 1 ≤ Θ ^ 2 := by nlinarith
    have hb : Θ ^ 2 + 2 ≤ Θ ^ 3 := by nlinarith
    calc Real.log (Fintype.card (lifted_state 𝓔 N)) ≤ ((κ * (m + 1) : ℕ) : ℝ) * (Θ ^ 2 + 2) := h_log_card_bound_4
      _ ≤ Θ * (Θ + 1) * (Θ ^ 2 + 2) := mul_le_mul_of_nonneg_right hK (by positivity)
      _ ≤ Θ * Θ ^ 2 * Θ ^ 3 := by gcongr
      _ = (Θ ^ 2) ^ 3 := by ring
      _ ≤ u ^ 3 := pow_le_pow_left₀ (by positivity) hensel_iteration_witness 3
      _ ≤ u ^ 10 := pow_le_pow_right₀ hu1 (by norm_num)
  · refine (entropy_bound_by_log_card_entropy_cardinality_bounds one_point_weighted_sum_probabilistic_independence_bounds).trans ?_
    rw [h_pow_eq_2]
    have hcard : (Fintype.card (ultrametric_germ_davenport (κ := κ) Q) : ℝ) = ∏ α : is_norm_on_R2 κ m, (Q α.2 : ℝ) := by
      rw [Fintype.card_pi]; push_cast; simp only [ZMod.card]
    rw [hcard, Real.log_prod (fun α _ => by exact_mod_cast (NeZero.ne (Q α.2)))]
    have h_im_sq_bound : 0 ≤ u ^ 9 := pow_nonneg hu0 9
    have hsum : ∑ α : is_norm_on_R2 κ m, Real.log (Q α.2) ≤ ((κ * (m + 1) : ℕ) : ℝ) * (u ^ 9 / 2) := by
      have := Finset.sum_le_card_nsmul (Finset.univ : Finset (is_norm_on_R2 κ m)) (fun α => Real.log (Q α.2))
        (u ^ 9 / 2) (fun α _ => by have := hQ α.2; rwa [h_finrank_bound_4] at this)
      rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul] at this
      exact_mod_cast this
    have h_defect_lower_bound : 0 ≤ Θ - 1 := by linarith
    have h_cast_nonneg_4 : 0 ≤ Θ := by linarith
    calc _ ≤ ((κ * (m + 1) : ℕ) : ℝ) * (u ^ 9 / 2) := hsum
      _ ≤ Θ * (Θ + 1) * (u ^ 9 / 2) := mul_le_mul_of_nonneg_right hK (by positivity)
      _ ≤ Θ ^ 2 * u ^ 9 := by nlinarith [mul_nonneg (mul_nonneg h_im_sq_bound h_cast_nonneg_4) h_defect_lower_bound]
      _ ≤ u * u ^ 9 := mul_le_mul_of_nonneg_right hensel_iteration_witness h_im_sq_bound
      _ = u ^ 10 := by ring

end spectral_character_approximation.Filter.entropy_cardinality_bounds
