module
public import Proofs.weighted_entropy_defs
public import Proofs.mod_reduction_gauss_sum
public import Proofs.rational_approximation_projection
public import Proofs.zmod_lift_independence
public import Proofs.product_barycenter_decomposition
public import Proofs.additive_combinatorics_sieve_9
public import Proofs.residual_pairing_vanishing

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve.amfm_entropy_decomposition
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.normed_smul_metric_space additive_combinatorics_sieve

variable {K : Type} [Field K] (W : admissible_structure_entropy_decomposition_determinant K) {σ : Type} [Fintype σ] [DecidableEq σ] {q Ω v : σ → ℕ}
  [∀ α, NeZero (q α)] [∀ α, NeZero (v α)]

theorem weighted_sum_bound_amfm_entropy_decomposition (hK : ∃ a : K, a ≠ 0 ∧ a ≠ 1) (hq : ∀ α, q α = Ω α * v α) {X : ∀ α, product_finite_type → ZMod (q α)} (hX : uniform_random_variable fun ω α => X α ω)
    (P : Nat.Primes) (pointwise_sum_lift : σ → ℝ≥0) (hsi : ∀ α, pointwise_sum_lift α ≤ 1) {T : ℝ} (hT : ∀ α, Real.log ((P : ℕ) * q α) ≤ T) :
    norm_from_origin (span_of_finset_pairwise Finset.univ fun α => pointwise_sum_lift α • kernel_quotient_path_construction W (shifted_pair (slice_by_fixed_q (P : ℕ) (lift_vec_to_O (X α))) (mod_reduction_by_division (Ω α) (v α) (X α)))) ≤
      √((Fintype.card σ : ℝ) * T) := by
  have hP : NeZero (P : ℕ) := ⟨P.2.ne_zero⟩
  have hI := shifted_family_equidistributed (Ω := Ω) (v := v) (P : ℕ) hX
  have bilinear_sum_eq : (span_of_finset_pairwise Finset.univ fun α => pointwise_sum_lift α • kernel_quotient_path_construction W (shifted_pair (slice_by_fixed_q (P : ℕ) (lift_vec_to_O (X α))) (mod_reduction_by_division (Ω α) (v α) (X α)))) =
      matrix_patch W (fun α => shifted_pair (slice_by_fixed_q (P : ℕ) (lift_vec_to_O (X α))) (mod_reduction_by_division (Ω α) (v α) (X α))) pointwise_sum_lift := rfl
  have hsq : norm_from_origin (matrix_patch W (fun α => shifted_pair (slice_by_fixed_q (P : ℕ) (lift_vec_to_O (X α))) (mod_reduction_by_division (Ω α) (v α) (X α))) pointwise_sum_lift) ^ 2 ≤
      (Fintype.card σ : ℝ) * T := by
    rw [← norm_sq_eq_sq_norm, pairing_of_weighted_sums_formula W hK hI hI.1]
    rw [show (Fintype.card σ : ℝ) * T = ∑ _α : σ, T by simp]
    refine Finset.sum_le_sum fun α _ => ?_
    have h_val_pos : v α ≤ q α := by
      rw [hq α]
      have : Ω α ≠ 0 := fun h => NeZero.ne (q α) (by rw [hq α, h, zero_mul])
      exact Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero this)
    have hH : H (shifted_pair (slice_by_fixed_q (P : ℕ) (lift_vec_to_O (X α))) (mod_reduction_by_division (Ω α) (v α) (X α))) ≤ T := by
      refine (entropy_upper_bound_log_card (hI.1 α)).trans (le_trans ?_ (hT α))
      rw [Fintype.card_prod, ZMod.card, ZMod.card]
      have h0 : (0 : ℝ) < (P : ℕ) * v α := by
        have := NeZero.pos (v α); have := P.2.pos; positivity
      push_cast
      apply Real.log_le_log h0
      have : (v α : ℝ) ≤ q α := by exact_mod_cast h_val_pos
      have : (0 : ℝ) ≤ (P : ℕ) := by positivity
      nlinarith
    have valuation_subring_integral : 0 ≤ T := by
      refine le_trans (Real.log_nonneg ?_) (hT α)
      have := NeZero.pos (q α); have := P.2.pos
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
    have hs0 : (0 : ℝ) ≤ pointwise_sum_lift α := (pointwise_sum_lift α).2
    have hs1 : (pointwise_sum_lift α : ℝ) ≤ 1 := by exact_mod_cast hsi α
    have : (pointwise_sum_lift α : ℝ) * pointwise_sum_lift α ≤ 1 := by nlinarith
    nlinarith
  rw [bilinear_sum_eq]
  exact Real.le_sqrt_of_sq_le hsq

theorem dist_bound_under_group_action (hK : ∃ a : K, a ≠ 0 ∧ a ≠ 1) (hq : ∀ α, q α = Ω α * v α) {X : ∀ α, product_finite_type → ZMod (q α)} (P : Nat.Primes) {n : ℕ}
    {valuation_and_derivative_properties : product_finite_type → Fin n → σ → ZMod (P : ℕ)} (h_ratio_le : uniform_random_variable (shifted_pair (fun ω α => X α ω) valuation_and_derivative_properties)) (pointwise_sum_lift : σ → ℝ≥0)
    (hsi : ∀ α, pointwise_sum_lift α ≤ 1) {T τ : ℝ} (hT : ∀ α, Real.log ((P : ℕ) * q α) ≤ T) (hτ : ∀ α, (P : ℝ) / Ω α ≤ τ)
    (h_scaling : τ ≤ 1 / 4) (k : Fin n) (g : ↥equiv_relabeling_as_monodromy_matrix)
    (hg : (∀ α, loc_action g (X α) = shift_label (X α) fun ω => ((valuation_and_derivative_properties ω k α).val : ℤ)) ∧ loc_action g valuation_and_derivative_properties = valuation_and_derivative_properties) :
    dist (g • span_of_finset_pairwise Finset.univ fun α => pointwise_sum_lift α • kernel_quotient_path_construction W (shifted_pair (slice_by_fixed_q (P : ℕ) (lift_vec_to_O (X α))) (mod_reduction_by_division (Ω α) (v α) (X α))))
      (span_of_finset_pairwise Finset.univ fun α => pointwise_sum_lift α • kernel_quotient_path_construction W (shifted_pair (lift_to_indexed_zmod (P : ℕ) n Ω v X valuation_and_derivative_properties (.inl (k, α)))
        (lift_to_indexed_zmod (P : ℕ) n Ω v X valuation_and_derivative_properties (.inr α)))) ≤ √(Fintype.card σ : ℝ) * (2 * entropy_growth_bound (2 * τ) T) := by
  have hP : NeZero (P : ℕ) := ⟨P.2.ne_zero⟩
  classical
  obtain ⟨h_det_unit, h_unique_2, prob_ind_bounds_2⟩ := indep_pair_iff_probabilistic_independence_bounds_3.mp h_ratio_le
  obtain ⟨h_analytic_at, hXI⟩ := indep_pi_iff.mp h_det_unit
  set joint_eigenvector : σ → product_finite_type → ℤ := fun α ω => ((valuation_and_derivative_properties ω k α).val : ℤ) with aeval_sum_elim_eq
  set Z : ∀ α, product_finite_type → ZMod (P : ℕ) × ZMod (v α) := fun α => shifted_pair (slice_by_fixed_q (P : ℕ) (lift_vec_to_O (shift_label (X α) (joint_eigenvector α))))
    (mod_reduction_by_division (Ω α) (v α) (shift_label (X α) (joint_eigenvector α))) with one_point_weighted_sum_probabilistic_independence_bounds
  set Z' : ∀ α, product_finite_type → ZMod (P : ℕ) × ZMod (v α) := fun α => shifted_pair (lift_to_indexed_zmod (P : ℕ) n Ω v X valuation_and_derivative_properties (.inl (k, α)))
    (lift_to_indexed_zmod (P : ℕ) n Ω v X valuation_and_derivative_properties (.inr α)) with hZ'
  have pairing_le_b := joint_independence_from_slice h_ratio_le
  have h_gamma_bound : mutually_independent fun α => shifted_pair (Z α) (Z' α) := by
    refine mutually_independent.equidistribution_transfer_additive_combinatorics_sieve pairing_le_b fun α => ?_
    intro ω ω' h
    simp only [shifted_pair, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    have h3 : valuation_and_derivative_properties ω k α = valuation_and_derivative_properties ω' k α := congrFun h2 k
    simp only [one_point_weighted_sum_probabilistic_independence_bounds, hZ', aeval_sum_elim_eq, shifted_pair, lift_to_indexed_zmod, shift_label, slice_by_fixed_q, lift_vec_to_O, mod_reduction_by_division, h1, h3]
  have hL : ∀ α, Loc (Z α) := fun α => (h_gamma_bound.1 α).comp Prod.fst
  have hL' : ∀ α, Loc (Z' α) := fun α => (h_gamma_bound.1 α).comp Prod.snd
  have coeff_eval_eq : g • (span_of_finset_pairwise Finset.univ fun α => pointwise_sum_lift α • kernel_quotient_path_construction W (shifted_pair (slice_by_fixed_q (P : ℕ) (lift_vec_to_O (X α))) (mod_reduction_by_division (Ω α) (v α) (X α)))) =
      matrix_patch W Z pointwise_sum_lift := by
    rw [smul_finite_sum]
    unfold matrix_patch
    refine congrArg _ (funext fun α => ?_)
    rw [smul_comm, W_equivariance g ((shifted_family_equidistributed (Ω := Ω) (v := v) (P : ℕ) h_det_unit).1 α)]
    congr 2
    show shifted_pair (slice_by_fixed_q (P : ℕ) (lift_vec_to_O (loc_action g (X α)))) (mod_reduction_by_division (Ω α) (v α) (loc_action g (X α))) = _
    rw [hg.1 α]
  rw [coeff_eval_eq]
  have hd := dist_bound_additive_combinatorics_sieve W hK h_gamma_bound hL hL' pointwise_sum_lift
  have h_val_pos : ∀ α, (Ω α : ℝ) ≤ q α ∧ (0 : ℝ) < Ω α := fun α => by
    have sym_implies : Ω α ≠ 0 := fun h => NeZero.ne (q α) (by rw [hq α, h, zero_mul])
    refine ⟨?_, by exact_mod_cast Nat.pos_of_ne_zero sym_implies⟩
    rw [hq α]; push_cast
    have : (1 : ℝ) ≤ v α := by exact_mod_cast NeZero.one_le
    have : (0 : ℝ) ≤ Ω α := by positivity
    nlinarith
  have hper : ∀ α, dist (kernel_quotient_path_construction W (Z α)) (kernel_quotient_path_construction W (Z' α)) ≤ 2 * entropy_growth_bound (2 * τ) T := by
    intro α
    have h_ae_linear : Indep (X α) (joint_eigenvector α) :=
      Indep.mono prob_ind_bounds_2 (fun ω ω' h => congrFun h α) (fun ω ω' h => by simp only [aeval_sum_elim_eq, h])
    have hB := shifted_count_bound_additive_combinatorics_sieve (P := (P : ℕ)) (h_analytic_at α) (joint_eigenvector := joint_eigenvector α)
      (fun ω => ⟨by positivity, by simp only [aeval_sum_elim_eq]; exact_mod_cast (valuation_and_derivative_properties ω k α).val_lt⟩)
    have hC := independent_zmod_discrepancy_bound (hq α) (h_analytic_at α) h_ae_linear (B := (P : ℕ))
      (fun ω => ⟨by positivity, by simp only [aeval_sum_elim_eq]; exact_mod_cast (valuation_and_derivative_properties ω k α).val_lt⟩)
    have hpr : probability_x (fun ω => Z α ω ≠ Z' α ω) ≤ 2 * τ := by
      refine le_trans (modular_update_probability.measure_subadditivity_union fun ω h1 h2 h => ?_) (add_le_add hB hC) |>.trans ?_
      · apply h
        simp only [one_point_weighted_sum_probabilistic_independence_bounds, hZ', shifted_pair, lift_to_indexed_zmod, mod_reduction_by_division, Prod.mk.injEq]
        refine ⟨?_, not_not.mp h2⟩
        rw [not_not.mp h1]
        simp [aeval_sum_elim_eq]
      · have h1 : (P : ℝ) / q α ≤ (P : ℝ) / Ω α :=
          div_le_div_of_nonneg_left (by positivity) (h_val_pos α).2 (h_val_pos α).1
        linarith [hτ α]
    have nonvanishing_log_representation : Real.log (Fintype.card (ZMod (P : ℕ) × ZMod (v α)) : ℝ) ≤ T := by
      refine le_trans ?_ (hT α)
      rw [Fintype.card_prod, ZMod.card, ZMod.card]
      have h0 : (0 : ℝ) < (P : ℕ) * v α := by
        have := NeZero.pos (v α); have := P.2.pos; positivity
      push_cast
      apply Real.log_le_log h0
      have h_val_lt_one_8 : (v α : ℝ) ≤ q α := by
        rw [hq α]; push_cast
        have : (1 : ℝ) ≤ Ω α := by
          have := (h_val_pos α).2
          have sym_implies : Ω α ≠ 0 := fun h => NeZero.ne (q α) (by rw [hq α, h, zero_mul])
          exact_mod_cast Nat.one_le_iff_ne_zero.mpr sym_implies
        have : (0 : ℝ) ≤ v α := by positivity
        nlinarith
      have : (0 : ℝ) ≤ (P : ℕ) := by positivity
      nlinarith
    exact local_zeta_distance_bound W (hL α) (hL' α) hpr (by linarith) nonvanishing_log_representation
  have hφ : 0 ≤ 2 * entropy_growth_bound (2 * τ) T := by unfold entropy_growth_bound; positivity
  have hsq : dist (matrix_patch W Z pointwise_sum_lift) (matrix_patch W Z' pointwise_sum_lift) ^ 2 ≤ (Fintype.card σ : ℝ) * (2 * entropy_growth_bound (2 * τ) T) ^ 2 := by
    refine hd.trans ?_
    rw [show (Fintype.card σ : ℝ) * (2 * entropy_growth_bound (2 * τ) T) ^ 2 = ∑ _α : σ, (2 * entropy_growth_bound (2 * τ) T) ^ 2 by simp]
    refine Finset.sum_le_sum fun α _ => ?_
    have hs0 : (0 : ℝ) ≤ pointwise_sum_lift α := (pointwise_sum_lift α).2
    have hs1 : (pointwise_sum_lift α : ℝ) ≤ 1 := by exact_mod_cast hsi α
    have moller_character_formula := dist_nonneg (x := kernel_quotient_path_construction W (Z α)) (y := kernel_quotient_path_construction W (Z' α))
    have h2 : dist (kernel_quotient_path_construction W (Z α)) (kernel_quotient_path_construction W (Z' α)) ^ 2 ≤ (2 * entropy_growth_bound (2 * τ) T) ^ 2 := pow_le_pow_left₀ moller_character_formula (hper α) 2
    have : (pointwise_sum_lift α : ℝ) ^ 2 ≤ 1 := by nlinarith
    have : (0 : ℝ) ≤ dist (kernel_quotient_path_construction W (Z α)) (kernel_quotient_path_construction W (Z' α)) ^ 2 := by positivity
    nlinarith
  show dist (matrix_patch W Z pointwise_sum_lift) (matrix_patch W Z' pointwise_sum_lift) ≤ _
  rw [← Real.sqrt_sq hφ, ← Real.sqrt_mul (by positivity)]
  exact Real.le_sqrt_of_sq_le hsq

theorem convolution_identity_amfm_entropy_decomposition (hK : ∃ a : K, a ≠ 0 ∧ a ≠ 1) (hq : ∀ α, q α = Ω α * v α) {X : ∀ α, product_finite_type → ZMod (q α)}
    {P n : ℕ} [NeZero P] {valuation_and_derivative_properties : product_finite_type → Fin n → σ → ZMod P} (h_ratio_le : uniform_random_variable (shifted_pair (fun ω α => X α ω) valuation_and_derivative_properties))
    (pointwise_sum_lift : σ → ℝ≥0) (hsi : ∀ α, pointwise_sum_lift α ≤ 1) :
    span_of_finset_pairwise Finset.univ (fun k : Fin n => span_of_finset_pairwise Finset.univ fun α => pointwise_sum_lift α • kernel_quotient_path_construction W (shifted_pair (lift_to_indexed_zmod P n Ω v X valuation_and_derivative_properties (.inl (k, α)))
        (lift_to_indexed_zmod P n Ω v X valuation_and_derivative_properties (.inr α)))) ⊞₂
      matrix_patch W (lift_to_indexed_zmod P n Ω v X valuation_and_derivative_properties) (Sum.elim (fun p => 1 - pointwise_sum_lift p.2) fun α => (n : ℝ≥0) * (1 - pointwise_sum_lift α)) =
      matrix_patch W (lift_to_indexed_zmod P n Ω v X valuation_and_derivative_properties) (Sum.elim (fun _ => 1) fun _ => (n : ℝ≥0)) := by
  classical
  obtain ⟨hI, -, -⟩ := factorization_equidistribution hq h_ratio_le
  have hL := hI.1
  have h_lift_preserves_pair : ∀ k α, pointwise_sum_lift α • kernel_quotient_path_construction W (shifted_pair (lift_to_indexed_zmod P n Ω v X valuation_and_derivative_properties (.inl (k, α))) (lift_to_indexed_zmod P n Ω v X valuation_and_derivative_properties (.inr α))) =
      matrix_patch W (lift_to_indexed_zmod P n Ω v X valuation_and_derivative_properties) (pointwise_sum_lift α • (Pi.single (.inl (k, α)) 1 + Pi.single (.inr α) 1)) := by
    intro k α
    rw [pair_expansion W hI hL (by simp), weighted_sum_smul_linearity]
  simp_rw [h_lift_preserves_pair, linearity_additive_combinatorics_sieve W hK hI hL, ← pair_quantity_additive W hK hI hL]
  congr 1
  funext i
  rcases i with ⟨k, α⟩ | α
  · simp [Finset.sum_apply, Pi.single_apply, ite_and, Finset.sum_ite_eq]
    exact add_tsub_cancel_of_le (hsi α)
  · simp [Finset.sum_apply, Pi.single_apply]
    rw [← mul_add, add_tsub_cancel_of_le (hsi α), mul_one]

theorem W_norm_squared_formula (hK : ∃ a : K, a ≠ 0 ∧ a ≠ 1) (hq : ∀ α, q α = Ω α * v α) {X : ∀ α, product_finite_type → ZMod (q α)}
    {P n : ℕ} [NeZero P] {valuation_and_derivative_properties : product_finite_type → Fin n → σ → ZMod P} (h_ratio_le : uniform_random_variable (shifted_pair (fun ω α => X α ω) valuation_and_derivative_properties)) :
    norm_from_origin (matrix_patch W (lift_to_indexed_zmod P n Ω v X valuation_and_derivative_properties) (Sum.elim (fun _ => 1) fun _ => (n : ℝ≥0))) ^ 2 =
      ∑ α, ((n : ℝ) * Real.log P + (n : ℝ) ^ 2 * Real.log (v α)) := by
  obtain ⟨hI, hu1, hu2⟩ := factorization_equidistribution hq h_ratio_le
  rw [← norm_sq_eq_sq_norm, pairing_of_weighted_sums_formula W hK hI hI.1, Fintype.sum_sum_type, Fintype.sum_prod_type, Finset.sum_comm,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun α _ => ?_
  have h1 : ∀ k, H (lift_to_indexed_zmod P n Ω v X valuation_and_derivative_properties (.inl (k, α))) = Real.log P := fun k => by
    rw [(hu1 k α).H]; congr 1; exact_mod_cast ZMod.card P
  have h2 : H (lift_to_indexed_zmod P n Ω v X valuation_and_derivative_properties (.inr α)) = Real.log (v α) := by
    rw [(hu2 α).H]; congr 1; exact_mod_cast ZMod.card (v α)
  simp only [Sum.elim_inl, Sum.elim_inr, h1, h2, NNReal.coe_one, one_mul, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, NNReal.coe_natCast]
  ring

end additive_combinatorics_sieve.amfm_entropy_decomposition
