import Proofs.main_approximation_frame

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.main_approximation_theorem

open Module reduced_basis_valuation NumberField special_subvariety_dynamical_conjectures Polynomial Val
open scoped NNReal Classical

namespace main_theorem_59

variable {K : Type} [Field K] [Algebra dual_algebraic_closure_Q K] [alg_closed_char_zero_with_transcendental_ext dual_algebraic_closure_Q K]

omit [alg_closed_char_zero_with_transcendental_ext dual_algebraic_closure_Q K] in
theorem degree_smul (n : ℤ) (D : divisor_data dual_algebraic_closure_Q K) : (n • D).degree_2 = n * D.degree_2 := by
  unfold divisor_data.degree_2
  rw [Finsupp.sum_smul_index' (fun _ => rfl), Finsupp.mul_sum]
  rfl

omit [alg_closed_char_zero_with_transcendental_ext dual_algebraic_closure_Q K] in
theorem poly_at_zero_is_zero (P : valuation_subring_data_reduced_basis_valuation dual_algebraic_closure_Q K) : P.to_fin_conversion 0 = 0 := by
  have h : {n : ℕ | ∃ h : (0 : K) ∈ P.R,
      (⟨0, h⟩ : P.R) ∈ (IsLocalRing.maximalIdeal P.R) ^ n} = Set.univ := by
    ext n
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact ⟨P.R.zero_mem, Ideal.zero_mem _⟩
  have h0 : P.maximal_ideal_power_membership_valuation_arithmetic_laurent_series 0 = 0 := by
    unfold valuation_subring_data_reduced_basis_valuation.maximal_ideal_power_membership_valuation_arithmetic_laurent_series
    rw [h]
    exact Nat.sSup_of_not_bddAbove not_bddAbove_univ
  simp [valuation_subring_data_reduced_basis_valuation.to_fin_conversion, P.R.zero_mem, h0]

theorem poly_at_one_is_zero (L : conjecture_bundle_reduced_basis_valuation) (P : valuation_subring_data_reduced_basis_valuation dual_algebraic_closure_Q K) : P.to_fin_conversion 1 = 0 := by
  have := L.valuation_log_index_multiplicative_height_valuation_decompositio dual_algebraic_closure_Q K P 1 1 one_ne_zero one_ne_zero
  rw [mul_one] at this
  omega

theorem valuation_power_witt_coefficient_bounds (L : conjecture_bundle_reduced_basis_valuation) (P : valuation_subring_data_reduced_basis_valuation dual_algebraic_closure_Q K) (a : K) (ha : a ≠ 0) (i : ℕ) :
    P.to_fin_conversion (a ^ i) = i * P.to_fin_conversion a := by
  induction i with
  | zero => simp [poly_at_one_is_zero L P]
  | succ i ih =>
    rw [pow_succ, L.valuation_log_index_multiplicative_height_valuation_decompositio dual_algebraic_closure_Q K P _ _ (pow_ne_zero _ ha) ha, ih]
    push_cast
    ring

theorem frame_D_nonzero_transcendental (L : conjecture_bundle_reduced_basis_valuation) (X : Frame dual_algebraic_closure_Q K) (P : valuation_subring_data_reduced_basis_valuation dual_algebraic_closure_Q K) (z : K)
    (hz : P.to_fin_conversion z = 1) : X.D z ≠ 0 := by
  intro h0
  have hc : ∀ c : dual_algebraic_closure_Q, z ≠ algebraMap dual_algebraic_closure_Q K c := by
    intro c hc
    by_cases h : c = 0
    · rw [hc, h, map_zero, poly_at_zero_is_zero] at hz
      exact absurd hz (by norm_num)
    · rw [hc, L.trivial_on_base dual_algebraic_closure_Q K P c h] at hz
      exact absurd hz (by norm_num)
  obtain ⟨D, hD⟩ := L.exists_derivation_unit dual_algebraic_closure_Q K z hc
  have h1 := L.derivation_scaling_value dual_algebraic_closure_Q K D X.D z hD
  rw [h0, zero_smul] at h1
  have h2 : X.D X.x = 0 := by rw [h1]; exact Derivation.zero_apply _
  exact one_ne_zero (X.hD.symm.trans h2)

theorem frame_D_transition_rule (L : conjecture_bundle_reduced_basis_valuation) (X Y : Frame dual_algebraic_closure_Q K) (u : K) :
    Y.D u = Y.D X.x * X.D u := by
  have h := L.derivation_scaling_value dual_algebraic_closure_Q K X.D Y.D X.x X.hD
  rw [DFunLike.congr_fun h u, Derivation.smul_apply, smul_eq_mul]

theorem frame_D_Xx_nonzero (L : conjecture_bundle_reduced_basis_valuation) (X Y : Frame dual_algebraic_closure_Q K) : Y.D X.x ≠ 0 := by
  intro h0
  have h := frame_D_transition_rule L X Y Y.x
  rw [h0, zero_mul, Y.hD] at h
  exact one_ne_zero h

theorem frame_K_transformation (L : conjecture_bundle_reduced_basis_valuation) (X Y : Frame dual_algebraic_closure_Q K) (P : valuation_subring_data_reduced_basis_valuation dual_algebraic_closure_Q K) :
    Y.K P = X.K P - P.to_fin_conversion (Y.D X.x) := by
  obtain ⟨z, hz⟩ := L.h_val_surjective dual_algebraic_closure_Q K P
  rw [L.frame_k_formula dual_algebraic_closure_Q K Y P z hz, L.frame_k_formula dual_algebraic_closure_Q K X P z hz, frame_D_transition_rule L X Y z,
    L.valuation_log_index_multiplicative_height_valuation_decompositio dual_algebraic_closure_Q K P _ _ (frame_D_Xx_nonzero L X Y) (frame_D_nonzero_transcendental L X P z hz)]
  ring

theorem frame_R_characterization (L : conjecture_bundle_reduced_basis_valuation) (X : Frame dual_algebraic_closure_Q K) (w : ℤ) (φ : K) :
    φ ∈ X.R w 0 ↔ ∀ P : valuation_subring_data_reduced_basis_valuation dual_algebraic_closure_Q K, φ = 0 ∨ -(w * X.K P) ≤ P.to_fin_conversion φ := by
  show φ ∈ bounded_element_submodule dual_algebraic_closure_Q (w • X.K + 0) ↔ _
  rw [L.valuation_ring_membership]
  simp only [add_zero, Finsupp.smul_apply, smul_eq_mul, valuation_subring_data_reduced_basis_valuation.upper_tail_sup]

theorem beta_pow_bound (L : conjecture_bundle_reduced_basis_valuation) (X : Frame dual_algebraic_closure_Q K) (w i : ℕ) (φ : K) (h : φ ∈ X.R w 0) :
    φ ^ i ∈ X.R (w * i : ℕ) 0 := by
  rw [frame_R_characterization L] at h ⊢
  intro P
  rcases i.eq_zero_or_pos with rfl | hi
  · right
    simp [poly_at_one_is_zero L P]
  by_cases hφ : φ = 0
  · left
    rw [hφ]
    exact zero_pow hi.ne'
  rcases h P with h0 | h1
  · exact absurd h0 hφ
  right
  rw [valuation_power_witt_coefficient_bounds L P φ hφ]
  push_cast
  have hi' : (0 : ℤ) ≤ i := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h1 hi']

theorem mem_radius_iff_le_one (L : conjecture_bundle_reduced_basis_valuation) (X Y : Frame dual_algebraic_closure_Q K) (w : ℕ) (φ : K) :
    φ ∈ X.R w 0 ↔ φ * Y.D X.x ^ w ∈ Y.R w 0 := by
  rw [frame_R_characterization L, frame_R_characterization L]
  apply forall_congr'
  intro P
  have ht := frame_D_Xx_nonzero L X Y
  by_cases hφ : φ = 0
  · simp [hφ]
  have h1 : φ * Y.D X.x ^ w ≠ 0 := mul_ne_zero hφ (pow_ne_zero _ ht)
  rw [L.valuation_log_index_multiplicative_height_valuation_decompositio dual_algebraic_closure_Q K P _ _ hφ (pow_ne_zero _ ht), valuation_power_witt_coefficient_bounds L P _ ht, frame_K_transformation L X Y P]
  simp only [hφ, h1, false_or]
  constructor <;> intro h <;> linarith

theorem frame_frame_change (L : conjecture_bundle_reduced_basis_valuation) (X Y : Frame dual_algebraic_closure_Q K) (w : ℕ) (A : Set K) (φ : K)
    (h : element_has_weight_w_form X A w φ) : element_has_weight_w_form Y A w (φ * Y.D X.x ^ w) := by
  obtain ⟨c, hc, u, rfl⟩ := h
  refine ⟨c, hc, u, ?_⟩
  rw [frame_D_transition_rule L X Y u]
  ring

theorem span_f_closed_under_mul (L : conjecture_bundle_reduced_basis_valuation) (X Y : Frame dual_algebraic_closure_Q K) (w r : ℕ) (e : Fin r → K)
    (h : Submodule.span dual_algebraic_closure_Q (.range e) = X.R w 0) :
    Submodule.span dual_algebraic_closure_Q (.range fun j => e j * Y.D X.x ^ w) = Y.R w 0 := by
  have hr : Set.range (fun j => e j * Y.D X.x ^ w) =
      (LinearMap.mulRight dual_algebraic_closure_Q (Y.D X.x ^ w)) '' Set.range e := by
    rw [← Set.range_comp]
    congr 1
  rw [hr, Submodule.span_image, h]
  ext ψ
  rw [Submodule.mem_map]
  constructor
  · rintro ⟨φ, hφ, rfl⟩
    exact (mem_radius_iff_le_one L X Y w φ).1 hφ
  · intro hψ
    have ht := pow_ne_zero w (frame_D_Xx_nonzero L X Y)
    refine ⟨ψ / Y.D X.x ^ w, (mem_radius_iff_le_one L X Y w _).2 ?_, ?_⟩
    · rwa [div_mul_cancel₀ _ ht]
    · rw [LinearMap.mulRight_apply, div_mul_cancel₀ _ ht]

theorem frame_R_finite_rank_and_basis (L : conjecture_bundle_reduced_basis_valuation) (X : Frame dual_algebraic_closure_Q K) (g w : ℕ) (hg : genus_2 dual_algebraic_closure_Q K = g)
    (g2 : 2 ≤ g) (between_points_inequality : 2 ≤ w) :
    finrank dual_algebraic_closure_Q (X.R w 0) = dim g w ∧ ∀ e : Fin (dim g w) → K,
      Submodule.span dual_algebraic_closure_Q (.range e) = X.R w 0 → LinearIndependent dual_algebraic_closure_Q e := by
  have hw : (2 : ℤ) ≤ w := by exact_mod_cast between_points_inequality
  have hg2 : (2 : ℤ) ≤ g := by exact_mod_cast g2
  have total_coeff_degree : ((w : ℤ) • X.K + 0).degree_2 = w * (2 * (g : ℤ) - 2) := by
    rw [add_zero, degree_smul, L.rank_formula_3 dual_algebraic_closure_Q K X, hg]
  have hlt : 2 * (genus_2 dual_algebraic_closure_Q K : ℤ) - 2 < ((w : ℤ) • X.K + 0).degree_2 := by
    rw [total_coeff_degree, hg]
    nlinarith
  have hfr := L.finrank_degree dual_algebraic_closure_Q K _ hlt
  rw [total_coeff_degree, hg] at hfr
  have hfin : finrank dual_algebraic_closure_Q (X.R w 0) = dim g w := by
    have : (finrank dual_algebraic_closure_Q (X.R w 0) : ℤ) = ((dim g w : ℕ) : ℤ) := by
      rw [show X.R (w : ℤ) 0 = bounded_element_submodule dual_algebraic_closure_Q ((w : ℤ) • X.K + 0) from rfl, hfr]
      simp only [dim]
      push_cast [Nat.cast_sub (show 1 ≤ 2 * w by omega), Nat.cast_sub (show 1 ≤ g by omega)]
      ring
    exact_mod_cast this
  refine ⟨hfin, fun e he => ?_⟩
  rw [linearIndependent_iff_card_eq_finrank_span, Fintype.card_fin, Set.finrank, he, hfin]

end main_theorem_59

theorem main_theorem_59 : prop_c_cone_bound_implication_chain := by
  intro L K _ _ _ X
  refine ⟨fun g w hg g2 between_points_inequality => main_theorem_59.frame_R_finite_rank_and_basis L X g w hg g2 between_points_inequality,
    fun w i φ hφ => main_theorem_59.beta_pow_bound L X w i φ hφ, fun Y => ?_⟩
  exact ⟨main_theorem_59.frame_D_Xx_nonzero L X Y, fun u => main_theorem_59.frame_D_transition_rule L X Y u,
    fun w => ⟨fun φ => main_theorem_59.mem_radius_iff_le_one L X Y w φ,
      fun A φ h => main_theorem_59.frame_frame_change L X Y w A φ h,
      fun r e h => main_theorem_59.span_f_closed_under_mul L X Y w r e h⟩⟩

end bounded_height_framework.scheme_height_bounds.main_approximation_theorem
