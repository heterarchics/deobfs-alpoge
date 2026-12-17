module
public import Proofs.lattice_encoding_bounds
public import Proofs.filtered_coefficients
public import Proofs.sieve_weighted_indicator
public import Proofs.carry_truncation_partition
public import Proofs.sieve_equidistribution_estimate
public import Proofs.bijective_action_lattice_bound
public import Proofs.filter_construction_orthogonality

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.Base.main_existence_and_moment_bounds

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.Filter spectral_character_approximation.pairing_pattern_structure spectral_character_approximation.sieve_construction_estimates spectral_character_approximation.cone_evaluation_bounds

namespace injective_map_cardinality

theorem eq_of_same_Y {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {Γ : Type} [Fintype Γ] {ξ ζ : approximation_data_field_sieve_construction w Γ} (h : ξ.Y = ζ.Y) : ξ = ζ := by
  cases ξ
  cases ζ
  cases h
  rfl

theorem card_bound_injective_eval {κ m : ℕ} (𝓔 : Finset (is_norm_on_R2 κ m → ℤ)) (N e : ℕ) [NeZero N]
    (hinj : Function.Injective (lifted_eval 𝓔 N)) (hb : ∀ x α, |(lifted_eval 𝓔 N x α : ℝ)| ≤ 2 ^ e) :
    Fintype.card (lifted_state 𝓔 N) ≤ (2 ^ (e + 2)) ^ Fintype.card (is_norm_on_R2 κ m) := by
  classical
  have hmem : ∀ x, lifted_eval 𝓔 N x ∈ Fintype.piFinset fun _ : is_norm_on_R2 κ m => Finset.Icc (-(2 : ℤ) ^ e) (2 ^ e) := by
    intro x
    rw [Fintype.mem_piFinset]
    intro α
    have h := abs_le.1 (hb x α)
    rw [Finset.mem_Icc]
    constructor
    · exact_mod_cast h.1
    · exact_mod_cast h.2
  have h1 := Fintype.card_le_of_injective
    (fun x => (⟨lifted_eval 𝓔 N x, hmem x⟩ : Fintype.piFinset fun _ : is_norm_on_R2 κ m => Finset.Icc (-(2 : ℤ) ^ e) (2 ^ e)))
    (fun x y hxy => hinj (congrArg Subtype.val hxy))
  rw [Fintype.card_coe, Fintype.card_piFinset] at h1
  refine h1.trans ?_
  rw [← Finset.card_univ, ← Finset.prod_const]
  refine Finset.prod_le_prod' fun _ _ => ?_
  rw [Int.card_Icc, Int.toNat_le]
  have h2 : (1 : ℤ) ≤ 2 ^ e := one_le_pow₀ (by norm_num)
  have h3 : (2 : ℤ) ^ (e + 2) = 2 ^ e * 4 := by rw [pow_add]; norm_num
  push_cast
  rw [h3]
  linarith

end injective_map_cardinality

open injective_map_cardinality in
theorem main_lemma_large (hH : additive_combinatorics_sieve.uniform_nonempty_property) : ∃ h_threshold : ℕ, ∀ ce : ℕ, h_threshold ≤ ce → ∀ algebraic_height_bounds_3 : ℕ, ∃ C₀ : ℕ, ∀ C : ℕ, C₀ ≤ C → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (B x : ℝ) (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (h η ε Θ : ℝ) (m κ kl uniform_zero_bound N R : ℕ) [NeZero N],
    ∀ hS : lattice_parameter_constraints ce C c B x sc h η ε Θ m κ kl uniform_zero_bound N R,
    ∀ (e q : ℕ) [NeZero q], 3 * sc.n * Real.log sc.Y ≤ e * Real.log 2 →
      e * Real.log 2 ≤ 9 / 20 * sc.T ^ (1 / 1000 : ℝ) → (2 ^ e : ℝ) * 3 ^ m * (m + 1) * sc.T ^ 10 ≤ q →
      Real.log q ≤ sc.T ^ (1 / 1000 : ℝ) / 2 →
    ∀ (a : Fin κ → ℕ → ℝ → ℝ≥0), (∀ φ, additive_combinatorics_sieve.weighted_integral_sum_additive_combinatorics_sieve sc.n (a φ) (a φ) ≤ sc.T) →
    ∀ J₀ : ∀ φ, w.field_sieve_data sc q (a φ),
    ∀ 𝓔 : Finset (is_norm_on_R2 κ m → ℤ), bounded_injective_encoding algebraic_height_bounds_3 𝓔 N →
      (N : ℝ) * (algebraic_height_bounds_3 : ℝ) ^ m * ((κ : ℝ) * m) ^ algebraic_height_bounds_3 * sc.T ^ 4 ≤ 2 ^ e →
    ∀ v : option_int_type, (v = some (-1) ∨ v = some (-2) ∨ v = none) →
      Le (shift_encoding_mod_q 𝓔 N (2 ^ e)) (approximation_data_field_sieve_construction.smul (mk_renaming_perm v) (sieve_equidistribution.indicator_map (fun _ : is_norm_on_R2 κ m => 2 ^ e) v 0 (sieve_equidistribution.scaled_zmod_module (Q := fun _ : is_norm_on_R2 κ m => q) 0 fun α => J₀ α.1)))
        (approximation_data_field_sieve_construction.smul (mk_renaming_perm v) (make_filter_object (w := w) m v (lifted_eval 𝓔 N))) (4 * zmod_equidistribution_main.sieve_decay_power sc 5) := by
  refine ⟨0, fun _ _ algebraic_height_bounds_3 => ⟨0, fun _ _ => ⟨3000, fun c hc => ?_⟩⟩⟩
  intro B x w sc h η ε Θ m κ kl uniform_zero_bound N R _ hS e q _ he1 e2_intertwining h_q_exists_3 intertwining_bound a _ J₀ 𝓔 h_intro_59 hB v _
  have analytic_approx : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hS.main_hypothesis_implies_conclusion_main_hypothesis_bundle.1
  have valuation_subring_integral : 0 < sc.T := by linarith
  have h_defect_lower_bound : (1 : ℝ) ≤ Θ := by linarith [hS.hundred_le_Theta]
  set u := sc.T ^ (1 / 1000 : ℝ) with hu
  have hu0 : 0 ≤ u := Real.rpow_nonneg valuation_subring_integral.le _
  have h_pow_cancel : u ^ 1000 = sc.T := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul valuation_subring_integral.le]
    norm_num
  have coeff_zero_prod_2 : sc.T ^ (1 / 100 : ℝ) = u ^ 10 := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul valuation_subring_integral.le]
    norm_num
  have hensel_iteration_witness : Θ ^ 3 ≤ u := by
    refine le_of_pow_le_pow_left₀ (n := 1000) (by norm_num) hu0 ?_
    rw [h_pow_cancel, ← pow_mul]
    exact (pow_le_pow_right₀ h_defect_lower_bound (by omega)).trans hS.theta_c_le_t
  have theta_cubed_bound : Θ ≤ Θ ^ 3 := le_self_pow₀ h_defect_lower_bound (by norm_num)
  have hu1 : (1 : ℝ) ≤ u := by linarith
  have hu_basis : u ≤ sc.T := by
    rw [← h_pow_cancel]
    exact le_self_pow₀ hu1 (by norm_num)
  have h_u_le_pow13 : u * u ≤ u ^ 10 := by
    calc u * u = u ^ 2 := by ring
      _ ≤ u ^ 10 := pow_le_pow_right₀ hu1 (by norm_num)
  have hK : (Fintype.card (is_norm_on_R2 κ m) : ℝ) ≤ u := by
    show (Fintype.card (Fin κ × Fin (m + 1)) : ℝ) ≤ u
    simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have h1 : (κ : ℝ) * (m + 1) ≤ Θ * (Θ + 1) :=
      mul_le_mul hS.kappa_le_theta_2 (by linarith [hS.m_le_theta]) (by positivity) (by linarith)
    have h2 : Θ * (Θ + 1) ≤ Θ ^ 3 := by
      nlinarith [mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ Θ) (by linarith : (0 : ℝ) ≤ Θ))
          (by linarith [hS.hundred_le_Theta] : (0 : ℝ) ≤ Θ - 2),
        mul_nonneg (by linarith : (0 : ℝ) ≤ Θ) (by linarith : (0 : ℝ) ≤ Θ - 1)]
    linarith
  have h_b_nonneg_2 : ∀ x α, |(lifted_eval 𝓔 N x α : ℝ)| * sc.T ^ 4 ≤ 2 ^ e := fun x α =>
    (mul_le_mul_of_nonneg_right (h_intro_59.2.2 x α) (by positivity)).trans hB
  have homogeneous_poly_eval_bound_galois_valuation_analytic_structure : ∀ x α, |(lifted_eval 𝓔 N x α : ℝ)| ≤ 2 ^ e := fun x α =>
    (le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ analytic_approx)).trans (h_b_nonneg_2 x α)
  have linear_le_tower : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9
    norm_num at this ⊢
    linarith
  have h_log_two_nonneg_3 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hΓ : Real.log (Fintype.card (lifted_state 𝓔 N)) ≤ sc.T ^ (1 / 100 : ℝ) := by
    have hpos : 0 < Fintype.card (lifted_state 𝓔 N) := by
      obtain ⟨y, hy⟩ := h_intro_59.1
      exact Fintype.card_pos_iff.2 ⟨(⟨y, hy⟩, 0)⟩
    have hcR : (Fintype.card (lifted_state 𝓔 N) : ℝ) ≤ ((2 : ℝ) ^ (e + 2)) ^ Fintype.card (is_norm_on_R2 κ m) := by
      exact_mod_cast card_bound_injective_eval 𝓔 N e h_intro_59.2.1 homogeneous_poly_eval_bound_galois_valuation_analytic_structure
    have nonvanishing_log_representation := Real.log_le_log (by exact_mod_cast hpos) hcR
    rw [Real.log_pow, Real.log_pow] at nonvanishing_log_representation
    have hE : ((e + 2 : ℕ) : ℝ) * Real.log 2 ≤ u := by
      push_cast
      rw [add_mul]
      linarith [hS.hundred_le_Theta]
    calc Real.log (Fintype.card (lifted_state 𝓔 N)) ≤ (Fintype.card (is_norm_on_R2 κ m) : ℝ) * (((e + 2 : ℕ) : ℝ) * Real.log 2) := nonvanishing_log_representation
      _ ≤ u * u := mul_le_mul hK hE (mul_nonneg (Nat.cast_nonneg _) h_log_two_nonneg_3.le) hu0
      _ ≤ u ^ 10 := h_u_le_pow13
      _ = sc.T ^ (1 / 100 : ℝ) := coeff_zero_prod_2.symm
  have hq : Real.log (∏ _α : is_norm_on_R2 κ m, (q : ℝ)) + Real.log (∏ _α : is_norm_on_R2 κ m, ((2 ^ e : ℕ) : ℝ)) ≤
      sc.T ^ (1 / 100 : ℝ) := by
    rw [Finset.prod_const, Finset.prod_const, Real.log_pow, Real.log_pow, Finset.card_univ, Nat.cast_pow,
      Nat.cast_ofNat, Real.log_pow]
    have zero_character_bounded_denominator : 0 ≤ Real.log q := Real.log_natCast_nonneg q
    have h1 : Real.log q + e * Real.log 2 ≤ u := by linarith
    have key : (Fintype.card (is_norm_on_R2 κ m) : ℝ) * (Real.log q + e * Real.log 2) ≤ sc.T ^ (1 / 100 : ℝ) := by
      rw [coeff_zero_prod_2]
      exact (mul_le_mul hK h1 (by positivity) hu0).trans h_u_le_pow13
    rw [mul_add] at key
    linarith
  have hF : sieve_equidistribution.mk_tower_field (w := w) (m := m) v 0 (lifted_eval 𝓔 N) = make_filter_object (w := w) m v (lifted_eval 𝓔 N) :=
    eq_of_same_Y (funext fun X => by simp only [sieve_equidistribution.mk_tower_field, sieve_equidistribution.tower_mean_field, normed_smul_metric_space.zero_smul_eq_zero_normed_cone_structure_3, normed_smul_metric_space.op_zero_right])
  have h1 := sieve_equidistribution.main_le_bound_with_truncated (w := w) (Φ := Fin κ) (r := m) (q := fun _ => q) (q' := fun _ => 2 ^ e)
    (Γ := lifted_state 𝓔 N) hS.main_hypothesis_implies_conclusion_main_hypothesis_bundle v 0 (by simp only [NNReal.coe_zero, add_zero]; linarith [hS.m_le_theta])
    (sieve_equidistribution.scaled_zmod_module (Q := fun _ : is_norm_on_R2 κ m => q) 0 fun α => J₀ α.1) (lifted_eval 𝓔 N)
    (fun γ α => by push_cast; exact h_b_nonneg_2 γ α) hq hΓ hK
  rw [hF] at h1
  have h2 := matrix_word_data.smul_le_mono h1 (mk_renaming_perm v)
  have h_aeval_eq_submodule : (mk_renaming_perm v : ℝ) ≤ 4 := by rcases v with _ | k <;> norm_num [mk_renaming_perm]
  have h_sum_bound_3 : 0 ≤ zmod_equidistribution_main.sieve_decay_power sc 5 := Real.rpow_nonneg valuation_subring_integral.le _
  exact matrix_word_data.le_monotone_in_delta h2 (mul_le_mul_of_nonneg_right h_aeval_eq_submodule h_sum_bound_3)

end spectral_character_approximation.Base.main_existence_and_moment_bounds
