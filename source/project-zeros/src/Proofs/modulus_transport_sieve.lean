module

public import Proofs.sieve_predicate_ops
public import Proofs.predicate_height_bounds
public import Proofs.approximation_transfer_2
public import Proofs.free_lattice_independence
public import Proofs.zmod_equidistribution
public import Proofs.weighted_integral_cone
public import Proofs.conditional_expectation
public import Proofs.independent_rename_partition
public import Proofs.independent_family_props

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.canonical_submodule_pair

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data

private def transport_modulus_type {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {a : ℕ → ℝ → ℝ≥0} {r r' : ℕ} [NeZero r] [NeZero r']
    (e : r = r') (ζ : structure_with_cell_distance_bound w sc r a) : structure_with_cell_distance_bound w sc r' a := by
  subst e
  exact ζ

private theorem transport_modulus_eval_congr {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {a : ℕ → ℝ → ℝ≥0} {r r' : ℕ} [NeZero r]
    [NeZero r'] (e : r = r') (ζ : structure_with_cell_distance_bound w sc r a) (X : product_finite_type → ZMod r') :
    (transport_modulus_type e ζ).Y X = ζ.Y (fun o => ((X o).val : ZMod r)) := by
  subst e
  change ζ.Y X = _
  congr 1
  funext o
  exact (ZMod.natCast_zmod_val _).symm

private theorem transport_preserves_property {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {a : ℕ → ℝ → ℝ≥0} {r r' : ℕ} [NeZero r]
    [NeZero r'] (e : r = r') (ζ : structure_with_cell_distance_bound w sc r a) (h : zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main ζ) : zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main (transport_modulus_type e ζ) := by
  subst e
  exact h

private theorem mul_comm_le {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {act act' : Γ → Δ → Γ}
    {ξ : approximation_data_field_sieve_construction w Γ} {y : approximation_data_field_sieve_construction w Δ} {δ : ℝ} (h : Le act ξ y δ)
    (hb : ∀ d, Function.Bijective fun a => act' a d)
    (he : ∀ (A : product_finite_type → Γ) (X : product_finite_type → Δ),
      ξ.Y (fun o => act (A o) (X o)) = ξ.Y (fun o => act' (A o) (X o))) :
    Le act' ξ y δ := by
  refine ⟨hb, fun A X h_mul_le_16 => ?_⟩
  rw [← he A X]
  exact h.2 A X h_mul_le_16

private theorem analytic_bounds_for_large_T {T : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) :
    4 * Real.sqrt (1 / T) + 2 * T ^ (-((1 / 3 : ℝ) ^ 1)) ≤ T ^ (-((1 / 3 : ℝ) ^ 5)) := by
  have valuation_subring_integral : 0 < T := lt_of_lt_of_le (by positivity) hT
  have eval_sum_result : (1 : ℝ) ≤ 10 ^ 5000 := one_le_pow₀ (by norm_num)
  have analytic_approx : (1 : ℝ) ≤ T := le_trans eval_sum_result hT
  have hs : Real.sqrt (1 / T) = T ^ (-(1 / 2 : ℝ)) := by
    rw [Real.sqrt_eq_rpow, one_div, Real.inv_rpow valuation_subring_integral.le, Real.rpow_neg valuation_subring_integral.le]
  have h1 : T ^ (-(1 / 2 : ℝ)) ≤ T ^ (-((1 / 3 : ℝ) ^ 1)) :=
    Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
  have h2 : 6 * T ^ (-((1 / 3 : ℝ) ^ 1)) ≤ T ^ (-((1 / 3 : ℝ) ^ 5)) := by
    have e : T ^ (-((1 / 3 : ℝ) ^ 5)) = T ^ ((1 / 3 : ℝ) - (1 / 3) ^ 5) * T ^ (-((1 / 3 : ℝ) ^ 1)) := by
      rw [← Real.rpow_add valuation_subring_integral]
      congr 1
      ring
    rw [e]
    apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg valuation_subring_integral.le _)
    calc (6 : ℝ) ≤ ((10 : ℝ) ^ 5000) ^ ((1 / 3 : ℝ) - (1 / 3) ^ 5) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
          calc (6 : ℝ) ≤ 10 ^ (1 : ℝ) := by norm_num
            _ ≤ 10 ^ (((5000 : ℕ) : ℝ) * ((1 / 3 : ℝ) - (1 / 3) ^ 5)) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ ≤ T ^ ((1 / 3 : ℝ) - (1 / 3) ^ 5) := Real.rpow_le_rpow (by positivity) hT (by norm_num)
  rw [hs]
  linarith [Real.rpow_nonneg valuation_subring_integral.le (-(1 / 2 : ℝ))]

private theorem ceiling_approximation_bound_admissible_function_sieve {T U : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) {Q q : ℕ} (hQ : 0 < Q) (hq : 0 < q)
    (h_pow_le_5 : Real.log Q + 10 * Real.log T ≤ U) (tail_in_u : Real.log q + 30 * Real.log T ≤ U) :
    (Q : ℝ) * T ^ 4 ≤ (Q * ⌈T⌉₊ ^ 4 + q * ⌈T⌉₊ ^ 10 : ℕ) ∧ (q : ℝ) * T ^ 10 ≤ (Q * ⌈T⌉₊ ^ 4 + q * ⌈T⌉₊ ^ 10 : ℕ) ∧
      Real.log (Q * ⌈T⌉₊ ^ 4 + q * ⌈T⌉₊ ^ 10 : ℕ) ≤ U := by
  have eval_sum_result : (1 : ℝ) ≤ 10 ^ 5000 := one_le_pow₀ (by norm_num)
  have analytic_approx : (1 : ℝ) ≤ T := le_trans eval_sum_result hT
  have valuation_subring_integral : 0 < T := lt_of_lt_of_le one_pos analytic_approx
  have h_sc_lower_bound : 100 ≤ T := le_trans (by
    calc (100 : ℝ) = 10 ^ 2 := by norm_num
      _ ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)) hT
  have hN1 : T ≤ (⌈T⌉₊ : ℝ) := Nat.le_ceil T
  have hN2 : (⌈T⌉₊ : ℝ) ≤ 2 * T := by
    have := Nat.ceil_lt_add_one valuation_subring_integral.le
    linarith only [this, analytic_approx]
  have h_log_height_nonneg_2 : (0 : ℝ) < Q := by exact_mod_cast hQ
  have zero_character_bounded_denominator : (0 : ℝ) < q := by exact_mod_cast hq
  have hcast : ((Q * ⌈T⌉₊ ^ 4 + q * ⌈T⌉₊ ^ 10 : ℕ) : ℝ) = Q * (⌈T⌉₊ : ℝ) ^ 4 + q * (⌈T⌉₊ : ℝ) ^ 10 := by
    push_cast; ring
  have hA : (Q : ℝ) * T ^ 10 ≤ Real.exp U := by
    rw [← Real.log_le_iff_le_exp (by positivity), Real.log_mul h_log_height_nonneg_2.ne' (by positivity), Real.log_pow]
    push_cast; linarith only [h_pow_le_5]
  have hB : (q : ℝ) * T ^ 30 ≤ Real.exp U := by
    rw [← Real.log_le_iff_le_exp (by positivity), Real.log_mul zero_character_bounded_denominator.ne' (by positivity), Real.log_pow]
    push_cast; linarith only [tail_in_u]
  have pow_four_le_two_pow : (0 : ℝ) ≤ T ^ 4 := by positivity
  have h_w_pos : (0 : ℝ) ≤ T ^ 10 := by positivity
  have ideal_power_membership_2 : T ^ 4 ≤ (⌈T⌉₊ : ℝ) ^ 4 := pow_le_pow_left₀ valuation_subring_integral.le hN1 4
  have n_le_iterate_g : T ^ 10 ≤ (⌈T⌉₊ : ℝ) ^ 10 := pow_le_pow_left₀ valuation_subring_integral.le hN1 10
  have h_matroid_closure_3 : (⌈T⌉₊ : ℝ) ^ 4 ≤ (2 * T) ^ 4 := pow_le_pow_left₀ (by positivity) hN2 4
  have m_ge_ten : (⌈T⌉₊ : ℝ) ^ 10 ≤ (2 * T) ^ 10 := pow_le_pow_left₀ (by positivity) hN2 10
  refine ⟨?_, ?_, ?_⟩
  · rw [hcast]
    have a1 := mul_le_mul_of_nonneg_left ideal_power_membership_2 h_log_height_nonneg_2.le
    have a2 : (0 : ℝ) ≤ q * (⌈T⌉₊ : ℝ) ^ 10 := by positivity
    linarith only [a1, a2]
  · rw [hcast]
    have a1 := mul_le_mul_of_nonneg_left n_le_iterate_g zero_character_bounded_denominator.le
    have a2 : (0 : ℝ) ≤ Q * (⌈T⌉₊ : ℝ) ^ 4 := by positivity
    linarith only [a1, a2]
  · rw [Real.log_le_iff_le_exp (by rw [hcast]; positivity), hcast]
    have e1 : (Q : ℝ) * (⌈T⌉₊ : ℝ) ^ 4 ≤ Real.exp U / 2 := by
      have reduction_coordinate_height_dichotomy : (2 : ℝ) ^ 5 ≤ T ^ 6 := by
        calc (2 : ℝ) ^ 5 ≤ 100 ^ 6 := by norm_num
          _ ≤ T ^ 6 := pow_le_pow_left₀ (by norm_num) h_sc_lower_bound 6
      have : (Q : ℝ) * (⌈T⌉₊ : ℝ) ^ 4 * T ^ 6 ≤ 16 * Real.exp U := by
        calc (Q : ℝ) * (⌈T⌉₊ : ℝ) ^ 4 * T ^ 6 ≤ Q * (2 * T) ^ 4 * T ^ 6 := by gcongr
          _ = 16 * (Q * T ^ 10) := by ring
          _ ≤ 16 * Real.exp U := by linarith only [hA]
      have hx : (0 : ℝ) ≤ Q * (⌈T⌉₊ : ℝ) ^ 4 := by positivity
      nlinarith only [this, reduction_coordinate_height_dichotomy, hx]
    have e2 : (q : ℝ) * (⌈T⌉₊ : ℝ) ^ 10 ≤ Real.exp U / 2 := by
      have h_pow_le_pow_48 : (2 : ℝ) ^ 11 ≤ T ^ 20 := by
        calc (2 : ℝ) ^ 11 ≤ 100 ^ 20 := by norm_num
          _ ≤ T ^ 20 := pow_le_pow_left₀ (by norm_num) h_sc_lower_bound 20
      have : (q : ℝ) * (⌈T⌉₊ : ℝ) ^ 10 * T ^ 20 ≤ 1024 * Real.exp U := by
        calc (q : ℝ) * (⌈T⌉₊ : ℝ) ^ 10 * T ^ 20 ≤ q * (2 * T) ^ 10 * T ^ 20 := by gcongr
          _ = 1024 * (q * T ^ 30) := by ring
          _ ≤ 1024 * Real.exp U := by linarith only [hB]
      have hx : (0 : ℝ) ≤ q * (⌈T⌉₊ : ℝ) ^ 10 := by positivity
      nlinarith only [this, h_pow_le_pow_48, hx]
    linarith only [e1, e2]

theorem main_existence_theorem_admissible_function_sieve_2 : ∃ c : ℕ, ∀ {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U zc z : ℝ}
    {σ : Type} [Fintype σ] [DecidableEq σ] {P : σ → grid_function_type} {q : σ → ℕ} [∀ α, NeZero (q α)]
    {D R o ε S S₁ radius_val : ℝ}
    (q₂ : σ → ℕ) [∀ α, NeZero (q₂ α)] [∀ α, NeZero (conditional_modulus P q q₂ α)],
    zmod_equidistribution_main.sieve_condition sc → sc.e ≤ (sc.T ^ c)⁻¹ → zeta_root_condition w sc h η m k₀ k₁ lo (U + 30 * Real.log sc.T) zc →
    (∀ α, (P α).valid_encoding_structure_conditional_midpoint_protocol m k₀ k₁) → (∀ α, zc ≤ Real.log (q α)) → (∀ α, Real.log (q α) ≤ z) → 1 ≤ z →
    (Fintype.card σ : ℝ) * z ≤ sc.T ^ (1 / 1000 : ℝ) → matrix_word_data.parameter_constraints_predicate_height_bounds S S₁ radius_val → R ≤ S₁ / 2 →
    (Fintype.card σ : ℝ) * z ≤ S₁ → D ≤ S / 10 ^ 10 → (∀ α, Real.log (q α) + 30 * Real.log sc.T ≤ U) →
    lo + (c + 30) * Real.log sc.T ≤ U → zc ≤ lo → U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) →
    (∀ α, zc ≤ Real.log (q₂ α) ∧ Real.log (q₂ α) ≤ z) → (∀ α, Real.log (q₂ α) + 30 * Real.log sc.T ≤ U) → 1 ≤ Fintype.card σ →
    ∀ s : approximation_data_admissible_function_sieve w sc h η P q D R o ε,
      ∃ s' : approximation_data_admissible_function_sieve w sc h η P (conditional_modulus P q q₂) (D + S₁ ^ 6 * Real.log S) (R + radius_val) (o + 2 * radius_val) (ε + o₁ sc),
        s'.y = map_box_crt P q₂ s.y ∧ ∀ δ : ℝ, zmod_equidistribution_main.lwe_rounding_error_bound sc (approx_bound_fn h η P) s.y lo U δ →
          zmod_equidistribution_main.lwe_rounding_error_bound sc (approx_bound_fn h η (P)) s'.y lo (U - 10 * Real.log sc.T) (δ + o₁ sc) := by
  refine ⟨0, ?_⟩
  intro w sc h η m k₀ k₁ lo U zc z σ _ _ P q _ D R o ε S S₁ radius_val q₂ _ _ hT h_coord hsup intro_hypothesis h_coord_prop w_coord_hyp coordinate_satisfies_H h_m_le_z
    hr hR hypothesis_ref_3 hD tail_in_u hr_arg h_extra_bound hUT hq₂ h_separating h_param_11 s
  classical
  have analytic_approx : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 10)) hT.1
  have valuation_subring_integral : 0 < sc.T := lt_of_lt_of_le one_pos analytic_approx
  have h_log_abs_norm : 0 ≤ Real.log sc.T := Real.log_nonneg analytic_approx
  set M : ℝ := (Fintype.card σ : ℝ) with matrix_def_proof
  have omega1_relation : 0 ≤ M := Nat.cast_nonneg _
  have b_mem_m : 0 ≤ Real.sqrt M := Real.sqrt_nonneg _
  set b : ℝ := Real.sqrt (1 / sc.T) with b_def_3
  have corollary_Q : 0 ≤ b := Real.sqrt_nonneg _
  have hnum := analytic_bounds_for_large_T hT.1
  have weight_product_bound : 0 ≤ sc.T ^ (-((1 / 3 : ℝ) ^ 1)) := Real.rpow_nonneg valuation_subring_integral.le _
  have hsq : Real.sqrt (∑ _α : σ, b ^ 2) = b * Real.sqrt M := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.sqrt_mul omega1_relation, Real.sqrt_sq corollary_Q, mul_comm]
  have iter_join_zero : ∀ α, is_zero_predicate P α → (P α).iterative_join h η = fun _ _ => 0 := by
    intro α hα
    funext j μ
    simp only [grid_function_type.iterative_join]
    split_ifs <;> simp [hα j]
  have weighted_sum_zero : ∀ α, is_zero_predicate P α → weighted_integral_sum_additive_combinatorics_sieve sc.n ((P α).iterative_join h η) ((P α).iterative_join h η) = 0 := by
    intro α hα
    rw [iter_join_zero α hα]
    simp [weighted_integral_sum_additive_combinatorics_sieve]
  have h_j_bound_2 : ∀ (x : w.A.M.F) (g : ℝ), |norm_from_origin x ^ 2 - g| ≤ 1 / sc.T → g = 0 → dist x 0 ≤ b := by
    intro x g hx hg
    subst hg
    rw [sub_zero, abs_of_nonneg (sq_nonneg _)] at hx
    exact (le_abs_self _).trans (Real.abs_le_sqrt hx)
  have he : 100 * sc.e * sc.T ≤ 1 / sc.T := by
    have h_pow_le_pow_48 : sc.e ≤ (sc.T ^ (20 : ℕ))⁻¹ := by
      have := hT.2.2
      rwa [Real.rpow_neg valuation_subring_integral.le, show (20 : ℝ) = ((20 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at this
    have h_sc_lower_bound : (100 : ℝ) ≤ sc.T := le_trans (by
      calc (100 : ℝ) = 10 ^ 2 := by norm_num
        _ ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)) hT.1
    have hp : 100 * sc.T ^ 2 ≤ sc.T ^ 20 := by
      have e : sc.T ^ 20 = sc.T ^ 18 * sc.T ^ 2 := by ring
      rw [e]
      exact mul_le_mul_of_nonneg_right (le_trans h_sc_lower_bound (le_self_pow₀ analytic_approx (by norm_num))) (sq_nonneg _)
    have h_cd_positive : 0 < sc.T ^ 20 := by positivity
    rw [le_div_iff₀ valuation_subring_integral]
    calc 100 * sc.e * sc.T * sc.T ≤ 100 * (sc.T ^ 20)⁻¹ * sc.T * sc.T := by gcongr
      _ = 100 * sc.T ^ 2 / sc.T ^ 20 := by rw [div_eq_mul_inv]; ring
      _ ≤ 1 := by rw [div_le_one h_cd_positive]; exact hp
  have hcell : ∀ α, is_zero_predicate P α → ∃ ζ : structure_with_cell_distance_bound w sc (q₂ α) ((P α).iterative_join h η), zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main ζ := by
    intro α _
    exact (hsup (P α) (intro_hypothesis α)).2 (q₂ α) (hq₂ α).1 (by linarith [h_separating α, h_log_abs_norm])
  have period_pair_lattice : ∀ α, ¬ is_zero_predicate P α → q α = conditional_modulus P q q₂ α := fun α hα => by simp [conditional_modulus, hα]
  have q2_eq_conditional_modulus : ∀ α, is_zero_predicate P α → q₂ α = conditional_modulus P q q₂ α := fun α hα => by simp [conditional_modulus, hα]
  let ζ' : ∀ α, structure_with_cell_distance_bound w sc (conditional_modulus P q q₂ α) ((P α).iterative_join h η) := fun α =>
    if hα : is_zero_predicate P α then transport_modulus_type (q2_eq_conditional_modulus α hα) (hcell α hα).choose else transport_modulus_type (period_pair_lattice α hα) (s.ζ α)
  have cone_satisfaction : ∀ α, zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main (ζ' α) := by
    intro α
    by_cases hα : is_zero_predicate P α
    · simp only [ζ', hα, ↓reduceDIte]
      exact transport_preserves_property _ _ (hcell α hα).choose_spec
    · simp only [ζ', hα, ↓reduceDIte]
      exact transport_preserves_property _ _ (s.good α)
  have : Nonempty (Box q) := ⟨fun _ => 0⟩
  have log_height_rational_bound : shift_invariance_bounds (map_box_crt P q₂ s.y) (R + radius_val) (D + S₁ ^ 6 * Real.log S) (o + 2 * radius_val) := by
    have hS₁ := hr.h_height_lower_bound_2
    have hS := hr.s_lower_bound_2
    exact predicate_push_bound hr (by linarith) (by linarith) (predicate_preserved_under_map _ s.rat)
  let F : ∀ α, approximation_data_field_sieve_construction w (ZMod (q α)) := fun α => if is_zero_predicate P α then zero_2 else (s.ζ α).toapproximation_data_field_sieve_construction
  let G : ∀ α, approximation_data_field_sieve_construction w (ZMod (conditional_modulus P q q₂ α)) := fun α => if is_zero_predicate P α then zero_2 else (ζ' α).toapproximation_data_field_sieve_construction
  have log_lead_exists : corner_distance_structure (approximation_data_field_sieve_construction.iInf_mem_x fun α => (s.ζ α).toapproximation_data_field_sieve_construction) (approximation_data_field_sieve_construction.iInf_mem_x F) (b * Real.sqrt M) := by
    rw [← hsq]
    refine corner_distance_structure.iInf_mem_x fun α X hX => ?_
    by_cases hα : is_zero_predicate P α
    · simp only [F, hα, ↓reduceIte]
      exact h_j_bound_2 _ _ ((s.good α).sq_norm_eq_integral_sq X hX) (weighted_sum_zero α hα)
    · simp only [F, hα, ↓reduceIte, dist_self]
      exact corollary_Q
  have cont_diff_composed : corner_distance_structure (approximation_data_field_sieve_construction.iInf_mem_x fun α => (ζ' α).toapproximation_data_field_sieve_construction) (approximation_data_field_sieve_construction.iInf_mem_x G) (b * Real.sqrt M) := by
    rw [← hsq]
    refine corner_distance_structure.iInf_mem_x fun α X hX => ?_
    by_cases hα : is_zero_predicate P α
    · simp only [G, hα, ↓reduceIte]
      exact h_j_bound_2 _ _ ((cone_satisfaction α).sq_norm_eq_integral_sq X hX) (weighted_sum_zero α hα)
    · simp only [G, hα, ↓reduceIte, dist_self]
      exact corollary_Q
  have h_push_eq : ∀ X : product_finite_type → Box (conditional_modulus P q q₂), uniform_random_variable X →
      (map_box_crt P q₂ (approximation_data_field_sieve_construction.iInf_mem_x F)).Y X = (approximation_data_field_sieve_construction.iInf_mem_x G).Y X := by
    intro X hX
    obtain ⟨U', hU', hind⟩ := exists_independent_rename (Box q) hX.1
    have h_x_le_u : uniform_random_variable (shifted_pair X U') := indep_pair_iff_probabilistic_independence_bounds_3.mpr ⟨hX, hU', hind.symm⟩
    have complex_sign_to_zmod2 : (preimage_2 (conditional_projection P) (box_construction_is_valid P) (approximation_data_field_sieve_construction.iInf_mem_x F)).Y (shifted_pair X U') = (approximation_data_field_sieve_construction.iInf_mem_x G).Y X := by
      show approximation_data_field_sieve_construction.max_of_equivariance_maps F (fun o => conditional_projection P (shifted_pair X U' o)) = approximation_data_field_sieve_construction.max_of_equivariance_maps G X
      unfold approximation_data_field_sieve_construction.max_of_equivariance_maps
      congr 1
      funext α
      by_cases hα : is_zero_predicate P α
      · simp only [F, G, hα, ↓reduceIte]
        rfl
      · simp only [F, G, hα, ζ', ↓reduceDIte, ↓reduceIte]
        rw [transport_modulus_eval_congr]
        congr 1
        funext o
        simp [conditional_projection, hα]
    show (push _).Y X = _
    rw [push_y_evaluates_component _ X U' h_x_le_u, complex_sign_to_zmod2]
    exact sieve_projection_bounds.conditional_expectation_fixpoint ((approximation_data_field_sieve_construction.iInf_mem_x G).fix X hX)
  have hn1 : corner_distance_structure (map_box_crt P q₂ s.y) (map_box_crt P q₂ (approximation_data_field_sieve_construction.iInf_mem_x fun α => (s.ζ α).toapproximation_data_field_sieve_construction)) (ε * Real.sqrt M) :=
    corner_distance_structure.push (corner_distance_structure.preimage_2 (box_construction_is_valid P) s.Z_satisfies_relation)
  have hn2 : corner_distance_structure (map_box_crt P q₂ (approximation_data_field_sieve_construction.iInf_mem_x fun α => (s.ζ α).toapproximation_data_field_sieve_construction)) (map_box_crt P q₂ (approximation_data_field_sieve_construction.iInf_mem_x F)) (b * Real.sqrt M) :=
    corner_distance_structure.push (corner_distance_structure.preimage_2 (box_construction_is_valid P) log_lead_exists)
  have hbo : 2 * b ≤ o₁ sc := by
    unfold o₁ zmod_equidistribution_main.sieve_decay_power
    linarith [hnum, weight_product_bound, corollary_Q]
  have box_extension_bound : corner_distance_structure (map_box_crt P q₂ s.y) (approximation_data_field_sieve_construction.iInf_mem_x fun α => (ζ' α).toapproximation_data_field_sieve_construction) ((ε + o₁ sc) * Real.sqrt M) := by
    intro X hX
    have e1 := hn1 X hX
    have e2 := hn2 X hX
    have eval_rename_sum_inr_eq_aeval_map := cont_diff_composed X hX
    rw [h_push_eq X hX] at e2
    rw [dist_comm] at eval_rename_sum_inr_eq_aeval_map
    have bounded_rational_projection_from_linear_map := mul_le_mul_of_nonneg_right hbo b_mem_m
    calc dist _ _ ≤ dist ((map_box_crt P q₂ s.y).Y X) ((map_box_crt P q₂ (approximation_data_field_sieve_construction.iInf_mem_x fun α => (s.ζ α).toapproximation_data_field_sieve_construction)).Y X) +
          dist ((map_box_crt P q₂ (approximation_data_field_sieve_construction.iInf_mem_x fun α => (s.ζ α).toapproximation_data_field_sieve_construction)).Y X) ((approximation_data_field_sieve_construction.iInf_mem_x G).Y X) +
          dist ((approximation_data_field_sieve_construction.iInf_mem_x G).Y X) ((approximation_data_field_sieve_construction.iInf_mem_x fun α => (ζ' α).toapproximation_data_field_sieve_construction).Y X) := dist_triangle4 _ _ _ _
      _ ≤ (ε + o₁ sc) * Real.sqrt M := by nlinarith
  refine ⟨⟨ζ', cone_satisfaction, map_box_crt P q₂ s.y, log_height_rational_bound, box_extension_bound⟩, rfl, ?_⟩
  intro δ h_threshold_bound_9
  unfold zmod_equidistribution_main.lwe_rounding_error_bound at h_threshold_bound_9 ⊢
  intro Q _ hQq hQl J
  have hσ : M ≤ sc.T ^ (1 / 1000 : ℝ) := le_trans (le_mul_of_one_le_right omega1_relation coordinate_satisfies_H) h_m_le_z
  have hN : 0 < ⌈sc.T⌉₊ := Nat.ceil_pos.mpr valuation_subring_integral
  have q_pos_3 : ∀ α, 0 < Q α := fun α => Nat.pos_of_ne_zero (NeZero.ne _)
  have sieve_card_bound := fun α => ceiling_approximation_bound_admissible_function_sieve hT.1 (q_pos_3 α) (Nat.pos_of_ne_zero (NeZero.ne (q α)))
    (by linarith [(hQl α).2]) (tail_in_u α)
  let Q₀ : σ → ℕ := fun α => Q α * ⌈sc.T⌉₊ ^ 4 + q α * ⌈sc.T⌉₊ ^ 10
  have q0_pos : ∀ α, 0 < Q₀ α := fun α =>
    lt_of_lt_of_le (Nat.mul_pos (q_pos_3 α) (pow_pos hN 4)) (Nat.le_add_right _ _)
  have : ∀ α, NeZero (Q₀ α) := fun α => ⟨(q0_pos α).ne'⟩
  have h_surjective_divisible : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q₀ α := fun α => (sieve_card_bound α).2.1
  have coeff_deg_bound : ∀ α, (Q α : ℝ) * sc.T ^ 4 ≤ Q₀ α := fun α => (sieve_card_bound α).1
  have h_surjective_4 : ∀ α, lo ≤ Real.log (Q₀ α) ∧ Real.log (Q₀ α) ≤ U := fun α => by
    refine ⟨?_, (sieve_card_bound α).2.2⟩
    have hle : (Q α : ℝ) ≤ Q₀ α :=
      le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ analytic_approx)) (coeff_deg_bound α)
    exact le_trans (hQl α).1 (Real.log_le_log (by exact_mod_cast q_pos_3 α) hle)
  have J₀ : ∀ α, w.field_sieve_data sc (Q₀ α) ((P α).iterative_join h η) := fun α =>
    Classical.choice ((hsup (P α) (intro_hypothesis α)).1 (Q₀ α) (h_surjective_4 α).1 (by linarith [(h_surjective_4 α).2, h_log_abs_norm]))
  have h0 : Le zmod_shift_add (approximation_data_field_sieve_construction.iInf_mem_x fun α => (J₀ α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) s.y (δ * Real.sqrt M) :=
    h_threshold_bound_9 Q₀ h_surjective_divisible h_surjective_4 J₀
  let K : ∀ α, approximation_data_field_sieve_construction w (ZMod (Q₀ α)) := fun α => if is_zero_predicate P α then zero_2 else (J₀ α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction
  have hK : corner_distance_structure (approximation_data_field_sieve_construction.iInf_mem_x fun α => (J₀ α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) (approximation_data_field_sieve_construction.iInf_mem_x K) (b * Real.sqrt M) := by
    rw [← hsq]
    refine corner_distance_structure.iInf_mem_x fun α X hX => ?_
    by_cases hα : is_zero_predicate P α
    · simp only [K, hα, ↓reduceIte]
      exact h_j_bound_2 _ _ (((J₀ α).squared_norm_approx_error_bound w hX).trans he) (weighted_sum_zero α hα)
    · simp only [K, hα, ↓reduceIte, dist_self]
      exact corollary_Q
  have unique_extension : ∀ Z Z' : product_finite_type → (∀ α, ZMod (Q₀ α)), (∀ o α, ¬ is_zero_predicate P α → Z o α = Z' o α) →
      (approximation_data_field_sieve_construction.iInf_mem_x K).Y Z = (approximation_data_field_sieve_construction.iInf_mem_x K).Y Z' := by
    intro Z Z' one_point_weighted_sum_probabilistic_independence_bounds
    show approximation_data_field_sieve_construction.max_of_equivariance_maps K Z = approximation_data_field_sieve_construction.max_of_equivariance_maps K Z'
    unfold approximation_data_field_sieve_construction.max_of_equivariance_maps
    congr 1
    funext α
    by_cases hα : is_zero_predicate P α
    · simp only [K, hα, ↓reduceIte]
      rfl
    · rw [show (fun o => Z o α) = (fun o => Z' o α) from funext fun o => one_point_weighted_sum_probabilistic_independence_bounds o α hα]
  let box_map : (∀ α, ZMod (Q₀ α)) → Box q → (∀ α, ZMod (Q₀ α)) := fun a d α =>
    if is_zero_predicate P α then a α else a α + ((d α).val : ZMod (Q₀ α))
  let extend_y_to_sum_type : (∀ α, ZMod (Q₀ α)) → Box (conditional_modulus P q q₂) → (∀ α, ZMod (Q₀ α)) := fun a d α =>
    if is_zero_predicate P α then a α else a α + ((d α).val : ZMod (Q₀ α))
  have hbq : ∀ d, Function.Bijective fun a => box_map a d := by
    intro d
    have e : (fun a => box_map a d) =
        fun a => a + (fun α => if is_zero_predicate P α then 0 else ((d α).val : ZMod (Q₀ α))) := by
      funext a α
      by_cases hα : is_zero_predicate P α <;> simp [box_map, hα]
    rw [e]
    exact (Equiv.addRight _).bijective
  have bound_add_diophantine_approximation_bounds_7 : ∀ d : Box (conditional_modulus P q q₂), Function.Bijective fun a : (∀ α, ZMod (Q₀ α)) => zmod_shift_add a d :=
    fun d => (Equiv.addRight (fun α => ((d α).val : ZMod (Q₀ α)))).bijective
  have h1 := le_approximate_triangle h0 hK
  have h2 : Le box_map (approximation_data_field_sieve_construction.iInf_mem_x K) s.y (δ * Real.sqrt M + 2 * (b * Real.sqrt M)) :=
    mul_comm_le h1 hbq (fun A X => unique_extension _ _ (fun o α hα => by simp [zmod_shift_add, box_map, hα]))
  have h3 := le_map_index h2 (box_construction_is_valid (q := q) (q₂ := q₂) P)
  have h4 : Le extend_y_to_sum_type (approximation_data_field_sieve_construction.iInf_mem_x K) (map_box_crt P q₂ s.y) (δ * Real.sqrt M + 2 * (b * Real.sqrt M)) := by
    refine le_snd_projection (fst_projection_fn := extend_y_to_sum_type) ?_ h3
    intro a p
    funext α
    by_cases hα : is_zero_predicate P α
    · simp [box_map, extend_y_to_sum_type, hα]
    · have hlt : (p.1 α).val < q α := lt_of_lt_of_eq (ZMod.val_lt _) (period_pair_lattice α hα).symm
      have hm : conditional_projection P p α = (((p.1 α).val : ℕ) : ZMod (q α)) := by
        simp only [conditional_projection, hα, ↓reduceIte]
      simp only [box_map, extend_y_to_sum_type, hα, ↓reduceIte]
      rw [hm, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
  have h5 : Le zmod_shift_add (approximation_data_field_sieve_construction.iInf_mem_x K) (map_box_crt P q₂ s.y) (δ * Real.sqrt M + 2 * (b * Real.sqrt M)) :=
    mul_comm_le h4 bound_add_diophantine_approximation_bounds_7 (fun A X => unique_extension _ _ (fun o α hα => by simp [zmod_shift_add, extend_y_to_sum_type, hα]))
  have hKs : corner_distance_structure (approximation_data_field_sieve_construction.iInf_mem_x K) (approximation_data_field_sieve_construction.iInf_mem_x fun α => (J₀ α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) (b * Real.sqrt M) := fun X hX => by
    rw [dist_comm]
    exact hK X hX
  have reduction_coordinate_height_dichotomy := le_approximate_triangle h5 hKs
  have h7 : Le zmod_shift_add (approximation_data_field_sieve_construction.iInf_mem_x fun α => (J₀ α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) (map_box_crt P q₂ s.y) ((δ + 4 * b) * Real.sqrt M) :=
    le_monotone_in_delta reduction_coordinate_height_dichotomy (le_of_eq (by ring))
  have z_sub_x_ne_zero := zmod_equidistribution_main.action_transfer_le_property (p := approx_bound_fn h η P) hT hσ (map_box_crt P q₂ s.y) (Q₀ := Q₀) (Q := Q)
    (fun α => le_trans (h_surjective_4 α).2 (by linarith [hUT, h_log_abs_norm])) J₀ h7
    (fun α => le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ analytic_approx (by norm_num)) (Nat.cast_nonneg _))
      (hQq α)) coeff_deg_bound J
  refine le_monotone_in_delta z_sub_x_ne_zero (mul_le_mul_of_nonneg_right ?_ b_mem_m)
  unfold o₁ zmod_equidistribution_main.sieve_decay_power
  linarith [hnum]

end spectral_character_approximation.canonical_submodule_pair
