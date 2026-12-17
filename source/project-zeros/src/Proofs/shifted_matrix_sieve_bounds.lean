module

public import Proofs.sieve_predicate_ops
public import Proofs.predicate_height_bounds
public import Proofs.valuation_ordering_property
public import Proofs.independence_measure_action
public import Proofs.pigeonhole_mod_lift
public import Proofs.zmod_equidistribution_projection
public import Proofs.l2_tower_comparison_bound
public import Proofs.sieve_zeta_extension
public import Proofs.approximation_transfer_2
public import Proofs.additive_combinatorics_sieve
public import Proofs.probabilistic_independence_bounds_5
public import Proofs.independent_rename_partition
public import Proofs.equidistribution_relabeling

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.main_sieve_estimate.sieve_convolution_identities

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.canonical_submodule_pair

section section_start_7

variable {σ : Type} [Fintype σ] [DecidableEq σ]

private theorem transport_witness_along_equality {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {n : ℕ} [NeZero n] {a b : ℕ → ℝ → ℝ≥0} (hab : a = b)
    (ζ : structure_with_cell_distance_bound w sc n a) (hζ : zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main ζ) : ∃ ζ' : structure_with_cell_distance_bound w sc n b, ζ'.toapproximation_data_field_sieve_construction = ζ.toapproximation_data_field_sieve_construction ∧ zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main ζ' := by
  subst hab
  exact ⟨ζ, rfl, hζ⟩

private theorem sum_pi_equiv_product_pi_box_zero {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {Q : σ ⊕ σ → ℕ} [∀ s, NeZero (Q s)] (F : ∀ s, approximation_data_field_sieve_construction w (ZMod (Q s))) :
    corner_distance_structure (preimage_2 (Equiv.sumPiEquivProdPi fun s => ZMod (Q s)) (probabilistic_independence_bounds.equiv_is_valid _)
        (approximation_data_field_sieve_construction.box (approximation_data_field_sieve_construction.iInf_mem_x fun i => F (Sum.inl i)) (approximation_data_field_sieve_construction.iInf_mem_x fun i => F (Sum.inr i)))) (approximation_data_field_sieve_construction.iInf_mem_x F) 0 := by
  intro X hX
  have hZ' := (indep_pi_iff (E := fun s o => X o s)).1 hX
  obtain ⟨K, hK, hmem, -⟩ := exists_normed_set_containing_family (W := w.A.toadmissible_structure_entropy_decomposition_determinant) hZ'.2
    (x := fun s => (F s).Y fun o => X o s)
    (fun s => ⟨zero_norm_implies_special_property ((F s).mean _ (hZ'.1 s)), (F s).fix _ (hZ'.1 s)⟩)
  have hsplit := finite_sum_sum_type_decompose hK hmem
  have hL : (preimage_2 (Equiv.sumPiEquivProdPi fun s => ZMod (Q s)) (probabilistic_independence_bounds.equiv_is_valid _)
        (approximation_data_field_sieve_construction.box (approximation_data_field_sieve_construction.iInf_mem_x fun i => F (Sum.inl i)) (approximation_data_field_sieve_construction.iInf_mem_x fun i => F (Sum.inr i)))).Y X =
      span_of_finset_pairwise Finset.univ (fun i => (F (Sum.inl i)).Y fun o => X o (Sum.inl i)) ⊞₂
        span_of_finset_pairwise Finset.univ (fun i => (F (Sum.inr i)).Y fun o => X o (Sum.inr i)) := rfl
  have hR : (approximation_data_field_sieve_construction.iInf_mem_x F).Y X = span_of_finset_pairwise Finset.univ (fun s => (F s).Y fun o => X o s) := rfl
  rw [hL, hR, hsplit, dist_self]

end section_start_7

section section_start_5

variable {σ : Type} [Fintype σ] [DecidableEq σ]

omit [Fintype σ] [DecidableEq σ] in
private theorem shifted_matrix_formula (K : σ → grid_function_type) (θ : ℝ≥0) (h η : ℝ) (α : σ) :
    (cap_threshold θ K α).iterative_join h η = fun m μ => min (approx_bound_fn h η K α m μ) θ := by
  funext j μ
  simp only [grid_function_type.iterative_join, cap_threshold, approx_bound_fn]
  split_ifs <;> simp

omit [Fintype σ] [DecidableEq σ] in
private theorem shifted_matrix_subtraction {K P : σ → grid_function_type} {θ : ℝ≥0} (hKP : ∀ α j k, K α j k - θ = P α j k) (h η : ℝ) (α : σ) :
    (P α).iterative_join h η = fun m μ => approx_bound_fn h η K α m μ - θ := by
  funext j μ
  simp only [grid_function_type.iterative_join, approx_bound_fn]
  split_ifs
  · exact (hKP α j _).symm
  · simp

private lemma monotone_map_preserves_main_sieve_comparison_estimate {P : grid_function_type} {m : ℕ} {k₀ k₁ : ℤ} (hP : P.valid_encoding_structure_conditional_midpoint_protocol m k₀ k₁) (f : ℝ≥0 → ℝ≥0) (hf : Monotone f)
    (rational_in_zmultiples_implies_zero : f 0 = 0) (hf1 : ∀ x, x ≤ 1 → f x ≤ 1) : grid_function_type.valid_encoding_structure_conditional_midpoint_protocol (fun j k => f (P j k)) m k₀ k₁ := by
  obtain ⟨h1, h2, h3, h4⟩ := hP
  refine ⟨fun k => hf.comp_antitone (h1 k), fun j k => hf1 _ (h2 j k), fun j k hj => ?_, fun j k kernel_nonzero_2 => ?_⟩
  · simp [h3 j k hj, rational_in_zmultiples_implies_zero]
  · exact h4 j k fun h => kernel_nonzero_2 (by simp [h, rational_in_zmultiples_implies_zero])

private lemma commutes_with_entrywise_map (P : grid_function_type) (h η : ℝ) (f : ℝ≥0 → ℝ≥0) (rational_in_zmultiples_implies_zero : f 0 = 0) :
    grid_function_type.iterative_join (fun j k => f (P j k)) h η = fun j μ => f (grid_function_type.iterative_join P h η j μ) := by
  funext j μ
  unfold grid_function_type.iterative_join
  split_ifs <;> simp [rational_in_zmultiples_implies_zero]

private lemma exp_log_upper_bound_by_natural (t : ℝ) (ht : 0 ≤ t) :
    ∃ Q : ℕ, 0 < Q ∧ Real.exp t ≤ Q ∧ Real.log Q ≤ t + Real.log 2 := by
  refine ⟨⌈Real.exp t⌉₊, Nat.ceil_pos.mpr (Real.exp_pos t), Nat.le_ceil _, ?_⟩
  have h1 : (1 : ℝ) ≤ Real.exp t := Real.one_le_exp ht
  have h2 : (⌈Real.exp t⌉₊ : ℝ) ≤ 2 * Real.exp t := by
    have := Nat.ceil_lt_add_one (Real.exp_pos t).le
    linarith
  have h3 : (0 : ℝ) < ⌈Real.exp t⌉₊ := by exact_mod_cast Nat.ceil_pos.mpr (Real.exp_pos t)
  calc Real.log ⌈Real.exp t⌉₊ ≤ Real.log (2 * Real.exp t) := Real.log_le_log h3 h2
    _ = t + Real.log 2 := by
      rw [Real.log_mul two_ne_zero (Real.exp_pos t).ne', Real.log_exp]; ring

private lemma sqrt_monotone_double {x n : ℝ} (hn : 0 ≤ n) (h : 0 ≤ x * Real.sqrt n) :
    x * Real.sqrt n ≤ x * Real.sqrt (n + n) := by
  rcases (Real.sqrt_nonneg n).eq_or_lt with h0 | h0
  · have quadratic_form_real_part_nonnegativity : n = 0 := (Real.sqrt_eq_zero hn).1 h0.symm
    simp [quadratic_form_real_part_nonnegativity]
  · have hx : 0 ≤ x := by
      by_contra hx
      have := mul_neg_of_neg_of_pos (not_le.1 hx) h0
      linarith
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) hx

end section_start_5

theorem main_existence_theorem_main_sieve_comparison_estimate : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U zc z : ℝ}
    {σ : Type} [Fintype σ] [DecidableEq σ] {K P' P : σ → grid_function_type} {q qx q₁ q₁' q₃ Q : σ → ℕ} [∀ α, NeZero (q α)]
    [∀ α, NeZero (qx α)] [∀ α, NeZero (q₁ α)] [∀ α, NeZero (q₁' α)] [∀ α, NeZero (q₃ α)] [∀ α, NeZero (Q α)]
    {R D o ε δ δ₁ S Λ e₀ diophantine_approximation_data_diophantine_homogeneous_fraction S₁ radius_val s : ℝ} (θ : ℝ≥0) (u : approximation_data_field_sieve_construction w (∀ α, ZMod (q α))),
    zmod_equidistribution_main.sieve_condition sc → sc.e ≤ (sc.T ^ c)⁻¹ → zeta_root_condition w sc h η m k₀ k₁ lo (U + 30 * Real.log sc.T) zc →
    (∀ α, (K α).valid_encoding_structure_conditional_midpoint_protocol m k₀ k₁) → (∀ α, (P' α).valid_encoding_structure_conditional_midpoint_protocol m k₀ k₁) → (∀ α, (P α).valid_encoding_structure_conditional_midpoint_protocol m k₀ k₁) → (sc.T)⁻¹ ≤ θ → θ ≤ 1 →
    (∀ α j k, K α j k - θ = P α j k) → (∀ α j k, P' α j k - θ = P α j k) →
    2 * (Fintype.card σ : ℝ) * z ≤ sc.T ^ (1 / 1000 : ℝ) → U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) →
    lo + 30 * Real.log sc.T ≤ U → (∀ α, Real.log (q α) ≤ z) → 1 ≤ z →
    (∀ α, Real.log (q α) + 30 * Real.log sc.T ≤ U) → (∀ α, zc ≤ Real.log (q₃ α)) →
    (∀ α, (qx α : ℝ) * sc.T ^ 10 ≤ q α) → (∀ α, (q₁ α : ℝ) * sc.T ^ 10 ≤ q α) →
    (∀ α, (q₁' α : ℝ) * sc.T ^ 10 ≤ qx α) → (∀ α, (q₁' α : ℝ) * sc.T ^ 10 ≤ q₁ α) →
    (∀ α, (q₃ α : ℝ) * sc.T ^ c ≤ q₁' α) → (∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α) →
    (∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ)) →
    (∀ J : ∀ α, w.field_sieve_data sc (q α) (approx_bound_fn h η K α),
      corner_distance_structure u (approximation_data_field_sieve_construction.iInf_mem_x fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) (ε * Real.sqrt (Fintype.card σ))) →
    (∀ α, lo ≤ Real.log (q α)) →
    shift_invariance_bounds u R D o → zmod_equidistribution_main.lwe_rounding_error_bound sc (approx_bound_fn h η K) u lo U δ →
    (∀ ζ : ∀ α, structure_with_cell_distance_bound w sc (q₁ α) (approx_bound_fn h η P' α), (∀ α, zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main (ζ α)) →
      Le zmod_shift_add u (approximation_data_field_sieve_construction.iInf_mem_x fun α => (ζ α).toapproximation_data_field_sieve_construction) (δ₁ * Real.sqrt (Fintype.card σ))) →
    valuation_ordering_property u S Λ e₀ → (∑ α, Real.log (q α) ≤ S) → (∑ α, Real.log (qx α) ≤ S) →
    parameter_constraints_predicate_height_bounds diophantine_approximation_data_diophantine_homogeneous_fraction S₁ radius_val → 1 ≤ s → s ≤ S₁ → Real.log ((∏ α, (q α : ℝ)) * ∏ α, (qx α : ℝ)) ≤ s ^ 2 →
    R ≤ S₁ → R + 200 * (θ + 2) * s * (1 + Real.log (s / radius_val)) + 20 ≤ S₁ → D ≤ diophantine_approximation_data_diophantine_homogeneous_fraction / 10 ^ 9 →
    ∃ st : approximation_data_admissible_function_sieve w sc h η (Sum.elim (cap_threshold θ K) P) (Sum.elim q qx) (D + 20 * S₁ ^ 6 * Real.log diophantine_approximation_data_diophantine_homogeneous_fraction)
        (R + 200 * (θ + 2) * s * (1 + Real.log (s / radius_val)) + 20) (o + (20 + 4 * θ) * radius_val) (ε + zmod_equidistribution_main.sieve_decay_level3 sc),
      st.y = zmod_equidistribution_main.lift_to_sum_zmod θ qx u := by
  refine ⟨0, fun c _ => ?_⟩
  intro w sc h η m k₀ k₁ lo U zc z σ _ _ K P' P q qx q₁ q₁' q₃ Q _ _ _ _ _ _ R D o ε δ δ₁ S Λ e₀ diophantine_approximation_data_diophantine_homogeneous_fraction S₁ radius_val s θ u
    hT _ hSup hK _ hP h_siegel_exists h_theta_le_bound_2 hKP _ hcard hUT hlo _ coordinate_satisfies_H tail_in_u coeff_complex_height_bound q_pair _ qx_lower_bound _ hq3_2 _ _ box_extension_bound apply_monotone_id log_height_rational_bound _ _ _ _ _
    sieve_card_bound hs1 hsS h_log_card_bound_5 hRS hR' h_last_hyp_2
  have t_plus_s1_ne : (10 : ℝ) ≤ sc.T := le_trans (le_self_pow₀ (by norm_num) (by norm_num)) hT.1
  have analytic_approx : (1 : ℝ) ≤ sc.T := by linarith
  have valuation_subring_integral : (0 : ℝ) < sc.T := by linarith
  have h_log_abs_norm : 0 ≤ Real.log sc.T := Real.log_nonneg analytic_approx
  have h_log_two_nonneg : Real.log 2 ≤ Real.log sc.T := Real.log_le_log (by norm_num) (by linarith)
  have hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h0 : (0 : ℝ) ≤ Fintype.card σ := Nat.cast_nonneg _
    nlinarith
  have pos : ∀ (n : ℕ) [NeZero n], (0 : ℝ) < n := fun n _ => Nat.cast_pos.mpr (NeZero.pos n)
  have house_pow_le_pow_house : ∀ k : ℕ, (1 : ℝ) ≤ sc.T ^ k := fun k => one_le_pow₀ analytic_approx
  have qx_pow_four_le_q : ∀ α, (qx α : ℝ) * sc.T ^ 4 ≤ q α := fun α => by
    have h4 : sc.T ^ 4 ≤ sc.T ^ 10 := pow_le_pow_right₀ analytic_approx (by norm_num)
    have h0 : (0 : ℝ) ≤ qx α := Nat.cast_nonneg _
    nlinarith [q_pair α]
  have hxq : ∀ α, (qx α : ℝ) ≤ q α := fun α => by nlinarith [pos (qx α), q_pair α, house_pow_le_pow_house 10]
  have three_x_le_j : ∀ α, (q₃ α : ℝ) ≤ qx α := fun α => by
    have a1 : (q₃ α : ℝ) ≤ q₁' α := by nlinarith [pos (q₃ α), hq3_2 α, house_pow_le_pow_house c]
    have a2 : (q₁' α : ℝ) ≤ qx α := by nlinarith [pos (q₁' α), qx_lower_bound α, house_pow_le_pow_house 10]
    linarith
  have log_bound_ineq : ∀ α, zc ≤ Real.log (qx α) := fun α => (coeff_complex_height_bound α).trans (Real.log_le_log (pos _) (three_x_le_j α))
  have forall_index : ∀ α, zc ≤ Real.log (q α) := fun α => (log_bound_ineq α).trans (Real.log_le_log (pos _) (hxq α))
  have neg_log_finite_place : ∀ α, Real.log (q α) ≤ U + 30 * Real.log sc.T := fun α => by linarith [tail_in_u α]
  have hUx : ∀ α, Real.log (qx α) ≤ U + 30 * Real.log sc.T := fun α =>
    (Real.log_le_log (pos _) (hxq α)).trans (neg_log_finite_place α)
  have h_q_exists_3 : ∀ α, Real.log (q α) ≤ sc.T ^ (1 / 1000 : ℝ) := fun α => by linarith [tail_in_u α]
  have h_mono_bound_7 : ∀ (f : ℝ≥0 → ℝ≥0), Monotone f → f 0 = 0 → (∀ x, x ≤ 1 → f x ≤ 1) → ∀ α (n : ℕ) [NeZero n],
      lo ≤ Real.log n → Real.log n ≤ U + 30 * Real.log sc.T →
      Nonempty (w.field_sieve_data sc n fun j μ => f (approx_bound_fn h η K α j μ)) := by
    intro f hf rational_in_zmultiples_implies_zero hf1 α n _ h1 h2
    have := (hSup _ (monotone_map_preserves_main_sieve_comparison_estimate (hK α) f hf rational_in_zmultiples_implies_zero hf1)).1 n h1 h2
    rwa [commutes_with_entrywise_map _ _ _ f rational_in_zmultiples_implies_zero] at this
  have h_monotone_bound_2 : ∀ (f : ℝ≥0 → ℝ≥0), Monotone f → f 0 = 0 → (∀ x, x ≤ 1 → f x ≤ 1) → ∀ α (n : ℕ) [NeZero n],
      zc ≤ Real.log n → Real.log n ≤ U + 30 * Real.log sc.T →
      ∃ ζ : structure_with_cell_distance_bound w sc n (fun j μ => f (approx_bound_fn h η K α j μ)), zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main ζ := by
    intro f hf rational_in_zmultiples_implies_zero hf1 α n _ h1 h2
    have := (hSup _ (monotone_map_preserves_main_sieve_comparison_estimate (hK α) f hf rational_in_zmultiples_implies_zero hf1)).2 n h1 h2
    rwa [commutes_with_entrywise_map _ _ _ f rational_in_zmultiples_implies_zero] at this
  have exp_log_add_pow : ∀ x : ℝ, 0 < x → Real.exp (Real.log x + 10 * Real.log sc.T) = x * sc.T ^ 10 := fun x hx => by
    rw [Real.exp_add, Real.exp_log hx, show (10 : ℝ) * Real.log sc.T = ((10 : ℕ) : ℝ) * Real.log sc.T by norm_num,
      Real.exp_nat_mul, Real.exp_log valuation_subring_integral]
  choose Q₀ q0_pos h_exp_log_bound exp_log_upper_bound using fun α => exp_log_upper_bound_by_natural (max lo (Real.log (q α) + 10 * Real.log sc.T))
    (le_max_of_le_right (by have := Real.log_natCast_nonneg (q α); linarith))
  have : ∀ α, NeZero (Q₀ α) := fun α => ⟨(q0_pos α).ne'⟩
  have h_q_t_pow_bound : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q₀ α := fun α => by
    rw [← exp_log_add_pow _ (pos _)]
    exact (Real.exp_le_exp.mpr (le_max_right _ _)).trans (h_exp_log_bound α)
  have log_lower_bound_3 : ∀ α, lo ≤ Real.log (Q₀ α) := fun α => by
    have := Real.log_le_log (Real.exp_pos _) (h_exp_log_bound α)
    rw [Real.log_exp] at this
    exact (le_max_left _ _).trans this
  have log_q_bound_3 : ∀ α, Real.log (Q₀ α) ≤ U - 20 * Real.log sc.T + Real.log 2 := fun α => by
    have h1 := exp_log_upper_bound α
    have h2 : max lo (Real.log (q α) + 10 * Real.log sc.T) ≤ U - 20 * Real.log sc.T :=
      max_le (by linarith) (by linarith [tail_in_u α])
    linarith
  choose Q₂ quadratic_form_bound_2 h_exp_log_bound_3 h_q2 using fun α => exp_log_upper_bound_by_natural (Real.log (Q₀ α) + 10 * Real.log sc.T)
    (by have := Real.log_natCast_nonneg (Q₀ α); linarith)
  have : ∀ α, NeZero (Q₂ α) := fun α => ⟨(quadratic_form_bound_2 α).ne'⟩
  have h_le_ceil : ∀ α, (Q₀ α : ℝ) * sc.T ^ 10 ≤ Q₂ α := fun α => by
    rw [← exp_log_add_pow _ (pos _)]; exact h_exp_log_bound_3 α
  have q_two_exists : ∀ α, lo ≤ Real.log (Q₂ α) := fun α => by
    have := Real.log_le_log (Real.exp_pos _) (h_exp_log_bound_3 α)
    rw [Real.log_exp] at this
    linarith [log_lower_bound_3 α]
  have log_le_u : ∀ α, Real.log (Q₀ α) ≤ U + 30 * Real.log sc.T := fun α => by linarith [log_q_bound_3 α]
  have h_log_upper_bound : ∀ α, Real.log (Q₂ α) ≤ U + 30 * Real.log sc.T := fun α => by linarith [h_q2 α, log_q_bound_3 α]
  have h_log_bound : ∀ α, Real.log (Q₀ α) ≤ sc.T ^ (1 / 1000 : ℝ) := fun α => (log_le_u α).trans hUT
  have h_q2_ne_q : ∀ α, Real.log (Q₂ α) ≤ sc.T ^ (1 / 1000 : ℝ) := fun α => (h_log_upper_bound α).trans hUT
  have h_min_monotone : Monotone fun x : ℝ≥0 => min x θ := fun x y hxy => min_le_min_right θ hxy
  have monotone_sub_theta : Monotone fun x : ℝ≥0 => x - θ := fun x y hxy => tsub_le_tsub_right hxy θ
  have h_monotone_6 : Monotone fun x : ℝ≥0 => (1 / 2 : ℝ≥0) * x := fun x y hxy => mul_le_mul_of_nonneg_left hxy zero_le
  have power_of_four_bound : Monotone fun x : ℝ≥0 => (1 / 2 : ℝ≥0) * (x + min x θ) := fun x y hxy =>
    mul_le_mul_of_nonneg_left (add_le_add hxy (min_le_min_right θ hxy)) zero_le
  have h_monotone_fn : Monotone fun x : ℝ≥0 => (1 / 2 : ℝ≥0) * (x + (x - θ)) := fun x y hxy =>
    mul_le_mul_of_nonneg_left (add_le_add hxy (tsub_le_tsub_right hxy θ)) zero_le
  have h_min_le_one : ∀ x : ℝ≥0, x ≤ 1 → min x θ ≤ 1 := fun x hx => (min_le_left _ _).trans hx
  have limit_under_at_top_def : ∀ x : ℝ≥0, x ≤ 1 → x - θ ≤ 1 := fun x hx => tsub_le_self.trans hx
  have half_le_one : ∀ x : ℝ≥0, x ≤ 1 → (1 / 2 : ℝ≥0) * x ≤ 1 := fun x hx =>
    (mul_le_of_le_one_left zero_le (by norm_num)).trans hx
  have log_bound_height_and_lattice_definitions : ∀ x : ℝ≥0, x ≤ 1 → (1 / 2 : ℝ≥0) * (x + min x θ) ≤ 1 := fun x hx =>
    calc (1 / 2 : ℝ≥0) * (x + min x θ) ≤ (1 / 2) * (1 + 1) :=
          mul_le_mul_of_nonneg_left (add_le_add hx ((min_le_left _ _).trans hx)) zero_le
      _ = 1 := by norm_num
  have h_expr_le_one : ∀ x : ℝ≥0, x ≤ 1 → (1 / 2 : ℝ≥0) * (x + (x - θ)) ≤ 1 := fun x hx =>
    calc (1 / 2 : ℝ≥0) * (x + (x - θ)) ≤ (1 / 2) * (1 + 1) :=
          mul_le_mul_of_nonneg_left (add_le_add hx (tsub_le_self.trans hx)) zero_le
      _ = 1 := by norm_num
  let J : ∀ α, w.field_sieve_data sc (q α) (approx_bound_fn h η K α) := fun α =>
    (h_mono_bound_7 id monotone_id rfl (fun _ hx => hx) α (q α) (apply_monotone_id α) (neg_log_finite_place α)).some
  choose h_approx_struct h_zeta_properties_2 h_zeta_in_k using fun α => zmod_equidistribution_main.exists_zeta_with_given_properties hT (h_q_exists_3 α) (J α)
  choose h_cell_distance_bound_2 h_zeta_pow using fun α => h_monotone_bound_2 _ h_min_monotone (by simp) h_min_le_one α (q α) (forall_index α) (neg_log_finite_place α)
  choose h_shifted_approx_struct h_range_base using fun α => h_monotone_bound_2 _ monotone_sub_theta (by simp) limit_under_at_top_def α (qx α) (log_bound_ineq α) (hUx α)
  choose h_seminorm_choice h_semi_norm using fun α => h_monotone_bound_2 _ monotone_sub_theta (by simp) limit_under_at_top_def α (q α) (forall_index α) (neg_log_finite_place α)
  choose h_seminorm_extension chosen_seminorm using fun α => h_monotone_bound_2 _ h_monotone_6 (by simp) half_le_one α (q α) (forall_index α) (neg_log_finite_place α)
  choose h_choose_3 h_seminorm_witness using fun α => h_monotone_bound_2 _ power_of_four_bound (by simp) log_bound_height_and_lattice_definitions α (q α) (forall_index α) (neg_log_finite_place α)
  choose h_seminorm_4 h_seminorm_bound using fun α => h_monotone_bound_2 _ h_monotone_fn (by simp) h_expr_le_one α (q α) (forall_index α) (neg_log_finite_place α)
  have h_k_g_snd := zmod_equidistribution_main.main_pigeonhole_construction (a := approx_bound_fn h η K) h_siegel_exists h_theta_le_bound_2 hT hσ h_approx_struct h_cell_distance_bound_2 h_shifted_approx_struct h_seminorm_choice h_zeta_in_k h_zeta_pow h_range_base h_semi_norm h_seminorm_extension h_choose_3 h_seminorm_4
    chosen_seminorm h_seminorm_witness h_seminorm_bound qx_pow_four_le_q h_q_t_pow_bound h_log_bound
    (fun α => ⟨h_mono_bound_7 id monotone_id rfl (fun _ hx => hx) α (Q₀ α) (log_lower_bound_3 α) (log_le_u α),
      h_mono_bound_7 _ h_min_monotone (by simp) h_min_le_one α (Q₀ α) (log_lower_bound_3 α) (log_le_u α),
      h_mono_bound_7 _ monotone_sub_theta (by simp) limit_under_at_top_def α (Q₀ α) (log_lower_bound_3 α) (log_le_u α)⟩)
    (fun α => ⟨h_mono_bound_7 _ h_monotone_6 (by simp) half_le_one α (Q₀ α) (log_lower_bound_3 α) (log_le_u α),
      h_mono_bound_7 _ power_of_four_bound (by simp) log_bound_height_and_lattice_definitions α (Q₀ α) (log_lower_bound_3 α) (log_le_u α),
      h_mono_bound_7 _ h_monotone_fn (by simp) h_expr_le_one α (Q₀ α) (log_lower_bound_3 α) (log_le_u α)⟩)
    Q₂ h_le_ceil h_q2_ne_q (fun α => h_mono_bound_7 _ h_min_monotone (by simp) h_min_le_one α (Q₂ α) (q_two_exists α) (h_log_upper_bound α))
  have h_witt_congruence_6 : corner_distance_structure u (approximation_data_field_sieve_construction.iInf_mem_x fun α => (h_approx_struct α).toapproximation_data_field_sieve_construction) (ε * Real.sqrt (Fintype.card σ)) := by
    have e : (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) = fun α => (h_approx_struct α).toapproximation_data_field_sieve_construction := funext fun α => (h_zeta_properties_2 α).symm
    have := box_extension_bound J
    rwa [e] at this
  have h1 := spectral_character_approximation.zmod_equidistribution_main.corner_distance_structure.lift_to_product_zmod (q' := qx) θ h_witt_congruence_6
  have sl_condition : ∀ i, ∃ ζ' : structure_with_cell_distance_bound w sc (q i) ((cap_threshold θ K i).iterative_join h η), ζ'.toapproximation_data_field_sieve_construction = (h_cell_distance_bound_2 i).toapproximation_data_field_sieve_construction ∧ zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main ζ' :=
    fun i => transport_witness_along_equality (shifted_matrix_formula K θ h η i).symm (h_cell_distance_bound_2 i) (h_zeta_pow i)
  have hSR : ∀ i, ∃ ζ' : structure_with_cell_distance_bound w sc (qx i) ((P i).iterative_join h η), ζ'.toapproximation_data_field_sieve_construction = (h_shifted_approx_struct i).toapproximation_data_field_sieve_construction ∧ zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main ζ' :=
    fun i => transport_witness_along_equality (shifted_matrix_subtraction hKP h η i).symm (h_shifted_approx_struct i) (h_range_base i)
  choose h_z_eq_kappa h_chosen_witness term_tupslp using sl_condition
  choose choice_fn chosen_witness_3 h_sr_choice using hSR
  let s_map : ∀ s, structure_with_cell_distance_bound w sc (Sum.elim q qx s) ((Sum.elim (cap_threshold θ K) P s).iterative_join h η) := fun s =>
    match s with
    | Sum.inl i => h_z_eq_kappa i
    | Sum.inr i => choice_fn i
  have h_theta_maps_to_s : (θ : ℝ) ≤ S₁ := by
    have : (θ : ℝ) ≤ 1 := by exact_mod_cast h_theta_le_bound_2
    linarith
  have w_exists := zmod_equidistribution_main.relation_transfer_with_bounds (q' := qx) sieve_card_bound θ h_theta_maps_to_s hs1 hsS h_log_card_bound_5 hRS hR' h_last_hyp_2 log_height_rational_bound
  have h3 := sum_pi_equiv_product_pi_box_zero (Q := Sum.elim q qx) (fun s => (s_map s).toapproximation_data_field_sieve_construction)
  have eL : (approximation_data_field_sieve_construction.iInf_mem_x fun i => (s_map (Sum.inl i)).toapproximation_data_field_sieve_construction : approximation_data_field_sieve_construction w (∀ i, ZMod (Sum.elim q qx (Sum.inl i)))) = (approximation_data_field_sieve_construction.iInf_mem_x fun i => (h_cell_distance_bound_2 i).toapproximation_data_field_sieve_construction : approximation_data_field_sieve_construction w (∀ i, ZMod (Sum.elim q qx (Sum.inl i)))) :=
    congrArg approximation_data_field_sieve_construction.iInf_mem_x (funext fun i => h_chosen_witness i)
  have inverse_complexity_factor : (approximation_data_field_sieve_construction.iInf_mem_x fun i => (s_map (Sum.inr i)).toapproximation_data_field_sieve_construction : approximation_data_field_sieve_construction w (∀ i, ZMod (Sum.elim q qx (Sum.inr i)))) = (approximation_data_field_sieve_construction.iInf_mem_x fun i => (h_shifted_approx_struct i).toapproximation_data_field_sieve_construction : approximation_data_field_sieve_construction w (∀ i, ZMod (Sum.elim q qx (Sum.inr i)))) :=
    congrArg approximation_data_field_sieve_construction.iInf_mem_x (funext fun i => chosen_witness_3 i)
  refine ⟨⟨s_map, fun s => ?_, zmod_equidistribution_main.lift_to_sum_zmod θ qx u, predicate_preserved_under_map _ w_exists, fun X hX => ?_⟩, rfl⟩
  · cases s with
    | inl i => exact term_tupslp i
    | inr i => exact h_sr_choice i
  · have a1 := corner_distance_structure.preimage_2 (probabilistic_independence_bounds.equiv_is_valid (Equiv.sumPiEquivProdPi fun s => ZMod (Sum.elim q qx s))) h1 X hX
    have a2 := corner_distance_structure.preimage_2 (probabilistic_independence_bounds.equiv_is_valid (Equiv.sumPiEquivProdPi fun s => ZMod (Sum.elim q qx s))) h_k_g_snd X hX
    have a3 := h3 X hX
    rw [eL, inverse_complexity_factor] at a3
    have t := (dist_triangle _ _ _).trans (add_le_add a1 ((dist_triangle _ _ _).trans (add_le_add a2 a3)))
    refine t.trans ?_
    rw [Fintype.card_sum, Nat.cast_add, add_zero, ← add_mul]
    exact sqrt_monotone_double (Nat.cast_nonneg _) (by rw [add_mul]; linarith [dist_nonneg.trans t])

end spectral_character_approximation.main_sieve_estimate.sieve_convolution_identities
