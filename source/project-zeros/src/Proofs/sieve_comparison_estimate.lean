module

public import Proofs.sieve_predicate_ops
public import Proofs.predicate_height_bounds
public import Proofs.valuation_ordering_property
public import Proofs.independence_measure_action
public import Proofs.pigeonhole_mod_lift
public import Proofs.zmod_equidistribution_projection
public import Proofs.l2_tower_comparison_bound
public import Proofs.crt_offset_construction
public import Proofs.polytope_eval_truncation
public import Proofs.free_lattice_independence
public import Proofs.surjection_measure_transfer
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

section Helpers

variable {σ : Type} [Fintype σ] [DecidableEq σ]

omit [Fintype σ] [DecidableEq σ] in
private theorem min_truncation_formula (K : σ → grid_function_type) (θ : ℝ≥0) (h η : ℝ) (α : σ) :
    (cap_threshold θ K α).iterative_join h η = fun m μ => min (approx_bound_fn h η K α m μ) θ := by
  funext j μ
  simp only [grid_function_type.iterative_join, cap_threshold, approx_bound_fn]
  split_ifs <;> simp

omit [Fintype σ] [DecidableEq σ] in
private theorem shifted_kernel_eq_subtraction {K P : σ → grid_function_type} {θ : ℝ≥0} (hKP : ∀ α j k, K α j k - θ = P α j k) (h η : ℝ) (α : σ) :
    (P α).iterative_join h η = fun m μ => approx_bound_fn h η K α m μ - θ := by
  funext j μ
  simp only [grid_function_type.iterative_join, approx_bound_fn]
  split_ifs
  · exact (hKP α j _).symm
  · simp

omit [Fintype σ] [DecidableEq σ] in
private theorem truncated_kernel_preserves_bounded_support {K : σ → grid_function_type} {θ : ℝ≥0} {m : ℕ} {k₀ k₁ : ℤ} (hK : ∀ α, (K α).valid_encoding_structure_conditional_midpoint_protocol m k₀ k₁) (α : σ) :
    (cap_threshold θ K α).valid_encoding_structure_conditional_midpoint_protocol m k₀ k₁ := by
  obtain ⟨ha, hle, hz, hs⟩ := hK α
  refine ⟨fun k i j hij => ?_, fun j k => ?_, fun j k hj => ?_, fun j k kernel_nonzero_2 => ?_⟩
  · simp only [cap_threshold]
    exact min_le_min_right θ (ha k hij)
  · simp only [cap_threshold]
    exact (min_le_left _ _).trans (hle j k)
  · simp [cap_threshold, hz j k hj]
  · refine hs j k fun h0 => kernel_nonzero_2 ?_
    simp [cap_threshold, h0]

omit [Fintype σ] [DecidableEq σ] in
private theorem exists_intermediate_moduli {T lo U : ℝ} (hT : 10 ≤ T) {q : σ → ℕ} [∀ α, NeZero (q α)]
    (hlo : lo + 30 * Real.log T ≤ U) (tail_in_u : ∀ α, Real.log (q α) + 30 * Real.log T ≤ U) :
    ∃ Q : σ → ℕ, (∀ α, NeZero (Q α)) ∧ ∀ α, (q α : ℝ) * T ^ 10 ≤ Q α ∧ lo ≤ Real.log (Q α) ∧
      Real.log (Q α) ≤ U - 10 * Real.log T := by
  have valuation_subring_integral : 0 < T := by linarith
  have h_u_exists : Real.log 2 ≤ Real.log T := Real.log_le_log (by norm_num) (by linarith)
  have linear_le_tower : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have t_plus_s1_ne : Real.exp (10 * Real.log T) = T ^ 10 := by
    rw [show (10 : ℝ) * Real.log T = ((10 : ℕ) : ℝ) * Real.log T by norm_num, Real.exp_nat_mul,
      Real.exp_log valuation_subring_integral]
  refine ⟨fun α => ⌈Real.exp (max lo (Real.log (q α) + 10 * Real.log T))⌉₊,
    fun α => ⟨(Nat.ceil_pos.2 (Real.exp_pos _)).ne'⟩, fun α => ?_⟩
  set L := max lo (Real.log (q α) + 10 * Real.log T) with hL
  show (q α : ℝ) * T ^ 10 ≤ (⌈Real.exp L⌉₊ : ℝ) ∧ lo ≤ Real.log (⌈Real.exp L⌉₊ : ℝ) ∧
    Real.log (⌈Real.exp L⌉₊ : ℝ) ≤ U - 10 * Real.log T
  have zero_character_bounded_denominator : (0 : ℝ) < q α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (q α))
  have hlq : 0 ≤ Real.log (q α) :=
    Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne (q α)))
  have fourier_parity : Real.exp L ≤ ⌈Real.exp L⌉₊ := Nat.le_ceil _
  have implies_euclidean_plane : (⌈Real.exp L⌉₊ : ℝ) < Real.exp L + 1 := Nat.ceil_lt_add_one (Real.exp_pos _).le
  have n0_le_l : Real.log (q α) + 10 * Real.log T ≤ L := le_max_right _ _
  have h_lo_le_l : lo ≤ L := le_max_left _ _
  have l_pos : 0 ≤ L := le_trans (by linarith) n0_le_l
  have h_poly_ineq_6 : 1 ≤ Real.exp L := Real.one_le_exp l_pos
  have hLU : L ≤ U - 10 * Real.log T - Real.log 2 := max_le (by linarith) (by linarith [tail_in_u α])
  refine ⟨?_, ?_, ?_⟩
  · calc (q α : ℝ) * T ^ 10 = Real.exp (Real.log (q α) + 10 * Real.log T) := by
          rw [Real.exp_add, Real.exp_log zero_character_bounded_denominator, t_plus_s1_ne]
      _ ≤ Real.exp L := Real.exp_le_exp.2 n0_le_l
      _ ≤ _ := fourier_parity
  · calc lo ≤ L := h_lo_le_l
      _ = Real.log (Real.exp L) := (Real.log_exp L).symm
      _ ≤ _ := Real.log_le_log (Real.exp_pos _) fourier_parity
  · calc Real.log (⌈Real.exp L⌉₊ : ℝ) ≤ Real.log (2 * Real.exp L) :=
          Real.log_le_log (lt_of_lt_of_le (Real.exp_pos _) fourier_parity) (by linarith)
      _ = Real.log 2 + L := by rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
      _ ≤ U - 10 * Real.log T := by linarith

private theorem cast_eq_of_eq {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {Q : ℕ} [NeZero Q] {a b : ℕ → ℝ → ℝ≥0} (hab : a = b)
    (J : w.field_sieve_data sc Q a) : (hab ▸ J : w.field_sieve_data sc Q b).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction = J.toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction := by
  subst hab
  rfl

private def fin_swap_equiv (Q : σ ⊕ σ → ℕ) :
    (∀ i, ZMod (Q (Sum.inr i))) × (∀ i, ZMod (Q (Sum.inl i))) ≃ ∀ s, ZMod (Q s) :=
  (Equiv.prodComm _ _).trans (Equiv.sumPiEquivProdPi fun s => ZMod (Q s)).symm

private theorem restriction_of_le_property {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {Q P : σ ⊕ σ → ℕ} [∀ s, NeZero (Q s)] [∀ s, NeZero (P s)]
    (F : ∀ s, approximation_data_field_sieve_construction w (ZMod (Q s))) (hN : ∀ s (X : product_finite_type → ZMod (Q s)), uniform_random_variable X → is_nonpositive_on_special_set ((F s).Y X))
    {y : approximation_data_field_sieve_construction w (∀ s, ZMod (P s))} {δ : ℝ} (h : Le zmod_shift_add (approximation_data_field_sieve_construction.iInf_mem_x F) y δ) :
    Le (crt_offset_from_X (Q := fun i => Q (Sum.inr i)) (P := P)) (approximation_data_field_sieve_construction.iInf_mem_x fun i => F (Sum.inr i)) y δ := by
  classical
  have h_eigenspace_bijective : ∀ d : (∀ s, ZMod (P s)),
      Function.Bijective fun a => crt_offset_from_X (Q := fun i => Q (Sum.inr i)) (P := P) a d := by
    intro d
    refine ⟨fun a b hab => ?_, fun b => ⟨fun i => b i - ((d (Sum.inr i)).val : ZMod (Q (Sum.inr i))), ?_⟩⟩
    · funext i
      have := congrFun hab i
      simp only [crt_offset_from_X] at this
      exact add_right_cancel this
    · funext i
      simp [crt_offset_from_X]
  have h_forall_d : ∀ d : (∀ s, ZMod (P s)),
      Function.Bijective fun a : (∀ i, ZMod (Q (Sum.inl i))) =>
        fun i => a i + ((d (Sum.inl i)).val : ZMod (Q (Sum.inl i))) := by
    intro d
    refine ⟨fun a b hab => ?_, fun b => ⟨fun i => b i - ((d (Sum.inl i)).val : ZMod (Q (Sum.inl i))), ?_⟩⟩
    · funext i
      exact add_right_cancel (congrFun hab i)
    · funext i
      simp
  let act' : (∀ i, ZMod (Q (Sum.inr i))) × (∀ i, ZMod (Q (Sum.inl i))) → (∀ s, ZMod (P s)) →
      (∀ i, ZMod (Q (Sum.inr i))) × (∀ i, ZMod (Q (Sum.inl i))) := fun a d =>
    (crt_offset_from_X (Q := fun i => Q (Sum.inr i)) (P := P) a.1 d,
      fun i => a.2 i + ((d (Sum.inl i)).val : ZMod (Q (Sum.inl i))))
  have h_bijective_act : ∀ d, Function.Bijective fun a => act' a d := fun d => (h_eigenspace_bijective d).prodMap (h_forall_d d)
  have hcomm : ∀ a d, fin_swap_equiv Q (act' a d) = zmod_shift_add (fin_swap_equiv Q a) d := by
    intro a d
    funext s
    cases s <;> rfl
  have h2 := surjection_transfer.le_transfer_along_surjection h (probabilistic_independence_bounds.equiv_is_valid (fin_swap_equiv Q)) h_bijective_act hcomm
  have h3 := le_fst_projection (fst_projection_fn := crt_offset_from_X (Q := fun i => Q (Sum.inr i)) (P := P)) h_eigenspace_bijective (fun _ _ => rfl) h2
  have h4 : corner_distance_structure (push (preimage_2 (fin_swap_equiv Q) (probabilistic_independence_bounds.equiv_is_valid (fin_swap_equiv Q)) (approximation_data_field_sieve_construction.iInf_mem_x F)))
      (approximation_data_field_sieve_construction.iInf_mem_x fun i => F (Sum.inr i)) 0 := by
    intro A hA
    obtain ⟨U, hU, h_val_bound_6⟩ := exists_independent_rename (∀ i, ZMod (Q (Sum.inl i))) hA.1
    have hAU : uniform_random_variable (shifted_pair A U) := indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨hA, hU, h_val_bound_6.symm⟩
    rw [push_y_evaluates_component _ A U hAU]
    have one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable fun o => fin_swap_equiv Q (shifted_pair A U o) :=
      independent_family_measure.indep_equiv_map hAU (fin_swap_equiv Q)
    have hZ' := (indep_pi_iff (E := fun s o => fin_swap_equiv Q (shifted_pair A U o) s)).1 one_point_weighted_sum_probabilistic_independence_bounds
    obtain ⟨K, hK, hmem, hKN⟩ := exists_normed_set_containing_family (W := w.A.toadmissible_structure_entropy_decomposition_determinant) hZ'.2
      (x := fun s => (F s).Y fun o => fin_swap_equiv Q (shifted_pair A U o) s)
      (fun s => ⟨hN s _ (hZ'.1 s), (F s).fix _ (hZ'.1 s)⟩)
    have hsplit := finite_sum_sum_type_decompose hK hmem
    have hL : (approximation_data_field_sieve_construction.iInf_mem_x fun i => F (Sum.inl i)).Y U ∈ K := finite_sum_mem_set hK _ fun i => hmem (Sum.inl i)
    have stabilizer_fixed_pt_2 := (approximation_data_field_sieve_construction.iInf_mem_x fun i => F (Sum.inl i)).fix U hU
    have valuation_ring_prop := (approximation_data_field_sieve_construction.iInf_mem_x fun i => F (Sum.inr i)).fix A hA
    have hY : (preimage_2 (fin_swap_equiv Q) (probabilistic_independence_bounds.equiv_is_valid (fin_swap_equiv Q)) (approximation_data_field_sieve_construction.iInf_mem_x F)).Y (shifted_pair A U) =
        (approximation_data_field_sieve_construction.iInf_mem_x fun i => F (Sum.inl i)).Y U ⊞₂ (approximation_data_field_sieve_construction.iInf_mem_x fun i => F (Sum.inr i)).Y A := hsplit
    rw [hY, projection_ignores_independent_summand h_val_bound_6 (independent_family_measure.indep_self A) (hKN _ hL) stabilizer_fixed_pt_2 valuation_ring_prop, iterated_step.fixed_point_implies_projection_identity valuation_ring_prop,
      dist_self]
  simpa using le_approximate_triangle h3 h4

end Helpers

theorem main_sieve_comparison_main_sieve_comparison_estimate : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U zc z : ℝ}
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
    shift_invariance_bounds u R D o → zmod_equidistribution_main.lwe_rounding_error_bound sc (approx_bound_fn h η K) u lo U δ →
    (∀ ζ : ∀ α, structure_with_cell_distance_bound w sc (q₁ α) (approx_bound_fn h η P' α), (∀ α, zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main (ζ α)) →
      Le zmod_shift_add u (approximation_data_field_sieve_construction.iInf_mem_x fun α => (ζ α).toapproximation_data_field_sieve_construction) (δ₁ * Real.sqrt (Fintype.card σ))) →
    valuation_ordering_property u S Λ e₀ → (∑ α, Real.log (q α) ≤ S) → (∑ α, Real.log (qx α) ≤ S) →
    parameter_constraints_predicate_height_bounds diophantine_approximation_data_diophantine_homogeneous_fraction S₁ radius_val → 1 ≤ s → s ≤ S₁ → Real.log ((∏ α, (q α : ℝ)) * ∏ α, (qx α : ℝ)) ≤ s ^ 2 →
    R ≤ S₁ → D ≤ diophantine_approximation_data_diophantine_homogeneous_fraction / 10 ^ 9 →
    (∀ (measurability_and_transfer : σ → ℕ) [∀ i, NeZero (measurability_and_transfer i)], (∀ i, (qx i : ℝ) * sc.T ^ 10 ≤ measurability_and_transfer i) →
        (∀ i, lo ≤ Real.log (measurability_and_transfer i) ∧ Real.log (measurability_and_transfer i) ≤ U - 10 * Real.log sc.T) → ∀ J : ∀ i, w.field_sieve_data sc (measurability_and_transfer i) (approx_bound_fn h η P i),
          Le crt_offset_from_X (approximation_data_field_sieve_construction.iInf_mem_x fun i => (J i).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) (zmod_equidistribution_main.lift_to_sum_zmod θ qx u)
            ((δ + zmod_equidistribution_main.sieve_decay_power sc 4) * Real.sqrt (Fintype.card (σ ⊕ σ)))) := by
  refine ⟨0, fun c _ => ?_⟩
  intro w sc h η m k₀ k₁ lo U zc z σ _ _ K P' P q qx q₁ q₁' q₃ Q _ _ _ _ _ _ R D o ε δ δ₁ S Λ e₀ diophantine_approximation_data_diophantine_homogeneous_fraction S₁ radius_val s θ u
    hT _ hSup hK _ hP h_eventually_3 h_theta_le_bound_2 hKP _ hcard hUT hlo _ coordinate_satisfies_H tail_in_u coeff_complex_height_bound q_pair _ qx_lower_bound _ hq3_2 _ _ _ _ h_valuation_iff _ _ _ _ _ _ _ _ _ _ measurability_and_transfer _ h_top_le_preimage
    j_var J
  have t_plus_s1_ne : (10 : ℝ) ≤ sc.T := le_trans (le_self_pow₀ (by norm_num) (by norm_num)) hT.1
  have analytic_approx : (1 : ℝ) ≤ sc.T := by linarith
  have h_log_abs_norm : 0 ≤ Real.log sc.T := Real.log_nonneg analytic_approx
  have hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h0 : (0 : ℝ) ≤ Fintype.card σ := Nat.cast_nonneg _
    nlinarith
  have house_pow_le_pow_house : ∀ k : ℕ, (1 : ℝ) ≤ sc.T ^ k := fun k => one_le_pow₀ analytic_approx
  have qx_pow_four_le_q : ∀ α, (qx α : ℝ) * sc.T ^ 4 ≤ q α := fun α => by
    have h4 : sc.T ^ 4 ≤ sc.T ^ 10 := pow_le_pow_right₀ analytic_approx (by norm_num)
    have h0 : (0 : ℝ) ≤ qx α := Nat.cast_nonneg _
    nlinarith [q_pair α]
  have hp : ∀ α m μ, approx_bound_fn h η K α m μ ≤ 1 := by
    intro α j μ
    simp only [approx_bound_fn, grid_function_type.iterative_join]
    split_ifs
    · exact (hK α).2.1 _ _
    · exact zero_le_one
  have hex : ∀ (Q' : σ → ℕ) [∀ α, NeZero (Q' α)], (∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q' α) →
      (∀ α, lo ≤ Real.log (Q' α) ∧ Real.log (Q' α) ≤ U + 30 * Real.log sc.T) →
      ∀ α, Nonempty (w.field_sieve_data sc (Q' α) (approx_bound_fn h η K α)) ∧
        Nonempty (w.field_sieve_data sc (Q' α) (fun m μ => min (approx_bound_fn h η K α m μ) θ)) ∧
        Nonempty (w.field_sieve_data sc (Q' α) (fun m μ => approx_bound_fn h η K α m μ - θ)) ∧
        Nonempty (w.field_sieve_data sc (Q' α) ((1 / 2 : ℝ≥0) • approx_bound_fn h η K α)) ∧
        Nonempty (w.field_sieve_data sc (Q' α) ((1 / 2 : ℝ≥0) • (approx_bound_fn h η K α + fun m μ => min (approx_bound_fn h η K α m μ) θ))) ∧
        Nonempty (w.field_sieve_data sc (Q' α) ((1 / 2 : ℝ≥0) • (approx_bound_fn h η K α + fun m μ => approx_bound_fn h η K α m μ - θ))) := by
    intro Q' _ _ hQ' α
    refine ⟨(hSup (K α) (hK α)).1 (Q' α) (hQ' α).1 (hQ' α).2, ?_, ?_, ?_, ?_, ?_⟩
    · rw [← min_truncation_formula K θ h η α]
      exact (hSup _ (truncated_kernel_preserves_bounded_support hK α)).1 (Q' α) (hQ' α).1 (hQ' α).2
    · rw [← shifted_kernel_eq_subtraction hKP h η α]
      exact (hSup (P α) (hP α)).1 (Q' α) (hQ' α).1 (hQ' α).2
    · simp only [approx_bound_fn]
      rw [← sieve_construction_estimates.bijective_pairing_existence.polytope_eval_truncation_shift.scalar_mult_eval]
      exact (hSup _ (sieve_construction_estimates.bijective_pairing_existence.polytope_eval_truncation_shift.scaling_preserves_property_polytope_eval_truncation_shift (hK α) (by norm_num))).1 (Q' α) (hQ' α).1 (hQ' α).2
    · simp only [approx_bound_fn]
      rw [← sieve_construction_estimates.bijective_pairing_existence.polytope_eval_truncation_shift.trunc_half_plus_theta_eval]
      exact (hSup _ (sieve_construction_estimates.bijective_pairing_existence.polytope_eval_truncation_shift.midpoint_preserves_property_polytope_eval_truncation_shift (hK α) (sieve_construction_estimates.bijective_pairing_existence.polytope_eval_truncation_shift.trunc_preserves_property_polytope_eval_truncation_shift (hK α) θ))).1 (Q' α)
        (hQ' α).1 (hQ' α).2
    · simp only [approx_bound_fn]
      rw [← sieve_construction_estimates.bijective_pairing_existence.polytope_eval_truncation_shift.trunc_half_minus_theta_eval]
      exact (hSup _ (sieve_construction_estimates.bijective_pairing_existence.polytope_eval_truncation_shift.midpoint_preserves_property_polytope_eval_truncation_shift (hK α) (sieve_construction_estimates.bijective_pairing_existence.polytope_eval_truncation_shift.shift_preserves_property_polytope_eval_truncation_shift (hK α) θ))).1 (Q' α)
        (hQ' α).1 (hQ' α).2
  have hcell : ∀ α, ∃ ζ : structure_with_cell_distance_bound w sc (qx α) (fun m μ => approx_bound_fn h η K α m μ - θ), zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main ζ := by
    intro α
    rw [← shifted_kernel_eq_subtraction hKP h η α]
    have hq3 : (0 : ℝ) < q₃ α := Nat.cast_pos.2 (NeZero.pos _)
    have three_x_le_j : (q₃ α : ℝ) ≤ qx α :=
      calc (q₃ α : ℝ) ≤ q₃ α * sc.T ^ c := le_mul_of_one_le_right hq3.le (house_pow_le_pow_house c)
        _ ≤ q₁' α := hq3_2 α
        _ ≤ q₁' α * sc.T ^ 10 := le_mul_of_one_le_right (Nat.cast_nonneg _) (house_pow_le_pow_house 10)
        _ ≤ qx α := qx_lower_bound α
    have hxq : (qx α : ℝ) ≤ q α :=
      calc (qx α : ℝ) ≤ qx α * sc.T ^ 10 := le_mul_of_one_le_right (Nat.cast_nonneg _) (house_pow_le_pow_house 10)
        _ ≤ q α := q_pair α
    have l1 := Real.log_le_log hq3 three_x_le_j
    have choice_q_H_pi_bound := Real.log_le_log (hq3.trans_le three_x_le_j) hxq
    exact (hSup (P α) (hP α)).2 (qx α) ((coeff_complex_height_bound α).trans l1) (by linarith [tail_in_u α])
  have hA := zmod_equidistribution_main.truncation_preserves_approximation_zmod_equidistribution_main hT hσ hUT h_theta_le_bound_2 h_eventually_3 hp qx_pow_four_le_q tail_in_u u hex hcell h_valuation_iff
  obtain ⟨QL, h_intermediate_mod, lattice_eq⟩ := exists_intermediate_moduli t_plus_s1_ne hlo tail_in_u
  have h_hex_result := hex QL (fun i => (lattice_eq i).1) (fun i => ⟨(lattice_eq i).2.1, by linarith [(lattice_eq i).2.2]⟩)
  have hPe : ∀ i, approx_bound_fn h η P i = fun m μ => approx_bound_fn h η K i m μ - θ := fun i => shifted_kernel_eq_subtraction hKP h η i
  let h_approx_cond_6 : ∀ i, w.field_sieve_data sc (measurability_and_transfer i) (fun m μ => approx_bound_fn h η K i m μ - θ) := fun i => hPe i ▸ J i
  let J' : ∀ s, w.field_sieve_data sc (Sum.elim QL measurability_and_transfer s) (Sum.elim (fun α m μ => min (approx_bound_fn h η K α m μ) θ)
      (fun α m μ => approx_bound_fn h η K α m μ - θ) s) := fun s =>
    match s with
    | Sum.inl i => (h_hex_result i).2.1.some
    | Sum.inr i => h_approx_cond_6 i
  have h1 := hA (Sum.elim QL measurability_and_transfer)
    (fun s => match s with
      | Sum.inl i => (lattice_eq i).1
      | Sum.inr i => h_top_le_preimage i)
    (fun s => match s with
      | Sum.inl i => (lattice_eq i).2
      | Sum.inr i => j_var i) J'
  have hN : ∀ s (X : product_finite_type → ZMod (Sum.elim QL measurability_and_transfer s)), uniform_random_variable X → is_nonpositive_on_special_set ((J' s).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction.Y X) := by
    intro s X hX
    exact zero_norm_implies_special_property ((J' s).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction.mean X hX)
  have h2 := restriction_of_le_property (fun s => (J' s).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) hN h1
  have weighted_monomial_function : (fun i => (J' (Sum.inr i)).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) = fun i => (J i).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction :=
    funext fun i => cast_eq_of_eq (hPe i) (J i)
  rw [weighted_monomial_function] at h2
  refine le_monotone_in_delta h2 (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
  have im_lower_bound_relaxation : zmod_equidistribution_main.sieve_decay_level3 sc ≤ zmod_equidistribution_main.sieve_decay_power sc 4 := by
    unfold zmod_equidistribution_main.sieve_decay_level3 zmod_equidistribution_main.sieve_decay_power
    exact Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
  linarith

end spectral_character_approximation.main_sieve_estimate.sieve_convolution_identities
