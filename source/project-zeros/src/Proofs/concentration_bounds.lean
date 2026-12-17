module

public import Proofs.spectral_approximation_main
public import Proofs.elliptic_curve_uniform_bound
public import Proofs.diophantine_approx_bounds
public import Proofs.main_estimate_sqrt_t
import Proofs.step_function_norm_bounds
import Proofs.ball_truncation_lattice
import Proofs.step_function_integration
import Proofs.joint_measure_shifts

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.equidistribution_approximation_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field spectral_character_approximation.main_structure_spectral_character_approximation

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private theorem concentration_monotone {w : field_galois_approximation.main_construction_data_additive_combinatorics_sieve L} {ρ ρ' o o' : ℝ} {z : w.W.M.F} (h : approximable_within_error w.toExt ρ o z) (hρ : ρ ≤ ρ')
    (ho : o ≤ o') : approximable_within_error w.toExt ρ' o' z := by
  obtain ⟨z', hz', hd⟩ := h
  exact ⟨z', step_function_threshold_probabilistic_independence_bounds.mono hz' hρ, hd.trans ho⟩

private theorem concentration_sum {w : field_galois_approximation.main_construction_data_additive_combinatorics_sieve L} {σ : Type} (s : Finset σ) (u : σ → w.W.M.F) {ρ o : ℝ}
    (h : ∀ i ∈ s, approximable_within_error w.toExt ρ o (u i)) : approximable_within_error w.toExt (s.card * ρ) (s.card * o) (span_of_finset_pairwise s u) := by
  have key : ∀ l : List σ, (∀ i ∈ l, approximable_within_error w.toExt ρ o (u i)) →
      approximable_within_error w.toExt (l.length * ρ) (l.length * o) ((l.map u).foldr (· ⊞₂ ·) 0) := by
    intro l
    induction l with
    | nil =>
      intro _
      exact ⟨0, lattice_element_bounds_and_evaluations.zero_is_bounded_equidistribution_approximation (by simp), by simp⟩
    | cons x l ih =>
      intro hl
      have hx := hl x (by simp)
      have hr := ih fun i hi => hl i (by simp [hi])
      have e1 : ((x :: l).length : ℝ) * ρ = ρ + l.length * ρ := by rw [List.length_cons]; push_cast; ring
      have e2 : ((x :: l).length : ℝ) * o = o + l.length * o := by rw [List.length_cons]; push_cast; ring
      rw [List.map_cons, List.foldr_cons, e1, e2]
      exact sieve_data_structure_spectral_character_approximation.diophantine_approx_additive hx hr
  unfold span_of_finset_pairwise
  rw [← Finset.length_toList s]
  exact key _ fun i hi => h i (Finset.mem_toList.mp hi)

private theorem sum_zero_mean {w : field_galois_approximation.main_construction_data_additive_combinatorics_sieve L} {σ : Type} (s : Finset σ) (u : σ → w.W.M.F)
    (h : ∀ i ∈ s, (u i).step_mean = 0) : (span_of_finset_pairwise s u).step_mean = 0 := by
  have key : ∀ l : List σ, (∀ i ∈ l, (u i).step_mean = 0) → ((l.map u).foldr (· ⊞₂ ·) 0).step_mean = 0 := by
    intro l
    induction l with
    | nil => intro _; simpa using step_function_structure_entropy_decomposition_determinant.F_map_mean_zero
    | cons x l ih =>
      intro hl
      rw [List.map_cons, List.foldr_cons, step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, hl x (by simp), ih fun i hi => hl i (by simp [hi]),
        add_zero]
  unfold span_of_finset_pairwise
  exact key _ fun i hi => h i (Finset.mem_toList.mp hi)

private theorem norm_triangle_ineq_norm_group_action_properties {w : field_galois_approximation.main_construction_data_additive_combinatorics_sieve L} (x y : w.W.M.F) : norm_from_origin x ≤ norm_from_origin y + dist x y := by
  have h0 : ∀ z : w.W.M.F, norm_from_origin z = dist 0 z := fun z => by rw [← dist_op_right (0 : w.W.M.F) z, midpoint_zero_left]
  rw [h0 x, h0 y, dist_comm x y]
  exact dist_triangle _ _ _

theorem convex_combination_bound_diophantine_approximation_main_10 : ∀ κ : ℕ, ∃ c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c →
    ∀ {ν μ : Type} [Fintype ν] [DecidableEq ν] [Fintype μ] [DecidableEq μ] (m : ℕ) (a : ν → bounded_measurable_function L)
      (q : ν → ℕ) [∀ i, NeZero (q i)] (X : ∀ i, product_finite_type → vec_mod_q E.w.D (q i)) (Γ : μ → Type) [∀ j, Fintype (Γ j)]
      (Y : ∀ j, product_finite_type → Γ j) (s : ν → ℝ≥0) (t : μ → ℝ≥0), (Fintype.card ν : ℝ) ≤ E.Z ^ κ →
      (Fintype.card μ : ℝ) ≤ E.Z ^ κ → (∀ i, E.parameter_size_constraints_complexity_degree_bounds m (a i) (q i)) → (∀ i, uniform_random_variable (X i)) → (∀ j, uniform_random_variable (Y j)) →
      (∀ j, Real.log (Fintype.card (Γ j)) ≤ E.Z ^ κ) → (∀ i, s i ≤ 1) → (∀ j, t j ≤ 1) →
      E.stewart_theorem_identity ((span_of_finset_pairwise Finset.univ fun i => s i • E.ℛ.sieve_map_definition (a i) (q i) (X i)) ⊞₂
        span_of_finset_pairwise Finset.univ fun j => t j • kernel_quotient_path_construction E.w.W (Y j)) := by
  intro κ
  obtain ⟨c₀, hc₀⟩ := sqrt_scale_approximation (L := L)
  refine ⟨max c₀ (4 * κ + 4), ?_⟩
  intro E hE ν μ _ _ _ _ m a q _ X Γ _ Y s t hν hμ hF hX hY hΓ hs ht
  have h_disjoint_surj_4 : E.valid_encoding_structure_conditional_midpoint_protocol c₀ := hE.mono (le_max_left _ _)
  have hZT : E.Z ^ (max c₀ (4 * κ + 4)) ≤ E.sc.T := hE.2.1
  have jac_det_field : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.lower_bound_z
  have h_z_nonneg : (0 : ℝ) ≤ E.Z := zero_le_one.trans jac_det_field
  have analytic_approx : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.sc_T_lower_bound
  have valuation_subring_integral : (0 : ℝ) < E.sc.T := lt_of_lt_of_le one_pos analytic_approx
  have house_pow_le_pow_house : ∀ k : ℕ, k ≤ 4 * κ + 4 → E.Z ^ k ≤ E.sc.T := fun k hk =>
    (pow_le_pow_right₀ jac_det_field (hk.trans (le_max_right _ _))).trans hZT
  have cast_expansion_eq : (10 : ℝ) ^ 8 ≤ E.sc.T := by
    calc (10 : ℝ) ^ 8 = 100 ^ 4 := by norm_num
      _ ≤ E.Z ^ 4 := pow_le_pow_left₀ (by norm_num) E.lower_bound_z 4
      _ ≤ E.sc.T := house_pow_le_pow_house 4 (by omega)
  have h_le_self_pow_2 : 4 * E.Z ^ κ ≤ Real.sqrt E.sc.T := by
    have hsq : (4 * E.Z ^ κ) ^ 2 ≤ E.sc.T := by
      calc (4 * E.Z ^ κ) ^ 2 = 16 * E.Z ^ (2 * κ) := by ring
        _ ≤ E.Z * E.Z ^ (2 * κ) := mul_le_mul_of_nonneg_right (by linarith [E.lower_bound_z]) (by positivity)
        _ = E.Z ^ (2 * κ + 1) := by ring
        _ ≤ E.sc.T := house_pow_le_pow_house _ (by omega)
    calc 4 * E.Z ^ κ = Real.sqrt ((4 * E.Z ^ κ) ^ 2) := (Real.sqrt_sq (by positivity)).symm
      _ ≤ Real.sqrt E.sc.T := Real.sqrt_le_sqrt hsq
  have h_quadratic_eq : E.Z ^ κ ≤ E.sc.T ^ (1 / 4 : ℝ) := by
    have h_matroid_closure_2 : 0 ≤ E.sc.T ^ (1 / 4 : ℝ) := Real.rpow_nonneg valuation_subring_integral.le _
    have h4 : (E.sc.T ^ (1 / 4 : ℝ)) ^ (4 : ℕ) = E.sc.T := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul valuation_subring_integral.le]
      norm_num
    rw [← pow_le_pow_iff_left₀ (pow_nonneg h_z_nonneg κ) h_matroid_closure_2 (by norm_num : (4 : ℕ) ≠ 0), h4, ← pow_mul]
    exact house_pow_le_pow_house _ (by omega)
  have hs1 : (1 : ℝ) ≤ Real.sqrt E.sc.T := by simpa using Real.sqrt_le_sqrt analytic_approx
  have h_sum_bound_24 : Real.sqrt E.sc.T * Real.sqrt E.sc.T = E.sc.T := Real.mul_self_sqrt valuation_subring_integral.le
  have hN : (Fintype.card ν : ℝ) + Fintype.card μ ≤ Real.sqrt E.sc.T / 2 := by linarith
  have hrd : ∀ i ∈ (Finset.univ : Finset ν),
      approximable_within_error E.w.toExt (Real.sqrt E.sc.T) (E.sc.T ^ 3)⁻¹ (s i • E.ℛ.sieve_map_definition (a i) (q i) (X i)) :=
    fun i _ => sieve_data_structure_spectral_character_approximation.diophantine_approx_scalar_mult (hs i) (hc₀ E h_disjoint_surj_4 m (q i) (a i) (X i) (hF i) (hX i))
  have existence_special_eigenvector : ∀ j ∈ (Finset.univ : Finset μ),
      approximable_within_error E.w.toExt (Real.sqrt E.sc.T) (E.sc.T ^ 3)⁻¹ (t j • kernel_quotient_path_construction E.w.W (Y j)) := by
    intro j _
    refine sieve_data_structure_spectral_character_approximation.diophantine_approx_scalar_mult (ht j) (main_estimate_at_sqrt_T.main_estimate_at_sqrt_T_2 E.w (hY j).1 cast_expansion_eq ?_)
    rw [(hY j).H]
    exact (hΓ j).trans h_quadratic_eq
  have h_witness_6 := sieve_data_structure_spectral_character_approximation.diophantine_approx_additive (concentration_sum _ _ hrd) (concentration_sum _ _ existence_special_eigenvector)
  rw [Finset.card_univ, Finset.card_univ] at h_witness_6
  have hρ : (Fintype.card ν : ℝ) * Real.sqrt E.sc.T + Fintype.card μ * Real.sqrt E.sc.T ≤ E.sc.T / 2 := by
    have := mul_le_mul_of_nonneg_right hN (Real.sqrt_nonneg E.sc.T)
    nlinarith
  have ho : (Fintype.card ν : ℝ) * (E.sc.T ^ 3)⁻¹ + Fintype.card μ * (E.sc.T ^ 3)⁻¹ ≤ (E.sc.T ^ 2)⁻¹ := by
    have h_meet_step : (Fintype.card ν : ℝ) + Fintype.card μ ≤ E.sc.T := by nlinarith
    calc (Fintype.card ν : ℝ) * (E.sc.T ^ 3)⁻¹ + Fintype.card μ * (E.sc.T ^ 3)⁻¹
        = ((Fintype.card ν : ℝ) + Fintype.card μ) * (E.sc.T ^ 3)⁻¹ := by ring
      _ ≤ E.sc.T * (E.sc.T ^ 3)⁻¹ := mul_le_mul_of_nonneg_right h_meet_step (by positivity)
      _ = (E.sc.T ^ 2)⁻¹ := by field_simp
  have hB : (E.sc.T ^ 2)⁻¹ ≤ E.sc.T / 2 := (inv_le_one_of_one_le₀ (one_le_pow₀ analytic_approx)).trans (by linarith)
  unfold main_structure_spectral_character_approximation.stewart_theorem_identity choice_admissibility
  refine ⟨⟨?_, ?_⟩, concentration_monotone h_witness_6 (hρ.trans (by linarith)) ho⟩
  ·
    have hm1 : ∀ i ∈ (Finset.univ : Finset ν), (s i • E.ℛ.sieve_map_definition (a i) (q i) (X i)).step_mean = 0 := by
      intro i _
      have hmem : (E.ℛ.sieve_map_definition (a i) (q i) (X i), E.ℛ.sieve_map_definition (a i) (q i) (X i)) ∈ pair_set_spectral_character_approximation E.ℛ E.g :=
        ⟨m, q i, inferInstance, a i, a i, X i, (hF i).1, (hF i).2.1, (hF i).2.2.2.1, (hF i).2.2.2.1,
          (hF i).2.2.2.2, hX i, rfl⟩
      have h0 : (E.ℛ.sieve_map_definition (a i) (q i) (X i)).step_mean = 0 := (E.indep.size _ _ hmem).1.1
      rw [step_function_structure_entropy_decomposition_determinant.scalar_mul_mean_homogeneous, h0, mul_zero]
    have exponential_inverse_for_level_two : ∀ j ∈ (Finset.univ : Finset μ), (t j • kernel_quotient_path_construction E.w.W (Y j)).step_mean = 0 := by
      intro j _
      have h0 : (kernel_quotient_path_construction E.w.W (Y j)).step_mean = 0 := (E.w.W.F_d_vanishes (kernel_quotient_valid (hY j).1)).1
      rw [step_function_structure_entropy_decomposition_determinant.scalar_mul_mean_homogeneous, h0, mul_zero]
    rw [step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, sum_zero_mean _ _ hm1, sum_zero_mean _ _ exponential_inverse_for_level_two, add_zero]
  ·
    obtain ⟨z', hz', hd⟩ := h_witness_6
    have top_val_eq : entropy_decomposition_determinant.top_val (E.w.W.M.Sub Unit) = 1 := by rw [finite_strict_complete_distance.val_eq_M_val]; exact E.w.W.mass
    have h_gen_generic := lattice_element_bounds_and_evaluations.bound_implies_norm_leq top_val_eq (by positivity) hz'
    refine (norm_triangle_ineq_norm_group_action_properties _ z').trans ?_
    linarith

end spectral_character_approximation.equidistribution_approximation_bounds

end
