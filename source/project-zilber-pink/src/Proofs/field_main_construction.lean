module
public import Proofs.gauss_sum_cone_definitions
public import Proofs.equivalence_independence_exchange
public import Proofs.energy_decomposition_bound
public import Proofs.event_probability_bounds
public import Proofs.row_op_cone_bound

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open scoped NNReal
namespace additive_combinatorics_sieve.Field
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space matrix_step_filtration_foundations additive_combinatorics_sieve.Cone

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : entropy_decomposition_determinant.module_map_teichmuller.zeta_measure_structure D)
  {n : ℕ} {T poly_bounded_at : ℝ} {I : Type} [Fintype I] [DecidableEq I] (b : I → ℕ → ℝ → ℝ≥0) (N : Finset (OnePoint (ZMod p)))
  {i j : I}

set_option maxHeartbeats 800000 in
open Classical in
theorem field_main_construction_theorem (hW : prime_interval_and_condition_prop) (hT : 1 ≤ T) (hn : n * Real.log p ≤ T) (hij : i ≠ j)
    (hcard : (Fintype.card I : ℝ) ≤ T)
    (hb : ∀ α, decreasing_truncated_sequence_prop n (b α)) (b_le_approximation : ∀ α m μ, (b α m μ : ℝ) ≤ poly_bounded_at)
    (hsupp : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < p)
    (hint : ∀ m μ, b j m μ ≤ b i m μ ∧ b i (m + 1) μ ≤ b j m μ)
    (infty_not_in_good_set : OnePoint.infty ∉ N) (hk : 3 ≤ N.card)
    (sieve_nonzero_cond : ∀ m μ, (b i m μ : ℝ) - b j m μ ≠ 0 →
      μ ≤ poly_bounded_at ∧ 2 * μ / N.card ≤ (b i m μ : ℝ) - b j m μ ∧ (b i m μ : ℝ) - b j m μ ≤ μ)
    {τ : ℝ} (hτ : 0 ≤ τ) (h_scaling_factor : 8 * Fintype.card I * τ ≤ 1 / 2)
    (E : I → saturation_set → ZMod (p ^ n)) (hE : proper_analytic_action_data fun ω α => E α ω) (s : Option ℤ) (hs : one_point_zmod_conversion p s ∉ N)
    {Θ : Type} [Fintype Θ] (Z : saturation_set → Θ) (one_point_weighted_sum_probabilistic_independence_bounds : proper_analytic_action_data Z) (hΘ : (Fintype.card Θ : ℝ) ≤ Real.exp (2 * T))
    (A : Finset I) (h_compat : i ∉ A) (h_is_integral_5 : j ∉ A) (infinite_place_coefficient_data : Θ → ZMod (p ^ n)) (κ : I → Θ → ZMod (p ^ n))
    (hL : probability_x (fun ω => linear_combination_mod_pn E i j s ω ≠ infinite_place_coefficient_data (Z ω)) ≤ τ)
    (hA : ∀ α ∈ A, probability_x (fun ω => E α ω ≠ κ α (Z ω)) ≤ τ) (t : ℝ≥0) (ht : (t : ℝ) ≤ poly_bounded_at) :
    ∃ (E'' : I → saturation_set → ZMod (p ^ n)) (L L' : saturation_set → ZMod (p ^ n)) (Δ : Type) (Z' : saturation_set → Δ),
      (proper_analytic_action_data fun ω α => E'' α ω) ∧ cone_relation (E'' i) (E'' j) (one_point_zmod_conversion p s) L L' ∧ Indep L Z' ∧
      (∀ α ∈ A, ∃ (Δ' : Type) (h_indep_product : saturation_set → Δ'), Indep (E'' α) h_indep_product ∧ measurable_wrt (pair_height_add L Z') (pair_height_add (E'' α) h_indep_product) ∧
        measurable_wrt (pair_height_add (E'' α) h_indep_product) (pair_height_add L Z')) ∧
      p_adic_norm_formula (Cone.cone_element_from_finset N (one_point_elim_weight (cone_construction_additive_combinatorics_sieve S n b E i j))) ^ 2 ≤
        p_adic_norm_formula (Cone.cone_element_from_finset N (one_point_elim_weight (cone_construction_additive_combinatorics_sieve S n b E'' i j))) ^ 2 +
          10 ^ 3 * poly_bounded_at ^ 2 * T ^ 4 * (1 + N.card ^ 2 * mutual_info_fano_fintype (8 * Fintype.card I * τ) (3 * T ^ 2)) ∧
      p_adic_norm_formula (Cone.cone_element_from_finset (insert (one_point_zmod_conversion p s) N) (Function.update (one_point_elim_weight (cone_construction_additive_combinatorics_sieve S n b E'' i j))
                          (one_point_zmod_conversion p s) (t • gamma_condition W (pair_height_add L Z')))) ^ 2 -
                          10 ^ 3 * poly_bounded_at ^ 2 * T ^ 4 * (1 + N.card ^ 2 * mutual_info_fano_fintype (8 * Fintype.card I * τ) (3 * T ^ 2)) ≤
        p_adic_norm_formula (Cone.cone_element_from_finset (insert (one_point_zmod_conversion p s) N) (Function.update (one_point_elim_weight (cone_construction_additive_combinatorics_sieve S n b E i j))
          (one_point_zmod_conversion p s) (t • gamma_condition W Z))) ^ 2 := by
  classical
  have valuation_subring_integral : 0 ≤ T := by linarith
  have h_approx_nonneg : 0 ≤ poly_bounded_at := le_trans t.2 ht
  obtain ⟨c, hc⟩ : ∃ c : ZMod (p ^ n), c = s.elim 0 fun s => (s : ZMod (p ^ n)) := ⟨_, rfl⟩
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : I, ℓ = s.elim j fun _ => i := ⟨_, rfl⟩
  obtain ⟨mirror_pair_fn, h_mem_prime_factors⟩ : ∃ mirror_pair_fn : I, mirror_pair_fn = s.elim i fun _ => j := ⟨_, rfl⟩
  have h_reindex_val_eq := row_op_cone_bound.row_op_option_swap hij E s
  have hfr := fun G : I → saturation_set → ZMod (p ^ n) => row_op_cone_bound.elim_swap_relation (p := p) hij G s
  have hcs := row_op_cone_bound.option_swap_range (i := i) (j := j) s
  have kernel_nonzero := row_op_cone_bound.elim_swap_ne hij s
  rw [← hc, ← hℓ] at h_reindex_val_eq
  rw [← hc] at hfr
  rw [← hℓ, ← h_mem_prime_factors] at hcs kernel_nonzero
  simp only [← hℓ, ← h_mem_prime_factors] at hfr
  set F : I → saturation_set → ZMod (p ^ n) := update_add_multiple_additive_combinatorics_sieve E i j c with hF
  have h_im_pos_2 : proper_analytic_action_data fun ω α => F α ω := shifted_family_is_smooth hij hE c
  have h_ell_le_bound : ℓ ∉ A := by rcases hcs.1 with h | h <;> rw [h] <;> assumption
  have h_not_mem_2 : mirror_pair_fn ∉ A := by rcases hcs.2 with h | h <;> rw [h] <;> assumption
  have h_analytic_5 : ∀ α ∈ A, F α = E α := fun α hα => by
    rw [hF]; funext ω; simp [update_add_multiple_additive_combinatorics_sieve, Function.update_of_ne (fun h : α = i => h_compat (h ▸ hα))]
  set B : Finset I := insert ℓ A with hB
  have h_l_mem_b : ℓ ∈ B := Finset.mem_insert_self _ _
  have h_not_mem_b : mirror_pair_fn ∉ B := by
    rw [hB, Finset.mem_insert, not_or]; exact ⟨kernel_nonzero, h_not_mem_2⟩
  have hBc : B.card = A.card + 1 := Finset.card_insert_of_notMem h_ell_le_bound
  have h_chart_def : A.card < Fintype.card I := by
    rw [← Finset.card_univ]
    exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨Finset.subset_univ _, fun h => h_compat (h ▸ Finset.mem_univ i)⟩)
  have h_indep_pi : ((A.card : ℝ) + 1) ≤ Fintype.card I := by exact_mod_cast h_chart_def
  set x : ℝ := ((A.card : ℝ) + 1) * τ with hx
  have hx0 : 0 ≤ x := by positivity
  set E' : saturation_set → ({β // β ∈ B} → ZMod (p ^ n)) := fun ω β => F β.1 ω with h_k_exists_3
  set eigendecomposition_data : saturation_set → ({β // β ∉ B} → ZMod (p ^ n)) := fun ω β => F β.1 ω with hRs
  have hP : proper_analytic_action_data (pair_height_add E' eigendecomposition_data) :=
    independent_family_measure.equiv_preserves_valid_config h_im_pos_2 (Equiv.piEquivPiSubtypeProd (· ∈ B) fun _ => ZMod (p ^ n))
  obtain ⟨proper_analytic_data_6, h_prob_indep_bound_3, h_prob_indep_9⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 hP
  set κ' : Θ → ({β // β ∈ B} → ZMod (p ^ n)) := fun z β => if β.1 = ℓ then infinite_place_coefficient_data z else κ β.1 z with hκ'
  have hτ' : probability_x (fun ω => E' ω ≠ κ' (Z ω)) ≤ x := by
    have himp : ∀ ω, ¬(F ℓ ω ≠ infinite_place_coefficient_data (Z ω)) → ¬(∃ α ∈ A, E α ω ≠ κ α (Z ω)) → ¬(E' ω ≠ κ' (Z ω)) := by
      intro ω h1 h2 h3
      apply h3
      push_neg at h1 h2
      funext β
      by_cases hβ : β.1 = ℓ
      · simp only [h_k_exists_3, hκ', if_pos hβ, hβ, h1]
      · have beta_le_a : β.1 ∈ A := (Finset.mem_insert.1 β.2).resolve_left hβ
        simp only [h_k_exists_3, hκ', if_neg hβ, h_analytic_5 _ beta_le_a, h2 _ beta_le_a]
    refine (modular_update_probability.measure_subadditivity_union himp).trans ?_
    · have h2 := row_op_cone_bound.outer_measure_subadditivity_2 A fun α ω => E α ω ≠ κ α (Z ω)
      have h3 : ∑ α ∈ A, probability_x (fun ω => E α ω ≠ κ α (Z ω)) ≤ A.card * τ := by
        simpa using Finset.sum_le_sum hA
      rw [h_reindex_val_eq]
      rw [hx]; linarith
  have h_loc_shifted_2 : Loc (pair_height_add (fun ω α => E α ω) Z) := Loc.pair_height_add hE.1 one_point_weighted_sum_probabilistic_independence_bounds.1
  obtain ⟨R, h_galois_scaling, h_ev_eq_2⟩ := integer_module_rank_bound ({β // β ∈ B} → ZMod (p ^ n)) h_loc_shifted_2
  have nonvanishing_jac : Indep Z R := Indep.mono h_ev_eq_2.symm (independent_family_measure.Z_satisfies_property_with_shift _ _) (independent_family_measure.Z_independent_of_itself R)
  obtain ⟨U, Z'', card_u_le_card_z, hf1, hf2, hpU⟩ := approximation_with_independence_additive_combinatorics_sieve_3 one_point_weighted_sum_probabilistic_independence_bounds h_galois_scaling nonvanishing_jac κ' proper_analytic_data_6 hτ'
  obtain ⟨map_cast_mul, h_indep_pair_iff, indep_pair_result⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 card_u_le_card_z
  have h_bound_91 : probability_x (fun ω => U ω ≠ E' ω) ≤ 2 * x := by
    have himp : ∀ ω, ¬(U ω ≠ κ' (Z ω)) → ¬(E' ω ≠ κ' (Z ω)) → ¬(U ω ≠ E' ω) := by
      intro ω h1 h2 h3
      apply h3
      push_neg at h1 h2; rw [h1, h2]
    exact (modular_update_probability.measure_subadditivity_union himp).trans (by linarith)
  obtain ⟨h_decomp_result_2, h_second_component_9, h_aux_12, h_obtain_result_4⟩ :=
    modular_update_probability.independent_swap_inequality (L := U) (L' := E') (V := eigendecomposition_data) (E := eigendecomposition_data) map_cast_mul.1 h_prob_indep_bound_3.1 h_prob_indep_bound_3 h_prob_indep_9.symm
  rw [independent_family_measure.probability_of_false_event (A := fun ω => eigendecomposition_data ω ≠ eigendecomposition_data ω) fun ω h => h rfl, zero_add] at h_obtain_result_4
  set G : I → saturation_set → ZMod (p ^ n) := fun α ω => if h : α ∈ B then U ω ⟨α, h⟩ else h_decomp_result_2 ω ⟨α, h⟩ with hG
  have h_unipotent_radical_subgroup : proper_analytic_action_data fun ω α => G α ω :=
    independent_family_measure.equiv_preserves_valid_config (indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨map_cast_mul, h_second_component_9, h_aux_12.symm⟩)
      (Equiv.piEquivPiSubtypeProd (· ∈ B) fun _ => ZMod (p ^ n)).symm
  have h_option_equiv_eq : probability_x (fun ω => ∃ α, G α ω ≠ F α ω) ≤ 6 * x := by
    have himp : ∀ ω, ¬(U ω ≠ E' ω) → ¬(h_decomp_result_2 ω ≠ eigendecomposition_data ω) → ¬(∃ α, G α ω ≠ F α ω) := by
      intro ω h1 h2 h3
      push_neg at h1 h2
      obtain ⟨α, hα⟩ := h3
      apply hα
      by_cases h : α ∈ B
      · simp only [hG, dif_pos h, h1, h_k_exists_3]
      · simp only [hG, dif_neg h, h2, hRs]
    exact (modular_update_probability.measure_subadditivity_union himp).trans (by linarith)
  set E'' : I → saturation_set → ZMod (p ^ n) := update_add_multiple_additive_combinatorics_sieve G i j (-c) with h_inclusion_matrix
  have proper_analytic_action_8 : proper_analytic_action_data fun ω α => E'' α ω := shifted_family_is_smooth hij h_unipotent_radical_subgroup (-c)
  have existence_special_eigenvector : ∀ ω, (∀ α, G α ω = F α ω) → ∀ α, E'' α ω = E α ω := by
    intro ω h α
    rw [h_inclusion_matrix, row_op_cone_bound.row_op_congruence h i j (-c) α, hF, row_op_cone_bound.row_op_involution E hij c α ω]
  have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation : ∀ (s' : ZMod (p ^ n)) α, probability_x (fun ω => update_add_multiple_additive_combinatorics_sieve E i j s' α ω ≠ update_add_multiple_additive_combinatorics_sieve E'' i j s' α ω) ≤
      8 * Fintype.card I * τ := by
    intro s' α
    refine (modular_update_probability.density_monotone_equidistribution_zeta_properties_3 fun ω h => ?_).trans (h_option_equiv_eq.trans ?_)
    · by_contra hc'
      push_neg at hc'
      exact h (row_op_cone_bound.row_op_congruence (fun β => (existence_special_eigenvector ω hc' β).symm) i j s' α)
    · rw [hx]; nlinarith
  have h_psi_prop_3 : ∀ (s' : ZMod (p ^ n)) α, probability_x (fun ω => update_add_multiple_additive_combinatorics_sieve E'' i j s' α ω ≠ update_add_multiple_additive_combinatorics_sieve E i j s' α ω) ≤
      8 * Fintype.card I * τ := fun s' α => by simpa [ne_comm] using nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation s' α
  have h_extra_10 : ∀ β (h : β ∈ B), G β = fun ω => U ω ⟨β, h⟩ := fun β h => by
    funext ω; simp only [hG, dif_pos h]
  have h_eppa_eq : ∀ α (hα : α ∈ A), E'' α = fun ω => U ω ⟨α, Finset.mem_insert_of_mem hα⟩ := fun α hα => by
    rw [← h_extra_10 α, h_inclusion_matrix]; funext ω
    simp [update_add_multiple_additive_combinatorics_sieve, Function.update_of_ne (fun h : α = i => h_compat (h ▸ hα))]
  set Z' := cone_defect_entropy_bounds.zero_out_component U Z'' ⟨ℓ, h_l_mem_b⟩ with hZ'
  have h_nonneg_m_l := cone_defect_entropy_bounds.zeroed_family_equivalent_to_original U Z'' (⟨ℓ, h_l_mem_b⟩ : {β // β ∈ B})
  refine ⟨E'', G ℓ, G mirror_pair_fn, _, Z', proper_analytic_action_8, hfr G, ?_, fun α hα => ?_, ?_, ?_⟩
  · rw [h_extra_10 ℓ h_l_mem_b]; exact cone_defect_entropy_bounds.indep_after_zeroing_component card_u_le_card_z _
  · have house_bound := cone_defect_entropy_bounds.zeroed_family_equivalent_to_original U Z'' (⟨α, Finset.mem_insert_of_mem hα⟩ : {β // β ∈ B})
    refine ⟨_, cone_defect_entropy_bounds.zero_out_component U Z'' ⟨α, Finset.mem_insert_of_mem hα⟩, ?_, ?_, ?_⟩
    · rw [h_eppa_eq α hα]; exact cone_defect_entropy_bounds.indep_after_zeroing_component card_u_le_card_z _
    · rw [h_extra_10 ℓ h_l_mem_b, h_eppa_eq α hα]; exact cone_defect_entropy_bounds.measurable_transitivity h_nonneg_m_l.1 house_bound.2
    · rw [h_extra_10 ℓ h_l_mem_b, h_eppa_eq α hα]; exact cone_defect_entropy_bounds.measurable_transitivity house_bound.1 h_nonneg_m_l.2
  ·
    have h1 := row_op_cone_bound.cone_bound_approximation S b hij hT hn hcard hb b_le_approximation h_approx_nonneg hτ h_scaling_factor E E'' hE proper_analytic_action_8 nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation N OnePoint.infty 0
      (by rw [show p_adic_norm_formula (0 : W.M.F) = 0 from dist_self _]; positivity)
    have e1 : ∀ E₀ : I → saturation_set → ZMod (p ^ n),
        Function.update (one_point_elim_weight (cone_construction_additive_combinatorics_sieve S n b E₀ i j)) OnePoint.infty 0 = one_point_elim_weight (cone_construction_additive_combinatorics_sieve S n b E₀ i j) :=
      fun _ => Function.update_eq_self_iff.2 rfl
    rw [e1, e1] at h1
    set φ := mutual_info_fano_fintype (8 * Fintype.card I * τ) (3 * T ^ 2) with phi_def
    have hφ : 0 ≤ φ := Real.sqrt_nonneg _
    have hB : 0 ≤ poly_bounded_at ^ 2 := sq_nonneg _
    have iterated_tower_bounds_3 : T ^ 2 ≤ T ^ 4 := pow_le_pow_right₀ hT (by norm_num)
    have s1 : poly_bounded_at ^ 2 * T ^ 2 * φ ≤ poly_bounded_at ^ 2 * T ^ 4 * φ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left iterated_tower_bounds_3 hB) hφ
    have cancellation_mod_three : (N.card : ℝ) ^ 2 * (poly_bounded_at ^ 2 * T ^ 2 * φ) ≤ (N.card : ℝ) ^ 2 * (poly_bounded_at ^ 2 * T ^ 4 * φ) :=
      mul_le_mul_of_nonneg_left s1 (sq_nonneg _)
    have hX : 0 ≤ (N.card : ℝ) ^ 2 * (poly_bounded_at ^ 2 * T ^ 4 * φ) :=
      mul_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg hB (pow_nonneg valuation_subring_integral 4)) hφ)
    have hY : 0 ≤ poly_bounded_at ^ 2 * T ^ 4 := by positivity
    have e2 : 16 * (N.card : ℝ) ^ 2 * poly_bounded_at ^ 2 * T ^ 2 * φ = 16 * ((N.card : ℝ) ^ 2 * (poly_bounded_at ^ 2 * T ^ 2 * φ)) := by
      ring
    have g_inverse_lipschitz : 10 ^ 3 * poly_bounded_at ^ 2 * T ^ 4 * (1 + N.card ^ 2 * φ) =
        10 ^ 3 * (poly_bounded_at ^ 2 * T ^ 4) + 10 ^ 3 * ((N.card : ℝ) ^ 2 * (poly_bounded_at ^ 2 * T ^ 4 * φ)) := by ring
    rw [e2] at h1
    rw [g_inverse_lipschitz]
    linarith
  ·
    have card_b_le_g : (Fintype.card {β // β ∈ B} : ℝ) ≤ T := by
      rw [Fintype.card_coe, hBc]; push_cast; linarith
    have quadratic_form_real_part_nonnegativity : 0 ≤ (n : ℝ) * Real.log p := by
      have : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
      exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg this)
    have h_log_nonneg_28 : Real.log (Fintype.card ({β // β ∈ B} → ZMod (p ^ n))) ≤ T ^ 2 := by
      rw [Fintype.card_fun, ZMod.card, Nat.cast_pow, Nat.cast_pow, Real.log_pow, Real.log_pow]
      have : (Fintype.card {β // β ∈ B} : ℝ) * (n * Real.log p) ≤ T * T :=
        mul_le_mul card_b_le_g hn quadratic_form_real_part_nonnegativity valuation_subring_integral
      nlinarith
    have h_sigma_13 : H R ≤ T ^ 2 := (entropy_upper_bound_log_card h_galois_scaling.1).trans h_log_nonneg_28
    have h_height_bound_34 : H (pair_height_add Z R) ≤ 3 * T ^ 2 := by
      have h1 := entropy_upper_bound_log_card (Loc.pair_height_add one_point_weighted_sum_probabilistic_independence_bounds.1 h_galois_scaling.1)
      have : Nonempty Θ := ⟨Z (Classical.arbitrary saturation_set)⟩
      have hpos : (0 : ℝ) < Fintype.card Θ := by exact_mod_cast Fintype.card_pos
      have h_diag_im_lower_bound : (0 : ℝ) < Fintype.card ({β // β ∈ B} → ZMod (p ^ n)) := by exact_mod_cast Fintype.card_pos
      rw [Fintype.card_prod, Nat.cast_mul, Real.log_mul hpos.ne' h_diag_im_lower_bound.ne'] at h1
      have h2 : Real.log (Fintype.card Θ) ≤ 2 * T := by
        calc Real.log (Fintype.card Θ) ≤ Real.log (Real.exp (2 * T)) := Real.log_le_log hpos hΘ
          _ = 2 * T := Real.log_exp _
      nlinarith
    have hu : p_adic_norm_formula (t • gamma_condition W (pair_height_add Z R)) ≤ 2 * poly_bounded_at * T := by
      rw [norm_smul_nnreal]
      have hF : p_adic_norm_formula (gamma_condition W (pair_height_add Z R)) ≤ 2 * T := by
        have h1 := norm_sq_W_eq_H (W := W) (Loc.pair_height_add one_point_weighted_sum_probabilistic_independence_bounds.1 h_galois_scaling.1)
        have h0 : 0 ≤ p_adic_norm_formula (gamma_condition W (pair_height_add Z R)) := dist_nonneg
        nlinarith
      have h0 : 0 ≤ p_adic_norm_formula (gamma_condition W (pair_height_add Z R)) := dist_nonneg
      have height_of_finite_family_nonneg : (0 : ℝ) ≤ t := t.2
      nlinarith
    have hfix : ∀ v ∈ N, stabilizer_of_coloring (pair_height_add (fun ω α => E α ω) Z) (one_point_elim_weight (cone_construction_additive_combinatorics_sieve S n b E i j) v) := by
      intro v boolean_component_weight
      induction v using OnePoint.rec with
      | infty => exact absurd boolean_component_weight infty_not_in_good_set
      | coe v0 =>
        show stabilizer_of_coloring _ (cone_construction_additive_combinatorics_sieve S n b E i j (v0.val : ℤ))
        have hu := shifted_family_is_smooth hij hE (((v0.val : ℤ) : ZMod (p ^ n)))
        refine cone_defect_entropy_bounds.equivalence_preserves_dependence ?_ (Cone.transform_output_property S hb hu)
        intro ω ω' h
        have h1 := congrArg Prod.fst h
        funext α
        exact row_op_cone_bound.row_op_congruence (fun β => congrFun h1 β) i j _ α
    have h3 := cone_defect_entropy_bounds.cone_norm_parallelotope_law hs (one_point_elim_weight (cone_construction_additive_combinatorics_sieve S n b E i j)) one_point_weighted_sum_probabilistic_independence_bounds.1 h_galois_scaling h_ev_eq_2.symm nonvanishing_jac hfix
      (independent_family_measure.Z_satisfies_property_with_shift _ _) t
    have h_kernel_bound_4 : gamma_condition W (pair_height_add (G ℓ) Z') = gamma_condition W (pair_height_add Z R) := by
      rw [h_extra_10 ℓ h_l_mem_b]
      exact W_eq_of_mutual_equiv (cone_defect_entropy_bounds.measurable_transitivity h_nonneg_m_l.1 hf1) (cone_defect_entropy_bounds.measurable_transitivity hf2 h_nonneg_m_l.2)
    rw [h_kernel_bound_4]
    have h2 := row_op_cone_bound.cone_bound_approximation S b hij hT hn hcard hb b_le_approximation h_approx_nonneg hτ h_scaling_factor E'' E proper_analytic_action_8 hE h_psi_prop_3 (insert (one_point_zmod_conversion p s) N)
      (one_point_zmod_conversion p s) _ hu
    rw [Finset.card_insert_of_notMem hs] at h2
    set φ := mutual_info_fano_fintype (8 * Fintype.card I * τ) (3 * T ^ 2) with phi_def
    have hφ : 0 ≤ φ := Real.sqrt_nonneg _
    have h4 : (t : ℝ) ^ 2 * H R ≤ poly_bounded_at ^ 2 * T ^ 2 := by
      have height_of_finite_family_nonneg : (0 : ℝ) ≤ t := t.2
      have : (t : ℝ) ^ 2 ≤ poly_bounded_at ^ 2 := pow_le_pow_left₀ height_of_finite_family_nonneg ht 2
      calc (t : ℝ) ^ 2 * H R ≤ t ^ 2 * T ^ 2 := mul_le_mul_of_nonneg_left h_sigma_13 (sq_nonneg _)
        _ ≤ poly_bounded_at ^ 2 * T ^ 2 := mul_le_mul_of_nonneg_right this (sq_nonneg _)
    have transition_matrix_existence : (3 : ℝ) ≤ N.card := by exact_mod_cast hk
    have iterated_tower_bounds_3 : T ^ 2 ≤ T ^ 4 := pow_le_pow_right₀ hT (by norm_num)
    have h5 : 16 * ((N.card : ℝ) + 1) ^ 2 * poly_bounded_at ^ 2 * T ^ 2 * φ + poly_bounded_at ^ 2 * T ^ 2 ≤
        10 ^ 3 * poly_bounded_at ^ 2 * T ^ 4 * (1 + N.card ^ 2 * φ) := by
      have hB : 0 ≤ poly_bounded_at ^ 2 := sq_nonneg _
      have degree_le_x : ((N.card : ℝ) + 1) ^ 2 ≤ 2 * N.card ^ 2 := by
        have h0 := mul_nonneg (sub_nonneg.2 transition_matrix_existence) (by linarith : (0 : ℝ) ≤ N.card + 1)
        have bounded_height_and_index_main_implication : 2 * (N.card : ℝ) ^ 2 - ((N.card : ℝ) + 1) ^ 2 = ((N.card : ℝ) - 3) * ((N.card : ℝ) + 1) + 2 := by
          ring
        linarith
      have hA' : 0 ≤ poly_bounded_at ^ 2 * T ^ 2 * φ := mul_nonneg (mul_nonneg hB (sq_nonneg _)) hφ
      have s0 : poly_bounded_at ^ 2 * T ^ 2 ≤ poly_bounded_at ^ 2 * T ^ 4 := mul_le_mul_of_nonneg_left iterated_tower_bounds_3 hB
      have s1 : poly_bounded_at ^ 2 * T ^ 2 * φ ≤ poly_bounded_at ^ 2 * T ^ 4 * φ := mul_le_mul_of_nonneg_right s0 hφ
      have s2 : ((N.card : ℝ) + 1) ^ 2 * (poly_bounded_at ^ 2 * T ^ 2 * φ) ≤ 2 * N.card ^ 2 * (poly_bounded_at ^ 2 * T ^ 2 * φ) :=
        mul_le_mul_of_nonneg_right degree_le_x hA'
      have cancellation_mod_three : (N.card : ℝ) ^ 2 * (poly_bounded_at ^ 2 * T ^ 2 * φ) ≤ (N.card : ℝ) ^ 2 * (poly_bounded_at ^ 2 * T ^ 4 * φ) :=
        mul_le_mul_of_nonneg_left s1 (sq_nonneg _)
      have hX : 0 ≤ (N.card : ℝ) ^ 2 * (poly_bounded_at ^ 2 * T ^ 4 * φ) :=
        mul_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg hB (pow_nonneg valuation_subring_integral 4)) hφ)
      have e2 : 16 * ((N.card : ℝ) + 1) ^ 2 * poly_bounded_at ^ 2 * T ^ 2 * φ + poly_bounded_at ^ 2 * T ^ 2 =
          16 * (((N.card : ℝ) + 1) ^ 2 * (poly_bounded_at ^ 2 * T ^ 2 * φ)) + poly_bounded_at ^ 2 * T ^ 2 := by ring
      have g_inverse_lipschitz : 10 ^ 3 * poly_bounded_at ^ 2 * T ^ 4 * (1 + N.card ^ 2 * φ) =
          10 ^ 3 * (poly_bounded_at ^ 2 * T ^ 4) + 10 ^ 3 * ((N.card : ℝ) ^ 2 * (poly_bounded_at ^ 2 * T ^ 4 * φ)) := by ring
      have eventually_property_c_at_top : 2 * (N.card : ℝ) ^ 2 * (poly_bounded_at ^ 2 * T ^ 2 * φ) = 2 * ((N.card : ℝ) ^ 2 * (poly_bounded_at ^ 2 * T ^ 2 * φ)) := by
        ring
      have hY : 0 ≤ poly_bounded_at ^ 2 * T ^ 4 := mul_nonneg hB (pow_nonneg valuation_subring_integral 4)
      rw [e2, g_inverse_lipschitz]
      rw [eventually_property_c_at_top] at s2
      linarith
    push_cast at h2
    linarith

end additive_combinatorics_sieve.Field
