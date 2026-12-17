module

public import Proofs.conditional_expectation_tail
public import Proofs.fiber_type_selection
public import Proofs.filtration_error_terms
public import Proofs.diophantine_approximation_stability
public import Proofs.convex_finsum_properties

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation.corrected_maps_and_height_bounds.extension_existence_and_fiber_construction.partition_equidistribution
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem bounded_by_top {E : main_structure_spectral_character_approximation L} (F : E.filtration_data_diophantine_approximation_main_10) : ∀ k ≤ F.S.r, F.S.N k ≤ F.S.N 0 := by
  have hP0 : 0 < F.S.P := Nat.pos_of_ne_zero (NeZero.ne _)
  intro k
  induction k with
  | zero => intro _; exact le_rfl
  | succ k ih =>
    intro hk
    refine le_trans ?_ (ih (by omega))
    rw [modular_action_structure.modular_frame_parameters.parameter_structure_modular_frame_parameters.S_N_recurrence F.S k (by omega)]
    exact Nat.le_mul_of_pos_left _ (Nat.mul_pos hP0 (Nat.pow_pos hP0))

theorem log_card_fiber_bound (E : main_structure_spectral_character_approximation L) (F : E.filtration_data_diophantine_approximation_main_10) (k : ℕ) (hk : k ≤ F.S.r) :
    Real.log (Fintype.card (vec_mod_q E.w.D (F.S.N k))) ≤ E.Z ^ 8 := by
  have jac_det_field : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.lower_bound_z
  have hP2 : (2 : ℝ) ≤ E.P := by exact_mod_cast E.p.1.P.prop.two_le
  have h_divides_2 : (E.P : ℝ) ^ Fintype.card E.w.D ≤ E.Z := E.pow_le
  have lo_sq_bound : 1 ≤ E.Υ := Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
  have norm_tendsto_at_top : F.S.N k ≤ E.top :=
    (bounded_by_top F k hk).trans ((Nat.le_mul_of_pos_right _ lo_sq_bound).trans F.top_le)
  have valuation_bound_submodule_2 : (0 : ℝ) < F.S.N k := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (F.S.N k))
  have hcard : (Fintype.card (vec_mod_q E.w.D (F.S.N k)) : ℝ) = (F.S.N k : ℝ) ^ Fintype.card E.w.D := by
    rw [Fintype.card_fun, ZMod.card]
    push_cast
    ring
  rw [hcard, Real.log_pow]
  have log_bound_26 : Real.log (F.S.N k) ≤ (⌈E.Z ^ 5⌉₊ : ℝ) * Real.log E.P := by
    rw [← Real.log_pow]
    apply Real.log_le_log valuation_bound_submodule_2
    calc (F.S.N k : ℝ) ≤ (E.top : ℝ) := by exact_mod_cast norm_tendsto_at_top
      _ = (E.P : ℝ) ^ ⌈E.Z ^ 5⌉₊ := by simp [main_structure_spectral_character_approximation.top]
  have card_log_bound_2 : (Fintype.card E.w.D : ℝ) * Real.log E.P ≤ E.Z := by
    rw [← Real.log_pow]
    exact (Real.log_le_log (by positivity) h_divides_2).trans
      ((Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith))
  have hceil : (⌈E.Z ^ 5⌉₊ : ℝ) ≤ E.Z ^ 5 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have h_log_nonneg_31 : 0 ≤ Real.log E.P := Real.log_nonneg (by linarith)
  have h_param_12 : E.Z ≤ E.Z ^ 6 := le_self_pow₀ jac_det_field (by norm_num)
  have h_z_pow_bound_3 : 2 * E.Z ^ 6 ≤ E.Z ^ 8 := by
    have h2 : (2 : ℝ) ≤ E.Z ^ 2 := by nlinarith [E.lower_bound_z]
    have reduction_coordinate_height_dichotomy : 0 ≤ E.Z ^ 6 := by positivity
    have : E.Z ^ 8 = E.Z ^ 6 * E.Z ^ 2 := by ring
    rw [this]
    nlinarith
  calc (Fintype.card E.w.D : ℝ) * Real.log (F.S.N k)
      ≤ (Fintype.card E.w.D : ℝ) * ((⌈E.Z ^ 5⌉₊ : ℝ) * Real.log E.P) := by gcongr
    _ = (⌈E.Z ^ 5⌉₊ : ℝ) * ((Fintype.card E.w.D : ℝ) * Real.log E.P) := by ring
    _ ≤ (E.Z ^ 5 + 1) * E.Z := by gcongr
    _ = E.Z ^ 6 + E.Z := by ring
    _ ≤ E.Z ^ 8 := by linarith

theorem exists_extension_property_filtration_and_fiber_cardinality_bounds (hH : field_galois_approximation.uniform_nonempty_property L) : ∃ c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c → ∀ F : E.filtration_data_diophantine_approximation_main_10,
    ∀ j < F.S.r, choice_admissibility E.w.toExt E.sc.T (wt F j) := by
  obtain ⟨c₁, h₁⟩ := extension_existence_and_fiber_construction.flat (L := L) hH
  obtain ⟨c₂, h₂⟩ := main_structure_spectral_character_approximation.convex_combination_bound_diophantine_approximation_main_10 (L := L) 8
  refine ⟨max c₁ c₂, fun E hE F j hj => ?_⟩
  obtain ⟨𝒦, cone_indep_bounds, hR, -⟩ := h₁ E (hE.mono (le_max_left _ _)) F
  have jac_det_field : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.lower_bound_z
  have h_lin_indep_3 : (F.S.r : ℝ) ≤ E.Z ^ 8 := by
    have : (F.S.r : ℝ) ≤ E.Z := by
      rw [F.r_eq]
      exact le_trans (by exact_mod_cast F.r_le) F.m_le_z_2
    exact this.trans (le_self_pow₀ jac_det_field (by norm_num))
  have hu := F.X.measurable_split_coordinates F.S.r le_rfl
  have proper_analytic_action_25 : uniform_random_variable fun ω (i : Fin F.S.r) => F.X.X' i ω := independent_family_measure.indep_fst hu
  have hUV := independent_family_measure.pair_independent_snd hu
  have hU : uniform_random_variable fun ω => F.X.U ω := independent_family_measure.pair_independent_snd hUV
  have hidx : ∀ i : Fin (F.S.r - (j + 1)), (i : ℕ) + (j + 1) < F.S.r := fun i => by
    have := i.isLt
    omega
  have height_eq_one_when_in_ring : ∀ k : Fin F.S.r, (E.A)⁻¹ * (F.σ k).toNNReal ≤ 1 := by
    intro k
    have hσ : (F.σ k).toNNReal ≤ E.A := Real.toNNReal_le_toNNReal (F.filtration_bound k)
    rcases eq_or_ne E.A 0 with h0 | h0
    · simp [h0]
    · calc (E.A)⁻¹ * (F.σ k).toNNReal ≤ (E.A)⁻¹ * E.A := by gcongr
        _ = 1 := inv_mul_cancel₀ h0
  have ht := h₂ E (hE.mono (le_max_right _ _)) (ν := Fin (F.S.r - (j + 1))) (μ := Fin F.S.r) F.m'
    (fun i => F.e ((i : ℕ) + (j + 1))) (fun _ => F.S.frame_determinant_bounded)
    (fun i ω => F.X.U ω ⟨(i : ℕ) + (j + 1), hidx i⟩)
    (fun k => vec_mod_q E.w.D (F.S.N k)) (fun k ω => F.X.X' k ω)
    (fun _ => 1) (fun k => (E.A)⁻¹ * (F.σ k).toNNReal)
    (by rw [Fintype.card_fin]; exact le_trans (by exact_mod_cast Nat.sub_le _ _) h_lin_indep_3)
    (by rw [Fintype.card_fin]; exact h_lin_indep_3)
    (fun i => ⟨le_trans F.m_ge_one F.m_leq_D_n, F.m_le_sc_n, F.m_le_z_2, filtration_truncation.spectral_index_splitting.filtration_error_term_satisfies_bounded_automorphism_family F _, F.good_sequence_properties⟩)
    (fun i => ((indep_pi_iff (E := fun (i : Fin F.S.r) ω => F.X.U ω i)).1 hU).1 ⟨_, hidx i⟩)
    (fun k => ((indep_pi_iff (E := fun (i : Fin F.S.r) ω => F.X.X' i ω)).1 proper_analytic_action_25).1 k)
    (fun k => log_card_fiber_bound E F k k.isLt.le) (fun _ => le_rfl) height_eq_one_when_in_ring
  have heq : wt F j = (span_of_finset_pairwise Finset.univ fun i : Fin (F.S.r - (j + 1)) =>
        (1 : ℝ≥0) • E.ℛ.sieve_map_definition (F.e ((i : ℕ) + (j + 1))) F.S.frame_determinant_bounded (fun ω => F.X.U ω ⟨(i : ℕ) + (j + 1), hidx i⟩)) ⊞₂
      span_of_finset_pairwise Finset.univ fun k : Fin F.S.r => ((E.A)⁻¹ * (F.σ k).toNNReal) • kernel_quotient_path_construction E.w.W (F.X.X' k) := by
    unfold wt tail_sum_term
    congr 1
    · rw [convex_finset_sum_and_digit_independence.finsum_range_eq_univ_fin cone_indep_bounds (fun i hi => hR _ (by omega))]
      refine convex_finset_sum_and_digit_independence.finset_sum_congr_modular_pair_constructions (fun i _ => ?_)
      rw [one_smul, conditional_expectation_term, dif_pos (hidx i)]
    · rw [filtration_data_diophantine_approximation_main_10.sigma_weighted_sum, convex_finset_sum_and_digit_independence.scalar_mul_sum_commutes]
      refine convex_finset_sum_and_digit_independence.finset_sum_congr_modular_pair_constructions (fun k _ => ?_)
      rw [smul_smul]
  rw [heq]
  exact ht.1

end spectral_character_approximation.main_structure_spectral_character_approximation.corrected_maps_and_height_bounds.extension_existence_and_fiber_construction.partition_equidistribution

end
