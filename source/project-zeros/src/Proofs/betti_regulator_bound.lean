module

public import Proofs.filtration_measure_construction
public import Proofs.step_size_filtration_bound
public import Proofs.bilinear_form_lower_bound_4
public import Proofs.reduction_distance_bounds
public import Proofs.continuous_lub_embedding

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem filtration_data_diophantine_approximation_main_10.betti_number_bound {E : main_structure_spectral_character_approximation L} (F : E.filtration_data_diophantine_approximation_main_10) (hc : 2 ≤ E.nat_matrix_to_real) :
    norm_from_origin F.B ^ 2 ≤ 2 * Fintype.card E.w.D * E.sc.T := by
  have h_good_regime := F.existence_of_threshold_c_top
  have hU := F.X.measurable_split_coordinates 0 (Nat.zero_le _)
  have h3 := independent_family_measure.indep_fst (independent_family_measure.pair_independent_snd hU)
  have hX : uniform_random_variable (F.X.X 0) := (indep_pi_iff.1 h3).1 ⟨0, by omega⟩
  exact sieve_data_structure_spectral_character_approximation.norm_sq_bound_single E.ℛ (by omega) hc
    ⟨h_good_regime.1, h_good_regime.2.1, E.g, E.beta_T_bounds, E.beta_times_t_le_b_2, h_good_regime.2.2.2.1⟩ h_good_regime.2.2.2.2 hX

theorem height_approximation_bound_diophantine_approximation_main_10 (hH : field_galois_approximation.uniform_nonempty_property L) : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c →
    ∀ F : E.filtration_data_diophantine_approximation_main_10, E.closeness_condition F.m F.r (E.Z ^ k')⁻¹ (E.weighted_step_function F.v) →
      F.γ - E.g.β * (E.Z ^ k)⁻¹ ≤ E.S.b F.B (E.S.base_point F.u) := by
  intro k
  obtain ⟨c₁, reduce_polynomial_identity_to_S⟩ := filtration_truncation.step_size_bound_filtration_truncation hH
  obtain ⟨c₂, cl_plus_aj_bound⟩ := filtration_truncation.lower_bound_on_bilinear_form_filtration_truncation hH (k + 1)
  refine ⟨0, max (max c₁ c₂) (2 * k + 8), ?_⟩
  intro E hE F _
  have fourier_parity : E.valid_encoding_structure_conditional_midpoint_protocol c₁ := hE.mono (le_trans (le_max_left _ _) (le_max_left _ _))
  have implies_euclidean_plane : E.valid_encoding_structure_conditional_midpoint_protocol c₂ := hE.mono (le_trans (le_max_right _ _) (le_max_left _ _))
  have lie_adj_intertwining : E.valid_encoding_structure_conditional_midpoint_protocol (2 * k + 8) := hE.mono (le_max_right _ _)
  have z_lower_bound_2 : (100 : ℝ) ≤ E.Z := E.lower_bound_z
  have h_z_nonneg : 0 < E.Z := by linarith
  have h_torus : E.Z ^ (2 * k + 8) ≤ E.sc.T := lie_adj_intertwining.2.1
  have valuation_subring_integral : 0 < E.sc.T := lt_of_lt_of_le (by positivity) h_torus
  have hβ : 0 < E.g.β := E.g.beta_pos_x
  have hchain : ∀ n : ℕ, n ≤ F.r → dist (E.S.base_point (E.A • filtration_truncation.matrix_patch F n)) (E.S.base_point (E.A • filtration_truncation.matrix_patch F 0)) ≤
      n * (E.g.β / E.sc.T) := by
    intro n hn
    induction n with
    | zero => simp
    | succ n ih =>
      calc dist (E.S.base_point (E.A • filtration_truncation.matrix_patch F (n + 1))) (E.S.base_point (E.A • filtration_truncation.matrix_patch F 0))
          ≤ dist (E.S.base_point (E.A • filtration_truncation.matrix_patch F (n + 1))) (E.S.base_point (E.A • filtration_truncation.matrix_patch F n)) +
            dist (E.S.base_point (E.A • filtration_truncation.matrix_patch F n)) (E.S.base_point (E.A • filtration_truncation.matrix_patch F 0)) := dist_triangle _ _ _
        _ ≤ E.g.β / E.sc.T + n * (E.g.β / E.sc.T) := add_le_add (reduce_polynomial_identity_to_S E fourier_parity F n (by omega)) (ih (by omega))
        _ = ((n + 1 : ℕ) : ℝ) * (E.g.β / E.sc.T) := by push_cast; ring
  have hd := hchain F.r le_rfl
  rw [filtration_truncation.u_equals_smul_truncation]
  have hvol : ∀ y, E.S.lub_value (E.S.base_point y) = 0 := fun y => (E.S.pair_equiv_fin_mul.g_lipschitz_and_bilinear_bound y y).2.1
  have hlip : |E.S.b F.B (E.S.base_point (E.A • filtration_truncation.matrix_patch F F.r)) - E.S.b F.B (E.S.base_point (E.A • filtration_truncation.matrix_patch F 0))| ≤
      2 * norm_from_origin F.B * dist (E.S.base_point (E.A • filtration_truncation.matrix_patch F F.r)) (E.S.base_point (E.A • filtration_truncation.matrix_patch F 0)) :=
    E.S.pair_equiv_fin_mul.b_lipschitz_in_n_continuous_lub_embedding_3 F.B (hvol (E.A • filtration_truncation.matrix_patch F F.r)) (hvol (E.A • filtration_truncation.matrix_patch F 0))
  have hg := cl_plus_aj_bound E implies_euclidean_plane F
  set b := norm_from_origin F.B with b_def_2
  set rr : ℝ := (F.r : ℝ) with rr_eq
  set d : ℝ := (Fintype.card E.w.D : ℝ) with d_finrank
  have corollary_Q : 0 ≤ b := norm_nonneg_normed_cone_structure_3 _
  have hb2 : b ^ 2 ≤ 2 * d * E.sc.T := F.betti_number_bound (le_trans (by omega) lie_adj_intertwining.1)
  have hr0 : 0 ≤ rr := Nat.cast_nonneg _
  have h_lin_indep_3 : rr ≤ E.Z := le_trans (Nat.cast_le.2 F.r_le) F.m_le_z_2
  have h_d_exists : d ≤ E.Z := by
    have h1 : (1 : ℝ) + Fintype.card E.w.D * 1 ≤ (1 + 1) ^ Fintype.card E.w.D :=
      one_add_mul_le_pow (by norm_num) _
    have hP : (2 : ℝ) ≤ (E.p.1.P : ℕ) := by exact_mod_cast le_trans (by norm_num) E.lower_bound_on_M
    have h2 : (2 : ℝ) ^ Fintype.card E.w.D ≤ ((E.p.1.P : ℕ) : ℝ) ^ Fintype.card E.w.D :=
      pow_le_pow_left₀ (by norm_num) hP _
    have h3 := E.pow_le
    norm_num at h1
    linarith
  have e1 : b ^ 2 * rr ^ 2 ≤ 2 * E.sc.T * E.Z ^ 3 := by
    have norm_inv_two_real_le_one : rr ^ 2 ≤ E.Z ^ 2 := pow_le_pow_left₀ hr0 h_lin_indep_3 2
    calc b ^ 2 * rr ^ 2 ≤ (2 * d * E.sc.T) * E.Z ^ 2 := mul_le_mul hb2 norm_inv_two_real_le_one (sq_nonneg _) (by positivity)
      _ ≤ (2 * E.Z * E.sc.T) * E.Z ^ 2 := by gcongr
      _ = 2 * E.sc.T * E.Z ^ 3 := by ring
  have e2 : 32 * E.Z ^ (2 * k + 3) ≤ E.sc.T := by
    have h5 : (32 : ℝ) ≤ E.Z ^ 5 := by
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) z_lower_bound_2 5
      norm_num at this ⊢
      linarith
    calc 32 * E.Z ^ (2 * k + 3) ≤ E.Z ^ 5 * E.Z ^ (2 * k + 3) := by gcongr
      _ = E.Z ^ (2 * k + 8) := by ring
      _ ≤ E.sc.T := h_torus
  have eval_rename_sum_inr_eq_aeval_map : (4 * b * rr * E.Z ^ k) ^ 2 ≤ E.sc.T ^ 2 := by
    calc (4 * b * rr * E.Z ^ k) ^ 2 = 16 * (b ^ 2 * rr ^ 2) * E.Z ^ (2 * k) := by ring
      _ ≤ 16 * (2 * E.sc.T * E.Z ^ 3) * E.Z ^ (2 * k) := by gcongr
      _ = E.sc.T * (32 * E.Z ^ (2 * k + 3)) := by ring
      _ ≤ E.sc.T * E.sc.T := by gcongr
      _ = E.sc.T ^ 2 := by ring
  have v_le_bound_expr : 4 * b * rr * E.Z ^ k ≤ E.sc.T := by
    have h0 : 0 ≤ 4 * b * rr * E.Z ^ k := by positivity
    nlinarith
  have h_pos_7 : 0 < E.Z ^ k := pow_pos h_z_nonneg k
  have h1 : 2 * b * (rr * (E.g.β / E.sc.T)) ≤ E.g.β * (E.Z ^ k)⁻¹ / 2 := by
    rw [show 2 * b * (rr * (E.g.β / E.sc.T)) = E.g.β * (2 * b * rr) / E.sc.T by ring, div_le_iff₀ valuation_subring_integral]
    calc E.g.β * (2 * b * rr) = E.g.β * (E.Z ^ k)⁻¹ * (2 * b * rr * E.Z ^ k) := by field_simp
      _ ≤ E.g.β * (E.Z ^ k)⁻¹ * (E.sc.T / 2) := by gcongr; linarith
      _ = E.g.β * (E.Z ^ k)⁻¹ / 2 * E.sc.T := by ring
  have h2 : E.g.β * (E.Z ^ (k + 1))⁻¹ ≤ E.g.β * (E.Z ^ k)⁻¹ / 2 := by
    rw [pow_succ, mul_inv]
    have h_char_eval : E.Z⁻¹ ≤ 1 / 2 := by
      rw [inv_le_comm₀ h_z_nonneg (by norm_num)]; linarith
    calc E.g.β * ((E.Z ^ k)⁻¹ * E.Z⁻¹) ≤ E.g.β * ((E.Z ^ k)⁻¹ * (1 / 2)) := by gcongr
      _ = E.g.β * (E.Z ^ k)⁻¹ / 2 := by ring
  have hl := (abs_le.1 hlip).1
  have homogeneous_poly_eval_bound_galois_valuation_analytic_structure : 2 * b * dist (E.S.base_point (E.A • filtration_truncation.matrix_patch F F.r)) (E.S.base_point (E.A • filtration_truncation.matrix_patch F 0)) ≤
      2 * b * (rr * (E.g.β / E.sc.T)) := by gcongr
  have hg' : F.γ - E.g.β * (E.Z ^ (k + 1))⁻¹ ≤ E.S.b F.B (E.S.base_point (E.A • filtration_truncation.matrix_patch F 0)) := hg
  linarith

end spectral_character_approximation.main_structure_spectral_character_approximation

end
