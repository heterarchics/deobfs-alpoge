module

public import Proofs.independent_galois_extension
public import Proofs.diophantine_approximation_stability
public import Proofs.elliptic_curve_reduction_bound
public import Proofs.relation_type_transfer
public import Proofs.index_restriction_decomposition
public import Proofs.measurable_partition_fiber
public import Proofs.independent_sum_decompose
public import Proofs.galois_approximation_bounds_2

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace construction_parameters_structure
variable {E : main_structure_spectral_character_approximation L} (F : E.construction_parameters_structure)

theorem f_i_lt_V_second : F.i < F.V.2 := by
  have hm : 0 < E.m₁ := E.m_one_ge_one
  have hi := F.relfinrank_bounded_by_prime
  have hq : 1 ≤ (E.alg_closure_zmod_p_unitary_approximation_setup - 1 - F.i) / E.m₁ := (Nat.one_le_div_iff hm).2 (by omega)
  show F.i < F.i + (E.alg_closure_zmod_p_unitary_approximation_setup - 1 - F.i) / E.m₁ * E.m₁
  have : 0 < (E.alg_closure_zmod_p_unitary_approximation_setup - 1 - F.i) / E.m₁ * E.m₁ := Nat.mul_pos (by omega) hm
  omega

theorem A_pos : (0 : ℝ) < E.A := by
  have hβ := E.g.beta_pos_x
  have one_point_weighted_sum_probabilistic_independence_bounds : (0 : ℝ) < E.Z := by linarith [E.lower_bound_z]
  show (0 : ℝ) < ((E.g.β * E.Z).toNNReal : ℝ)
  rw [Real.coe_toNNReal _ (mul_pos hβ one_point_weighted_sum_probabilistic_independence_bounds).le]
  exact mul_pos hβ one_point_weighted_sum_probabilistic_independence_bounds

theorem E_y : E.parameter_size_constraints_complexity_degree_bounds F.m F.y F.q :=
  ⟨F.m_ge_one, F.m_le_n, F.m_le_z, approximation_existence_and_bounds.bounded_implies_smooth_approximation_existence_and_bounds E (fun τ j => by
    unfold single_embedding_indicator; split_ifs <;> [exact F.f_eval_valuation_le_one.trans F.r_le; exact Nat.zero_le _]), F.adm⟩

theorem E_s : E.parameter_size_constraints_complexity_degree_bounds F.m F.s F.q :=
  ⟨F.m_ge_one, F.m_le_n, F.m_le_z, approximation_existence_and_bounds.bounded_implies_smooth_approximation_existence_and_bounds E (fun τ j => by
    have h := F.f_i_lt_V_second
    simp only [single_embedding_indicator, Pi.add_apply]
    split_ifs with h1 h2 h2
    · exact absurd (h1.2.symm.trans h2.2) (by omega)
    · simpa using F.f_eval_valuation_le_one.trans F.r_le
    · simpa using F.r_le
    · simp), F.adm⟩

theorem E_construction_and_lipschitz_estimates : E.parameter_size_constraints_complexity_degree_bounds F.m F.sigma_r_V F.q := by
  refine ⟨F.m_ge_one, F.m_le_n, F.m_le_z, main_energy_and_height_bounds.partition_weights_and_step_functions.step_function_family_is_simple E ?_ ?_ ?_, F.adm⟩
  · intro τ j k
    unfold single_pair_truncation
    split_ifs
    · have hA : (0 : ℝ) < E.A := A_pos
      refine Real.toNNReal_le_one.2 ?_
      exact (div_le_one hA).2 (F.filtration_bound k)
    · exact zero_le_one
  · intro τ j k
    unfold single_pair_truncation
    split_ifs with h1 h2 h2
    · exact Real.toNNReal_le_toNNReal (div_le_div_of_nonneg_right (F.sigma_antitone (Nat.le_succ k)) A_pos.le)
    · exact absurd ⟨h1.1, by omega⟩ h2
    · exact bot_le
    · exact le_rfl
  · intro τ j k hk
    unfold single_pair_truncation
    have := F.r_le
    exact if_neg fun h => absurd h.2 (by omega)

theorem E_upsilon_ge_one : 1 ≤ E.Υ := by
  have h5 := E.lower_bound_on_M
  have hP : 0 < E.P := by unfold main_structure_spectral_character_approximation.P; omega
  exact Nat.one_le_pow _ _ hP

theorem F_q_le_E_top : F.q ≤ E.top := by
  rcases F.side.2.2 with h | h
  · exact le_trans (Nat.le_mul_of_pos_right _ (E_upsilon_ge_one (E := E))) h
  · exact h.le

theorem E_zero_q1 : E.good_norm_condition F.m 0 F.q₁ := by
  have hU := E_upsilon_ge_one (E := E)
  have h4 := F.side.1
  have h_fourth_chosen := F.side.2.1
  have hq3_2 : E.Υ ^ 3 ≤ F.q₁ := by
    rw [F.q₁_eq, Nat.le_div_iff_mul_le (by omega)]
    calc E.Υ ^ 3 * E.Υ = 1 * E.Υ ^ 4 := by ring
      _ ≤ E.P ^ (2 * F.r) * E.Υ ^ 4 := Nat.mul_le_mul_right _ (Nat.one_le_pow _ _ (by
          have h5 := E.lower_bound_on_M; unfold main_structure_spectral_character_approximation.P; omega))
      _ ≤ F.q := h_fourth_chosen
  refine ⟨?_, ?_, Or.inl ?_⟩
  · have hlt : F.q < (F.q₁ + 1) * E.Υ := by
      rw [F.q₁_eq, add_mul, one_mul]; exact Nat.lt_div_mul_add (by omega)
    have h_q_lt : (F.q : ℝ) < ((F.q₁ : ℝ) + 1) * (E.Υ : ℝ) := by exact_mod_cast hlt
    have upsilon_cubed_bound : ((E.Υ : ℝ)) ^ 3 ≤ (F.q₁ : ℝ) := by exact_mod_cast hq3_2
    have h_subset_closure : (1 : ℝ) ≤ E.Υ := by exact_mod_cast hU
    set u := E.sc.Y ^ F.m
    set U : ℝ := (E.Υ : ℝ)
    rcases le_or_gt (u * U ^ 2) 1 with h1 | h1
    · nlinarith [pow_le_pow_left₀ zero_le_one h_subset_closure 3]
    · rcases Nat.eq_or_lt_of_le hU with extension_defect | threshold_bound_indexing_construction
      · have hq : F.q₁ = F.q := by rw [F.q₁_eq, ← extension_defect, Nat.div_one]
        have : U = 1 := by simp [U, ← extension_defect]
        rw [hq, this]; rw [this] at h4; simpa using h4
      · have h_entrywise_congruence : 2 ≤ E.Υ := threshold_bound_indexing_construction
        have h_two_le_u : (2 : ℝ) ≤ U := by show (2 : ℝ) ≤ (E.Υ : ℝ); exact_mod_cast h_entrywise_congruence
        have hu : 0 < u * U ^ 2 := by linarith
        nlinarith [mul_le_mul_of_nonneg_left h_two_le_u hu.le]
  · rw [pow_zero, one_mul]
    exact le_trans (Nat.pow_le_pow_right (by omega) (by norm_num)) hq3_2
  · rw [F.q₁_eq]; exact (Nat.div_mul_le_self _ _).trans F.F_q_le_E_top

theorem q1_le_top : F.q₁ ≤ E.top := by
  rw [F.q₁_eq]; exact (Nat.div_le_self _ _).trans F.F_q_le_E_top

end construction_parameters_structure

section
open construction_parameters_structure

theorem s_b_difference_bound : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c → ∀ F : E.construction_parameters_structure,
    (F.M : ℝ) ≤ E.Z ^ κ →
      E.S.b F.Y (E.map_to_X_via_action F.p) - E.S.b F.Y_sum_component (E.map_to_X_via_action F.p) ≤
        E.S.b F.Y_main (E.map_to_X_via_action (E.ℛ.sieve_map_definition F.sigma_r_V F.q F.X)) + E.g.β * (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨c1, h1⟩ := convex_combination_bound_diophantine_approximation_main_10 (L := L) κ
  obtain ⟨c2, h2⟩ := modular_reduction_counting_independence.reduction_preserves_relation (L := L)
  refine ⟨max (max c1 c2) (k + 2), fun E hE F hM => ?_⟩
  have fourier_parity : E.valid_encoding_structure_conditional_midpoint_protocol c1 := hE.mono (by omega)
  have implies_euclidean_plane : E.valid_encoding_structure_conditional_midpoint_protocol c2 := hE.mono (by omega)
  have hy₁ : E.parameter_size_constraints_complexity_degree_bounds F.m F.y F.q₁ := h2 E implies_euclidean_plane F.m 0 F.q F.q₁ F.y F.E_y F.E_zero_q1 F.q1_le_top
  have hs₁ : E.parameter_size_constraints_complexity_degree_bounds F.m F.s F.q₁ := h2 E implies_euclidean_plane F.m 0 F.q F.q₁ F.s F.E_s F.E_zero_q1 F.q1_le_top
  obtain ⟨hX, hXs, -⟩ := (indep_pair_iff_probabilistic_independence_bounds_3 (E := F.X) (E' := fun ω k => F.is_bounded_element_bounded_integer_matrix_constructions k ω)).1 F.unit_interval_measure
  obtain ⟨four_k_eq, -⟩ := (indep_pi_iff (E := F.is_bounded_element_bounded_integer_matrix_constructions)).1 hXs
  have to_witness : ∀ {a : bounded_measurable_function L} {q : ℕ}, E.parameter_size_constraints_complexity_degree_bounds F.m a q → chain_and_tails_property E.w E.sc E.nat_matrix_to_real E.B F.m a :=
    fun h => ⟨h.1, h.2.1, E.g, E.beta_T_bounds, E.beta_times_t_le_b_2, h.2.2.2.1⟩
  have h_j_bound_2 : ∀ a : bounded_measurable_function L, E.parameter_size_constraints_complexity_degree_bounds F.m a F.q₁ →
      choice_admissibility E.w.toExt E.sc.T (span_of_finset_pairwise Finset.univ fun j => E.ℛ.sieve_map_definition a F.q₁ (F.is_bounded_element_bounded_integer_matrix_constructions j)) := by
    intro a ha
    have h_z_nonneg : (0 : ℝ) ≤ E.Z ^ κ := pow_nonneg (by linarith [E.lower_bound_z]) _
    have := (h1 E fourier_parity (ν := Fin F.M) (μ := Empty) F.m (fun _ => a) (fun _ => F.q₁) F.is_bounded_element_bounded_integer_matrix_constructions (fun _ => Unit)
      (fun _ _ => ()) (fun _ => 1) (fun _ => 1) (by simpa using hM) (by simpa using h_z_nonneg) (fun _ => ha) four_k_eq
      (fun j => j.elim) (fun j => j.elim) (fun _ => le_rfl) (fun j => j.elim)).1
    simpa [Finset.univ_eq_empty, additive_combinatorics_sieve.Field.field_galois_approximation.approximation_error_and_lift.galois_approximation_and_cone_norm.base_case_and_polynomial_bound.of_empty_finset, one_smul] using this
  have hfix : ∀ a : bounded_measurable_function L, E.parameter_size_constraints_complexity_degree_bounds F.m a F.q₁ →
      stabilizer_of_coloring (fun ω j => F.is_bounded_element_bounded_integer_matrix_constructions j ω) (span_of_finset_pairwise Finset.univ fun j => E.ℛ.sieve_map_definition a F.q₁ (F.is_bounded_element_bounded_integer_matrix_constructions j)) := fun a ha =>
    sieve_data_structure_spectral_character_approximation.measurable_product_map hXs _ (fun j => E.ℛ.apply_satisfies (F.is_bounded_element_bounded_integer_matrix_constructions j) (to_witness ha) ha.2.2.2.2 (four_k_eq j))
      (fun j => E.ℛ.fix (F.is_bounded_element_bounded_integer_matrix_constructions j) (to_witness ha) ha.2.2.2.2 (four_k_eq j))
  have hmem : (F.Y_main, E.ℛ.sieve_map_definition F.sigma_r_V F.q F.X) ∈ pair_set_spectral_character_approximation E.ℛ E.g :=
    ⟨F.m, F.q, inferInstance, F.y, F.sigma_r_V, F.X, F.m_ge_one, F.m_le_n, F.E_y.2.2.2.1, F.E_construction_and_lipschitz_estimates.2.2.2.1, F.adm, hX,
      rfl⟩
  have hap : approximable_by_cones E.w.tomasking_structure.toExt {F.Y_main, E.ℛ.sieve_map_definition F.sigma_r_V F.q F.X}
      {F.Y_sum_component, span_of_finset_pairwise Finset.univ fun j => E.ℛ.sieve_map_definition F.s F.q₁ (F.is_bounded_element_bounded_integer_matrix_constructions j)} := by
    refine dense_embedding_data.relation_transfer_between_types F.unit_interval_measure ?_ ?_
    · intro y hy
      rcases hy with rfl | hy
      · exact E.ℛ.fix F.X (to_witness F.E_y) F.adm hX
      · rw [Set.mem_singleton_iff.1 hy]; exact E.ℛ.fix F.X (to_witness F.E_construction_and_lipschitz_estimates) F.adm hX
    · intro z hz
      rcases hz with rfl | hz
      · exact hfix F.y hy₁
      · rw [Set.mem_singleton_iff.1 hz]; exact hfix F.s hs₁
  have key : E.S.b F.Y (E.map_to_X_via_action F.p) ≤ E.S.b F.Y_main (E.map_to_X_via_action (E.ℛ.sieve_map_definition F.sigma_r_V F.q F.X)) +
      E.S.b F.Y_sum_component (E.map_to_X_via_action F.p) + E.A * E.γ :=
    E.indep.sub _ _ hmem _ _ (h_j_bound_2 F.y hy₁) (h_j_bound_2 F.s hs₁) hap
  have hγ : (E.A : ℝ) * E.γ ≤ E.g.β * (E.Z ^ k)⁻¹ := by
    obtain ⟨-, hZT, h_tendsto_nhds⟩ := hE.mono (show k + 1 ≤ max (max c1 c2) (k + 2) by omega)
    have one_point_weighted_sum_probabilistic_independence_bounds : (1 : ℝ) ≤ E.Z := by linarith [E.lower_bound_z]
    have h_div : 0 < E.Z := by linarith
    have hβ := E.g.beta_pos_x
    have h_set_eq_2 : 1 ≤ E.Z ^ (k + 1) := one_le_pow₀ one_point_weighted_sum_probabilistic_independence_bounds
    have analytic_approx : 1 ≤ E.sc.T := h_set_eq_2.trans hZT
    have h_indep_family_2 : E.Z ^ (k + 1) ≤ E.sc.T ^ (k + 1) := hZT.trans (le_self_pow₀ analytic_approx (by omega))
    have hγ' : E.γ ≤ (E.Z ^ (k + 1))⁻¹ := h_tendsto_nhds.trans (inv_anti₀ (pow_pos h_div _) h_indep_family_2)
    have hA : (E.A : ℝ) = E.g.β * E.Z := Real.coe_toNNReal _ (mul_pos hβ h_div).le
    rw [hA]
    calc E.g.β * E.Z * E.γ ≤ E.g.β * E.Z * (E.Z ^ (k + 1))⁻¹ :=
          mul_le_mul_of_nonneg_left hγ' (mul_pos hβ h_div).le
      _ = E.g.β * (E.Z ^ k)⁻¹ := by rw [pow_succ]; field_simp
  linarith

end

end spectral_character_approximation.main_structure_spectral_character_approximation

end
