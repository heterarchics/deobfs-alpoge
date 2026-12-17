module

public import Proofs.iterated_sequence_build
public import Proofs.weighted_sum_truncation
public import Proofs.exponential_threshold_sequence_2
public import Proofs.eigenvalue_count_regulator_bounds
public import Proofs.projection_contraction_props
public import Proofs.partition_fiber_measurable

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation.vertex_modification_approximation_bound
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]



open Classical in
def modify_at_vertex (E : main_structure_spectral_character_approximation L) (σ : (L ≃ₐ[ℚ] L) × ℕ → ℕ → ℝ) (r : ℕ) (V : (L ≃ₐ[ℚ] L) × ℕ) : weight_function_type L :=
  fun τ j k => if (τ, j) = V then 0 else E.multi_pair_truncation σ r τ j k

open Classical in
def indicator_on_active_vertices (E : main_structure_spectral_character_approximation L) (F : ℕ) (V : (L ≃ₐ[ℚ] L) × ℕ) : quotient_valid_sections L :=
  fun τ j => if j < E.alg_closure_zmod_p_unitary_approximation_setup ∧ E.galois_action_shift (τ, j) = (τ, j) ∧ (τ, j) ≠ V then F else 0

theorem decomposition_bound_and_divisibility (E : main_structure_spectral_character_approximation L) {ι : Type} [Fintype ι] [DecidableEq ι] {f : ι → quotient_valid_sections L} {n m F : ℕ} {Λ : ℝ}
    {q : ℕ} [NeZero q] {a : ι} {τ : L ≃ₐ[ℚ] L} {i : ℕ} (hI : E.good_family_conditions_diophantine_approximation_main_10 f n m F Λ) (bilinear_form_add_left_pointwise_product_bilinear_shift : f a τ i ≠ 0)
    (hq : is_admissible_packing E.w E.sc m q) :
    E.weighted_step_function (E.multi_pair_truncation (E.build_sequence_diophantine_approximation_main_10 (sum_family f)) F) =
        E.weighted_step_function (E.single_pair_truncation (E.build_sequence_diophantine_approximation_main_10 (sum_family f) (E.galois_action_shift (τ, i))) F (E.galois_action_shift (τ, i))) +
          E.weighted_step_function (modify_at_vertex E (E.build_sequence_diophantine_approximation_main_10 (sum_family f)) F (E.galois_action_shift (τ, i))) ∧
      E.parameter_size_constraints_complexity_degree_bounds m (E.weighted_step_function (E.single_pair_truncation (E.build_sequence_diophantine_approximation_main_10 (sum_family f) (E.galois_action_shift (τ, i))) F (E.galois_action_shift (τ, i)))) q ∧
      E.parameter_size_constraints_complexity_degree_bounds m (E.weighted_step_function (modify_at_vertex E (E.build_sequence_diophantine_approximation_main_10 (sum_family f)) F (E.galois_action_shift (τ, i)))) q ∧
      E.parameter_size_constraints_complexity_degree_bounds m (E.weighted_step_function (E.multi_pair_truncation (E.build_sequence_diophantine_approximation_main_10 (sum_family f)) F)) q ∧
      E.parameter_size_constraints_complexity_degree_bounds m (E.mk_word (single_embedding_indicator τ i (f a τ i))) q ∧
      (∀ τ' j μ, E.weighted_step_function (E.single_pair_truncation (E.build_sequence_diophantine_approximation_main_10 (sum_family f) (E.galois_action_shift (τ, i))) F (E.galois_action_shift (τ, i))) τ' j μ ≤
        E.mk_word (single_embedding_indicator (E.galois_action_shift (τ, i)).1 (E.galois_action_shift (τ, i)).2 F) τ' j μ) ∧
      (∀ τ' j μ, E.weighted_step_function (modify_at_vertex E (E.build_sequence_diophantine_approximation_main_10 (sum_family f)) F (E.galois_action_shift (τ, i))) τ' j μ ≤
        E.mk_word (indicator_on_active_vertices E F (E.galois_action_shift (τ, i))) τ' j μ) ∧
      (∀ τ' j, single_embedding_indicator (E.galois_action_shift (τ, i)).1 (E.galois_action_shift (τ, i)).2 F τ' j ≤ m) ∧
      (∀ τ' j, indicator_on_active_vertices E F (E.galois_action_shift (τ, i)) τ' j ≤ m) ∧
      E.distinct_indexed_pairs (single_embedding_indicator (E.galois_action_shift (τ, i)).1 (E.galois_action_shift (τ, i)).2 F) (indicator_on_active_vertices E F (E.galois_action_shift (τ, i))) ∧
      ((E.total_index_sum (single_embedding_indicator (E.galois_action_shift (τ, i)).1 (E.galois_action_shift (τ, i)).2 F) +
          E.total_index_sum (indicator_on_active_vertices E F (E.galois_action_shift (τ, i))) : ℕ) : ℝ) ≤ E.Z ^ 3 ∧
      (∀ W, E.fiber_sum (single_embedding_indicator (E.galois_action_shift (τ, i)).1 (E.galois_action_shift (τ, i)).2 F) W ≤ F) ∧
      (∀ W, E.fiber_sum (indicator_on_active_vertices E F (E.galois_action_shift (τ, i))) W ≤ F) := by
  classical
  set V := E.galois_action_shift (τ, i) with h_eval_2
  set σ := E.build_sequence_diophantine_approximation_main_10 (sum_family f) with sigma_def
  have h_dim_extension : i < E.alg_closure_zmod_p_unitary_approximation_setup := by have := hI.alg_closure_degree_bound a τ i bilinear_form_add_left_pointwise_product_bilinear_shift; omega
  have hmem : (τ, i) ∈ (Finset.univ ×ˢ Finset.range E.alg_closure_zmod_p_unitary_approximation_setup : Finset ((L ≃ₐ[ℚ] L) × ℕ)) :=
    Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_range.2 h_dim_extension⟩
  have h_algebra_map_in_e : ∀ {τ' : L ≃ₐ[ℚ] L} {j : ℕ}, j < E.alg_closure_zmod_p_unitary_approximation_setup → E.galois_action_shift (τ', j) = (τ', j) → (τ', j) ∈ E.product_of_G := by
    intro τ' j hj ht
    unfold main_structure_spectral_character_approximation.product_of_G
    exact Finset.mem_image.2 ⟨(τ', j), Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_range.2 hj⟩, ht⟩
  have h_exp_v_ge_one : E.galois_action_shift V = V := column_truncation_submodule.involution_idempotent E (τ, i)
  have hV2 : V.2 < E.alg_closure_zmod_p_unitary_approximation_setup := column_truncation_submodule.height_pair_preserves_degree_bound E (x := (τ, i)) h_dim_extension
  have h_sigma_2 : ∀ W ∈ E.product_of_G, ∀ k, σ W k ≤ E.A := fun W hW k => (E.sum_bound_by_f_times_Lambda hI hW k).trans hI.h_field_bound_2
  have hanti : ∀ W ∈ E.product_of_G, Antitone (σ W) := fun W hW => (E.antitone_and_nonneg (sum_family f) hW).1
  have h_measurable_5 : F ≤ m := hI.h_f_le_m
  have hm1 : 1 ≤ m := hI.n_at_least_one.trans hI.n_le_m
  have evaluate_at_infty : ∀ τ' j k, E.multi_pair_truncation σ F τ' j k ≤ 1 := by
    intro τ' j k
    simp only [main_structure_spectral_character_approximation.multi_pair_truncation]
    split_ifs with hc
    · have h1 : σ (τ', j) k / (E.A : ℝ) ≤ 1 :=
        div_le_one_of_le₀ (h_sigma_2 _ (h_algebra_map_in_e hc.1 hc.2.1) k) E.A.coe_nonneg
      exact (Real.toNNReal_le_toNNReal h1).trans_eq Real.toNNReal_one
    · exact zero_le_one
  have h_truncation_mono : ∀ τ' j k, E.multi_pair_truncation σ F τ' j (k + 1) ≤ E.multi_pair_truncation σ F τ' j k := by
    intro τ' j k
    simp only [main_structure_spectral_character_approximation.multi_pair_truncation]
    by_cases hc : j < E.alg_closure_zmod_p_unitary_approximation_setup ∧ E.galois_action_shift (τ', j) = (τ', j) ∧ k + 1 < F
    · have hc' : j < E.alg_closure_zmod_p_unitary_approximation_setup ∧ E.galois_action_shift (τ', j) = (τ', j) ∧ k < F := ⟨hc.1, hc.2.1, by omega⟩
      rw [if_pos hc, if_pos hc']
      exact Real.toNNReal_le_toNNReal
        (div_le_div_of_nonneg_right (hanti _ (h_algebra_map_in_e hc.1 hc.2.1) (Nat.le_succ k)) E.A.coe_nonneg)
    · rw [if_neg hc]
      exact zero_le
  have h_truncation_zero_2 : ∀ τ' j k, F ≤ k → E.multi_pair_truncation σ F τ' j k = 0 := by
    intro τ' j k hk
    simp only [main_structure_spectral_character_approximation.multi_pair_truncation]
    rw [if_neg]
    rintro ⟨-, -, h⟩
    omega
  have h_truncation_zero : ∀ τ' j k, m ≤ k → E.multi_pair_truncation σ F τ' j k = 0 := fun τ' j k hk => h_truncation_zero_2 τ' j k (h_measurable_5.trans hk)
  have hT : ∀ τ' j k, E.single_pair_truncation (σ V) F V τ' j k = if (τ', j) = V then E.multi_pair_truncation σ F τ' j k else 0 := by
    intro τ' j k
    by_cases h : (τ', j) = V
    · have hj : j = V.2 := by rw [← h]
      have j_not_in_k : j < E.alg_closure_zmod_p_unitary_approximation_setup := hj ▸ hV2
      rw [if_pos h]
      simp [main_structure_spectral_character_approximation.single_pair_truncation,   main_structure_spectral_character_approximation.multi_pair_truncation, h, h_exp_v_ge_one, j_not_in_k]
    · rw [if_neg h]
      simp [main_structure_spectral_character_approximation.single_pair_truncation, h]
  have hR : ∀ τ' j k, modify_at_vertex E σ F V τ' j k = if (τ', j) = V then 0 else E.multi_pair_truncation σ F τ' j k :=
    fun _ _ _ => rfl
  have hsplit : E.weighted_step_function (E.multi_pair_truncation σ F) = E.weighted_step_function (E.single_pair_truncation (σ V) F V) + E.weighted_step_function (modify_at_vertex E σ F V) := by
    funext τ' k μ
    simp only [main_structure_spectral_character_approximation.weighted_step_function, Pi.add_apply]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hT, hR, ← add_mul]
    congr 1
    split_ifs <;> simp
  have truncation_le_one : ∀ τ' j k, E.single_pair_truncation (σ V) F V τ' j k ≤ 1 := by
    intro τ' j k; rw [hT]; split_ifs
    · exact evaluate_at_infty _ _ _
    · exact zero_le_one
  have h_truncation_mono_2 : ∀ τ' j k, E.single_pair_truncation (σ V) F V τ' j (k + 1) ≤ E.single_pair_truncation (σ V) F V τ' j k := by
    intro τ' j k; rw [hT, hT]; split_ifs
    · exact h_truncation_mono _ _ _
    · exact le_rfl
  have truncation_vanishes : ∀ τ' j k, m ≤ k → E.single_pair_truncation (σ V) F V τ' j k = 0 := by
    intro τ' j k hk; rw [hT]; split_ifs
    · exact h_truncation_zero _ _ _ hk
    · rfl
  have h_modify_at_vertex_le : ∀ τ' j k, modify_at_vertex E σ F V τ' j k ≤ 1 := by
    intro τ' j k; rw [hR]; split_ifs
    · exact zero_le_one
    · exact evaluate_at_infty _ _ _
  have vertex_modify_mono : ∀ τ' j k, modify_at_vertex E σ F V τ' j (k + 1) ≤ modify_at_vertex E σ F V τ' j k := by
    intro τ' j k; rw [hR, hR]; split_ifs
    · exact le_rfl
    · exact h_truncation_mono _ _ _
  have modify_at_vertex_zero : ∀ τ' j k, m ≤ k → modify_at_vertex E σ F V τ' j k = 0 := by
    intro τ' j k hk; rw [hR]; split_ifs
    · rfl
    · exact h_truncation_zero _ _ _ hk
  have h_height_bound_17 : E.parameter_size_constraints_complexity_degree_bounds m (E.weighted_step_function (E.single_pair_truncation (σ V) F V)) q :=
    ⟨hm1, hI.m_leq_D_n, hI.m_le_z, column_truncation_submodule.step_function_family_is_simple E truncation_le_one h_truncation_mono_2 truncation_vanishes, hq⟩
  have h_ring : E.parameter_size_constraints_complexity_degree_bounds m (E.weighted_step_function (modify_at_vertex E σ F V)) q :=
    ⟨hm1, hI.m_leq_D_n, hI.m_le_z, column_truncation_submodule.step_function_family_is_simple E h_modify_at_vertex_le vertex_modify_mono modify_at_vertex_zero, hq⟩
  have h_analytic_4 : E.parameter_size_constraints_complexity_degree_bounds m (E.weighted_step_function (E.multi_pair_truncation σ F)) q :=
    ⟨hm1, hI.m_leq_D_n, hI.m_le_z, column_truncation_submodule.step_function_family_is_simple E evaluate_at_infty h_truncation_mono h_truncation_zero, hq⟩
  have h_nested_poly_bounded : E.parameter_size_constraints_complexity_degree_bounds m (E.mk_word (single_embedding_indicator τ i (f a τ i))) q := by
    refine E.bounded_multiplicity_implies_counting _ (fun τ' j => ?_) hm1 hI.m_leq_D_n hI.m_le_z hq
    unfold single_embedding_indicator
    split_ifs
    · exact (hI.depth_le a τ i).trans hI.n_le_m
    · exact Nat.zero_le _
  have decomp_divisibility : ∀ τ' j μ, E.weighted_step_function (E.single_pair_truncation (σ V) F V) τ' j μ ≤ E.mk_word (single_embedding_indicator V.1 V.2 F) τ' j μ := by
    refine column_truncation_submodule.bounded_v_le_f_upper_bound E truncation_le_one (fun τ' j k hk => ?_)
    rw [hT]
    split_ifs with h
    · have h1 : τ' = V.1 := by rw [← h]
      have h2 : j = V.2 := by rw [← h]
      simp only [single_embedding_indicator, h1, h2, and_self, if_true] at hk
      exact h_truncation_zero_2 _ _ _ (not_lt.1 hk)
    · rfl
  have h_cast_le : ∀ τ' j μ, E.weighted_step_function (modify_at_vertex E σ F V) τ' j μ ≤ E.mk_word (indicator_on_active_vertices E F V) τ' j μ := by
    refine column_truncation_submodule.bounded_v_le_f_upper_bound E h_modify_at_vertex_le (fun τ' j k hk => ?_)
    rw [hR]
    split_ifs with h
    · rfl
    · by_cases hc : j < E.alg_closure_zmod_p_unitary_approximation_setup ∧ E.galois_action_shift (τ', j) = (τ', j)
      · have hg : indicator_on_active_vertices E F V τ' j = F := by
          simp only [indicator_on_active_vertices]
          rw [if_pos ⟨hc.1, hc.2, h⟩]
        rw [hg] at hk
        exact h_truncation_zero_2 _ _ _ (not_lt.1 hk)
      · simp only [main_structure_spectral_character_approximation.multi_pair_truncation]
        rw [if_neg]
        rintro ⟨h1, h2, -⟩
        exact hc ⟨h1, h2⟩
  have h_derivative : ∀ τ' j, single_embedding_indicator V.1 V.2 F τ' j ≤ m := by
    intro τ' j; unfold single_embedding_indicator; split_ifs
    · exact h_measurable_5
    · exact Nat.zero_le _
  have hdR : ∀ τ' j, indicator_on_active_vertices E F V τ' j ≤ m := by
    intro τ' j; unfold indicator_on_active_vertices; split_ifs
    · exact h_measurable_5
    · exact Nat.zero_le _
  have hap : E.distinct_indexed_pairs (single_embedding_indicator V.1 V.2 F) (indicator_on_active_vertices E F V) := by
    intro x y _ _ hfx hgy
    have hxV : x = V := by
      unfold single_embedding_indicator at hfx
      split_ifs at hfx with hc
      · exact Prod.ext hc.1 hc.2
      · exact absurd rfl hfx
    unfold indicator_on_active_vertices at hgy
    split_ifs at hgy with hc
    · have hy' : E.galois_action_shift y = y := by simpa using hc.2.1
      have hyV : y ≠ V := by simpa using hc.2.2
      rw [hxV, h_exp_v_ge_one, hy']
      exact fun h => hyV h.symm
    · exact absurd rfl hgy
  have hcard : Fintype.card (L ≃ₐ[ℚ] L) = Fintype.card E.w.D := by
    rw [E.w.card_D_eq_finrank, ← IsGalois.card_aut_eq_finrank, Nat.card_eq_fintype_card]
  have card_sum_bound_2 : ∀ g : quotient_valid_sections L, (∀ τ' j, g τ' j ≤ F) → E.total_index_sum g ≤ Fintype.card E.w.D * E.alg_closure_zmod_p_unitary_approximation_setup * F := by
    intro g hg
    unfold main_structure_spectral_character_approximation.total_index_sum
    calc ∑ τ', ∑ j ∈ Finset.range E.alg_closure_zmod_p_unitary_approximation_setup, g τ' j ≤ ∑ h_sum_lt_one : L ≃ₐ[ℚ] L, ∑ _j ∈ Finset.range E.alg_closure_zmod_p_unitary_approximation_setup, F :=
          Finset.sum_le_sum fun τ' _ => Finset.sum_le_sum fun j _ => hg τ' j
      _ = Fintype.card E.w.D * E.alg_closure_zmod_p_unitary_approximation_setup * F := by
          rw [Finset.sum_const, Finset.sum_const, Finset.card_range, Finset.card_univ, hcard, smul_eq_mul,
            smul_eq_mul, mul_assoc]
  have hgV : ∀ τ' j, single_embedding_indicator V.1 V.2 F τ' j ≤ F := by
    intro τ' j; unfold single_embedding_indicator; split_ifs
    · exact le_rfl
    · exact Nat.zero_le _
  have h_g_le_n_3 : ∀ τ' j, indicator_on_active_vertices E F V τ' j ≤ F := by
    intro τ' j; unfold indicator_on_active_vertices; split_ifs
    · exact le_rfl
    · exact Nat.zero_le _
  have h_sum_bound_15 : ((E.total_index_sum (single_embedding_indicator V.1 V.2 F) + E.total_index_sum (indicator_on_active_vertices E F V) : ℕ) : ℝ) ≤ E.Z ^ 3 := by
    have h1 := card_sum_bound_2 _ hgV
    have h2 := card_sum_bound_2 _ h_g_le_n_3
    have one_point_weighted_sum_probabilistic_independence_bounds : (100 : ℝ) ≤ E.Z := E.lower_bound_z
    have moller_column_decomposition : (1 : ℝ) ≤ Fintype.card E.w.D := by exact_mod_cast E.w.card_D_at_least_one
    have hdc : (Fintype.card E.w.D : ℝ) ≤ E.w.supported_by_K_only := E.w.card_D_le_bound
    have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat : E.w.supported_by_K_only ^ 10 ≤ E.Z := E.bound_le_S
    have modular_difference_expression_derivative : (Fintype.card E.w.D : ℝ) ^ 2 ≤ E.Z := by
      have a1 : (Fintype.card E.w.D : ℝ) ^ 2 ≤ (Fintype.card E.w.D : ℝ) ^ 10 := pow_le_pow_right₀ moller_column_decomposition (by norm_num)
      have a2 : (Fintype.card E.w.D : ℝ) ^ 10 ≤ E.w.supported_by_K_only ^ 10 := pow_le_pow_left₀ (by linarith) hdc 10
      linarith
    have h_d_exists : 2 * (Fintype.card E.w.D : ℝ) ≤ E.Z := by nlinarith
    have h_eta_2 : (E.alg_closure_zmod_p_unitary_approximation_setup : ℝ) ≤ E.Z := by
      have hK : E.alg_closure_zmod_p_unitary_approximation_setup ≤ E.g.K := by
        rw [E.frame_K_transformation]
        have := E.h_n1_lower_bound
        nlinarith
      exact (Nat.cast_le.2 hK).trans E.lower_monotone_in_level
    have h_kernel_bound_2 : (F : ℝ) ≤ E.Z := (Nat.cast_le.2 h_measurable_5).trans hI.m_le_z
    have hsum : ((E.total_index_sum (single_embedding_indicator V.1 V.2 F) + E.total_index_sum (indicator_on_active_vertices E F V) : ℕ) : ℝ) ≤
        2 * ((Fintype.card E.w.D : ℝ) * E.alg_closure_zmod_p_unitary_approximation_setup * F) := by
      have := Nat.add_le_add h1 h2
      have h' : ((E.total_index_sum (single_embedding_indicator V.1 V.2 F) + E.total_index_sum (indicator_on_active_vertices E F V) : ℕ) : ℝ) ≤
          ((Fintype.card E.w.D * E.alg_closure_zmod_p_unitary_approximation_setup * F + Fintype.card E.w.D * E.alg_closure_zmod_p_unitary_approximation_setup * F : ℕ) : ℝ) := Nat.cast_le.2 this
      push_cast at h' ⊢
      linarith
    have h_nonneg_55 : (0 : ℝ) ≤ E.alg_closure_zmod_p_unitary_approximation_setup := Nat.cast_nonneg _
    have hF0 : (0 : ℝ) ≤ F := Nat.cast_nonneg _
    calc ((E.total_index_sum (single_embedding_indicator V.1 V.2 F) + E.total_index_sum (indicator_on_active_vertices E F V) : ℕ) : ℝ)
        ≤ 2 * ((Fintype.card E.w.D : ℝ) * E.alg_closure_zmod_p_unitary_approximation_setup * F) := hsum
      _ = (2 * (Fintype.card E.w.D : ℝ)) * E.alg_closure_zmod_p_unitary_approximation_setup * F := by ring
      _ ≤ E.Z * E.Z * E.Z := mul_le_mul (mul_le_mul h_d_exists h_eta_2 h_nonneg_55 (by linarith)) h_kernel_bound_2 hF0 (by positivity)
      _ = E.Z ^ 3 := by ring
  have h_val_le_one : ∀ W, E.fiber_sum (single_embedding_indicator V.1 V.2 F) W ≤ F := by
    intro W
    unfold main_structure_spectral_character_approximation.fiber_sum
    calc ∑ x ∈ (Finset.univ ×ˢ Finset.range E.alg_closure_zmod_p_unitary_approximation_setup).filter (fun x => E.galois_action_shift x = W), single_embedding_indicator V.1 V.2 F x.1 x.2
        ≤ ∑ x ∈ (Finset.univ ×ˢ Finset.range E.alg_closure_zmod_p_unitary_approximation_setup).filter (fun x => E.galois_action_shift x = W), if x = V then F else 0 := by
          refine Finset.sum_le_sum fun x _ => ?_
          unfold single_embedding_indicator
          by_cases h : x = V
          · rw [if_pos h]
            split_ifs
            · exact le_rfl
            · exact Nat.zero_le _
          · rw [if_neg h, if_neg]
            exact fun hc => h (Prod.ext hc.1 hc.2)
      _ ≤ F := by
          rw [Finset.sum_ite_eq']
          split_ifs
          · exact le_rfl
          · exact Nat.zero_le _
  have h_decomp_bound_3 : ∀ W, E.fiber_sum (indicator_on_active_vertices E F V) W ≤ F := by
    intro W
    unfold main_structure_spectral_character_approximation.fiber_sum
    calc ∑ x ∈ (Finset.univ ×ˢ Finset.range E.alg_closure_zmod_p_unitary_approximation_setup).filter (fun x => E.galois_action_shift x = W), indicator_on_active_vertices E F V x.1 x.2
        ≤ ∑ x ∈ (Finset.univ ×ˢ Finset.range E.alg_closure_zmod_p_unitary_approximation_setup).filter (fun x => E.galois_action_shift x = W), if x = W then F else 0 := by
          refine Finset.sum_le_sum fun x hx => ?_
          have hxW : E.galois_action_shift x = W := (Finset.mem_filter.1 hx).2
          unfold indicator_on_active_vertices
          split_ifs with hc h
          · exact le_rfl
          · exfalso
            have hx' : E.galois_action_shift x = x := by simpa using hc.2.1
            exact h (hx'.symm.trans hxW)
          · exact Nat.zero_le _
          · exact Nat.zero_le _
      _ ≤ F := by
          rw [Finset.sum_ite_eq']
          split_ifs
          · exact le_rfl
          · exact Nat.zero_le _
  exact ⟨hsplit, h_height_bound_17, h_ring, h_analytic_4, h_nested_poly_bounded, decomp_divisibility, h_cast_le, h_derivative, hdR, hap, h_sum_bound_15, h_val_le_one, h_decomp_bound_3⟩

end spectral_character_approximation.main_structure_spectral_character_approximation.vertex_modification_approximation_bound

end
