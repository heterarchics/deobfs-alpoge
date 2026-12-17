module
public import Proofs.sieve_reindex_partition
public import Proofs.large_sieve_bound_2
public import Proofs.modular_decay_bound
public import Proofs.good_exponent_existence
public import Proofs.uniform_independence_norm
public import Proofs.additive_combinatorics_sieve_9
public import Proofs.zmod_lift_independence
public import Proofs.coboundary_entropy
public import Proofs.taylor_companion_matrix

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.global_zeta_properties.partition_equidistribution

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.canonical_submodule_pair

private theorem no_duplicate_measure_in_g {g : Parameters} (hβ : 0 ≤ g.β) {i j : ℕ} (hij : i < j) {μ : ℝ}
    (hi : μ ∈ g.pairing_map i) (hj : μ ∈ g.pairing_map j) : False := by
  unfold Parameters.pairing_map at hi hj
  obtain ⟨hi1, norm_inv_two_i_complex_le_one⟩ := hi
  obtain ⟨hj1, hj2⟩ := hj
  have hij' : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
  rcases le_or_gt 0 g.η with hη | hη
  · have h1 : Real.exp (((i : ℝ) + 1) * g.η) ≤ Real.exp ((j : ℝ) * g.η) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hij' hη)
    have h2 := mul_le_mul_of_nonneg_left h1 hβ
    linarith
  · have h1 : Real.exp (((i : ℝ) + 1) * g.η) ≤ Real.exp ((i : ℝ) * g.η) :=
      Real.exp_le_exp.2 (by nlinarith)
    have h2 := mul_le_mul_of_nonneg_left h1 hβ
    linarith

private theorem g_fiber_injective {g : Parameters} (hβ : 0 ≤ g.β) {i j : ℕ} {μ : ℝ} (hi : μ ∈ g.pairing_map i)
    (hj : μ ∈ g.pairing_map j) : i = j := by
  rcases lt_trichotomy i j with h | h | h
  · exact (no_duplicate_measure_in_g hβ h hi hj).elim
  · exact h
  · exact (no_duplicate_measure_in_g hβ h hj hi).elim

private theorem union_membership_iff_index_in_range {g : Parameters} (hβ : 0 ≤ g.β) {l L i : ℕ} {μ : ℝ} (hμ : μ ∈ g.pairing_map i) :
    μ ∈ (⋃ k ∈ Finset.Ico l (l + L), g.pairing_map k) ↔ i ∈ Finset.Ico l (l + L) := by
  simp only [Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨k, hk, hk'⟩
    rwa [g_fiber_injective hβ hμ hk']
  · intro h
    exact ⟨i, h, hμ⟩

private theorem partition_property {g : Parameters} (hβ : 0 ≤ g.β) {m l L : ℕ} (hK : l + L ≤ g.K) :
    g.consistent_weighting (neighborhood_measure_from_union g m l L) := by
  refine ⟨fun j i _ μ hμ μ' hμ' => ?_, fun j μ hμ => ?_⟩
  · unfold neighborhood_measure_from_union additive_combinatorics_sieve.sigma_reindexed_sum
    split_ifs
    · by_cases h : i ∈ Finset.Ico l (l + L)
      · rw [Set.indicator_of_mem ((union_membership_iff_index_in_range hβ hμ).2 h), Set.indicator_of_mem ((union_membership_iff_index_in_range hβ hμ').2 h)]
        simp only [Pi.one_apply]
      · rw [Set.indicator_of_notMem (fun h' => h ((union_membership_iff_index_in_range hβ hμ).1 h')),
          Set.indicator_of_notMem (fun h' => h ((union_membership_iff_index_in_range hβ hμ').1 h'))]
    · rfl
  · unfold neighborhood_measure_from_union additive_combinatorics_sieve.sigma_reindexed_sum
    split_ifs
    · apply Set.indicator_of_notMem
      simp only [Set.mem_iUnion, exists_prop, not_exists, not_and]
      intro k hk hk'
      exact hμ k (by have := (Finset.mem_Ico.1 hk).2; omega) hk'
    · rfl

private theorem nonzero_implies_membership_in_interval_partition_equidistribution {g : Parameters} {m l L : ℕ} :
    ∀ j μ, neighborhood_measure_from_union g m l L j μ ≠ 0 → ∃ i ∈ Finset.Ico l (l + L), μ ∈ g.pairing_map i := by
  intro j μ h
  unfold neighborhood_measure_from_union additive_combinatorics_sieve.sigma_reindexed_sum at h
  split_ifs at h
  · by_contra hc
    apply h
    apply Set.indicator_of_notMem
    simp only [Set.mem_iUnion, exists_prop]
    exact hc
  · exact absurd rfl h

private theorem finite_union_measurable (g : Parameters) (l L : ℕ) :
    MeasurableSet (⋃ i ∈ Finset.Ico l (l + L), g.pairing_map i) :=
  Finset.measurableSet_biUnion _ fun i _ => by unfold Parameters.pairing_map; exact measurableSet_Ioc

private theorem scaling_preserves_property_partition_equidistribution {c k j : ℕ} {sc : sieve_parameter_context} {g : Parameters} (hW : integral_section_main c sc g sc.T) (hk : 1 ≤ k)
    (hkj : k * j ≤ c) : integral_section_main j sc g (sc.T ^ k) := by
  have analytic_approx : (1 : ℝ) ≤ sc.T := by linarith [sc.sc_T_lower_bound]
  have one_le_exp_beta : (1 : ℝ) ≤ g.β := (one_le_pow₀ analytic_approx).trans hW.2.2.1
  have h_indep_family_2 : sc.T ≤ sc.T ^ k := le_self_pow₀ analytic_approx (by omega)
  have house_pow_le_pow_house : (sc.T ^ k) ^ j ≤ sc.T ^ c := by
    rw [← pow_mul]
    exact pow_le_pow_right₀ analytic_approx hkj
  have hb : (g.β * sc.T ^ k) ^ j ≤ (g.β * sc.T) ^ c := by
    have h1 : g.β * sc.T ^ k ≤ (g.β * sc.T) ^ k := by
      rw [mul_pow]
      gcongr
      exact le_self_pow₀ one_le_exp_beta (by omega)
    calc (g.β * sc.T ^ k) ^ j ≤ ((g.β * sc.T) ^ k) ^ j := by
          gcongr
      _ = (g.β * sc.T) ^ (k * j) := by rw [← pow_mul]
      _ ≤ _ := pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le one_le_exp_beta analytic_approx) hkj
  obtain ⟨h1, h2, h3, h4, h5, reduction_coordinate_height_dichotomy, h7, z_sub_x_ne_zero⟩ := hW
  refine ⟨h1.trans h_indep_family_2, h2.trans h_indep_family_2, house_pow_le_pow_house.trans h3, hb.trans h4, hb.trans h5, reduction_coordinate_height_dichotomy, fun P hP => ?_, z_sub_x_ne_zero⟩
  obtain ⟨hl, hr⟩ := h7 P hP
  refine ⟨hl, hr.trans ?_⟩
  have : (sc.T ^ c)⁻¹ ≤ ((sc.T ^ k) ^ j)⁻¹ := inv_anti₀ (by positivity) house_pow_le_pow_house
  gcongr

private theorem tower_product_decomposition {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {σ : Type} [Fintype σ] [DecidableEq σ] {Q : σ → ℕ}
    [∀ α, NeZero (Q α)] {B' : product_finite_type → Box Q} (hB : uniform_random_variable B') :
    kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B' = span_of_finset_pairwise Finset.univ fun α => kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => B' o α := by
  obtain ⟨hU, hI⟩ := (indep_pi_iff (E := fun α o => B' o α)).1 hB
  have h := injective_family_expansion w.A.toadmissible_structure_entropy_decomposition_determinant ⟨(2 : ℚ), by norm_num, by norm_num⟩ hI (fun α => (hU α).1)
    (e := id) Function.injective_id
  refine h.trans ?_
  unfold additive_combinatorics_sieve.matrix_patch
  refine finset_sum_congr_modular_pair_constructions fun α _ => ?_
  simp [Finset.sum_apply, Pi.single_apply]

theorem main_approximation_bound_partition_equidistribution (hS : uniform_nonempty_property) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (g : Parameters), main_hypothesis_bundle_main_sieve_estimate c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)],
      q₀.Prime → (q₀ : ℝ) ≤ sc.T → l + L ≤ g.K → Real.exp (L * g.η) ≤ q₀ * (1 - 1 / sc.T) → m ≤ sc.n →
      (∀ α, (q₀ : ℝ) ^ m * sc.T ^ c ≤ N α) → (∀ α, (N α : ℝ) * sc.T ^ c ≤ Q α) →
      (∀ α, Real.log (Q α) ≤ sc.T / 100) → (∀ α, sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ Q α) →
      (Fintype.card σ : ℝ) ≤ 2 →
    ∀ (B' : product_finite_type → Box Q) (Z : product_finite_type → Box N), uniform_random_variable (shifted_pair B' Z) →
    ∀ (x : w.A.M.F) (δ : ℝ), 0 ≤ δ →
      sc.ω.weight_exception_sum_bound (1 / 4) (fun P =>
        ∀ E : σ → product_finite_type → ZMod ((P : ℕ) ^ sc.n), uniform_random_variable (fun ω α => E α ω) →
          (∀ α, probability_x (fun ω => E α ω ≠ slice_by_fixed_q _ (lift_vec_to_O fun o => zmod_shift_add (B' o) (Z o) α) ω) ≤ sc.τ) →
          inner_product_form (w.A.field_map P x) (kernel_quotient_path_construction (w.A.res P) B') ≤
            inner_product_form (span_of_finset_pairwise Finset.univ fun α => w.parallel_set P sc.n (neighborhood_measure_from_union g m l L) (E α)) (kernel_quotient_path_construction (w.A.res P) B') + δ) →
      inner_product_form x (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B') ≤ (sc.T ^ c₁)⁻¹ + δ := by
  obtain ⟨cf, h_morphism_eval_4⟩ := spectral_character_approximation.jacobian_chart_compatibility_lifting.modular_decay_bound hS (c₁ + 1)
  obtain ⟨cF, h_move_eq_2⟩ := nonempty_solution_under_galois hS
  refine ⟨(c₁ + 10 + cf) * (cF + 1) + 10, ?_⟩
  intro c hc w sc g hR hG σ _ _ m l L q₀ N Q _ _ hq₀ mem_iunion_witness hK exp_nilpotent_intertiner hm h_log_le_transfer h_sign_map h_log_eq h_commute_2 hcard B' Z hU x δ hδ hP
  have hc1 : c₁ + 10 + cf ≤ c := by nlinarith
  have norm_inv_two_complex_le_one : (c₁ + 10 + cf) * cF ≤ c := by nlinarith
  have hc3 : 10 ≤ c := by omega
  have hcf : cf ≤ c := by omega
  have hT := sc.sc_T_lower_bound
  have analytic_approx : (1 : ℝ) ≤ sc.T := by linarith
  have valuation_subring_integral : (0 : ℝ) < sc.T := by linarith
  have hR' := hR
  obtain ⟨⟨he, term_dkpmwk⟩, hW⟩ := hR'
  have one_le_exp_beta : (1 : ℝ) ≤ g.β := (one_le_pow₀ analytic_approx).trans hW.2.2.1
  have h_product_ge_one : (1 : ℝ) ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le one_le_exp_beta analytic_approx
  obtain ⟨P₀, hP₀⟩ := Finset.nonempty_of_sum_ne_zero (s := sc.ω.S) (f := sc.ω.w)
    (by rw [sc.ω.gaussian_sum_one_dim_bound]; norm_num)
  have hY : 0 ≤ sc.Y := le_trans (by positivity) (sc.scaled_component_has P₀ hP₀).2
  have h_strict_witness : 0 ≤ sc.Y ^ sc.n := pow_nonneg hY _
  have h_log_height_nonneg_2 : ∀ α, (0 : ℝ) < Q α := fun α => by
    have := NeZero.ne (Q α)
    positivity
  have hpc : (0 : ℝ) < sc.T ^ (c₁ + 10 + cf) := by positivity
  have hee' : sc.e ≤ (sc.T ^ (c₁ + 10 + cf))⁻¹ :=
    he.trans (inv_anti₀ hpc (pow_le_pow_right₀ analytic_approx hc1))
  have h_exp_pos : 0 < (sc.T ^ (c₁ + 10 + cf))⁻¹ := inv_pos.2 hpc
  have e_exists : (sc.T ^ (c₁ + 10 + cf))⁻¹ ≤ 1 / sc.T := by
    rw [one_div]
    exact inv_anti₀ valuation_subring_integral (le_self_pow₀ analytic_approx (by omega))
  have obtain_result_2 : sc.τ ≤ sc.e := by
    have h1 : sc.e / sc.T ≤ 1 := by
      rw [div_le_one valuation_subring_integral]
      have := sc.linear_log_cubic_bound
      have : 1 / sc.T ≤ 1 := by rw [div_le_one valuation_subring_integral]; exact analytic_approx
      linarith
    have h0 : 0 ≤ sc.e / sc.T := div_nonneg sc.chain_edge_lengths_positive.le valuation_subring_integral.le
    calc sc.τ ≤ (sc.e / sc.T) ^ 4 := sc.tau_le_bound_2
      _ ≤ sc.e / sc.T := pow_le_of_le_one h0 h1 (by norm_num)
      _ ≤ sc.e := div_le_self sc.chain_edge_lengths_positive.le analytic_approx
  have h_loc_component : sc.τ ≤ ((sc.e / sc.T) ^ 4) := sc.tau_le_bound_2
  have hτ' : sc.τ ≤ ((sc.T ^ (c₁ + 10 + cf))⁻¹ / sc.T) ^ 4 :=
    h_loc_component.trans (pow_le_pow_left₀ (div_nonneg sc.chain_edge_lengths_positive.le valuation_subring_integral.le)
      (div_le_div_of_nonneg_right hee' valuation_subring_integral.le) 4)
  have h_min_spec : 0 ≤ sc.G := by linarith [sc.t_upper_bound]
  have h_lambda_nonneg_2 : (sc.G / (sc.T ^ (c₁ + 10 + cf))⁻¹) ^ 20 ≤ sc.ω.Λ :=
    le_trans (pow_le_pow_left₀ (div_nonneg h_min_spec h_exp_pos.le)
      (div_le_div_of_nonneg_left h_min_spec sc.chain_edge_lengths_positive hee') 20) sc.scale_bound
  let sc' : sieve_parameter_context := ⟨sc.ω, sc.n, sc.T, (sc.T ^ (c₁ + 10 + cf))⁻¹, sc.τ, sc.G, sc.lo, sc.Y, sc.scaled_component_has,
    sc.n_at_least_one, sc.log_bound_34, sc.sc_T_lower_bound, sc.t_upper_bound, h_exp_pos, e_exists, sc.tau_positive_2, hτ', h_lambda_nonneg_2⟩
  have h_ball_bound_3 : (g.β * sc.T ^ (c₁ + 10 + cf)) ^ cF ≤ (g.β * sc.T) ^ c := by
    have h1 : g.β * sc.T ^ (c₁ + 10 + cf) ≤ (g.β * sc.T) ^ (c₁ + 10 + cf) := by
      rw [mul_pow]
      gcongr
      exact le_self_pow₀ one_le_exp_beta (by omega)
    calc (g.β * sc.T ^ (c₁ + 10 + cf)) ^ cF ≤ ((g.β * sc.T) ^ (c₁ + 10 + cf)) ^ cF := by
          gcongr
      _ = (g.β * sc.T) ^ ((c₁ + 10 + cf) * cF) := by rw [← pow_mul]
      _ ≤ _ := pow_le_pow_right₀ h_product_ge_one norm_inv_two_complex_le_one
  have h_gamma_bound_3 : decreasing_truncated_sequence_prop sc.n (neighborhood_measure_from_union g m l L) := cone_ball hm (finite_union_measurable g l L)
  have hon : g.consistent_weighting (neighborhood_measure_from_union g m l L) := partition_property (by linarith) hK
  have padic_val_bound : ∀ j μ, neighborhood_measure_from_union g m l L j μ ≤ 1 := fun j μ => le_one_additive_combinatorics_sieve _ _ _ _
  have left_kernel_of_one_minus_eps : ∀ α, Nonempty (w.field_sieve_data sc' (Q α) (neighborhood_measure_from_union g m l L)) := fun α => by
    refine h_move_eq_2 w sc' g (sc.T ^ (c₁ + 10 + cf)) (le_self_pow₀ analytic_approx (by omega)) le_rfl
      (scaling_preserves_property_partition_equidistribution hW (by omega) norm_inv_two_complex_le_one) (h_ball_bound_3.trans hG) ?_ term_dkpmwk _ (Q α) h_gamma_bound_3 hon padic_val_bound ?_ ?_
    · have h1 : sc.e ≤ ((sc.T ^ (c₁ + 10 + cf)) ^ cF)⁻¹ := by
        refine he.trans (inv_anti₀ (by positivity) ?_)
        rw [← pow_mul]
        exact pow_le_pow_right₀ analytic_approx norm_inv_two_complex_le_one
      exact obtain_result_2.trans h1
    · exact (mul_le_mul_of_nonneg_left h_ball_bound_3 h_strict_witness).trans (h_commute_2 α)
    · rw [← Real.exp_log (h_log_height_nonneg_2 α)]
      exact Real.exp_le_exp.2 (by linarith [h_log_eq α])
  let J : ∀ α, w.field_sieve_data sc' (Q α) (neighborhood_measure_from_union g m l L) := fun α => (left_kernel_of_one_minus_eps α).some
  have hUp : uniform_random_variable fun ω α => (B' ω α, Z ω α) :=
    hU.comp (equiv_is_valid (Equiv.arrowProdEquivProdArrow σ (fun α => ZMod (Q α)) (fun α => ZMod (N α))).symm)
  obtain ⟨h_all_in_k0, h_ae_linear⟩ := (indep_pi_iff (E := fun α ω => (B' ω α, Z ω α))).1 hUp
  have h_cayley_transform : ∀ α, uniform_random_variable (shifted_pair (fun o => B' o α) (fun o => Z o α)) := h_all_in_k0
  have nested_projection : ∀ α, uniform_random_variable fun o => B' o α := fun α => (indep_pair_iff_probabilistic_independence_bounds_3.1 (h_cayley_transform α)).1
  have h_det_unit : ∀ α, uniform_random_variable fun o => zmod_shift_add (B' o) (Z o) α := fun α => by
    obtain ⟨h1, -, h3⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 (h_cayley_transform α)
    exact (Indep.rel_update h1 h3 fun d => Equiv.addRight ((d.val : ZMod (Q α)))).1
  have h_sum_elim_eq : ∀ α, measurable_wrt (fun o => zmod_shift_add (B' o) (Z o) α) (fun ω => (B' ω α, Z ω α)) := fun α ω ω' h => by
    have h1 : B' ω α = B' ω' α := congrArg Prod.fst h
    have h2 : Z ω α = Z ω' α := congrArg Prod.snd h
    simp only [zmod_shift_add, h1, h2]
  have h_analytic_data : uniform_random_variable fun ω α => zmod_shift_add (B' ω) (Z ω) α := uniform_preservation_under_dependence hUp h_sum_elim_eq h_det_unit
  have h_local_analytic_frac : Loc B' := (indep_pair_iff_probabilistic_independence_bounds_3.1 hU).1.1
  have special_repr_impl : H B' ≤ sc.T := by
    have hc0 : (0 : ℝ) ≤ Fintype.card σ := Nat.cast_nonneg _
    calc H B' ≤ Real.log (Fintype.card (Box Q)) := additive_combinatorics_sieve.entropy_upper_bound_log_card h_local_analytic_frac
      _ = ∑ α, Real.log (Q α) := by
          rw [Fintype.card_pi]
          push_cast
          simp only [ZMod.card]
          exact Real.log_prod fun α _ => (h_log_height_nonneg_2 α).ne'
      _ ≤ ∑ _α : σ, sc.T / 100 := Finset.sum_le_sum fun α _ => h_log_eq α
      _ = Fintype.card σ * (sc.T / 100) := by simp
      _ ≤ 2 * (sc.T / 100) := by gcongr
      _ ≤ sc.T := by linarith
  have hq : ∀ α, (Fintype.card σ : ℝ) * (10 * sc'.Y ^ sc'.n / Q α) ≤ sc'.τ / 4 := fun α => by
    show (Fintype.card σ : ℝ) * (10 * sc.Y ^ sc.n / Q α) ≤ sc.τ / 4
    have hD : (0 : ℝ) < (g.β * sc.T) ^ c := by positivity
    have hD1 : 100 * g.β ≤ (g.β * sc.T) ^ c := by
      calc 100 * g.β ≤ g.β * sc.T := by nlinarith
        _ = (g.β * sc.T) ^ 1 := (pow_one _).symm
        _ ≤ _ := pow_le_pow_right₀ h_product_ge_one (by omega)
    have h1 : 10 * sc.Y ^ sc.n / Q α ≤ 10 / (g.β * sc.T) ^ c := by
      rw [div_le_div_iff₀ (h_log_height_nonneg_2 α) hD]
      nlinarith [h_commute_2 α]
    have h2 : 10 / (g.β * sc.T) ^ c ≤ g.β⁻¹ / 10 := by
      have corollary_Q : (0 : ℝ) < g.β := by linarith
      calc 10 / (g.β * sc.T) ^ c ≤ 10 / (100 * g.β) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hD1
        _ = g.β⁻¹ / 10 := by field_simp; norm_num
    have hc0 : (0 : ℝ) ≤ Fintype.card σ := Nat.cast_nonneg _
    calc (Fintype.card σ : ℝ) * (10 * sc.Y ^ sc.n / Q α) ≤ Fintype.card σ * (10 / (g.β * sc.T) ^ c) :=
          mul_le_mul_of_nonneg_left h1 hc0
      _ ≤ 2 * (10 / (g.β * sc.T) ^ c) := by gcongr
      _ ≤ 2 * (g.β⁻¹ / 10) := by gcongr
      _ ≤ sc.τ / 4 := by
          have : 0 ≤ g.β⁻¹ := inv_nonneg.2 (by linarith)
          linarith
  have n_le_iterate_g : 10 * (Fintype.card σ : ℝ) ≤ sc'.T := by
    show 10 * (Fintype.card σ : ℝ) ≤ sc.T
    linarith
  have key := spectral_character_approximation.jacobian_chart_compatibility_lifting.large_sieve_main_bound_zeta_approximation_and_discrepancy w (sc := sc') (q := Q) (s := fun _ => neighborhood_measure_from_union g m l L) J
    (B := fun α ω => zmod_shift_add (B' ω) (Z ω) α) h_analytic_data hq n_le_iterate_g h_local_analytic_frac special_repr_impl x zero_le_one hδ
    (by simp only [one_mul]; exact hP)
  have hfα : ∀ α, inner_product_form ((J α).Y fun o => zmod_shift_add (B' o) (Z o) α) (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => B' o α) ≤
      (sc.T ^ (c₁ + 1))⁻¹ := fun α => by
    have heq : (fun o => zmod_shift_add (B' o) (Z o) α) = shift_label (fun o => B' o α) (lift_vec_to_O fun o => Z o α) := by
      funext o
      simp [zmod_shift_add, shift_label, lift_vec_to_O]
    rw [heq]
    have parameter_constraints_main : main_hypothesis_bundle_main_sieve_estimate cf sc' g :=
      ⟨⟨inv_anti₀ (by positivity) (pow_le_pow_right₀ analytic_approx (by omega)), term_dkpmwk⟩, integral_section_main.property_downward_in_c hW analytic_approx hcf⟩
    refine h_morphism_eval_4 w sc' g parameter_constraints_main ((pow_le_pow_right₀ h_product_ge_one hcf).trans hG) q₀ hq₀ mem_iunion_witness l L hK exp_nilpotent_intertiner _ m hm
        (cone_ball le_rfl (finite_union_measurable g l L)) padic_val_bound hon nonzero_implies_membership_in_interval_partition_equidistribution (N α) ?_ (Q α) ?_ ?_ (J α) _ _
        (h_cayley_transform α)
    · exact le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ analytic_approx hcf) (by positivity)) (h_log_le_transfer α)
    · exact le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ analytic_approx (by omega)) (Nat.cast_nonneg _))
        (h_sign_map α)
    · linarith [h_log_eq α]
  have h_ball_def : uniform_random_variable B' := (indep_pair_iff_probabilistic_independence_bounds_3.1 hU).1
  have h_build_mf_eq : inner_product_form (w.multi_sieve_apply J fun α ω => zmod_shift_add (B' ω) (Z ω) α) (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B') ≤
      Fintype.card σ * (sc.T ^ (c₁ + 1))⁻¹ := by
    have hx : ∀ α, ((J α).Y fun o => zmod_shift_add (B' o) (Z o) α).step_mean = 0 ∧
        stabilizer_of_coloring (fun ω => (B' ω α, Z ω α)) ((J α).Y fun o => zmod_shift_add (B' o) (Z o) α) := fun α =>
      ⟨(J α).toapproximation_structure_field_sieve_construction.mean _ (h_det_unit α), ((J α).toapproximation_structure_field_sieve_construction.fix _ (h_det_unit α)).mono (h_sum_elim_eq α)⟩
    have hy : ∀ α, (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => B' o α).step_mean = 0 ∧
        stabilizer_of_coloring (fun ω => (B' ω α, Z ω α)) (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => B' o α) := fun α =>
      ⟨additive_combinatorics_sieve.localized_coboundary_vanishes _ (nested_projection α).1, (W_Z_satisfies_predicate (nested_projection α).1).mono fun ω ω' h => congrArg Prod.fst h⟩
    have hreg := (additive_combinatorics_sieve.block_2 h_ae_linear hx hy).2.2
    show inner_product_form (span_of_finset_pairwise Finset.univ fun α => (J α).Y fun o => zmod_shift_add (B' o) (Z o) α) (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B') ≤ _
    rw [tower_product_decomposition (w := w) h_ball_def, hreg]
    calc ∑ α, inner_product_form ((J α).Y fun o => zmod_shift_add (B' o) (Z o) α) (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => B' o α)
        ≤ ∑ _α : σ, (sc.T ^ (c₁ + 1))⁻¹ := Finset.sum_le_sum fun α _ => hfα α
      _ = _ := by simp
  have hu : 0 < (sc.T ^ c₁)⁻¹ := by positivity
  have hA : (sc.T ^ (c₁ + 1))⁻¹ ≤ (sc.T ^ c₁)⁻¹ / 100 := by
    rw [pow_succ, mul_inv, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ (by norm_num) hT) hu.le
  have hB : (sc.T ^ (c₁ + 10 + cf))⁻¹ * sc.T ≤ (sc.T ^ c₁)⁻¹ / 10000 := by
    have h1 : (sc.T ^ (c₁ + 10 + cf))⁻¹ ≤ (sc.T ^ (c₁ + 3))⁻¹ :=
      inv_anti₀ (by positivity) (pow_le_pow_right₀ analytic_approx (by omega))
    have h2 : (sc.T ^ (c₁ + 3))⁻¹ * sc.T = (sc.T ^ c₁)⁻¹ / sc.T ^ 2 := by
      field_simp
      ring
    have h3 : (sc.T ^ c₁)⁻¹ / sc.T ^ 2 ≤ (sc.T ^ c₁)⁻¹ / 10000 :=
      div_le_div_of_nonneg_left hu.le (by norm_num) (by nlinarith)
    calc (sc.T ^ (c₁ + 10 + cf))⁻¹ * sc.T ≤ (sc.T ^ (c₁ + 3))⁻¹ * sc.T :=
          mul_le_mul_of_nonneg_right h1 valuation_subring_integral.le
      _ = _ := h2
      _ ≤ _ := h3
  have hc0 : (0 : ℝ) ≤ Fintype.card σ := Nat.cast_nonneg _
  have inner_product_bound_6 : 1 * inner_product_form (w.multi_sieve_apply J fun α ω => zmod_shift_add (B' ω) (Z ω) α) (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B') ≤
      2 * ((sc.T ^ c₁)⁻¹ / 100) := by
    rw [one_mul]
    refine h_build_mf_eq.trans ?_
    have h0 : (0 : ℝ) ≤ (sc.T ^ (c₁ + 1))⁻¹ := by positivity
    calc (Fintype.card σ : ℝ) * (sc.T ^ (c₁ + 1))⁻¹ ≤ 2 * (sc.T ^ (c₁ + 1))⁻¹ := by gcongr
      _ ≤ 2 * ((sc.T ^ c₁)⁻¹ / 100) := by gcongr
  have h_sum_bound_3 : 1000 * 1 * sc'.e * sc'.T * Fintype.card σ ≤ 1000 * ((sc.T ^ c₁)⁻¹ / 10000) * 2 := by
    show 1000 * 1 * (sc.T ^ (c₁ + 10 + cf))⁻¹ * sc.T * Fintype.card σ ≤ _
    have h0 : 0 ≤ (sc.T ^ (c₁ + 10 + cf))⁻¹ * sc.T := by positivity
    calc 1000 * 1 * (sc.T ^ (c₁ + 10 + cf))⁻¹ * sc.T * Fintype.card σ =
          1000 * ((sc.T ^ (c₁ + 10 + cf))⁻¹ * sc.T) * Fintype.card σ := by ring
      _ ≤ 1000 * ((sc.T ^ c₁)⁻¹ / 10000) * 2 := by gcongr
  refine key.trans ((add_le_add (add_le_add inner_product_bound_6 (le_refl δ)) h_sum_bound_3).trans ?_)
  linarith

end spectral_character_approximation.global_zeta_properties.partition_equidistribution
