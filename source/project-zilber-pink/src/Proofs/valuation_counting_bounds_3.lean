module

public import Proofs.invariant_measurable_bilinear
import Proofs.weighted_lattice_counting

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup.valuation_counting_bounds
open finite_strict_complete_distance matroid_structure_entropy_decomposition_determinant_4

variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} (S : full_setup_structure dep)

def int_to_real_add_hom (τ : graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep → ℝ) (c N' : ℝ) : ℝ := S.P.r * volume.real (structure_morphism τ c N')
def finsupp_of_tuple (τ : graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep → ℝ) (c : ℝ) : ℝ :=
  (special_mu_set (fun β : graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep => (S.p : ℝ) ^ β.1.2) τ c S.P.N).ncard
def p_adic_condition (τ : graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep → ℝ) : Prop := (∀ β, 0 ≤ τ β ∧ τ β ≤ 1) ∧ ∃ β, 1 / 2 ≤ τ β

theorem epsilon_bound_at_most_one : S.P.ε ≤ 1 := by
  exact rank_volume_bound.epsilon_bound_at_most_one S
theorem counting_monotone_in_c_and_N (τ : graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep → ℝ) {c c' N₁ N₂ : ℝ} (hc : c ≤ c') (hN : N₁ ≤ N₂) :
    int_to_real_add_hom S τ c N₁ ≤ int_to_real_add_hom S τ c' N₂ := by
  exact mul_le_mul_of_nonneg_left (volume_monotone_in_c_N hc hN) S.ok.r_pos.le
theorem volume_bound_by_X : S.P.r * volume.real (simplex_x (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) S.P.N) ≤ 2 * S.X.p_adic_prime_nonzero S.P := by
  exact rank_volume_bound.volume_times_radius_le_two_x S
theorem dominates_entropy_le (τ : graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep → ℝ) (c : ℝ) : int_to_real_add_hom S τ c S.P.N ≤ 2 * S.X.p_adic_prime_nonzero S.P := by
  exact (mul_le_mul_of_nonneg_left (measureReal_mono
    (show structure_morphism τ c S.P.N ⊆ simplex_x _ S.P.N from fun x hx => ⟨hx.1, hx.2.1, by simp⟩)
    (finite_volume_of_constrained_set _ _ _)) S.ok.r_pos.le).trans (volume_bound_by_X S)

theorem gaussian_integral_approx (τ : graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep → ℝ) (c : ℝ) :
    |(shifted_finsupp_construction (alg_hom_rename dep) S.κ).real (S.P.second_component_in_G (structure_morphism τ c S.P.N)) - int_to_real_add_hom S τ c S.P.N| ≤
    20 * Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) * S.P.ε * S.X.p_adic_prime_nonzero S.P := by
  refine (S.ok.h_meas_bound _ (measurable_set_of_constrained_functions τ c S.P.N) fun x hx β => ⟨(bounded_function_set_bounds _ _ _ x hx β).1, by
    linarith [(bounded_function_set_bounds _ _ _ x hx β).2, S.ratio_pos_x]⟩).trans ?_
  have := mul_le_mul_of_nonneg_left (dominates_entropy_le S τ c)
    (by positivity [S.ok.ε_pos] : (0 : ℝ) ≤ 10 * Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) * S.P.ε)
  rw [int_to_real_add_hom] at this
  linarith

theorem threshold_exists (dep : ι → ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (S : full_setup_structure dep) (τ : graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep → ℝ) (c : ℝ), p_adic_condition τ →
    int_to_real_add_hom S τ (c + 4 * Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) * S.P.Δ)
      (S.P.N + 4 * Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) * S.P.Δ) ≤
      int_to_real_add_hom S τ c S.P.N + C * S.P.ε * S.X.p_adic_prime_nonzero S.P := by
  obtain ⟨C, hC, boolean_component_weight⟩ := lipschitz_volume_growth (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep)
  refine ⟨8 * Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) * C, by positivity, fun S τ c hτ => ?_⟩
  set b := (Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) : ℝ)
  have hN := S.ratio_pos_x
  have hb : 0 ≤ b := Nat.cast_nonneg _
  have hε := S.ok.ε_pos
  have h := (boolean_component_weight S.P.N (4 * b * S.P.Δ) hN (by rw [S.ok.equiv_preserves_discriminant]; positivity) (by
    rw [S.ok.equiv_preserves_discriminant]; nlinarith [mul_le_mul_of_nonneg_right (rank_volume_bound.cardinality_times_epsilon_bounded S) hN.le])).2
      τ c hτ.1 hτ.2
  rw [show 4 * b * S.P.Δ / S.P.N = 4 * b * S.P.ε by rw [S.ok.equiv_preserves_discriminant]; field_simp] at h
  have h1 := mul_le_mul_of_nonneg_left h S.ok.r_pos.le
  have h3 := mul_le_mul_of_nonneg_left (volume_bound_by_X S) (by positivity : 0 ≤ C * (4 * b * S.P.ε))
  simp only [int_to_real_add_hom]
  linarith

variable {S} {t : graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep → ℕ} {C₀ : ℝ}
theorem scaled_value_approximation (h : S.field_data t C₀) : |S.weighted_product_of_powers * theta_log_map (S.div_nat_map t) - S.P.r| ≤ |C₀| * S.P.ε * S.P.r := by
  exact h.mass.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_abs_self _) S.ok.ε_pos.le) S.ok.r_pos.le)

theorem counting_upper_with_scaling (h : S.field_data t C₀) {τ : graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep → ℝ} (hτ : p_adic_condition τ) (c : ℝ) :
    int_to_real_add_hom S τ c S.P.N ≤ finsupp_of_tuple S τ c * theta_log_map (S.div_nat_map t) + 2 * |C₀| * S.P.ε * S.X.p_adic_prime_nonzero S.P := by
  have h1 : S.weighted_product_of_powers * volume.real (structure_morphism τ c S.P.N) ≤ finsupp_of_tuple S τ c :=
    volume_upper_bound_by_count (rank_volume_bound.q_pow_ge_one S) (fun β => (hτ.1 β).1) c S.P.N
  have h2 := (abs_le.1 (scaled_value_approximation h)).1
  have h3 : S.P.r * volume.real (structure_morphism τ c S.P.N) ≤ 2 * S.X.p_adic_prime_nonzero S.P := dominates_entropy_le S τ c
  have boolean_component_weight : 0 ≤ volume.real (structure_morphism τ c S.P.N) := measureReal_nonneg
  have h4 := mul_le_mul_of_nonneg_left h3 (mul_nonneg (abs_nonneg C₀) S.ok.ε_pos.le)
  have h5 := mul_le_mul_of_nonneg_left h1 (rank_nonneg_matrix_rank_submodule (S.div_nat_map t))
  have reduction_coordinate_height_dichotomy := mul_le_mul_of_nonneg_right
    (by linarith : S.P.r ≤ S.weighted_product_of_powers * theta_log_map (S.div_nat_map t) + |C₀| * S.P.ε * S.P.r) boolean_component_weight
  rw [int_to_real_add_hom]
  linarith

theorem scaled_counting_lower_bound (dep : ι → ℕ) (C₀ : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (S : full_setup_structure dep) t, S.field_data t C₀ →
    ∀ (τ : graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep → ℝ) (c c' : ℝ), p_adic_condition τ →
      c + Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) ≤
        c' + 4 * Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) * S.P.Δ →
      finsupp_of_tuple S τ c * theta_log_map (S.div_nat_map t) ≤ int_to_real_add_hom S τ c' S.P.N + C * S.P.ε * S.X.p_adic_prime_nonzero S.P := by
  obtain ⟨C, hC, hl⟩ := threshold_exists dep
  refine ⟨C + |C₀| * (2 + C), by positivity, fun S t h τ c c' hτ hcc => ?_⟩
  set b := (Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) : ℝ)
  have hV : 0 ≤ volume.real (structure_morphism τ (c + b) (S.P.N + b)) := measureReal_nonneg
  have hb : 0 ≤ b := Nat.cast_nonneg _
  have hΔ : 1 ≤ S.P.Δ := by nlinarith [S.ok.tower_one_lower_bound, epsilon_bound_at_most_one S, S.ok.ε_pos]
  have h1 : finsupp_of_tuple S τ c ≤ S.weighted_product_of_powers * volume.real (structure_morphism τ (c + b) (S.P.N + b)) :=
    count_lower_bound_by_volume (rank_volume_bound.q_pow_ge_one S) hτ.1 c S.P.N
  have h2 := mul_le_mul_of_nonneg_right (abs_le.1 (scaled_value_approximation h)).2 hV
  have h3 : S.P.r * volume.real (structure_morphism τ (c + b) (S.P.N + b)) ≤
      int_to_real_add_hom S τ (c' + 4 * b * S.P.Δ) (S.P.N + 4 * b * S.P.Δ) :=
    counting_monotone_in_c_and_N S τ hcc (by nlinarith [mul_le_mul_of_nonneg_left hΔ hb, hb])
  have hk : 0 ≤ |C₀| * S.P.ε := mul_nonneg (abs_nonneg _) S.ok.ε_pos.le
  have h4 := hl S τ c' hτ
  have h5 := mul_le_mul_of_nonneg_left h3 hk
  have reduction_coordinate_height_dichotomy := mul_le_mul_of_nonneg_left (show int_to_real_add_hom S τ (c' + 4 * b * S.P.Δ) (S.P.N + 4 * b * S.P.Δ) ≤
    (2 + C) * S.X.p_adic_prime_nonzero S.P by nlinarith [dominates_entropy_le S τ c', mul_nonneg hC S.x_of_p_strictly_positive.le, epsilon_bound_at_most_one S]) hk
  linarith [mul_le_mul_of_nonneg_right h1 (rank_nonneg_matrix_rank_submodule (S.div_nat_map t))]

variable (S)
theorem x_in_eigenspace (ω : ι → ℝ) (c : ℝ) (a : graded_ideal_witt_constructions.spanning_communicator_condition dep) :
    a ∈ special_mu_set (fun β : graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep => (S.p : ℝ) ^ β.1.2) (fun β => ω β.1.1) c S.P.N ↔
      graded_ideal_witt_constructions.weighted_finsupp_weight_graded_ideal_witt_constructions S.p 1 a < S.P.N ∧ graded_ideal_witt_constructions.weighted_finsupp_weight_graded_ideal_witt_constructions S.p ω a ≤ c := by
  rw [weighted_sum_expansion_valuation_counting_bounds, weighted_sum_expansion_valuation_counting_bounds]
  simp only [special_mu_set, structure_morphism, Set.mem_ofPred_eq, Pi.one_apply, one_mul]
  exact ⟨fun h => h.2, fun h => ⟨fun β => by positivity, h⟩⟩

theorem valuation_submodule_finrank_multiplicative (t : graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep → ℕ)
    (b : Submodule (peirce_condition S.p) (graded_ideal_witt_constructions.filtration_dual S.p dep (peirce_condition S.p) S.P.N)) :
    theta_log_map (S.minimal_sub_object t b) = Module.finrank (peirce_condition S.p) b * theta_log_map (S.div_nat_map t) := by
  rw [full_setup_structure.minimal_sub_object, det_mul_submodule_span, LinearEquiv.finrank_map_eq]

theorem valuation_submodule_monotone_valuation_counting_bounds (t : graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep → ℕ)
    {b b' : Submodule (peirce_condition S.p) (graded_ideal_witt_constructions.filtration_dual S.p dep (peirce_condition S.p) S.P.N)} (h : b ≤ b') :
    S.minimal_sub_object t b ≤ S.minimal_sub_object t b' := by
  exact smul_submodule_le_iff_unitary_approximation_setup_3.2 fun v boolean_component_weight => smul_submodule_le_iff_unitary_approximation_setup_3.1 le_rfl v (Submodule.map_mono h boolean_component_weight)

theorem weighted_count_monotone_in_threshold (z : ι → ℤ) (T : Finset ι) {θ θ' : ℝ} (h : θ ≤ θ') :
    S.submodule_from_z_T_theta z T θ ≤ S.submodule_from_z_T_theta z T θ' := by
  rw [full_setup_structure.submodule_from_z_T_theta, full_setup_structure.submodule_from_z_T_theta, ← S.h.dist.lifting_bound _ S.N_leq_p, ← S.h.dist.lifting_bound _ S.N_leq_p]
  exact Submodule.map_mono (Submodule.map_mono
    (MvPolynomial.restrictSupport_mono _ fun a ha => le_trans ha h))

theorem finrank_equals_weighted_count (z : ι → ℤ) (T : Finset ι) (θ : ℝ) :
    (Module.finrank (peirce_condition S.p) (S.submodule_from_z_T_theta z T θ) : ℝ) = finsupp_of_tuple S (fun β => Z_F_family (gen_set_at_j dep T) β) θ := by
  rw [full_setup_structure.submodule_from_z_T_theta, graded_ideal_witt_constructions.finrank_eq_counting_upper_bound, finsupp_of_tuple]
  simp_rw [evaluation_of_truncated_monomial]
  congr 2
  ext a
  exact (x_in_eigenspace S (graded_ideal_witt_constructions.coefficients_small_mod_p T) θ a).symm

theorem cardinality_bound_finrank_plus_weighted (ω : ι → ℝ≥0) (γ : ℝ) : (Fintype.card (separating_model_data S.p dep S.P.N) : ℝ) ≤
    Module.finrank (peirce_condition S.p) (S.submodule_from_weights_gamma ω γ) + finsupp_of_tuple S (fun β => ω β.1.1) γ := by
  have hw := rank_volume_bound.q_pow_ge_one S
  rw [S.card_equals_ncard, full_setup_structure.submodule_from_weights_gamma, graded_ideal_witt_constructions.finrank_eq_counting_lower_bound, finsupp_of_tuple, ← Nat.cast_add, Nat.cast_le]
  refine (Set.ncard_le_ncard (fun a ha => ?_) (((weighted_index_set_finite hw 0 0 S.P.N).subset
    fun a ha => rank_volume_bound.x_in_eigenspace.2 ha.1).union (weighted_index_set_finite hw _ γ S.P.N))).trans
    (Set.ncard_union_le _ _)
  have h1 := rank_volume_bound.x_in_eigenspace.1 ha
  exact (le_total γ _).imp (⟨h1, ·⟩) fun h => (x_in_eigenspace S (fun l => (ω l : ℝ)) γ a).2 ⟨h1, h⟩

theorem weighted_count_nonneg {T : Finset ι} (h : (gen_set_at_j dep T).Nonempty) :
    p_adic_condition fun β => (Z_F_family (gen_set_at_j dep T) β : ℝ) := by
  obtain ⟨β, hβ⟩ := h
  exact ⟨fun β' => by by_cases hb : β' ∈ gen_set_at_j dep T <;> simp [Z_F_family, hb], β, by norm_num [Z_F_family, hβ]⟩

end entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup.valuation_counting_bounds
