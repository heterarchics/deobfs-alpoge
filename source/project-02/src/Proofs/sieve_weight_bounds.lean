import Proofs.tower_equidistribution_conjectures

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.power_of_two_bounds_2
open entropy_decomposition_determinant
open entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup (main_structure_unitary_approximation_setup growth_parameters sieve_parameter_conditions valuation_eventually_max psi_beta measurable_pair_of_nnreal_functions)
open entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions (tree_node_tree_pullback_submodule)

section section_start_5
variable {B : Type} (P : sieve_parameter_conditions)

private theorem y_bound_within_delta_interval {ω : growth_parameters B} (h : ω ∈ P.band_bounded_set) (β : B) :
    P.y ω β - P.Δ ≤ (ω β).2 ∧ (ω β).2 < P.y ω β := by
  simp only [sieve_parameter_conditions.band_bounded_set, sieve_parameter_conditions.band_set, Set.mem_inter_iff, Set.mem_ofPred_eq] at h
  have frame_derivative_formula := (h.1 β)
  simp only [sieve_parameter_conditions.y, psi_beta] at frame_derivative_formula ⊢
  constructor <;> linarith [frame_derivative_formula.1, frame_derivative_formula.2]

private theorem good_set_subset_of_target : (P.band_bounded_set : Set (growth_parameters B)) ⊆ P.lower_bound_set := by
  intro ω h
  simp only [sieve_parameter_conditions.band_bounded_set, sieve_parameter_conditions.band_set, Set.mem_inter_iff, Set.mem_ofPred_eq] at h
  exact fun β => ⟨(h.1 β).1, (h.2 β).1⟩

private theorem measurable_set_approximation_ball [Finite B] (τ : B → ℝ) (r : ℝ) :
    MeasurableSet {ω : growth_parameters B | ∀ β, |P.y ω β - τ β| ≤ r} := by
  have := Fintype.ofFinite B
  rw [Set.ofPred_forall]
  exact MeasurableSet.iInter fun β =>
    measurableSet_le (continuous_abs.measurable.comp
      (((measurable_pi_apply β).comp P.measurable_P_y).sub_const _)) measurable_const

end section_start_5

variable {p : ℕ} {ι : Type} [Fintype ι] {dep : ι → ℕ}

private theorem weight_one_sum_decomposition (t : tree_node_tree_pullback_submodule dep → ℕ) : weighted_degree_sum_power_of_two_bounds p 1 t = ∑ β, normalized_monomial_degree p t β := by
  simp [weighted_degree_sum_power_of_two_bounds]

private theorem cardinality_delta_norm_bounds [Fact p.Prime] [DecidableEq ι] {n : ℕ} {a e σ : ℝ} (scale : parameter_inequality_conjecture_power_of_two_bounds_3)
    (S : full_setup_data p dep n a e σ) :
    3 * (Fintype.card (tree_node_tree_pullback_submodule dep) : ℝ) +
        Fintype.card (tree_node_tree_pullback_submodule dep) * (corner_pair (Fintype.card (tree_node_tree_pullback_submodule dep)) n a e σ).Δ ≤
      e * (corner_pair (Fintype.card (tree_node_tree_pullback_submodule dep)) n a e σ).N ∧
    0 ≤ (Fintype.card (tree_node_tree_pullback_submodule dep) : ℝ) * (corner_pair (Fintype.card (tree_node_tree_pullback_submodule dep)) n a e σ).Δ ∧
    (corner_pair (Fintype.card (tree_node_tree_pullback_submodule dep)) n a e σ).N ≤ (corner_pair (Fintype.card (tree_node_tree_pullback_submodule dep)) n a e σ).R := by
  obtain ⟨h80, -, h2, h_sq_le_pow4, -, -, h_finrank_bound_7, -⟩ := scale _ n a e σ _ S.sizes rfl
  have hb : (1 : ℝ) ≤ Fintype.card (tree_node_tree_pullback_submodule dep) := by exact_mod_cast S.sizes.blocks
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast S.sizes.order
  have hR : (corner_pair (Fintype.card (tree_node_tree_pullback_submodule dep)) n a e σ).R = σ ^ 2 := rfl
  have hΔ : 3 ≤ (corner_pair (Fintype.card (tree_node_tree_pullback_submodule dep)) n a e σ).Δ := by linarith
  have hσ : 1 ≤ σ := by nlinarith [one_le_mul_of_one_le_of_one_le hb hn]
  refine ⟨?_, by positivity, ?_⟩
  · nlinarith [mul_le_mul_of_nonneg_left hΔ (by linarith : (0 : ℝ) ≤ Fintype.card (tree_node_tree_pullback_submodule dep))]
  · rw [hR]
    nlinarith

private theorem weight_one_lower_bound {P : sieve_parameter_conditions} {t : tree_node_tree_pullback_submodule dep → ℕ} {ω : growth_parameters (tree_node_tree_pullback_submodule dep)} (hO : ω ∈ P.escape_set)
    (hg : ω ∈ P.band_bounded_set) (hω : ∀ β, |P.y ω β - normalized_monomial_degree p t β| ≤ 3) :
    P.N - 3 * Fintype.card (tree_node_tree_pullback_submodule dep) ≤ weighted_degree_sum_power_of_two_bounds p 1 t := by
  obtain ⟨-, neg_low_s⟩ := hO
  have hsum : P.N ≤ ∑ β, (ω β).2 := by
    rcases neg_low_s with ⟨β, hβ⟩ | h
    · simp only [sieve_parameter_conditions.band_bounded_set, sieve_parameter_conditions.band_set, Set.mem_inter_iff, Set.mem_ofPred_eq] at hg
      exact absurd hβ (not_le.2 (hg.1 β).2)
    · exact h
  have key : ∑ β, ((ω β).2 - 3) ≤ ∑ β, normalized_monomial_degree p t β := Finset.sum_le_sum fun β _ => by
    linarith [(y_bound_within_delta_interval P hg β).2, (abs_le.1 (hω β)).2]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at key
  rw [weight_one_sum_decomposition]
  linarith

theorem hypothesis_implies_sieve_interval : hypothesis_implies_sieve_condition := by
  intro scale p _ ι _ _ dep n a e σ S
  obtain ⟨sieve_nonzero_cond, h_size_2, h_reduction_bound⟩ := cardinality_delta_norm_bounds scale S
  have he := S.sizes.distance_p1X_2L.1
  set P := corner_pair (Fintype.card (tree_node_tree_pullback_submodule dep)) n a e σ
  have hO : ∀ {t : tree_node_tree_pullback_submodule dep → ℕ} {ω : growth_parameters (tree_node_tree_pullback_submodule dep)}, ω ∈ P.escape_set → ω ∈ P.band_bounded_set →
      (∀ β, |P.y ω β - normalized_monomial_degree p t β| ≤ 3) → (1 - e) * P.N ≤ weighted_degree_sum_power_of_two_bounds p 1 t :=
    fun hO hg hω => by linarith [weight_one_lower_bound (p := p) hO hg hω]
  have h_intro_41 := P.measurableSet_P_band_measure_sets_2 (B := tree_node_tree_pullback_submodule dep)
  have h_o_exists := P.measurableSet_P_band_measure_sets_3 (B := tree_node_tree_pullback_submodule dep)
  have h_witness_10 := P.measurableSet_P_band_measure_sets_5 (B := tree_node_tree_pullback_submodule dep)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine S.X.C.cell_monotone_ae (h_intro_41.diff h_witness_10) h_o_exists
      (LE.le.eventuallySubset fun ω ⟨hM, hg⟩ => ⟨hM, ?_⟩)
    by_contra h_comap_bound
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_exists, not_le] at h_comap_bound
    refine hg ⟨fun β => ⟨(hM β).1, h_comap_bound.1 β⟩, fun β => ⟨(hM β).2, ?_⟩⟩
    have := Finset.single_le_sum (f := fun β => (ω β).2) (fun β _ => (hM β).2) (Finset.mem_univ β)
    linarith [h_comap_bound.2]
  · exact S.X.C.cell_monotone_ae h_o_exists h_intro_41 Set.inter_subset_left.eventuallyLE
  · refine S.Z.G.height_bound_sub fun t ht => (S.Z.L.le_lift t).trans (S.Z.L.mono ?_)
    refine S.X.C.cell_monotone_ae (h_witness_10.inter (measurable_set_approximation_ball _ _ _)) h_o_exists
      (LE.le.eventuallySubset fun ω ⟨hg, hω⟩ => ⟨good_set_subset_of_target _ hg, .inr ?_⟩)
    have key : ∑ β, (normalized_monomial_degree p t β - (3 + P.Δ)) ≤ ∑ β, (ω β).2 :=
      Finset.sum_le_sum fun β _ => by
        linarith [(y_bound_within_delta_interval _ hg β).1, (abs_le.1 (hω β)).1]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at key
    have ht' : (1 + e) * P.N ≤ ∑ β, normalized_monomial_degree p t β := by
      simpa [weight_one_sum_decomposition] using ht
    change P.N ≤ ∑ β, (ω β).2
    nlinarith
  · exact (S.Z.L.lift_le _ h_o_exists).trans
      (S.Z.G.fixed_points_monotone fun t ⟨ω, ⟨h_comap_bound, hg⟩, hω⟩ _ => hO h_comap_bound hg hω)
  · intro w γ hw
    have h_linear_map_2 : MeasurableSet {ω : growth_parameters (tree_node_tree_pullback_submodule dep) | γ * P.N ≤ valuation_eventually_max 0 (fun β => w β.1.1) ω} :=
      measurableSet_le measurable_const (measurable_pair_of_nnreal_functions _ _)
    have tuple_product_eq : var_inr S.X.tomain_structure_unitary_approximation_setup P (.c w γ) =
        S.X.C.cell (P.lower_bound_set ∩ {ω | γ * P.N ≤ valuation_eventually_max 0 (fun β => w β.1.1) ω} ∪ P.escape_set) := by
      rw [var_inr, S.X.transition_matrix_zero_u, main_structure_unitary_approximation_setup.M, main_structure_unitary_approximation_setup.computable_with_exp_bound, ← S.X.C.cell_inter_inf _ _ h_intro_41 h_linear_map_2,
        ← S.X.C.cell_additive _ _ (h_intro_41.inter h_linear_map_2) h_o_exists]
    rw [tuple_product_eq]
    refine (S.Z.L.lift_le _ ((h_intro_41.inter h_linear_map_2).union h_o_exists)).trans
      (S.Z.G.fixed_points_monotone fun t ⟨ω, ⟨hE, hg⟩, hω⟩ _ => ?_)
    rcases hE with ⟨-, hγ⟩ | h_comap_bound
    · refine .inl ?_
      simp only [Set.mem_ofPred_eq, valuation_eventually_max, Pi.zero_apply, NNReal.coe_zero, zero_mul, zero_add] at hγ
      have key : ∑ β, ((w β.1.1 : ℝ) * (ω β).2 - 3) ≤ ∑ β, (w β.1.1 : ℝ) * normalized_monomial_degree p t β :=
        Finset.sum_le_sum fun β _ => by
          have h0 : (0 : ℝ) ≤ w β.1.1 := (w β.1.1).2
          have h1 : (w β.1.1 : ℝ) ≤ 1 := by exact_mod_cast hw β.1.1
          have hc : (ω β).2 - 3 ≤ normalized_monomial_degree p t β := by
            linarith [(y_bound_within_delta_interval _ hg β).2, (abs_le.1 (hω β)).2]
          nlinarith [mul_le_mul_of_nonneg_left hc h0]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at key
      change _ ≤ weighted_degree_sum_power_of_two_bounds p (fun l => (w l : ℝ)) t
      simp only [weighted_degree_sum_power_of_two_bounds]
      nlinarith
    · exact .inr (hO h_comap_bound hg hω)

end bounded_height_framework.power_of_two_bounds_2
