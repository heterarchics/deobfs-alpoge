module

public import Proofs.automorphism_energy
public import Proofs.cone_convolution_sieve

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.sieve_data_structure_spectral_character_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : additive_combinatorics_sieve.Field.field_galois_approximation.main_construction_data_additive_combinatorics_sieve L} {sc : sieve_parameter_context} {c : ℕ} {B : ℝ}
  (R : sieve_data_structure_spectral_character_approximation w sc c B)

theorem dist_bound_with_smoothing_parameter {m q q' : ℕ} [NeZero q] [NeZero q'] {a : bounded_measurable_function L} (hc : 1 ≤ c)
    (ha : chain_and_tails_property w sc c B m a) (hq : is_admissible_packing w sc m q) (hq' : is_admissible_packing w sc m q') {X : product_finite_type → vec_mod_q w.D q}
    {X' : product_finite_type → vec_mod_q w.D q'} {Δ : Type} [Fintype Δ] {Z : product_finite_type → Δ} (hXZ : uniform_random_variable (shifted_pair X Z)) (hX' : uniform_random_variable X')
    (hH : H Z ≤ sc.T ^ 2) {s : ℝ≥0} (over_preserves_membership : ∀ τ k μ, a τ k μ ≤ s) (hs : s ≤ 1) (ε : 𝓞 L)
    (hε : ε = 1 ∨ ε = -1 ∨ ∃ k : ℕ, 0 < k ∧ (k : ℝ) < sc.lo ∧ ε = k) (infinite_place_coefficient_data : Δ → 𝓞 L)
    (h : probability_x (fun o => w.twisted_module_map 1 X' o ≠ ε * w.twisted_module_map 1 X o + infinite_place_coefficient_data (Z o)) ≤ sc.τ / 8) :
    dist (R.sieve_map_definition a q' X' ⊞₂ s • kernel_quotient_path_construction w.W Z) (R.sieve_map_definition a q X ⊞₂ s • kernel_quotient_path_construction w.W Z) ≤ sc.e * sc.T ^ 2 := by
  classical
  obtain ⟨hX, -, h_indep_46⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 hXZ
  have one_point_weighted_sum_probabilistic_independence_bounds : Loc Z := h_indep_46.2.1
  obtain ⟨hm1, hmn, g, ⟨-, -, h_height_bound_lin, supported_by_k_3⟩, -, h_main_implication_2⟩ := id ha
  have hn : (sieve_parameter_context.depth sc m).n = m := sieve_parameter_context.depth_n_equals_m hm1 hmn
  have moller_column_decomposition : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.card_D_at_least_one
  have hc1 : 1 ≤ w.supported_by_K_only := moller_column_decomposition.trans w.card_D_le_bound
  have h_case : w.supported_by_K_only ≤ (sieve_parameter_context.depth sc m).T := (le_self_pow₀ hc1 (by norm_num)).trans supported_by_k_3
  have opaque_X_property_from_group_data : w.tendsto_to_zero_transverse_tendsto (sieve_parameter_context.depth sc m).ω := h_height_bound_lin.2.1
  have hν : (Fintype.card Unit : ℝ) ≤ sc.T := by
    simp only [Fintype.card_unit, Nat.cast_one]; linarith [sc.sc_T_lower_bound]
  have hx' := R.h_main_bound_8 (ν := Unit) m (fun _ => a) (fun _ => q') (fun _ => X') (fun _ => 1) hν
    (fun _ => ha) (fun _ => hq') (fun _ => hX') (fun _ => le_rfl)
  have hx := R.h_main_bound_8 (ν := Unit) m (fun _ => a) (fun _ => q) (fun _ => X) (fun _ => 1) hν
    (fun _ => ha) (fun _ => hq) (fun _ => hX) (fun _ => le_rfl)
  have key := shift_map_rank_additivity.distance_bound_cone_shift w h_case opaque_X_property_from_group_data
    (fun i => by rw [hn]; simpa using (h_main_implication_2 i.2).1) hs (fun i μ => by simpa using over_preserves_membership i.2 0 μ) hx' hx one_point_weighted_sum_probabilistic_independence_bounds hH
    (fun _ => ε) (fun _ => hε) (fun _ => infinite_place_coefficient_data) (fun _ => h) (fun P hP => by
      have hSp : P ∈ w.multiplicative_submultiplicative := opaque_X_property_from_group_data hP
      obtain ⟨hb, h_pow_bound_8⟩ := shift_map_rank_additivity.density_and_size_bound w hc ha hq hP
      have b_sub_linear : (P : ℕ) ^ (sieve_parameter_context.depth sc m).n ≤ q := by rw [hn]; exact h_pow_bound_8
      have hb' : (Fintype.card w.D : ℝ) * ((P : ℕ) ^ (sieve_parameter_context.depth sc m).n : ℕ) / q ≤ 7 / 8 * sc.τ := by
        rw [hn]; exact hb
      obtain ⟨E₀, h_disjoint_surj_4, h_e_exists_2⟩ := additive_combinatorics_sieve.Field.field_galois_approximation.cone_decomposition_bounds.existence_of_decomposing_map w hSp _ b_sub_linear hX one_point_weighted_sum_probabilistic_independence_bounds h_indep_46
      exact ⟨E₀, ⟨h_disjoint_surj_4.1, fun α σ => (h_disjoint_surj_4.2 α σ).trans hb'⟩, h_e_exists_2⟩)
  simp only [Finset.univ_unique, finprod_singleton, one_smul] at key
  exact key

theorem dist_bound_with_local_map {m q q' : ℕ} [NeZero q] [NeZero q'] {a : bounded_measurable_function L} (hc : 1 ≤ c) (ha : chain_and_tails_property w sc c B m a)
    (hq : is_admissible_packing w sc m q) (hq' : is_admissible_packing w sc m q') {X : product_finite_type → vec_mod_q w.D q} {X' : product_finite_type → vec_mod_q w.D q'} {Δ : Type}
    [Fintype Δ] {Z : product_finite_type → Δ} (hXZ : uniform_random_variable (shifted_pair X Z)) (hX' : uniform_random_variable X') (hH : H Z ≤ sc.T ^ 2) (ε : 𝓞 L)
    (hε : ε = 1 ∨ ε = -1 ∨ ∃ k : ℕ, 0 < k ∧ (k : ℝ) < sc.lo ∧ ε = k) (infinite_place_coefficient_data : Δ → 𝓞 L)
    (h : probability_x (fun o => w.twisted_module_map 1 X' o ≠ ε * w.twisted_module_map 1 X o + infinite_place_coefficient_data (Z o)) ≤ sc.τ / 8) :
    dist (R.sieve_map_definition a q' X' ⊞₂ kernel_quotient_path_construction w.W Z) (R.sieve_map_definition a q X ⊞₂ kernel_quotient_path_construction w.W Z) ≤ sc.e * sc.T ^ 2 := by
  obtain ⟨-, -, g, -, -, h_main_implication_2⟩ := id ha
  have key := dist_bound_with_smoothing_parameter R hc ha hq hq' hXZ hX' hH (s := 1) (fun τ k μ => (h_main_implication_2 τ).2.2 k μ) le_rfl
    ε hε infinite_place_coefficient_data h
  simpa only [one_smul] using key

theorem dist_bound_with_smoothing_factor_three {m q q' : ℕ} [NeZero q] [NeZero q'] {a : bounded_measurable_function L} (hc : 1 ≤ c) (ha : chain_and_tails_property w sc c B m a)
    (hq : is_admissible_packing w sc m q) (hq' : is_admissible_packing w sc m q') {X : product_finite_type → vec_mod_q w.D q} {X' : product_finite_type → vec_mod_q w.D q'} {Δ : Type}
    [Fintype Δ] {Z : product_finite_type → Δ} (hXZ : uniform_random_variable (shifted_pair X Z)) (hX' : uniform_random_variable X') (hH : H Z ≤ sc.T ^ 2) {s : ℝ≥0}
    (over_preserves_membership : ∀ τ k μ, a τ k μ ≤ s) (hs : s ≤ 1) (ε : 𝓞 L)
    (hε : ε = 1 ∨ ε = -1 ∨ ∃ k : ℕ, 0 < k ∧ (k : ℝ) < sc.lo ∧ ε = k) (infinite_place_coefficient_data : Δ → 𝓞 L)
    (h : probability_x (fun o => w.twisted_module_map 1 X' o ≠ ε * w.twisted_module_map 1 X o + infinite_place_coefficient_data (Z o)) ≤ sc.τ / 8) :
    dist (R.sieve_map_definition a q' X' ⊞₂ s • kernel_quotient_path_construction w.W Z) (R.sieve_map_definition a q X ⊞₂ s • kernel_quotient_path_construction w.W Z) ≤ 3 * (sc.e * sc.T ^ 2) := by
  have key := dist_bound_with_smoothing_parameter R hc ha hq hq' hXZ hX' hH over_preserves_membership hs ε hε infinite_place_coefficient_data h
  have h0 : 0 ≤ sc.e * sc.T ^ 2 := mul_nonneg sc.chain_edge_lengths_positive.le (sq_nonneg _)
  linarith

theorem product_dist_bound_over_index_type {ν : Type} [Fintype ν] [DecidableEq ν] {m : ℕ} {q q' : ν → ℕ} [∀ i, NeZero (q i)]
    [∀ i, NeZero (q' i)] {a : ν → bounded_measurable_function L} (hν : (Fintype.card ν : ℝ) ≤ sc.T) (hc : 1 ≤ c) (ha : ∀ i, chain_and_tails_property w sc c B m (a i))
    (hq : ∀ i, is_admissible_packing w sc m (q i)) (hq' : ∀ i, is_admissible_packing w sc m (q' i)) {X : ∀ i, product_finite_type → vec_mod_q w.D (q i)}
    {X' : ∀ i, product_finite_type → vec_mod_q w.D (q' i)} {Δ : Type} [Fintype Δ] {Z : product_finite_type → Δ}
    (hXZ : uniform_random_variable (shifted_pair (fun o i => X i o) Z)) (hX' : ∀ i, uniform_random_variable (X' i)) (hH : H Z ≤ sc.T ^ 2) (ε : ν → 𝓞 L)
    (hε : ∀ i, ε i = 1 ∨ ε i = -1 ∨ ∃ k : ℕ, 0 < k ∧ (k : ℝ) < sc.lo ∧ ε i = k) (infinite_place_coefficient_data : ν → Δ → 𝓞 L)
    (h : ∀ i, probability_x (fun o => w.twisted_module_map 1 (X' i) o ≠ ε i * w.twisted_module_map 1 (X i) o + infinite_place_coefficient_data i (Z o)) ≤ sc.τ / 8) :
    dist ((span_of_finset_pairwise Finset.univ fun i => R.sieve_map_definition (a i) (q' i) (X' i)) ⊞₂ kernel_quotient_path_construction w.W Z)
      ((span_of_finset_pairwise Finset.univ fun i => R.sieve_map_definition (a i) (q i) (X i)) ⊞₂ kernel_quotient_path_construction w.W Z) ≤ sc.e * sc.T ^ 2 := by
  obtain ⟨witt_vector_exists, -, h_indep_46⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 hXZ
  have one_point_weighted_sum_probabilistic_independence_bounds : Loc Z := h_indep_46.2.1
  have hX : ∀ i, uniform_random_variable (X i) := (indep_pi_iff.1 witt_vector_exists).1
  rcases isEmpty_or_nonempty ν with h_nonneg_12 | ⟨⟨i₀⟩⟩
  · have hb : (span_of_finset_pairwise Finset.univ fun i => R.sieve_map_definition (a i) (q' i) (X' i)) =
        span_of_finset_pairwise Finset.univ fun i => R.sieve_map_definition (a i) (q i) (X i) := finset_sum_congr_modular_pair_constructions fun i _ => isEmptyElim i
    rw [hb, dist_self]
    exact mul_nonneg sc.chain_edge_lengths_positive.le (sq_nonneg _)
  obtain ⟨hm1, hmn, g, ⟨-, -, h_height_bound_lin, supported_by_k_3⟩, -, -⟩ := id (ha i₀)
  have hn : (sieve_parameter_context.depth sc m).n = m := sieve_parameter_context.depth_n_equals_m hm1 hmn
  have moller_column_decomposition : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.card_D_at_least_one
  have hc1 : 1 ≤ w.supported_by_K_only := moller_column_decomposition.trans w.card_D_le_bound
  have h_case : w.supported_by_K_only ≤ (sieve_parameter_context.depth sc m).T := (le_self_pow₀ hc1 (by norm_num)).trans supported_by_k_3
  have opaque_X_property_from_group_data : w.tendsto_to_zero_transverse_tendsto (sieve_parameter_context.depth sc m).ω := h_height_bound_lin.2.1
  have hx' := R.h_main_bound_8 m a q' X' (fun _ => 1) hν ha hq' hX' (fun _ => le_rfl)
  have hx := R.h_main_bound_8 m a q X (fun _ => 1) hν ha hq hX (fun _ => le_rfl)
  have key := shift_map_rank_additivity.distance_bound_cone_shift w h_case opaque_X_property_from_group_data (ϱ := 1)
    (fun i => by
      obtain ⟨-, -, g', -, -, h_main_implication_2⟩ := id (ha i.1)
      rw [hn]; simpa using (h_main_implication_2 i.2).1) le_rfl
    (fun i μ => by
      obtain ⟨-, -, g', -, -, h_main_implication_2⟩ := id (ha i.1)
      simpa using (h_main_implication_2 i.2).2.2 0 μ) hx' hx one_point_weighted_sum_probabilistic_independence_bounds hH ε hε infinite_place_coefficient_data h
    (fun P hP => by
      have hSp : P ∈ w.multiplicative_submultiplicative := opaque_X_property_from_group_data hP
      have b_sub_linear : ∀ α, (P : ℕ) ^ (sieve_parameter_context.depth sc m).n ≤ q α := fun α => by
        rw [hn]; exact (shift_map_rank_additivity.density_and_size_bound w hc (ha α) (hq α) hP).2
      have hb' : ∀ α, (Fintype.card w.D : ℝ) * ((P : ℕ) ^ (sieve_parameter_context.depth sc m).n : ℕ) / q α ≤ 7 / 8 * sc.τ :=
        fun α => by rw [hn]; exact (shift_map_rank_additivity.density_and_size_bound w hc (ha α) (hq α) hP).1
      exact shift_map_rank_additivity.existence_independent_modular_map w hSp _ b_sub_linear witt_vector_exists one_point_weighted_sum_probabilistic_independence_bounds h_indep_46 hb')
  simp only [one_smul] at key
  exact key

end spectral_character_approximation.sieve_data_structure_spectral_character_approximation
