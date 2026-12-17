module
public import Proofs.tensor_solution_construction
public import Proofs.cone_support_smoothness
public import Proofs.sieve_bound_existence
public import Proofs.cone_defect_measurable
public import Proofs.tensor_lattice_restricted
public import Proofs.squared_sum_upper_bound
public import Proofs.cone_bilinear_energy
public import Proofs.cone_eval_mod_p
public import Proofs.gaussian_factor_summation
public import Proofs.event_probability_bounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.lattice_approximation_constructions

open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : zeta_measure_structure D) {r n : ℕ}
  {Z : product_finite_type → Fin (r + 1) → ZMod (p ^ n)}

def mf_triple_convolution (L : tensor_parameter_structure p n) (B : Set ℝ) (Z : product_finite_type → Fin (r + 1) → ZMod (p ^ n)) (s : option_int_type) (u : ℕ → option_int_type) :
    W.M.F :=
  cone_family_by_option_int S n (tensor_entry_construction r L.a L.b L.c) Z s ⊞₂
    (span_of_finset_pairwise (odd_range_filter L.a L.lo) fun e => cone_family_by_option_int S n (indicator_weighted_function r L.a L.c L.integral_closure_level_bounds B e) Z (u e)) ⊞₂
    cone_family_by_option_int S n (complement_indicator_function r L.a L.lo L.b L.c B) Z s

namespace fold_sum_fiber_bounds

theorem sum_le_convolution_weight (z : W.M.F) (l : List W.M.F) :
    (l.map (inner_product_form z)).sum ≤ inner_product_form z (l.foldr (· ⊞₂ ·) 0) := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons, List.sum_cons, List.foldr_cons]
    have h := additive_pairing z x (l.foldr (· ⊞₂ ·) 0)
    linarith

theorem finset_sum_le_fold {σ : Type} (z : W.M.F) (s : Finset σ) (u : σ → W.M.F) :
    ∑ i ∈ s, inner_product_form z (u i) ≤ inner_product_form z (span_of_finset_pairwise s u) := by
  have h := sum_le_convolution_weight z (s.toList.map u)
  rw [List.map_map, Finset.sum_map_toList] at h
  exact h

theorem list_foldr_mem_or_zero {G : Set W.M.F} (l : List W.M.F) (hl : ∀ x ∈ l, x ∈ G) :
    l.foldr (· ⊞₂ ·) 0 = 0 ∨ modal_closure_inductive G (l.foldr (· ⊞₂ ·) 0) := by
  induction l with
  | nil => exact Or.inl rfl
  | cons x l ih =>
    have hx : x ∈ G := hl x (by simp)
    right
    rcases ih (fun y hy => hl y (by simp [hy])) with h | h
    · simp only [List.foldr_cons]
      rw [h, op_zero_right]
      exact modal_closure_inductive.pt hx
    · exact modal_closure_inductive.box (modal_closure_inductive.pt hx) h

theorem finset_prod_mem_or_zero {σ : Type} {G : Set W.M.F} (s : Finset σ) (u : σ → W.M.F)
    (hu : ∀ i ∈ s, u i ∈ G) : span_of_finset_pairwise s u = 0 ∨ modal_closure_inductive G (span_of_finset_pairwise s u) := by
  refine list_foldr_mem_or_zero (s.toList.map u) ?_
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
  exact hu i (Finset.mem_toList.1 hi)

theorem predicate_monotone_sets {I J : Set ℝ} (hIJ : I ⊆ J) {t : mono_data r} (ht : tensor_vanishes_outside_set I t) : tensor_vanishes_outside_set J t :=
  fun i j μ hμ => ht i j μ fun h => hμ (hIJ h)

theorem pairwise_disjoint_fibers (a : ℝ) (B : Set ℝ) (s : Finset ℕ) :
    Set.PairwiseDisjoint (s : Set ℕ) fun e => exceptional_mu_set a B e := by
  intro e _ e' _ kernel_nonzero_2
  show Disjoint (exceptional_mu_set a B e) (exceptional_mu_set a B e')
  refine Set.disjoint_left.2 fun μ h1 h2 => ?_
  have h_coeff_eq_5 : |a - e * μ| < μ / 3 := h1.2
  have h2' : |a - e' * μ| < μ / 3 := h2.2
  have hμ : 0 < μ := by
    have := abs_nonneg (a - e * μ)
    linarith
  rcases abs_lt.1 h_coeff_eq_5 with ⟨witness_exists_4, h1b⟩
  rcases abs_lt.1 h2' with ⟨h_abs_bound_3, h2b⟩
  rcases Nat.lt_or_gt_of_ne kernel_nonzero_2 with h | h
  · have hc : (e : ℝ) + 1 ≤ e' := by exact_mod_cast h
    have := mul_le_mul_of_nonneg_right hc hμ.le
    nlinarith
  · have hc : (e' : ℝ) + 1 ≤ e := by exact_mod_cast h
    have := mul_le_mul_of_nonneg_right hc hμ.le
    nlinarith

end fold_sum_fiber_bounds

theorem approximation_bound_existence_lattice_approximation_constructions (hW : additive_combinatorics_sieve.prime_interval_and_condition_prop) (hn : 1 ≤ n) (hp : 7 ≤ p) (hrp : r < p) (L : tensor_parameter_structure p n)
    {N : Finset (OnePoint (ZMod p))} (hN : N.card = 3) (ℓ : OnePoint (ZMod p) → option_int_type)
    (hℓ : ∀ v, (ℓ v).mk_word p = v) {B : Set ℝ} (hB : measurable_set_condition_lattice_approximation_constructions L B)
    (s : option_int_type) :
    ∃ u : ℕ → option_int_type, ∀ Z : product_finite_type → Fin (r + 1) → ZMod (p ^ n), uniform_random_variable Z →
      dist (convolution_mixture S L r N ℓ (fun _ => 0) Z s)
        (mf_triple_convolution S L B Z s u ⊞₂ fibonacci_map_zmod_p p N (fun _ => (0 : W.M.F)) (s.mk_word p)) ^ 2 ≤ log_bound_expression_lattice_approximation_constructions p r n := by
  classical
  have height_product_bound := cone_scaled_decomposition.from_L (r := r) L
  have h_t := fun e => cone_scaled_decomposition.from_L_with_set (r := r) L hB.1 e
  have h_continuous_3 := cone_scaled_decomposition.measurable_set_measure_bound (r := r) L hB.1
  have extended_node_to_base : ∀ e : ℕ, ∃ v : option_int_type, Odd e → ∀ Z : product_finite_type → Fin (r + 1) → ZMod (p ^ n), uniform_random_variable Z →
      norm_from_origin (cone_family_by_option_int S n (indicator_weighted_function r L.a L.c L.integral_closure_level_bounds B e) Z v) ^ 2 ≤
        inner_product_form (convolution_mixture S L r N ℓ (fun _ => 0) Z s) (cone_family_by_option_int S n (indicator_weighted_function r L.a L.c L.integral_closure_level_bounds B e) Z v) := by
    intro e
    by_cases he : Odd e
    · have hfix : ∀ v ∈ N, stabilizer_of_coloring (fun _ : product_finite_type => ()) ((fun _ => (0 : W.M.F)) v) := fun _ _ g _ => smul_zero_eq_zero_indexed_family_kernel_3 g
      obtain ⟨v, boolean_component_weight⟩ := sieve_bound_existence_lattice_approximation_constructions S hW hn hp hrp L hN ℓ hℓ hB he s
      exact ⟨v, fun _ Z one_point_weighted_sum_probabilistic_independence_bounds => boolean_component_weight Z hfix one_point_weighted_sum_probabilistic_independence_bounds (modular_update_probability.indep_trivial one_point_weighted_sum_probabilistic_independence_bounds.1)⟩
    · exact ⟨s, fun h => absurd h he⟩
  choose u hu' using extended_node_to_base
  refine ⟨u, fun Z one_point_weighted_sum_probabilistic_independence_bounds => ?_⟩
  have hu : ∀ e : ℕ, Odd e → norm_from_origin (cone_family_by_option_int S n (indicator_weighted_function r L.a L.c L.integral_closure_level_bounds B e) Z (u e)) ^ 2 ≤
      inner_product_form (convolution_mixture S L r N ℓ (fun _ => 0) Z s) (cone_family_by_option_int S n (indicator_weighted_function r L.a L.c L.integral_closure_level_bounds B e) Z (u e)) :=
    fun e he => hu' e he Z one_point_weighted_sum_probabilistic_independence_bounds
  rw [mf_triple_convolution, lipschitz_homomorphism_fiber_function.vanishing_of_constant_function N (s.mk_word p), op_zero_right]
  have h_inv_hermitian : MeasurableSet (large_mu_set (L.a : ℝ)) := by
    unfold large_mu_set
    exact measurableSet_le measurable_const measurable_id
  have h_last_component_15 : ∀ e : ℕ, MeasurableSet (exceptional_mu_set (L.a : ℝ) B e) := fun e =>
    (hB.1.diff h_inv_hermitian).inter (measurableSet_lt
      ((by fun_prop : Continuous fun μ : ℝ => |(L.a : ℝ) - e * μ|).measurable)
      ((by fun_prop : Continuous fun μ : ℝ => μ / 3).measurable))
  have h_ineq_bound : MeasurableSet (complement_union_sets (L.a : ℝ) L.lo B) :=
    (h_inv_hermitian.union (Finset.measurableSet_biUnion _ fun e _ => h_last_component_15 e)).compl
  have h_tensor_vanishes : tensor_vanishes_outside_set (large_mu_set (L.a : ℝ)) (tensor_entry_construction r L.a L.b L.c) := by
    intro i j μ hμ
    simp [tensor_entry_construction, Set.indicator, hμ]
  have h_tensor_vanishes_3 : ∀ e, tensor_vanishes_outside_set (exceptional_mu_set (L.a : ℝ) B e) (indicator_weighted_function r L.a L.c L.integral_closure_level_bounds B e) := by
    intro e i j μ hμ
    simp [indicator_weighted_function, Set.indicator, hμ]
  have h_tensor_vanishes_2 : tensor_vanishes_outside_set (complement_union_sets (L.a : ℝ) L.lo B) (complement_indicator_function r L.a L.lo L.b L.c B) := by
    intro i j μ hμ
    simp [complement_indicator_function, Set.indicator, hμ]
  have h_subset_compl : ∀ e, exceptional_mu_set (L.a : ℝ) B e ⊆ (large_mu_set (L.a : ℝ))ᶜ := fun e μ hμ => hμ.1.2
  have h_large_mu_subset : large_mu_set (L.a : ℝ) ⊆ (complement_union_sets (L.a : ℝ) L.lo B)ᶜ := fun μ hμ hr => hr (Or.inl hμ)
  have h_strict_weight_subset : ∀ e ∈ odd_range_filter (L.a : ℝ) L.lo, exceptional_mu_set (L.a : ℝ) B e ⊆ (complement_union_sets (L.a : ℝ) L.lo B)ᶜ :=
    fun e he μ hμ hr => hr (Or.inr (Set.mem_biUnion he hμ))
  have hsq : ∀ {t : mono_data r}, all_satisfy_predicate n t → ∀ v : option_int_type, norm_from_origin (cone_family_by_option_int S n t Z v) ^ 2 = cone_pairing_sum p n t t := by
    intro t ht v
    rw [← norm_sq_eq_sq_norm]
    exact cross_eval_same_residue S ht ht one_point_weighted_sum_probabilistic_independence_bounds v
  have hnorm := cone_scaled_decomposition.squared_sum_upper_bound_with_independence S hW hn hp hrp L hN ℓ hℓ (Z' := fun _ : product_finite_type => ()) (y := fun _ => (0 : W.M.F)) (fun _ _ g _ => smul_zero_eq_zero_indexed_family_kernel_3 g) one_point_weighted_sum_probabilistic_independence_bounds (modular_update_probability.indep_trivial one_point_weighted_sum_probabilistic_independence_bounds.1) hB s
  have h0 : norm_from_origin (fibonacci_map_zmod_p p N (fun _ => (0 : W.M.F)) (s.mk_word p)) ^ 2 = 0 := by
    rw [lipschitz_homomorphism_fiber_function.vanishing_of_constant_function N (s.mk_word p), norm_zero_normed_cone_structure_3]; norm_num
  rw [h0, add_zero] at hnorm
  rw [← hsq height_product_bound s, ← hsq h_continuous_3 s,
    Finset.sum_congr rfl fun e _ => (hsq (h_t e) (u e)).symm] at hnorm
  have h_variance_inequality := cone_scaled_decomposition.main_variance_inequality_cone_scaled_decomposition S hW hn hp hrp L hN ℓ hℓ (Z' := fun _ : product_finite_type => ()) (y := fun _ => (0 : W.M.F)) (fun _ _ g _ => smul_zero_eq_zero_indexed_family_kernel_3 g) one_point_weighted_sum_probabilistic_independence_bounds (modular_update_probability.indep_trivial one_point_weighted_sum_probabilistic_independence_bounds.1) s
  have term_zkykmd := cone_scaled_decomposition.main_energy_inequality_cone_scaled_decomposition S hW hn hp hrp L hN ℓ hℓ (Z' := fun _ : product_finite_type => ()) (y := fun _ => (0 : W.M.F)) (fun _ _ g _ => smul_zero_eq_zero_indexed_family_kernel_3 g) one_point_weighted_sum_probabilistic_independence_bounds (modular_update_probability.indep_trivial one_point_weighted_sum_probabilistic_independence_bounds.1) hB s
  set h := convolution_mixture S L r N ℓ (fun _ => 0) Z s with hh
  set A := cone_family_by_option_int S n (tensor_entry_construction r L.a L.b L.c) Z s with hA
  set X := span_of_finset_pairwise (odd_range_filter L.a L.lo) fun e => cone_family_by_option_int S n (indicator_weighted_function r L.a L.c L.integral_closure_level_bounds B e) Z (u e) with hX
  set C := cone_family_by_option_int S n (complement_indicator_function r L.a L.lo L.b L.c B) Z s with hC
  have h_span_bound : X = 0 ∨ modal_closure_inductive (solution_set_definition S n Z (large_mu_set (L.a : ℝ))ᶜ) X :=
    fold_sum_fiber_bounds.finset_prod_mem_or_zero _ _ fun e _ =>
      ⟨_, u e, h_t e, fold_sum_fiber_bounds.predicate_monotone_sets (h_subset_compl e) (h_tensor_vanishes_3 e), rfl⟩
  have h_mul_le_16 : inner_product_form A X ≤ 0 := by
    rcases h_span_bound with h0 | hw
    · rw [h0, inner_zero_right_normed_cone_structure_3]
    · exact nonpos_under_complement_support S hW hn one_point_weighted_sum_probabilistic_independence_bounds h_inv_hermitian height_product_bound h_tensor_vanishes s hw
  have h_modal : modal_closure_inductive (solution_set_definition S n Z (complement_union_sets (L.a : ℝ) L.lo B)ᶜ) (A ⊞₂ X) := by
    have a_in_complement : A ∈ solution_set_definition S n Z (complement_union_sets (L.a : ℝ) L.lo B)ᶜ :=
      ⟨_, s, height_product_bound, fold_sum_fiber_bounds.predicate_monotone_sets h_large_mu_subset h_tensor_vanishes, rfl⟩
    rcases fold_sum_fiber_bounds.finset_prod_mem_or_zero (G := solution_set_definition S n Z (complement_union_sets (L.a : ℝ) L.lo B)ᶜ)
        (odd_range_filter L.a L.lo) (fun e => cone_family_by_option_int S n (indicator_weighted_function r L.a L.c L.integral_closure_level_bounds B e) Z (u e))
        (fun e he => ⟨_, u e, h_t e, fold_sum_fiber_bounds.predicate_monotone_sets (h_strict_weight_subset e he) (h_tensor_vanishes_3 e), rfl⟩) with h0 | hw
    · rw [← hX] at h0
      rw [h0, op_zero_right]
      exact modal_closure_inductive.pt a_in_complement
    · exact modal_closure_inductive.box (modal_closure_inductive.pt a_in_complement) hw
  have h_inner_nonpos : inner_product_form (A ⊞₂ X) C ≤ 0 := by
    rw [inner_symm_normed_cone_structure]
    exact nonpos_under_complement_support S hW hn one_point_weighted_sum_probabilistic_independence_bounds h_ineq_bound h_continuous_3 h_tensor_vanishes_2 s h_modal
  have h_n_plus_one_x_lt_one : norm_from_origin X ^ 2 = ∑ e ∈ odd_range_filter L.a L.lo, norm_from_origin (cone_family_by_option_int S n (indicator_weighted_function r L.a L.c L.integral_closure_level_bounds B e) Z (u e)) ^ 2 :=
    pythagorean_sum_of_independent_terms S hW hn one_point_weighted_sum_probabilistic_independence_bounds (odd_range_filter L.a L.lo) (fun e => exceptional_mu_set (L.a : ℝ) B e) h_last_component_15
      (fold_sum_fiber_bounds.pairwise_disjoint_fibers _ _ _) (fun e => indicator_weighted_function r L.a L.c L.integral_closure_level_bounds B e) h_t h_tensor_vanishes_3 u
  have nilpotent_approx_bound : norm_from_origin (A ⊞₂ X ⊞₂ C) ^ 2 ≤ norm_from_origin A ^ 2 +
      ∑ e ∈ odd_range_filter L.a L.lo, norm_from_origin (cone_family_by_option_int S n (indicator_weighted_function r L.a L.c L.integral_closure_level_bounds B e) Z (u e)) ^ 2 + norm_from_origin C ^ 2 := by
    rw [norm_sq_expansion (A ⊞₂ X) C, norm_sq_expansion A X, h_n_plus_one_x_lt_one]
    linarith
  have sum_norm_sq_bound : ∑ e ∈ odd_range_filter L.a L.lo, norm_from_origin (cone_family_by_option_int S n (indicator_weighted_function r L.a L.c L.integral_closure_level_bounds B e) Z (u e)) ^ 2 ≤ inner_product_form h X := by
    refine le_trans (Finset.sum_le_sum fun e he => hu e (Finset.mem_filter.1 he).2) ?_
    exact fold_sum_fiber_bounds.finset_sum_le_fold h _ _
  have h_inner_bound : inner_product_form h A + inner_product_form h X + inner_product_form h C ≤ inner_product_form h (A ⊞₂ X ⊞₂ C) := by
    have h1 := additive_pairing h (A ⊞₂ X) C
    have h2 := additive_pairing h A X
    linarith
  have hd : ∀ x x' : W.M.F, dist x x' ^ 2 = norm_from_origin x ^ 2 + norm_from_origin x' ^ 2 - 2 * inner_product_form x x' := by
    intro x x'
    unfold inner_product_form
    ring
  rw [hd]
  linarith

end spectral_character_approximation.lattice_approximation_constructions
