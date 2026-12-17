module

public import Proofs.approximation_map_existence_3
public import Proofs.cone_divergence_independence
public import Proofs.power_bound_estimates
public import Proofs.bilinear_integral_bound

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.sieve_data_structure_spectral_character_approximation.cone_approximation_bounds_3
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field spectral_character_approximation.sieve_data_structure_spectral_character_approximation

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : additive_combinatorics_sieve.Field.field_galois_approximation.main_construction_data_additive_combinatorics_sieve L} {sc : sieve_parameter_context} {c : ℕ} {B : ℝ}

theorem cone_eq {p : ℕ} [Fact p.Prime] (hW : prime_interval_and_condition_prop) {lo : ℝ} (hlo : lo ≤ p) {n : ℕ}
    {a b : ℕ → ℝ → ℝ≥0} (ha : ∀ m μ, a m μ ≠ 0 → 1 < μ ∧ μ < lo) (hb : ∀ m μ, b m μ ≠ 0 → 1 < μ ∧ μ < lo) :
    additive_combinatorics_sieve.Cone.cross_sum_p_adic p n a b = weighted_integral_sum_additive_combinatorics_sieve n a b := by
  unfold additive_combinatorics_sieve.Cone.cross_sum_p_adic weighted_integral_sum_additive_combinatorics_sieve
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [support_constraint_identity hW hlo (ha m), support_constraint_identity hW hlo (hb m)]
  unfold entropy_decomposition_determinant.module_map_teichmuller.inner_product_module_map_teichmuller
  refine measure_integral_transform fun μ hμ => ?_
  have h := (ha m μ (by rintro h; simp [h] at hμ))
  exact ⟨h.1, lt_of_lt_of_le h.2 hlo⟩

open Classical in
theorem cone_inner_product_decomposition (w₀ : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) {P : Nat.Primes} (hP : 7 ≤ (P : ℕ)) {n : ℕ} {σ : Type} [Fintype σ]
    {A B : σ → ℕ → ℝ → ℝ≥0} (hA : ∀ α, decreasing_truncated_sequence_prop n (A α)) (hB : ∀ α, decreasing_truncated_sequence_prop n (B α))
    {E : σ → product_finite_type → ZMod ((P : ℕ) ^ n)} (hE : uniform_random_variable fun o α => E α o) :
    inner_product_form (w₀.cone_module_from_family P n A E) (w₀.cone_module_from_family P n B E) = ∑ α, additive_combinatorics_sieve.Cone.cross_sum_p_adic (P : ℕ) n (A α) (B α) := by
  have g_lt_encard : ∀ C : σ → ℕ → ℝ → ℝ≥0, w₀.cone_module_from_family P n C E =
      (w₀.core P).core_morphism_map (additive_combinatorics_sieve.Cone.cone_module_from_family (w₀.sys P hP) n C fun o α => E α o) := fun C => by
    unfold additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve.cone_module_from_family additive_combinatorics_sieve.Cone.cone_module_from_family
    simp only [additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve.parallel_set, dif_pos hP]
    exact (entropy_decomposition_determinant.probabilistic_independence_bounds.embedding_homomorphism_construction.flat_rep_sum_commutes _ _ _ _).symm
  rw [g_lt_encard A, g_lt_encard B, ((w₀.core P).embedding_preserves_gram_and_norm _ _).1]
  exact additive_combinatorics_sieve.Cone.transform_inner_product_formula (w₀.sys P hP) hA hB hE

theorem approximation_error_and_distance_bound {ν : Type} [Fintype ν] [DecidableEq ν] (scale_params_3 : sieve_parameter_context) (h_case : w.supported_by_K_only ≤ scale_params_3.T) (hIn : w.tendsto_to_zero_transverse_tendsto scale_params_3.ω)
    {A A' : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (hA : ∀ i, decreasing_truncated_sequence_prop scale_params_3.n (A i)) (hA' : ∀ i, decreasing_truncated_sequence_prop scale_params_3.n (A' i))
    (hsA : ∀ i k μ, A i k μ ≠ 0 → 1 < μ ∧ μ < scale_params_3.lo) (smooth_affine_space : ∀ i k μ, A' i k μ ≠ 0 → 1 < μ ∧ μ < scale_params_3.lo)
    {V : ν → product_finite_type → 𝓞 L} {x x' : w.W.M.F} (hx : w.good_reduction_element scale_params_3 A V x) (hx' : w.good_reduction_element scale_params_3 A' V x')
    (exists_good_approximation : ∀ P ∈ scale_params_3.ω.S, ∃ E : ν × (L ≃ₐ[ℚ] L) → product_finite_type → ZMod ((P : ℕ) ^ scale_params_3.n), w.evasion_condition_field_sieve_construction_2 P scale_params_3.n scale_params_3.τ E V) :
    0 ≤ ∑ i, weighted_integral_sum_additive_combinatorics_sieve scale_params_3.n (A i) (A i) ∧ 0 ≤ ∑ i, weighted_integral_sum_additive_combinatorics_sieve scale_params_3.n (A' i) (A' i) ∧
    |norm_from_origin x - √(∑ i, weighted_integral_sum_additive_combinatorics_sieve scale_params_3.n (A i) (A i))| ≤ scale_params_3.e ∧
    |norm_from_origin x' - √(∑ i, weighted_integral_sum_additive_combinatorics_sieve scale_params_3.n (A' i) (A' i))| ≤ scale_params_3.e ∧
    0 ≤ ∑ i, (weighted_integral_sum_additive_combinatorics_sieve scale_params_3.n (A i) (A i) + weighted_integral_sum_additive_combinatorics_sieve scale_params_3.n (A' i) (A' i) - 2 * weighted_integral_sum_additive_combinatorics_sieve scale_params_3.n (A i) (A' i)) ∧
    |dist x x' - √(∑ i, (weighted_integral_sum_additive_combinatorics_sieve scale_params_3.n (A i) (A i) + weighted_integral_sum_additive_combinatorics_sieve scale_params_3.n (A' i) (A' i) -
      2 * weighted_integral_sum_additive_combinatorics_sieve scale_params_3.n (A i) (A' i)))| ≤ 15 * scale_params_3.e := by
  classical
  set approximation_height_bounds := ∑ i, weighted_integral_sum_additive_combinatorics_sieve scale_params_3.n (A i) (A i) with h_norm_convergence
  set dyadic_lattice_vanishing := ∑ i, weighted_integral_sum_additive_combinatorics_sieve scale_params_3.n (A' i) (A' i) with hNB
  set nonvanishing_product_condition_index_type := ∑ i, (weighted_integral_sum_additive_combinatorics_sieve scale_params_3.n (A i) (A i) + weighted_integral_sum_additive_combinatorics_sieve scale_params_3.n (A' i) (A' i) -
      2 * weighted_integral_sum_additive_combinatorics_sieve scale_params_3.n (A i) (A' i)) with h_last_hyp_2
  have he := scale_params_3.chain_edge_lengths_positive
  have convex_comb_preserved : ∀ P ∈ scale_params_3.ω.S, ∀ E : ν × (L ≃ₐ[ℚ] L) → product_finite_type → ZMod ((P : ℕ) ^ scale_params_3.n), w.evasion_condition_field_sieve_construction_2 P scale_params_3.n scale_params_3.τ E V →
      norm_from_origin (w.omega_is_good.cone_module_from_family P scale_params_3.n A E) = √approximation_height_bounds ∧ norm_from_origin (w.omega_is_good.cone_module_from_family P scale_params_3.n A' E) = √dyadic_lattice_vanishing ∧
      dist (w.omega_is_good.cone_module_from_family P scale_params_3.n A E) (w.omega_is_good.cone_module_from_family P scale_params_3.n A' E) = √nonvanishing_product_condition_index_type ∧ 0 ≤ approximation_height_bounds ∧ 0 ≤ dyadic_lattice_vanishing ∧ 0 ≤ nonvanishing_product_condition_index_type := by
    intro P hP E hE
    have h7 := scale_params_3.ω.prime_lower_bound_2 P hP
    have hlo : scale_params_3.lo ≤ (P : ℝ) := (scale_params_3.scaled_component_has P hP).1
    have g : ∀ (C C' : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0), (∀ i, decreasing_truncated_sequence_prop scale_params_3.n (C i)) → (∀ i, decreasing_truncated_sequence_prop scale_params_3.n (C' i)) →
        (∀ i k μ, C i k μ ≠ 0 → 1 < μ ∧ μ < scale_params_3.lo) → (∀ i k μ, C' i k μ ≠ 0 → 1 < μ ∧ μ < scale_params_3.lo) →
        inner_product_form (w.omega_is_good.cone_module_from_family P scale_params_3.n C E) (w.omega_is_good.cone_module_from_family P scale_params_3.n C' E) = ∑ i, weighted_integral_sum_additive_combinatorics_sieve scale_params_3.n (C i) (C' i) := by
      intro C C' hC hC' hsC h_extra_18
      rw [cone_inner_product_decomposition w.omega_is_good h7 hC hC' (by convert hE.1)]
      exact Finset.sum_congr rfl fun i _ => cone_eq w.rational_linear_map_integrality hlo (hsC i) (h_extra_18 i)
    have g1 := g A A hA hA hsA hsA
    have g2 := g A' A' hA' hA' smooth_affine_space smooth_affine_space
    have eta2_over_eta3_cubed := g A A' hA hA' hsA smooth_affine_space
    rw [norm_sq_eq_sq_norm, ← h_norm_convergence] at g1
    rw [norm_sq_eq_sq_norm, ← hNB] at g2
    have approx_height_bound : 0 ≤ approximation_height_bounds := g1 ▸ sq_nonneg _
    have h_vanishing_2 : 0 ≤ dyadic_lattice_vanishing := g2 ▸ sq_nonneg _
    have modular_difference_expression_derivative : dist (w.omega_is_good.cone_module_from_family P scale_params_3.n A E) (w.omega_is_good.cone_module_from_family P scale_params_3.n A' E) ^ 2 = nonvanishing_product_condition_index_type := by
      have hip : inner_product_form (w.omega_is_good.cone_module_from_family P scale_params_3.n A E) (w.omega_is_good.cone_module_from_family P scale_params_3.n A' E) =
          (norm_from_origin (w.omega_is_good.cone_module_from_family P scale_params_3.n A E) ^ 2 + norm_from_origin (w.omega_is_good.cone_module_from_family P scale_params_3.n A' E) ^ 2 -
            dist (w.omega_is_good.cone_module_from_family P scale_params_3.n A E) (w.omega_is_good.cone_module_from_family P scale_params_3.n A' E) ^ 2) / 2 := rfl
      rw [h_last_hyp_2, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← h_norm_convergence, ← hNB, ← eta2_over_eta3_cubed, ← g1, ← g2,
        hip]
      ring
    have h_nonvanishing_nonneg : 0 ≤ nonvanishing_product_condition_index_type := modular_difference_expression_derivative ▸ sq_nonneg _
    refine ⟨?_, ?_, ?_, approx_height_bound, h_vanishing_2, h_nonvanishing_nonneg⟩
    · rw [← g1, Real.sqrt_sq (norm_nonneg_normed_cone_structure_3 _)]
    · rw [← g2, Real.sqrt_sq (norm_nonneg_normed_cone_structure_3 _)]
    · rw [← modular_difference_expression_derivative, Real.sqrt_sq dist_nonneg]
  obtain ⟨-, hAx, h_eval_eq_zero⟩ := hx
  obtain ⟨-, h_poly_eval_split, h_third_component_5⟩ := hx'
  have hM2 := prime_weight_structure.weight_exception_sum_bound.and_complexity scale_params_3.ω h_eval_eq_zero h_third_component_5
  obtain ⟨P0, hP0, h_log_height_nonneg_2, h_degree_bound_3⟩ := prime_weight_structure.weight_exception_sum_bound.exists scale_params_3.ω hM2 (by norm_num)
  obtain ⟨schwarz_lemma_monotonicity, h_e_eq_zero⟩ := exists_good_approximation P0 hP0
  obtain ⟨n1, composite_ceil, degree_triple, approx_height_bound, h_vanishing_2, h_nonvanishing_nonneg⟩ := convex_comb_preserved P0 hP0 schwarz_lemma_monotonicity h_e_eq_zero
  have d1 : dist (w.residual_map P0 x) (w.omega_is_good.cone_module_from_family P0 scale_params_3.n A schwarz_lemma_monotonicity) ≤ scale_params_3.e := h_log_height_nonneg_2 schwarz_lemma_monotonicity h_e_eq_zero
  have d2 : dist (w.residual_map P0 x') (w.omega_is_good.cone_module_from_family P0 scale_params_3.n A' schwarz_lemma_monotonicity) ≤ scale_params_3.e := h_degree_bound_3 schwarz_lemma_monotonicity h_e_eq_zero
  have hSp : P0 ∈ w.multiplicative_submultiplicative := hIn hP0
  have r1 : norm_from_origin (w.residual_map P0 x) = norm_from_origin x := (w.projection_preserves_norm_and_component hSp x).2
  have r2 : norm_from_origin (w.residual_map P0 x') = norm_from_origin x' := (w.projection_preserves_norm_and_component hSp x').2
  refine ⟨approx_height_bound, h_vanishing_2, ?_, ?_, h_nonvanishing_nonneg, ?_⟩
  · rw [← r1, ← n1]
    exact (abs_dist_sub_le _ _ 0).trans d1
  · rw [← r2, ← composite_ceil]
    exact (abs_dist_sub_le _ _ 0).trans d2
  · rw [abs_le]
    constructor
    ·
      have h_main_bound_3 := w.dist_bound_via_local_conditions P0 x x'
      have t : dist (w.omega_is_good.cone_module_from_family P0 scale_params_3.n A schwarz_lemma_monotonicity) (w.omega_is_good.cone_module_from_family P0 scale_params_3.n A' schwarz_lemma_monotonicity) ≤
          dist (w.residual_map P0 x) (w.omega_is_good.cone_module_from_family P0 scale_params_3.n A schwarz_lemma_monotonicity) + dist (w.residual_map P0 x) (w.residual_map P0 x') +
            dist (w.residual_map P0 x') (w.omega_is_good.cone_module_from_family P0 scale_params_3.n A' schwarz_lemma_monotonicity) := by
        have := dist_triangle4 (w.omega_is_good.cone_module_from_family P0 scale_params_3.n A schwarz_lemma_monotonicity) (w.residual_map P0 x) (w.residual_map P0 x') (w.omega_is_good.cone_module_from_family P0 scale_params_3.n A' schwarz_lemma_monotonicity)
        rw [dist_comm (w.omega_is_good.cone_module_from_family P0 scale_params_3.n A schwarz_lemma_monotonicity) (w.residual_map P0 x)] at this
        exact this
      rw [degree_triple] at t
      linarith
    ·
      have hM : scale_params_3.ω.weight_exception_sum_bound (1 / 10 + 1 / 10) fun P => dist (w.residual_map P x) (w.residual_map P x') ≤ √nonvanishing_product_condition_index_type + 2 * scale_params_3.e := by
        refine prime_weight_structure.weight_exception_sum_bound.mono scale_params_3.ω hM2 le_rfl fun P hP hPQ => ?_
        obtain ⟨E, hE⟩ := exists_good_approximation P hP
        obtain ⟨-, -, implication_chain_3, -⟩ := convex_comb_preserved P hP E hE
        have e1 : dist (w.residual_map P x) (w.omega_is_good.cone_module_from_family P scale_params_3.n A E) ≤ scale_params_3.e := hPQ.1 E hE
        have e2 : dist (w.residual_map P x') (w.omega_is_good.cone_module_from_family P scale_params_3.n A' E) ≤ scale_params_3.e := hPQ.2 E hE
        have finrank_dual_sum : dist (w.omega_is_good.cone_module_from_family P scale_params_3.n A' E) (w.residual_map P x') ≤ scale_params_3.e := (dist_comm _ _).trans_le e2
        calc dist (w.residual_map P x) (w.residual_map P x')
            ≤ dist (w.residual_map P x) (w.omega_is_good.cone_module_from_family P scale_params_3.n A E) +
                dist (w.omega_is_good.cone_module_from_family P scale_params_3.n A E) (w.omega_is_good.cone_module_from_family P scale_params_3.n A' E) +
                dist (w.omega_is_good.cone_module_from_family P scale_params_3.n A' E) (w.residual_map P x') := dist_triangle4 _ _ _ _
          _ ≤ scale_params_3.e + √nonvanishing_product_condition_index_type + scale_params_3.e := add_le_add (add_le_add e1 implication_chain_3.le) finrank_dual_sum
          _ = √nonvanishing_product_condition_index_type + 2 * scale_params_3.e := by ring
      have := w.distance_transfer_bound scale_params_3 hAx h_poly_eval_split hIn h_case (by norm_num) hM
      linarith

theorem unit_product_sum_simplify (f : (L ≃ₐ[ℚ] L) → ℝ) : ∑ i : Unit × (L ≃ₐ[ℚ] L), f i.2 = ∑ τ, f τ := by
  rw [Fintype.sum_prod_type]
  simp

theorem galois_cardinality_equals_discriminant (w : additive_combinatorics_sieve.Field.field_galois_approximation.main_construction_data_additive_combinatorics_sieve L) : Fintype.card (L ≃ₐ[ℚ] L) = Fintype.card w.D := by
  rw [w.card_D_eq_finrank, ← Nat.card_eq_fintype_card]
  exact IsGalois.card_aut_eq_finrank ℚ L

theorem coefficient_support_and_bound {m : ℕ} {a : bounded_measurable_function L} (norm_inv_two_complex_le_one : 2 ≤ c) (ha : chain_and_tails_property w sc c B m a) :
    (∀ τ, decreasing_truncated_sequence_prop m (a τ)) ∧ (∀ τ k μ, a τ k μ ≠ 0 → 1 < μ ∧ μ < sc.lo) ∧
      automorphism_family_distance m a a ≤ Fintype.card w.D * sc.T := by
  obtain ⟨-, hmn, g, ⟨⟨-, hW⟩, -⟩, -, h_main_implication_2⟩ := ha
  have hTY : sc.T ≤ sc.Y := additive_combinatorics_sieve.power_and_inverse_bounds.T_le_Y hW (by omega)
  obtain ⟨hK1, hK, h_bound_122, hlo, -⟩ := hW
  have hT := sc.sc_T_lower_bound
  have analytic_approx : (1 : ℝ) ≤ sc.T := by linarith
  have one_le_exp_beta : (1 : ℝ) ≤ g.β := (one_le_pow₀ analytic_approx).trans h_bound_122
  have beta_in_t : (1 : ℝ) < g.β * sc.T := by nlinarith
  have hlt : g.β * sc.T < sc.lo := by
    have h2 : g.β * sc.T < (g.β * sc.T) ^ 2 := by nlinarith
    exact h2.trans_le ((pow_le_pow_right₀ beta_in_t.le norm_inv_two_complex_le_one).trans hlo)
  refine ⟨fun τ => (h_main_implication_2 τ).1, fun τ => additive_combinatorics_sieve.power_and_inverse_bounds.nonzero_coeff_index_bounds_power_and_inverse_bounds (h_main_implication_2 τ).2.1 one_le_exp_beta hK hlt, ?_⟩
  have k_eta_bound_2 : (g.K : ℝ) * g.η ≤ Real.log sc.T := by
    rw [← Real.log_exp ((g.K : ℝ) * g.η)]
    exact Real.log_le_log (Real.exp_pos _) hK
  have h_log_y_eq : 0 ≤ Real.log sc.Y := Real.log_nonneg (by linarith)
  have h_applied_8 : (m : ℝ) * ((g.K : ℝ) * g.η) ≤ sc.T := by
    calc (m : ℝ) * ((g.K : ℝ) * g.η) ≤ (m : ℝ) * Real.log sc.Y :=
          mul_le_mul_of_nonneg_left (k_eta_bound_2.trans (Real.log_le_log (by linarith) hTY)) (Nat.cast_nonneg _)
      _ ≤ (sc.n : ℝ) * Real.log sc.Y := mul_le_mul_of_nonneg_right (by exact_mod_cast hmn) h_log_y_eq
      _ ≤ sc.T := sc.log_bound_34
  unfold automorphism_family_distance
  calc ∑ τ, weighted_integral_sum_additive_combinatorics_sieve m (a τ) (a τ) ≤ ∑ alg_hom : L ≃ₐ[ℚ] L, sc.T := Finset.sum_le_sum fun τ _ =>
        (additive_combinatorics_sieve.bilinear_form_bound_additive_combinatorics_sieve_3 (h_main_implication_2 τ).2.1 (h_main_implication_2 τ).2.2 (h_main_implication_2 τ).1.1).trans h_applied_8
    _ = Fintype.card w.D * sc.T := by rw [Finset.sum_const, Finset.card_univ, galois_cardinality_equals_discriminant w, nsmul_eq_mul]

theorem sieve_point_approximation_and_distance (R : sieve_data_structure_spectral_character_approximation w sc c B) {m q : ℕ} [NeZero q] {a a' : bounded_measurable_function L} (hc : 1 ≤ c) (norm_inv_two_complex_le_one : 2 ≤ c)
    (ha : chain_and_tails_property w sc c B m a) (ha' : chain_and_tails_property w sc c B m a') (hq : is_admissible_packing w sc m q) {X : product_finite_type → vec_mod_q w.D q} (hX : uniform_random_variable X) :
    0 ≤ automorphism_family_distance m a a ∧ automorphism_family_distance m a a ≤ Fintype.card w.D * sc.T ∧ 0 ≤ automorphism_family_distance m a' a' ∧
      automorphism_family_distance m a' a' ≤ Fintype.card w.D * sc.T ∧
      |norm_from_origin (R.sieve_map_definition a q X) - √(automorphism_family_distance m a a)| ≤ sc.e ∧ |norm_from_origin (R.sieve_map_definition a' q X) - √(automorphism_family_distance m a' a')| ≤ sc.e ∧
      0 ≤ energy_form m a a' ∧ |dist (R.sieve_map_definition a q X) (R.sieve_map_definition a' q X) - √(energy_form m a a')| ≤ 15 * sc.e := by
  obtain ⟨h_case, hIn, hn⟩ := approximation_map_existence.std_consequences ha
  obtain ⟨hst, homogeneous_submodule_as_span, hg⟩ := coefficient_support_and_bound norm_inv_two_complex_le_one ha
  obtain ⟨hst', lin_indep_bound, hg'⟩ := coefficient_support_and_bound norm_inv_two_complex_le_one ha'
  have hx := approximation_map_existence.main_approximation_existence_approximation_map_existence_2 R ha hq hX
  have hx' := approximation_map_existence.main_approximation_existence_approximation_map_existence_2 R ha' hq hX
  have exists_good_approximation : ∀ P ∈ (sieve_parameter_context.depth sc m).ω.S, ∃ E : Unit × (L ≃ₐ[ℚ] L) → product_finite_type → ZMod ((P : ℕ) ^ (sieve_parameter_context.depth sc m).n),
      w.evasion_condition_field_sieve_construction_2 P (sieve_parameter_context.depth sc m).n (sieve_parameter_context.depth sc m).τ E (fun _ => w.twisted_module_map 1 X) := by
    intro P hP
    have h := approximation_map_existence.exists_error_correction hc ha hq hX P hP
    rw [← hn] at h
    obtain ⟨E, fourier_parity, implies_euclidean_plane⟩ := h
    exact ⟨E, fourier_parity, fun α τ' => (implies_euclidean_plane α τ').trans (show sc.τ / 4 ≤ sc.τ by linarith [sc.tau_positive_2])⟩
  have hA : ∀ i : Unit × (L ≃ₐ[ℚ] L), decreasing_truncated_sequence_prop (sieve_parameter_context.depth sc m).n (a i.2) := fun i => by rw [hn]; exact hst i.2
  have hA' : ∀ i : Unit × (L ≃ₐ[ℚ] L), decreasing_truncated_sequence_prop (sieve_parameter_context.depth sc m).n (a' i.2) := fun i => by rw [hn]; exact hst' i.2
  obtain ⟨h1, h2, h3, h4, h5, reduction_coordinate_height_dichotomy⟩ := approximation_error_and_distance_bound (sieve_parameter_context.depth sc m) h_case hIn hA hA' (fun i => homogeneous_submodule_as_span i.2)
    (fun i => lin_indep_bound i.2) hx hx' exists_good_approximation
  have eA : ∑ i : Unit × (L ≃ₐ[ℚ] L), weighted_integral_sum_additive_combinatorics_sieve (sieve_parameter_context.depth sc m).n (a i.2) (a i.2) = automorphism_family_distance m a a := by
    rw [hn, unit_product_sum_simplify (fun τ => weighted_integral_sum_additive_combinatorics_sieve m (a τ) (a τ))]; rfl
  have bound_via_sequence_A : ∑ i : Unit × (L ≃ₐ[ℚ] L), weighted_integral_sum_additive_combinatorics_sieve (sieve_parameter_context.depth sc m).n (a' i.2) (a' i.2) = automorphism_family_distance m a' a' := by
    rw [hn, unit_product_sum_simplify (fun τ => weighted_integral_sum_additive_combinatorics_sieve m (a' τ) (a' τ))]; rfl
  have scaled_product_param : ∑ i : Unit × (L ≃ₐ[ℚ] L), (weighted_integral_sum_additive_combinatorics_sieve (sieve_parameter_context.depth sc m).n (a i.2) (a i.2) +
      weighted_integral_sum_additive_combinatorics_sieve (sieve_parameter_context.depth sc m).n (a' i.2) (a' i.2) - 2 * weighted_integral_sum_additive_combinatorics_sieve (sieve_parameter_context.depth sc m).n (a i.2) (a' i.2)) =
      energy_form m a a' := by
    rw [hn, unit_product_sum_simplify (fun τ => weighted_integral_sum_additive_combinatorics_sieve m (a τ) (a τ) + weighted_integral_sum_additive_combinatorics_sieve m (a' τ) (a' τ) -
      2 * weighted_integral_sum_additive_combinatorics_sieve m (a τ) (a' τ))]
    unfold energy_form automorphism_family_distance
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]
  rw [eA] at h1 h3
  rw [bound_via_sequence_A] at h2 h4
  rw [scaled_product_param] at h5 reduction_coordinate_height_dichotomy
  exact ⟨h1, hg, h2, hg', h3, h4, h5, reduction_coordinate_height_dichotomy⟩

theorem square_approximation_error_bound {u N e T : ℝ} (hu : 0 ≤ u) (h : |u - √N| ≤ e) (hN : 0 ≤ N) (h_meet_step : N ≤ T ^ 2 / 4) (he : 0 ≤ e)
    (he1 : e ≤ 1) (hT : 100 ≤ T) : |u ^ 2 - N| ≤ e * (T + 1) := by
  have hs : √N ≤ T / 2 := by
    rw [Real.sqrt_le_left (by linarith)]
    linarith
  have hs0 := Real.sqrt_nonneg N
  have hsq := Real.sq_sqrt hN
  rw [abs_le] at h ⊢
  obtain ⟨h1, h2⟩ := h
  have hfac : u ^ 2 - N = (u - √N) * (u + √N) := by linear_combination hsq
  rw [hfac]
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left h2 (add_nonneg hu hs0)]

theorem discriminant_lower_bound_from_T {m : ℕ} {a : bounded_measurable_function L} (ha : chain_and_tails_property w sc c B m a) : 4 * (Fintype.card w.D : ℝ) ≤ sc.T := by
  obtain ⟨-, -, g, ⟨-, -, -, supported_by_k_3⟩, -, -⟩ := ha
  have hdc : (Fintype.card w.D : ℝ) ≤ w.supported_by_K_only := w.card_D_le_bound
  have hT := sc.sc_T_lower_bound
  rcases le_or_gt w.supported_by_K_only 25 with h | h
  · linarith
  · have h2 : w.supported_by_K_only ^ 2 ≤ w.supported_by_K_only ^ 10 := pow_le_pow_right₀ (by linarith) (by norm_num)
    nlinarith

theorem norm_and_distance_bounds_for_embeddings (R : sieve_data_structure_spectral_character_approximation w sc c B) {m q : ℕ} [NeZero q] {a a' : bounded_measurable_function L} (hc : 1 ≤ c) (norm_inv_two_complex_le_one : 2 ≤ c)
    (ha : chain_and_tails_property w sc c B m a) (ha' : chain_and_tails_property w sc c B m a') (hq : is_admissible_packing w sc m q) {X : product_finite_type → vec_mod_q w.D q} (hX : uniform_random_variable X) :
    |norm_from_origin (R.sieve_map_definition a q X) ^ 2 - automorphism_family_distance m a a| ≤ sc.e * (sc.T + 1) ∧
      |norm_from_origin (R.sieve_map_definition a' q X) ^ 2 - automorphism_family_distance m a' a'| ≤ sc.e * (sc.T + 1) ∧
      |dist (R.sieve_map_definition a q X) (R.sieve_map_definition a' q X) ^ 2 - energy_form m a a'| ≤ 15 * sc.e * (2 * sc.T + 3) ∧
      dist (R.sieve_map_definition a q X) (R.sieve_map_definition a' q X) ≤ √(energy_form m a a') + 15 * sc.e ∧ automorphism_family_distance m a a ≤ Fintype.card w.D * sc.T := by
  obtain ⟨g_at_base, seq_q_param_toM, h_g_exists_2, h_seq_param, n1, composite_ceil, d0, d1⟩ := sieve_point_approximation_and_distance R hc norm_inv_two_complex_le_one ha ha' hq hX
  have h4 := discriminant_lower_bound_from_T ha
  have hT := sc.sc_T_lower_bound
  have he := sc.chain_edge_lengths_positive
  have he1 : sc.e ≤ 1 / 100 := sc.epsilon_le_one_over_hundred
  have h_norm_convergence : automorphism_family_distance m a a ≤ sc.T ^ 2 / 4 := by nlinarith
  have hNB : automorphism_family_distance m a' a' ≤ sc.T ^ 2 / 4 := by nlinarith
  have s1 := square_approximation_error_bound (norm_nonneg_normed_cone_structure_3 _) n1 g_at_base h_norm_convergence he.le (by linarith) hT
  have s2 := square_approximation_error_bound (norm_nonneg_normed_cone_structure_3 _) composite_ceil h_g_exists_2 hNB he.le (by linarith) hT
  have hsA : √(automorphism_family_distance m a a) ≤ sc.T / 2 := by rw [Real.sqrt_le_left (by linarith)]; linarith
  have hsB : √(automorphism_family_distance m a' a') ≤ sc.T / 2 := by rw [Real.sqrt_le_left (by linarith)]; linarith
  have distance_triangle_ineq : dist (R.sieve_map_definition a q X) (R.sieve_map_definition a' q X) ≤ norm_from_origin (R.sieve_map_definition a q X) + norm_from_origin (R.sieve_map_definition a' q X) := by
    have := dist_triangle (R.sieve_map_definition a q X) 0 (R.sieve_map_definition a' q X)
    rw [dist_comm 0 (R.sieve_map_definition a' q X)] at this
    exact this
  rw [abs_le] at n1 composite_ceil d1
  have h_pow_2 : √(energy_form m a a') ≤ sc.T + 1 := by linarith
  have h_last_hyp_2 : energy_form m a a' ≤ (2 * sc.T + 2) ^ 2 / 4 := by
    calc energy_form m a a' = √(energy_form m a a') ^ 2 := (Real.sq_sqrt d0).symm
      _ ≤ (sc.T + 1) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h_pow_2 2
      _ = (2 * sc.T + 2) ^ 2 / 4 := by ring
  have main_theorem_chain_2_main_implication_chains := square_approximation_error_bound dist_nonneg (abs_le.2 d1) d0 h_last_hyp_2 (by linarith) (by linarith) (by linarith)
  refine ⟨s1, s2, ?_, by linarith, seq_q_param_toM⟩
  calc |dist (R.sieve_map_definition a q X) (R.sieve_map_definition a' q X) ^ 2 - energy_form m a a'| ≤ 15 * sc.e * (2 * sc.T + 2 + 1) := main_theorem_chain_2_main_implication_chains
    _ = 15 * sc.e * (2 * sc.T + 3) := by ring

theorem resultant_difference_bound (R : sieve_data_structure_spectral_character_approximation w sc c B) {m q : ℕ} [NeZero q] {a a' : bounded_measurable_function L} (hc : 1 ≤ c)
    (norm_inv_two_complex_le_one : 2 ≤ c) (ha : chain_and_tails_property w sc c B m a) (ha' : chain_and_tails_property w sc c B m a') (hq : is_admissible_packing w sc m q) {X : product_finite_type → vec_mod_q w.D q}
    (hX : uniform_random_variable X) : |inner_product_form (R.sieve_map_definition a q X) (R.sieve_map_definition a' q X) - automorphism_family_distance m a a'| ≤ sc.e * sc.T ^ 2 := by
  obtain ⟨s1, s2, main_theorem_chain_2_main_implication_chains, -, -⟩ := norm_and_distance_bounds_for_embeddings R hc norm_inv_two_complex_le_one ha ha' hq hX
  have hT := sc.sc_T_lower_bound
  have he := sc.chain_edge_lengths_positive
  have hip : inner_product_form (R.sieve_map_definition a q X) (R.sieve_map_definition a' q X) = (norm_from_origin (R.sieve_map_definition a q X) ^ 2 + norm_from_origin (R.sieve_map_definition a' q X) ^ 2 -
      dist (R.sieve_map_definition a q X) (R.sieve_map_definition a' q X) ^ 2) / 2 := rfl
  have hG : automorphism_family_distance m a a' = (automorphism_family_distance m a a + automorphism_family_distance m a' a' - energy_form m a a') / 2 := by unfold energy_form; ring
  rw [hip, hG]
  rw [abs_le] at s1 s2 main_theorem_chain_2_main_implication_chains ⊢
  have norm_inv_two_rat_le_one : 16 * sc.T + 24 ≤ sc.T ^ 2 := by nlinarith
  have hk := mul_le_mul_of_nonneg_left norm_inv_two_rat_le_one he.le
  constructor <;> nlinarith

theorem norm_sq_bound_single (R : sieve_data_structure_spectral_character_approximation w sc c B) {m q : ℕ} [NeZero q] {a : bounded_measurable_function L} (hc : 1 ≤ c) (norm_inv_two_complex_le_one : 2 ≤ c)
    (ha : chain_and_tails_property w sc c B m a) (hq : is_admissible_packing w sc m q) {X : product_finite_type → vec_mod_q w.D q} (hX : uniform_random_variable X) :
    norm_from_origin (R.sieve_map_definition a q X) ^ 2 ≤ 2 * Fintype.card w.D * sc.T := by
  obtain ⟨s1, -, -, -, seq_q_param_toM⟩ := norm_and_distance_bounds_for_embeddings R hc norm_inv_two_complex_le_one ha ha hq hX
  have hT := sc.sc_T_lower_bound
  have he := sc.chain_edge_lengths_positive
  have h_ramification_tower : sc.e * sc.T ≤ 1 := by
    have := mul_le_mul_of_nonneg_right sc.linear_log_cubic_bound (by linarith : (0 : ℝ) ≤ sc.T)
    rwa [div_mul_cancel₀ 1 (by linarith)] at this
  have he1 : sc.e ≤ 1 / 100 := sc.epsilon_le_one_over_hundred
  have moller_column_decomposition : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.card_D_at_least_one
  rw [abs_le] at s1
  nlinarith

theorem dist_xi_zeta_bound (R : sieve_data_structure_spectral_character_approximation w sc c B) {m q : ℕ} [NeZero q] {a a' : bounded_measurable_function L} (hc : 1 ≤ c) (norm_inv_two_complex_le_one : 2 ≤ c)
    (ha : chain_and_tails_property w sc c B m a) (ha' : chain_and_tails_property w sc c B m a') (hq : is_admissible_packing w sc m q) {X : product_finite_type → vec_mod_q w.D q}
    (hX : uniform_random_variable X) : dist (R.sieve_map_definition a q X) (R.sieve_map_definition a' q X) ^ 2 ≤ energy_form m a a' + sc.e * sc.T ^ 2 := by
  obtain ⟨-, -, main_theorem_chain_2_main_implication_chains, -, -⟩ := norm_and_distance_bounds_for_embeddings R hc norm_inv_two_complex_le_one ha ha' hq hX
  have hT := sc.sc_T_lower_bound
  have he := sc.chain_edge_lengths_positive
  have norm_inv_two_rat_le_one : 30 * sc.T + 45 ≤ sc.T ^ 2 := by nlinarith
  have hk := mul_le_mul_of_nonneg_left norm_inv_two_rat_le_one he.le
  rw [abs_le] at main_theorem_chain_2_main_implication_chains
  nlinarith

theorem dist_bound_two_elements (R : sieve_data_structure_spectral_character_approximation w sc c B) {m q : ℕ} [NeZero q] {a a' : bounded_measurable_function L} (hc : 1 ≤ c) (norm_inv_two_complex_le_one : 2 ≤ c)
    (ha : chain_and_tails_property w sc c B m a) (ha' : chain_and_tails_property w sc c B m a') (hq : is_admissible_packing w sc m q) {X : product_finite_type → vec_mod_q w.D q}
    (hX : uniform_random_variable X) : dist (R.sieve_map_definition a q X) (R.sieve_map_definition a' q X) ≤ √(energy_form m a a') + sc.e * sc.T ^ 2 := by
  obtain ⟨-, -, -, main_theorem_chain_3_main_implication_chains, -⟩ := norm_and_distance_bounds_for_embeddings R hc norm_inv_two_complex_le_one ha ha' hq hX
  have hT := sc.sc_T_lower_bound
  have he := sc.chain_edge_lengths_positive
  have norm_inv_two_rat_le_one : 15 ≤ sc.T ^ 2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left norm_inv_two_rat_le_one he.le]

end spectral_character_approximation.sieve_data_structure_spectral_character_approximation.cone_approximation_bounds_3
