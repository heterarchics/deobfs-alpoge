module
public import Proofs.valuation_truncation_identities
public import Proofs.orthogonal_cone_family
public import Proofs.fiber_uniform_random
public import Proofs.cone_eval_mod_p
public import Proofs.cone_algebra_closure
public import Proofs.cone_inner_product_bound

@[expose] public section

open MeasureTheory Polynomial
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.Filter.cone_sequence_polynomial_identities.convolution_split_bounds

open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.coprime_polynomial_existence spectral_character_approximation.Filter spectral_character_approximation.Filter.admissible_data_probabilistic_independence_bounds

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : zeta_measure_structure D) {r n : ℕ}

theorem sum_preserves_property_convolution_split_bounds {a b : mono_data r} (ha : all_satisfy_predicate n a) (hb : all_satisfy_predicate n b) : all_satisfy_predicate n (a + b) := by
  intro i
  obtain ⟨upper_half_digit, ⟨A, hA⟩, derivation_of_cross_ratio_formula_derivation_elliptic_curve_iden, complex_norm_bound⟩ := ha i
  obtain ⟨reduction_maps_element_into_image, ⟨B, hB⟩, fourier_transform_sum_b_identity, map_to_V⟩ := hb i
  refine ⟨fun m => (upper_half_digit m).add (reduction_maps_element_into_image m), ⟨A + B, fun m μ => add_le_add (hA m μ) (hB m μ)⟩,
    fun m μ => add_le_add (derivation_of_cross_ratio_formula_derivation_elliptic_curve_iden m μ) (fourier_transform_sum_b_identity m μ), fun m hm => ?_⟩
  funext μ
  simp [Pi.add_apply, complex_norm_bound m hm, map_to_V m hm]

theorem single_coordinate_sufficiency {κ : ℕ} {Z : product_finite_type → Fin κ → Fin (r + 1) → ZMod (p ^ n)} (k : Fin κ) {y : W.M.F}
    (h : stabilizer_of_coloring (fun ω => Z ω k) y) : stabilizer_of_coloring Z y :=
  h.mono fun _ _ hω => congrFun hω k

theorem finite_set_convolution_bound {κ : ℕ} {Z : product_finite_type → Fin κ → Fin (r + 1) → ZMod (p ^ n)} (one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable Z)
    {a : mono_data r} (ha : all_satisfy_predicate n a) (s : Finset (Fin κ)) (w : option_int_type) :
    exists_coloring_stabilizer_probabilistic_independence_bounds_3 (span_of_finset_pairwise s fun k => cone_family_by_option_int S n a (fun ω => Z ω k) w) := by
  refine stabilizer_of_coloring.coloring_stabilizer_with_local_implies_exists_coloring_stabilizer ?_ one_point_weighted_sum_probabilistic_independence_bounds.1
  have key : ∀ l : List (Fin κ),
      stabilizer_of_coloring Z ((l.map fun k => cone_family_by_option_int S n a (fun ω => Z ω k) w).foldr (· ⊞₂ ·) 0) := by
    intro l
    induction l with
    | nil => exact fun g _ => smul_zero_eq_zero_indexed_family_kernel_3 g
    | cons k l ih =>
      exact additive_combinatorics_sieve.Cone.cone_closed_under_binary_op (single_coordinate_sufficiency k (cone_eval_is_nonneg S ha (spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.scaled_construction_property_preservation.fiberwise_independent one_point_weighted_sum_probabilistic_independence_bounds k) w)) ih
  exact key s.toList

theorem convolution_split_identity {κ : ℕ} {Z : product_finite_type → Fin κ → Fin (r + 1) → ZMod (p ^ n)} (one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable Z) {a : mono_data r}
    (ha : all_satisfy_predicate n a) (k : Fin κ) (w : option_int_type) :
    cone_product_def S n a Z w = cone_family_by_option_int S n a (fun ω => Z ω k) w ⊞₂
      span_of_finset_pairwise (Finset.univ.erase k) fun k' => cone_family_by_option_int S n a (fun ω => Z ω k') w := by
  classical
  obtain ⟨ℒ, convex_set_exists, hmem, -⟩ := orthogonal_cone_family.existence_of_orthogonal_family_with_parameter S one_point_weighted_sum_probabilistic_independence_bounds w
  unfold cone_product_def
  conv_lhs => rw [← Finset.insert_erase (Finset.mem_univ k)]
  exact additive_combinatorics_sieve.Cone.sub_4.cone_finset_sum_insert convex_set_exists (Finset.notMem_erase k _) fun i _ => hmem a ha i

end spectral_character_approximation.Filter.cone_sequence_polynomial_identities.convolution_split_bounds

namespace spectral_character_approximation.Filter.cone_sequence_polynomial_identities

open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.coprime_polynomial_existence spectral_character_approximation.Filter spectral_character_approximation.Filter.admissible_data_probabilistic_independence_bounds

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : zeta_measure_structure D) {r n : ℕ}

theorem main_inequality_bound_cone_sequence_polynomial_identities (hW : additive_combinatorics_sieve.prime_interval_and_condition_prop) (hp : 7 ≤ p) (hn : 1 ≤ n)
    {κ : ℕ} {Z : product_finite_type → Fin κ → Fin (r + 1) → ZMod (p ^ n)} (one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable Z)
    {f g : (ZMod p)[X]} {e : Fin 3 → ℕ} {t : option_int_type} (h_log_height_bound : coprime_valuation_condition_cone_sequence_polynomial_identities p f g e t)
    {σ : mono_data r} (hσ : all_satisfy_predicate n σ) (h_cov_result : nondecreasing_with_shifted_j p σ)
    (y y₀ : Fin 3 → mono_data r) (hy : ∀ v, all_satisfy_predicate n (y v)) (primitive_recursive_primitive_recursive_approximation_3 : ∀ v, modulus_growth_condition_sieve_constructions p (y v))
    (hy₀ : ∀ v, all_satisfy_predicate n (y₀ v)) (modulus_growth_2 : ∀ v, modulus_growth_condition_sieve_constructions p (y₀ v))
    (sieve_nonzero_cond : ∀ v, approximate_nondecreasing p (fun μ => ((e v : ℝ) * μ).toNNReal) (y v)) (hy0 : ∀ v, e v = 0 → y v = 0) :
    (κ : ℝ) * (∑ v, (cone_pairing_sum p n (y v) σ + cone_pairing_sum_reversed p n (y₀ v) σ) - (max_nat_degree f g : ℝ) * weighted_cone_sum_cone_evaluation_bounds_3 p n σ) ≤
      inner_product_form (fibonacci_map_zmod_p p (three_point_set_sieve_constructions p) (fun x => cone_product_def S n (y (three_point_index p x) + y₀ (three_point_index p x)) Z (Q_to_B (three_point_index p x))) (option_int_type.mk_word p (some 0)))
        (cone_product_def S n σ Z t) := by
  classical
  obtain ⟨hfg, hδ, hfix, ht⟩ := h_log_height_bound
  obtain ⟨z, hz⟩ : ∃ z, z = fibonacci_map_zmod_p p (three_point_set_sieve_constructions p)
      (fun x => cone_product_def S n (y (three_point_index p x) + y₀ (three_point_index p x)) Z (Q_to_B (three_point_index p x))) (option_int_type.mk_word p (some 0)) := ⟨_, rfl⟩
  rw [← hz]
  have h_eval_pair : ∀ v, all_satisfy_predicate n (y v + y₀ v) := fun v => convolution_split_bounds.sum_preserves_property_convolution_split_bounds (hy v) (hy₀ v)
  have h_claim : ∀ k : Fin κ, ∑ v, (cone_pairing_sum p n (y v) σ + cone_pairing_sum_reversed p n (y₀ v) σ) - (max_nat_degree f g : ℝ) * weighted_cone_sum_cone_evaluation_bounds_3 p n σ ≤
      inner_product_form z (cone_family_by_option_int S n σ (fun ω => Z ω k) t) := by
    intro k
    have h_set_eq_2 : uniform_random_variable fun ω => Z ω k := spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.scaled_construction_property_preservation.fiberwise_independent one_point_weighted_sum_probabilistic_independence_bounds k
    have key := main_inequality_bound_coprime_polynomial_existence S hW hn h_set_eq_2 hσ h_cov_result f g hfg hδ (three_point_set_sieve_constructions p) (fun x => e (three_point_index p x))
      (fun x hx hex => by
        have h := hfix (three_point_index p x) hex
        rwa [orthogonal_cone_family.roundtrip_cube_root_on_set hx] at h)
      (fun x => y (three_point_index p x)) (fun x => y₀ (three_point_index p x)) (fun _ => hy _) (fun _ hx => hy0 _ hx)
      (fun _ => hy₀ _) (fun _ => modulus_growth_2 _) (fun x i l μ hμ _ => sieve_nonzero_cond (three_point_index p x) i l μ hμ)
      (orthogonal_cone_family.one_point_zmod_to_int p) (orthogonal_cone_family.one_point_zmod_to_int p) orthogonal_cone_family.one_point_zmod_roundtrip orthogonal_cone_family.one_point_zmod_roundtrip
      (fun _ _ => primitive_recursive_primitive_recursive_approximation_3 _)
      (fun x => span_of_finset_pairwise (Finset.univ.erase k) fun k' =>
        cone_family_by_option_int S n (y (three_point_index p x) + y₀ (three_point_index p x)) (fun ω => Z ω k') (orthogonal_cone_family.one_point_zmod_to_int p x))
      (fun _ => convolution_split_bounds.finite_set_convolution_bound S one_point_weighted_sum_probabilistic_independence_bounds (h_eval_pair _) _ _) (some 0) t ht
    rw [orthogonal_cone_family.sum_reindex_by_cube_root (fun v => cone_pairing_sum p n (y v) σ + cone_pairing_sum_reversed p n (y₀ v) σ)] at key
    refine key.trans (le_of_eq ?_)
    congr 1
    rw [hz]
    apply sum_congr_fun
    intro x hx
    have hnx : orthogonal_cone_family.one_point_zmod_to_int p x = Q_to_B (three_point_index p x) := by
      unfold orthogonal_cone_family.one_point_zmod_to_int
      rw [if_pos hx]
    rw [hnx, convolution_split_bounds.convolution_split_identity S one_point_weighted_sum_probabilistic_independence_bounds (h_eval_pair _) k, cone_eval_additive S (hy _) (hy₀ _) h_set_eq_2]
  calc (κ : ℝ) * (∑ v, (cone_pairing_sum p n (y v) σ + cone_pairing_sum_reversed p n (y₀ v) σ) - (max_nat_degree f g : ℝ) * weighted_cone_sum_cone_evaluation_bounds_3 p n σ)
      = ∑ _k : Fin κ, (∑ v, (cone_pairing_sum p n (y v) σ + cone_pairing_sum_reversed p n (y₀ v) σ) - (max_nat_degree f g : ℝ) * weighted_cone_sum_cone_evaluation_bounds_3 p n σ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ ≤ ∑ k : Fin κ, inner_product_form z (cone_family_by_option_int S n σ (fun ω => Z ω k) t) := Finset.sum_le_sum fun k _ => h_claim k
    _ ≤ inner_product_form z (cone_product_def S n σ Z t) := pairing_finset_sum z Finset.univ fun k => cone_family_by_option_int S n σ (fun ω => Z ω k) t

end spectral_character_approximation.Filter.cone_sequence_polynomial_identities
