module
public import Proofs.approximation_data_reindex
public import Proofs.isometry_gauge_bounds
public import Proofs.averaged_lower_bound

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.cone_evaluation_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} {r n : ℕ}

structure approximation_data_structure_cone_evaluation_bounds_3_3 (S : zeta_measure_structure D) (n : ℕ) (σ : mono_data r) (Z : product_finite_type → Fin (r + 1) → ZMod (p ^ n)) {J : Type}
    (y : J → mono_data r) (δ : ℝ) where
  η : linear_recurrence_and_polynomial_bounds p W.M
  property_2 : η.martingale_integrable
  stabilizer_fixed_point_5 : ∀ s : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p), stabilizer_of_coloring Z (η.support_pair s)
  h_support_dist : ∀ v : option_int_type, dist (η.support_pair (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p (v.mk_word p))) (cone_family_by_option_int S n σ Z v) ≤ δ
  pos : ∀ u : W.M.F, exists_coloring_stabilizer_probabilistic_independence_bounds_3 u → 0 ≤ inner_product_form (martingale_type_via_monotone_linear_growth.c_of_sub_eval _ u) η
  neg : ∀ B : partition_block, -cone_self_pairing_sum p n σ - δ ≤ inner_product_form (martingale_type_via_monotone_linear_growth.c_of_sub_eval _ (B.tag_negate W)) η
  error_bound_ratio : η.sup_value ≤ weighted_cone_sum_cone_evaluation_bounds_3 p n σ + δ
  gen : ∀ j, modulus_growth_condition_sieve_constructions p (y j) → ∀ v : option_int_type, cone_pairing_sum_reversed p n (y j) σ - δ ≤ inner_product_form (martingale_type_via_monotone_linear_growth.c_of_sub_eval _ (cone_family_by_option_int S n (y j) Z v)) η
  con : ∀ j, (∀ (i : Fin r) (l : ℕ), ∀ μ ∈ open_interval_one_to_p p, (∃ i' l', σ i' l' μ ≠ 0) →
      y j i.castSucc l μ ≤ y j i.succ l μ + μ.toNNReal) →
    ∀ v : option_int_type, (v = none → modulus_growth_condition_sieve_constructions p (y j)) →
      cone_pairing_sum p n (y j) σ - δ ≤ martingale_type_via_monotone_linear_growth.lipschitz_extension (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p (v.mk_word p)) (cone_family_by_option_int S n (y j) Z v) η

variable (S : zeta_measure_structure D) {Z : product_finite_type → Fin (r + 1) → ZMod (p ^ n)} {σ : mono_data r}

def approximation_data_structure_cone_evaluation_bounds_3_3.approximation_data_to_bundle {J : Type} {y : J → mono_data r} {δ : ℝ} (c : approximation_data_structure_cone_evaluation_bounds_3_2 S n σ Z y δ) :
    approximation_data_structure_cone_evaluation_bounds_3_3 S n σ Z y δ :=
  ⟨c.η, c.property_2, c.stabilizer_fixed_point_5, c.h_support_dist, c.pos, c.neg, c.error_bound_ratio, c.gen, c.con⟩

theorem approximation_data_nonempty (hW : additive_combinatorics_sieve.prime_interval_and_condition_prop) (hn : 1 ≤ n) (one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable Z) (hσ : all_satisfy_predicate n σ)
    (h_cov_result : nondecreasing_with_shifted_j p σ) {J : Type} [Fintype J] (y : J → mono_data r) (hy : ∀ j, all_satisfy_predicate n (y j)) {δ : ℝ}
    (hδ : 0 < δ) : Nonempty (approximation_data_structure_cone_evaluation_bounds_3_3 S n σ Z y δ) := by
  exact (binomial_matrix_interpolation_properties.nonempty_approximation_set S hW hn one_point_weighted_sum_probabilistic_independence_bounds hσ h_cov_result y hy hδ).map (approximation_data_structure_cone_evaluation_bounds_3_3.approximation_data_to_bundle S)

theorem sum_lower_bound_approximation_cone_evaluation_bounds_3 (hW : additive_combinatorics_sieve.prime_interval_and_condition_prop) (hn : 1 ≤ n) (one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable Z) (hσ : all_satisfy_predicate n σ)
    (h_cov_result : nondecreasing_with_shifted_j p σ) (N : Finset (OnePoint (ZMod p))) (y y₀ : OnePoint (ZMod p) → mono_data r)
    (hy : ∀ v, all_satisfy_predicate n (y v)) (hy₀ : ∀ v, all_satisfy_predicate n (y₀ v)) (modulus_growth_2 : ∀ v, modulus_growth_condition_sieve_constructions p (y₀ v))
    (sieve_nonzero_cond : ∀ v (i : Fin r) (l : ℕ), ∀ μ ∈ open_interval_one_to_p p, (∃ i' l', σ i' l' μ ≠ 0) →
      y v i.castSucc l μ ≤ y v i.succ l μ + μ.toNNReal)
    (ℓ h_prime : OnePoint (ZMod p) → option_int_type) (hℓ : ∀ v, (ℓ v).mk_word p = v) (ell_i0_ne_zero : ∀ v, (h_prime v).mk_word p = v)
    (h_modulus_growth_3 : ∀ v, ℓ v = none → modulus_growth_condition_sieve_constructions p (y v)) (u : OnePoint (ZMod p) → W.M.F) (hu : ∀ v, exists_coloring_stabilizer_probabilistic_independence_bounds_3 (u v))
    (s : option_int_type) :
    ∑ v ∈ N, (cone_pairing_sum p n (y v) σ + cone_pairing_sum_reversed p n (y₀ v) σ) - weighted_cone_sum_cone_evaluation_bounds_3 p n σ ≤
      inner_product_form (fibonacci_map_zmod_p p N (fun v => cone_family_by_option_int S n (y v) Z (ℓ v) ⊞₂ cone_family_by_option_int S n (y₀ v) Z (h_prime v) ⊞₂ u v) (s.mk_word p))
        (cone_family_by_option_int S n σ Z s) := by
  classical
  set z : OnePoint (ZMod p) → W.M.F :=
    fun v => cone_family_by_option_int S n (y v) Z (ℓ v) ⊞₂ cone_family_by_option_int S n (y₀ v) Z (h_prime v) ⊞₂ u v with hz
  set L : ℝ := ∑ v ∈ N, (cone_pairing_sum p n (y v) σ + cone_pairing_sum_reversed p n (y₀ v) σ) - weighted_cone_sum_cone_evaluation_bounds_3 p n σ with hL
  set hh : W.M.F := fibonacci_map_zmod_p p N z (s.mk_word p) with h_shifted_eval
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hK : 0 < 2 * (N.card : ℝ) + 1 + norm_from_origin hh := by
    have := norm_nonneg_normed_cone_structure_3 hh; have := (Nat.cast_nonneg N.card : (0 : ℝ) ≤ N.card); linarith
  set δ : ℝ := ε / (2 * (N.card : ℝ) + 1 + norm_from_origin hh) with h_det_eq_6
  have hδ : 0 < δ := div_pos hε hK
  have h_symplectic_hypothesis : (2 * (N.card : ℝ) + 1 + norm_from_origin hh) * δ = ε := by
    rw [h_det_eq_6]; field_simp
  let indexed_scalar_family : OnePoint (ZMod p) ⊕ OnePoint (ZMod p) → mono_data r := Sum.elim y y₀
  have h_eval_pair : ∀ j, all_satisfy_predicate n (indexed_scalar_family j) := by
    rintro (v | v)
    · exact hy v
    · exact hy₀ v
  obtain ⟨c⟩ := approximation_data_nonempty S hW hn one_point_weighted_sum_probabilistic_independence_bounds hσ h_cov_result indexed_scalar_family h_eval_pair hδ
  have hinj : Function.Injective (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p) := (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p).injective
  set N' : Finset (OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) := N.map (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p) with hN'
  set z' : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) → W.M.F := fun w => z (Function.invFun (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p) w) with hz'
  have z_decomposition : ∀ v, z' (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p v) = z v := fun v => by
    simp only [hz']
    rw [Function.leftInverse_invFun hinj v]
  have extended_node_to_base : ∀ v ∈ N, cone_pairing_sum p n (y v) σ + cone_pairing_sum_reversed p n (y₀ v) σ - 2 * δ ≤
      martingale_type_via_monotone_linear_growth.lipschitz_extension (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p v) (z v) c.η := by
    intro v _
    have h1 := c.con (Sum.inl v) (sieve_nonzero_cond v) (ℓ v) (h_modulus_growth_3 v)
    have h2 := c.gen (Sum.inr v) (modulus_growth_2 v) (h_prime v)
    have h3 := c.pos (u v) (hu v)
    rw [hℓ v] at h1
    have h4 := martingale_type_via_monotone_linear_growth.height_subadditivity_limit (ξ := c.η) (s := onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p v) (z := cone_family_by_option_int S n (y v) Z (ℓ v))
      (z' := cone_family_by_option_int S n (y₀ v) Z (h_prime v))
    have h5 := martingale_type_via_monotone_linear_growth.height_subadditivity_limit (ξ := c.η) (s := onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p v)
      (z := cone_family_by_option_int S n (y v) Z (ℓ v) ⊞₂ cone_family_by_option_int S n (y₀ v) Z (h_prime v)) (z' := u v)
    simp only [indexed_scalar_family, Sum.elim_inl, Sum.elim_inr] at h1 h2
    simp only [hz]
    linarith
  have algebraic_input : L - (2 * (N.card : ℝ) + 1) * δ ≤ martingale_type_via_monotone_linear_growth.divisibility_relation N' z' c.η := by
    have hsum : ∑ v ∈ N, (cone_pairing_sum p n (y v) σ + cone_pairing_sum_reversed p n (y₀ v) σ - 2 * δ) ≤
        ∑ v ∈ N, martingale_type_via_monotone_linear_growth.lipschitz_extension (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p v) (z v) c.η := Finset.sum_le_sum extended_node_to_base
    have h_sigma_eval_sub : martingale_type_via_monotone_linear_growth.divisibility_relation N' z' c.η = ∑ v ∈ N, martingale_type_via_monotone_linear_growth.lipschitz_extension (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p v) (z v) c.η - c.η.sup_value := by
      simp only [martingale_type_via_monotone_linear_growth.divisibility_relation, hN', Finset.sum_map, z_decomposition]
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at hsum
    have main_theorem_assembly_3 := c.error_bound_ratio
    rw [h_sigma_eval_sub, hL]
    linarith
  have hle := (limit_satisfies_property p N' z').le c.η c.property_2
  have last_component_7 := martingale_type_via_monotone_linear_growth.inner_product_monotone_under_evaluation (ξ := c.η) (η := complex_place_gaussian_factor p N' z') (s := onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p (s.mk_word p))
  have hCf : (complex_place_gaussian_factor p N' z').support_pair (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p (s.mk_word p)) = hh := by
    rw [limit_component_identity]; rfl
  rw [hCf] at last_component_7
  have box_extension_bound := c.h_support_dist s
  have hlip := cross_inner_product_approx hh (c.η.support_pair (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p (s.mk_word p))) (cone_family_by_option_int S n σ Z s)
  rw [inner_symm_normed_cone_structure hh, inner_symm_normed_cone_structure hh] at hlip
  have h_abs_le_lower_2 := (abs_le.1 hlip).2
  have hm : norm_from_origin hh * dist (c.η.support_pair (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p (s.mk_word p))) (cone_family_by_option_int S n σ Z s) ≤ norm_from_origin hh * δ :=
    mul_le_mul_of_nonneg_left box_extension_bound (norm_nonneg_normed_cone_structure_3 _)
  rw [inner_symm_normed_cone_structure]
  nlinarith [h_symplectic_hypothesis]


theorem average_approximation_bound (hW : additive_combinatorics_sieve.prime_interval_and_condition_prop) (hn : 1 ≤ n) (one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable Z) (hσ : all_satisfy_predicate n σ)
    (h_cov_result : nondecreasing_with_shifted_j p σ) {g : ℝ} (hg : 1 ≤ g) (h_card_mul_bound : approximate_nondecreasing p (fun μ => (g * μ).toNNReal) σ)
    {J : Type} [Fintype J] (y : J → mono_data r) (hy : ∀ j, all_satisfy_predicate n (y j)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ c : approximation_data_structure_cone_evaluation_bounds_3_3 S n σ Z y δ, ∀ u : W.M.F,
      (p : ℝ)⁻¹ * ∑ v ∈ Finset.range p, inner_product_form u (cone_with_integer_shift S n σ Z v) -
          norm_from_origin u * (√(2 * g * weighted_cone_sum_cone_evaluation_bounds_3 p n σ / p) + δ) ≤ inner_product_form (martingale_type_via_monotone_linear_growth.c_of_sub_eval _ u) c.η := by
  classical
  have pow_g_plus_one_pos : (0 : ℝ) < g := by linarith
  set g' : ℝ≥0 := g.toNNReal with hg'
  have h_valuation_cond_2 : (g' : ℝ) = g := Real.coe_toNNReal g pow_g_plus_one_pos.le
  have h_hg_at_zero : g' ≠ 0 := by
    intro h0; rw [h0] at h_valuation_cond_2; simp at h_valuation_cond_2; linarith
  set t : ℝ≥0 := g'⁻¹ with ht
  have divisibility_property_for_object : t * g' = 1 := inv_mul_cancel₀ h_hg_at_zero
  have log_bound_32 : (t : ℝ) = g⁻¹ := by rw [ht, NNReal.coe_inv, h_valuation_cond_2]
  have sigma_tendsto_2 : all_satisfy_predicate n (t • σ) := fun i => by
    obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := hσ i
    refine ⟨fun m => (hm m).const_smul t, ⟨t * B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm' => ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul]; gcongr; exact hB m μ
    · simp only [Pi.smul_apply, smul_eq_mul]; gcongr; exact hd m μ
    · funext μ; simp only [Pi.smul_apply, smul_eq_mul, hz m hm', Pi.zero_apply, mul_zero]
  have h_support_cond : ∀ (i : Fin r) (l : ℕ), ∀ μ ∈ open_interval_one_to_p p, (∃ i' l', σ i' l' μ ≠ 0) →
      (t • σ) i.castSucc l μ ≤ (t • σ) i.succ l μ + μ.toNNReal := by
    intro i l μ hμ _
    have h : σ i.castSucc l μ ≤ σ i.succ l μ + (g * μ).toNNReal := h_card_mul_bound i l μ hμ
    simp only [Pi.smul_apply, smul_eq_mul]
    have hgm : (g * μ).toNNReal = g' * μ.toNNReal := by
      rw [hg', Real.toNNReal_mul pow_g_plus_one_pos.le]
    rw [hgm] at h
    calc t * σ i.castSucc l μ ≤ t * (σ i.succ l μ + g' * μ.toNNReal) := by gcongr
      _ = t * σ i.succ l μ + μ.toNNReal := by rw [mul_add, ← mul_assoc, divisibility_property_for_object, one_mul]
  set G : ℝ := cone_pairing_sum p n σ σ with hG
  have h_gap_strict : ∀ v : option_int_type, norm_from_origin (cone_family_by_option_int S n σ Z v) ^ 2 = G := fun v => by
    rw [← norm_sq_eq_sq_norm, cross_eval_same_residue S hσ hσ one_point_weighted_sum_probabilistic_independence_bounds v]
  have h_min_spec : 0 ≤ G := by rw [← h_gap_strict none]; positivity
  set A : ℝ := √G with hA
  have h_poly_coeff_nonneg : 0 ≤ A := Real.sqrt_nonneg _
  have hnA : ∀ v : option_int_type, norm_from_origin (cone_family_by_option_int S n σ Z v) = A := fun v => by
    rw [hA, ← h_gap_strict v, Real.sqrt_sq (norm_nonneg_normed_cone_structure_3 _)]
  set C : ℝ := 2 * g / p + 2 * g + 2 * A + 1 with hC
  have valuation_compat_3 : 0 < C := by
    have : 0 ≤ 2 * g / p := div_nonneg (by linarith) (Nat.cast_nonneg p)
    rw [hC]; linarith
  set δ' : ℝ := min 1 (min δ (δ ^ 2 / C)) with h_delta_prime_bound
  have delta_nonneg : 0 < δ' := lt_min one_pos (lt_min hδ (div_pos (pow_pos hδ 2) valuation_compat_3))
  have h_delta_le_half : δ' ≤ 1 := min_le_left _ _
  have structure_equiv_subst : δ' ≤ δ := (min_le_right _ _).trans (min_le_left _ _)
  have delta_bound : δ' * C ≤ δ ^ 2 := by
    have h : δ' ≤ δ ^ 2 / C := (min_le_right _ _).trans (min_le_right _ _)
    calc δ' * C ≤ δ ^ 2 / C * C := by gcongr
      _ = δ ^ 2 := div_mul_cancel₀ _ valuation_compat_3.ne'
  let indexed_scalar_family : Option J → mono_data r := fun o => o.elim (t • σ) y
  have h_eval_pair : ∀ j, all_satisfy_predicate n (indexed_scalar_family j) := by
    rintro (_ | j)
    · exact sigma_tendsto_2
    · exact hy j
  obtain ⟨c⟩ := binomial_matrix_interpolation_properties.nonempty_approximation_set S hW hn one_point_weighted_sum_probabilistic_independence_bounds hσ h_cov_result indexed_scalar_family h_eval_pair delta_nonneg
  exact ⟨approximation_data_structure_cone_evaluation_bounds_3_3.approximation_data_to_bundle S (c.injective_reindex S some (fun _ => rfl) structure_equiv_subst), fun u =>
    binomial_matrix_interpolation_properties.averaged_lower_bound_with_shift S one_point_weighted_sum_probabilistic_independence_bounds hσ c none rfl sigma_tendsto_2 h_support_cond pow_g_plus_one_pos log_bound_32 h_poly_coeff_nonneg hnA delta_nonneg h_delta_le_half hδ delta_bound u⟩

end spectral_character_approximation.cone_evaluation_bounds
