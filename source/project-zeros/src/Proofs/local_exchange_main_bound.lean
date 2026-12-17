module

public import Proofs.diophantine_approximation_stability
public import Proofs.empty_module_18
public import Proofs.sieve_transcendence_existence
public import Proofs.frobenius_embedding_identities
public import Proofs.bounded_shift_congruence
public import Proofs.twisted_prime_embedding
public import Proofs.sieve_smul_invariance
public import Proofs.approximation_perturbation_bound_2
public import Proofs.main_estimate_bound
public import Proofs.major_arc_bilinear_bound
public import Proofs.galois_field_decomposition

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem metric_distance_bound {R : Type*} [MetricSpace R] [normed_smul_metric_space R] [katet_metric_space R] (a b c yb ub h_ub : R) (θ is_algebraic_relation e : ℝ)
    (hip : inner_product_form a b = inner_product_form yb ub) (hdy : dist a yb ≤ θ) (hdu : dist b c ≤ θ) (hst : inner_product_form yb c ≤ inner_product_form yb h_ub + θ)
    (hnb : norm_from_origin b ≤ is_algebraic_relation) (hny : norm_from_origin yb ≤ is_algebraic_relation) (he : θ + is_algebraic_relation * θ + is_algebraic_relation * θ ≤ e) : inner_product_form yb ub ≤ inner_product_form yb h_ub + e := by
  have f1 := normed_smul_metric_space.cross_inner_product_approx b a yb
  have f2 := normed_smul_metric_space.cross_inner_product_approx yb b c
  rw [normed_smul_metric_space.inner_symm_normed_cone_structure a b] at hip
  rw [normed_smul_metric_space.inner_symm_normed_cone_structure b yb] at f1
  have g1 : norm_from_origin b * dist a yb ≤ is_algebraic_relation * θ := mul_le_mul hnb hdy dist_nonneg (le_trans (normed_smul_metric_space.norm_nonneg_normed_cone_structure_3 b) hnb)
  have g2 : norm_from_origin yb * dist b c ≤ is_algebraic_relation * θ := mul_le_mul hny hdu dist_nonneg (le_trans (normed_smul_metric_space.norm_nonneg_normed_cone_structure_3 yb) hny)
  have h1 := (abs_le.1 f1).2
  have h2 := (abs_le.1 f2).2
  linarith

theorem power_series_decay_bound {Z : ℝ} (one_point_weighted_sum_probabilistic_independence_bounds : 2 ≤ Z) (k κ : ℕ) :
    (Z ^ (k + κ + 6))⁻¹ + Z ^ (κ + 4) * (Z ^ (k + κ + 6))⁻¹ + Z ^ (κ + 4) * (Z ^ (k + κ + 6))⁻¹ ≤ (Z ^ k)⁻¹ := by
  have h_z_nonneg : 0 < Z := by linarith
  have hb : 1 ≤ Z ^ (κ + 4) := one_le_pow₀ (by linarith)
  have h_z_sq_bound : 4 ≤ Z ^ 2 := by nlinarith
  have house_pow_le_pow_house : Z ^ (k + κ + 6) = Z ^ k * (Z ^ (κ + 4) * Z ^ 2) := by ring
  have hk : 0 < Z ^ k := pow_pos h_z_nonneg k
  have hD : 0 < Z ^ k * (Z ^ (κ + 4) * Z ^ 2) := by positivity
  calc (Z ^ (k + κ + 6))⁻¹ + Z ^ (κ + 4) * (Z ^ (k + κ + 6))⁻¹ + Z ^ (κ + 4) * (Z ^ (k + κ + 6))⁻¹
        = (1 + 2 * Z ^ (κ + 4)) / (Z ^ k * (Z ^ (κ + 4) * Z ^ 2)) := by rw [house_pow_le_pow_house]; ring
    _ ≤ (Z ^ (κ + 4) * Z ^ 2) / (Z ^ k * (Z ^ (κ + 4) * Z ^ 2)) := by
        gcongr
        nlinarith [mul_le_mul_of_nonneg_left h_z_sq_bound (le_trans zero_le_one hb)]
    _ = (Z ^ k)⁻¹ := by
        have : Z ^ (κ + 4) * Z ^ 2 ≠ 0 := by positivity
        field_simp

open Classical in
theorem local_exchange_main_bound (hH : field_galois_approximation.uniform_nonempty_property L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r₁ r₂ : ℕ) (F F' : ℕ → quotient_valid_sections L) (t : ι → ℕ × ℕ) (x y : ι)
      (i j Q : ℕ) (q : ι → ℕ) [∀ z, NeZero (q z)] (X : ∀ z, product_finite_type → vec_mod_q E.w.D (q z))
      (τ τ' : L ≃ₐ[ℚ] L) (j₁ j₂ : ℕ),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n → ((r₁ + r₂ : ℕ) : ℝ) ≤ E.Z ^ 3 →
      E.bounded_increment_path m r₁ F → E.bounded_increment_path m r₂ F' → E.distinct_indexed_pairs (F r₁) (F' r₂) → x ≠ y → t x = (i + 1, j + 1) →
      t y = (i, j) → (∀ z, (t z).1 ≤ r₁ ∧ (t z).2 ≤ r₂) → (∃ e, Q = E.P ^ e) → E.good_norm_condition m (r₁ + r₂) Q →
      E.good_norm_condition m (r₁ + r₂) (Q * E.Υ ^ 2) → E.good_norm_condition m (r₁ + r₂) (Q * E.Υ ^ 4) → q x = Q * E.Υ ^ 2 → (∀ z, z ≠ x → q z = Q) →
      (∀ z, is_admissible_packing E.w E.sc m (q z)) → E.family_independence X → j₁ < E.alg_closure_zmod_p_unitary_approximation_setup → j₂ < E.alg_closure_zmod_p_unitary_approximation_setup →
      F (i + 1) = Function.update (F i) τ (Function.update (F i τ) j₁ (F i τ j₁ + 1)) →
      F' (j + 1) = Function.update (F' j) τ' (Function.update (F' j τ') j₂ (F' j τ' j₂ + 1)) →
      ¬ RingHom.ker (E.p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ)) =
        RingHom.ker (E.p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ')) →
      E.pairwise_inner_product F F' t q X ≤
        E.pairwise_inner_product F F' (Function.update (Function.update t x (i + 1, j)) y (i, j + 1)) q X + (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨mod_Mprime_lift, hC⟩ := different_kernel_element_existence (L := L)
  obtain ⟨mixed_convex_flow, hM⟩ := sieve_major_arc_estimate.sieve_swap_invariance hH κ
  obtain ⟨cN, hN⟩ := sieve_major_arc_estimate.Z_satisfies_relation hH κ (k + κ + 6)
  obtain ⟨tower_height_base, hB⟩ := sieve_major_arc_estimate.main_estimate_2 hH κ
  obtain ⟨cS, hS⟩ := sieve_major_arc_estimate.single_step hH κ (k + κ + 6)
  refine ⟨mod_Mprime_lift + mixed_convex_flow + cN + tower_height_base + cS, fun E hE => ?_⟩
  intro ι _ _ m r₁ r₂ F F' t x y i j Q q _ X τ τ' j₁ j₂ hcard hm1 witt_map_eq hmn hr hF hF' h_mem_4 hxy htx h_bound_104 hle hQ hS1
    hS2 alg_dep_matroid_closure q_pair hqz h_sieve_bound_4 left_kernel_of_one_minus_eps hj₁ hj₂ hFi h_scaled_product_cont existence_of_differentiable_determinant_function
  have intro_hypothesis : ∀ c' : ℕ, c' ≤ mod_Mprime_lift + mixed_convex_flow + cN + tower_height_base + cS → E.valid_encoding_structure_conditional_midpoint_protocol c' := fun _ h => hE.mono h
  have hZ2 : (2 : ℝ) ≤ E.Z := le_trans (by norm_num) E.lower_bound_z
  obtain ⟨v, cons_le_sum_pairs, hv1, h_tensor_table_evaluate⟩ := hC E (intro_hypothesis mod_Mprime_lift (by omega)) τ τ' existence_of_differentiable_determinant_function
  obtain ⟨-, alg_hom_result⟩ := hM E (intro_hypothesis mixed_convex_flow (by omega)) m r₁ r₂ F F' t x y i j Q q X τ τ' j₁ j₂ hcard hm1 witt_map_eq hmn hr hF hF'
    h_mem_4 hxy htx h_bound_104 hle hQ hS1 hS2 alg_dep_matroid_closure q_pair hqz h_sieve_bound_4 left_kernel_of_one_minus_eps hj₁ hj₂ hFi h_scaled_product_cont existence_of_differentiable_determinant_function
  obtain ⟨hdy, hdu⟩ := hN E (intro_hypothesis cN (by omega)) m r₁ r₂ F F' t x y i j Q q X τ τ' j₁ j₂ hcard hm1 witt_map_eq hmn hr hF hF'
    h_mem_4 hxy htx h_bound_104 hle hQ hS1 hS2 alg_dep_matroid_closure q_pair hqz h_sieve_bound_4 left_kernel_of_one_minus_eps hj₁ hj₂ hFi h_scaled_product_cont existence_of_differentiable_determinant_function v cons_le_sum_pairs hv1 h_tensor_table_evaluate
  obtain ⟨hny, norm_sq_eq_3⟩ := hB E (intro_hypothesis tower_height_base (by omega)) m r₁ r₂ F F' t x y i j Q q X τ τ' j₁ j₂ hcard hm1 witt_map_eq hmn hr hF hF'
    h_mem_4 hxy htx h_bound_104 hle hQ hS1 hS2 alg_dep_matroid_closure q_pair hqz h_sieve_bound_4 left_kernel_of_one_minus_eps hj₁ hj₂ hFi h_scaled_product_cont existence_of_differentiable_determinant_function
  have hst := hS E (intro_hypothesis cS (by omega)) m r₁ r₂ F F' t x y i j Q q X τ τ' j₁ j₂ hcard hm1 witt_map_eq hmn hr hF hF'
    h_mem_4 hxy htx h_bound_104 hle hQ hS1 hS2 alg_dep_matroid_closure q_pair hqz h_sieve_bound_4 left_kernel_of_one_minus_eps hj₁ hj₂ hFi h_scaled_product_cont existence_of_differentiable_determinant_function
  obtain ⟨-, hn2, hip⟩ := alg_hom_result v
  have h_div : (0 : ℝ) ≤ E.Z ^ (κ + 4) := by positivity
  have hsq : E.Z ^ (2 * κ + 8) = (E.Z ^ (κ + 4)) ^ 2 := by ring
  rw [hsq] at hny norm_sq_eq_3
  have h_pow_le_iff := (pow_le_pow_iff_left₀ (normed_smul_metric_space.norm_nonneg_normed_cone_structure_3 _) h_div two_ne_zero).1 hny
  have h_has_fderiv := (pow_le_pow_iff_left₀ (normed_smul_metric_space.norm_nonneg_normed_cone_structure_3 _) h_div two_ne_zero).1 norm_sq_eq_3
  have h1 : (fun z => E.mk_word (F ((Function.update (Function.update t x (i + 1, j)) y (i, j + 1)) z).1)) =
      fun z => E.mk_word (F (t z).1) := by
    funext z
    by_cases hzy : z = y
    · subst hzy; simp [h_bound_104]
    · rw [Function.update_of_ne hzy]
      by_cases hzx : z = x
      · subst hzx; simp [htx]
      · rw [Function.update_of_ne hzx]
  have h2 : (fun z => E.mk_word (F' ((Function.update (Function.update t x (i + 1, j)) y (i, j + 1)) z).2)) =
      swap_two_indices (fun z => E.mk_word (F' (t z).2)) x y := by
    funext z
    simp only [swap_two_indices]
    by_cases hzx : z = x
    · subst hzx; simp [Function.update_apply, hxy, h_bound_104]
    · by_cases hzy : z = y
      · subst hzy; simp [Function.update_apply, hzx, htx]
      · simp [Function.update_apply, hzx, hzy]
  have hR : E.pairwise_inner_product F F' (Function.update (Function.update t x (i + 1, j)) y (i, j + 1)) q X =
      inner_product_form (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 (fun z => E.mk_word (F (t z).1)) q X))
        (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 (swap_two_indices (fun z => E.mk_word (F' (t z).2)) x y) q X)) := by
    unfold pairwise_inner_product
    rw [h1, h2]
  rw [hR]
  exact metric_distance_bound _ _ _ _ _ _ _ _ _ hip hdy hdu hst (hn2.trans_le h_has_fderiv) h_pow_le_iff (power_series_decay_bound hZ2 k κ)

end spectral_character_approximation.main_structure_spectral_character_approximation

end
