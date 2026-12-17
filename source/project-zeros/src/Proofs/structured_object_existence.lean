module
public import Proofs.norm_coverage_conditions
public import Proofs.galois_twist_weighted
public import Proofs.diophantine_approximation_estimates
public import Proofs.galois_approximation_properties
public import Proofs.interpolation_swap_structure
public import Proofs.interval_extension_existence
public import Proofs.low_rank_approximate_existence
public import Proofs.weight_evaluation_bounds
public import Proofs.valuation_basis_existence
public import Proofs.height_bound_conductor

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem

open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space matrix_step_filtration_foundations additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.swap_decomposition_construction

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable {w : main_construction_data_additive_combinatorics_sieve L} {c cF : ℕ} {sc : sieve_parameter_context} {g : Parameters} {r_val : ℝ} {σ : L ≃ₐ[ℚ] L} {p : place_type_measure_minkowski_constructions L} {κ : Type}
  [Fintype κ] [DecidableEq κ] {K : field_data_structure_main_existence_theorem w c cF sc g r_val σ p κ} {ν : Type} [Fintype ν] [DecidableEq ν]
  {reindexed_Q : ν → ℕ} [∀ γ, NeZero (reindexed_Q γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {delta_mul_preserves_relation : ℝ} {Λ : w.approximation_data_field_sieve_construction sc ν reindexed_Q a delta_mul_preserves_relation}
  {X : ∀ γ, product_finite_type → vec_mod_q w.D (reindexed_Q γ)} {x y : ν} {lo hi : ℝ} {pos : κ → ν} {α₀ : κ} {lo' hi' : ℝ}
  {I : interpolation_data_structure K reindexed_Q a delta_mul_preserves_relation Λ X x y lo hi pos α₀ lo' hi'} {sigma_or_identity : L ≃ₐ[ℚ] L} in
theorem swap_structure.existence_of_structured_object_main_existence_theorem (tangent_cone_condition : swap_structure I sigma_or_identity)
    (height_bound_for_large_conductor : ∀ q, 2 * field_degree_bound_field_galois_approximation sc g ≤ q →
      (w.res p).integrated tangent_cone_condition.E.cur.D.mk_step_function_data OnePoint.infty q ≤ tangent_cone_condition.E.residual_bound_expression (6 * tangent_cone_condition.E.tolerance_epsilon * √sc.T)) :
    ∃ S : main_structure_main_existence_theorem w sc g c (ne_pair_subtype x y) (dependent_type_on_complement w reindexed_Q x y) (vec_mod_q w.D (reindexed_Q y)) (reindexed_Q x) (lifted_weight_fn reindexed_Q x y) tangent_cone_condition.C p,
      S.D = tangent_cone_condition.D ∧ S.E = tangent_cone_condition.E ∧ S.r_val = r_val ∧ S.xs = tangent_cone_condition.choose_preimage_sub ∧ S.us = tangent_cone_condition.updated_factorization_valuation_bounds_existence_3 ∧ S.u' = tangent_cone_condition.u' := by
  obtain ⟨B, inductive_hypothesis_statement_inductive_bound_existence, sl3_matrix_instance, hB, hBX, h_sl3_instance, h_delta_inner_product, negY, is_orthogonal_pair_2, is_orth_pair, h_orthogonal_pair, is_orthogonal_2, orthogonal_all_levels_2⟩ := tangent_cone_condition.main_existence_with_valuation_bounds_valuation_bounds_existence
  obtain ⟨-, hd_component, hXD, h_shift_bound_2, -, h_finite_union_decomp, -, -⟩ := tangent_cone_condition.hD
  obtain ⟨-, -, hXE, shift_le_out_h, -, hYE, -, -⟩ := tangent_cone_condition.hE
  have hT : (0 : ℝ) < r_val := lt_of_lt_of_le (by norm_num) K.h_lower_bound_25
  refine ⟨{
      D := tangent_cone_condition.D
      E := tangent_cone_condition.E
      X_eq := hXE.trans hXD.symm
      Y_apply := hYE.trans h_finite_union_decomp.symm
      theta_level_eq := shift_le_out_h.trans h_shift_bound_2.symm
      term_yvutsn := tangent_cone_condition.term_yvutsn
      c0_eq := tangent_cone_condition.c0_eq
      consistency_eq_beta := hd_component
      r_val := r_val
      h_lower_bound_25 := K.h_lower_bound_25
      T_eq := K.T_eq
      B := B
      hB := hB
      inductive_hypothesis_statement_inductive_bound_existence := inductive_hypothesis_statement_inductive_bound_existence
      hBX := hBX
      sl3_matrix_instance := sl3_matrix_instance
      h_sl3_instance := h_sl3_instance
      xs := tangent_cone_condition.choose_preimage_sub
      witt_congruence_2 := tangent_cone_condition.D_ul_v
      us := tangent_cone_condition.updated_factorization_valuation_bounds_existence_3
      witt_congruence_pair := tangent_cone_condition.E_ul_v
      u' := tangent_cone_condition.u'
      swapped_valuation_cond := tangent_cone_condition.E_u_prime
      eval_eq_at_base_valuation_bounds_existence_2 := tangent_cone_condition.eval_eq_at_base_valuation_bounds_existence_2
      eval_eq_at_base_valuation_bounds_existence_3 := tangent_cone_condition.eval_eq_at_base_valuation_bounds_existence_3
      invariant_x := tangent_cone_condition.invariant_x
      squared_eval_bound_valuation_bounds_existence_2 := tangent_cone_condition.squared_eval_bound_valuation_bounds_existence_2
      squared_eval_bound_valuation_bounds_existence_3 := tangent_cone_condition.squared_eval_bound_valuation_bounds_existence_3
      squared_eval_u_prime_bound := tangent_cone_condition.squared_eval_u_prime_bound
      delta_mul_preserves_relation := r_val ^ (-145 : ℤ)
      delta_mul_preserves_relation_2 := by positivity
      delta_mul_bound := le_rfl
      diff_squared_evals_bound := tangent_cone_condition.diff_squared_evals_bound
      field_power_bound := tangent_cone_condition.field_power_bound
      power_le_bound_from_chain := tangent_cone_condition.power_le_bound_from_chain
      bound_valuation_bounds_existence := tangent_cone_condition.bound_valuation_bounds_existence
      bound_u_prime := tangent_cone_condition.bound_u_prime
      h_delta_inner_product := h_delta_inner_product
      negY := negY
      is_orthogonal_pair_2 := is_orthogonal_pair_2
      is_orth_pair := is_orth_pair
      h_orthogonal_pair := h_orthogonal_pair
      is_orthogonal_2 := is_orthogonal_2
      orthogonal_all_levels_2 := orthogonal_all_levels_2
      energy_bound_E := tangent_cone_condition.energy_bound_E
      squared_measure_bound_X := tangent_cone_condition.squared_measure_bound_X
      squared_measure_bound_Y := tangent_cone_condition.squared_measure_bound_Y
      height_bound_for_large_conductor := height_bound_for_large_conductor }, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem main_existence_with_nontrivial_automorphism (hH : uniform_nonempty_property L) :
    ∃ c₀ : ℕ, 1000 ≤ c₀ ∧ ∀ c : ℕ, c₀ ≤ c → ∀ cF : ℕ, c ≤ cF →
    ∀ (w : main_construction_data_additive_combinatorics_sieve L) (sc : sieve_parameter_context) (g : Parameters) (r_val : ℝ) (σ : L ≃ₐ[ℚ] L) (p : place_type_measure_minkowski_constructions L) (κ : Type) [Fintype κ]
      [DecidableEq κ] (K : field_data_structure_main_existence_theorem w c cF sc g r_val σ p κ),
    ∀ (ν : Type) [Fintype ν] [DecidableEq ν] (reindexed_Q : ν → ℕ) [∀ γ, NeZero (reindexed_Q γ)]
      (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (delta_mul_preserves_relation : ℝ) (Λ : w.approximation_data_field_sieve_construction sc ν reindexed_Q a delta_mul_preserves_relation), delta_mul_preserves_relation ≤ (sc.T ^ 5)⁻¹ →
      ∀ h_open_cover : K.bounded_family_condition reindexed_Q a, (Fintype.card ν : ℝ) ≤ r_val ^ 4 →
    ∀ X : ∀ γ, product_finite_type → vec_mod_q w.D (reindexed_Q γ), uniform_random_variable (fun o γ => X γ o) → norm_from_origin (Λ.def_height_bounds_and_constructions_3 X) ^ 2 ≤ r_val ^ 6 →
    ∀ (x y : ν) (lo hi : ℝ), x ≠ y → σ ≠ 1 → g.β ≤ lo → lo ≤ hi → hi ≤ g.β * r_val ^ 2 →
      K.good_norm_condition (reindexed_Q x) → K.good_norm_condition (reindexed_Q y) → (reindexed_Q y : ℝ) * K.Γ ≤ reindexed_Q x →
    ∀ (pos : κ → ν), Function.Injective pos → (∀ α, K.good_norm_condition (reindexed_Q (pos α))) → ∀ α₀ : κ, pos α₀ = x →
      y ∉ Set.range pos →
    ∀ (lo' hi' : ℝ), (∀ m μ, (auxiliary_nonneg_function g (K.iA α₀) (prime_power_exponent p) m μ : ℝ) ≠ 0 → lo' ≤ μ ∧ μ ≤ hi') →
      is_trivial_section (g := g) a x y σ lo hi → hi ≤ Real.exp (-g.η) * lo' → hi' ≤ hi * prime_power_exponent p →
      hi * prime_power_exponent p ≤ (prime_ideal_degree p : ℝ) ^ prime_ideal_conductor p * lo / 2 →
    ∃ (σ₀ : Type) (_ : Fintype σ₀) (_ : DecidableEq σ₀) (witt_vector_root_data : Type) (_ : Fintype witt_vector_root_data) (_ : DecidableEq witt_vector_root_data)
      (hp_decomp : Type) (_ : Fintype hp_decomp) (_ : DecidableEq hp_decomp) (N : ℕ) (_ : NeZero N) (h_sigma_map_3 : σ₀ ⊕ Unit → ℕ)
      (_ : ∀ γ, NeZero (h_sigma_map_3 γ)) (C : Type) (_ : Fintype C) (_ : DecidableEq C)
      (S : main_structure_main_existence_theorem w sc g c σ₀ witt_vector_root_data hp_decomp N h_sigma_map_3 C p),
      S.r_val = r_val ∧ Fintype.card C = (prime_ideal_degree p) ^ prime_ideal_conductor p ∧
      S.Φ S.D.c₀ = w.field_map p (Λ.def_height_bounds_and_constructions_3 X) ∧
      S.u S.D.c₀ = w.field_map p (K.U.combine_x (fun α => reindexed_Q (pos α)) (K.weak_norm_gives_coverage fun α => h_open_cover.2 (pos α))
        fun α => X (pos α)) ∧
      w.field_map p S.u' = w.field_map p (K.U.combine_x (fun α => reindexed_Q (Function.update pos α₀ y α))
        (K.weak_norm_gives_coverage fun α => h_open_cover.2 _) fun α => X (Function.update pos α₀ y α)) ∧
      S.D.theta_automorphic_forms.τ = σ ∧ S.E.theta_automorphic_forms.τ = σ ∧ S.D.lo = lo ∧ S.D.hi = hi ∧ S.E.theta_automorphic_forms.scaled_power_matrix = lo ∧
      S.E.lo = Real.exp g.η * hi ∧ S.E.hi = hi' := by
  obtain ⟨c₁, hc₁, hC⟩ := existence_of_interval_extension_sigma hH
  obtain ⟨c₂, -, hO⟩ := swap_structure.height_bound_for_large_conductor hH
  refine ⟨max c₁ c₂, le_max_of_le_left hc₁, ?_⟩
  intro c hc cF hcF w sc g r_val σ p κ _ _ K ν _ _ reindexed_Q _ a delta_mul_preserves_relation Λ h_special_eigvec_2 h_open_cover hcard X hX existence_special_eigenvector x y lo hi hxy hσ hlo h_bound_70 hhi
    filtered_set_2 h_im_bound hQ pos hpos depth_bound_hypothesis α₀ hα₀ hy lo' hi' h_ball_bound_2 h_identity_fixes_period h1 h2 h3
  have I : interpolation_data_structure K reindexed_Q a delta_mul_preserves_relation Λ X x y lo hi pos α₀ lo' hi' :=
    ⟨h_special_eigvec_2, h_open_cover, hcard, hX, existence_special_eigenvector, hxy, hσ, hlo, h_bound_70, hhi, filtered_set_2, h_im_bound, hQ, hpos, depth_bound_hypothesis, hα₀, hy, h_ball_bound_2⟩
  obtain ⟨tangent_cone_condition, h_delta_bound_10, h_d_bound, h_exists_20, h_result_14⟩ :=
    hC c (le_of_max_le_left hc) cF hcF w sc g r_val σ p κ K ν reindexed_Q a delta_mul_preserves_relation Λ X x y lo hi pos α₀ lo' hi' I h_identity_fixes_period h1 h2 h3
  obtain ⟨S, h_weighted_bound_4, hSE, hST, h_shift_bound, h_shift_bound_6, h_shift_bound_4⟩ := tangent_cone_condition.existence_of_structured_object_main_existence_theorem
    (hO c (le_of_max_le_right hc) cF hcF w sc g r_val σ p κ K ν reindexed_Q a delta_mul_preserves_relation Λ X x y lo hi pos α₀ lo' hi' I _ tangent_cone_condition)
  refine ⟨_, inferInstance, inferInstance, _, inferInstance, inferInstance, _, inferInstance, inferInstance, _,
    inferInstance, _, inferInstance, tangent_cone_condition.C, inferInstance, inferInstance, S, hST, tangent_cone_condition.card_eq_degree_pow_conductor, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ⟩
  · simp only [main_structure_main_existence_theorem.Φ, h_shift_bound, h_weighted_bound_4, tangent_cone_condition.c0_eq_lambda]
  · simp only [main_structure_main_existence_theorem.u, h_shift_bound_6, h_weighted_bound_4, tangent_cone_condition.c0_eq_U_integral]
  · rw [h_shift_bound_4, tangent_cone_condition.u_prime_eq_U_integral_updated]
  · rw [h_weighted_bound_4]; exact tangent_cone_condition.hD.1
  · rw [hSE]; exact tangent_cone_condition.hE.1
  · rw [h_weighted_bound_4]; exact h_delta_bound_10
  · rw [h_weighted_bound_4]; exact h_d_bound
  · rw [hSE]; exact tangent_cone_condition.hE.2.1
  · rw [hSE]; exact h_exists_20
  · rw [hSE]; exact h_result_14

theorem main_existence_with_trivial_automorphism (hH : uniform_nonempty_property L) :
    ∃ c₀ : ℕ, 1000 ≤ c₀ ∧ ∀ c : ℕ, c₀ ≤ c → ∀ cF : ℕ, c ≤ cF →
    ∀ (w : main_construction_data_additive_combinatorics_sieve L) (sc : sieve_parameter_context) (g : Parameters) (r_val : ℝ) (σ : L ≃ₐ[ℚ] L) (p : place_type_measure_minkowski_constructions L) (κ : Type) [Fintype κ]
      [DecidableEq κ] (K : field_data_structure_main_existence_theorem w c cF sc g r_val σ p κ),
    ∀ (ν : Type) [Fintype ν] [DecidableEq ν] (reindexed_Q : ν → ℕ) [∀ γ, NeZero (reindexed_Q γ)]
      (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (delta_mul_preserves_relation : ℝ) (Λ : w.approximation_data_field_sieve_construction sc ν reindexed_Q a delta_mul_preserves_relation), delta_mul_preserves_relation ≤ (sc.T ^ 5)⁻¹ →
      ∀ h_open_cover : K.bounded_family_condition reindexed_Q a, (Fintype.card ν : ℝ) ≤ r_val ^ 4 →
    ∀ X : ∀ γ, product_finite_type → vec_mod_q w.D (reindexed_Q γ), uniform_random_variable (fun o γ => X γ o) → norm_from_origin (Λ.def_height_bounds_and_constructions_3 X) ^ 2 ≤ r_val ^ 6 →
    ∀ (x y : ν) (lo hi : ℝ), x ≠ y → σ ≠ 1 → g.β ≤ lo → lo ≤ hi → hi ≤ g.β * r_val ^ 2 →
      K.good_norm_condition (reindexed_Q x) → K.good_norm_condition (reindexed_Q y) → (reindexed_Q y : ℝ) * K.Γ ≤ reindexed_Q x →
    ∀ (pos : κ → ν), Function.Injective pos → (∀ α, K.good_norm_condition (reindexed_Q (pos α))) → ∀ α₀ : κ, pos α₀ = x →
      y ∉ Set.range pos →
    ∀ (lo' hi' : ℝ), (∀ m μ, (auxiliary_nonneg_function g (K.iA α₀) (prime_power_exponent p) m μ : ℝ) ≠ 0 → lo' ≤ μ ∧ μ ≤ hi') →
      is_trivial_section (g := g) a x y 1 lo hi → lo ≤ lo' → prime_power_exponent p * hi ≤ (prime_ideal_degree p : ℝ) ^ prime_ideal_conductor p * lo / 2 →
      hi' ≤ Real.exp (-g.η) * lo * prime_power_exponent p →
    ∃ (σ₀ : Type) (_ : Fintype σ₀) (_ : DecidableEq σ₀) (witt_vector_root_data : Type) (_ : Fintype witt_vector_root_data) (_ : DecidableEq witt_vector_root_data)
      (hp_decomp : Type) (_ : Fintype hp_decomp) (_ : DecidableEq hp_decomp) (N : ℕ) (_ : NeZero N) (h_sigma_map_3 : σ₀ ⊕ Unit → ℕ)
      (_ : ∀ γ, NeZero (h_sigma_map_3 γ)) (C : Type) (_ : Fintype C) (_ : DecidableEq C)
      (S : main_structure_main_existence_theorem w sc g c σ₀ witt_vector_root_data hp_decomp N h_sigma_map_3 C p),
      S.r_val = r_val ∧ Fintype.card C = (prime_ideal_degree p) ^ prime_ideal_conductor p ∧
      S.Φ S.D.c₀ = w.field_map p (Λ.def_height_bounds_and_constructions_3 X) ∧
      S.u S.D.c₀ = w.field_map p (K.U.combine_x (fun α => reindexed_Q (pos α)) (K.weak_norm_gives_coverage fun α => h_open_cover.2 (pos α))
        fun α => X (pos α)) ∧
      w.field_map p S.u' = w.field_map p (K.U.combine_x (fun α => reindexed_Q (Function.update pos α₀ y α))
        (K.weak_norm_gives_coverage fun α => h_open_cover.2 _) fun α => X (Function.update pos α₀ y α)) ∧
      S.D.theta_automorphic_forms.τ = 1 ∧ S.E.theta_automorphic_forms.τ = σ ∧ S.D.lo = lo ∧ S.D.hi = hi ∧ S.E.theta_automorphic_forms.scaled_power_matrix = lo ∧ S.E.lo = lo' ∧
      S.E.hi = hi' ∧ ∀ a : 𝓞 L, p.1.ι (S.E.theta_automorphic_forms.τ • a) ^ ((p.1.P : ℕ) ^ (prime_ideal_conductor p - 1)) = p.1.ι a := by
  obtain ⟨c₁, hc₁, hC⟩ := existence_of_interval_extension_identity hH
  obtain ⟨c₂, -, hO⟩ := swap_structure.height_bound_for_large_conductor hH
  refine ⟨max c₁ c₂, le_max_of_le_left hc₁, ?_⟩
  intro c hc cF hcF w sc g r_val σ p κ _ _ K ν _ _ reindexed_Q _ a delta_mul_preserves_relation Λ h_special_eigvec_2 h_open_cover hcard X hX existence_special_eigenvector x y lo hi hxy hσ hlo h_bound_70 hhi
    filtered_set_2 h_im_bound hQ pos hpos depth_bound_hypothesis α₀ hα₀ hy lo' hi' h_ball_bound_2 h_identity_fixes_period h1 h2 h3
  have I : interpolation_data_structure K reindexed_Q a delta_mul_preserves_relation Λ X x y lo hi pos α₀ lo' hi' :=
    ⟨h_special_eigvec_2, h_open_cover, hcard, hX, existence_special_eigenvector, hxy, hσ, hlo, h_bound_70, hhi, filtered_set_2, h_im_bound, hQ, hpos, depth_bound_hypothesis, hα₀, hy, h_ball_bound_2⟩
  obtain ⟨tangent_cone_condition, h_delta_bound_10, h_d_bound, h_exists_20, h_result_14⟩ :=
    hC c (le_of_max_le_left hc) cF hcF w sc g r_val σ p κ K ν reindexed_Q a delta_mul_preserves_relation Λ X x y lo hi pos α₀ lo' hi' I h_identity_fixes_period h1 h2 h3
  obtain ⟨S, h_weighted_bound_4, hSE, hST, h_shift_bound, h_shift_bound_6, h_shift_bound_4⟩ := tangent_cone_condition.existence_of_structured_object_main_existence_theorem
    (hO c (le_of_max_le_right hc) cF hcF w sc g r_val σ p κ K ν reindexed_Q a delta_mul_preserves_relation Λ X x y lo hi pos α₀ lo' hi' I _ tangent_cone_condition)
  refine ⟨_, inferInstance, inferInstance, _, inferInstance, inferInstance, _, inferInstance, inferInstance, _,
    inferInstance, _, inferInstance, tangent_cone_condition.C, inferInstance, inferInstance, S, hST, tangent_cone_condition.card_eq_degree_pow_conductor, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_⟩
  · simp only [main_structure_main_existence_theorem.Φ, h_shift_bound, h_weighted_bound_4, tangent_cone_condition.c0_eq_lambda]
  · simp only [main_structure_main_existence_theorem.u, h_shift_bound_6, h_weighted_bound_4, tangent_cone_condition.c0_eq_U_integral]
  · rw [h_shift_bound_4, tangent_cone_condition.u_prime_eq_U_integral_updated]
  · rw [h_weighted_bound_4]; exact tangent_cone_condition.hD.1
  · rw [hSE]; exact tangent_cone_condition.hE.1
  · rw [h_weighted_bound_4]; exact h_delta_bound_10
  · rw [h_weighted_bound_4]; exact h_d_bound
  · rw [hSE]; exact tangent_cone_condition.hE.2.1
  · rw [hSE]; exact h_exists_20
  · rw [hSE]; exact h_result_14
  · intro b
    rw [hSE, tangent_cone_condition.hE.1]
    exact (iota_a_as_power_of_iota_sigma_a p K.frob b).symm

end additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem
