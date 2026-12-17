module
public import Proofs.norm_coverage_condition
public import Proofs.galois_twist_approximation
public import Proofs.diophantine_approximation_frame
public import Proofs.galois_approximation_props
public import Proofs.interpolation_swap_structure
public import Proofs.interval_extension_existence
public import Proofs.lipschitz_cone_evaluation
public import Proofs.weight_function_bounds
public import Proofs.valuation_basis_existence
public import Proofs.option_elim_height_bound

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem

open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space matrix_step_filtration_foundations additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.swap_decomposition_construction

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable {w : main_construction_data_additive_combinatorics_sieve L} {c cF : ℕ} {sc : sieve_parameter_context} {g : Parameters} {r_val : ℝ} {σ : L ≃ₐ[ℚ] L} {p : transcendental_witness L} {κ : Type}
  [Fintype κ] [DecidableEq κ] {K : field_data_structure_main_existence_theorem w c cF sc g r_val σ p κ} {ν : Type} [Fintype ν] [DecidableEq ν]
  {algebraic_closure_Q_in_C : ν → ℕ} [∀ γ, NeZero (algebraic_closure_Q_in_C γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {delta_mul_preserves_relation : ℝ} {Λ : w.compatible_family_truncated_gauge_approximation sc ν algebraic_closure_Q_in_C a delta_mul_preserves_relation}
  {X : ∀ γ, saturation_set → uniform_ball w.D (algebraic_closure_Q_in_C γ)} {x y : ν} {lo hi : ℝ} {pos : κ → ν} {α₀ : κ} {lo' hi' : ℝ}
  {I : interpolation_data_structure K algebraic_closure_Q_in_C a delta_mul_preserves_relation Λ X x y lo hi pos α₀ lo' hi'} {sigma_or_identity : L ≃ₐ[ℚ] L} in
theorem swap_structure.existence_of_structured_object_main_existence_theorem (shift_le_out : swap_structure I sigma_or_identity)
    (height_bound_for_large_conductor : ∀ q, 2 * field_degree_bound_field_galois_approximation sc g ≤ q →
      (w.res p).integrated shift_le_out.E.cur.D.prime_power_vanishing OnePoint.infty q ≤ shift_le_out.E.error_bound_expression_height_bounds_and_constructions (6 * shift_le_out.E.tolerance_epsilon * √sc.T)) :
    ∃ S : main_structure_main_existence_theorem w sc g c (composite_structure x y) (dependent_type_on_complement w algebraic_closure_Q_in_C x y) (uniform_ball w.D (algebraic_closure_Q_in_C y)) (algebraic_closure_Q_in_C x) (lifted_weight_fn algebraic_closure_Q_in_C x y) shift_le_out.C p,
      S.D = shift_le_out.D ∧ S.E = shift_le_out.E ∧ S.r_val = r_val ∧ S.xs = shift_le_out.ghost_component_from_witt ∧ S.us = shift_le_out.U_linearity ∧ S.u' = shift_le_out.u' := by
  obtain ⟨B, fast_growth_property, sl3_matrix_instance, hB, hBX, h_sl3_instance, h_delta_inner_product, negY, is_orthogonal_pair_2, is_orth_pair, h_orthogonal_pair, is_orthogonal, orthogonal_all_levels⟩ := shift_le_out.main_existence_with_valuation_bounds_valuation_bounds_existence
  obtain ⟨-, hd_component, hXD, h_shift_bound_2, -, h_finite_union_decomp, -, -⟩ := shift_le_out.hD
  obtain ⟨-, -, hXE, shift_le_out_h, -, hYE, -, -⟩ := shift_le_out.hE
  have hT : (0 : ℝ) < r_val := lt_of_lt_of_le (by norm_num) K.h_lower_bound_17
  refine ⟨{
      D := shift_le_out.D
      E := shift_le_out.E
      X_eq := hXE.trans hXD.symm
      Y_apply := hYE.trans h_finite_union_decomp.symm
      theta_level_eq := shift_le_out_h.trans h_shift_bound_2.symm
      term_mpxtrk := shift_le_out.term_mpxtrk
      c0_eq := shift_le_out.c0_eq
      consistency_eq_beta := hd_component
      r_val := r_val
      h_lower_bound_17 := K.h_lower_bound_17
      T_eq := K.T_eq
      B := B
      hB := hB
      fast_growth_property := fast_growth_property
      hBX := hBX
      sl3_matrix_instance := sl3_matrix_instance
      h_sl3_instance := h_sl3_instance
      xs := shift_le_out.ghost_component_from_witt
      witt_congruence := shift_le_out.D_ul_v
      us := shift_le_out.U_linearity
      witt_congruence_pair_2 := shift_le_out.E_ul_v
      u' := shift_le_out.u'
      swapped_valuation_cond := shift_le_out.E_u_prime
      eval_eq_at_base_valuation_bounds_existence_2 := shift_le_out.eval_eq_at_base_valuation_bounds_existence_2
      eval_eq_at_base_valuation_bounds_existence_3 := shift_le_out.eval_eq_at_base_valuation_bounds_existence_3
      invariant_2 := shift_le_out.invariant_2
      squared_eval_bound_valuation_bounds_existence_2 := shift_le_out.squared_eval_bound_valuation_bounds_existence_2
      squared_eval_bound_valuation_bounds_existence_3 := shift_le_out.squared_eval_bound_valuation_bounds_existence_3
      squared_eval_u_prime_bound := shift_le_out.squared_eval_u_prime_bound
      delta_mul_preserves_relation := r_val ^ (-145 : ℤ)
      delta_mul_preserves_relation_2 := by positivity
      delta_mul_bound := le_rfl
      diff_squared_evals_bound := shift_le_out.diff_squared_evals_bound
      field_power_bound := shift_le_out.field_power_bound
      power_le_bound_from_chain := shift_le_out.power_le_bound_from_chain
      bound_valuation_bounds_existence := shift_le_out.bound_valuation_bounds_existence
      bound_u_prime := shift_le_out.bound_u_prime
      h_delta_inner_product := h_delta_inner_product
      negY := negY
      is_orthogonal_pair_2 := is_orthogonal_pair_2
      is_orth_pair := is_orth_pair
      h_orthogonal_pair := h_orthogonal_pair
      is_orthogonal := is_orthogonal
      orthogonal_all_levels := orthogonal_all_levels
      energy_bound_E := shift_le_out.energy_bound_E
      squared_measure_bound_X := shift_le_out.squared_measure_bound_X
      squared_measure_bound_Y := shift_le_out.squared_measure_bound_Y
      height_bound_for_large_conductor := height_bound_for_large_conductor }, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem main_existence_with_nontrivial_automorphism (hH : uniform_nonempty_property L) :
    ∃ c₀ : ℕ, 1000 ≤ c₀ ∧ ∀ c : ℕ, c₀ ≤ c → ∀ cF : ℕ, c ≤ cF →
    ∀ (w : main_construction_data_additive_combinatorics_sieve L) (sc : sieve_parameter_context) (g : Parameters) (r_val : ℝ) (σ : L ≃ₐ[ℚ] L) (p : transcendental_witness L) (κ : Type) [Fintype κ]
      [DecidableEq κ] (K : field_data_structure_main_existence_theorem w c cF sc g r_val σ p κ),
    ∀ (ν : Type) [Fintype ν] [DecidableEq ν] (algebraic_closure_Q_in_C : ν → ℕ) [∀ γ, NeZero (algebraic_closure_Q_in_C γ)]
      (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (delta_mul_preserves_relation : ℝ) (Λ : w.compatible_family_truncated_gauge_approximation sc ν algebraic_closure_Q_in_C a delta_mul_preserves_relation), delta_mul_preserves_relation ≤ (sc.T ^ 5)⁻¹ →
      ∀ h_open_cover : K.bounded_family_condition algebraic_closure_Q_in_C a, (Fintype.card ν : ℝ) ≤ r_val ^ 4 →
    ∀ X : ∀ γ, saturation_set → uniform_ball w.D (algebraic_closure_Q_in_C γ), proper_analytic_action_data (fun o γ => X γ o) → p_adic_norm_formula (Λ.scaled_y0 X) ^ 2 ≤ r_val ^ 6 →
    ∀ (x y : ν) (lo hi : ℝ), x ≠ y → σ ≠ 1 → g.β ≤ lo → lo ≤ hi → hi ≤ g.β * r_val ^ 2 →
      K.good_norm_condition (algebraic_closure_Q_in_C x) → K.good_norm_condition (algebraic_closure_Q_in_C y) → (algebraic_closure_Q_in_C y : ℝ) * K.Γ ≤ algebraic_closure_Q_in_C x →
    ∀ (pos : κ → ν), Function.Injective pos → (∀ α, K.good_norm_condition (algebraic_closure_Q_in_C (pos α))) → ∀ α₀ : κ, pos α₀ = x →
      y ∉ Set.range pos →
    ∀ (lo' hi' : ℝ), (∀ m μ, (auxiliary_nonneg_function g (K.iA α₀) (prime_power_exponent p) m μ : ℝ) ≠ 0 → lo' ≤ μ ∧ μ ≤ hi') →
      is_trivial_section (g := g) a x y σ lo hi → hi ≤ Real.exp (-g.η) * lo' → hi' ≤ hi * prime_power_exponent p →
      hi * prime_power_exponent p ≤ (prime_ideal_degree p : ℝ) ^ prime_ideal_conductor p * lo / 2 →
    ∃ (σ₀ : Type) (_ : Fintype σ₀) (_ : DecidableEq σ₀) (witt_vector_root_data : Type) (_ : Fintype witt_vector_root_data) (_ : DecidableEq witt_vector_root_data)
      (hp_decomp : Type) (_ : Fintype hp_decomp) (_ : DecidableEq hp_decomp) (N : ℕ) (_ : NeZero N) (h_sigma_map_2 : σ₀ ⊕ Unit → ℕ)
      (_ : ∀ γ, NeZero (h_sigma_map_2 γ)) (C : Type) (_ : Fintype C) (_ : DecidableEq C)
      (S : main_structure_main_existence_theorem w sc g c σ₀ witt_vector_root_data hp_decomp N h_sigma_map_2 C p),
      S.r_val = r_val ∧ Fintype.card C = (prime_ideal_degree p) ^ prime_ideal_conductor p ∧
      S.Φ S.D.c₀ = w.field_map p (Λ.scaled_y0 X) ∧
      S.u S.D.c₀ = w.field_map p (K.U.combine_2 (fun α => algebraic_closure_Q_in_C (pos α)) (K.weak_norm_gives_coverage fun α => h_open_cover.2 (pos α))
        fun α => X (pos α)) ∧
      w.field_map p S.u' = w.field_map p (K.U.combine_2 (fun α => algebraic_closure_Q_in_C (Function.update pos α₀ y α))
        (K.weak_norm_gives_coverage fun α => h_open_cover.2 _) fun α => X (Function.update pos α₀ y α)) ∧
      S.D.signed_divisors.τ = σ ∧ S.E.signed_divisors.τ = σ ∧ S.D.lo = lo ∧ S.D.hi = hi ∧ S.E.signed_divisors.matrix_entrywise_analytic_analytic_matrix_implicit_function = lo ∧
      S.E.lo = Real.exp g.η * hi ∧ S.E.hi = hi' := by
  obtain ⟨c₁, hc₁, hC⟩ := existence_of_interval_extension_sigma hH
  obtain ⟨c₂, -, hO⟩ := swap_structure.height_bound_for_large_conductor hH
  refine ⟨max c₁ c₂, le_max_of_le_left hc₁, ?_⟩
  intro c hc cF hcF w sc g r_val σ p κ _ _ K ν _ _ algebraic_closure_Q_in_C _ a delta_mul_preserves_relation Λ h_special_eigvec_2 h_open_cover hcard X hX existence_special_eigenvector x y lo hi hxy hσ hlo h_bound_66 hhi
    filtered_set_2 h_im_bound hQ pos hpos depth_bound_hypothesis α₀ hα₀ hy lo' hi' h_ball_bound_2 h_identity_fixes_period h1 h2 h3
  have I : interpolation_data_structure K algebraic_closure_Q_in_C a delta_mul_preserves_relation Λ X x y lo hi pos α₀ lo' hi' :=
    ⟨h_special_eigvec_2, h_open_cover, hcard, hX, existence_special_eigenvector, hxy, hσ, hlo, h_bound_66, hhi, filtered_set_2, h_im_bound, hQ, hpos, depth_bound_hypothesis, hα₀, hy, h_ball_bound_2⟩
  obtain ⟨shift_le_out, h_delta_bound_10, h_d_bound, h_exists_27, h_result_17⟩ :=
    hC c (le_of_max_le_left hc) cF hcF w sc g r_val σ p κ K ν algebraic_closure_Q_in_C a delta_mul_preserves_relation Λ X x y lo hi pos α₀ lo' hi' I h_identity_fixes_period h1 h2 h3
  obtain ⟨S, h_weighted_bound_5, hSE, hST, h_shift_bound, h_shift_bound_10, h_shift_bound_7⟩ := shift_le_out.existence_of_structured_object_main_existence_theorem
    (hO c (le_of_max_le_right hc) cF hcF w sc g r_val σ p κ K ν algebraic_closure_Q_in_C a delta_mul_preserves_relation Λ X x y lo hi pos α₀ lo' hi' I _ shift_le_out)
  refine ⟨_, inferInstance, inferInstance, _, inferInstance, inferInstance, _, inferInstance, inferInstance, _,
    inferInstance, _, inferInstance, shift_le_out.C, inferInstance, inferInstance, S, hST, shift_le_out.card_eq_degree_pow_conductor, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ⟩
  · simp only [main_structure_main_existence_theorem.Φ, h_shift_bound, h_weighted_bound_5, shift_le_out.c0_eq_lambda]
  · simp only [main_structure_main_existence_theorem.u, h_shift_bound_10, h_weighted_bound_5, shift_le_out.c0_eq_U_integral]
  · rw [h_shift_bound_7, shift_le_out.u_prime_eq_U_integral_updated]
  · rw [h_weighted_bound_5]; exact shift_le_out.hD.1
  · rw [hSE]; exact shift_le_out.hE.1
  · rw [h_weighted_bound_5]; exact h_delta_bound_10
  · rw [h_weighted_bound_5]; exact h_d_bound
  · rw [hSE]; exact shift_le_out.hE.2.1
  · rw [hSE]; exact h_exists_27
  · rw [hSE]; exact h_result_17

theorem main_existence_with_trivial_automorphism (hH : uniform_nonempty_property L) :
    ∃ c₀ : ℕ, 1000 ≤ c₀ ∧ ∀ c : ℕ, c₀ ≤ c → ∀ cF : ℕ, c ≤ cF →
    ∀ (w : main_construction_data_additive_combinatorics_sieve L) (sc : sieve_parameter_context) (g : Parameters) (r_val : ℝ) (σ : L ≃ₐ[ℚ] L) (p : transcendental_witness L) (κ : Type) [Fintype κ]
      [DecidableEq κ] (K : field_data_structure_main_existence_theorem w c cF sc g r_val σ p κ),
    ∀ (ν : Type) [Fintype ν] [DecidableEq ν] (algebraic_closure_Q_in_C : ν → ℕ) [∀ γ, NeZero (algebraic_closure_Q_in_C γ)]
      (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (delta_mul_preserves_relation : ℝ) (Λ : w.compatible_family_truncated_gauge_approximation sc ν algebraic_closure_Q_in_C a delta_mul_preserves_relation), delta_mul_preserves_relation ≤ (sc.T ^ 5)⁻¹ →
      ∀ h_open_cover : K.bounded_family_condition algebraic_closure_Q_in_C a, (Fintype.card ν : ℝ) ≤ r_val ^ 4 →
    ∀ X : ∀ γ, saturation_set → uniform_ball w.D (algebraic_closure_Q_in_C γ), proper_analytic_action_data (fun o γ => X γ o) → p_adic_norm_formula (Λ.scaled_y0 X) ^ 2 ≤ r_val ^ 6 →
    ∀ (x y : ν) (lo hi : ℝ), x ≠ y → σ ≠ 1 → g.β ≤ lo → lo ≤ hi → hi ≤ g.β * r_val ^ 2 →
      K.good_norm_condition (algebraic_closure_Q_in_C x) → K.good_norm_condition (algebraic_closure_Q_in_C y) → (algebraic_closure_Q_in_C y : ℝ) * K.Γ ≤ algebraic_closure_Q_in_C x →
    ∀ (pos : κ → ν), Function.Injective pos → (∀ α, K.good_norm_condition (algebraic_closure_Q_in_C (pos α))) → ∀ α₀ : κ, pos α₀ = x →
      y ∉ Set.range pos →
    ∀ (lo' hi' : ℝ), (∀ m μ, (auxiliary_nonneg_function g (K.iA α₀) (prime_power_exponent p) m μ : ℝ) ≠ 0 → lo' ≤ μ ∧ μ ≤ hi') →
      is_trivial_section (g := g) a x y 1 lo hi → lo ≤ lo' → prime_power_exponent p * hi ≤ (prime_ideal_degree p : ℝ) ^ prime_ideal_conductor p * lo / 2 →
      hi' ≤ Real.exp (-g.η) * lo * prime_power_exponent p →
    ∃ (σ₀ : Type) (_ : Fintype σ₀) (_ : DecidableEq σ₀) (witt_vector_root_data : Type) (_ : Fintype witt_vector_root_data) (_ : DecidableEq witt_vector_root_data)
      (hp_decomp : Type) (_ : Fintype hp_decomp) (_ : DecidableEq hp_decomp) (N : ℕ) (_ : NeZero N) (h_sigma_map_2 : σ₀ ⊕ Unit → ℕ)
      (_ : ∀ γ, NeZero (h_sigma_map_2 γ)) (C : Type) (_ : Fintype C) (_ : DecidableEq C)
      (S : main_structure_main_existence_theorem w sc g c σ₀ witt_vector_root_data hp_decomp N h_sigma_map_2 C p),
      S.r_val = r_val ∧ Fintype.card C = (prime_ideal_degree p) ^ prime_ideal_conductor p ∧
      S.Φ S.D.c₀ = w.field_map p (Λ.scaled_y0 X) ∧
      S.u S.D.c₀ = w.field_map p (K.U.combine_2 (fun α => algebraic_closure_Q_in_C (pos α)) (K.weak_norm_gives_coverage fun α => h_open_cover.2 (pos α))
        fun α => X (pos α)) ∧
      w.field_map p S.u' = w.field_map p (K.U.combine_2 (fun α => algebraic_closure_Q_in_C (Function.update pos α₀ y α))
        (K.weak_norm_gives_coverage fun α => h_open_cover.2 _) fun α => X (Function.update pos α₀ y α)) ∧
      S.D.signed_divisors.τ = 1 ∧ S.E.signed_divisors.τ = σ ∧ S.D.lo = lo ∧ S.D.hi = hi ∧ S.E.signed_divisors.matrix_entrywise_analytic_analytic_matrix_implicit_function = lo ∧ S.E.lo = lo' ∧
      S.E.hi = hi' ∧ ∀ a : 𝓞 L, p.1.ι (S.E.signed_divisors.τ • a) ^ ((p.1.P : ℕ) ^ (prime_ideal_conductor p - 1)) = p.1.ι a := by
  obtain ⟨c₁, hc₁, hC⟩ := existence_of_interval_extension_identity hH
  obtain ⟨c₂, -, hO⟩ := swap_structure.height_bound_for_large_conductor hH
  refine ⟨max c₁ c₂, le_max_of_le_left hc₁, ?_⟩
  intro c hc cF hcF w sc g r_val σ p κ _ _ K ν _ _ algebraic_closure_Q_in_C _ a delta_mul_preserves_relation Λ h_special_eigvec_2 h_open_cover hcard X hX existence_special_eigenvector x y lo hi hxy hσ hlo h_bound_66 hhi
    filtered_set_2 h_im_bound hQ pos hpos depth_bound_hypothesis α₀ hα₀ hy lo' hi' h_ball_bound_2 h_identity_fixes_period h1 h2 h3
  have I : interpolation_data_structure K algebraic_closure_Q_in_C a delta_mul_preserves_relation Λ X x y lo hi pos α₀ lo' hi' :=
    ⟨h_special_eigvec_2, h_open_cover, hcard, hX, existence_special_eigenvector, hxy, hσ, hlo, h_bound_66, hhi, filtered_set_2, h_im_bound, hQ, hpos, depth_bound_hypothesis, hα₀, hy, h_ball_bound_2⟩
  obtain ⟨shift_le_out, h_delta_bound_10, h_d_bound, h_exists_27, h_result_17⟩ :=
    hC c (le_of_max_le_left hc) cF hcF w sc g r_val σ p κ K ν algebraic_closure_Q_in_C a delta_mul_preserves_relation Λ X x y lo hi pos α₀ lo' hi' I h_identity_fixes_period h1 h2 h3
  obtain ⟨S, h_weighted_bound_5, hSE, hST, h_shift_bound, h_shift_bound_10, h_shift_bound_7⟩ := shift_le_out.existence_of_structured_object_main_existence_theorem
    (hO c (le_of_max_le_right hc) cF hcF w sc g r_val σ p κ K ν algebraic_closure_Q_in_C a delta_mul_preserves_relation Λ X x y lo hi pos α₀ lo' hi' I _ shift_le_out)
  refine ⟨_, inferInstance, inferInstance, _, inferInstance, inferInstance, _, inferInstance, inferInstance, _,
    inferInstance, _, inferInstance, shift_le_out.C, inferInstance, inferInstance, S, hST, shift_le_out.card_eq_degree_pow_conductor, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_⟩
  · simp only [main_structure_main_existence_theorem.Φ, h_shift_bound, h_weighted_bound_5, shift_le_out.c0_eq_lambda]
  · simp only [main_structure_main_existence_theorem.u, h_shift_bound_10, h_weighted_bound_5, shift_le_out.c0_eq_U_integral]
  · rw [h_shift_bound_7, shift_le_out.u_prime_eq_U_integral_updated]
  · rw [h_weighted_bound_5]; exact shift_le_out.hD.1
  · rw [hSE]; exact shift_le_out.hE.1
  · rw [h_weighted_bound_5]; exact h_delta_bound_10
  · rw [h_weighted_bound_5]; exact h_d_bound
  · rw [hSE]; exact shift_le_out.hE.2.1
  · rw [hSE]; exact h_exists_27
  · rw [hSE]; exact h_result_17
  · intro b
    rw [hSE, shift_le_out.hE.1]
    exact (iota_a_as_power_of_iota_sigma_a p K.frob b).symm

end additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem
