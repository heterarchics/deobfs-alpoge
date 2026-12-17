module

public import Proofs.spectral_approximation_main
public import Proofs.elliptic_curve_uniform_bound
public import Proofs.concentration_bounds
public import Proofs.equidistribution_approximation_bounds
public import Proofs.energy_form_additivity
public import Proofs.equidistribution_distance_bound_2

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem sqrt_scale_approximation : ∃ c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c →
    ∀ (m q : ℕ) [NeZero q] (a : bounded_measurable_function L) (X : product_finite_type → vec_mod_q E.w.D q), E.parameter_size_constraints_complexity_degree_bounds m a q → uniform_random_variable X →
      approximable_within_error E.w.toExt (Real.sqrt E.sc.T) (E.sc.T ^ 3)⁻¹ (E.ℛ.sieve_map_definition a q X) :=
  spectral_character_approximation.equidistribution_approximation_bounds.sqrt_scale_approximation

theorem convex_combination_bound_diophantine_approximation_main_10 : ∀ κ : ℕ, ∃ c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c →
    ∀ {ν μ : Type} [Fintype ν] [DecidableEq ν] [Fintype μ] [DecidableEq μ] (m : ℕ) (a : ν → bounded_measurable_function L)
      (q : ν → ℕ) [∀ i, NeZero (q i)] (X : ∀ i, product_finite_type → vec_mod_q E.w.D (q i)) (Γ : μ → Type) [∀ j, Fintype (Γ j)]
      (Y : ∀ j, product_finite_type → Γ j) (s : ν → ℝ≥0) (t : μ → ℝ≥0), (Fintype.card ν : ℝ) ≤ E.Z ^ κ →
      (Fintype.card μ : ℝ) ≤ E.Z ^ κ → (∀ i, E.parameter_size_constraints_complexity_degree_bounds m (a i) (q i)) → (∀ i, uniform_random_variable (X i)) → (∀ j, uniform_random_variable (Y j)) →
      (∀ j, Real.log (Fintype.card (Γ j)) ≤ E.Z ^ κ) → (∀ i, s i ≤ 1) → (∀ j, t j ≤ 1) →
      E.stewart_theorem_identity ((span_of_finset_pairwise Finset.univ fun i => s i • E.ℛ.sieve_map_definition (a i) (q i) (X i)) ⊞₂
        span_of_finset_pairwise Finset.univ fun j => t j • kernel_quotient_path_construction E.w.W (Y j)) :=
  spectral_character_approximation.equidistribution_approximation_bounds.convex_combination_bound_diophantine_approximation_main_10

theorem approximation_of_sum_by_average : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c →
    ∀ {ν : Type} [Fintype ν] [DecidableEq ν] (m : ℕ) (a : ν → bounded_measurable_function L) (q : ν → ℕ) [∀ i, NeZero (q i)]
      (X : ∀ i, product_finite_type → vec_mod_q E.w.D (q i)), (Fintype.card ν : ℝ) ≤ E.Z ^ κ → (∀ i, E.parameter_size_constraints_complexity_degree_bounds m (a i) (q i)) →
      E.family_independence X →
      dist (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 a q X)) (span_of_finset_pairwise Finset.univ fun i => E.eval_S (a i) (q i) (X i)) ≤ (E.Z ^ k)⁻¹ :=
  spectral_character_approximation.equidistribution_approximation_bounds.approximation_of_sum_by_average

theorem pointwise_lower_bound_on_sum : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c →
    ∀ {ν : Type} [Fintype ν] [DecidableEq ν] (m : ℕ) (a : ν → bounded_measurable_function L) (q : ν → ℕ) [∀ i, NeZero (q i)]
      (X : ∀ i, product_finite_type → vec_mod_q E.w.D (q i)), (Fintype.card ν : ℝ) ≤ E.Z ^ κ → (∀ i, E.parameter_size_constraints_complexity_degree_bounds m (a i) (q i)) →
      E.family_independence X → ∀ n : E.S.X, E.S.lub_value n = 0 → dist n filtration_data_field_galois_approximation.o ≤ E.A * E.sc.T →
        ∑ i, E.S.b (E.ℛ.sieve_map_definition (a i) (q i) (X i)) n - E.A * (E.Z ^ k)⁻¹ ≤ E.S.b (E.product_construction_diophantine_approximation_main_10 a q X) n :=
  spectral_character_approximation.equidistribution_approximation_bounds.pointwise_lower_bound_on_sum

theorem single_step : ∀ k : ℕ, ∃ c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c →
    ∀ (m q : ℕ) [NeZero q] (a : bounded_measurable_function L) (X : product_finite_type → vec_mod_q E.w.D q) {Γ : Type} [Fintype Γ] (T' : product_finite_type → Γ)
      (z v : E.w.W.M.F), E.parameter_size_constraints_complexity_degree_bounds m a q → uniform_random_variable (fun ω => (X ω, T' ω)) → stabilizer_of_coloring T' z → stabilizer_of_coloring T' v → E.stewart_theorem_identity z →
      E.stewart_theorem_identity v → inner_product_form (E.S.residual_map (E.ℛ.sieve_map_definition a q X ⊞₂ z)) (E.S.residual_map v) ≤ inner_product_form (E.S.residual_map z) (E.S.residual_map v) + (E.Z ^ k)⁻¹ :=
  spectral_character_approximation.equidistribution_approximation_bounds.single_step

theorem weighted_triangle_inequality : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c →
    ∀ (m q : ℕ) [NeZero q] (a : bounded_measurable_function L) (X : product_finite_type → vec_mod_q E.w.D q) {Γ : Type} [Fintype Γ] (T' : product_finite_type → Γ)
      (z : E.w.W.M.F) (v : E.S.R.F), E.parameter_size_constraints_complexity_degree_bounds m a q → uniform_random_variable (fun ω => (X ω, T' ω)) → stabilizer_of_coloring T' z → stabilizer_of_coloring T' v →
      z.step_mean = 0 → norm_from_origin z ≤ E.Z ^ κ → approximable_within_error E.w.toExt (E.Z ^ κ * Real.sqrt E.sc.T) (E.sc.T ^ 2)⁻¹ z →
      inner_product_form (E.S.residual_map (E.ℛ.sieve_map_definition a q X ⊞₂ z)) v ≤ inner_product_form (E.S.residual_map z) v + norm_from_origin v * (E.Z ^ k)⁻¹ :=
  spectral_character_approximation.equidistribution_approximation_bounds.weighted_triangle_inequality

theorem stability_under_perturbation : ∀ κ k : ℕ, ∃ k' c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c →
    ∀ {ν : Type} [Fintype ν] [DecidableEq ν] (m r : ℕ) (a : ν → bounded_measurable_function L) (q q' : ν → ℕ)
      [∀ i, NeZero (q i)] [∀ i, NeZero (q' i)] (X : ∀ i, product_finite_type → vec_mod_q E.w.D (q i))
      (X' : ∀ i, product_finite_type → vec_mod_q E.w.D (q' i)), (Fintype.card ν : ℝ) ≤ E.Z ^ κ →
      (∀ i, E.parameter_size_constraints_complexity_degree_bounds m (a i) (q i)) → (∀ i, E.parameter_size_constraints_complexity_degree_bounds m (a i) (q' i)) → (∀ i, E.closeness_condition m r (E.Z ^ k')⁻¹ (a i)) →
      (∀ i, E.good_norm_condition m r (q i)) → (∀ i, E.good_norm_condition m r (q' i)) → E.family_independence X → E.family_independence X' →
      (∀ i, probability_x (fun o => E.lift_to_power r (X i) o ≠ E.lift_to_power r (X' i) o) ≤ E.sc.τ / 8) →
      dist (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 a q X)) (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 a q' X')) ≤ (E.Z ^ k)⁻¹ :=
  spectral_character_approximation.equidistribution_approximation_bounds.stability_under_perturbation

theorem closeness_condition.mono {E : main_structure_spectral_character_approximation L} {m m' r r' : ℕ} {δ δ' : ℝ} {a : bounded_measurable_function L} (hm : m ≤ m') (hr : r ≤ r')
    (hδ : δ ≤ δ') (h : E.closeness_condition m r δ a) : E.closeness_condition m' r' δ' a := by
  have hY : (1 : ℝ) ≤ E.sc.Y := by
    have kernel_nonzero_2 : E.sc.ω.S.Nonempty := by
      by_contra hS
      rw [Finset.not_nonempty_iff_eq_empty] at hS
      have h1 := E.sc.ω.gaussian_sum_one_dim_bound
      rw [hS, Finset.sum_empty] at h1
      exact zero_ne_one h1
    obtain ⟨P, hP⟩ := kernel_nonzero_2
    have h7 : (7 : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast E.sc.ω.prime_lower_bound_2 P hP
    linarith [(E.sc.scaled_component_has P hP).2]
  have hP1 : 1 ≤ E.P := E.p.1.P.prop.one_lt.le
  have depth_bound_hypothesis : ∀ q, E.good_norm_condition m' r' q → E.good_norm_condition m r q := by
    rintro q ⟨h1, h2, h3⟩
    refine ⟨le_trans ?_ h1, le_trans ?_ h2, h3⟩
    · exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hY hm) (by positivity)
    · exact Nat.mul_le_mul (Nat.pow_le_pow_right hP1 hr) le_rfl
  have hres : ∀ {q : ℕ} (X : product_finite_type → vec_mod_q E.w.D q) (o : product_finite_type),
      E.lift_to_power r X o = fun j => ZMod.castHom (pow_dvd_pow E.P hr) (ZMod (E.P ^ r)) (E.lift_to_power r' X o j) := by
    intro q X o
    funext j
    simp [main_structure_spectral_character_approximation.lift_to_power, basis_repr_to_zmod]
  intro q q' _ _ X X' hq hq' hX hX' hpr
  refine le_trans ?_ hδ
  refine h q q' X X' (depth_bound_hypothesis q hq) (depth_bound_hypothesis q' hq') hX hX' (le_trans ?_ hpr)
  unfold probability_x
  refine measureReal_mono (fun o ho => ?_) (measure_ne_top _ _)
  simp only [Set.mem_setOf_eq] at ho ⊢
  intro heq
  apply ho
  rw [hres X o, hres X' o, heq]

end spectral_character_approximation.main_structure_spectral_character_approximation

end
