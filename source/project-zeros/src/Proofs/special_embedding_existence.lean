module

public import Proofs.automorphism_energy
public import Proofs.galois_separation_bounds
public import Proofs.pair_extension_independence
public import Proofs.galois_invariance_property

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.structured_embedding_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.swap_decomposition_construction
open additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.swap_decomposition_construction.pair_extension_independence entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem existence_of_special_embedding_for_distinct_indices {w : field_galois_approximation.main_construction_data_additive_combinatorics_sieve L} {sc : sieve_parameter_context} {g : Parameters} {c : ℕ} (sieve_card_bound : w.full_approximation_property_field_sieve_construction c sc g) (hc₂ : 2 ≤ c)
    {ι : Type} [Fintype ι] [DecidableEq ι] {q : ι → ℕ} [∀ z, NeZero (q z)] {X : ∀ z, product_finite_type → vec_mod_q w.D (q z)}
    (hX : uniform_random_variable fun o z => X z o) {x y : ι} (hxy : x ≠ y)
    (log_height_upper_bound_height_bounds_and_monotonicity : ∀ z, sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ q z) :
    ∀ P ∈ sc.ω.S, ∃ E : (ne_pair_subtype x y ⊕ Unit) × (L ≃ₐ[ℚ] L) → product_finite_type → ZMod ((P : ℕ) ^ sc.n),
      w.evasion_condition_field_sieve_construction_2 P sc.n (sc.τ / 4) E (fun γ => w.twisted_module_map 1 (pair_extension_def X x y γ)) := by
  have hT := sc.sc_T_lower_bound
  have analytic_approx : (1 : ℝ) ≤ sc.T := by linarith
  have hβ : 1 ≤ g.β := (one_le_pow₀ analytic_approx).trans sieve_card_bound.1.2.2.2.1
  have hY : 0 ≤ sc.Y := by
    obtain ⟨P, hP⟩ : sc.ω.S.Nonempty :=
      Finset.nonempty_of_sum_ne_zero (f := sc.ω.w) (by rw [sc.ω.gaussian_sum_one_dim_bound]; norm_num)
    exact (Nat.cast_nonneg _).trans (sc.scaled_component_has P hP).2
  have h_bounded_dep_3 : ∀ i, sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ lifted_weight_fn q x y i := by
    rintro (γ | ⟨⟩)
    · exact log_height_upper_bound_height_bounds_and_monotonicity γ.1
    · exact log_height_upper_bound_height_bounds_and_monotonicity y
  have hU := independent_preserved_under_pair_extension hX hxy
  intro P hP
  have hPs : P ∈ w.multiplicative_submultiplicative := sieve_card_bound.2.2.1.2.1 (Finset.mem_coe.mpr hP)
  set B : ℝ := g.β * sc.T with b_def
  have hB : 100 ≤ B := by nlinarith
  set M : ℕ := ⌊B ^ 2⌋₊ with matrix_def_proof
  have hM1 : B ^ 2 - 1 < (M : ℝ) := Nat.sub_one_lt_floor _
  have hM2 : (M : ℝ) ≤ B ^ 2 := Nat.floor_le (sq_nonneg _)
  have m_pos_2 : (0 : ℝ) < M := by nlinarith
  have m_positive : 0 < M := by exact_mod_cast m_pos_2
  have h_diag : ((P : ℕ) : ℝ) ≤ sc.Y := (sc.scaled_component_has P hP).2
  have h_find_spec : (0 : ℝ) < ((P : ℕ) : ℝ) ^ sc.n := pow_pos (by exact_mod_cast P.2.pos) _
  obtain ⟨E, hE⟩ := w.existence_of_modular_bound hPs sc.n (q := lifted_weight_fn q x y) ((P : ℕ) ^ sc.n * M)
    (Nat.le_mul_of_pos_right _ m_positive)
    (fun i => by
      have h₁ := h_bounded_dep_3 i
      have h₂ : ((P : ℕ) : ℝ) ^ sc.n * M ≤ sc.Y ^ sc.n * B ^ c :=
        mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) h_diag _)
          (hM2.trans (pow_le_pow_right₀ (by linarith) hc₂)) m_pos_2.le (pow_nonneg hY _)
      exact_mod_cast h₂.trans h₁)
    (pair_extension_def X x y) hU
  refine ⟨E, hE.1, fun α τ' => (hE.2 α τ').trans ?_⟩
  have hτ : g.β⁻¹ ≤ sc.τ := sieve_card_bound.1.1.2
  push_cast
  rw [mul_comm (Fintype.card w.D : ℝ), mul_div_mul_left _ _ h_find_spec.ne',
    div_le_div_iff₀ m_pos_2 (by norm_num)]
  have beta_ne_zero : 0 < g.β := by linarith
  have hd : (Fintype.card w.D : ℝ) ≤ sc.T := by
    have h₁ : (Fintype.card w.D : ℝ) < 2 ^ Fintype.card w.D := by exact_mod_cast Nat.lt_two_pow_self
    have hc := (entropy_admissibility.galois_invariance_of_property w.entropy_admissible 1).card_le
    have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat : w.supported_by_K_only ≤ sc.T := by
      have eval_sum_result := sieve_card_bound.2.2.2
      have hc1 := (entropy_admissibility.galois_invariance_of_property w.entropy_admissible 1).one_le
      nlinarith [le_self_pow₀ hc1 (show (10 : ℕ) ≠ 0 by norm_num)]
    linarith
  have v_le_bound_expr : (Fintype.card w.D : ℝ) * 4 ≤ g.β⁻¹ * (B ^ 2 / 2) := by
    have : g.β⁻¹ * (B ^ 2 / 2) = g.β * sc.T ^ 2 / 2 := by
      rw [b_def]; field_simp
    rw [this]
    nlinarith
  calc (Fintype.card w.D : ℝ) * 4 ≤ g.β⁻¹ * (B ^ 2 / 2) := v_le_bound_expr
    _ ≤ sc.τ * M := mul_le_mul hτ (by nlinarith) (by positivity) (by linarith [inv_pos.mpr beta_ne_zero])

def construct_from_pair_data (w : field_galois_approximation.main_construction_data_additive_combinatorics_sieve L) (sc : sieve_parameter_context) (g : Parameters) (c : ℕ) {ι : Type} [Fintype ι] [DecidableEq ι] (q : ι → ℕ)
    [∀ z, NeZero (q z)] (X : ∀ z, product_finite_type → vec_mod_q w.D (q z)) (x y : ι) (hxy : x ≠ y) (a : ι → bounded_measurable_function L)
    (τ : L ≃ₐ[ℚ] L) (scaled_power_matrix : ℝ) (sieve_card_bound : w.full_approximation_property_field_sieve_construction c sc g) (hc₂ : 2 ≤ c)
    (hcard : (Fintype.card w.D : ℝ) * Fintype.card ι ≤ sc.T) (h_main_implication_2 : ∀ z, bounded_measurable_function.is_pull_family g sc.n (a z))
    (h_key_result_3 : g.β ≤ scaled_power_matrix) (consistency_condition_masking : scaled_power_matrix ≤ g.β * sc.T ^ 2)
    (hint : ∀ k μ, a y τ k μ ≤ a x τ k μ ∧ a x τ (k + 1) μ ≤ a y τ k μ)
    (sieve_nonzero_cond : ∀ k μ, (a x τ k μ : ℝ) - a y τ k μ ≠ 0 →
      g.β / sc.T ^ 2 ≤ scaled_power_matrix * ((a x τ k μ : ℝ) - a y τ k μ) ∧ scaled_power_matrix * ((a x τ k μ : ℝ) - a y τ k μ) ≤ μ)
    (heq : ∀ τ', τ' ≠ τ → a x τ' = a y τ') (hX : uniform_random_variable fun o z => X z o)
    (h_card_bound_61 : (Fintype.card (dependent_type_on_complement w q x y) : ℝ) ≤ Real.exp sc.T)
    (h_destruct : (Fintype.card (vec_mod_q w.D (q y)) : ℝ) ≤ Real.exp sc.T)
    (log_height_upper_bound_height_bounds_and_monotonicity : ∀ z, sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ q z ∧ (Fintype.card w.D : ℝ) * Real.log (q z) ≤ sc.T)
    (hN : (q y : ℝ) * sc.T ^ c ≤ q x) :
    structured_data w sc g c (ne_pair_subtype x y) Unit (dependent_type_on_complement w q x y) (vec_mod_q w.D (q y)) (q x) (lifted_weight_fn q x y) where
  j := ()
  τ := τ
  card := by rw [Fintype.card_congr (decode_node x y hxy)]; exact hcard
  a := fun i => a (decode_node x y hxy i.1) i.2
  iterative_join := fun i => (h_main_implication_2 _ i.2).1
  consistent_weighting_4 := fun i => (h_main_implication_2 _ i.2).2.1
  le_one := fun i => (h_main_implication_2 _ i.2).2.2
  scaled_power_matrix := scaled_power_matrix
  beta_le_complexity := h_key_result_3
  masking_complexity_bound := consistency_condition_masking
  int := hint
  distance_p1X_2L := sieve_nonzero_cond
  eq := heq
  X := X x
  T₀ := fun o γ => X γ.1 o
  T₁ := X y
  card_le_exp_t_2 := h_card_bound_61
  card_le_exp_t := h_destruct
  unit_interval_measure := split_preserves_property hX hxy
  U := pair_extension_def X x y
  proper_action_2 := fun i => component_independence_pair_extension_independence (independent_preserved_under_pair_extension hX hxy) i
  measurable_inl_x := fun γ _ _ h => congrFun h γ
  measurable_on_inr := fun _ _ _ h => h
  h_galois_bound_3 := by
    rintro (γ | ⟨⟩)
    · exact log_height_upper_bound_height_bounds_and_monotonicity γ.1
    · exact log_height_upper_bound_height_bounds_and_monotonicity y
  galois_embedding := existence_of_special_embedding_for_distinct_indices sieve_card_bound hc₂ hX hxy fun z => (log_height_upper_bound_height_bounds_and_monotonicity z).1
  h_galois_bound_4 := ⟨hN, (log_height_upper_bound_height_bounds_and_monotonicity x).2⟩

theorem analytic_bound_T_v2 {d supported_by_K_only T β τ Q Υ bounded_analytic_matrix_approximation : ℝ} (hT : 100 ≤ T) (hβ : 1 ≤ β) (hτ : β⁻¹ ≤ τ) (hd : d ≤ T)
    (moller_character_formula : 0 ≤ d) (supported_by_k_3 : supported_by_K_only ≤ T) (h_supported_by_k_2 : 1 ≤ supported_by_K_only) (hQ : 1 ≤ Q) (h_polarization : bounded_analytic_matrix_approximation ≤ supported_by_K_only ^ 3 * T ^ 62 * Q + 1)
    (lo_sq_bound : (β * T) ^ 80 ≤ Υ ^ 2) : d * bounded_analytic_matrix_approximation / (Q * Υ ^ 2) ≤ τ / 4 := by
  have analytic_approx : (1 : ℝ) ≤ T := by linarith
  have beta_ne_zero : 0 < β := by linarith
  have h_upsilon_sq_pos : 0 < Υ ^ 2 := lt_of_lt_of_le (by positivity) lo_sq_bound
  rw [div_le_iff₀ (by positivity)]
  have hc3 : supported_by_K_only ^ 3 ≤ T ^ 3 := pow_le_pow_left₀ (by linarith) supported_by_k_3 3
  have pow_succ_rewrite : 1 ≤ T ^ 65 * Q := by nlinarith [one_le_pow₀ (n := 65) analytic_approx]
  have hB1 : supported_by_K_only ^ 3 * T ^ 62 * Q + 1 ≤ 2 * T ^ 65 * Q := by
    have : supported_by_K_only ^ 3 * T ^ 62 * Q ≤ T ^ 3 * T ^ 62 * Q := by gcongr
    nlinarith
  have h1 : d * bounded_analytic_matrix_approximation ≤ 2 * T ^ 66 * Q := by
    calc d * bounded_analytic_matrix_approximation ≤ d * (2 * T ^ 65 * Q) := mul_le_mul_of_nonneg_left (h_polarization.trans hB1) moller_character_formula
      _ ≤ T * (2 * T ^ 65 * Q) := mul_le_mul_of_nonneg_right hd (by positivity)
      _ = 2 * T ^ 66 * Q := by ring
  have one_minus_s_sq : 8 ≤ T ^ 14 := le_trans (by norm_num) (le_trans hT (le_self_pow₀ analytic_approx (by norm_num)))
  have h_beta_pow_bound : β ≤ β ^ 80 := le_self_pow₀ hβ (by norm_num)
  have h2 : 2 * T ^ 66 * Q * (4 * β) ≤ Q * (β * T) ^ 80 := by
    have e : (β * T) ^ 80 = β ^ 80 * (T ^ 14 * T ^ 66) := by ring
    rw [e]
    have h_pow_pos : 0 ≤ T ^ 66 := by positivity
    have : 8 * β * T ^ 66 ≤ β ^ 80 * (T ^ 14 * T ^ 66) := by
      have := mul_le_mul h_beta_pow_bound (mul_le_mul_of_nonneg_right one_minus_s_sq h_pow_pos) (by positivity) (by positivity)
      linarith
    nlinarith
  calc d * bounded_analytic_matrix_approximation ≤ 2 * T ^ 66 * Q := h1
    _ = β⁻¹ / 4 * (2 * T ^ 66 * Q * (4 * β)) := by field_simp
    _ ≤ β⁻¹ / 4 * (Q * (β * T) ^ 80) := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ ≤ τ / 4 * (Q * Υ ^ 2) :=
        mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left lo_sq_bound (by linarith)) (by positivity) (by
          have := inv_pos.mpr beta_ne_zero; linarith)

theorem swap_equivariant_assignment {ι : Type} [Fintype ι] [DecidableEq ι] {x y : ι} (a : ι → bounded_measurable_function L) (hxy : x ≠ y)
    (τ : L ≃ₐ[ℚ] L) (heq : ∀ τ', τ' ≠ τ → a x τ' = a y τ') (p : Option (ne_pair_subtype x y ⊕ Unit) × (L ≃ₐ[ℚ] L)) :
    a (decode_node x y hxy (@Equiv.swap _ (Classical.decEq _) (none, τ) (some (.inr ()), τ) p).1)
        (@Equiv.swap _ (Classical.decEq _) (none, τ) (some (.inr ()), τ) p).2 =
      (if decode_node x y hxy p.1 = x then a y else if decode_node x y hxy p.1 = y then a x else a (decode_node x y hxy p.1))
        p.2 := by
  obtain ⟨β, τ'⟩ := p
  have n0 : decode_node x y hxy none = x := rfl
  have ny : decode_node x y hxy (some (.inr ())) = y := rfl
  rcases β with _ | z | ⟨⟩
  · by_cases hτ : τ' = τ
    · subst hτ
      simp [Equiv.swap_apply_def, n0, ny]
    · simp [Equiv.swap_apply_def, n0, hτ, heq τ' hτ]
  · have nz : decode_node x y hxy (some (.inl z)) = z.1 := rfl
    simp [Equiv.swap_apply_def, nz, z.2.1, z.2.2]
  · by_cases hτ : τ' = τ
    · subst hτ
      simp [Equiv.swap_apply_def, n0, ny, hxy.symm]
    · simp [Equiv.swap_apply_def, ny, hτ, hxy.symm, (heq τ' hτ).symm]

end spectral_character_approximation.structured_embedding_approximation

end
