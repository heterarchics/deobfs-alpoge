module

public import Proofs.lift_extension_structure

import Proofs.zmod_reduction_lift

import Proofs.convex_lift_interpolation

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace entropy_decomposition_determinant.probabilistic_independence_bounds

open normed_smul_metric_space katet_metric_space

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p}

def matrix_patch {n : ℕ} (x y : modular_function_space W n) (α : ℝ≥0) : modular_function_space W n := fun E => (1 - α) • x E ⊞₂ α • y E

abbrev modular_function_space.mul {n : ℕ} (c : ℝ≥0) (x : modular_function_space W n) : modular_function_space W n := fun E => c • x E

structure bounded_lattice_hom_structure (D : dense_data_structure W) (n : ℕ) (η l : ℝ) where
  G : ℕ → modular_function_space W n
  f : ℕ → modular_function_space W n
  q : ℕ → modular_function_space W n
  G_at_zero_vanishes : ∀ E, G 0 E = 0
  G_satisfies_property : ∀ j ≤ n, eqv_and_measurable_structure (G j)
  cocycle_well_defined : ∀ j ≤ n, ∀ E E', (∀ ω, (p : ZMod (p ^ n)) ^ j ∣ E ω - E' ω) → G j E = G j E'
  g_invariant_under_unit_scaling : ∀ j ≤ n, ∀ (β : (ZMod (p ^ n))ˣ) E, uniform_random_variable E → G j (fun ω => β * E ω) = G j E
  g_monotone_in_gamma_and_level : ∀ j j', j ≤ j' → j' ≤ n → Le (G j) (G j')
  g_bounded_by_scaled_W : ∀ j ≤ n, Le (G j) (kernel_quotient_path_construction W)
  inner_product_top_with_g_formula : ∀ j ≤ n, ∀ E, uniform_random_variable E → inner_product_form (kernel_quotient_path_construction W E) (G j E) = j * log_ratio_expr η ∧ norm_from_origin (G j E) ^ 2 = j * log_ratio_expr η
  g_satisfies_truncated_pairing : ∀ j ≤ n, ∀ E, uniform_random_variable E →
    corner_distance_structure (weighted_sum_construction_probabilistic_independence_bounds W n E) (G j E) (digit_weighted_sum D n (fun i => if i < j then interval_indicator_probabilistic_independence_bounds_3 η l else 0) E)
  shifted_proper_analytic : ∀ j < n, ∀ L L', uniform_random_variable (shifted_pair L L') →
    G (j + 1) (fun ω => L ω + p * L' ω) ⊞₂ G j L' = G (j + 1) L ⊞₂ G j L'
  transform_G_has_property : ∀ j < n, eqv_and_measurable_structure (f j)
  gauss_sum_le_W_bound : ∀ j < n, Le (f j) (kernel_quotient_path_construction W)
  norm_sq_eq_log_p : ∀ j < n, ∀ E, uniform_random_variable E → norm_from_origin (f j E) ^ 2 = Real.log p + j * log_ratio_expr η
  h_cocycle_well_def : ∀ j < n, ∀ E E', (∀ ω, (p : ZMod (p ^ n)) ^ (j + 1) ∣ E ω - E' ω) → f j E = f j E'
  gauss_sum_le_self : ∀ j < n, Le (f j) (f j)
  gauss_sum_shift_by_p : ∀ j < n, ∀ L L', uniform_random_variable (shifted_pair L L') → f j (fun ω => L ω + p * L' ω) ⊞₂ G j L' = f j L ⊞₂ G j L'
  cocycle_le : ∀ j < n, Le (G (j + 1)) (f j)
  h_eqv_measurable : ∀ j < n, eqv_and_measurable_structure (q j)
  q_congruence : ∀ j < n, ∀ E E', (∀ ω, (p : ZMod (p ^ n)) ^ (j + 1) ∣ E ω - E' ω) → q j E = q j E'
  unit_of_q_unit : ∀ j < n, ∀ (β : (ZMod (p ^ n))ˣ) E, uniform_random_variable E → q j (fun ω => β * E ω) = q j E
  q_le_self : ∀ j < n, Le (q j) (q j)
  q_satisfies_weight_condition : ∀ j < n, Le (q j) fun E => upper_bound_nnreal η l • kernel_quotient_path_construction W E
  cocycle_norm_bound : ∀ j < n, ∀ E, uniform_random_variable E → norm_from_origin (q j E) ≤ 2 * l * √(n + 1)
  cocycle_action : ∀ j < n, ∀ L L', uniform_random_variable (shifted_pair L L') →
    q j (fun ω => L ω + p * L' ω) ⊞₂ upper_bound_nnreal η l • G j L' = q j L ⊞₂ upper_bound_nnreal η l • G j L'
  weighted_sum_equivalence : ∀ j < n, ∀ α ≤ 1, eqv_and_measurable_structure (matrix_patch (G j) (G (j + 1)) α) ∧ Le (matrix_patch (G j) (G (j + 1)) α) (kernel_quotient_path_construction W) ∧
    Le (G j) (matrix_patch (G j) (G (j + 1)) α)
  interpolation_inner_product : ∀ j < n, ∀ α ≤ 1, ∀ α' ≤ 1, ∀ E, uniform_random_variable E →
    inner_product_form (matrix_patch (G j) (G (j + 1)) α E) (matrix_patch (G j) (G (j + 1)) α' E) = (j + α * α') * log_ratio_expr η
  interpolation_additive_shift : ∀ j < n, ∀ α ≤ 1, ∀ L L', uniform_random_variable (shifted_pair L L') →
    matrix_patch (G j) (G (j + 1)) α (fun ω => L ω + p * L' ω) ⊞₂ G j L' = matrix_patch (G j) (G (j + 1)) α L ⊞₂ G j L'
  lift_pair_integrality : ∀ j < n, ∀ α ≤ 1, ∀ E E', uniform_random_variable (shifted_pair E E') → subgaussian_moment_bound (matrix_patch (G j) (G (j + 1)) α E) ∧ subgaussian_moment_bound (q j E) ∧
    subgaussian_moment_bound (matrix_patch (G j) (G (j + 1)) α E ⊞₂ G j E') ∧ subgaussian_moment_bound (q j E ⊞₂ upper_bound_nnreal η l • G j E')
  lifted_element_property : ∀ j < n, ∀ x, x = f j ∨ x = G (j + 1) → ∀ E₁ E₂, uniform_random_variable (shifted_pair E₁ E₂) →
    let X := approximation_step_frobenius_approximation_convergence (modular_function_space.mul l.toNNReal x) (modular_function_space.mul l.toNNReal (G j)) E₁ E₂
    (∀ {Δ : Type} (Z : product_finite_type → Δ) (y : OnePoint (ZMod p) → W.M.F) (C : Finset (OnePoint (ZMod p))) s,
      Indep (shifted_pair E₁ E₂) Z → (∀ v ∈ C, stabilizer_of_coloring Z (y v)) →
      fibonacci_map_zmod_p p C (fun v => X v ⊞₂ y v) s = fibonacci_map_zmod_p p C X s ⊞₂ fibonacci_map_zmod_p p C y s) ∧
    is_nonpositive_on_special_set (fibonacci_map_zmod_p p (small_primes_finset p) X (6 : ZMod p)) ∧
    step_indicator_diff_orthogonal_pair_lattice_steps W (average_gap η l) (fibonacci_map_zmod_p p (small_primes_finset p) X (6 : ZMod p)) = approximation_step_frobenius_approximation_convergence (q j) (modular_function_space.mul (upper_bound_nnreal η l) (G j)) E₁ E₂ (6 : ZMod p)
  scaled_lift_distance_bound : ∀ j < n, ∀ ρ : ℝ≥0, 1 ≤ ρ → eqv_and_measurable_structure (meet_ladder W l.toNNReal (modular_function_space.mul ρ (q j))) ∧ ∀ E, uniform_random_variable E →
    dist (meet_ladder W l.toNNReal (modular_function_space.mul ρ (q j)) E) (l.toNNReal • G (j + 1) E) ^ 2 ≤ l ^ 2 / ρ
  cocycle_shift_bound : ∀ j < n, ∀ c ϱ : ℝ≥0, c ≤ ϱ → ∀ E E' : product_finite_type → ZMod (p ^ n), uniform_random_variable (shifted_pair E E') →
    preserves_truncation E (c • kernel_quotient_path_construction W (fun ω => E ω + p * E' ω) ⊞₂ ϱ • G j E') = c • f j E
  interpolation_cardinality_bound : ∀ j < n, ∀ α : ℝ≥0, α ≤ 1 → ∀ (C : Finset (OnePoint (ZMod p))) E₁ E₂ s, uniform_random_variable (shifted_pair E₁ E₂) →
    2 * Real.exp (log_ratio_expr η) ≤ C.card * (α : ℝ) →
    let c : ℝ≥0 := (lo η l).toNNReal
    let x := fun v => c • approximation_step_frobenius_approximation_convergence (matrix_patch (G j) (G (j + 1)) α) (G j) E₁ E₂ v
    norm_from_origin (fibonacci_map_zmod_p p C x s) ^ 2 = C.card ^ 2 * norm_from_origin (x s) ^ 2 - 2 * C.card * α * lo η l * (hi_expand η l - lo η l) +
      (hi_expand η l ^ 2 - lo η l ^ 2) ∧
    dist (fibonacci_map_zmod_p p C x s) ((C.card : ℝ≥0) • x s) ^ 2 = hi_expand η l ^ 2 - lo η l ^ 2 ∧
    dist (((C.card : ℝ≥0) * c)⁻¹ • fibonacci_map_zmod_p p C x s)
      (approximation_step_frobenius_approximation_convergence (matrix_patch (G j) (G (j + 1)) (α - (C.card : ℝ≥0)⁻¹)) (matrix_patch (G j) (G (j + 1)) (C.card : ℝ≥0)⁻¹) E₁ E₂ s) ≤
      η * √(2 * log_ratio_expr η) / C.card
  cardinality_ge_three_construction : ∀ j < n, ∀ (C : Finset (OnePoint (ZMod p))) E₁ E₂ s, uniform_random_variable (shifted_pair E₁ E₂) → 3 ≤ C.card →
    let Φ := approximation_step_frobenius_approximation_convergence (q j) (modular_function_space.mul (upper_bound_nnreal η l) (G j)) E₁ E₂
    dist (fibonacci_map_zmod_p p C Φ s) ((C.card : ℝ≥0) • Φ s) ≤ 7 * l * √(log_ratio_expr η)

open lift_reduction_interpolation in
private theorem step_finite_decomposition.monotonicity_of_up_lift [W.IsDense] {D : dense_data_structure W} {η l : ℝ} (h : valid_params_probabilistic_independence_bounds p η l) (T : step_finite_decomposition D η l) {n j j' : ℕ}
    (hj : j ≤ j') (hn : j' ≤ n) : Le ((T.G j).up n) ((T.G j').up n) := by
  induction j', hj using Nat.le_induction with
  | base => exact lift_reduction_interpolation.monotonicity_of_up_lift hn (T.good j).flat
  | succ i hji ih =>
    have opaque_X_property_from_group_data : i ≤ n := i.le_succ.trans hn
    obtain ⟨O, hG', -⟩ := T.step i
    have hle := lift_reduction_interpolation.monotonicity_of_up_lift hn
      ((O.lift_one_zero_up_succ h (T.good i)).mono h (T.good i) hG' le_rfl fun _ _ => zero_le)
    rw [up_composition_lemma i.le_succ hn] at hle
    exact Le.trans (up_preserves_property_lift_interpolation_and_zmod_reduction_3 (hji.trans opaque_X_property_from_group_data) (T.good j).output_satisfies).eqv (up_preserves_property_lift_interpolation_and_zmod_reduction_3 opaque_X_property_from_group_data (T.good i).output_satisfies)
      (up_preserves_property_lift_interpolation_and_zmod_reduction_3 hn (T.good (i + 1)).output_satisfies).eqv (ih opaque_X_property_from_group_data) hle

namespace lift_reduction_interpolation

variable {j n : ℕ}

private theorem convex_combination_commutes_with_up (x y : modular_function_space W j) (α : ℝ≥0) : matrix_patch (x.up n) (y.up n) α = (matrix_patch x y α).up n := rfl

private theorem scalar_mul_commutes_with_lift (c : ℝ≥0) (x : modular_function_space W j) : modular_function_space.mul c (x.up n) = (modular_function_space.mul c x).up n := rfl

variable [W.IsDense] {D : dense_data_structure W} {η l : ℝ} {G : modular_function_space W j} {O : valuation_lift_structure D η l G} (h : valid_params_probabilistic_independence_bounds p η l) (hG : good_function_structure_probabilistic_independence_bounds D η l j G)
  (hj : j + 1 ≤ n) {G' q x : modular_function_space W (j + 1)} {E₁ E₂ : product_finite_type → ZMod (p ^ n)}

include h hG hj

private theorem lift_invariance_under_E_decomposition {ϱ : ℝ≥0} {γ} (hx : O.Lift ϱ γ x) (hE : uniform_random_variable (shifted_pair E₁ E₂)) :
    x.up n (fun ω => E₁ ω + p * E₂ ω) ⊞₂ ϱ • G.up n E₂ = x.up n E₁ ⊞₂ ϱ • G.up n E₂ := by
  rw [← up_composition_lemma j.le_succ hj G]
  exact up_preserves_additive_shift_invariance (y := modular_function_space.mul ϱ (G.up (j + 1))) hj (fun _ _ => hx.shift h hG le_rfl) hE

private theorem lift_produces_elements {ϱ : ℝ≥0} {γ} (hx : O.Lift ϱ γ x) (hE : uniform_random_variable (shifted_pair E₁ E₂)) :
    subgaussian_moment_bound (x.up n E₁) ∧ subgaussian_moment_bound (x.up n E₁ ⊞₂ ϱ • G.up n E₂) := by
  rw [← up_composition_lemma j.le_succ hj G]
  exact hx.lift_pair_integrality h hG (O.lift_zero_scalar h hG ϱ) (zmod_reduction_pair_property hj hj hE)

private theorem lift_scaling_existence (hG' : O.Lift 1 (interval_indicator_probabilistic_independence_bounds_3 η l) G') {α : ℝ≥0} (hα : α ≤ 1) :
    ∃ x, O.Lift 1 (α • interval_indicator_probabilistic_independence_bounds_3 η l) x ∧ matrix_patch (G.up n) (G'.up n) α = x.up n := by
  refine ⟨_, lift_convex_combination_lift_interpolation_and_zmod_reduction_3 h hG hG' hα, ?_⟩
  rw [← up_composition_lemma j.le_succ hj G, convex_combination_commutes_with_up]
  rfl

variable (hG' : O.Lift 1 (interval_indicator_probabilistic_independence_bounds_3 η l) G') (hq : O.Lift (upper_bound_nnreal η l) (min_gap_nnreal η l) q)

section section_name_17

variable {α α' : ℝ≥0} (hα : α ≤ 1)

private theorem interpolation_formula_lift_interpolation_and_zmod_reduction : matrix_patch (G.up n) (G'.up n) α =
    modular_function_space.up n (fun E : product_finite_type → ZMod (p ^ (j + 1)) => (1 - α) • G.up (j + 1) E ⊞₂ α • G' E) := by
  rw [← up_composition_lemma (Nat.le_succ j) hj G]
  rfl

include hG' hα

private theorem weighted_sum_equivalence : eqv_and_measurable_structure (matrix_patch (G.up n) (G'.up n) α) ∧ Le (matrix_patch (G.up n) (G'.up n) α) (kernel_quotient_path_construction W) ∧
    Le (G.up n) (matrix_patch (G.up n) (G'.up n) α) := by
  have L := lift_convex_combination_lift_interpolation_and_zmod_reduction_3 h hG hG' hα
  have h_zero_smul := valuation_lift_structure.lift_zero_scalar h hG O 1
  rw [interpolation_formula_lift_interpolation_and_zmod_reduction h hG hj]
  refine ⟨up_preserves_property_lift_interpolation_and_zmod_reduction_3 hj L.output_satisfies, up_preserves_canonical_bound hj L.output_satisfies.eqv (by simpa only [one_smul] using L.le), ?_⟩
  rw [← up_composition_lemma (Nat.le_succ j) hj G]
  refine monotonicity_of_up_lift hj ?_
  have := h_zero_smul.mono h hG L le_rfl (fun μ _ => by simp)
  simpa only [one_smul] using this

private theorem interpolation_inner_product (hα' : α' ≤ 1) (hE : uniform_random_variable E₁) :
    inner_product_form (matrix_patch (G.up n) (G'.up n) α E₁) (matrix_patch (G.up n) (G'.up n) α' E₁) = (j + α * α') * log_ratio_expr η := by
  rw [interpolation_formula_lift_interpolation_and_zmod_reduction h hG hj, interpolation_formula_lift_interpolation_and_zmod_reduction h hG hj]
  exact pairing_of_weighted_sums_formula h hG hG' hα hα' (zmod_reduction_preserves_property hj hE)

private theorem interpolation_additive_shift (hE : uniform_random_variable (shifted_pair E₁ E₂)) :
    matrix_patch (G.up n) (G'.up n) α (fun ω => E₁ ω + p * E₂ ω) ⊞₂ G.up n E₂ = matrix_patch (G.up n) (G'.up n) α E₁ ⊞₂ G.up n E₂ := by
  have L := lift_convex_combination_lift_interpolation_and_zmod_reduction_3 h hG hG' hα
  have hx : ∀ L₁ L₂, uniform_random_variable (shifted_pair L₁ L₂) →
      (fun E : product_finite_type → ZMod (p ^ (j + 1)) => (1 - α) • G.up (j + 1) E ⊞₂ α • G' E) (fun ω => L₁ ω + p * L₂ ω) ⊞₂
        G.up (j + 1) L₂ = (1 - α) • G.up (j + 1) L₁ ⊞₂ α • G' L₁ ⊞₂ G.up (j + 1) L₂ := fun L₁ L₂ hL => by
    simpa only [one_smul] using L.shift h hG (le_refl 1) hL
  rw [interpolation_formula_lift_interpolation_and_zmod_reduction h hG hj, ← up_composition_lemma (Nat.le_succ j) hj G]
  exact up_preserves_additive_shift_invariance hj hx hE

include hq in
private theorem lift_pair_integrality (hE : uniform_random_variable (shifted_pair E₁ E₂)) : subgaussian_moment_bound (matrix_patch (G.up n) (G'.up n) α E₁) ∧ subgaussian_moment_bound (q.up n E₁) ∧
    subgaussian_moment_bound (matrix_patch (G.up n) (G'.up n) α E₁ ⊞₂ G.up n E₂) ∧ subgaussian_moment_bound (q.up n E₁ ⊞₂ upper_bound_nnreal η l • G.up n E₂) := by
  have h_k_exists_2 := zmod_reduction_pair_property hj hj hE
  have A := (lift_convex_combination_lift_interpolation_and_zmod_reduction_3 h hG hG' hα).lift_pair_integrality h hG (valuation_lift_structure.lift_zero_scalar h hG O 1) h_k_exists_2
  have B := hq.lift_pair_integrality h hG (valuation_lift_structure.lift_zero_scalar h hG O (upper_bound_nnreal η l)) h_k_exists_2
  simp only [one_smul] at A
  rw [interpolation_formula_lift_interpolation_and_zmod_reduction h hG hj, ← up_composition_lemma (Nat.le_succ j) hj G]
  exact ⟨A.1, B.1, A.2, B.2⟩

private theorem interpolation_cardinality_bound (C : Finset (OnePoint (ZMod p))) (s) (hE : uniform_random_variable (shifted_pair E₁ E₂))
    (hC : 2 * Real.exp (log_ratio_expr η) ≤ C.card * (α : ℝ)) :
    let c : ℝ≥0 := (lo η l).toNNReal
    let x := fun v => c • approximation_step_frobenius_approximation_convergence (matrix_patch (G.up n) (G'.up n) α) (G.up n) E₁ E₂ v
    norm_from_origin (fibonacci_map_zmod_p p C x s) ^ 2 = C.card ^ 2 * norm_from_origin (x s) ^ 2 - 2 * C.card * α * lo η l * (hi_expand η l - lo η l) +
      (hi_expand η l ^ 2 - lo η l ^ 2) ∧
    dist (fibonacci_map_zmod_p p C x s) ((C.card : ℝ≥0) • x s) ^ 2 = hi_expand η l ^ 2 - lo η l ^ 2 ∧
    dist (((C.card : ℝ≥0) * c)⁻¹ • fibonacci_map_zmod_p p C x s) (approximation_step_frobenius_approximation_convergence (matrix_patch (G.up n) (G'.up n) (α - (C.card : ℝ≥0)⁻¹))
      (matrix_patch (G.up n) (G'.up n) (C.card : ℝ≥0)⁻¹) E₁ E₂ s) ≤ η * √(2 * log_ratio_expr η) / C.card := by
  have h_k_exists_2 := zmod_reduction_pair_property hj hj hE
  have key := hG'.lift_exponential_bound_spectral_lift_constructions h hG h_k_exists_2 C hα hC s
  let apply_martingale_transform : ℝ≥0 → modular_function_space W (j + 1) := fun β E => (1 - β) • G.up (j + 1) E ⊞₂ β • G' E
  have e1 : ∀ β, approximation_step_frobenius_approximation_convergence (matrix_patch (G.up n) (G'.up n) β) (G.up n) E₁ E₂ =
      approximation_step_frobenius_approximation_convergence (apply_martingale_transform β) (G.up (j + 1)) (residual_map p (j + 1) ∘ E₁) (residual_map p (j + 1) ∘ E₂) := fun β => by
    rw [interpolation_formula_lift_interpolation_and_zmod_reduction h hG hj, ← up_composition_lemma (Nat.le_succ j) hj G]
    exact up_commutes_with_pairing_lift_interpolation_and_zmod_reduction hj (apply_martingale_transform β) (G.up (j + 1)) E₁ E₂
  have e2 : ∀ β γ, approximation_step_frobenius_approximation_convergence (matrix_patch (G.up n) (G'.up n) β) (matrix_patch (G.up n) (G'.up n) γ) E₁ E₂ =
      approximation_step_frobenius_approximation_convergence (apply_martingale_transform β) (apply_martingale_transform γ) (residual_map p (j + 1) ∘ E₁) (residual_map p (j + 1) ∘ E₂) := fun β γ => by
    rw [interpolation_formula_lift_interpolation_and_zmod_reduction h hG hj, interpolation_formula_lift_interpolation_and_zmod_reduction h hG hj]
    exact up_commutes_with_pairing_lift_interpolation_and_zmod_reduction hj (apply_martingale_transform β) (apply_martingale_transform γ) E₁ E₂
  simp only [e1, e2]
  simpa only using key

end section_name_17

include hq

include hG' in
private theorem lifted_element_property {x : modular_function_space W n} (hx : x = (lift_one_plus G).up n ∨ x = G'.up n) (hE : uniform_random_variable (shifted_pair E₁ E₂)) :
    let X := approximation_step_frobenius_approximation_convergence (modular_function_space.mul l.toNNReal x) (modular_function_space.mul l.toNNReal (G.up n)) E₁ E₂
    (∀ {Δ : Type} (Z : product_finite_type → Δ) (y : OnePoint (ZMod p) → W.M.F) (C : Finset (OnePoint (ZMod p))) s,
      Indep (shifted_pair E₁ E₂) Z → (∀ v ∈ C, stabilizer_of_coloring Z (y v)) →
      fibonacci_map_zmod_p p C (fun v => X v ⊞₂ y v) s = fibonacci_map_zmod_p p C X s ⊞₂ fibonacci_map_zmod_p p C y s) ∧
    is_nonpositive_on_special_set (fibonacci_map_zmod_p p (small_primes_finset p) X (6 : ZMod p)) ∧ step_indicator_diff_orthogonal_pair_lattice_steps W (average_gap η l) (fibonacci_map_zmod_p p (small_primes_finset p) X (6 : ZMod p)) =
      approximation_step_frobenius_approximation_convergence (q.up n) (modular_function_space.mul (upper_bound_nnreal η l) (G.up n)) E₁ E₂ (6 : ZMod p) := by
  obtain ⟨x', hx', rfl⟩ : ∃ x', (x' = lift_one_plus G ∨ x' = G') ∧ x = x'.up n := by
    rcases hx with rfl | rfl
    exacts [⟨_, Or.inl rfl, rfl⟩, ⟨_, Or.inr rfl, rfl⟩]
  obtain ⟨S, hS, hA, hL⟩ := exists_indicator_lift h hG hG' hx'
  have h_k_exists_2 := zmod_reduction_pair_property hj hj hE
  have e : approximation_step_frobenius_approximation_convergence (modular_function_space.mul l.toNNReal (x'.up n)) (modular_function_space.mul l.toNNReal (G.up n)) E₁ E₂ =
      approximation_step_frobenius_approximation_convergence (fun E => l.toNNReal • x' E) (fun E => l.toNNReal • G.up (j + 1) E) (residual_map p (j + 1) ∘ E₁)
        (residual_map p (j + 1) ∘ E₂) := by
    rw [← up_composition_lemma (Nat.le_succ j) hj G]
    exact up_commutes_with_pairing_lift_interpolation_and_zmod_reduction hj (modular_function_space.mul l.toNNReal x') (modular_function_space.mul l.toNNReal (G.up (j + 1))) E₁ E₂
  have e2 : approximation_step_frobenius_approximation_convergence (q.up n) (modular_function_space.mul (upper_bound_nnreal η l) (G.up n)) E₁ E₂ =
      approximation_step_frobenius_approximation_convergence q (fun E => upper_bound_nnreal η l • G.up (j + 1) E) (residual_map p (j + 1) ∘ E₁) (residual_map p (j + 1) ∘ E₂) := by
    rw [← up_composition_lemma (Nat.le_succ j) hj G]
    exact up_commutes_with_pairing_lift_interpolation_and_zmod_reduction hj q (modular_function_space.mul (upper_bound_nnreal η l) (G.up (j + 1))) E₁ E₂
  have base_case_implies_step := lift_indicator_equality h hG hq hS hA hL h_k_exists_2
  dsimp only
  rw [e, e2]
  refine ⟨fun Z y C s one_point_weighted_sum_probabilistic_independence_bounds hy => hL.lift_independent_sum_split h hG h_k_exists_2 C (one_point_weighted_sum_probabilistic_independence_bounds.mono ?_ fun _ _ e => e) y hy s, base_case_implies_step.1, base_case_implies_step.2⟩
  intro ω ω' e
  simp only [shifted_pair, Prod.mk.injEq, Function.comp] at e ⊢
  exact ⟨by rw [e.1], by rw [e.2]⟩

private theorem scaled_lift_distance_bound {ρ : ℝ≥0} (hρ : 1 ≤ ρ) (Z_satisfies_relation : ∀ L, uniform_random_variable L →
      dist (meet_ladder W l.toNNReal (fun E => ρ • q E) L) (l.toNNReal • G' L) ^ 2 ≤ l ^ 2 / ρ) :
    eqv_and_measurable_structure (meet_ladder W l.toNNReal (modular_function_space.mul ρ (q.up n))) ∧ ∀ E, uniform_random_variable E →
      dist (meet_ladder W l.toNNReal (modular_function_space.mul ρ (q.up n)) E) (l.toNNReal • G'.up n E) ^ 2 ≤ l ^ 2 / ρ := by
  have M := O.lift_with_scaled_bound h hG hq hρ
  have hy : Eqv (modular_function_space.mul ρ (q.up n)) := (up_preserves_property_lift_interpolation_and_zmod_reduction_3 hj (hq.smul h hG ρ).output_satisfies).eqv
  have e : ∀ E, uniform_random_variable E → meet_ladder W l.toNNReal (modular_function_space.mul ρ (q.up n)) E =
      meet_ladder W l.toNNReal (fun E => ρ • q E) (residual_map p (j + 1) ∘ E) := fun E hE =>
    up_commutes_with_seminorm hj (hq.smul h hG ρ).output_satisfies.eqv _ hE
  refine ⟨⟨transformed_map_is_equiv hy _, fun E hE => ?_⟩, fun E hE => ?_⟩
  · rw [e E hE]
    exact M.output_satisfies.apply_satisfies _ (zmod_reduction_preserves_property hj hE)
  · rw [e E hE]
    exact Z_satisfies_relation _ (zmod_reduction_preserves_property hj hE)

private theorem cardinality_ge_three_construction (C : Finset (OnePoint (ZMod p))) (s) (hE : uniform_random_variable (shifted_pair E₁ E₂)) (hC : 3 ≤ C.card) :
    let Φ := approximation_step_frobenius_approximation_convergence (q.up n) (modular_function_space.mul (upper_bound_nnreal η l) (G.up n)) E₁ E₂
    dist (fibonacci_map_zmod_p p C Φ s) ((C.card : ℝ≥0) • Φ s) ≤ 7 * l * √(log_ratio_expr η) := by
  have h_k_exists_2 := zmod_reduction_pair_property hj hj hE
  have e2 : approximation_step_frobenius_approximation_convergence (q.up n) (modular_function_space.mul (upper_bound_nnreal η l) (G.up n)) E₁ E₂ =
      approximation_step_frobenius_approximation_convergence q (fun E => upper_bound_nnreal η l • G.up (j + 1) E) (residual_map p (j + 1) ∘ E₁) (residual_map p (j + 1) ∘ E₂) := by
    rw [← up_composition_lemma (Nat.le_succ j) hj G]
    exact up_commutes_with_pairing_lift_interpolation_and_zmod_reduction hj q (modular_function_space.mul (upper_bound_nnreal η l) (G.up (j + 1))) E₁ E₂
  have key := hq.lift_construction_with_cardinality h hG h_k_exists_2 C hC s
  intro Φ
  rw [show Φ = _ from e2]
  exact key

end lift_reduction_interpolation

end entropy_decomposition_determinant.probabilistic_independence_bounds
