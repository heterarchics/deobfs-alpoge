module

public import Proofs.lift_extension_structure_2

import Proofs.zmod_gauss_sum_reduction

import Proofs.lift_convex_interpolation

namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds (transformed_map_is_equiv)
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds
namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds
open _root_.entropy_decomposition_determinant _root_.entropy_decomposition_determinant.probabilistic_independence_bounds

open normed_smul_metric_space katet_metric_space

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p}

def convex_combination_probabilistic_independence_bounds_3 {n : ℕ} (x y : divisibility_structure W n) (α : ℝ≥0) : divisibility_structure W n := fun E => (1 - α) • x E ⊞₂ α • y E

abbrev divisibility_structure.mul {n : ℕ} (c : ℝ≥0) (x : divisibility_structure W n) : divisibility_structure W n := fun E => c • x E

structure algebraic_cocycle_data (D : dense_data_structure W) (n : ℕ) (η l : ℝ) where
  G : ℕ → divisibility_structure W n
  f : ℕ → divisibility_structure W n
  q : ℕ → divisibility_structure W n
  G_at_zero_vanishes : ∀ E, G 0 E = 0
  G_satisfies_property : ∀ j ≤ n, eqv_and_measurable_structure (G j)
  cocycle_well_defined : ∀ j ≤ n, ∀ E E', (∀ ω, (p : ZMod (p ^ n)) ^ j ∣ E ω - E' ω) → G j E = G j E'
  g_invariant_under_unit_scaling : ∀ j ≤ n, ∀ (β : (ZMod (p ^ n))ˣ) E, proper_analytic_action_data E → G j (fun ω => β * E ω) = G j E
  G_monotone_in_A : ∀ j j', j ≤ j' → j' ≤ n → Le (G j) (G j')
  g_bounded_by_scaled_W : ∀ j ≤ n, Le (G j) (gamma_condition W)
  inner_product_top_with_g_formula : ∀ j ≤ n, ∀ E, proper_analytic_action_data E → fin_sum_inclusion (gamma_condition W E) (G j E) = j * log_ratio_expr η ∧ p_adic_norm_formula (G j E) ^ 2 = j * log_ratio_expr η
  g_satisfies_truncated_pairing : ∀ j ≤ n, ∀ E, proper_analytic_action_data E →
    witt_congruence_pair (weighted_sum_construction_probabilistic_independence_bounds W n E) (G j E) (digit_weighted_sum D n (fun i => if i < j then interval_indicator_probabilistic_independence_bounds_3 η l else 0) E)
  shifted_proper_analytic : ∀ j < n, ∀ L L', proper_analytic_action_data (pair_height_add L L') →
    G (j + 1) (fun ω => L ω + p * L' ω) ⊞₂ G j L' = G (j + 1) L ⊞₂ G j L'
  transform_G_has_property : ∀ j < n, eqv_and_measurable_structure (f j)
  gauss_sum_le_W_bound : ∀ j < n, Le (f j) (gamma_condition W)
  norm_sq_eq_log_p : ∀ j < n, ∀ E, proper_analytic_action_data E → p_adic_norm_formula (f j E) ^ 2 = Real.log p + j * log_ratio_expr η
  h_cocycle_well_def : ∀ j < n, ∀ E E', (∀ ω, (p : ZMod (p ^ n)) ^ (j + 1) ∣ E ω - E' ω) → f j E = f j E'
  gauss_sum_le_self : ∀ j < n, Le (f j) (f j)
  gauss_sum_shift_by_p : ∀ j < n, ∀ L L', proper_analytic_action_data (pair_height_add L L') → f j (fun ω => L ω + p * L' ω) ⊞₂ G j L' = f j L ⊞₂ G j L'
  cocycle_le : ∀ j < n, Le (G (j + 1)) (f j)
  h_eqv_measurable : ∀ j < n, eqv_and_measurable_structure (q j)
  q_congruence : ∀ j < n, ∀ E E', (∀ ω, (p : ZMod (p ^ n)) ^ (j + 1) ∣ E ω - E' ω) → q j E = q j E'
  unit_of_q_unit : ∀ j < n, ∀ (β : (ZMod (p ^ n))ˣ) E, proper_analytic_action_data E → q j (fun ω => β * E ω) = q j E
  q_le_self : ∀ j < n, Le (q j) (q j)
  Q_leq_hom_subgroup : ∀ j < n, Le (q j) fun E => eigendecomposition_data η l • gamma_condition W E
  cocycle_norm_bound : ∀ j < n, ∀ E, proper_analytic_action_data E → p_adic_norm_formula (q j E) ≤ 2 * l * √(n + 1)
  cocycle_action : ∀ j < n, ∀ L L', proper_analytic_action_data (pair_height_add L L') →
    q j (fun ω => L ω + p * L' ω) ⊞₂ eigendecomposition_data η l • G j L' = q j L ⊞₂ eigendecomposition_data η l • G j L'
  interpolation_properties : ∀ j < n, ∀ α ≤ 1, eqv_and_measurable_structure (convex_combination_probabilistic_independence_bounds_3 (G j) (G (j + 1)) α) ∧ Le (convex_combination_probabilistic_independence_bounds_3 (G j) (G (j + 1)) α) (gamma_condition W) ∧
    Le (G j) (convex_combination_probabilistic_independence_bounds_3 (G j) (G (j + 1)) α)
  interpolation_inner_product : ∀ j < n, ∀ α ≤ 1, ∀ α' ≤ 1, ∀ E, proper_analytic_action_data E →
    fin_sum_inclusion (convex_combination_probabilistic_independence_bounds_3 (G j) (G (j + 1)) α E) (convex_combination_probabilistic_independence_bounds_3 (G j) (G (j + 1)) α' E) = (j + α * α') * log_ratio_expr η
  interpolation_additive_shift : ∀ j < n, ∀ α ≤ 1, ∀ L L', proper_analytic_action_data (pair_height_add L L') →
    convex_combination_probabilistic_independence_bounds_3 (G j) (G (j + 1)) α (fun ω => L ω + p * L' ω) ⊞₂ G j L' = convex_combination_probabilistic_independence_bounds_3 (G j) (G (j + 1)) α L ⊞₂ G j L'
  lift_pair_integrality : ∀ j < n, ∀ α ≤ 1, ∀ E E', proper_analytic_action_data (pair_height_add E E') → subgaussian_moment_bound (convex_combination_probabilistic_independence_bounds_3 (G j) (G (j + 1)) α E) ∧ subgaussian_moment_bound (q j E) ∧
    subgaussian_moment_bound (convex_combination_probabilistic_independence_bounds_3 (G j) (G (j + 1)) α E ⊞₂ G j E') ∧ subgaussian_moment_bound (q j E ⊞₂ eigendecomposition_data η l • G j E')
  lifted_element_property : ∀ j < n, ∀ x, x = f j ∨ x = G (j + 1) → ∀ E₁ E₂, proper_analytic_action_data (pair_height_add E₁ E₂) →
    let X := scaled_ker_projection (divisibility_structure.mul l.toNNReal x) (divisibility_structure.mul l.toNNReal (G j)) E₁ E₂
    (∀ {Δ : Type} (Z : saturation_set → Δ) (y : OnePoint (ZMod p) → W.M.F) (C : Finset (OnePoint (ZMod p))) s,
      Indep (pair_height_add E₁ E₂) Z → (∀ v ∈ C, stabilizer_of_coloring Z (y v)) →
      fibonacci_map_zmod_p p C (fun v => X v ⊞₂ y v) s = fibonacci_map_zmod_p p C X s ⊞₂ fibonacci_map_zmod_p p C y s) ∧
    is_nonpositive_on_special_set (fibonacci_map_zmod_p p (small_primes_finset p) X (6 : ZMod p)) ∧
    predicate_monotone_in_radius_v2 W (scaled_length η l) (fibonacci_map_zmod_p p (small_primes_finset p) X (6 : ZMod p)) = scaled_ker_projection (q j) (divisibility_structure.mul (eigendecomposition_data η l) (G j)) E₁ E₂ (6 : ZMod p)
  scaled_lift_distance_bound : ∀ j < n, ∀ ρ : ℝ≥0, 1 ≤ ρ → eqv_and_measurable_structure (meet_ladder W l.toNNReal (divisibility_structure.mul ρ (q j))) ∧ ∀ E, proper_analytic_action_data E →
    dist (meet_ladder W l.toNNReal (divisibility_structure.mul ρ (q j)) E) (l.toNNReal • G (j + 1) E) ^ 2 ≤ l ^ 2 / ρ
  cocycle_shift_bound : ∀ j < n, ∀ c ϱ : ℝ≥0, c ≤ ϱ → ∀ E E' : saturation_set → ZMod (p ^ n), proper_analytic_action_data (pair_height_add E E') →
    preserves_truncation E (c • gamma_condition W (fun ω => E ω + p * E' ω) ⊞₂ ϱ • G j E') = c • f j E
  interpolation_cardinality_bound : ∀ j < n, ∀ α : ℝ≥0, α ≤ 1 → ∀ (C : Finset (OnePoint (ZMod p))) E₁ E₂ s, proper_analytic_action_data (pair_height_add E₁ E₂) →
    2 * Real.exp (log_ratio_expr η) ≤ C.card * (α : ℝ) →
    let c : ℝ≥0 := (lo η l).toNNReal
    let x := fun v => c • scaled_ker_projection (convex_combination_probabilistic_independence_bounds_3 (G j) (G (j + 1)) α) (G j) E₁ E₂ v
    p_adic_norm_formula (fibonacci_map_zmod_p p C x s) ^ 2 = C.card ^ 2 * p_adic_norm_formula (x s) ^ 2 - 2 * C.card * α * lo η l * (hi_expand η l - lo η l) +
      (hi_expand η l ^ 2 - lo η l ^ 2) ∧
    dist (fibonacci_map_zmod_p p C x s) ((C.card : ℝ≥0) • x s) ^ 2 = hi_expand η l ^ 2 - lo η l ^ 2 ∧
    dist (((C.card : ℝ≥0) * c)⁻¹ • fibonacci_map_zmod_p p C x s)
      (scaled_ker_projection (convex_combination_probabilistic_independence_bounds_3 (G j) (G (j + 1)) (α - (C.card : ℝ≥0)⁻¹)) (convex_combination_probabilistic_independence_bounds_3 (G j) (G (j + 1)) (C.card : ℝ≥0)⁻¹) E₁ E₂ s) ≤
      η * √(2 * log_ratio_expr η) / C.card
  cardinality_ge_three_construction : ∀ j < n, ∀ (C : Finset (OnePoint (ZMod p))) E₁ E₂ s, proper_analytic_action_data (pair_height_add E₁ E₂) → 3 ≤ C.card →
    let Φ := scaled_ker_projection (q j) (divisibility_structure.mul (eigendecomposition_data η l) (G j)) E₁ E₂
    dist (fibonacci_map_zmod_p p C Φ s) ((C.card : ℝ≥0) • Φ s) ≤ 7 * l * √(log_ratio_expr η)

open lift_reduction_interpolation in
private theorem iterative_sequence_structure.monotonicity_of_up_lift [W.IsDense] {D : dense_data_structure W} {η l : ℝ} (h : valid_params_probabilistic_independence_bounds p η l) (T : iterative_sequence_structure D η l) {n j j' : ℕ}
    (hj : j ≤ j') (hn : j' ≤ n) : Le ((T.G j).up n) ((T.G j').up n) := by
  induction j', hj using Nat.le_induction with
  | base => exact lift_reduction_interpolation.monotonicity_of_up_lift hn (T.good j).flat
  | succ i hji ih =>
    have opaque_X_property_from_group_data : i ≤ n := i.le_succ.trans hn
    obtain ⟨O, hG', -⟩ := T.step i
    have hle := lift_reduction_interpolation.monotonicity_of_up_lift hn
      ((O.lift_one_zero_up_succ h (T.good i)).mono h (T.good i) hG' le_rfl fun _ _ => zero_le)
    rw [up_lift_composition_lemma i.le_succ hn] at hle
    exact Le.trans (up_preserves_property_lift_interpolation_and_zmod_reduction_3 (hji.trans opaque_X_property_from_group_data) (T.good j).Z_is_equivalence).eqv (up_preserves_property_lift_interpolation_and_zmod_reduction_3 opaque_X_property_from_group_data (T.good i).Z_is_equivalence)
      (up_preserves_property_lift_interpolation_and_zmod_reduction_3 hn (T.good (i + 1)).Z_is_equivalence).eqv (ih opaque_X_property_from_group_data) hle

namespace lift_reduction_interpolation

variable {j n : ℕ}

private theorem convex_combination_commutes_with_up (x y : divisibility_structure W j) (α : ℝ≥0) : convex_combination_probabilistic_independence_bounds_3 (x.up n) (y.up n) α = (convex_combination_probabilistic_independence_bounds_3 x y α).up n := rfl

private theorem scalar_mul_commutes_with_lift (c : ℝ≥0) (x : divisibility_structure W j) : divisibility_structure.mul c (x.up n) = (divisibility_structure.mul c x).up n := rfl

variable [W.IsDense] {D : dense_data_structure W} {η l : ℝ} {G : divisibility_structure W j} {O : valuation_lift_structure D η l G} (h : valid_params_probabilistic_independence_bounds p η l) (hG : good_function_structure_probabilistic_independence_bounds D η l j G)
  (hj : j + 1 ≤ n) {G' q x : divisibility_structure W (j + 1)} {E₁ E₂ : saturation_set → ZMod (p ^ n)}

include h hG hj

private theorem lift_invariance_under_E_decomposition {ϱ : ℝ≥0} {γ} (hx : O.Lift ϱ γ x) (hE : proper_analytic_action_data (pair_height_add E₁ E₂)) :
    x.up n (fun ω => E₁ ω + p * E₂ ω) ⊞₂ ϱ • G.up n E₂ = x.up n E₁ ⊞₂ ϱ • G.up n E₂ := by
  rw [← up_lift_composition_lemma j.le_succ hj G]
  exact up_preserves_additive_shift_invariance (y := divisibility_structure.mul ϱ (G.up (j + 1))) hj (fun _ _ => hx.shift h hG le_rfl) hE

private theorem lift_produces_elements {ϱ : ℝ≥0} {γ} (hx : O.Lift ϱ γ x) (hE : proper_analytic_action_data (pair_height_add E₁ E₂)) :
    subgaussian_moment_bound (x.up n E₁) ∧ subgaussian_moment_bound (x.up n E₁ ⊞₂ ϱ • G.up n E₂) := by
  rw [← up_lift_composition_lemma j.le_succ hj G]
  exact hx.lift_pair_integrality h hG (O.lift_zero_scalar h hG ϱ) (zmod_reduction_pair_property hj hj hE)

private theorem lift_scaling_existence (hG' : O.Lift 1 (interval_indicator_probabilistic_independence_bounds_3 η l) G') {α : ℝ≥0} (hα : α ≤ 1) :
    ∃ x, O.Lift 1 (α • interval_indicator_probabilistic_independence_bounds_3 η l) x ∧ convex_combination_probabilistic_independence_bounds_3 (G.up n) (G'.up n) α = x.up n := by
  refine ⟨_, lift_convex_combination_lift_interpolation_and_zmod_reduction_3 h hG hG' hα, ?_⟩
  rw [← up_lift_composition_lemma j.le_succ hj G, convex_combination_commutes_with_up]
  rfl

variable (hG' : O.Lift 1 (interval_indicator_probabilistic_independence_bounds_3 η l) G') (hq : O.Lift (eigendecomposition_data η l) (min_gap_nnreal η l) q)

section section_name_69

variable {α α' : ℝ≥0} (hα : α ≤ 1)

private theorem interpolation_formula_lift_interpolation_and_zmod_reduction : convex_combination_probabilistic_independence_bounds_3 (G.up n) (G'.up n) α =
    divisibility_structure.up n (fun E : saturation_set → ZMod (p ^ (j + 1)) => (1 - α) • G.up (j + 1) E ⊞₂ α • G' E) := by
  rw [← up_lift_composition_lemma (Nat.le_succ j) hj G]
  rfl

include hG' hα

private theorem interpolation_properties : eqv_and_measurable_structure (convex_combination_probabilistic_independence_bounds_3 (G.up n) (G'.up n) α) ∧ Le (convex_combination_probabilistic_independence_bounds_3 (G.up n) (G'.up n) α) (gamma_condition W) ∧
    Le (G.up n) (convex_combination_probabilistic_independence_bounds_3 (G.up n) (G'.up n) α) := by
  have L := lift_convex_combination_lift_interpolation_and_zmod_reduction_3 h hG hG' hα
  have h_zero_smul := valuation_lift_structure.lift_zero_scalar h hG O 1
  rw [interpolation_formula_lift_interpolation_and_zmod_reduction h hG hj]
  refine ⟨up_preserves_property_lift_interpolation_and_zmod_reduction_3 hj L.Z_is_equivalence, up_preserves_canonical_bound hj L.Z_is_equivalence.eqv (by simpa only [one_smul] using L.le), ?_⟩
  rw [← up_lift_composition_lemma (Nat.le_succ j) hj G]
  refine monotonicity_of_up_lift hj ?_
  have := h_zero_smul.mono h hG L le_rfl (fun μ _ => by simp)
  simpa only [one_smul] using this

private theorem interpolation_inner_product (hα' : α' ≤ 1) (hE : proper_analytic_action_data E₁) :
    fin_sum_inclusion (convex_combination_probabilistic_independence_bounds_3 (G.up n) (G'.up n) α E₁) (convex_combination_probabilistic_independence_bounds_3 (G.up n) (G'.up n) α' E₁) = (j + α * α') * log_ratio_expr η := by
  rw [interpolation_formula_lift_interpolation_and_zmod_reduction h hG hj, interpolation_formula_lift_interpolation_and_zmod_reduction h hG hj]
  exact lift_pairing_formula_lift_interpolation_and_zmod_reduction h hG hG' hα hα' (zmod_reduction_preserves_property hj hE)

private theorem interpolation_additive_shift (hE : proper_analytic_action_data (pair_height_add E₁ E₂)) :
    convex_combination_probabilistic_independence_bounds_3 (G.up n) (G'.up n) α (fun ω => E₁ ω + p * E₂ ω) ⊞₂ G.up n E₂ = convex_combination_probabilistic_independence_bounds_3 (G.up n) (G'.up n) α E₁ ⊞₂ G.up n E₂ := by
  have L := lift_convex_combination_lift_interpolation_and_zmod_reduction_3 h hG hG' hα
  have hx : ∀ L₁ L₂, proper_analytic_action_data (pair_height_add L₁ L₂) →
      (fun E : saturation_set → ZMod (p ^ (j + 1)) => (1 - α) • G.up (j + 1) E ⊞₂ α • G' E) (fun ω => L₁ ω + p * L₂ ω) ⊞₂
        G.up (j + 1) L₂ = (1 - α) • G.up (j + 1) L₁ ⊞₂ α • G' L₁ ⊞₂ G.up (j + 1) L₂ := fun L₁ L₂ hL => by
    simpa only [one_smul] using L.shift h hG (le_refl 1) hL
  rw [interpolation_formula_lift_interpolation_and_zmod_reduction h hG hj, ← up_lift_composition_lemma (Nat.le_succ j) hj G]
  exact up_preserves_additive_shift_invariance hj hx hE

include hq in
private theorem lift_pair_integrality (hE : proper_analytic_action_data (pair_height_add E₁ E₂)) : subgaussian_moment_bound (convex_combination_probabilistic_independence_bounds_3 (G.up n) (G'.up n) α E₁) ∧ subgaussian_moment_bound (q.up n E₁) ∧
    subgaussian_moment_bound (convex_combination_probabilistic_independence_bounds_3 (G.up n) (G'.up n) α E₁ ⊞₂ G.up n E₂) ∧ subgaussian_moment_bound (q.up n E₁ ⊞₂ eigendecomposition_data η l • G.up n E₂) := by
  have h_k_exists_3 := zmod_reduction_pair_property hj hj hE
  have A := (lift_convex_combination_lift_interpolation_and_zmod_reduction_3 h hG hG' hα).lift_pair_integrality h hG (valuation_lift_structure.lift_zero_scalar h hG O 1) h_k_exists_3
  have B := hq.lift_pair_integrality h hG (valuation_lift_structure.lift_zero_scalar h hG O (eigendecomposition_data η l)) h_k_exists_3
  simp only [one_smul] at A
  rw [interpolation_formula_lift_interpolation_and_zmod_reduction h hG hj, ← up_lift_composition_lemma (Nat.le_succ j) hj G]
  exact ⟨A.1, B.1, A.2, B.2⟩

private theorem interpolation_cardinality_bound (C : Finset (OnePoint (ZMod p))) (s) (hE : proper_analytic_action_data (pair_height_add E₁ E₂))
    (hC : 2 * Real.exp (log_ratio_expr η) ≤ C.card * (α : ℝ)) :
    let c : ℝ≥0 := (lo η l).toNNReal
    let x := fun v => c • scaled_ker_projection (convex_combination_probabilistic_independence_bounds_3 (G.up n) (G'.up n) α) (G.up n) E₁ E₂ v
    p_adic_norm_formula (fibonacci_map_zmod_p p C x s) ^ 2 = C.card ^ 2 * p_adic_norm_formula (x s) ^ 2 - 2 * C.card * α * lo η l * (hi_expand η l - lo η l) +
      (hi_expand η l ^ 2 - lo η l ^ 2) ∧
    dist (fibonacci_map_zmod_p p C x s) ((C.card : ℝ≥0) • x s) ^ 2 = hi_expand η l ^ 2 - lo η l ^ 2 ∧
    dist (((C.card : ℝ≥0) * c)⁻¹ • fibonacci_map_zmod_p p C x s) (scaled_ker_projection (convex_combination_probabilistic_independence_bounds_3 (G.up n) (G'.up n) (α - (C.card : ℝ≥0)⁻¹))
      (convex_combination_probabilistic_independence_bounds_3 (G.up n) (G'.up n) (C.card : ℝ≥0)⁻¹) E₁ E₂ s) ≤ η * √(2 * log_ratio_expr η) / C.card := by
  have h_k_exists_3 := zmod_reduction_pair_property hj hj hE
  have key := hG'.lift_exponential_bound_spectral_lift_constructions h hG h_k_exists_3 C hα hC s
  let apply_martingale_transform : ℝ≥0 → divisibility_structure W (j + 1) := fun β E => (1 - β) • G.up (j + 1) E ⊞₂ β • G' E
  have e1 : ∀ β, scaled_ker_projection (convex_combination_probabilistic_independence_bounds_3 (G.up n) (G'.up n) β) (G.up n) E₁ E₂ =
      scaled_ker_projection (apply_martingale_transform β) (G.up (j + 1)) (truncated_composition_in_kernel p (j + 1) ∘ E₁) (truncated_composition_in_kernel p (j + 1) ∘ E₂) := fun β => by
    rw [interpolation_formula_lift_interpolation_and_zmod_reduction h hG hj, ← up_lift_composition_lemma (Nat.le_succ j) hj G]
    exact up_commutes_with_pairing_lift_interpolation_and_zmod_reduction hj (apply_martingale_transform β) (G.up (j + 1)) E₁ E₂
  have e2 : ∀ β γ, scaled_ker_projection (convex_combination_probabilistic_independence_bounds_3 (G.up n) (G'.up n) β) (convex_combination_probabilistic_independence_bounds_3 (G.up n) (G'.up n) γ) E₁ E₂ =
      scaled_ker_projection (apply_martingale_transform β) (apply_martingale_transform γ) (truncated_composition_in_kernel p (j + 1) ∘ E₁) (truncated_composition_in_kernel p (j + 1) ∘ E₂) := fun β γ => by
    rw [interpolation_formula_lift_interpolation_and_zmod_reduction h hG hj, interpolation_formula_lift_interpolation_and_zmod_reduction h hG hj]
    exact up_commutes_with_pairing_lift_interpolation_and_zmod_reduction hj (apply_martingale_transform β) (apply_martingale_transform γ) E₁ E₂
  simp only [e1, e2]
  simpa only using key

end section_name_69

include hq

include hG' in
private theorem lifted_element_property {x : divisibility_structure W n} (hx : x = (lift_one_plus G).up n ∨ x = G'.up n) (hE : proper_analytic_action_data (pair_height_add E₁ E₂)) :
    let X := scaled_ker_projection (divisibility_structure.mul l.toNNReal x) (divisibility_structure.mul l.toNNReal (G.up n)) E₁ E₂
    (∀ {Δ : Type} (Z : saturation_set → Δ) (y : OnePoint (ZMod p) → W.M.F) (C : Finset (OnePoint (ZMod p))) s,
      Indep (pair_height_add E₁ E₂) Z → (∀ v ∈ C, stabilizer_of_coloring Z (y v)) →
      fibonacci_map_zmod_p p C (fun v => X v ⊞₂ y v) s = fibonacci_map_zmod_p p C X s ⊞₂ fibonacci_map_zmod_p p C y s) ∧
    is_nonpositive_on_special_set (fibonacci_map_zmod_p p (small_primes_finset p) X (6 : ZMod p)) ∧ predicate_monotone_in_radius_v2 W (scaled_length η l) (fibonacci_map_zmod_p p (small_primes_finset p) X (6 : ZMod p)) =
      scaled_ker_projection (q.up n) (divisibility_structure.mul (eigendecomposition_data η l) (G.up n)) E₁ E₂ (6 : ZMod p) := by
  obtain ⟨x', hx', rfl⟩ : ∃ x', (x' = lift_one_plus G ∨ x' = G') ∧ x = x'.up n := by
    rcases hx with rfl | rfl
    exacts [⟨_, Or.inl rfl, rfl⟩, ⟨_, Or.inr rfl, rfl⟩]
  obtain ⟨S, hS, hA, hL⟩ := exists_indicator_lift h hG hG' hx'
  have h_k_exists_3 := zmod_reduction_pair_property hj hj hE
  have e : scaled_ker_projection (divisibility_structure.mul l.toNNReal (x'.up n)) (divisibility_structure.mul l.toNNReal (G.up n)) E₁ E₂ =
      scaled_ker_projection (fun E => l.toNNReal • x' E) (fun E => l.toNNReal • G.up (j + 1) E) (truncated_composition_in_kernel p (j + 1) ∘ E₁)
        (truncated_composition_in_kernel p (j + 1) ∘ E₂) := by
    rw [← up_lift_composition_lemma (Nat.le_succ j) hj G]
    exact up_commutes_with_pairing_lift_interpolation_and_zmod_reduction hj (divisibility_structure.mul l.toNNReal x') (divisibility_structure.mul l.toNNReal (G.up (j + 1))) E₁ E₂
  have e2 : scaled_ker_projection (q.up n) (divisibility_structure.mul (eigendecomposition_data η l) (G.up n)) E₁ E₂ =
      scaled_ker_projection q (fun E => eigendecomposition_data η l • G.up (j + 1) E) (truncated_composition_in_kernel p (j + 1) ∘ E₁) (truncated_composition_in_kernel p (j + 1) ∘ E₂) := by
    rw [← up_lift_composition_lemma (Nat.le_succ j) hj G]
    exact up_commutes_with_pairing_lift_interpolation_and_zmod_reduction hj q (divisibility_structure.mul (eigendecomposition_data η l) (G.up (j + 1))) E₁ E₂
  have scaled_matrix_entry_expansion := lift_indicator_equality h hG hq hS hA hL h_k_exists_3
  dsimp only
  rw [e, e2]
  refine ⟨fun Z y C s one_point_weighted_sum_probabilistic_independence_bounds hy => hL.lift_independent_sum_split h hG h_k_exists_3 C (one_point_weighted_sum_probabilistic_independence_bounds.mono ?_ fun _ _ e => e) y hy s, scaled_matrix_entry_expansion.1, scaled_matrix_entry_expansion.2⟩
  intro ω ω' e
  simp only [pair_height_add, Prod.mk.injEq, Function.comp] at e ⊢
  exact ⟨by rw [e.1], by rw [e.2]⟩

private theorem scaled_lift_distance_bound {ρ : ℝ≥0} (hρ : 1 ≤ ρ) (Z_satisfies_relation : ∀ L, proper_analytic_action_data L →
      dist (meet_ladder W l.toNNReal (fun E => ρ • q E) L) (l.toNNReal • G' L) ^ 2 ≤ l ^ 2 / ρ) :
    eqv_and_measurable_structure (meet_ladder W l.toNNReal (divisibility_structure.mul ρ (q.up n))) ∧ ∀ E, proper_analytic_action_data E →
      dist (meet_ladder W l.toNNReal (divisibility_structure.mul ρ (q.up n)) E) (l.toNNReal • G'.up n E) ^ 2 ≤ l ^ 2 / ρ := by
  have M := O.lift_with_scaled_bound h hG hq hρ
  have hy : Eqv (divisibility_structure.mul ρ (q.up n)) := (up_preserves_property_lift_interpolation_and_zmod_reduction_3 hj (hq.smul h hG ρ).Z_is_equivalence).eqv
  have e : ∀ E, proper_analytic_action_data E → meet_ladder W l.toNNReal (divisibility_structure.mul ρ (q.up n)) E =
      meet_ladder W l.toNNReal (fun E => ρ • q E) (truncated_composition_in_kernel p (j + 1) ∘ E) := fun E hE =>
    up_commutes_with_seminorm hj (hq.smul h hG ρ).Z_is_equivalence.eqv _ hE
  refine ⟨⟨transformed_map_is_equiv hy _, fun E hE => ?_⟩, fun E hE => ?_⟩
  · rw [e E hE]
    exact M.Z_is_equivalence.valid_implies_well_formed _ (zmod_reduction_preserves_property hj hE)
  · rw [e E hE]
    exact Z_satisfies_relation _ (zmod_reduction_preserves_property hj hE)

private theorem cardinality_ge_three_construction (C : Finset (OnePoint (ZMod p))) (s) (hE : proper_analytic_action_data (pair_height_add E₁ E₂)) (hC : 3 ≤ C.card) :
    let Φ := scaled_ker_projection (q.up n) (divisibility_structure.mul (eigendecomposition_data η l) (G.up n)) E₁ E₂
    dist (fibonacci_map_zmod_p p C Φ s) ((C.card : ℝ≥0) • Φ s) ≤ 7 * l * √(log_ratio_expr η) := by
  have h_k_exists_3 := zmod_reduction_pair_property hj hj hE
  have e2 : scaled_ker_projection (q.up n) (divisibility_structure.mul (eigendecomposition_data η l) (G.up n)) E₁ E₂ =
      scaled_ker_projection q (fun E => eigendecomposition_data η l • G.up (j + 1) E) (truncated_composition_in_kernel p (j + 1) ∘ E₁) (truncated_composition_in_kernel p (j + 1) ∘ E₂) := by
    rw [← up_lift_composition_lemma (Nat.le_succ j) hj G]
    exact up_commutes_with_pairing_lift_interpolation_and_zmod_reduction hj q (divisibility_structure.mul (eigendecomposition_data η l) (G.up (j + 1))) E₁ E₂
  have key := hq.lift_construction_with_cardinality h hG h_k_exists_3 C hC s
  intro Φ
  rw [show Φ = _ from e2]
  exact key

end lift_reduction_interpolation

end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds
