import Proofs.ring_hom_instances

open scoped NNReal
noncomputable section
namespace multivariate_polynomial_homogeneous.scale_params
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space bounded_height_framework
open bounded_height_framework.G (partition_block is_norm_on_R2)

section valuation_ring_homomorphism_property
variable {B σ : Type} [Fintype B] [DecidableEq σ]

private theorem update_zero_coefficients_is_identity (top bot : B → σ) {c : B → ℤ}
    (Z : σ → integer_field_index) (hc : ∀ β, c β = 0) : compose_integer_map (tree_update_map top bot c) Z = Z := by
  funext α ω
  simp [compose_integer_map, tree_update_map, hc]

private theorem update_preserves_bot_value {top bot : B → σ} (hs : valid_tree_structure top bot)
    (c : B → ℤ) (Z : σ → integer_field_index) (β : B) :
    compose_integer_map (tree_update_map top bot c) Z (bot β) = Z (bot β) := by
  funext ω
  simp [compose_integer_map, tree_update_map, hs.2]

private theorem update_insert_decomposition [DecidableEq B] {top bot : B → σ}
    (hs : valid_tree_structure top bot) (c : B → ℤ) (Z : σ → integer_field_index) {b : B} {s : Finset B}
    (hb : b ∉ s) :
    compose_integer_map (tree_update_map top bot fun β => if β ∈ insert b s then c β else 0) Z =
      linear_combination_update_multivariate_polynomial_homogeneous (compose_integer_map (tree_update_map top bot fun β => if β ∈ s then c β else 0) Z)
        (top b) (bot b) 1 (c b) := by
  funext α ω
  rw [linear_combination_update_multivariate_polynomial_homogeneous, update_preserves_bot_value hs]
  by_cases hα : α = top b
  · subst hα
    simp only [Function.update_self, compose_integer_map, tree_update_map, hs.1.eq_iff]
    simp [hb]
  · simp only [Function.update_of_ne hα, compose_integer_map, tree_update_map]
    congr 1
    refine Finset.sum_congr rfl fun β _ => ?_
    by_cases hβ : top β = α
    · simp [hβ, show β ≠ b by rintro rfl; exact hα hβ.symm]
    · simp [hβ]

end valuation_ring_homomorphism_property

namespace parameter_data_structure
variable {A : adelic_structure} {d : entropy_structure A} {n : ℕ} {K : parameter_data_structure d n}

theorem parameter_constraints_decaying_lambda_parameters.main_existence_with_bound (h : K.parameter_constraints_decaying_lambda_parameters) {σ : Type} [Fintype σ] [DecidableEq σ]
    {B : Type} [Fintype B] {top bot : B → σ} (c : B → ℤ) {Z : σ → integer_field_index} {z : σ → ℝ}
    (hs : valid_tree_structure top bot) (hB : Fintype.card B ≤ K.Q) (morphism_evaluation_at_points : gaussian_tail_bound_condition_multivariate_polynomial_homogeneous Z z 0)
    (hc : ∀ β, |(c β : ℝ)| * Real.exp (z (bot β) + K.dist_approx) ≤ Real.exp (z (top β))) :
    ∃ g : exists_renaming_subgroup, disagreement_probability_le (apply_function_to_family g Z) (compose_integer_map (tree_update_map top bot c) Z) (K.π / 4) := by
  classical
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -, -, -, -, -, -, -, h_destructure, h_eval_property⟩ := main_hypothesis_holds_multivariate_polynomial_homogeneous_3
  set ε := 2 * Real.exp (-K.dist_approx)
  have hε : ∀ β, 2 * |(c β : ℝ)| * Real.exp (z (bot β) - z (top β)) ≤ ε := fun β => by
    rw [show z (bot β) - z (top β) = z (bot β) + K.dist_approx + (-K.dist_approx - z (top β)) by ring,
      Real.exp_add]
    calc 2 * |(c β : ℝ)| * (Real.exp (z (bot β) + K.dist_approx) * Real.exp (-K.dist_approx - z (top β)))
        = 2 * (|(c β : ℝ)| * Real.exp (z (bot β) + K.dist_approx)) *
            Real.exp (-K.dist_approx - z (top β)) := by ring
      _ ≤ 2 * Real.exp (z (top β)) * Real.exp (-K.dist_approx - z (top β)) := by gcongr; exact hc β
      _ = ε := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have key : ∀ s : Finset B,
      gaussian_tail_bound_condition_multivariate_polynomial_homogeneous (compose_integer_map (tree_update_map top bot fun β => if β ∈ s then c β else 0) Z) z
        (s.card * ε) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa [update_zero_coefficients_is_identity] using morphism_evaluation_at_points
    | insert b s hb ih =>
      rw [update_insert_decomposition hs c Z hb, Finset.card_insert_of_notMem hb]
      have h := h_destructure _ z _ ih (top b) (bot b) (hs.2 b b) (c b)
      exact ⟨h.1, h.2.trans (by push_cast; linarith [hε b])⟩
  obtain ⟨g, hg⟩ := h_eval_property Z _ z 0 _ morphism_evaluation_at_points (by simpa using key Finset.univ)
  refine ⟨g, hg.trans ?_⟩
  have hQ : 100 * (K.Q : ℝ) ^ 1 ≤ (K.Q : ℝ) ^ 60 := h.Q_pow_gap_exceeds_100 (by norm_num)
  have hcard : (Fintype.card B : ℝ) ≤ K.Q := by exact_mod_cast hB
  have he : 0 < Real.exp (-K.dist_approx) := Real.exp_pos _
  nlinarith [h.normalized_squared_norm.2.1, mul_le_mul_of_nonneg_right hcard he.le,
    mul_le_mul_of_nonneg_right hQ he.le]

theorem update_preserves_predicate_decaying_lambda_parameters {σ : Type} [Fintype σ] [DecidableEq σ] {B : Type}
    [Fintype B] {top bot : B → σ} (c : B → ℤ) (Z : σ → integer_field_index) (a : σ × Fin n → ℝ≥0)
    (y : A.M.F) (e : ℝ) (i m : ℕ) (hs : valid_tree_structure top bot)
    (hc : ∀ β, c β = 0 ∨
      ∀ l, tag_of (fun j => a (top β, j)) l ≤ tag_of (fun j => a (bot β, j)) l) :
    K.representative_condition (compose_integer_map (tree_update_map top bot c) Z) a y e i m ↔ K.representative_condition Z a y e i m := by
  classical
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h_destructure, -⟩ :=
    lattice_approximation.main_conjunction_holds_lattice_approximation
  refine and_congr_right' ?_
  have key : ∀ s : Finset B, lattice_approximation.divisibility_pair K.level
      (compose_integer_map (tree_update_map top bot fun β => if β ∈ s then c β else 0) Z) a y e (i * K.π)
        (m * K.μ) ↔ lattice_approximation.divisibility_pair K.level Z a y e (i * K.π) (m * K.μ) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [update_zero_coefficients_is_identity]
    | insert b s hb ih =>
      rw [update_insert_decomposition hs c Z hb, ← ih]
      rcases hc b with h0 | hl
      · simp [h0, linear_combination_update_multivariate_polynomial_homogeneous]
      · have h := h_destructure K.level
          (compose_integer_map (tree_update_map top bot fun β => if β ∈ s then c β else 0) Z) a y e (i * K.π)
          (m * K.μ) (top b) (bot b) 1 (c b) 0 (hs.2 b b) one_ne_zero (by simp) hl
        simp only [mul_zero, add_zero] at h
        exact ⟨h.2, h.1⟩
  simpa using key Finset.univ

theorem shift_preserves_predicate {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
    (F : is_norm_on_R2 dep → integer_field_index) (z : ι → ℤ) (s t : partition_block dep → ℝ≥0) (ξ : ℝ≥0) (y : A.M.F)
    (e : ℝ)
    (i m : ℕ) (hst : ∀ β, s β ≤ t β ∨ z (G.partition_block.fst_2 β) = 0) :
    K.representative_condition (G.step_update dep z F) (ξ • G.wt dep s t) y e i m ↔
      K.representative_condition F (ξ • G.wt dep s t) y e i m := by
  have hfr : G.step_update dep z F =
      compose_integer_map (tree_update_map (fun β : partition_block dep => ((β, false) : is_norm_on_R2 dep)) (fun β => (β, true))
        fun β => z (G.partition_block.fst_2 β)) F := by
    funext x ω
    rcases x with ⟨β, _ | _⟩ <;> simp [G.step_update, compose_integer_map, tree_update_map]
  rw [hfr]
  refine update_preserves_predicate_decaying_lambda_parameters _ F _ y e i m
    ⟨fun β β' h => by simpa using h, fun β β' h => by simp at h⟩ fun β => ?_
  refine (hst β).symm.imp id fun h l => Finset.sum_le_sum fun j _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul, G.wt]
  split_ifs <;> simp_all [mul_le_mul_of_nonneg_left h ξ.2]

end parameter_data_structure

end multivariate_polynomial_homogeneous.scale_params
