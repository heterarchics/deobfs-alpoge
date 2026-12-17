module

public import Proofs.energy_approximation_convergence

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.inner_product_convergence
open normed_smul_metric_space katet_metric_space full_equivalence_data
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M : finite_strict_complete_distance.{0} K} {a : group_action_on_matroid (eventually_basis_fixing_subgroup p) M}

theorem equiv_of_shared_relation {X Y Y' Z : full_equivalence_data a} (h : good_tuple_structure_growth_sequence_moments X Y Z) (h' : good_tuple_structure_growth_sequence_moments X Y' Z) : Eqv Y Y' :=
  ⟨h.relation_sum_backward.1.trans h'.relation_sum_backward.1.symm, h.relation_sum_backward.2.trans h'.relation_sum_backward.2.symm⟩

variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] [IsAlgClosed K] (hM : M.top_val = 1)
include hM
theorem scaling_comparison_identity {P R R' V V' : full_equivalence_data a} (hP : P.is_extremal_condition) (hR : R.is_extremal_condition) (hV : good_tuple_structure_growth_sequence_moments P V R)
    (hV' : good_tuple_structure_growth_sequence_moments P V' R') (h : Le R R') (h' : Le R' ((p : ℝ≥0) • P)) : f_zero_distance V V' = f_zero_distance V V := by
  have action_commutes_right_mul := (between_le_ZX hV).symm
  have h_between_le_zy := between_le_ZY hV
  have h_four_evals_vanish : all_four_evals_vanish R' V := (hV.triangle_mem_left_third (between_le_ZX hV').symm h.Le_implies_mem).symm
  have h₁ := h.distance_monotone_le h_between_le_zy h_four_evals_vanish
  have h₂ := h'.distance_monotone_le h_four_evals_vanish (le_smul_left hV.1 _)
  have h₃ := parallel_distance_inequality hM hP hR action_commutes_right_mul
  have h₄ := between_inner_additivity hV (equiv_relation_reflexive P) hV.1.symm
  have h₅ := hV.f_zero_distance action_commutes_right_mul h_between_le_zy.symm
  have h₆ := hV.f_zero_distance hV.1 (equiv_relation_reflexive V)
  have h₇ := hV'.f_zero_distance hV.1 (hV'.triangle_mem_left_third hV.1 h_four_evals_vanish)
  rw [inner_product_smul_left_inner_product_convergence, NNReal.coe_natCast] at h₂
  rw [inner_product_symmetry_inner_product_convergence V R] at h₅
  rw [inner_product_symmetry_inner_product_convergence V V']
  rw [h₅, h₄] at h₃
  linarith

theorem exists_map_embedding {X P₀ : full_equivalence_data a} {lo : ℝ} {D : Set ℝ} (Q : ℝ → full_equivalence_data a) (hP : P₀.is_extremal_condition)
    (all_evals_vanish_2 : all_four_evals_vanish P₀ X) (base : ∀ t ∈ D, all_four_evals_vanish (Q t) X) (compat : ∀ s ∈ D, ∀ t ∈ D, all_four_evals_vanish (Q s) (Q t))
    (lift_to_non_T_sigma : ∀ t ∈ D, (Q t).is_extremal_condition) (ge : ∀ t ∈ D, Le P₀ (Q t)) (le : ∀ t ∈ D, Le (Q t) ((p : ℝ≥0) • P₀))
    (mono : ∀ s ∈ D, ∀ t ∈ D, s ≤ t → Le (Q s) (Q t)) (bot : ∀ t ∈ D, t < lo → Q t = P₀)
    (top : ∀ t ∈ D, p * lo ≤ t → Q t = (p : ℝ≥0) • P₀)
    (lower : ∀ t ∈ D, Le ((min t (p * lo)).toNNReal • X) (Q t))
    (upper : ∀ t ∈ D, lo ≤ t → Le (Q t) ((p * t).toNNReal • X)) : Nonempty (approximation_data_structure_inner_product_convergence X P₀ lo D) := by
  have hex : ∀ t, ∃ V, t ∈ D → good_tuple_structure_growth_sequence_moments P₀ V (Q t) := fun t => by
    by_cases h : t ∈ D
    · exact (ge t h).imp fun V hV _ => hV
    · exact ⟨P₀, fun h' => absurd h' h⟩
  choose V hV using hex
  have hp : (1 : ℝ≥0) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hc : (p : ℝ≥0) - 1 ≠ 0 := (tsub_pos_of_lt hp).ne'
  have all_evals_vanish_3 : ∀ s ∈ D, ∀ t ∈ D, all_four_evals_vanish (V s) (Q t) := fun s hs t ht =>
    (hV s hs).triangle_mem_left_third (ge t ht).Le_implies_mem (compat s hs t ht)
  exact ⟨{
    E := fun t => ((p : ℝ≥0) - 1)⁻¹ • V t
    Q := Q
    all_evals_vanish_2 := all_evals_vanish_2
    base := fun t ht => le_smul_left ((hV t ht).triangle_mem_left_third all_evals_vanish_2 (base t ht)) _
    evals_vanish_3 := fun t ht => le_smul_left (hV t ht).1.symm _
    compat := fun s hs t ht => ((hV t ht).triangle_mem_left_third (hV s hs).1 (all_evals_vanish_3 s hs t ht).symm).symm.smul _ _
    mono := fun s hs t ht h => by
      obtain ⟨W, hW⟩ := mono s hs t ht h
      exact Le.smul ⟨W, parallel_transitivity (hV s hs) (hV t ht) hW⟩ _
    greedy_orthogonal_outside := fun s hs t ht h => by
      simp only [inner_product_smul_left_inner_product_convergence, inner_product_smul_right_inner_product_convergence]
      rw [scaling_comparison_identity hM hP (lift_to_non_T_sigma s hs) (hV s hs) (hV t ht) (mono s hs t ht h) (le t ht)]
    bot := fun t ht h => by
      have h₁ := equiv_of_shared_relation (bot t ht h ▸ hV t ht) (between_zero_smul (equiv_relation_reflexive P₀))
      simp [inner_product_smul_left_inner_product_convergence, inner_product_smul_right_inner_product_convergence, inner_product_respects_equivalence h₁ h₁]
    top := fun t ht h => by
      have h₀ := triangle_smul_add P₀ 1 ((p : ℝ≥0) - 1)
      rw [full_equivalence_data.one_smul_eq_bounded_linear_combination_extremality_2, add_tsub_cancel_of_le hp.le] at h₀
      have h₁ := equivalence_preserved_under_scaling (equiv_of_shared_relation (top t ht h ▸ hV t ht) h₀) ((p : ℝ≥0) - 1)⁻¹
      rwa [full_equivalence_data.smul_smul_assoc_bounded_linear_combination_extremality_2, inv_mul_cancel₀ hc, full_equivalence_data.one_smul_eq_bounded_linear_combination_extremality_2] at h₁
    sum := fun t ht => by
      rw [full_equivalence_data.smul_smul_assoc_bounded_linear_combination_extremality_2, mul_inv_cancel₀ hc, full_equivalence_data.one_smul_eq_bounded_linear_combination_extremality_2]
      exact hV t ht
    lower := lower
    upper := upper }⟩

end entropy_decomposition_determinant.probabilistic_independence_bounds.inner_product_convergence
