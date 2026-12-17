module

public import Proofs.approximation_limit_structure_2

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.inner_product_convergence
open normed_smul_metric_space katet_metric_space full_equivalence_data
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M : finite_strict_complete_distance.{0} K} {a : group_action_on_matroid (eventually_basis_fixing_subgroup p) M}

theorem equiv_of_shared_relation {X Y Y' Z : full_equivalence_data a} (h : structured_height_bound X Y Z) (h' : structured_height_bound X Y' Z) : Eqv Y Y' :=
  ⟨h.weight_dot_eq_quadratic.1.trans h'.weight_dot_eq_quadratic.1.symm, h.weight_dot_eq_quadratic.2.trans h'.weight_dot_eq_quadratic.2.symm⟩

variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] [IsAlgClosed K]
  (hM : M.lift_sum_formula = 1)
include hM
theorem distance_independence_inner_product_convergence {P R R' V V' : full_equivalence_data a} (hP : P.is_extremal_condition) (hR : R.is_extremal_condition) (hV : structured_height_bound P V R)
    (hV' : structured_height_bound P V' R') (h : Le R R') (h' : Le R' ((p : ℝ≥0) • P)) : f_zero_distance V V' = f_zero_distance V V := by
  obtain ⟨⟨W, hW⟩, ⟨U, hU⟩⟩ := And.intro h h'
  have hVW := triangle_transitivity hV hV' hW
  have action_commutes_right_mul := (implies_left hV).symm
  have hvw_symm := hVW.1.symm
  have h_four_evals_vanish := hW.sub_right_in (implies_right hV) hvw_symm
  have h_triangle_mem := hU.sub_left_in h_four_evals_vanish (le_smul_left hV.1 _)
  have e := inner_smul_left_inner_product_convergence (p : ℝ≥0) P V
  have r := inner_product_inequality_alg_closed hM hP hR action_commutes_right_mul
  rw [inner_product_symmetry_inner_product_convergence P R, hV.f_zero_distance (reflexive_bounded_linear_combination_extremality P) hV.1.symm, inner_product_symmetry_inner_product_convergence V P] at r
  push_cast at e
  linarith [hW.f_zero_distance (implies_right hV) hvw_symm, hU.f_zero_distance h_four_evals_vanish h_triangle_mem, hV.f_zero_distance hV.1 (reflexive_bounded_linear_combination_extremality V),
    hV.f_zero_distance action_commutes_right_mul (implies_right hV).symm, hV.f_zero_distance (reflexive_bounded_linear_combination_extremality P) hV.1.symm,
    hVW.f_zero_distance (reflexive_bounded_linear_combination_extremality V) hvw_symm, hvw_symm.nonneg_bounded_linear_combination_extremality, h_triangle_mem.nonneg_bounded_linear_combination_extremality,
    inner_product_symmetry_inner_product_convergence P R, inner_product_symmetry_inner_product_convergence V P, inner_product_symmetry_inner_product_convergence V R, inner_product_symmetry_inner_product_convergence V V']

theorem basis_reindex_existence {X P₀ : full_equivalence_data a} {lo : ℝ} {D : Set ℝ} (Q : ℝ → full_equivalence_data a) (hP : P₀.is_extremal_condition)
    (all_evals_vanish_2 : all_four_evals_vanish P₀ X) (base : ∀ t ∈ D, all_four_evals_vanish (Q t) X)
    (compat : ∀ s ∈ D, ∀ t ∈ D, all_four_evals_vanish (Q s) (Q t)) (lift_to_non_T_sigma : ∀ t ∈ D, (Q t).is_extremal_condition)
    (ge : ∀ t ∈ D, Le P₀ (Q t)) (le : ∀ t ∈ D, Le (Q t) ((p : ℝ≥0) • P₀))
    (mono : ∀ s ∈ D, ∀ t ∈ D, s ≤ t → Le (Q s) (Q t)) (bot : ∀ t ∈ D, t < lo → Q t = P₀)
    (top : ∀ t ∈ D, p * lo ≤ t → Q t = (p : ℝ≥0) • P₀)
    (lower : ∀ t ∈ D, Le ((min t (p * lo)).toNNReal • X) (Q t))
    (upper : ∀ t ∈ D, lo ≤ t → Le (Q t) ((p * t).toNNReal • X)) : Nonempty (approximation_data_structure_inner_product_convergence X P₀ lo D) := by
  have hp : (1 : ℝ≥0) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  set c : ℝ≥0 := (p : ℝ≥0) - 1 with hc
  have hc₀ : c ≠ 0 := (tsub_pos_of_lt hp).ne'
  have cc : ∀ Y : full_equivalence_data a, c • c⁻¹ • Y = Y := fun Y => by
    rw [full_equivalence_data.smul_smul_assoc_bounded_linear_combination_extremality_3, mul_inv_cancel₀ hc₀, full_equivalence_data.one_smul_eq_bounded_linear_combination_extremality_3]
  have hex : ∀ t, ∃ Y, t ∈ D → structured_height_bound P₀ Y (Q t) := fun t => by
    by_cases ht : t ∈ D
    · exact (ge t ht).imp fun _ h _ => h
    · exact ⟨P₀, fun h => (ht h).elim⟩
  choose Y hY using hex
  have discriminant_coeff : ∀ t ∈ D, ∀ W, all_four_evals_vanish P₀ W → all_four_evals_vanish (Q t) W → all_four_evals_vanish (Y t) W :=
    fun t ht _ h₀ h => (hY t ht).sub_left_in h₀ h
  refine ⟨⟨fun t => c⁻¹ • Y t, Q, all_evals_vanish_2,
    fun t ht => le_smul_left (discriminant_coeff t ht X all_evals_vanish_2 (base t ht)) _,
    fun t ht => le_smul_left (discriminant_coeff t ht P₀ (reflexive_bounded_linear_combination_extremality P₀) (ge t ht).sub_right_in.symm) _,
    fun s hs t ht =>
      (discriminant_coeff s hs _ (hY t ht).1 (discriminant_coeff t ht _ (ge s hs).sub_right_in (compat t ht s hs)).symm).smul _ _,
    fun s hs t ht hst => ?_, fun s hs t ht hst => ?_, fun t ht hlt => ?_, fun t ht hle => ?_,
    fun t ht => (cc (Y t)).symm ▸ hY t ht, lower, upper⟩⟩
  · obtain ⟨W, hW⟩ := mono s hs t ht hst
    exact Le.smul ⟨W, triangle_transitivity (hY s hs) (hY t ht) hW⟩ _
  · simp only [inner_smul_left_inner_product_convergence, inner_smul_right_inner_product_convergence,
      distance_independence_inner_product_convergence hM hP (lift_to_non_T_sigma s hs) (hY s hs) (hY t ht) (mono s hs t ht hst) (le t ht)]
  · have e := equiv_of_shared_relation (bot t ht hlt ▸ hY t ht) (between_zero_smul (reflexive_bounded_linear_combination_extremality P₀))
    simp [inner_smul_left_inner_product_convergence, inner_smul_right_inner_product_convergence, inner_eqv_invariant e e]
  · have h₂ : structured_height_bound P₀ (c • P₀) ((p : ℝ≥0) • P₀) := by
      simpa only [full_equivalence_data.one_smul_eq_bounded_linear_combination_extremality_3, hc, add_tsub_cancel_of_le hp.le] using triangle_smul_additivity P₀ 1 c
    have e := equivariant_smul_preserves_equivariance (equiv_of_shared_relation (top t ht hle ▸ hY t ht) h₂) c⁻¹
    rwa [full_equivalence_data.smul_smul_assoc_bounded_linear_combination_extremality_3, inv_mul_cancel₀ hc₀, full_equivalence_data.one_smul_eq_bounded_linear_combination_extremality_3] at e

end entropy_decomposition_determinant.probabilistic_independence_bounds.inner_product_convergence
