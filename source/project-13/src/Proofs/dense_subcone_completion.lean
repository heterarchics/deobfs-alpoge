module

public import Proofs.norm_bound_section
public import Proofs.star_decomposition_domination
public import Proofs.probabilistic_filtration
public import Proofs.extension_compatibility
import Proofs.compatible_limit_exists

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space katet_metric_space

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable [IsAlgClosed K]
open full_equivalence_data
theorem exists_dense_subcone_with_approximation (O : equivariant_module K (eventually_basis_fixing_subgroup p)) (X : full_equivalence_data O.a) :
    ∃ (O' : equivariant_module K (eventually_basis_fixing_subgroup p)) (d : equivariant_matroid_morphism O.a O'.a) (X' : full_equivalence_data O'.a) (𝒟 : Set (full_equivalence_data O'.a)), d.perm_preserves_agreement_sets X X' ∧
      X' ∈ 𝒟 ∧ (∀ Y ∈ 𝒟, ∀ Z ∈ 𝒟, all_four_evals_vanish Y Z) ∧
      (∀ Y ∈ 𝒟, ∀ Z ∈ 𝒟, ∀ s t : ℚ≥0, ∃ W ∈ 𝒟, good_tuple_structure_growth_sequence_moments ((s : ℝ≥0) • Y) ((t : ℝ≥0) • Z) W) ∧
      ∀ Y ∈ 𝒟, ∃ P ∈ 𝒟, good_pair_structure_bounded_linear_combination_extremality Y P := by
  obtain ⟨τ, hτ⟩ := compatible_valuation_sequences.constraint_type_frequently_hit
  obtain ⟨Ω, d, Y, eval_shift_hom, compat, done⟩ := compatible_valuation_sequences.diagonalization_with_separated_values O X τ
  refine ⟨Ω, d, Y 0, Set.range Y, eval_shift_hom, ⟨0, rfl⟩, ?_, ?_, ?_⟩
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    exact compat i j
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ s t
    obtain ⟨n, hn, e⟩ := hτ (.comb i j s t) (max i j)
    exact ⟨_, ⟨n + 1, rfl⟩, (e ▸ done n : compatible_valuation_sequences.constraint_prop_for_sequence Y n (.comb i j s t)) (le_of_max_le_left hn)
      (le_of_max_le_right hn)⟩
  · rintro _ ⟨i, rfl⟩
    obtain ⟨n, hn, e⟩ := hτ (.adj i) i
    exact ⟨_, ⟨n + 1, rfl⟩, (e ▸ done n : compatible_valuation_sequences.constraint_prop_for_sequence Y n (.adj i)) hn⟩
private theorem dense_nnrat_cast_range : Dense (Set.range (NNRat.cast : ℚ≥0 → ℝ≥0)) := by
  refine dense_of_exists_between fun x y h => ?_
  obtain ⟨q, h₁, h₂⟩ := exists_rat_btwn (NNReal.coe_lt_coe.2 h)
  lift q to ℚ≥0 using by exact_mod_cast x.2.trans h₁.le
  exact ⟨q, ⟨q, rfl⟩, by exact_mod_cast h₁, by exact_mod_cast h₂⟩
section Mono
variable {M : finite_strict_complete_distance.{0} K} {a : group_action_on_matroid (eventually_basis_fixing_subgroup p) M} (hM : M.top_val = 1) {X Y P P' : full_equivalence_data a}
include hM
private theorem equiv_preserves_approximation (h : good_pair_structure_bounded_linear_combination_extremality X P) (e : Eqv X Y) : good_pair_structure_bounded_linear_combination_extremality Y P :=
  ⟨h.compat.congr e ⟨rfl, rfl⟩, h.lift_to_non_T_sigma, by rw [← e.S hM, h.eq, distance_p1X_2L, distance_p1X_2L, e.midpoint_def]⟩
private theorem scaled_approximation_le {l l' c c' : ℝ≥0} (h : good_pair_structure_bounded_linear_combination_extremality (l • X) P) (h' : good_pair_structure_bounded_linear_combination_extremality (l' • X) P') (hc : all_four_evals_vanish P P')
    (e : c * (p * l) = c' * l') : Le (c • P) (c' • P') := by
  have h₁ := (h.le hM).2.smul c
  have h₂ := (h'.le hM).1.smul c'
  rw [full_equivalence_data.smul_smul_assoc_bounded_linear_combination_extremality_2, full_equivalence_data.smul_smul_assoc_bounded_linear_combination_extremality_2, mul_assoc, e] at h₁
  rw [full_equivalence_data.smul_smul_assoc_bounded_linear_combination_extremality_2] at h₂
  exact h₁.trans h₂ (hc.smul c c')
private theorem sandwich_le_between_scaled_approximations {l l' : ℝ≥0} (h : good_pair_structure_bounded_linear_combination_extremality (l • X) P) (h' : good_pair_structure_bounded_linear_combination_extremality (l' • X) P') (hc : all_four_evals_vanish P P')
    (sat : ∀ s t : ℚ≥0, ∃ Y Q : full_equivalence_data a, good_tuple_structure_growth_sequence_moments ((s : ℝ≥0) • P) ((t : ℝ≥0) • P') Y ∧ good_pair_structure_bounded_linear_combination_extremality Y Q ∧
      all_four_evals_vanish P Q ∧ all_four_evals_vanish P' Q)
    (h0 : 0 < l) (h₁ : l < l') (h₂ : l' < p * l) : Le P P' ∧ Le P' ((p : ℝ≥0) • P) := by
  have hp : (p : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have k_nonneg_2 : 0 < l' := h0.trans h₁
  have right : ∀ {W}, all_four_evals_vanish P W → all_four_evals_vanish ((p : ℝ≥0) • P) W := fun hW => by
    simpa only [full_equivalence_data.one_smul_eq_bounded_linear_combination_extremality_2] using hW.smul p 1
  constructor
  · refine unit_scaling_implies_le hM h'.lift_to_non_T_sigma h.lift_to_non_T_sigma hc sat (θ := l' / (p * l)) ?_ ?_
    · rwa [← mul_div_assoc, mul_div_mul_left _ _ hp, one_lt_div h0]
    · simpa only [full_equivalence_data.one_smul_eq_bounded_linear_combination_extremality_2] using scaled_approximation_le hM h h' hc (c := l' / (p * l)) (c' := 1)
        (by rw [div_mul_cancel₀ _ (mul_ne_zero hp h0.ne'), one_mul])
  · refine unit_scaling_implies_le hM ((scalar_mul_iff_property hM).2 h.lift_to_non_T_sigma) h'.lift_to_non_T_sigma (right hc).symm (fun s t => ?_) (θ := l / l') ?_ ?_
    · obtain ⟨Y, Q, hY, hQ, c, c'⟩ := sat (t * p) s
      refine ⟨Y, Q, ?_, hQ, c', right c⟩
      rw [full_equivalence_data.smul_smul_assoc_bounded_linear_combination_extremality_2]
      simpa using hY.symm
    · rwa [← mul_div_assoc, one_lt_div k_nonneg_2]
    · exact scaled_approximation_le hM h' h hc.symm (by field_simp)
end Mono
theorem nonempty_completion_from_dense_subcone {M : finite_strict_complete_distance.{0} K} {a : group_action_on_matroid (eventually_basis_fixing_subgroup p) M} (hM : M.top_val = 1) {X : full_equivalence_data a} {𝒟 : Set (full_equivalence_data a)}
    (hX : X ∈ 𝒟) (hc : ∀ Y ∈ 𝒟, ∀ Z ∈ 𝒟, all_four_evals_vanish Y Z)
    (hs : ∀ Y ∈ 𝒟, ∀ Z ∈ 𝒟, ∀ s t : ℚ≥0, ∃ W ∈ 𝒟, good_tuple_structure_growth_sequence_moments ((s : ℝ≥0) • Y) ((t : ℝ≥0) • Z) W)
    (hP : ∀ Y ∈ 𝒟, ∃ P ∈ 𝒟, good_pair_structure_bounded_linear_combination_extremality Y P) : Nonempty (filtration_data_probabilistic_independence_bounds X) := by
  have ex : ∀ l : ℝ≥0, ∃ P ∈ 𝒟, l ∈ Set.range (NNRat.cast : ℚ≥0 → ℝ≥0) → good_pair_structure_bounded_linear_combination_extremality (l • X) P := fun l => by
    by_cases hl : l ∈ Set.range (NNRat.cast : ℚ≥0 → ℝ≥0)
    · obtain ⟨q, rfl⟩ := hl
      obtain ⟨W, hW, sum⟩ := hs X hX X hX q 0
      obtain ⟨P, hP, good_pair_extremality⟩ := hP W hW
      have e := triangle_smul_add X q ((0 : ℚ≥0) : ℝ≥0)
      rw [show (q : ℝ≥0) + ((0 : ℚ≥0) : ℝ≥0) = q by simp] at e
      exact ⟨P, hP, fun _ => equiv_preserves_approximation hM good_pair_extremality ⟨sum.2.1.trans e.2.1.symm, sum.2.2.trans e.2.2.symm⟩⟩
    · exact ⟨X, hX, fun h => absurd h hl⟩
  choose P mem good_pair_extremality using ex
  refine ⟨⟨Set.range NNRat.cast, dense_nnrat_cast_range, P, good_pair_extremality, fun l _ => hc X hX _ (mem l),
    fun l _ l' _ => hc _ (mem l) _ (mem l'), fun l hl l' hl' => ?_⟩⟩
  refine sandwich_le_between_scaled_approximations hM (good_pair_extremality l hl) (good_pair_extremality l' hl') (hc _ (mem l) _ (mem l')) fun s t => ?_
  obtain ⟨W, hW, sum⟩ := hs _ (mem l) _ (mem l') s t
  obtain ⟨Q, hQ, hp_result⟩ := hP W hW
  exact ⟨W, Q, sum, hp_result, hc _ (mem l) _ hQ, hc _ (mem l') _ hQ⟩
theorem exists_origin_with_nonempty_completion (O : equivariant_module K (eventually_basis_fixing_subgroup p)) (X : full_equivalence_data O.a) :
    ∃ (O' : equivariant_module K (eventually_basis_fixing_subgroup p)) (d : equivariant_matroid_morphism O.a O'.a) (X' : full_equivalence_data O'.a), d.perm_preserves_agreement_sets X X' ∧ Nonempty (measure_supported_on_interval_with_add_smul_inner_product_axioms X') := by
  obtain ⟨O', d, X', 𝒟, h, hX, hc, hs, hP⟩ := exists_dense_subcone_with_approximation O X
  obtain ⟨P⟩ := nonempty_completion_from_dense_subcone O'.one hX hc hs hP
  exact ⟨O', d, X', h, P.filtration_yields_object O'.one⟩

end entropy_decomposition_determinant.probabilistic_independence_bounds
