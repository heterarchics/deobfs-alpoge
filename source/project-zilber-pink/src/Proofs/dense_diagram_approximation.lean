module

public import Proofs.covering_ball_diffeq
public import Proofs.star_decomposition_domination
public import Proofs.dense_monotone_approx
public import Proofs.extension_data_compatibility
import Proofs.compatible_sequence_existence

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space katet_metric_space

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable [IsAlgClosed K]
open full_equivalence_data
theorem exists_dense_subdiagram_with_approximation (O : equivariant_module K (eventually_basis_fixing_subgroup p)) (X : full_equivalence_data O.a) :
    ∃ (O' : equivariant_module K (eventually_basis_fixing_subgroup p)) (d : equivariant_matroid_morphism O.a O'.a) (X' : full_equivalence_data O'.a) (𝒟 : Set (full_equivalence_data O'.a)),
      d.perm_preserves_agreement_sets X X' ∧ X' ∈ 𝒟 ∧ (∀ Y ∈ 𝒟, ∀ Z ∈ 𝒟, all_four_evals_vanish Y Z) ∧
      (∀ Y ∈ 𝒟, ∀ Z ∈ 𝒟, ∀ s t : ℚ≥0, ∃ W ∈ 𝒟,
        structured_height_bound ((s : ℝ≥0) • Y) ((t : ℝ≥0) • Z) W) ∧
      ∀ Y ∈ 𝒟, ∃ P ∈ 𝒟, good_pair_structure_bounded_linear_combination_extremality Y P := by
  obtain ⟨τ, hτ⟩ := compatible_valuation_sequences.exists_recurring_sequence
  obtain ⟨Ω, d, Y, hX, hY, h_extra_5⟩ := compatible_valuation_sequences.existence_of_approximating_sequence_compatible_valuation_sequences O X τ
  have hyperfilter_cofinite_eventually_ge : ∀ t m, ∃ n ≥ m, compatible_valuation_sequences.constraint_prop_for_sequence Y n t := fun t m => by
    obtain ⟨n, hnm, rfl⟩ := hτ t m
    exact ⟨n, hnm, h_extra_5 n⟩
  refine ⟨Ω, d, Y 0, Set.range Y, hX, Set.mem_range_self 0, ?_, ?_, ?_⟩
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩; exact hY i j
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ s t
    obtain ⟨n, hn, h⟩ := hyperfilter_cofinite_eventually_ge (.comb i j s t) (i + j)
    exact ⟨Y (n + 1), Set.mem_range_self _, h (by omega) (by omega)⟩
  · rintro _ ⟨i, rfl⟩
    obtain ⟨n, hn, h⟩ := hyperfilter_cofinite_eventually_ge (.adj i) i
    exact ⟨Y (n + 1), Set.mem_range_self _, h hn⟩
private theorem dense_nnrat_cast : Dense (Set.range (NNRat.cast : ℚ≥0 → ℝ≥0)) := by
  refine dense_of_exists_between fun a b hab => ?_
  obtain ⟨q, haq, hqb⟩ := exists_rat_btwn (NNReal.coe_lt_coe.2 hab)
  have hq : (0 : ℚ) ≤ q := by exact_mod_cast a.2.trans haq.le
  refine ⟨_, ⟨⟨q, hq⟩, rfl⟩, ?_, ?_⟩ <;> rw [← NNReal.coe_lt_coe] <;>
    simpa using by assumption
section Mono
variable {M : finite_strict_complete_distance.{0} K} {a : group_action_on_matroid (eventually_basis_fixing_subgroup p) M} (hM : M.lift_sum_formula = 1) {X Y P P' : full_equivalence_data a}
include hM
private theorem equiv_preserves_approximation (h : good_pair_structure_bounded_linear_combination_extremality X P) (e : Eqv X Y) : good_pair_structure_bounded_linear_combination_extremality Y P :=
  ⟨h.compat.congr e ⟨rfl, rfl⟩, h.lift_to_non_T_sigma, by rw [← e.S hM, h.eq, val_power_bound, val_power_bound, e.half_sum_def]⟩
private theorem le_of_scaled_approximation_eq {l l' c c' : ℝ≥0} (h : good_pair_structure_bounded_linear_combination_extremality (l • X) P) (h' : good_pair_structure_bounded_linear_combination_extremality (l' • X) P')
    (hc : all_four_evals_vanish P P') (e : c * (p * l) = c' * l') : Le (c • P) (c' • P') := by
  have up := (h.le hM).2.smul c
  have down := (h'.le hM).1.smul c'
  rw [full_equivalence_data.smul_smul_assoc_bounded_linear_combination_extremality_3, full_equivalence_data.smul_smul_assoc_bounded_linear_combination_extremality_3, mul_assoc c, e, ← full_equivalence_data.smul_smul_assoc_bounded_linear_combination_extremality_3] at up
  exact up.trans down (hc.smul c c')
private theorem le_chain_from_intermediate_approximation {l l' : ℝ≥0} (h : good_pair_structure_bounded_linear_combination_extremality (l • X) P) (h' : good_pair_structure_bounded_linear_combination_extremality (l' • X) P')
    (hc : all_four_evals_vanish P P')
    (sat : ∀ s t : ℚ≥0, ∃ Y Q : full_equivalence_data a, structured_height_bound ((s : ℝ≥0) • P) ((t : ℝ≥0) • P') Y ∧
      good_pair_structure_bounded_linear_combination_extremality Y Q ∧ all_four_evals_vanish P Q ∧ all_four_evals_vanish P' Q)
    (h0 : 0 < l) (h₁ : l < l') (h₂ : l' < p * l) : Le P P' ∧ Le P' ((p : ℝ≥0) • P) := by
  have hp : (p : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hl' : l' ≠ 0 := (h0.trans h₁).ne'
  have intertwining_structured_decomposition_partition_3 : p * l ≠ 0 := mul_ne_zero hp h0.ne'
  have lift : ∀ {Q : full_equivalence_data a}, all_four_evals_vanish P Q → all_four_evals_vanish ((p : ℝ≥0) • P) Q := fun hQ => by
    simpa only [full_equivalence_data.one_smul_eq_bounded_linear_combination_extremality_3] using hQ.smul p 1
  refine ⟨le_unit_scale hM h'.lift_to_non_T_sigma h.lift_to_non_T_sigma hc sat (θ := l' / (p * l)) ?_ ?_, ?_⟩
  · rwa [← mul_div_assoc, mul_div_mul_left _ _ hp, one_lt_div h0]
  · simpa only [full_equivalence_data.one_smul_eq_bounded_linear_combination_extremality_3] using le_of_scaled_approximation_eq hM h h' hc (c := l' / (p * l)) (c' := 1)
      (by rw [one_mul, div_mul_cancel₀ _ intertwining_structured_decomposition_partition_3])
  refine le_unit_scale hM ((special_iff_smul hM).2 h.lift_to_non_T_sigma) h'.lift_to_non_T_sigma (lift hc).symm (θ := l / l') ?_ ?_ ?_
  · intro s t
    obtain ⟨Y, Q, hY, hQ, hPQ, hP'Q⟩ := sat (t * p) s
    refine ⟨Y, Q, ?_, hQ, hP'Q, lift hPQ⟩
    rw [full_equivalence_data.smul_smul_assoc_bounded_linear_combination_extremality_3]
    simpa using hY.symm
  · rwa [← mul_div_assoc, one_lt_div (h0.trans h₁)]
  · exact le_of_scaled_approximation_eq hM h' h hc.symm (by field_simp)
end Mono
theorem nonempty_te_scale_invariant_from_dense_diagram {M : finite_strict_complete_distance.{0} K} {a : group_action_on_matroid (eventually_basis_fixing_subgroup p) M} (hM : M.lift_sum_formula = 1) {X : full_equivalence_data a}
    {𝒟 : Set (full_equivalence_data a)}
    (hX : X ∈ 𝒟) (hc : ∀ Y ∈ 𝒟, ∀ Z ∈ 𝒟, all_four_evals_vanish Y Z)
    (hs : ∀ Y ∈ 𝒟, ∀ Z ∈ 𝒟, ∀ s t : ℚ≥0, ∃ W ∈ 𝒟,
      structured_height_bound ((s : ℝ≥0) • Y) ((t : ℝ≥0) • Z) W)
    (hP : ∀ Y ∈ 𝒟, ∃ P ∈ 𝒟, good_pair_structure_bounded_linear_combination_extremality Y P) : Nonempty (dense_monotone_approx_structure X) := by
  have pick : ∀ l : ℝ≥0, ∃ P ∈ 𝒟, ∀ q : ℚ≥0, (q : ℝ≥0) = l → good_pair_structure_bounded_linear_combination_extremality (l • X) P := by
    intro l
    by_cases hl : ∃ q : ℚ≥0, (q : ℝ≥0) = l
    · obtain ⟨q, rfl⟩ := hl
      obtain ⟨W, hW, hsum⟩ := hs X hX X hX q 0
      obtain ⟨P, h_product_bound_6, h_intro_param_2⟩ := hP W hW
      have e := triangle_smul_additivity X q 0; rw [add_zero] at e
      refine ⟨P, h_product_bound_6, fun _ _ => equiv_preserves_approximation hM h_intro_param_2 ?_⟩
      simp only [NNRat.cast_zero] at hsum
      exact ⟨hsum.2.1.trans e.2.1.symm, hsum.2.2.trans e.2.2.symm⟩
    · exact ⟨X, hX, fun q hq => (hl ⟨q, hq⟩).elim⟩
  choose P h_product_bound_6 gauss_theta_witness using pick
  have good_pair_extremality : ∀ l ∈ Set.range (NNRat.cast : ℚ≥0 → ℝ≥0), good_pair_structure_bounded_linear_combination_extremality (l • X) (P l) := by
    rintro _ ⟨q, rfl⟩; exact gauss_theta_witness _ q rfl
  refine ⟨⟨_, dense_nnrat_cast, P, good_pair_extremality, fun l _ => hc X hX _ (h_product_bound_6 l),
    fun l _ l' _ => hc _ (h_product_bound_6 l) _ (h_product_bound_6 l'),
    fun l hl l' hl' => le_chain_from_intermediate_approximation hM (good_pair_extremality l hl) (good_pair_extremality l' hl') (hc _ (h_product_bound_6 l) _ (h_product_bound_6 l'))
      fun s t => ?_⟩⟩
  obtain ⟨W, hW, hsum⟩ := hs _ (h_product_bound_6 l) _ (h_product_bound_6 l') s t
  obtain ⟨Q, hQ, subgroup_le⟩ := hP W hW
  exact ⟨W, Q, hsum, subgroup_le, hc _ (h_product_bound_6 l) _ hQ, hc _ (h_product_bound_6 l') _ hQ⟩
theorem exists_extension_with_nonempty_te_scale_invariant (O : equivariant_module K (eventually_basis_fixing_subgroup p)) (X : full_equivalence_data O.a) :
    ∃ (O' : equivariant_module K (eventually_basis_fixing_subgroup p)) (d : equivariant_matroid_morphism O.a O'.a) (X' : full_equivalence_data O'.a),
      d.perm_preserves_agreement_sets X X' ∧ Nonempty (hilbert_space_like_structure X') := by
  obtain ⟨O', d, X', 𝒟, hd, hX, hc, hs, hP⟩ := exists_dense_subdiagram_with_approximation O X
  exact ⟨O', d, X', hd, (nonempty_te_scale_invariant_from_dense_diagram O'.one hX hc hs hP).elim fun P => P.dense_module_construction O'.one⟩
end entropy_decomposition_determinant.probabilistic_independence_bounds
