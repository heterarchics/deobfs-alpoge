module
public import Proofs.fixed_submodule_decomposition

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace additive_combinatorics_sieve.Field
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

namespace bounded_step_support
open Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

def antitone_bounded_sequence {M : Type*} [valued_complete_lattice M] (x : step_function_structure_entropy_decomposition_determinant M) (A : ℝ) : Prop :=
  (∀ a ≤ 0, x.step a = ⊤) ∧ ∀ a, A < a → x.step a = ⊥

theorem zero_has_bounded_step_support {M : Type*} [valued_complete_lattice M] : antitone_bounded_sequence (0 : step_function_structure_entropy_decomposition_determinant M) 0 := by
  refine ⟨fun a ha => ?_, fun a ha => ?_⟩
  · rw [step_function_structure_entropy_decomposition_determinant.zero_step_in_distinguished_subset, if_pos ha]
  · rw [step_function_structure_entropy_decomposition_determinant.zero_step_in_distinguished_subset, if_neg (not_le.mpr ha)]

theorem smul_preserves_bounded_step_support {M : Type*} [valued_complete_lattice M] (c : ℝ≥0) (T : M) :
    antitone_bounded_sequence (c • step_function_structure_entropy_decomposition_determinant.lift_equiv T) (c : ℝ) := by
  by_cases hc : c = 0
  · subst hc
    rw [normed_smul_metric_space.zero_smul_eq_zero_normed_cone_structure_3]
    simpa using (zero_has_bounded_step_support : antitone_bounded_sequence (0 : step_function_structure_entropy_decomposition_determinant M) 0)
  · have hpos : (0 : ℝ) < c := lt_of_le_of_ne c.2 (fun h => hc (NNReal.coe_eq_zero.mp h.symm))
    refine ⟨fun a ha => ?_, fun a ha => ?_⟩
    · rw [step_function_structure_entropy_decomposition_determinant.smul_step_eq_apply hc]
      exact step_function_structure_entropy_decomposition_determinant.step_eq_top_when_a_nonpos T (div_nonpos_of_nonpos_of_nonneg ha hpos.le)
    · rw [step_function_structure_entropy_decomposition_determinant.smul_step_eq_apply hc]
      exact step_function_structure_entropy_decomposition_determinant.step_eq_bot_when_a_gt_one T ((one_lt_div hpos).mpr ha)

theorem add_preserves_bounded_step_support {M : Type*} [valued_complete_lattice M] {x y : step_function_structure_entropy_decomposition_determinant M} {A B : ℝ} (hx : antitone_bounded_sequence x A)
    (hy : antitone_bounded_sequence y B) : antitone_bounded_sequence (x ⊞₂ y) (A + B) := by
  refine ⟨fun c hc => ?_, fun c hc => ?_⟩
  · rw [step_function_structure_entropy_decomposition_determinant.add_step_in_D]
    refine le_antisymm le_top (le_iInf₂ fun c' hc' => ?_)
    have h_constant_bound : c' < c := hc'
    refine le_trans ?_ (le_iSup (fun a => x.step a ⊓ y.step (c' - a)) (c' / 2))
    rw [hx.1 _ (by linarith), hy.1 _ (by linarith), inf_top_eq]
  · rw [step_function_structure_entropy_decomposition_determinant.add_step_in_D]
    refine le_antisymm ?_ bot_le
    have hm : (A + B + c) / 2 ∈ Set.Iio c := by
      show (A + B + c) / 2 < c
      linarith
    refine le_trans (iInf₂_le ((A + B + c) / 2) hm) (iSup_le fun a => ?_)
    by_cases ha : A < a
    · rw [hx.2 a ha, bot_inf_eq]
    · rw [hy.2 _ (by linarith), inf_bot_eq]

theorem foldr_preserves_bounded_step_support {M : Type*} [valued_complete_lattice M] {ι : Type} (u : ι → step_function_structure_entropy_decomposition_determinant M) (r : ι → ℝ)
    (hu : ∀ j, antitone_bounded_sequence (u j) (r j)) (l : List ι) :
    antitone_bounded_sequence ((l.map u).foldr (· ⊞₂ ·) 0) (l.map r).sum := by
  induction l with
  | nil => simpa using (zero_has_bounded_step_support : antitone_bounded_sequence (0 : step_function_structure_entropy_decomposition_determinant M) 0)
  | cons j l ih =>
    simpa only [List.map_cons, List.foldr_cons, List.sum_cons] using add_preserves_bounded_step_support (hu j) ih

theorem weighted_sum_bounded_step_support {k : ℕ} (T : Fin k → h.W.M.Sub Unit) (c : Fin k → ℝ≥0) :
    (∀ a ≤ 0, (span_of_finset_pairwise Finset.univ fun j => c j • step_function_structure_entropy_decomposition_determinant.lift_equiv (T j)).step a = ⊤) ∧
      ∀ a, ∑ j, (c j : ℝ) < a → (span_of_finset_pairwise Finset.univ fun j => c j • step_function_structure_entropy_decomposition_determinant.lift_equiv (T j)).step a = ⊥ := by
  have key := foldr_preserves_bounded_step_support (fun j => c j • step_function_structure_entropy_decomposition_determinant.lift_equiv (T j)) (fun j => (c j : ℝ))
    (fun j => smul_preserves_bounded_step_support (c j) (T j)) (Finset.univ : Finset (Fin k)).toList
  rw [Finset.sum_map_toList] at key
  exact key

end bounded_step_support

end additive_combinatorics_sieve.Field
