module

public import Proofs.spec_index_filtration
import Proofs.partition_preservation

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation.filtration_truncation.spectral_index_splitting
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {E : main_structure_spectral_character_approximation L}

theorem triple_decomposition (F : E.filtration_data_diophantine_approximation_main_10) {k : ℕ} (hk : k < F.r) :
    uniform_random_variable fun ω => (F.X.X k ω, T₀ F k ω, F.X.X (k + 1) ω) := by
  have hk' : k < F.S.r := by rw [F.r_eq]; exact hk
  have hfr := F.X.measurable_split_coordinates k hk'.le
  have hp : uniform_random_variable (shifted_pair (fun ω => (F.X.X k ω, T₀ F k ω, F.X.X (k + 1) ω)) F.X.U) := by
    refine equal_partition_preservation hfr (fun ω ω' => ?_) ?_
    · simp only [shifted_pair, T₀, Prod.mk.injEq]
      constructor
      · rintro ⟨h1, h2, hU⟩
        refine ⟨⟨by simpa using congrFun h2 ⟨0, by omega⟩, ⟨h1, funext fun i => congrFun h2 ⟨i + 2, by omega⟩⟩,
          congrFun h2 ⟨1, by omega⟩⟩, hU⟩
      · rintro ⟨⟨h0, ⟨h1, hh⟩, h_coeff_eq_5⟩, hU⟩
        refine ⟨h1, funext fun i => ?_, hU⟩
        rcases i with ⟨i, hi⟩
        match i, hi with
        | 0, _ => simpa using h0
        | 1, _ => exact h_coeff_eq_5
        | i + 2, hi => exact congrFun hh ⟨i, by omega⟩
    · have e1 : (∏ x : Fin (F.S.r + 1 - k), ∏ _c : E.w.D, Fintype.card (ZMod (F.S.N (k + (x : ℕ))))) =
          (∏ _c : E.w.D, Fintype.card (ZMod (F.S.N k))) * (∏ _c : E.w.D, Fintype.card (ZMod (F.S.N (k + 1)))) *
            ∏ x : Fin (F.S.r - k - 1), ∏ _c : E.w.D, Fintype.card (ZMod (F.S.N (k + ((x : ℕ) + 2)))) := by
        rw [show F.S.r + 1 - k = F.S.r - k - 1 + 2 by omega, Fin.prod_univ_succ, Fin.prod_univ_succ]
        simp only [Fin.val_succ, Fin.val_zero, add_zero, zero_add, Nat.reduceAdd, add_assoc]
        ring
      simp only [Fintype.card_prod, Fintype.card_pi, split_module_type]
      rw [e1]
      ring
  exact independent_family_measure.indep_fst hp

theorem span_neq_distinct_points (F : E.filtration_data_diophantine_approximation_main_10) {k : ℕ} (hk : k < F.r) : uniform_random_variable fun ω γ => lift_to_Q F k γ ω := by
  have h2 : uniform_random_variable (shifted_pair (T₀ F k) (F.X.X (k + 1))) :=
    independent_family_measure.pair_independent_snd (E := F.X.X k) (triple_decomposition F hk)
  refine equal_partition_preservation h2 (fun ω ω' => ?_) ?_
  · simp only [shifted_pair, T₀, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨ha, hb⟩, hc⟩
      funext γ
      rcases γ with (i | i) | u
      · rw [congrFun (element_at_fin_lower_component F k i) ω, congrFun (element_at_fin_lower_component F k i) ω']; exact congrFun ha i
      · rw [congrFun (element_at_fin_upper_component F k i) ω, congrFun (element_at_fin_upper_component F k i) ω']; exact congrFun hb i
      · rw [congrFun (element_at_unit_component F k) ω, congrFun (element_at_unit_component F k) ω']; exact hc
    · intro h
      refine ⟨⟨funext fun i => ?_, funext fun i => ?_⟩, ?_⟩
      · have := congrFun h (.inl (.inl i))
        rw [congrFun (element_at_fin_lower_component F k i) ω, congrFun (element_at_fin_lower_component F k i) ω'] at this
        exact this
      · have := congrFun h (.inl (.inr i))
        rw [congrFun (element_at_fin_upper_component F k i) ω, congrFun (element_at_fin_upper_component F k i) ω'] at this
        exact this
      · have := congrFun h (.inr ())
        rw [congrFun (element_at_unit_component F k) ω, congrFun (element_at_unit_component F k) ω'] at this
        exact this
  · simp only [Fintype.card_prod, Fintype.card_pi, Fintype.prod_sum_type, Fintype.prod_unique, split_module_type]
    rfl

end spectral_character_approximation.main_structure_spectral_character_approximation.filtration_truncation.spectral_index_splitting

end
