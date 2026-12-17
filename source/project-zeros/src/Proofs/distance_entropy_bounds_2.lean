module
public import Proofs.filter_construction_orthogonality
public import Proofs.shear_matrix_equidistribution
import Proofs.entropy_distance_bounds
import Proofs.normed_cone_structure
import Proofs.event_probability_bounds
import Proofs.coordinate_dependence_reindex

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.pairing_pattern_structure.lattice_sieve_indicator_bounds.distance_and_entropy_bounds

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.Filter

private theorem foldr_sum_distance_bound_distance_and_entropy_bounds {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {ι : Type} (l : List ι) (u v : ι → w.A.M.F) :
    dist ((l.map u).foldr (· ⊞₂ ·) 0) ((l.map v).foldr (· ⊞₂ ·) 0) ≤ (l.map fun i => dist (u i) (v i)).sum := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (normed_smul_metric_space.op_lipschitz _ _ _ _).trans (add_le_add le_rfl ih)

private theorem product_metric_triangle {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {ι : Type} (s : Finset ι) (u v : ι → w.A.M.F) :
    dist (span_of_finset_pairwise s u) (span_of_finset_pairwise s v) ≤ ∑ i ∈ s, dist (u i) (v i) := by
  unfold span_of_finset_pairwise
  rw [← Finset.sum_map_toList]
  exact foldr_sum_distance_bound_distance_and_entropy_bounds _ _ _

private theorem monotone_of_nonneg_param {τ a b : ℝ} (hτ : 0 ≤ τ) (hab : a ≤ b) : sqrt_three_tau_power_plus_tau_h τ a ≤ sqrt_three_tau_power_plus_tau_h τ b := by
  unfold sqrt_three_tau_power_plus_tau_h
  apply Real.sqrt_le_sqrt
  nlinarith [mul_le_mul_of_nonneg_left hab hτ]

theorem entropy_bound_main_distance_and_entropy_bounds {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {Γ Φ : Type} [Fintype Γ] {m : ℕ} (v : option_int_type)
    (T : Γ → Φ × Fin (m + 1) → ℤ) {S : ℝ} (hS : Real.log (Fintype.card Γ) ≤ S) :
    matrix_word_data.valuation_ordering_property (make_filter_object (w := w) m v T) S (2 * m) 0 := by
  intro X X' hX hX' τ h0 h1 hτ
  show dist (span_of_finset_pairwise (Finset.range m) fun i => kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => filter_truncation v i (T (X o)))
    (span_of_finset_pairwise (Finset.range m) fun i => kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => filter_truncation v i (T (X' o))) ≤ 0 + 2 * m * sqrt_three_tau_power_plus_tau_h τ S
  have hN : ∀ (i : ℕ) (Z : product_finite_type → Γ), (Set.range fun o => filter_truncation v i (T (Z o))).ncard ≤ Fintype.card Γ := by
    intro i Z
    have hsub : (Set.range fun o => filter_truncation v i (T (Z o))) ⊆ (fun g => filter_truncation v i (T g)) '' Set.univ := by
      rintro _ ⟨o, rfl⟩
      exact ⟨Z o, Set.mem_univ _, rfl⟩
    calc _ ≤ ((fun g => filter_truncation v i (T g)) '' Set.univ).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
      _ ≤ (Set.univ : Set Γ).ncard := Set.ncard_image_le (Set.toFinite _)
      _ = Fintype.card Γ := by rw [Set.ncard_univ, Nat.card_eq_fintype_card]
  have hb : ∀ i, dist (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => filter_truncation v i (T (X o)))
      (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => filter_truncation v i (T (X' o))) ≤ 2 * sqrt_three_tau_power_plus_tau_h τ S := by
    intro i
    have hp : (probability_x fun o => filter_truncation v i (T (X o)) ≠ filter_truncation v i (T (X' o))) ≤ τ := by
      refine le_trans (modular_update_probability.entropy_monotone_in_event fun o ho => ?_) hτ
      intro hc
      exact ho (by rw [hc])
    have b := dist_bound_by_agreement_fraction w.A.toadmissible_structure_entropy_decomposition_determinant (Loc.comp hX.1 fun g => filter_truncation v i (T g))
      (Loc.comp hX'.1 fun g => filter_truncation v i (T g)) (hN i X) (hN i X') h0 h1 hp
    exact b.trans (mul_le_mul_of_nonneg_left (monotone_of_nonneg_param h0 hS) (by norm_num))
  refine (product_metric_triangle _ _ _).trans ?_
  calc ∑ i ∈ Finset.range m, dist (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => filter_truncation v i (T (X o)))
        (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => filter_truncation v i (T (X' o))) ≤ ∑ _i ∈ Finset.range m, 2 * sqrt_three_tau_power_plus_tau_h τ S :=
        Finset.sum_le_sum fun i _ => hb i
    _ = 0 + 2 * m * sqrt_three_tau_power_plus_tau_h τ S := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      ring

end spectral_character_approximation.pairing_pattern_structure.lattice_sieve_indicator_bounds.distance_and_entropy_bounds
