module

public import Proofs.independent_galois_extension

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace scalar_multiplication_foldr_distributivity

variable {X : Type} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X]

theorem smul_foldr_commute (t : ℝ≥0) (l : List X) :
    t • l.foldr (· ⊞₂ ·) 0 = (l.map (t • ·)).foldr (· ⊞₂ ·) 0 := by
  induction l with
  | nil =>
    show t • (0 : X) = 0
    rw [← normed_smul_metric_space.zero_smul' (0 : X), smul_smul, mul_zero]
  | cons x l ih => rw [List.foldr_cons, List.map_cons, List.foldr_cons, smul_dist_add, ih]

theorem smul_finset_sum_distributes {σ : Type} (t : ℝ≥0) (s : Finset σ) (u : σ → X) :
    t • span_of_finset_pairwise s u = span_of_finset_pairwise s fun i => t • u i := by
  unfold span_of_finset_pairwise
  rw [smul_foldr_commute, List.map_map]
  rfl

theorem foldr_zero_of_all_zero (l : List X) (h : ∀ x ∈ l, x = 0) : l.foldr (· ⊞₂ ·) 0 = 0 := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.foldr_cons, h x (by simp), ih fun y hy => h y (by simp [hy]), midpoint_zero_left]

theorem foldr_single_nonzero_modular_pair_constructions {σ : Type} (u : σ → X) (a : σ) (l : List σ) (hl : l.Nodup) (ha : a ∈ l)
    (hu : ∀ i ∈ l, i ≠ a → u i = 0) : (l.map u).foldr (· ⊞₂ ·) 0 = u a := by
  induction l with
  | nil => simp at ha
  | cons x l ih =>
    rw [List.map_cons, List.foldr_cons]
    rw [List.nodup_cons] at hl
    by_cases hx : x = a
    · subst hx
      rw [foldr_zero_of_all_zero _ fun y hy => ?_, op_zero_right]
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hy
      exact hu i (by simp [hi]) fun h => hl.1 (h ▸ hi)
    · rw [hu x (by simp) hx, midpoint_zero_left]
      exact ih hl.2 ((List.mem_cons.1 ha).resolve_left (Ne.symm hx)) fun i hi => hu i (by simp [hi])

end scalar_multiplication_foldr_distributivity

namespace construction_parameters_structure

variable {E : main_structure_spectral_character_approximation L} (F : E.construction_parameters_structure)

def idempotent_decomposition_properties (w : Fin F.M → ℝ≥0) : E.w.W.M.F := span_of_finset_pairwise Finset.univ fun j => w j • F.indexed_c j

theorem weighted_sum_of_ones : F.idempotent_decomposition_properties 1 = F.C := by
  unfold idempotent_decomposition_properties C
  exact finset_sum_congr_modular_pair_constructions fun j _ => by rw [Pi.one_apply, one_smul]

theorem weighted_sum_of_inverse_card : F.idempotent_decomposition_properties (fun _ => (F.M : ℝ≥0)⁻¹) = F.C_normalized := by
  unfold idempotent_decomposition_properties C_normalized C
  rw [scalar_multiplication_foldr_distributivity.smul_finset_sum_distributes]

theorem weighted_sum_single_basis_construction_and_lipschitz_estimates (j : Fin F.M) : F.idempotent_decomposition_properties (Pi.single j 1) = F.indexed_c j := by
  unfold idempotent_decomposition_properties
  unfold span_of_finset_pairwise
  refine (scalar_multiplication_foldr_distributivity.foldr_single_nonzero_modular_pair_constructions _ j _ (Finset.nodup_toList _) (Finset.mem_toList.2 (Finset.mem_univ _))
    fun i _ hi => ?_).trans ?_
  · rw [Pi.single_eq_of_ne hi, normed_smul_metric_space.zero_smul']
  · rw [Pi.single_eq_same, one_smul]

theorem weighted_sum_smul_construction_and_lipschitz_estimates (t : ℝ≥0) (w : Fin F.M → ℝ≥0) : t • F.idempotent_decomposition_properties w = F.idempotent_decomposition_properties (t • w) := by
  unfold idempotent_decomposition_properties
  rw [scalar_multiplication_foldr_distributivity.smul_finset_sum_distributes]
  exact finset_sum_congr_modular_pair_constructions fun j _ => by rw [Pi.smul_apply, smul_eq_mul, mul_smul]

end construction_parameters_structure

end spectral_character_approximation.main_structure_spectral_character_approximation

end
