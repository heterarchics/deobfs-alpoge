module
public import Proofs.entropy_distance_bounds
public import Proofs.cone_decomposition_validity
public import Proofs.cone_measure_moment
public import Proofs.cone_construction_properties

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable {σ : Type} [Fintype σ] [DecidableEq σ]

private theorem core_map_commutes_with_finset_sum_additive_combinatorics_sieve_2 {K : Type} [Field K] {W : admissible_structure_entropy_decomposition_determinant K} (c : Core W) {ι : Type} (s : Finset ι)
    (u : ι → c.W'.M.F) : c.core_morphism_map (span_of_finset_pairwise s u) = span_of_finset_pairwise s fun i => c.core_morphism_map (u i) := by
  unfold span_of_finset_pairwise
  generalize s.toList = l
  induction l with
  | nil => simp [c.zero_probabilistic_independence_bounds]
  | cons x l ih => simp [c.additive_probabilistic_independence_bounds, ih]

private theorem finset_sum_of_zeros {X : Type} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X] {ι : Type} (s : Finset ι) {u : ι → X}
    (h : ∀ i, u i = 0) : span_of_finset_pairwise s u = 0 := by
  unfold span_of_finset_pairwise
  generalize s.toList = l
  induction l with
  | nil => rfl
  | cons x l ih => simp [h x, ih]

namespace main_construction_data_additive_combinatorics_sieve
variable (w : main_construction_data_additive_combinatorics_sieve) (P : Nat.Primes) (hP : 7 ≤ (P : ℕ)) {n : ℕ}
include hP

theorem unfold_core (a : σ → ℕ → ℝ → ℝ≥0) (E : σ → product_finite_type → ZMod ((P : ℕ) ^ n)) :
    w.cone_module_from_family P n a E = (w.core P).core_morphism_map (Cone.cone_module_from_family (w.sys P hP) n a fun o α => E α o) := by
  unfold main_construction_data_additive_combinatorics_sieve.cone_module_from_family Cone.cone_module_from_family
  rw [core_map_commutes_with_finset_sum_additive_combinatorics_sieve_2]
  congr 1
  funext α
  simp [main_construction_data_additive_combinatorics_sieve.parallel_set, hP]

theorem additive_rational_approximation_construction {a b : σ → ℕ → ℝ → ℝ≥0} (ha : ∀ α, decreasing_truncated_sequence_prop n (a α)) (hb : ∀ α, decreasing_truncated_sequence_prop n (b α))
    {E : σ → product_finite_type → ZMod ((P : ℕ) ^ n)} (hE : uniform_random_variable fun o α => E α o) :
    w.cone_module_from_family P n (a + b) E = w.cone_module_from_family P n a E ⊞₂ w.cone_module_from_family P n b E := by
  rw [unfold_core w P hP, unfold_core w P hP, unfold_core w P hP, Cone.additive_rational_approximation_construction (w.sys P hP) ha hb hE,
    Core.additive_probabilistic_independence_bounds]

theorem smul_rational_approximation_construction {a : σ → ℕ → ℝ → ℝ≥0} (ha : ∀ α, decreasing_truncated_sequence_prop n (a α)) (t : ℝ≥0)
    {E : σ → product_finite_type → ZMod ((P : ℕ) ^ n)} (hE : uniform_random_variable fun o α => E α o) :
    w.cone_module_from_family P n (t • a) E = t • w.cone_module_from_family P n a E := by
  rw [unfold_core w P hP, unfold_core w P hP, Cone.smul_rational_approximation_construction (w.sys P hP) ha t hE, Core.nnonneg_smul]

theorem cone_zero_weight_gives_zero {E : σ → product_finite_type → ZMod ((P : ℕ) ^ n)} (hE : uniform_random_variable fun o α => E α o) :
    w.cone_module_from_family P n (0 : σ → ℕ → ℝ → ℝ≥0) E = 0 := by
  rw [unfold_core w P hP]
  have h0 : Cone.cone_module_from_family (w.sys P hP) n (0 : σ → ℕ → ℝ → ℝ≥0) (fun o α => E α o) = 0 := by
    unfold Cone.cone_module_from_family
    exact finset_sum_of_zeros _ fun α => Cone.P_zero_eq_zero (w.sys P hP) ((indep_pi_iff.1 hE).1 α)
  rw [h0, Core.zero_probabilistic_independence_bounds]

theorem group_action_rational_approximation_construction {a : σ → ℕ → ℝ → ℝ≥0} (ha : ∀ α, decreasing_truncated_sequence_prop n (a α)) (g : equiv_relabeling_as_monodromy_matrix)
    {E : σ → product_finite_type → ZMod ((P : ℕ) ^ n)} (hE : uniform_random_variable fun o α => E α o) :
    g • w.cone_module_from_family P n a E = w.cone_module_from_family P n a fun α => loc_action g (E α) := by
  rw [unfold_core w P hP, unfold_core w P hP, ← Core.map_preserves_group_smul]
  congr 1
  exact (Cone.transform_preserves_validity (w.sys P hP) ha).eqv g _ hE

theorem sum_type_decomposition {τ : Type} [Fintype τ] [DecidableEq τ] {a : σ ⊕ τ → ℕ → ℝ → ℝ≥0} (ha : ∀ α, decreasing_truncated_sequence_prop n (a α))
    {E : σ ⊕ τ → product_finite_type → ZMod ((P : ℕ) ^ n)} (hE : uniform_random_variable fun o α => E α o) :
    w.cone_module_from_family P n a E = w.cone_module_from_family P n (fun α => a (Sum.inl α)) (fun α => E (Sum.inl α)) ⊞₂
      w.cone_module_from_family P n (fun α => a (Sum.inr α)) (fun α => E (Sum.inr α)) := by
  rw [unfold_core w P hP, unfold_core w P hP, unfold_core w P hP, Cone.sum_type_decomposition (w.sys P hP) ha hE,
    Core.additive_probabilistic_independence_bounds]

end main_construction_data_additive_combinatorics_sieve

end additive_combinatorics_sieve
