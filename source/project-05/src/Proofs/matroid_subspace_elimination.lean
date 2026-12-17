module

public import Proofs.matrix_map_lattice_preservation
import Proofs.matrix_split_selection

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space
namespace adelic_structure
variable (A : adelic_structure)

open Classical in
def option_elim_matrix {ι ι' : Type} (e : Option ι' ≃ ι) (v : ι' → ℤ) : Matrix ι' ι ℤ :=
  fun j k => (e.symm k).elim (-v j) fun j' => if j = j' then 1 else 0

open Classical in
inductive sub_elimination_relation : ∀ (ι : Type) [Fintype ι], A.M.Sub ι → (ι → ℝ) → (ι → ℕ) → ℝ≥0∞ → ℝ → Prop
  | nil (ι : Type) [Fintype ι] [IsEmpty ι] (S a c) : sub_elimination_relation ι S a c 0 0
  | step {ι ι' : Type} [Fintype ι] [Fintype ι'] (e : Option ι' ≃ ι) (v : ι' → ℤ) (S : A.M.Sub ι) (a : ι → ℝ)
      (c : ι → ℕ) (X : ℝ≥0∞) (y : ℝ) :
      (∀ j, v j ≠ 0 → Real.log |(v j : ℝ)| ≤ a (e none) - a (e (some j))) →
      sub_elimination_relation ι' (mapped_sub (option_elim_matrix e v) S) (fun j => a (e (some j)))
        (fun j => c (e (some j)) + if v j = 0 then 0 else 1) X y →
      sub_elimination_relation ι S a c (A.total_log_prime_weighted_measure (option_elim_matrix e v) S + X)
        (y + a (e none) * (finite_strict_complete_distance.log_cubed_bound S - finite_strict_complete_distance.log_cubed_bound (mapped_sub (option_elim_matrix e v) S)) - Real.log (1 + c (e none)))

def weighted_entropy_sum_submodule_elimination_and_entropy {μ : Type} [Fintype μ] (U : μ → A.M.Sub Unit) (a : μ → ℝ) : ℝ :=
  ∑ j, (a j * finite_strict_complete_distance.log_cubed_bound (U j) + Real.binEntropy (finite_strict_complete_distance.log_cubed_bound (U j)))

variable {A} {ι κ : Type} [Fintype ι] [Fintype κ] {S : A.M.Sub ι} {a : ι → ℝ} {c : ι → ℕ} {X : ℝ≥0∞} {y : ℝ}

private theorem option_elim_matrix_properties [DecidableEq ι] [DecidableEq κ] (e : Option κ ≃ ι) (v : κ → ℤ) :
    diophantine_sieve_existence.matrix_split_data (option_elim_matrix e v) (diophantine_sieve_existence.selection_matrix_matrix_split_and_selection e) (diophantine_sieve_existence.extended_vector_map e v) (diophantine_sieve_existence.unit_selection_matrix e) where
  core_K_indexed := by
    ext j j'
    simp [Matrix.mul_apply, diophantine_sieve_existence.selection_matrix_matrix_split_and_selection, option_elim_matrix, Matrix.one_apply]
  h_col_matrix_zero := by
    ext j _
    simp [Matrix.mul_apply, ← e.sum_comp, Fintype.sum_option, diophantine_sieve_existence.toColMatrix, diophantine_sieve_existence.extended_vector_map, option_elim_matrix]
  fueter_polya_integer_implies_full := by
    ext k k'
    obtain ⟨k, rfl⟩ := e.surjective k
    obtain ⟨k', rfl⟩ := e.surjective k'
    cases k <;> cases k' <;>
      simp [Matrix.mul_apply, diophantine_sieve_existence.selection_matrix_matrix_split_and_selection, diophantine_sieve_existence.toColMatrix, diophantine_sieve_existence.extended_vector_map, diophantine_sieve_existence.unit_selection_matrix, option_elim_matrix, Matrix.one_apply]

private theorem sub_elimination_relation.unfold (h : A.sub_elimination_relation ι S a c X y) :
    ∃ (n : ℕ) (v : Matrix ι (Fin n) ℤ) (T : ℕ → A.M.Sub ι) (lam : Fin n → ℝ), diophantine_sieve_existence.filtration_data_matrix_split_and_selection S a c X y v T lam := by
  induction h with
  | nil ι S a c => exact ⟨0, _, _, _, diophantine_sieve_existence.filtration_data_matrix_split_and_selection.valuation_trivial S a c⟩
  | step e v S a c X y boolean_component_weight _ ih =>
    classical
    obtain ⟨n, w, T, lam, h⟩ := ih
    exact ⟨n + 1, _, _, _, diophantine_sieve_existence.filtration_data_matrix_split_and_selection.fin_succ_convolution e (option_elim_matrix_properties e v) boolean_component_weight h⟩

theorem sub_elimination_relation.sub_elimination_bound {U : ι → A.M.Sub Unit} (hU : ∀ j, U j ∈ A.step_family) (h : A.sub_elimination_relation ι (matrix_step_filtration_foundations.singletons_iInf U) a c X y) :
    X ≠ ∞ ∧ X.toReal + y ≤ A.weighted_entropy_sum_submodule_elimination_and_entropy U a := by
  obtain ⟨n, v, T, lam, h⟩ := h.unfold
  exact h.sub_elimination_bound hU

omit [Fintype ι] in
private theorem matrix_equiv_mul {R μ : Type} [CommRing R] (t : Matrix μ κ R) (e : ι ≃ κ) :
    t * equivalence_permutation_matrix R e = t.submatrix id e := by
  ext m i
  rw [Matrix.mul_apply, Finset.sum_eq_single (e i) (fun k _ hk => by simp [equivalence_permutation_matrix, hk.symm]) (by simp)]
  simp [equivalence_permutation_matrix]

private theorem degree_invariant_under_equiv (e : ι ≃ κ) (S : A.M.Sub ι) : finite_strict_complete_distance.log_cubed_bound (bounded_equiv e S) = finite_strict_complete_distance.log_cubed_bound S := by
  have le : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (e : ι ≃ κ) (S : A.M.Sub ι),
      finite_strict_complete_distance.log_cubed_bound (bounded_equiv e S) ≤ finite_strict_complete_distance.log_cubed_bound S := fun e S => by
    rw [finite_strict_complete_distance.entropy_map_add_comap (equivalence_permutation_matrix ℚ e) S]
    exact le_add_of_nonneg_right ENNReal.toReal_nonneg
  refine le_antisymm (le e S) ?_
  have back : bounded_equiv e.symm (bounded_equiv e S) = S := by
    classical
    have one : equivalence_permutation_matrix ℚ e.symm * equivalence_permutation_matrix ℚ e = 1 := by
      rw [matrix_equiv_mul]
      ext i j
      simp [equivalence_permutation_matrix, Matrix.one_apply, eq_comm]
    rw [bounded_equiv, bounded_equiv, diophantine_sieve_existence.sub_map_map, one, diophantine_sieve_existence.sub_map_one]
  simpa only [back] using le e.symm (bounded_equiv e S)

theorem sub_elimination_relation.bounded_equiv (h : A.sub_elimination_relation ι S a c X y) (e : ι ≃ κ) :
    A.sub_elimination_relation κ (bounded_equiv e S) (fun k => a (e.symm k)) (fun k => c (e.symm k)) X y := by
  induction h generalizing κ with
  | nil ι S a c =>
    have : IsEmpty κ := e.symm.isEmpty
    exact sub_elimination_relation.nil κ _ _ _
  | @step ι ι' _ _ p v S a c X y boolean_component_weight h _ =>
    have h_zero_locus_prop : mapped_sub (option_elim_matrix (p.trans e) v) (adelic_structure.bounded_equiv e S) = mapped_sub (option_elim_matrix p v) S := by
      rw [mapped_sub, adelic_structure.bounded_equiv, diophantine_sieve_existence.sub_map_map, matrix_equiv_mul]
      congr 1
      ext j k
      simp [option_elim_matrix]
    have h_measure_bound_2 : A.total_log_prime_weighted_measure (option_elim_matrix (p.trans e) v) (adelic_structure.bounded_equiv e S) = A.total_log_prime_weighted_measure (option_elim_matrix p v) S :=
      tsum_congr fun ℓ => congrArg _ (smith_normal_form_submatrix_equiv ℓ e (Equiv.refl ι') (option_elim_matrix p v) S)
    have := sub_elimination_relation.step (p.trans e) v (adelic_structure.bounded_equiv e S) (fun k => a (e.symm k)) (fun k => c (e.symm k)) X y
      (by simpa using boolean_component_weight) (by simpa [h_zero_locus_prop] using h)
    simpa [h_zero_locus_prop, h_measure_bound_2, degree_invariant_under_equiv] using this

theorem sub_elimination_relation.shift (h : A.sub_elimination_relation ι S a c X y) (α : ℝ) :
    A.sub_elimination_relation ι S (fun j => a j + α) c X (y + α * finite_strict_complete_distance.log_cubed_bound S) := by
  induction h with
  | nil ι S a c =>
    rw [diophantine_sieve_existence.submodule_unique_if_empty S ⊥, finite_strict_complete_distance.val_bot_eq_zero_matroid_filtration_valuation, mul_zero, add_zero]
    exact sub_elimination_relation.nil ι _ _ _
  | step e v S a c X y boolean_component_weight _ ih =>
    have := sub_elimination_relation.step e v S (fun j => a j + α) c X _ (by simpa using boolean_component_weight) ih
    convert this using 1
    ring

private theorem log_one_add_nat_subadditive (m n : ℕ) :
    Real.log (1 + (m + n : ℕ)) ≤ Real.log (1 + m) + Real.log (1 + n) := by
  rw [← Real.log_mul (by positivity) (by positivity)]
  refine Real.log_le_log (by positivity) ?_
  have : (0 : ℝ) ≤ m * n := by positivity
  push_cast
  linarith

theorem sub_elimination_relation.fiber_card (h : A.sub_elimination_relation ι S a c X y) (c' : ι → ℕ) :
    ∃ y', y - ∑ j, Real.log (1 + c' j) ≤ y' ∧ A.sub_elimination_relation ι S a (fun j => c j + c' j) X y' := by
  induction h with
  | nil ι S a c => exact ⟨0, by simp, sub_elimination_relation.nil ι _ _ _⟩
  | step e v S a c X y boolean_component_weight _ ih =>
    obtain ⟨y', hy, h⟩ := ih fun j => c' (e (some j))
    refine ⟨_, ?_, sub_elimination_relation.step e v S a (fun j => c j + c' j) X y' boolean_component_weight (by simpa only [add_right_comm] using h)⟩
    have := log_one_add_nat_subadditive (c (e none)) (c' (e none))
    rw [diophantine_sieve_existence.sum_split_none_some e]
    linarith

end adelic_structure
end entropy_decomposition_determinant
