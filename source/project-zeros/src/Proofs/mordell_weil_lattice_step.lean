module

public import Proofs.matrix_map_submodule_elimination
import Proofs.matrix_selection_extension
import Proofs.submodule_reindex_membership

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space
namespace matroid_structure_entropy_decomposition_determinant_3
variable (A : matroid_structure_entropy_decomposition_determinant_3)

open Classical in
def option_elim_matrix {ι ι' : Type} (e : Option ι' ≃ ι) (v : ι' → ℤ) : Matrix ι' ι ℤ :=
  fun j k => (e.symm k).elim (-v j) fun j' => if j = j' then 1 else 0

open Classical in
inductive mordell_weil_lattice_step : ∀ (ι : Type) [Fintype ι], A.M.Sub ι → (ι → ℝ) → (ι → ℕ) → ℝ≥0∞ → ℝ → Prop
  | nil (ι : Type) [Fintype ι] [IsEmpty ι] (S a c) : mordell_weil_lattice_step ι S a c 0 0
  | step {ι ι' : Type} [Fintype ι] [Fintype ι'] (e : Option ι' ≃ ι) (v : ι' → ℤ) (S : A.M.Sub ι)
      (a : ι → ℝ)
      (c : ι → ℕ) (X : ℝ≥0∞) (y : ℝ) :
      (∀ j, v j ≠ 0 → Real.log |(v j : ℝ)| ≤ a (e none) - a (e (some j))) →
      mordell_weil_lattice_step ι' (g_S_bound (option_elim_matrix e v) S) (fun j => a (e (some j)))
        (fun j => c (e (some j)) + if v j = 0 then 0 else 1) X y →
      mordell_weil_lattice_step ι S a c (A.total_log_prime_weighted_measure (option_elim_matrix e v) S + X)
        (y + a (e none) * (finite_strict_complete_distance.is_pow_of_succ S - finite_strict_complete_distance.is_pow_of_succ (g_S_bound (option_elim_matrix e v) S)) - Real.log (1 + c (e none)))

def weighted_entropy_sum_submodule_elimination_and_entropy {μ : Type} [Fintype μ] (U : μ → A.M.Sub Unit) (a : μ → ℝ) : ℝ :=
  ∑ j, (a j * finite_strict_complete_distance.is_pow_of_succ (U j) + Real.binEntropy (finite_strict_complete_distance.is_pow_of_succ (U j)))

variable {A} {ι κ : Type} [Fintype ι] [Fintype κ] {S : A.M.Sub ι} {a : ι → ℝ} {c : ι → ℕ}
  {X : ℝ≥0∞} {y : ℝ}

private theorem option_equiv_preserves_lattice_matrix_property [DecidableEq ι] [DecidableEq κ] (e : Option κ ≃ ι) (v : κ → ℤ) :
    diophantine_sieve_existence.matrix_split_data (option_elim_matrix e v) (diophantine_sieve_existence.selection_matrix_matrix_split_and_selection e) (diophantine_sieve_existence.extended_vector_map e v) (diophantine_sieve_existence.unit_selection_matrix e) := by
  refine ⟨?_, ?_, ?_⟩ <;> ext i k
  · simp [Matrix.mul_apply, option_elim_matrix, diophantine_sieve_existence.selection_matrix_matrix_split_and_selection, Matrix.one_apply, ← e.sum_comp,
      Fintype.sum_option]
  · simp [Matrix.mul_apply, option_elim_matrix, diophantine_sieve_existence.toColMatrix, diophantine_sieve_existence.extended_vector_map, ← e.sum_comp, Fintype.sum_option]
  · obtain ⟨i, rfl⟩ := e.surjective i
    obtain ⟨k, rfl⟩ := e.surjective k
    cases i <;> cases k <;>
      simp [Matrix.mul_apply, option_elim_matrix, diophantine_sieve_existence.selection_matrix_matrix_split_and_selection, diophantine_sieve_existence.toColMatrix, diophantine_sieve_existence.extended_vector_map, diophantine_sieve_existence.unit_selection_matrix,
        Matrix.one_apply]

private theorem mordell_weil_lattice_step.unfold (h : A.mordell_weil_lattice_step ι S a c X y) :
    ∃ (n : ℕ) (v : Matrix ι (Fin n) ℤ) (T : ℕ → A.M.Sub ι) (lam : Fin n → ℝ),
      diophantine_sieve_existence.filtration_data_matrix_split_and_selection S a c X y v T lam := by
  classical
  induction h with
  | nil ι S a c => exact ⟨0, 0, fun _ => S, 0, diophantine_sieve_existence.filtration_data_matrix_split_and_selection.sub_base_case S a c⟩
  | step e v S a c X y boolean_component_weight _ ih =>
    obtain ⟨n, w, T, lam, hT⟩ := ih
    exact ⟨_, _, _, _, diophantine_sieve_existence.filtration_data_matrix_split_and_selection.sub_inductive_step e (option_equiv_preserves_lattice_matrix_property e v) boolean_component_weight hT⟩

theorem mordell_weil_lattice_step.unit_submodule_bound {U : ι → A.M.Sub Unit} (hU : ∀ j, U j ∈ A.step_family)
    (h : A.mordell_weil_lattice_step ι (matrix_step_filtration_foundations.singletons_iInf U) a c X y) :
    X ≠ ∞ ∧ X.toReal + y ≤ A.weighted_entropy_sum_submodule_elimination_and_entropy U a := by
  obtain ⟨n, v, T, lam, hT⟩ := h.unfold
  exact hT.unit_submodule_bound hU

omit [Fintype ι] in
private theorem matrix_equiv_mul_eq_submatrix {R μ : Type} [CommRing R] (t : Matrix μ κ R) (e : ι ≃ κ) :
    t * equivalence_permutation_matrix R e = t.submatrix id e := by
  classical
  ext i j
  simp [Matrix.mul_apply, equivalence_permutation_matrix]

private theorem val_invariant_under_reindexing (e : ι ≃ κ) (S : A.M.Sub ι) : finite_strict_complete_distance.is_pow_of_succ (equiv_index e S) = finite_strict_complete_distance.is_pow_of_succ S := by
  refine le_antisymm (finite_strict_complete_distance.rank_map_leq _ _) ?_
  simpa only [submodule_reindex_membership.map_equiv_symm_inv rfl] using finite_strict_complete_distance.rank_map_leq (equivalence_permutation_matrix ℚ e.symm) (equiv_index e S)

theorem mordell_weil_lattice_step.equiv_index (h : A.mordell_weil_lattice_step ι S a c X y) (e : ι ≃ κ) :
    A.mordell_weil_lattice_step κ (equiv_index e S) (fun k => a (e.symm k)) (fun k => c (e.symm k)) X y := by
  cases h with
  | nil => haveI := e.symm.isEmpty; exact mordell_weil_lattice_step.nil κ _ _ _
  | step p v S a c X y boolean_component_weight hX =>
    have h₁ : g_S_bound (option_elim_matrix (p.trans e) v) (equiv_index e S) = g_S_bound (option_elim_matrix p v) S := by
      simp only [g_S_bound, equiv_index, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp]
      congr 1
      rw [matrix_equiv_mul_eq_submatrix]
      ext j k
      simp [matrix_map_int_to_ring, option_elim_matrix]
    have h₂ : A.total_log_prime_weighted_measure (option_elim_matrix (p.trans e) v) (equiv_index e S) = A.total_log_prime_weighted_measure (option_elim_matrix p v) S := by
      simp only [total_log_prime_weighted_measure]
      congr 1
      funext ℓ
      rw [← A.measure_submatrix_equiv_invariant ℓ e (Equiv.refl _) (option_elim_matrix p v) S]
      rfl
    have := mordell_weil_lattice_step.step (p.trans e) v (equiv_index e S) (fun k => a (e.symm k)) (fun k => c (e.symm k)) X y
      (by simpa using boolean_component_weight) (by rw [h₁]; simpa using hX)
    rw [h₁, h₂, val_invariant_under_reindexing] at this
    simpa using this

theorem mordell_weil_lattice_step.shift (h : A.mordell_weil_lattice_step ι S a c X y) (α : ℝ) :
    A.mordell_weil_lattice_step ι S (fun j => a j + α) c X (y + α * finite_strict_complete_distance.is_pow_of_succ S) := by
  induction h with
  | nil ι S a c =>
    rw [submodule_reindex_membership.sub_eq_of_isEmpty S ⊥, finite_strict_complete_distance.rank_bot_zero, mul_zero, add_zero]
    exact mordell_weil_lattice_step.nil ι _ _ _
  | step e v S a c X y boolean_component_weight _ ih =>
    convert mordell_weil_lattice_step.step e v S (fun j => a j + α) c X _ (fun j hj => by linarith [boolean_component_weight j hj]) ih
      using 1
    ring

private theorem log_one_plus_h_le_T (m n : ℕ) :
    Real.log (1 + (m + n : ℕ)) ≤ Real.log (1 + m) + Real.log (1 + n) := by
  rw [← Real.log_mul (by positivity) (by positivity)]
  exact Real.log_le_log (by positivity)
    (by push_cast; nlinarith [m.cast_nonneg (α := ℝ), n.cast_nonneg (α := ℝ)])

theorem mordell_weil_lattice_step.fiber_card (h : A.mordell_weil_lattice_step ι S a c X y) (c' : ι → ℕ) :
    ∃ y', y - ∑ j, Real.log (1 + c' j) ≤ y' ∧ A.mordell_weil_lattice_step ι S a (fun j => c j + c' j) X y' := by
  induction h with
  | nil ι S a c => exact ⟨0, by simp, mordell_weil_lattice_step.nil ι _ _ _⟩
  | step e v S a c X y boolean_component_weight _ ih =>
    obtain ⟨y', hy', hC⟩ := ih fun j => c' (e (some j))
    refine ⟨_, ?_, mordell_weil_lattice_step.step e v S a (fun j => c j + c' j) X y' boolean_component_weight ?_⟩
    · have := log_one_plus_h_le_T (c (e none)) (c' (e none))
      rw [diophantine_sieve_existence.sum_split_none_some e]
      linarith
    · convert hC using 2
      dsimp only
      ring

end matroid_structure_entropy_decomposition_determinant_3
end entropy_decomposition_determinant
