module

public import Proofs.empty_module_2
public import Proofs.empty_module_17
public import Proofs.pow_submodule_relation

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
namespace filtration_discrepancy_bounds
universe u
open matroid_structure_entropy_decomposition_determinant_4 matroid_structure_entropy_decomposition_determinant_4.Sub

section PP
variable {R : Type} [CommRing R] {M : matroid_structure_entropy_decomposition_determinant_4.{u} R} {ρ κ κ' : Type} [Fintype ρ] [Fintype κ] [Fintype κ']

theorem column_bound_single (v : Matrix ρ κ R) (U : κ → M.Sub Unit) (i : κ) :
    (U i).vec_single_of_vanishing (fun j => v j i) ≤ matrix_image v U := by
  exact Finset.le_sup (f := fun i => (U i).vec_single_of_vanishing fun j => v j i) (Finset.mem_univ i)
theorem span_t_le_R_one {v : Matrix ρ κ R} {U : κ → M.Sub Unit} {B : M.Sub ρ}
    (h : ∀ i, (U i).vec_single_of_vanishing (fun j => v j i) ≤ B) : matrix_image v U ≤ B := by
  exact Finset.sup_le fun i _ => h i
theorem monotone_matrix_sub (v : Matrix ρ κ R) {U V : κ → M.Sub Unit} (h : ∀ i, U i ≤ V i) :
    matrix_image v U ≤ matrix_image v V := by
  exact span_t_le_R_one fun i => (image_monotone_subset _ (h i)).trans (column_bound_single v V i)
theorem from_cols_span_eq_sup (v : Matrix ρ κ R) (v' : Matrix ρ κ' R) (U : κ ⊕ κ' → M.Sub Unit) :
    matrix_image (Matrix.fromCols v v') U = matrix_image v (fun i => U (.inl i)) ⊔ matrix_image v' fun i => U (.inr i) := by
  refine le_antisymm (span_t_le_R_one ?_)
    (sup_le (span_t_le_R_one fun i => column_bound_single (Matrix.fromCols v v') U (.inl i))
      (span_t_le_R_one fun i => column_bound_single (Matrix.fromCols v v') U (.inr i)))
  rintro (i | i)
  · simp only [Matrix.fromCols_apply_inl]
    exact le_sup_of_le_left (column_bound_single v (fun i => U (.inl i)) i)
  · simp only [Matrix.fromCols_apply_inr]
    exact le_sup_of_le_right (column_bound_single v' (fun i => U (.inr i)) i)
theorem sub_vector_le_pow (v : ρ → R) (U : M.Sub Unit) : U.vec_single_of_vanishing v ≤ U.pow ρ := by
  intro x hx
  obtain ⟨w, hw, rfl⟩ := matroid_structure_entropy_decomposition_determinant_4.Sub.mem_smul_map_unit.1 hx
  exact matroid_structure_entropy_decomposition_determinant_4.Sub.mem_sub_pow.2 fun i => U.1.smul_mem (v i) hw
theorem mem_span_identity_matrix_iff [DecidableEq ρ] {U : ρ → M.Sub Unit} {x : ρ → M.W} :
    x ∈ (matrix_image (1 : Matrix ρ ρ R) U).1 ↔ ∀ j, (fun _ : Unit => x j) ∈ (U j).1 := by
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_as_map_composition]
  constructor
  · rintro ⟨y, hy, rfl⟩ j
    convert matroid_structure_entropy_decomposition_determinant_4.Sub.mem_sub_iSup.1 hy j using 1
    funext ⟨⟩
    show (∑ p : Unit × ρ, _) = _
    simp [Fintype.sum_prod_type, Matrix.one_apply]
  · intro h
    refine ⟨fun p => x p.2, matroid_structure_entropy_decomposition_determinant_4.Sub.mem_sub_iSup.2 fun j => h j, funext fun j => ?_⟩
    show (∑ p : Unit × ρ, _) = _
    simp [Fintype.sum_prod_type, Matrix.one_apply]
theorem span_identity_inf_pow_eq_inf [DecidableEq ρ] (U : ρ → M.Sub Unit) (V : M.Sub Unit) :
    matrix_image (1 : Matrix ρ ρ R) U ⊓ V.pow ρ = matrix_image 1 fun j => V ⊓ U j := by
  apply Subtype.ext
  ext x
  simp only [matroid_structure_entropy_decomposition_determinant_4.Sub.submodule_inf_carrier, Submodule.mem_inf, mem_span_identity_matrix_iff, matroid_structure_entropy_decomposition_determinant_4.Sub.mem_sub_pow]
  exact ⟨fun h j => ⟨h.2 j, h.1 j⟩, fun h => ⟨fun j => (h j).2, fun j => (h j).1⟩⟩
omit [Fintype ρ] in
theorem integer_matrix_condition_implication [DecidableEq ρ] {v : Matrix ρ κ ℤ} (h : has_standard_column_property v) : surjective_pair_condition v := by
  classical
  choose f hf using h
  refine ⟨Matrix.of fun i j => if i = f j then 1 else 0, fun j j' => ?_⟩
  simp [Matrix.mul_apply, hf] <;> split_ifs <;> rfl
end PP

section Rel
variable {R : Type} [CommRing R] (M : distance_structure_entropy_decomposition_determinant.{u} R) {ρ κ : Type} [Fintype ρ] [Fintype κ]

theorem rel_subadditive (A A' B : M.tomatroid_structure_entropy_decomposition_determinant_4.Sub ρ) : M.rel (A ⊔ A') B ≤ M.rel A B + M.rel A' B := by
  calc M.rel (A ⊔ A') B ≤ M.rel (A ⊔ A') (B ⊔ A') + M.rel (B ⊔ A') B := M.rel_triangle_ineq _ _ _
    _ ≤ M.rel A B + M.rel A' B :=
      add_le_add (M.rel_join_contract A B A') (by simpa [sup_comm] using M.rel_join_contract A' B B)
theorem rel_matrix_sub_bound (v : Matrix ρ κ R) (U : κ → M.tomatroid_structure_entropy_decomposition_determinant_4.Sub Unit) (B : M.tomatroid_structure_entropy_decomposition_determinant_4.Sub ρ) :
    M.rel (matrix_image v U) B ≤ ∑ i, M.rel ((U i).vec_single_of_vanishing fun j => v j i) B := by
  classical
  suffices H : ∀ s : Finset κ, M.rel (s.sup fun i => (U i).vec_single_of_vanishing fun j => v j i) B ≤
      ∑ i ∈ s, M.rel ((U i).vec_single_of_vanishing fun j => v j i) B from H Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using (M.rel_zero_of_le (bot_le : ⊥ ≤ B)).le
  | @insert a s ha ih =>
    rw [Finset.sup_insert, Finset.sum_insert ha]
    exact (rel_subadditive M _ _ B).trans (add_le_add le_rfl ih)
theorem telescoping_rel_monotone {A : ℕ → M.tomatroid_structure_entropy_decomposition_determinant_4.Sub ρ} (h : Monotone A) (n : ℕ) :
    ∑ k ∈ Finset.range n, M.rel (A (k + 1)) (A k) = M.rel (A n) (A 0) := by
  induction n with
  | zero => rw [Finset.sum_range_zero, M.rel_zero_of_le le_rfl]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, M.rel_add (h (Nat.zero_le n)) (h (Nat.le_succ n)), add_comm]
end Rel

section finite_strict_complete_distance
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} {ρ : Type} [Fintype ρ]

theorem eq_span_identity [DecidableEq ρ] (U : ρ → M.Sub Unit) :
    matrix_step_filtration_foundations.singletons_iInf U = matrix_image (1 : Matrix ρ ρ K) U := by
  refine le_antisymm (fun x hx => mem_span_identity_matrix_iff.2 fun j => ?_) (le_iInf fun j x hx => ?_)
  · have hj := matroid_structure_entropy_decomposition_determinant_4.Sub.mem_preimage_iff_x.1 ((iInf_le _ j : matrix_step_filtration_foundations.singletons_iInf U ≤ _) hx)
    convert hj using 1
    funext ⟨⟩
    show _ = ∑ i : ρ, _
    simp
  · refine matroid_structure_entropy_decomposition_determinant_4.Sub.mem_preimage_iff_x.2 ?_
    convert (mem_span_identity_matrix_iff.1 hx) j using 1
    funext ⟨⟩
    show (∑ i : ρ, _) = _
    simp
theorem rank_increment_antitone {A B : M.Sub ρ} (h : A ≤ B) (C : M.Sub ρ) :
    finite_strict_complete_distance.theta_log_map (B ⊔ C) - finite_strict_complete_distance.theta_log_map B ≤ finite_strict_complete_distance.theta_log_map (A ⊔ C) - finite_strict_complete_distance.theta_log_map A := by
  have h1 := finite_strict_complete_distance.rank_modular_law_matroid_filtration_valuation B C
  have h2 := finite_strict_complete_distance.rank_modular_law_matroid_filtration_valuation A C
  have h3 := finite_strict_complete_distance.val_strictMono_x.monotone (inf_le_inf_right C h)
  linarith
theorem rank_increment_bound_by_span (v : ρ → K) {U U' : M.Sub Unit} (h : U ≤ U')
    {B : M.Sub ρ} (hB : U.vec_single_of_vanishing v ≤ B) :
    finite_strict_complete_distance.theta_log_map (B ⊔ U'.vec_single_of_vanishing v) - finite_strict_complete_distance.theta_log_map B ≤ finite_strict_complete_distance.theta_log_map U' - finite_strict_complete_distance.theta_log_map U := by
  have h1 := rank_increment_antitone hB (U'.vec_single_of_vanishing v)
  rw [sup_eq_right.2 (image_monotone_subset v h)] at h1
  have h2 : finite_strict_complete_distance.theta_log_map U = finite_strict_complete_distance.theta_log_map (U.vec_single_of_vanishing v) +
      finite_strict_complete_distance.theta_log_map (U ⊓ matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (Matrix.of fun i (_ : Unit) => v i) ⊥) := finite_strict_complete_distance.rank_map_decomposition _ U
  have h3 : finite_strict_complete_distance.theta_log_map U' = finite_strict_complete_distance.theta_log_map (U'.vec_single_of_vanishing v) +
      finite_strict_complete_distance.theta_log_map (U' ⊓ matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (Matrix.of fun i (_ : Unit) => v i) ⊥) := finite_strict_complete_distance.rank_map_decomposition _ U'
  have h4 := finite_strict_complete_distance.val_strictMono_x.monotone
    (inf_le_inf_right (matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (Matrix.of fun i (_ : Unit) => v i) (⊥ : M.Sub ρ)) h)
  linarith
theorem rank_span_identity_eq_sum [DecidableEq ρ] (U : ρ → M.Sub Unit) :
    finite_strict_complete_distance.theta_log_map (M := M) (matrix_image (1 : Matrix ρ ρ K) U) = ∑ j, finite_strict_complete_distance.theta_log_map (U j) := by
  have e : matrix_image (1 : Matrix ρ ρ K) U =
      (matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x U).map (fun j (p : Unit × ρ) => (1 : Matrix ρ ρ K) j p.2) :=
    matroid_structure_entropy_decomposition_determinant_4.Sub.sub_as_map_composition 1 U
  have hp : (matrix_image (1 : Matrix ρ ρ K) U).map
      (Matrix.of fun (p : Unit × ρ) j => (1 : Matrix ρ ρ K) p.2 j) = matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x U := by
    rw [e]
    refine (matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp _ _ _).trans ?_
    convert matroid_structure_entropy_decomposition_determinant_4.Sub.map_one_eq_self (matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x U) using 2
    ext ⟨⟨⟩, i⟩ ⟨⟨⟩, j⟩
    show (∑ k : ρ, _) = _
    simp [Matrix.one_apply]
  rw [← finite_strict_complete_distance.rank_of_pi_sub_eq_sum_rank U]
  refine le_antisymm ?_ ?_
  · rw [e]
    exact finite_strict_complete_distance.rank_map_leq _ _
  · rw [← hp]
    exact finite_strict_complete_distance.rank_map_leq _ _
end finite_strict_complete_distance

end filtration_discrepancy_bounds
end entropy_decomposition_determinant
