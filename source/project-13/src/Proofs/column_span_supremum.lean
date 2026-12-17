module

public import Proofs.empty_module_2
public import Proofs.empty_module_14
public import Proofs.submodule_pow_relations

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
namespace filtration_discrepancy_bounds
universe u
open matroid_structure_entropy_decomposition_determinant_2 matroid_structure_entropy_decomposition_determinant_2.Sub

section PP
variable {R : Type} [CommRing R] {M : matroid_structure_entropy_decomposition_determinant_2.{u} R} {ρ κ κ' : Type} [Fintype ρ] [Fintype κ] [Fintype κ']

theorem column_span_le_sup (v : Matrix ρ κ R) (U : κ → M.Sub Unit) (i : κ) :
    (U i).Sub_scaled (fun j => v j i) ≤ matrix_image v U :=
  Finset.le_sup (f := fun i => (U i).Sub_scaled fun j => v j i) (Finset.mem_univ i)

theorem sup_column_spans_le {v : Matrix ρ κ R} {U : κ → M.Sub Unit} {B : M.Sub ρ}
    (h : ∀ i, (U i).Sub_scaled (fun j => v j i) ≤ B) : matrix_image v U ≤ B := Finset.sup_le fun i _ => h i

theorem matrix_span_monotone (v : Matrix ρ κ R) {U V : κ → M.Sub Unit} (h : ∀ i, U i ≤ V i) : matrix_image v U ≤ matrix_image v V :=
  sup_column_spans_le fun i => (valuation_mono_sub _ (h i)).trans (column_span_le_sup v V i)

theorem from_cols_decomp (v : Matrix ρ κ R) (v' : Matrix ρ κ' R) (U : κ ⊕ κ' → M.Sub Unit) :
    matrix_image (Matrix.fromCols v v') U = matrix_image v (fun i => U (.inl i)) ⊔ matrix_image v' fun i => U (.inr i) := by
  refine le_antisymm (sup_column_spans_le ?_) (sup_le (sup_column_spans_le fun i => ?_) (sup_column_spans_le fun i => ?_))
  · rintro (i | i)
    · exact (column_span_le_sup v (fun i => U (.inl i)) i).trans le_sup_left
    · exact (column_span_le_sup v' (fun i => U (.inr i)) i).trans le_sup_right
  · exact column_span_le_sup (Matrix.fromCols v v') U (.inl i)
  · exact column_span_le_sup (Matrix.fromCols v v') U (.inr i)

theorem valuation_le_pow_mixed_sub_approximation_convergence (v : ρ → R) (U : M.Sub Unit) : U.Sub_scaled v ≤ U.pow ρ := by
  have h := sub_pow_map_le (Matrix.of fun i (_ : Unit) => v i) U
  rwa [sub_pow_unit_eq_id] at h

theorem identity_matrix_column_span_mem [DecidableEq ρ] {U : ρ → M.Sub Unit} {x : ρ → M.W} :
    x ∈ (matrix_image (1 : Matrix ρ ρ R) U).1 ↔ ∀ j, (fun _ : Unit => x j) ∈ (U j).1 := by
  constructor
  · intro hx j
    have h : matrix_image (1 : Matrix ρ ρ R) U ≤ (U j).reindex_T (indicator_matrix_entropy_decomposition_determinant_2 R fun _ => j) := sup_column_spans_le fun i y hy => by
      obtain ⟨w, hw, rfl⟩ := mem_vector_image_iff.1 hy
      rw [sub_comap_pi_mem_iff]
      by_cases e : j = i
      · subst e
        simpa only [Matrix.one_apply_eq, one_smul] using hw
      · simp only [Matrix.one_apply_ne e, zero_smul]
        exact (U j).1.zero_mem
    exact sub_comap_pi_mem_iff.1 (h hx)
  · intro h
    have e : x = ∑ i, fun j => (1 : Matrix ρ ρ R) j i • x i := by
      funext j
      simp [Matrix.one_apply]
    rw [e]
    exact Submodule.sum_mem _ fun i _ => column_span_le_sup 1 U i (mem_vector_image_iff.2 ⟨x i, h i, rfl⟩)

theorem identity_column_span_inf_pow [DecidableEq ρ] (U : ρ → M.Sub Unit) (V : M.Sub Unit) :
    matrix_image (1 : Matrix ρ ρ R) U ⊓ V.pow ρ = matrix_image 1 fun j => V ⊓ U j :=
  sub_ext_iff_mem fun x => by
    simp only [mem_submodule_inf_iff, identity_matrix_column_span_mem, mem_sub_pow]
    exact ⟨fun h j => ⟨h.2 j, h.1 j⟩, fun h => ⟨fun j => (h j).2, fun j => (h j).1⟩⟩

omit [Fintype ρ] in
theorem integer_matrix_condition_implies [DecidableEq ρ] {v : Matrix ρ κ ℤ} (h : has_standard_column_property v) : surjective_pair_condition v := by
  classical
  choose c hc using h
  refine ⟨Matrix.of fun i j => if i = c j then 1 else 0, fun j j' => ?_⟩
  simp [Matrix.mul_apply, hc]
end PP

section Rel
variable {R : Type} [CommRing R] (M : distance_structure_entropy_decomposition_determinant.{u} R) {ρ κ : Type} [Fintype ρ] [Fintype κ]

theorem rel_join_le_add (A A' B : M.tomatroid_structure_entropy_decomposition_determinant_2.Sub ρ) : M.rel (A ⊔ A') B ≤ M.rel A B + M.rel A' B :=
  le_self_add.trans (M.rel_modular_inequality_submodule_relation_properties_2 A A' B)

theorem rel_matrix_span_bound (v : Matrix ρ κ R) (U : κ → M.tomatroid_structure_entropy_decomposition_determinant_2.Sub Unit) (B : M.tomatroid_structure_entropy_decomposition_determinant_2.Sub ρ) :
    M.rel (matrix_image v U) B ≤ ∑ i, M.rel ((U i).Sub_scaled fun j => v j i) B := by
  classical
  unfold matrix_image
  induction (Finset.univ : Finset κ) using Finset.induction_on with
  | empty => simp [M.rel_eq_zero_of_le_modular_lattice_metric bot_le]
  | insert i s hi ih =>
    rw [Finset.sup_insert, Finset.sum_insert hi]
    exact (rel_join_le_add M _ _ _).trans (add_le_add le_rfl ih)

theorem rel_telescoping_monotone {A : ℕ → M.tomatroid_structure_entropy_decomposition_determinant_2.Sub ρ} (h : Monotone A) (n : ℕ) :
    ∑ k ∈ Finset.range n, M.rel (A (k + 1)) (A k) = M.rel (A n) (A 0) := by
  induction n with
  | zero => rw [Finset.sum_range_zero, M.rel_self_zero_submodule_relation_properties]
  | succ n ih =>
    have e : M.rel (A (n + 1)) (A 0) = M.rel (A (n + 1)) (A n) + M.rel (A n) (A 0) :=
      M.rel_add (h n.zero_le) (h n.le_succ)
    rw [Finset.sum_range_succ, ih, e, add_comm]
end Rel

section finite_strict_complete_distance
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} {ρ : Type} [Fintype ρ]

theorem eq_identity_column_span [DecidableEq ρ] (U : ρ → M.Sub Unit) : matrix_step_filtration_foundations.singletons_iInf U = matrix_image (1 : Matrix ρ ρ K) U := by
  have e : matrix_step_filtration_foundations.singletons_iInf U = ⨅ j, (U j).reindex_T (indicator_matrix_entropy_decomposition_determinant_2 K fun _ : Unit => j) := rfl
  rw [e]
  refine le_antisymm (fun x hx => identity_matrix_column_span_mem.2 fun j => ?_) (le_iInf fun j x hx => ?_)
  · exact sub_comap_pi_mem_iff.1 (iInf_le (fun j => (U j).reindex_T (indicator_matrix_entropy_decomposition_determinant_2 K fun _ : Unit => j)) j hx)
  · exact sub_comap_pi_mem_iff.2 (identity_matrix_column_span_mem.1 hx j)

theorem length_join_antitone {A B : M.Sub ρ} (h : A ≤ B) (C : M.Sub ρ) :
    finite_strict_complete_distance.log_cubed_bound (B ⊔ C) - finite_strict_complete_distance.log_cubed_bound B ≤ finite_strict_complete_distance.log_cubed_bound (A ⊔ C) - finite_strict_complete_distance.log_cubed_bound A := by
  have h₁ := valued_lattice.rel_antimono_right C h
  rwa [valued_lattice.rel_eq_val_join_sub_val_modular_lattice_metric_2, valued_lattice.rel_eq_val_join_sub_val_modular_lattice_metric_2, sup_comm C, sup_comm C] at h₁

theorem length_join_vector_bound (v : ρ → K) {U U' : M.Sub Unit} (h : U ≤ U') {B : M.Sub ρ} (hB : U.Sub_scaled v ≤ B) :
    finite_strict_complete_distance.log_cubed_bound (B ⊔ U'.Sub_scaled v) - finite_strict_complete_distance.log_cubed_bound B ≤ finite_strict_complete_distance.log_cubed_bound U' - finite_strict_complete_distance.log_cubed_bound U := by
  refine (length_join_antitone hB _).trans ?_
  rw [sup_eq_right.2 (valuation_mono_sub v h), ← finite_strict_complete_distance.rel_toReal_eq_rank_sub (valuation_mono_sub v h), ← finite_strict_complete_distance.rel_toReal_eq_rank_sub h]
  exact ENNReal.toReal_mono (finite_strict_complete_distance.rank_relation_finite _ _) (M.todistance_structure_entropy_decomposition_determinant.rel_le_of_monotone_val_preserving _ _ _)

theorem identity_column_span_length_sum [DecidableEq ρ] (U : ρ → M.Sub Unit) :
    finite_strict_complete_distance.log_cubed_bound (M := M) (matrix_image (1 : Matrix ρ ρ K) U) = ∑ j, finite_strict_complete_distance.log_cubed_bound (U j) := by
  unfold matrix_image
  induction (Finset.univ : Finset ρ) using Finset.induction_on with
  | empty => simp [finite_strict_complete_distance.val_bot_eq_zero_matroid_filtration_valuation]
  | insert i s hi ih =>
    have hcol : finite_strict_complete_distance.log_cubed_bound (M := M) ((U i).Sub_scaled fun j => (1 : Matrix ρ ρ K) j i) = finite_strict_complete_distance.log_cubed_bound (U i) := by
      have hs : indicator_matrix_entropy_decomposition_determinant_2 K (fun _ : Unit => i) * Matrix.of (fun j (_ : Unit) => (1 : Matrix ρ ρ K) j i) = 1 := by
        ext
        simp [indicator_matrix_mul_submatrix_entropy_decomposition_determinant_2]
      have := finite_strict_complete_distance.entropy_map_add_comap (Matrix.of fun j (_ : Unit) => (1 : Matrix ρ ρ K) j i) (U i)
      rw [sub_comap_bot_eq_bot hs, inf_bot_eq, finite_strict_complete_distance.val_bot_eq_zero_matroid_filtration_valuation, add_zero] at this
      exact this.symm
    have existence_of_differentiable_determinant_function : (s.sup fun k => (U k).Sub_scaled fun j => (1 : Matrix ρ ρ K) j k) ≤
        (⊥ : M.Sub Unit).reindex_T (indicator_matrix_entropy_decomposition_determinant_2 K fun _ => i) := Finset.sup_le fun k hk y hy => by
      obtain ⟨w, -, rfl⟩ := mem_vector_image_iff.1 hy
      have e : i ≠ k := fun e => hi (e ▸ hk)
      refine sub_comap_pi_mem_iff.2 (Sub.mem_submodule_bot_iff.2 ?_)
      funext
      simp [Matrix.one_apply_ne e]
    have hinf : ((U i).Sub_scaled fun j => (1 : Matrix ρ ρ K) j i) ⊓
        (s.sup fun k => (U k).Sub_scaled fun j => (1 : Matrix ρ ρ K) j k) = ⊥ := bot_unique fun y hy => by
      obtain ⟨w, -, rfl⟩ := mem_vector_image_iff.1 hy.1
      have h₀ := congrFun (Sub.mem_submodule_bot_iff.1 (sub_comap_pi_mem_iff.1 (existence_of_differentiable_determinant_function hy.2))) ()
      simp only [Matrix.one_apply_eq, one_smul, Pi.zero_apply] at h₀
      refine Sub.mem_submodule_bot_iff.2 ?_
      funext
      simp [h₀]
    have infimum_related_value := finite_strict_complete_distance.modular_law (M := M) ((U i).Sub_scaled fun j => (1 : Matrix ρ ρ K) j i)
      (s.sup fun k => (U k).Sub_scaled fun j => (1 : Matrix ρ ρ K) j k)
    rw [hinf, finite_strict_complete_distance.val_bot_eq_zero_matroid_filtration_valuation, add_zero, hcol, ih] at infimum_related_value
    rw [Finset.sup_insert, Finset.sum_insert hi, infimum_related_value]
end finite_strict_complete_distance

end filtration_discrepancy_bounds
end entropy_decomposition_determinant
