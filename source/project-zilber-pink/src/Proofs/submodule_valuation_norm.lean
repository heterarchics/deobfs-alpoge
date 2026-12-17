module

public import Proofs.indexed_extension_data
public import Proofs.bounded_lattice_norm_limit
public import Proofs.empty_module_7

@[expose] public section

open Finset
open scoped NNReal ENNReal
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.mixed_sub_approximation_convergence
open matroid_structure_entropy_decomposition_determinant_4 matroid_structure_entropy_decomposition_determinant_4.Sub

section growth_from_cols
variable {M : matroid_structure_entropy_decomposition_determinant_4.{0} ℚ} {ι κ σ : Type} [Fintype ι] [Fintype κ] [Fintype σ]

theorem image_monotone_subset (v : σ → ℚ) {U U' : M.Sub Unit} (h : U ≤ U') : vec_single_of_vanishing v U ≤ vec_single_of_vanishing v U' :=
  sub_map_mono _ h

theorem valuation_preserves_sup (v : σ → ℚ) (U U' : M.Sub Unit) : vec_single_of_vanishing v (U ⊔ U') = vec_single_of_vanishing v U ⊔ vec_single_of_vanishing v U' :=
  Sub.l_modular_identity _ _ _

theorem sub_vector_le_pow (v : σ → ℚ) (U : M.Sub Unit) : vec_single_of_vanishing v U ≤ pow σ U := by
  have h := pow_map_le_pow_interval_module_maps (M := M) (Matrix.of fun (i : σ) (_ : Unit) => v i) U
  rw [sub_pow_unit_eq_id] at h
  exact h

theorem valuation_of_zero_is_bot (U : M.Sub Unit) : vec_single_of_vanishing (fun _ : σ => (0 : ℚ)) U = ⊥ :=
  le_bot_iff.1 <| map_le_comap_iff.2 <| le_top.trans (sub_comap_zero_eq_top (ι := Unit) (⊥ : M.Sub σ)).ge

theorem sub_pow_mono {U U' : M.Sub Unit} (h : U ≤ U') : pow σ U ≤ pow σ U' :=
  fun _ hx => Sub.mem_sub_pow.2 fun i => h (Sub.mem_sub_pow.1 hx i)

theorem column_valuation_bounded_by_matrix_norm (q : Matrix σ ι ℚ) (U : ι → M.Sub Unit) (i : ι) :
    vec_single_of_vanishing (fun m => q m i) (U i) ≤ growth_from_cols q U :=
  le_sup (f := fun i => vec_single_of_vanishing (fun m => q m i) (U i)) (mem_univ i)

theorem matrix_norm_monotone_mixed_sub_approximation_convergence (q : Matrix σ ι ℚ) {U U' : ι → M.Sub Unit} (h : ∀ i, U i ≤ U' i) :
    growth_from_cols q U ≤ growth_from_cols q U' :=
  sup_mono_fun fun i _ => image_monotone_subset _ (h i)

theorem matrix_norm_bounded_by_pow (q : Matrix σ ι ℚ) {U : ι → M.Sub Unit} {A : M.Sub Unit} (h : ∀ i, U i ≤ A) :
    growth_from_cols q U ≤ pow σ A :=
  Finset.sup_le fun i _ => (sub_vector_le_pow _ _).trans (sub_pow_mono (h i))

theorem valuation_join_bound (v : σ → ℚ) (U K : M.Sub Unit) : vec_single_of_vanishing v (U ⊔ K) ≤ vec_single_of_vanishing v U ⊔ pow σ K :=
  (valuation_preserves_sup v U K).le.trans (sup_le_sup_left (sub_vector_le_pow v K) _)

theorem matrix_norm_join_congruence {q q' : Matrix σ ι ℚ} {U U' : ι → M.Sub Unit} {T : M.Sub σ}
    (h : ∀ i, vec_single_of_vanishing (fun m => q m i) (U i) ⊔ T = vec_single_of_vanishing (fun m => q' m i) (U' i) ⊔ T) :
    growth_from_cols q U ⊔ T = growth_from_cols q' U' ⊔ T := by
  refine le_antisymm ?_ ?_ <;> refine sup_le (Finset.sup_le fun i _ => ?_) le_sup_right
  · exact le_sup_left.trans ((h i).le.trans (sup_le_sup_right (column_valuation_bounded_by_matrix_norm _ _ i) _))
  · exact le_sup_left.trans ((h i).ge.trans (sup_le_sup_right (column_valuation_bounded_by_matrix_norm _ _ i) _))

theorem span_fromCols_sup (q : Matrix σ ι ℚ) (q' : Matrix σ κ ℚ) (U : ι → M.Sub Unit)
    (U' : κ → M.Sub Unit) :
    growth_from_cols (Matrix.fromCols q q') (Sum.elim U U') = growth_from_cols q U ⊔ growth_from_cols q' U' := by
  rw [growth_from_cols, ← univ_disjSum_univ, sup_disjSum]
  rfl

variable [DecidableEq σ]

theorem identity_matrix_pow_eq (K : M.Sub Unit) : row_at_label (1 : Matrix σ σ ℚ) (fun _ => K) = pow σ K := by
  refine sub_ext_submodule_lattice_operations fun x => ?_
  rw [row_at_label, submodule_inf_mem_iff_submodule_lattice_operations_4, Sub.mem_sub_pow]
  refine forall_congr' fun k => ?_
  simp only [mem_univ, true_implies]
  have e := matrix_selection_composition (W := M.W) (fun _ : Unit => k) (Matrix.of fun _ m => (1 : Matrix σ σ ℚ) k m)
    (fun _ => Matrix.one_apply_eq k) (fun _ i hi => Matrix.one_apply_ne hi.symm) x
  exact mem_preimage_iff_x.trans (e ▸ Iff.rfl)

theorem identity_span_eq (U : M.Sub Unit) : growth_from_cols (1 : Matrix σ σ ℚ) (fun _ => U) = pow σ U := by
  refine le_antisymm (matrix_norm_bounded_by_pow _ fun _ => le_rfl) ?_
  rw [← identity_matrix_pow_eq, row_at_label]
  refine inf_preimage_le_of_partition (A := fun _ => U) (B := growth_from_cols (1 : Matrix σ σ ℚ) fun _ => U)
    (fun j => Matrix.of fun _ m => (1 : Matrix σ σ ℚ) j m)
    (fun j => Matrix.of fun m _ => (1 : Matrix σ σ ℚ) m j) ?_
    fun j => column_valuation_bounded_by_matrix_norm (1 : Matrix σ σ ℚ) (fun _ => U) j
  refine Matrix.ext fun a b => ?_
  simp [Matrix.sum_apply, Matrix.mul_apply, Matrix.one_apply]

theorem pow_sup_distrib_submodule_lattice_operations (U K : M.Sub Unit) : pow σ (U ⊔ K) = pow σ U ⊔ pow σ K := by
  refine le_antisymm ?_ (sup_le (sub_pow_mono le_sup_left) (sub_pow_mono le_sup_right))
  rw [← identity_span_eq, ← identity_span_eq (U := U)]
  exact Finset.sup_le fun i _ => (valuation_join_bound (fun m => (1 : Matrix σ σ ℚ) m i) U K).trans
    (sup_le_sup_right (column_valuation_bounded_by_matrix_norm (1 : Matrix σ σ ℚ) (fun _ => U) i) _)
end growth_from_cols

section rel
variable (M : distance_structure_entropy_decomposition_determinant.{0} ℚ) {ι σ : Type} [Fintype ι] [Fintype σ]

theorem rel_subadditive (A B C : M.tomatroid_structure_entropy_decomposition_determinant_4.Sub σ) : M.rel (A ⊔ B) C ≤ M.rel A C + M.rel B C :=
  (M.rel_triangle_ineq _ (C ⊔ B) _).trans (add_le_add (M.rel_join_contract A C B) (M.rel_sup_left_eq B C).le)

theorem rel_finset_sup_le_sum_mixed_sub_approximation_convergence_3 {J : Type} (s : Finset J) (A : J → M.tomatroid_structure_entropy_decomposition_determinant_4.Sub σ) (C : M.tomatroid_structure_entropy_decomposition_determinant_4.Sub σ) :
    M.rel (s.sup A) C ≤ ∑ j ∈ s, M.rel (A j) C := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [M.rel_zero_of_le bot_le]
  | insert j s hj ih =>
    rw [sup_insert, sum_insert hj]
    exact (rel_subadditive M _ _ _).trans (add_le_add le_rfl ih)

theorem rel_matrix_weighted_sum_bound (q : Matrix σ ι ℚ) (U X : ι → M.tomatroid_structure_entropy_decomposition_determinant_4.Sub Unit) {T : M.tomatroid_structure_entropy_decomposition_determinant_4.Sub σ}
    (h : ∀ i, vec_single_of_vanishing (fun m => q m i) (X i) ≤ T) : M.rel (growth_from_cols q U) T ≤ ∑ i, M.rel (U i) (X i) :=
  (rel_finset_sup_le_sum_mixed_sub_approximation_convergence_3 M _ _ _).trans <| sum_le_sum fun i _ =>
    (M.rel_antitone_right_submodule_relation_properties _ (h i)).trans (M.rel_monotone_map_le _ _ _)
end rel

section weight_formula_mid_range
variable {M : strict_complete_distance.{0} ℚ} {A B : M.tomatroid_structure_entropy_decomposition_determinant_4.Sub Unit} (W : algebraic_cocycle_data M A B)
  {ι σ : Type} [Fintype ι] [Fintype σ]

omit [Fintype ι] in
theorem read_sup_pow_eq_sup_read (hBA : B ≤ A) (q : Matrix σ ι ℚ) {U : ι → M.tomatroid_structure_entropy_decomposition_determinant_4.Sub Unit} (hB : ∀ i, B ≤ U i)
    (hA : ∀ i, U i ≤ A) (s : Finset ι) :
    W.read σ ((s.sup fun i => vec_single_of_vanishing (fun m => q m i) (U i)) ⊔ pow σ B) =
      s.sup fun i => vec_single_of_vanishing (fun m => q m i) (W.read Unit (U i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [W.read_pow_eq_bot]
  | insert j s hj ih =>
    rw [sup_insert, sup_insert, sup_sup_distrib_right, W.h_pow_squeeze _ _ _ le_sup_right
      (sup_le ((sub_vector_le_pow _ _).trans (sub_pow_mono (hA j))) (sub_pow_mono hBA)) le_sup_right
      (sup_le (Finset.sup_le fun i _ => (sub_vector_le_pow _ _).trans (sub_pow_mono (hA i))) (sub_pow_mono hBA)),
      ih]
    congr 1
    exact W.pow_le_bound_2 _ (U j) (by rw [sub_pow_unit_eq_id]; exact hB j) (by rw [sub_pow_unit_eq_id]; exact hA j)

theorem integer_matrix_read_rel_to_real (hBA : B ≤ A) (v : Matrix σ ι ℤ) {U : ι → M.tomatroid_structure_entropy_decomposition_determinant_4.Sub Unit}
    (hB : ∀ i, B ≤ U i)
    (hA : ∀ i, U i ≤ A) : finite_strict_complete_distance.theta_log_map (weighted_sup_of_submodules v fun i => W.read Unit (U i)) =
      (M.rel (growth_from_cols (v.map (↑)) U ⊔ pow σ B) (pow σ B)).toReal := by
  rw [← W.read_rel_eq_M_rel σ _ _ le_sup_right (sup_le (matrix_norm_bounded_by_pow _ hA) (sub_pow_mono hBA)) le_rfl
      (sub_pow_mono hBA),
    W.read_pow_eq_bot, growth_from_cols, read_sup_pow_eq_sup_read W hBA _ hB hA univ, finite_strict_complete_distance.theta_log_map, weighted_sup_of_submodules, sup_univ_eq_iSup]
  rfl
end weight_formula_mid_range

section def_witt_product_neg_z
variable {C R : Type} [Preorder C] [Preorder R] {r r' : matrix_norm_structure_indexed_norm_entropy_fiber C R} {ρ : relation_data_indexed_norm_entropy_fiber r}
  {ρ' : relation_data_indexed_norm_entropy_fiber r'} {ι σ : Type} [Fintype ι] [Fintype σ]

theorem low_of_unit_eq_K (ρ : relation_data_indexed_norm_entropy_fiber r) (k : R) : ρ.low (fun _ : Unit => k) = ρ.K k := by
  simp [relation_data_indexed_norm_entropy_fiber.low]

theorem const_pow_x (k : R) :
    relation_data_indexed_norm_entropy_fiber.relation_structure ρ ρ' (fun _ : Unit => k) σ (pow σ (ρ.K k)) (pow σ (ρ'.K k)) := by
  have h := relation_data_indexed_norm_entropy_fiber.relation_structure.basic (ρ := ρ) (ρ' := ρ') (b₀ := fun _ : Unit => k) (ν := Empty) (μ := σ)
    (Empty.elim : Empty → C) (Empty.elim : Empty → R) 0 0 0
  rwa [sub_eq_of_isEmpty (_ ⊓ _) ⊥, sub_eq_of_isEmpty (_ ⊓ _) ⊥, Sub.sub_map_bot_submodule_lattice_operations_3, Sub.sub_map_bot_submodule_lattice_operations_3, bot_sup_eq,
    bot_sup_eq, low_of_unit_eq_K, low_of_unit_eq_K] at h

theorem matrix_weighted_sup {k : R} (q : Matrix σ ι ℚ) {U : ι → ρ.Sub Unit} {U' : ι → ρ'.Sub Unit}
    (h : ∀ i, relation_data_indexed_norm_entropy_fiber.relation_structure ρ ρ' (fun _ : Unit => k) Unit (U i) (U' i)) :
    relation_data_indexed_norm_entropy_fiber.relation_structure ρ ρ' (fun _ : Unit => k) σ (growth_from_cols q U ⊔ pow σ (ρ.K k))
      (growth_from_cols q U' ⊔ pow σ (ρ'.K k)) := by
  classical
  rw [growth_from_cols, growth_from_cols]
  generalize (univ : Finset ι) = s
  induction s using Finset.induction_on with
  | empty => simpa using const_pow_x k
  | insert j s hj ih =>
    rw [sup_insert, sup_insert, sup_sup_distrib_right (vec_single_of_vanishing _ (U j)),
      sup_sup_distrib_right (vec_single_of_vanishing _ (U' j))]
    have hj := (h j).map (Matrix.of fun m (_ : Unit) => q m j)
    rw [low_of_unit_eq_K, low_of_unit_eq_K] at hj
    exact hj.sup ih
end def_witt_product_neg_z

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.mixed_sub_approximation_convergence
