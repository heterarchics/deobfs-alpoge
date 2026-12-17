module

public import Proofs.indexed_extension_data
public import Proofs.lattice_hom_norm_duality
public import Proofs.empty_module_10

@[expose] public section

open Finset
open scoped NNReal ENNReal
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.mixed_sub_approximation_convergence
open matroid_structure_entropy_decomposition_determinant_2 matroid_structure_entropy_decomposition_determinant_2.Sub

section sup_map_matrix
variable {M : matroid_structure_entropy_decomposition_determinant_2.{0} ℚ} {ι κ σ : Type} [Fintype ι] [Fintype κ] [Fintype σ]

theorem valuation_mono_sub (v : σ → ℚ) {U U' : M.Sub Unit} (h : U ≤ U') : mod_index v U ≤ mod_index v U' := sub_map_mono _ h

theorem vector_image_sup (v : σ → ℚ) (U U' : M.Sub Unit) : mod_index v (U ⊔ U') = mod_index v U ⊔ mod_index v U' := Sub.map_sup_2 _ _ _

theorem valuation_le_pow_mixed_sub_approximation_convergence (v : σ → ℚ) (U : M.Sub Unit) : mod_index v U ≤ pow σ U := by
  simpa only [sub_pow_unit_eq_id, mod_index] using sub_pow_map_le (Matrix.of fun i (_ : Unit) => v i) U

theorem valuation_zero_eq_bot (U : M.Sub Unit) : mod_index (fun _ : σ => (0 : ℚ)) U = ⊥ :=
  le_bot_iff.1 (submodule_map_le_comap_iff.2 (le_top.trans (sub_comap_zero _).ge))

theorem submodule_unit_pow_mono {U U' : M.Sub Unit} (h : U ≤ U') : pow σ U ≤ pow σ U' :=
  fun _ hx => Sub.mem_sub_pow.2 fun i => h (Sub.mem_sub_pow.1 hx i)

theorem column_valuation_le_matrix_valuation (q : Matrix σ ι ℚ) (U : ι → M.Sub Unit) (i : ι) : mod_index (fun m => q m i) (U i) ≤ sup_map_matrix q U :=
  le_sup (f := fun i => mod_index (fun m => q m i) (U i)) (mem_univ i)

theorem matrix_valuation_mono (q : Matrix σ ι ℚ) {U U' : ι → M.Sub Unit} (h : ∀ i, U i ≤ U' i) : sup_map_matrix q U ≤ sup_map_matrix q U' :=
  sup_mono_fun fun i _ => valuation_mono_sub _ (h i)

theorem matrix_valuation_le_pow (q : Matrix σ ι ℚ) {U : ι → M.Sub Unit} {A : M.Sub Unit} (h : ∀ i, U i ≤ A) :
    sup_map_matrix q U ≤ pow σ A :=
  Finset.sup_le fun i _ => (valuation_mono_sub _ (h i)).trans (valuation_le_pow_mixed_sub_approximation_convergence _ _)

theorem valuation_sup_le_join_pow (v : σ → ℚ) (U K : M.Sub Unit) : mod_index v (U ⊔ K) ≤ mod_index v U ⊔ pow σ K := by
  rw [vector_image_sup]
  exact sup_le_sup_left (valuation_le_pow_mixed_sub_approximation_convergence _ _) _

theorem matrix_valuation_join_congr {q q' : Matrix σ ι ℚ} {U U' : ι → M.Sub Unit} {T : M.Sub σ}
    (h : ∀ i, mod_index (fun m => q m i) (U i) ⊔ T = mod_index (fun m => q' m i) (U' i) ⊔ T) : sup_map_matrix q U ⊔ T = sup_map_matrix q' U' ⊔ T := by
  refine le_antisymm (sup_le (Finset.sup_le fun i _ => ?_) le_sup_right)
    (sup_le (Finset.sup_le fun i _ => ?_) le_sup_right)
  · exact le_sup_left.trans ((h i).le.trans (sup_le_sup_right (column_valuation_le_matrix_valuation q' U' i) T))
  · exact le_sup_left.trans ((h i).ge.trans (sup_le_sup_right (column_valuation_le_matrix_valuation q U i) T))

theorem fromCols_sup (q : Matrix σ ι ℚ) (q' : Matrix σ κ ℚ) (U : ι → M.Sub Unit) (U' : κ → M.Sub Unit) :
    sup_map_matrix (Matrix.fromCols q q') (Sum.elim U U') = sup_map_matrix q U ⊔ sup_map_matrix q' U' := by
  refine le_antisymm (Finset.sup_le fun i _ => ?_) (sup_le (Finset.sup_le fun i _ => ?_) (Finset.sup_le fun i _ => ?_))
  · cases i
    exacts [le_sup_of_le_left (column_valuation_le_matrix_valuation q U _), le_sup_of_le_right (column_valuation_le_matrix_valuation q' U' _)]
  · exact column_valuation_le_matrix_valuation (Matrix.fromCols q q') (Sum.elim U U') (.inl i)
  · exact column_valuation_le_matrix_valuation (Matrix.fromCols q q') (Sum.elim U U') (.inr i)

variable [DecidableEq σ]

theorem identity_matrix_kernel_eq_pow (K : M.Sub Unit) : row_at_label (1 : Matrix σ σ ℚ) (fun _ => K) = pow σ K := by
  refine sub_ext_iff_mem fun x => ?_
  rw [row_at_label, submodule_inf_mem_iff_submodule_lattice_operations_3, Sub.mem_sub_pow]
  refine forall_congr' fun k => ?_
  rw [imp_iff_right (mem_univ k), ← matrix_vecMul_of_selection_matrix (fun _ => k) (fun (_ : Unit) m => (1 : Matrix σ σ ℚ) k m)
    (fun _ => Matrix.one_apply_eq k) (fun _ _ hm => Matrix.one_apply_ne hm.symm) x]
  exact mem_sub_comap

theorem id_eq_id_x (U : M.Sub Unit) : sup_map_matrix (1 : Matrix σ σ ℚ) (fun _ => U) = pow σ U := by
  refine le_antisymm (matrix_valuation_le_pow _ fun _ => le_rfl) ?_
  rw [← identity_matrix_kernel_eq_pow]
  refine sub_iInf_le_of_partition _ (fun j m (_ : Unit) => (1 : Matrix σ σ ℚ) m j) ?_ fun j => column_valuation_le_matrix_valuation 1 (fun _ => U) j
  ext k m
  rw [Matrix.sum_apply]
  refine (sum_congr rfl fun j _ => Matrix.mul_apply).trans ?_
  simp [Matrix.one_apply]

theorem pow_sup_eq (U K : M.Sub Unit) : pow σ (U ⊔ K) = pow σ U ⊔ pow σ K := by
  refine le_antisymm ?_ (sup_le (submodule_unit_pow_mono le_sup_left) (submodule_unit_pow_mono le_sup_right))
  rw [← id_eq_id_x, ← id_eq_id_x U]
  exact Finset.sup_le fun j _ => (valuation_sup_le_join_pow _ _ _).trans (sup_le_sup_right (column_valuation_le_matrix_valuation 1 (fun _ => U) j) _)
end sup_map_matrix

section rel
variable (M : distance_structure_entropy_decomposition_determinant.{0} ℚ) {ι σ : Type} [Fintype ι] [Fintype σ]

theorem rel_join_le_add (A B C : M.tomatroid_structure_entropy_decomposition_determinant_2.Sub σ) : M.rel (A ⊔ B) C ≤ M.rel A C + M.rel B C := by
  refine (M.rel_triangle_inequality_modular_lattice_metric_3 _ (C ⊔ B) _).trans (add_le_add (M.rel_join_le _ _ _) (M.rel_join_left _ _).le)

theorem rel_finset_sup_le_sum_mixed_sub_approximation_convergence_2 {J : Type} (s : Finset J) (A : J → M.tomatroid_structure_entropy_decomposition_determinant_2.Sub σ) (C : M.tomatroid_structure_entropy_decomposition_determinant_2.Sub σ) :
    M.rel (s.sup A) C ≤ ∑ j ∈ s, M.rel (A j) C := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [M.rel_eq_zero_of_le_modular_lattice_metric]
  | insert j s hj ih =>
    rw [sup_insert, sum_insert hj]
    exact (rel_join_le_add M _ _ _).trans (add_le_add le_rfl ih)

theorem rel_matrix_sum_bound (q : Matrix σ ι ℚ) (U X : ι → M.tomatroid_structure_entropy_decomposition_determinant_2.Sub Unit) {T : M.tomatroid_structure_entropy_decomposition_determinant_2.Sub σ}
    (h : ∀ i, mod_index (fun m => q m i) (X i) ≤ T) : M.rel (sup_map_matrix q U) T ≤ ∑ i, M.rel (U i) (X i) :=
  (rel_finset_sup_le_sum_mixed_sub_approximation_convergence_2 M _ _ _).trans
    (sum_le_sum fun i _ => (M.rel_antimono_right _ (h i)).trans (M.rel_le_of_monotone_val_preserving _ _ _))
end rel

section quadratic_form_main_multivariable_approximation
variable {M : strict_complete_distance.{0} ℚ} {A B : M.tomatroid_structure_entropy_decomposition_determinant_2.Sub Unit} (W : algebraic_cocycle_data M A B) {ι σ : Type} [Fintype ι] [Fintype σ]

omit [Fintype ι] in
theorem read_sup_column_decomposition (hBA : B ≤ A) (q : Matrix σ ι ℚ) {U : ι → M.tomatroid_structure_entropy_decomposition_determinant_2.Sub Unit} (hB : ∀ i, B ≤ U i)
    (hA : ∀ i, U i ≤ A) (s : Finset ι) : W.read σ ((s.sup fun i => mod_index (fun m => q m i) (U i)) ⊔ pow σ B) =
      s.sup fun i => mod_index (fun m => q m i) (W.read Unit (U i)) := by
  classical
  have up : ∀ i, mod_index (fun m => q m i) (U i) ≤ pow σ A := fun i => (valuation_mono_sub _ (hA i)).trans (valuation_le_pow_mixed_sub_approximation_convergence _ _)
  induction s using Finset.induction_on with
  | empty => rw [sup_empty, sup_empty, bot_sup_eq, W.read_pow_eq_bot]
  | insert j s hj ih =>
    rw [sup_insert, sup_insert, sup_sup_distrib_right, W.h_pow_squeeze _ _ _ le_sup_right (sup_le (up j) (submodule_unit_pow_mono hBA))
      le_sup_right (sup_le (Finset.sup_le fun i _ => up i) (submodule_unit_pow_mono hBA)), ih]
    exact congrArg (· ⊔ _) (W.pow_le_bound _ _ (by rw [sub_pow_unit_eq_id]; exact hB j) (by rw [sub_pow_unit_eq_id]; exact hA j))

theorem integer_matrix_read_to_real (hBA : B ≤ A) (v : Matrix σ ι ℤ) {U : ι → M.tomatroid_structure_entropy_decomposition_determinant_2.Sub Unit} (hB : ∀ i, B ≤ U i)
    (hA : ∀ i, U i ≤ A) : finite_strict_complete_distance.r_log_bound (weighted_sup_of_submodules v fun i => W.read Unit (U i)) =
      (M.rel (sup_map_matrix (v.map (↑)) U ⊔ pow σ B) (pow σ B)).toReal := by
  rw [← W.read_preserves_rel _ _ _ le_sup_right (sup_le (matrix_valuation_le_pow _ hA) (submodule_unit_pow_mono hBA)) le_rfl (submodule_unit_pow_mono hBA), sup_map_matrix,
    read_sup_column_decomposition W hBA _ hB hA, W.read_pow_eq_bot, weighted_sup_of_submodules, ← Finset.sup_univ_eq_iSup]
  rfl
end quadratic_form_main_multivariable_approximation

section def_witt_product_neg_z
variable {C R : Type} [Preorder C] [Preorder R] {r r' : norm_structure_indexed_norm_entropy_fiber C R} {ρ : relation_data_indexed_norm_entropy_fiber r} {ρ' : relation_data_indexed_norm_entropy_fiber r'}
  {ι σ : Type} [Fintype ι] [Fintype σ]

theorem low_eq_K (ρ : relation_data_indexed_norm_entropy_fiber r) (k : R) : ρ.low (fun _ : Unit => k) = ρ.K k := by simp [relation_data_indexed_norm_entropy_fiber.low]

theorem equiv_at_K_power (k : R) : relation_data_indexed_norm_entropy_fiber.relation_structure ρ ρ' (fun _ : Unit => k) σ (pow σ (ρ.K k)) (pow σ (ρ'.K k)) := by
  have := relation_data_indexed_norm_entropy_fiber.relation_structure.basic (ρ := ρ) (ρ' := ρ') (b₀ := fun _ : Unit => k) (μ := σ) (ν := Empty)
    (Empty.elim : Empty → C) (Empty.elim : Empty → R) 0 0 0
  rwa [submodule_eq_of_isEmpty (_ ⊓ _) ⊥, submodule_eq_of_isEmpty (_ ⊓ _) ⊥, Sub.sub_map_bot_submodule_lattice_operations_3, Sub.sub_map_bot_submodule_lattice_operations_3, bot_sup_eq, bot_sup_eq, low_eq_K,
    low_eq_K] at this

theorem equiv_preserves_matrix_sup {k : R} (q : Matrix σ ι ℚ) {U : ι → ρ.Sub Unit} {U' : ι → ρ'.Sub Unit}
    (h : ∀ i, relation_data_indexed_norm_entropy_fiber.relation_structure ρ ρ' (fun _ : Unit => k) Unit (U i) (U' i)) :
    relation_data_indexed_norm_entropy_fiber.relation_structure ρ ρ' (fun _ : Unit => k) σ (sup_map_matrix q U ⊔ pow σ (ρ.K k)) (sup_map_matrix q U' ⊔ pow σ (ρ'.K k)) := by
  classical
  rw [sup_map_matrix, sup_map_matrix]
  induction (univ : Finset ι) using Finset.induction_on with
  | empty => simpa only [sup_empty, bot_sup_eq] using equiv_at_K_power k
  | insert j s hj ih =>
    rw [sup_insert, sup_insert, sup_sup_distrib_right, sup_sup_distrib_right (mod_index _ (U' j))]
    refine .sup ?_ ih
    simpa only [low_eq_K, mod_index] using (h j).map (Matrix.of fun m _ => q m j)
end def_witt_product_neg_z

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.mixed_sub_approximation_convergence
