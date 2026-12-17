module

public import Proofs.indexed_norm_tag_height
public import Proofs.submodule_generation_measure
public import Proofs.empty_module_7

@[expose] public section

open Finset (univ mem_univ)
open scoped NNReal ENNReal Kronecker
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.submodule_rank_relation
open matroid_structure_entropy_decomposition_determinant_2.Sub

section existence_of_characterization_data
variable {M : matroid_structure_entropy_decomposition_determinant_2.{0} ℚ} {ι ι' κ κ' μ μ' : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ']
  [Fintype μ] [Fintype μ']

theorem column_valuation_le_matrix_valuation (q : Matrix μ ι ℚ) (U : ι → M.Sub Unit) (i : ι) : mod_index (fun m => q m i) (U i) ≤ sup_map_matrix q U :=
  Finset.le_sup (f := fun i => mod_index (fun m => q m i) (U i)) (mem_univ i)

theorem matrix_image_le_of_pointwise_le {q : Matrix μ ι ℚ} {U : ι → M.Sub Unit} {B : M.Sub μ}
    (h : ∀ i, mod_index (fun m => q m i) (U i) ≤ B) : sup_map_matrix q U ≤ B := Finset.sup_le fun i _ => h i

theorem mem_vector_image_iff {v : μ → ℚ} {U : M.Sub Unit} {x} :
    x ∈ (mod_index v U).1 ↔ ∃ y, (fun _ => y) ∈ U.1 ∧ x = fun m => v m • y := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y (), hy, funext fun m => Fintype.sum_unique fun i => v m • y i⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨_, hy, funext fun m => Fintype.sum_unique fun _ : Unit => v m • y⟩

theorem mem_matrix_image_iff {q : Matrix μ ι ℚ} {U : ι → M.Sub Unit} {x} :
    x ∈ (sup_map_matrix q U).1 ↔ ∃ y : ι → M.W, (∀ i, (fun _ => y i) ∈ (U i).1) ∧ x = base_tag_true M.W q y := by
  classical
  constructor
  · have h : sup_map_matrix q U ≤ (univ.inf fun i => (U i).reindex_T (indicator_matrix_entropy_decomposition_determinant_2 ℚ fun _ : Unit => i)).map q := by
      refine matrix_image_le_of_pointwise_le fun i x hx => ?_
      obtain ⟨y, hy, rfl⟩ := mem_vector_image_iff.1 hx
      refine ⟨Pi.single i y, submodule_inf_mem_iff_submodule_lattice_operations_3.2 fun j _ => ?_, ?_⟩
      · rw [mem_sub_comap, indicator_matrix_vec_mul]
        by_cases hj : j = i
        · subst hj; simpa using hy
        · rw [Pi.single_eq_of_ne hj]; exact (U j).1.zero_mem
      · funext m
        simp [mulVec_apply_x, Pi.single_apply]
    intro hx
    obtain ⟨y, hy, rfl⟩ := h hx
    refine ⟨y, fun i => ?_, rfl⟩
    have := submodule_inf_mem_iff_submodule_lattice_operations_3.1 hy i (mem_univ i)
    rwa [mem_sub_comap, indicator_matrix_vec_mul] at this
  · rintro ⟨y, hy, rfl⟩
    have : base_tag_true M.W q y = ∑ i, fun m => q m i • y i := by funext m; simp [mulVec_apply_x]
    rw [this]
    exact (sup_map_matrix q U).1.sum_mem fun i _ => column_valuation_le_matrix_valuation q U i (mem_vector_image_iff.2 ⟨_, hy i, rfl⟩)

theorem mem_kernel_matrix_iff {p : Matrix κ μ ℚ} {K : κ → M.Sub Unit} {x} :
    x ∈ (row_at_label p K).1 ↔ ∀ k, (fun _ => base_tag_true M.W p x k) ∈ (K k).1 := by
  simp only [row_at_label, submodule_inf_mem_iff_submodule_lattice_operations_3, mem_univ, forall_true_left]
  rfl

theorem identity_matrix_kernel_eq_pow [DecidableEq μ] (K : M.Sub Unit) : row_at_label (1 : Matrix μ μ ℚ) (fun _ => K) = pow μ K :=
  sub_ext_iff_mem fun x => by simp only [mem_kernel_matrix_iff, mulVec_one_x, mem_sub_pow]

theorem id_eq_id_x [DecidableEq μ] (U : μ → M.Sub Unit) : sup_map_matrix (1 : Matrix μ μ ℚ) U = row_at_label 1 U :=
  sub_ext_iff_mem fun x => by
    simp only [mem_kernel_matrix_iff, mem_matrix_image_iff, mulVec_one_x]
    exact ⟨fun ⟨y, hy, e⟩ => e ▸ hy, fun h => ⟨x, h, rfl⟩⟩

theorem submodule_unit_pow_top : pow μ (⊤ : M.Sub Unit) = ⊤ := sub_ext_iff_mem fun x => by simp only [mem_sub_pow, top_sub_contains_all, implies_true]

theorem submodule_unit_pow_mono {U V : M.Sub Unit} (h : U ≤ V) : pow μ U ≤ pow μ V :=
  fun _ hx => mem_sub_pow.2 fun i => h (mem_sub_pow.1 hx i)

theorem valuation_le_pow_mixed_sub_approximation_convergence (v : μ → ℚ) (U : M.Sub Unit) : mod_index v U ≤ pow μ U := by
  have h := sub_pow_map_le (fun i (_ : Unit) => v i) U
  rwa [sub_pow_unit_eq_id] at h

theorem vector_image_sup (v : μ → ℚ) (U V : M.Sub Unit) : mod_index v (U ⊔ V) = mod_index v U ⊔ mod_index v V := matroid_structure_entropy_decomposition_determinant_2.Sub.map_sup_2 _ U V

theorem matrix_valuation_le_pow (q : Matrix μ ι ℚ) {U : ι → M.Sub Unit} {A : M.Sub Unit} (h : ∀ i, U i ≤ A) :
    sup_map_matrix q U ≤ pow μ A := matrix_image_le_of_pointwise_le fun i => (valuation_le_pow_mixed_sub_approximation_convergence _ _).trans (submodule_unit_pow_mono (h i))

theorem fromCols_sup (q : Matrix μ ι ℚ) (q' : Matrix μ ι' ℚ) (U : ι → M.Sub Unit) (U' : ι' → M.Sub Unit) :
    sup_map_matrix (Matrix.fromCols q q') (Sum.elim U U') = sup_map_matrix q U ⊔ sup_map_matrix q' U' := by
  refine le_antisymm (matrix_image_le_of_pointwise_le ?_) (sup_le (matrix_image_le_of_pointwise_le fun i => ?_) (matrix_image_le_of_pointwise_le fun i => ?_))
  · rintro (i | i)
    exacts [(column_valuation_le_matrix_valuation q U i).trans le_sup_left, (column_valuation_le_matrix_valuation q' U' i).trans le_sup_right]
  · exact column_valuation_le_matrix_valuation (Matrix.fromCols q q') (Sum.elim U U') (.inl i)
  · exact column_valuation_le_matrix_valuation (Matrix.fromCols q q') (Sum.elim U U') (.inr i)

theorem kernel_from_rows (p : Matrix κ μ ℚ) (p' : Matrix κ' μ ℚ) (K : κ → M.Sub Unit) (K' : κ' → M.Sub Unit) :
    row_at_label (Matrix.fromRows p p') (Sum.elim K K') = row_at_label p K ⊓ row_at_label p' K' :=
  sub_ext_iff_mem fun x => by simp only [mem_kernel_matrix_iff, mem_submodule_inf_iff, matrix_toLin_fromRows, Sum.forall, Sum.elim_inl, Sum.elim_inr]

theorem kernel_empty_eq_top [IsEmpty κ] (p : Matrix κ μ ℚ) (K : κ → M.Sub Unit) : row_at_label p K = ⊤ :=
  sub_ext_iff_mem fun x => by simp only [mem_kernel_matrix_iff, top_sub_contains_all, IsEmpty.forall_iff]

theorem matrix_image_le_of_column_decomposition (q : Matrix μ ι ℚ) (q' : Matrix μ ι' ℚ) {U : ι → M.Sub Unit} {U' : ι' → M.Sub Unit}
    {K : M.Sub Unit} (h : ∀ i, ∃ (c : ι' → ℚ), (∀ m, q m i = ∑ j, q' m j * c j) ∧ ∀ j, c j ≠ 0 → U i ≤ U' j ⊔ K) :
    sup_map_matrix q U ≤ sup_map_matrix q' U' ⊔ pow μ K := by
  classical
  refine matrix_image_le_of_pointwise_le fun i x hx => ?_
  obtain ⟨c, hc, hU⟩ := h i
  obtain ⟨y, hy, rfl⟩ := mem_vector_image_iff.1 hx
  have : (fun m => q m i • y) = ∑ j, c j • fun m => q' m j • y := by
    funext m; simp [hc, Finset.sum_smul, smul_smul, mul_comm]
  rw [this]
  refine Submodule.sum_mem _ fun j _ => ?_
  by_cases hj : c j = 0
  · rw [hj, zero_smul]; exact Submodule.zero_mem _
  refine Submodule.smul_mem _ _ ?_
  have h₁ : mod_index (fun m => q' m j) (U i) ≤ sup_map_matrix q' U' ⊔ pow μ K :=
    (sub_map_mono _ (hU j hj)).trans ((matroid_structure_entropy_decomposition_determinant_2.Sub.map_sup_2 _ _ _).le.trans (sup_le_sup (column_valuation_le_matrix_valuation q' U' j) (valuation_le_pow_mixed_sub_approximation_convergence _ K)))
  exact h₁ (mem_vector_image_iff.2 ⟨y, hy, rfl⟩)

def left (κ : Type) [Fintype κ] (S : M.Sub ι) : M.Sub (ι × κ) :=
  univ.inf fun k : κ => S.reindex_T (indicator_matrix_entropy_decomposition_determinant_2 ℚ fun i => (i, k))
def right (ι : Type) [Fintype ι] (T : M.Sub κ) : M.Sub (ι × κ) :=
  univ.inf fun i : ι => T.reindex_T (indicator_matrix_entropy_decomposition_determinant_2 ℚ fun k => (i, k))

theorem mem_left_iff_slice {S : M.Sub ι} {x} : x ∈ (left κ S).1 ↔ ∀ k, (fun i => x (i, k)) ∈ S.1 := by
  simp only [left, submodule_inf_mem_iff_submodule_lattice_operations_3, mem_univ, forall_true_left, mem_sub_comap, indicator_matrix_vec_mul]
theorem mem_right_iff_slice {T : M.Sub κ} {x} : x ∈ (right ι T).1 ↔ ∀ i, (fun k => x (i, k)) ∈ T.1 := by
  simp only [right, submodule_inf_mem_iff_submodule_lattice_operations_3, mem_univ, forall_true_left, mem_sub_comap, indicator_matrix_vec_mul]

theorem diag_eq_inf_left_right (S : M.Sub ι) (T : M.Sub κ) : S.rel_prod_x T = left κ S ⊓ right ι T := by
  refine sub_ext_iff_mem fun x => ?_
  rw [mem_submodule_inf_iff, mem_left_iff_slice, mem_right_iff_slice]
  refine and_congr mem_sub_iSup (mem_sub_comap.trans (mem_sub_iSup.trans (forall_congr' fun i => Iff.of_eq ?_)))
  congr 1
  funext k
  exact congrFun (matrix_vecMul_of_selection_matrix Prod.swap _ (by simp) (fun p q h => ite_eq_right fun e => h (by rw [e]; rfl)) x) (k, i)

omit [Fintype μ] in
theorem eval_tmul_one_right [DecidableEq κ] (t : Matrix μ ι ℚ) (x : ι × κ → M.W) (p : μ × κ) :
    base_tag_true M.W (t ⊗ₖ (1 : Matrix κ κ ℚ)) x p = base_tag_true M.W t (fun i => x (i, p.2)) p.1 := by
  simp [mulVec_apply_x, Fintype.sum_prod_type, Matrix.one_apply]

omit [Fintype μ] in
theorem eval_one_tmul_left [DecidableEq ι] (t : Matrix μ κ ℚ) (x : ι × κ → M.W) (p : ι × μ) :
    base_tag_true M.W ((1 : Matrix ι ι ℚ) ⊗ₖ t) x p = base_tag_true M.W t (fun k => x (p.1, k)) p.2 := by
  simp [mulVec_apply_x, Fintype.sum_prod_type, Matrix.one_apply]

theorem left_of_diag_tmul_one [DecidableEq μ'] (p : Matrix κ μ ℚ) (K : κ → M.Sub Unit) :
    left μ' (row_at_label p K) = row_at_label (p ⊗ₖ (1 : Matrix μ' μ' ℚ)) fun k => K k.1 :=
  sub_ext_iff_mem fun x => by simp only [mem_left_iff_slice, mem_kernel_matrix_iff, eval_tmul_one_right, Prod.forall]; exact forall_comm

theorem right_of_diag_one_tmul [DecidableEq μ] (p : Matrix κ μ' ℚ) (K : κ → M.Sub Unit) :
    right μ (row_at_label p K) = row_at_label ((1 : Matrix μ μ ℚ) ⊗ₖ p) fun k => K k.2 :=
  sub_ext_iff_mem fun x => by simp only [mem_right_iff_slice, mem_kernel_matrix_iff, eval_one_tmul_left, Prod.forall]

theorem left_of_anti_diag_tmul_one [DecidableEq μ'] (q : Matrix μ ι ℚ) (U : ι → M.Sub Unit) :
    left μ' (sup_map_matrix q U) = sup_map_matrix (q ⊗ₖ (1 : Matrix μ' μ' ℚ)) fun i => U i.1 := by
  refine sub_ext_iff_mem fun x => ?_
  simp only [mem_left_iff_slice, mem_matrix_image_iff]
  constructor
  · intro h
    choose y hy e using h
    exact ⟨fun i => y i.2 i.1, fun i => hy i.2 i.1, funext fun p => by rw [eval_tmul_one_right, ← e]⟩
  · rintro ⟨y, hy, rfl⟩ k
    exact ⟨fun i => y (i, k), fun i => hy (i, k), funext fun i => eval_tmul_one_right q y (i, k)⟩

theorem right_of_anti_diag_one_tmul [DecidableEq μ] (q : Matrix μ' ι ℚ) (U : ι → M.Sub Unit) :
    right μ (sup_map_matrix q U) = sup_map_matrix ((1 : Matrix μ μ ℚ) ⊗ₖ q) fun i => U i.2 := by
  refine sub_ext_iff_mem fun x => ?_
  simp only [mem_right_iff_slice, mem_matrix_image_iff]
  constructor
  · intro h
    choose y hy e using h
    exact ⟨fun i => y i.1 i.2, fun i => hy i.1 i.2, funext fun p => by rw [eval_one_tmul_left, ← e]⟩
  · rintro ⟨y, hy, rfl⟩ k
    exact ⟨fun i => y (k, i), fun i => hy (k, i), funext fun i => eval_one_tmul_left q y (k, i)⟩
end existence_of_characterization_data

theorem decompose_submodule_as_diag_or_anti_diag {M : finite_strict_complete_distance.{0} ℚ} {B : Set (M.Sub Unit)} {ι : Type} [Fintype ι] {S : M.Sub ι}
    (h : submodule_generation_predicate B ι S) : ∃ (κ : Type) (_ : Fintype κ) (U : κ → M.Sub Unit), (∀ k, U k ∈ B ∨ U k = ⊤ ∨ U k = ⊥) ∧
      ((∃ q, S = sup_map_matrix q U) ∨ ∃ p, S = row_at_label p U) := by
  induction h with
  | @sum κ _ _ v U hU =>
    exact ⟨κ, inferInstance, U, fun k => (hU k).imp_right .inl, .inl ⟨v, (Finset.sup_univ_eq_iSup _).symm⟩⟩
  | @ker κ _ _ _ v U hU =>
    refine ⟨ι ⊕ κ, inferInstance, Sum.elim U fun _ => ⊥, ?_, .inr ⟨Matrix.fromRows 1 v, ?_⟩⟩
    · rintro (i | k)
      exacts [(hU i).imp_right .inl, .inr (.inr rfl)]
    · rw [kernel_from_rows, ← id_eq_id_x]
      congr 1
      · rw [← Finset.sup_univ_eq_iSup, sup_map_matrix]
        congr 1
        funext i
        congr 1
        funext m
        simp [Matrix.one_apply, Pi.single_apply]
      · exact sub_ext_iff_mem fun x => by simp only [mem_kernel_matrix_iff, mem_sub_comap, mem_submodule_bot_iff, funext_iff, Pi.zero_apply, forall_const]

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.submodule_rank_relation
