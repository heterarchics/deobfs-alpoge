module

public import Proofs.indexed_norm_entropy_tag
public import Proofs.submodule_matrix_relation
public import Proofs.empty_module_7
import Proofs.submodule_valuation_norm
import Proofs.tensor_product_block_matrix

@[expose] public section

open Finset (univ mem_univ)
open scoped NNReal ENNReal Kronecker
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.submodule_rank_relation
open matroid_structure_entropy_decomposition_determinant_4.Sub

section existence_of_characterization_data
variable {M : matroid_structure_entropy_decomposition_determinant_4.{0} ℚ} {ι ι' κ κ' μ μ' : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ']
  [Fintype μ] [Fintype μ']

theorem column_valuation_bounded_by_matrix_norm (q : Matrix μ ι ℚ) (U : ι → M.Sub Unit) (i : ι) :
    vec_single_of_vanishing (fun m => q m i) (U i) ≤ growth_from_cols q U :=
  mixed_sub_approximation_convergence.column_valuation_bounded_by_matrix_norm q U i

theorem sup_norm_le_if_columns_bounded {q : Matrix μ ι ℚ} {U : ι → M.Sub Unit} {B : M.Sub μ}
    (h : ∀ i, vec_single_of_vanishing (fun m => q m i) (U i) ≤ B) : growth_from_cols q U ≤ B :=
  Finset.sup_le fun i _ => h i

theorem mem_smul_map_unit {v : μ → ℚ} {U : M.Sub Unit} {x} :
    x ∈ (vec_single_of_vanishing v U).1 ↔ ∃ y, (fun _ => y) ∈ U.1 ∧ x = fun m => v m • y :=
  matroid_structure_entropy_decomposition_determinant_4.Sub.mem_smul_map_unit

theorem mem_column_span_matrix {q : Matrix μ ι ℚ} {U : ι → M.Sub Unit} {x} :
    x ∈ (growth_from_cols q U).1 ↔ ∃ y : ι → M.W, (∀ i, (fun _ => y i) ∈ (U i).1) ∧ x = multiplicative_action_instance M.W q y := by
  classical
  constructor
  · intro hx
    have hle : growth_from_cols q U ≤ (univ.inf fun i => (U i).preimage_2 (indicator_matrix_entropy_decomposition_determinant_3 ℚ fun _ : Unit => i)).map q := by
      refine sup_norm_le_if_columns_bounded fun i => fun x hx => ?_
      obtain ⟨y, hy, rfl⟩ := mem_smul_map_unit.1 hx
      refine ⟨Pi.single i y, submodule_inf_mem_iff_submodule_lattice_operations_4.2 fun j _ => sub_map_pi_iff.2 ?_, ?_⟩
      · by_cases h : j = i
        · subst h; simpa using hy
        · simp only [Pi.single_eq_of_ne h]; exact (U j).1.zero_mem
      · funext m; simp [mulVec_apply_x, Pi.single_apply]
    obtain ⟨y, hy, rfl⟩ := hle hx
    exact ⟨y, fun i => sub_map_pi_iff.1 (submodule_inf_mem_iff_submodule_lattice_operations_4.1 hy i (mem_univ i)), rfl⟩
  · rintro ⟨y, hy, rfl⟩
    have : multiplicative_action_instance M.W q y = ∑ i, fun m => q m i • y i := by
      funext m; simp [mulVec_apply_x, Finset.sum_apply]
    rw [this]
    exact Submodule.sum_mem _ fun i _ => column_valuation_bounded_by_matrix_norm q U i (mem_smul_map_unit.2 ⟨y i, hy i, rfl⟩)

theorem mem_kernel_matrix_iff {p : Matrix κ μ ℚ} {K : κ → M.Sub Unit} {x} :
    x ∈ (row_at_label p K).1 ↔ ∀ k, (fun _ => multiplicative_action_instance M.W p x k) ∈ (K k).1 := by
  simp only [indexed_norm_entropy_fiber.row_at_label, submodule_inf_mem_iff_submodule_lattice_operations_4, mem_univ, true_implies]
  rfl

theorem identity_matrix_pow_eq [DecidableEq μ] (K : M.Sub Unit) :
    row_at_label (1 : Matrix μ μ ℚ) (fun _ => K) = pow μ K :=
  sub_ext_submodule_lattice_operations fun x => by simp only [submodule_rank_relation.mem_kernel_matrix_iff, gl_rep_one, mem_sub_pow]

theorem identity_span_eq [DecidableEq μ] (U : μ → M.Sub Unit) : growth_from_cols (1 : Matrix μ μ ℚ) U = row_at_label 1 U :=
  sub_ext_submodule_lattice_operations fun x => by simp [submodule_rank_relation.mem_column_span_matrix, submodule_rank_relation.mem_kernel_matrix_iff, gl_rep_one]

theorem pow_top_eq_top_submodule_rank_relation_3 : pow μ (⊤ : M.Sub Unit) = ⊤ :=
  matroid_structure_entropy_decomposition_determinant_4.Sub.pow_top_eq_top_submodule_rank_relation_3

theorem sub_pow_mono {U V : M.Sub Unit} (h : U ≤ V) : pow μ U ≤ pow μ V :=
  mixed_sub_approximation_convergence.sub_pow_mono h

theorem sub_vector_le_pow (v : μ → ℚ) (U : M.Sub Unit) : vec_single_of_vanishing v U ≤ pow μ U :=
  mixed_sub_approximation_convergence.sub_vector_le_pow v U

theorem valuation_preserves_sup (v : μ → ℚ) (U V : M.Sub Unit) : vec_single_of_vanishing v (U ⊔ V) = vec_single_of_vanishing v U ⊔ vec_single_of_vanishing v V :=
  mixed_sub_approximation_convergence.valuation_preserves_sup v U V

theorem matrix_norm_bounded_by_pow (q : Matrix μ ι ℚ) {U : ι → M.Sub Unit} {A : M.Sub Unit} (h : ∀ i, U i ≤ A) :
    growth_from_cols q U ≤ pow μ A :=
  mixed_sub_approximation_convergence.matrix_norm_bounded_by_pow q h

theorem span_fromCols_sup (q : Matrix μ ι ℚ) (q' : Matrix μ ι' ℚ) (U : ι → M.Sub Unit)
    (U' : ι' → M.Sub Unit) :
    growth_from_cols (Matrix.fromCols q q') (Sum.elim U U') = growth_from_cols q U ⊔ growth_from_cols q' U' :=
  mixed_sub_approximation_convergence.span_fromCols_sup q q' U U'

theorem kernel_from_rows_eq_inf (p : Matrix κ μ ℚ) (p' : Matrix κ' μ ℚ) (K : κ → M.Sub Unit)
    (K' : κ' → M.Sub Unit) :
    row_at_label (Matrix.fromRows p p') (Sum.elim K K') = row_at_label p K ⊓ row_at_label p' K' :=
  sub_ext_submodule_lattice_operations fun x => by
    simp only [submodule_rank_relation.mem_kernel_matrix_iff, matrix_toLin_fromRows, Sum.forall, Sum.elim_inl, Sum.elim_inr,
      matroid_structure_entropy_decomposition_determinant_4.Sub.submodule_inf_membership]

theorem kernel_empty_index_eq_top [IsEmpty κ] (p : Matrix κ μ ℚ) (K : κ → M.Sub Unit) : row_at_label p K = ⊤ := by
  rw [indexed_norm_entropy_fiber.row_at_label, Finset.univ_eq_empty, Finset.inf_empty]

theorem column_span_le_of_column_decomposition (q : Matrix μ ι ℚ) (q' : Matrix μ ι' ℚ) {U : ι → M.Sub Unit}
    {U' : ι' → M.Sub Unit} {K : M.Sub Unit}
    (h : ∀ i, ∃ (c : ι' → ℚ), (∀ m, q m i = ∑ j, q' m j * c j) ∧
      ∀ j, c j ≠ 0 → U i ≤ U' j ⊔ K) :
    growth_from_cols q U ≤ growth_from_cols q' U' ⊔ pow μ K := by
  refine sup_norm_le_if_columns_bounded fun i x hx => ?_
  obtain ⟨c, hq, hc⟩ := h i
  obtain ⟨y, hy, rfl⟩ := mem_smul_map_unit.1 hx
  have e : (fun m => q m i • y) = ∑ j, c j • fun m => q' m j • y := by
    funext m
    simp only [hq m, Finset.sum_apply, Pi.smul_apply, Finset.sum_smul, smul_smul]
    exact Finset.sum_congr rfl fun j _ => by rw [mul_comm]
  rw [e]
  refine Submodule.sum_mem _ fun j _ => ?_
  by_cases h0 : c j = 0
  · simp [h0]
  refine Submodule.smul_mem _ _ ?_
  refine ((matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_mono _ (hc j h0)).trans ?_) (mem_smul_map_unit.2 ⟨y, hy, rfl⟩)
  exact (matroid_structure_entropy_decomposition_determinant_4.Sub.l_modular_identity _ _ _).le.trans (sup_le_sup (column_valuation_bounded_by_matrix_norm q' U' j) (sub_vector_le_pow _ K))

def left (κ : Type) [Fintype κ] (S : M.Sub ι) : M.Sub (ι × κ) :=
  univ.inf fun k : κ => S.preimage_2 (indicator_matrix_entropy_decomposition_determinant_3 ℚ fun i => (i, k))
def right (ι : Type) [Fintype ι] (T : M.Sub κ) : M.Sub (ι × κ) :=
  univ.inf fun i : ι => T.preimage_2 (indicator_matrix_entropy_decomposition_determinant_3 ℚ fun k => (i, k))

theorem mem_left_slices {S : M.Sub ι} {x} : x ∈ (left κ S).1 ↔ ∀ k, (fun i => x (i, k)) ∈ S.1 := by
  simp [left, submodule_inf_mem_iff_submodule_lattice_operations_4, indicator_matrix_mulVec]
theorem mem_right_slices {T : M.Sub κ} {x} : x ∈ (right ι T).1 ↔ ∀ i, (fun k => x (i, k)) ∈ T.1 := by
  simp [right, submodule_inf_mem_iff_submodule_lattice_operations_4, indicator_matrix_mulVec]

theorem sub_mul_eq_inf_left_right (S : M.Sub ι) (T : M.Sub κ) : S.pair_map_from_product T = left κ S ⊓ right ι T :=
  sub_ext_submodule_lattice_operations fun x => by simp only [block_diag_submodule_rank.mem_product_submodule_iff, matroid_structure_entropy_decomposition_determinant_4.Sub.submodule_inf_membership, mem_left_slices, mem_right_slices]

omit [Fintype μ] in
theorem eval_tmul_one_right [DecidableEq κ] (t : Matrix μ ι ℚ) (x : ι × κ → M.W) (p : μ × κ) :
    multiplicative_action_instance M.W (t ⊗ₖ (1 : Matrix κ κ ℚ)) x p = multiplicative_action_instance M.W t (fun i => x (i, p.2)) p.1 := by
  simp [mulVec_apply_x, Fintype.sum_prod_type, Matrix.one_apply]

omit [Fintype μ] in
theorem eval_one_tmul_left [DecidableEq ι] (t : Matrix μ κ ℚ) (x : ι × κ → M.W) (p : ι × μ) :
    multiplicative_action_instance M.W ((1 : Matrix ι ι ℚ) ⊗ₖ t) x p = multiplicative_action_instance M.W t (fun k => x (p.1, k)) p.2 := by
  simp [mulVec_apply_x, Fintype.sum_prod_type, Matrix.one_apply]

theorem left_map_kronecker_right_submodule_rank_relation_2 [DecidableEq μ'] (p : Matrix κ μ ℚ) (K : κ → M.Sub Unit) :
    left μ' (row_at_label p K) = row_at_label (p ⊗ₖ (1 : Matrix μ' μ' ℚ)) fun k => K k.1 :=
  sub_ext_submodule_lattice_operations fun x => by
    simp only [mem_left_slices, submodule_rank_relation.mem_kernel_matrix_iff, eval_tmul_one_right, Prod.forall]
    exact forall_comm

theorem right_map_kronecker_left_submodule_rank_relation_2 [DecidableEq μ] (p : Matrix κ μ' ℚ) (K : κ → M.Sub Unit) :
    right μ (row_at_label p K) = row_at_label ((1 : Matrix μ μ ℚ) ⊗ₖ p) fun k => K k.2 :=
  sub_ext_submodule_lattice_operations fun x => by simp only [mem_right_slices, submodule_rank_relation.mem_kernel_matrix_iff, eval_one_tmul_left, Prod.forall]

theorem left_map_kronecker_right_submodule_rank_relation_3 [DecidableEq μ'] (q : Matrix μ ι ℚ) (U : ι → M.Sub Unit) :
    left μ' (growth_from_cols q U) = growth_from_cols (q ⊗ₖ (1 : Matrix μ' μ' ℚ)) fun i => U i.1 := by
  refine sub_ext_submodule_lattice_operations fun x => ?_
  simp only [mem_left_slices, submodule_rank_relation.mem_column_span_matrix]
  constructor
  · intro h
    choose y hy hx using h
    exact ⟨fun p => y p.2 p.1, fun p => hy p.2 p.1,
      funext fun p => by rw [eval_tmul_one_right]; exact congrFun (hx p.2) p.1⟩
  · rintro ⟨y, hy, rfl⟩ k
    exact ⟨fun i => y (i, k), fun i => hy (i, k), funext fun m => eval_tmul_one_right q y (m, k)⟩

theorem right_map_kronecker_left_submodule_rank_relation_3 [DecidableEq μ] (q : Matrix μ' ι ℚ) (U : ι → M.Sub Unit) :
    right μ (growth_from_cols q U) = growth_from_cols ((1 : Matrix μ μ ℚ) ⊗ₖ q) fun i => U i.2 := by
  refine sub_ext_submodule_lattice_operations fun x => ?_
  simp only [mem_right_slices, submodule_rank_relation.mem_column_span_matrix]
  constructor
  · intro h
    choose y hy hx using h
    exact ⟨fun p => y p.1 p.2, fun p => hy p.1 p.2,
      funext fun p => by rw [eval_one_tmul_left]; exact congrFun (hx p.1) p.2⟩
  · rintro ⟨y, hy, rfl⟩ i
    exact ⟨fun k => y (i, k), fun k => hy (i, k), funext fun m => eval_one_tmul_left q y (i, m)⟩
end existence_of_characterization_data

theorem exists_decomposition_from_basis {M : finite_strict_complete_distance.{0} ℚ} {B : Set (M.Sub Unit)} {ι : Type} [Fintype ι] {S : M.Sub ι}
    (h : submodule_matrix_relation B ι S) : ∃ (κ : Type) (_ : Fintype κ) (U : κ → M.Sub Unit),
      (∀ k, U k ∈ B ∨ U k = ⊤ ∨ U k = ⊥) ∧ ((∃ q, S = growth_from_cols q U) ∨ ∃ p, S = row_at_label p U) := by
  cases h with
  | sum v U hU =>
    exact ⟨_, inferInstance, U, fun k => (hU k).imp_right Or.inl,
      Or.inl ⟨v, (Finset.sup_univ_eq_iSup _).symm⟩⟩
  | ker v U hU =>
    refine ⟨_, inferInstance, Sum.elim U fun _ => ⊥, ?_, Or.inr ⟨Matrix.fromRows 1 v, ?_⟩⟩
    · rintro (i | k)
      · exact (hU i).imp_right Or.inl
      · exact Or.inr (Or.inr rfl)
    rw [kernel_from_rows_eq_inf, ← identity_span_eq, indexed_norm_entropy_fiber.growth_from_cols, Finset.sup_univ_eq_iSup]
    congr 1
    · exact iSup_congr fun i => congrArg (vec_single_of_vanishing · (U i)) (funext fun m => by
        simp [Matrix.one_apply, Pi.single_apply])
    · exact sub_ext_submodule_lattice_operations fun x => by
        simp [submodule_rank_relation.mem_kernel_matrix_iff, mem_preimage_iff_x, mem_bot_iff_x, funext_iff]

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.submodule_rank_relation
