module

public import Proofs.indexed_norm_entropy_tag
public import Proofs.empty_module_7

@[expose] public section

open Finset Matrix
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.submodule_lattice_relation
open matroid_structure_entropy_decomposition_determinant_4 matroid_structure_entropy_decomposition_determinant_4.Sub
variable {M : matroid_structure_entropy_decomposition_determinant_4.{0} ℚ} {ι ι' κ κ' μ μ' : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ']
  [Fintype μ] [Fintype μ']

theorem mem_kernel_matrix_iff {p : Matrix κ μ ℚ} {K : κ → M.Sub Unit} {x} :
    x ∈ (row_at_label p K).1 ↔ ∀ k, (fun _ => multiplicative_action_instance M.W p x k) ∈ (K k).1 := by
  simp only [row_at_label, submodule_inf_mem_iff_submodule_lattice_operations_4, mem_univ, forall_true_left]
  rfl

theorem kernel_from_rows_eq_inf (p : Matrix κ μ ℚ) (p' : Matrix κ' μ ℚ) (K : κ → M.Sub Unit) (K' : κ' → M.Sub Unit) :
    row_at_label (fromRows p p') (Sum.elim K K') = row_at_label p K ⊓ row_at_label p' K' :=
  sub_ext_submodule_lattice_operations fun x => by simp only [mem_kernel_matrix_iff, Sub.submodule_inf_membership, matrix_toLin_fromRows, Sum.forall, Sum.elim_inl, Sum.elim_inr]

theorem kernel_from_blocks_eq_prod (p : Matrix κ μ ℚ) (p' : Matrix κ' μ' ℚ) (K : κ → M.Sub Unit) (K' : κ' → M.Sub Unit) :
    row_at_label (fromBlocks p 0 0 p') (Sum.elim K K') = (row_at_label p K).sum_submodule (row_at_label p' K') :=
  sub_ext_submodule_lattice_operations fun x => by
    simp only [mem_kernel_matrix_iff, mem_sub_sup, block_diag_matrix_vec, graded_map_preserves_zero, add_zero, zero_add, Sum.forall, Sum.elim_inl,
      Sum.elim_inr]

theorem kernel_empty_index_eq_top [IsEmpty κ] (p : Matrix κ μ ℚ) (K : κ → M.Sub Unit) : row_at_label p K = ⊤ := by simp [row_at_label]

theorem kernel_submatrix_eq_inf_pow (m : Matrix μ' μ ℚ) (K : κ → M.Sub Unit) :
    ((univ.inf K).pow μ').preimage_2 m = row_at_label (m.submatrix Prod.fst id) (K ∘ (Prod.snd : μ' × κ → κ)) :=
  sub_ext_submodule_lattice_operations fun x => by
    simp only [mem_kernel_matrix_iff, mem_preimage_iff_x, Sub.mem_sub_pow, submodule_inf_mem_iff_submodule_lattice_operations_4, mem_univ, forall_true_left, Prod.forall]
    rfl

theorem inf_of_unit_matrix (K : κ → M.Sub Unit) : row_at_label (of fun _ (_ : Unit) => 1) K = univ.inf K :=
  inf_congr rfl fun k _ => by
    have : (fun (_ : Unit) (_ : Unit) => (1 : ℚ)) = (1 : Matrix Unit Unit ℚ) := by ext; simp
    exact (congrArg (preimage_2 · (K k)) this).trans (sub_comap_one_eq_self_matrix_split_and_selection _)

theorem sup_of_unit_matrix (U : ι → M.Sub Unit) : growth_from_cols (of fun (_ : Unit) _ => 1) U = univ.sup U :=
  sup_congr rfl fun k _ => by
    have : (of fun (_ : Unit) (_ : Unit) => (1 : ℚ)) = (1 : Matrix Unit Unit ℚ) := by ext; simp
    exact (congrArg (Sub.map · (U k)) this).trans (Sub.map_one_eq_self _)

theorem map_span_mul (p : Matrix κ μ ℚ) (q : Matrix μ ι ℚ) (U : ι → M.Sub Unit) : (growth_from_cols q U).map p = growth_from_cols (p * q) U := by
  unfold growth_from_cols
  rw [apply_sup_eq_sup_comp (Sub.map p) (Sub.l_modular_identity p) (Sub.sub_map_bot_submodule_lattice_operations_3 p)]
  exact sup_congr rfl fun i _ => Sub.sub_map_map_comp p _ (U i)

theorem span_fromCols_sup (q : Matrix μ ι ℚ) (q' : Matrix μ ι' ℚ) (U : ι → M.Sub Unit) (U' : ι' → M.Sub Unit) :
    growth_from_cols (fromCols q q') (Sum.elim U U') = growth_from_cols q U ⊔ growth_from_cols q' U' := by
  unfold growth_from_cols
  rw [← univ_disjSum_univ, sup_disjSum]
  rfl

theorem image_from_blocks_eq_prod (q : Matrix μ ι ℚ) (q' : Matrix μ' ι' ℚ) (U : ι → M.Sub Unit) (U' : ι' → M.Sub Unit) :
    growth_from_cols (fromBlocks q 0 0 q') (Sum.elim U U') = (growth_from_cols q U).sum_submodule (growth_from_cols q' U') := by
  classical
  have h := sub_map_fromCols_eq_sup (fromRows 1 0 : Matrix (μ ⊕ μ') μ ℚ) (fromRows 0 1 : Matrix (μ ⊕ μ') μ' ℚ)
    (growth_from_cols q U) (growth_from_cols q' U')
  rw [fromCols_fromRows_eq_fromBlocks, fromBlocks_one, Sub.map_one_eq_self, map_span_mul, map_span_mul] at h
  rw [h, ← span_fromCols_sup, fromRows_mul, fromRows_mul, fromCols_fromRows_eq_fromBlocks]
  simp

theorem modular_law_kernel_image {ν ν' : Type} [Fintype ν] [Fintype ν'] (t : Matrix κ ι ℚ) (X : M.Sub ν) (X' : M.Sub ν')
    (m : Matrix ι ν ℚ) (m' : Matrix κ ν' ℚ) (L : M.Sub Unit) :
    (X.map m ⊔ L.pow ι) ⊓ (X'.map m' ⊔ L.pow κ).preimage_2 t =
      (X.sum_submodule X' ⊓ (L.pow κ).preimage_2 (fromCols (t * m) (-m'))).map (fromCols m 0) ⊔ L.pow ι := by
  have h_convex_comb_2 : ∀ {l}, l ∈ (L.pow ι).1 → multiplicative_action_instance M.W t l ∈ (L.pow κ).1 := fun hl => pow_map_le_pow_interval_module_maps t L ⟨_, hl, rfl⟩
  refine sub_ext_submodule_lattice_operations fun x => ⟨fun ⟨h, h'⟩ => ?_, fun h => ?_⟩
  · obtain ⟨_, ⟨y, hy, rfl⟩, l, hl, rfl⟩ := sub_sup_mem_iff.1 h
    obtain ⟨_, ⟨y', hy', rfl⟩, l', hl', e⟩ := sub_sup_mem_iff.1 (mem_preimage_iff_x.1 h')
    refine sub_sup_mem_iff.2 ⟨_, ⟨Sum.elim y y', ⟨⟨hy, hy'⟩, mem_preimage_iff_x.2 ?_⟩, rfl⟩, l, hl, by simp [matrix_vec_mul_fromCols]⟩
    have : multiplicative_action_instance M.W (fromCols (t * m) (-m')) (Sum.elim y y') = l' - multiplicative_action_instance M.W t l := by
      rw [map_add] at e
      simp only [matrix_vec_mul_fromCols, action_composition_group_action_height_bounds_2, action_neg_invariant, Sum.elim_inl, Sum.elim_inr]
      linear_combination (norm := abel) -e
    exact this ▸ (L.pow κ).1.sub_mem hl' (h_convex_comb_2 hl)
  · obtain ⟨_, ⟨z, ⟨hz₀, hz⟩, rfl⟩, l, hl, rfl⟩ := sub_sup_mem_iff.1 h
    obtain ⟨hy, hy'⟩ := mem_sub_sup.1 hz₀
    refine ⟨sub_sup_mem_iff.2 ⟨_, ⟨_, hy, rfl⟩, l, hl, by simp [matrix_vec_mul_fromCols]⟩, mem_preimage_iff_x.2 <|
      sub_sup_mem_iff.2 ⟨_, ⟨_, hy', rfl⟩, _, (L.pow κ).1.add_mem (mem_preimage_iff_x.1 hz) (h_convex_comb_2 hl), ?_⟩⟩
    simp only [matrix_vec_mul_fromCols, action_composition_group_action_height_bounds_2, action_neg_invariant, graded_map_preserves_zero, map_add, add_zero]
    abel

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.submodule_lattice_relation
