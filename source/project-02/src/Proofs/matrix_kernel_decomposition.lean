module

public import Proofs.indexed_norm_tag_height
public import Proofs.empty_module_8

@[expose] public section

open Finset Matrix
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.submodule_lattice_relation
open matroid_structure_entropy_decomposition_determinant_2 matroid_structure_entropy_decomposition_determinant_2.Sub
variable {M : matroid_structure_entropy_decomposition_determinant_2.{0} ℚ} {ι ι' κ κ' μ μ' : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ']
  [Fintype μ] [Fintype μ']

theorem mem_kernel_matrix_iff {p : Matrix κ μ ℚ} {K : κ → M.Sub Unit} {x} :
    x ∈ (row_at_label p K).1 ↔ ∀ k, (fun _ => base_tag_true M.W p x k) ∈ (K k).1 := by
  simp only [row_at_label, submodule_inf_mem_iff_submodule_lattice_operations_3, mem_univ, forall_true_left]
  rfl

theorem kernel_from_rows (p : Matrix κ μ ℚ) (p' : Matrix κ' μ ℚ) (K : κ → M.Sub Unit) (K' : κ' → M.Sub Unit) :
    row_at_label (fromRows p p') (Sum.elim K K') = row_at_label p K ⊓ row_at_label p' K' :=
  ext_of_mem fun x => by simp only [mem_kernel_matrix_iff, Sub.mem_submodule_inf_iff, matrix_toLin_fromRows, Sum.forall, Sum.elim_inl, Sum.elim_inr]

theorem kernel_from_blocks_eq_prod (p : Matrix κ μ ℚ) (p' : Matrix κ' μ' ℚ) (K : κ → M.Sub Unit) (K' : κ' → M.Sub Unit) :
    row_at_label (fromBlocks p 0 0 p') (Sum.elim K K') = (row_at_label p K).Sub_sum (row_at_label p' K') :=
  ext_of_mem fun x => by
    simp only [mem_kernel_matrix_iff, mem_sub_sup, matrix_toLin_fromBlocks, mulVec_zero_2, add_zero, zero_add, Sum.forall, Sum.elim_inl,
      Sum.elim_inr]

theorem kernel_empty_eq_top [IsEmpty κ] (p : Matrix κ μ ℚ) (K : κ → M.Sub Unit) : row_at_label p K = ⊤ := by simp [row_at_label]

theorem kernel_submatrix_eq_inf_pow (m : Matrix μ' μ ℚ) (K : κ → M.Sub Unit) :
    ((univ.inf K).pow μ').reindex_T m = row_at_label (m.submatrix Prod.fst id) (K ∘ (Prod.snd : μ' × κ → κ)) :=
  ext_of_mem fun x => by
    simp only [mem_kernel_matrix_iff, mem_sub_comap, Sub.mem_sub_pow, submodule_inf_mem_iff_submodule_lattice_operations_3, mem_univ, forall_true_left, Prod.forall]
    rfl

theorem kernel_of_one_eq_inf (K : κ → M.Sub Unit) : row_at_label (of fun _ (_ : Unit) => 1) K = univ.inf K :=
  inf_congr rfl fun k _ => by
    have : (fun (_ : Unit) (_ : Unit) => (1 : ℚ)) = (1 : Matrix Unit Unit ℚ) := by ext; simp
    exact (congrArg (reindex_T · (K k)) this).trans (sub_comap_one _)

theorem image_of_one_eq_sup (U : ι → M.Sub Unit) : sup_map_matrix (of fun (_ : Unit) _ => 1) U = univ.sup U :=
  sup_congr rfl fun k _ => by
    have : (of fun (_ : Unit) (_ : Unit) => (1 : ℚ)) = (1 : Matrix Unit Unit ℚ) := by ext; simp
    exact (congrArg (Sub.map · (U k)) this).trans (Sub.sub_map_one _)

theorem image_map_mul_eq_image_mul (p : Matrix κ μ ℚ) (q : Matrix μ ι ℚ) (U : ι → M.Sub Unit) : (sup_map_matrix q U).map p = sup_map_matrix (p * q) U := by
  unfold sup_map_matrix
  rw [apply_sup_eq_sup_comp (Sub.map p) (Sub.map_sup_2 p) (Sub.sub_map_bot_submodule_lattice_operations_3 p)]
  exact sup_congr rfl fun i _ => Sub.map_map_composition_hahn_series_coefficients_and_embeddings p _ (U i)

theorem fromCols_sup (q : Matrix μ ι ℚ) (q' : Matrix μ ι' ℚ) (U : ι → M.Sub Unit) (U' : ι' → M.Sub Unit) :
    sup_map_matrix (fromCols q q') (Sum.elim U U') = sup_map_matrix q U ⊔ sup_map_matrix q' U' := by
  unfold sup_map_matrix
  rw [← univ_disjSum_univ, sup_disjSum]
  rfl

theorem image_from_blocks_eq_prod (q : Matrix μ ι ℚ) (q' : Matrix μ' ι' ℚ) (U : ι → M.Sub Unit) (U' : ι' → M.Sub Unit) :
    sup_map_matrix (fromBlocks q 0 0 q') (Sum.elim U U') = (sup_map_matrix q U).Sub_sum (sup_map_matrix q' U') := by
  classical
  have h := sub_map_fromCols (fromRows 1 0 : Matrix (μ ⊕ μ') μ ℚ) (fromRows 0 1 : Matrix (μ ⊕ μ') μ' ℚ)
    (sup_map_matrix q U) (sup_map_matrix q' U')
  rw [fromCols_fromRows_eq_fromBlocks, fromBlocks_one, Sub.sub_map_one, image_map_mul_eq_image_mul, image_map_mul_eq_image_mul] at h
  rw [h, ← fromCols_sup, fromRows_mul, fromRows_mul, fromCols_fromRows_eq_fromBlocks]
  simp

theorem modular_law_kernel_image {ν ν' : Type} [Fintype ν] [Fintype ν'] (t : Matrix κ ι ℚ) (X : M.Sub ν) (X' : M.Sub ν')
    (m : Matrix ι ν ℚ) (m' : Matrix κ ν' ℚ) (L : M.Sub Unit) :
    (X.map m ⊔ L.pow ι) ⊓ (X'.map m' ⊔ L.pow κ).reindex_T t =
      (X.Sub_sum X' ⊓ (L.pow κ).reindex_T (fromCols (t * m) (-m'))).map (fromCols m 0) ⊔ L.pow ι := by
  have h_convex_comb_3 : ∀ {l}, l ∈ (L.pow ι).1 → base_tag_true M.W t l ∈ (L.pow κ).1 := fun hl => sub_pow_map_le t L ⟨_, hl, rfl⟩
  refine ext_of_mem fun x => ⟨fun ⟨h, h'⟩ => ?_, fun h => ?_⟩
  · obtain ⟨_, ⟨y, hy, rfl⟩, l, hl, rfl⟩ := submodule_sup_mem_iff.1 h
    obtain ⟨_, ⟨y', hy', rfl⟩, l', hl', e⟩ := submodule_sup_mem_iff.1 (mem_sub_comap.1 h')
    refine submodule_sup_mem_iff.2 ⟨_, ⟨Sum.elim y y', ⟨⟨hy, hy'⟩, mem_sub_comap.2 ?_⟩, rfl⟩, l, hl, by simp [matrix_toLin_fromCols]⟩
    have : base_tag_true M.W (fromCols (t * m) (-m')) (Sum.elim y y') = l' - base_tag_true M.W t l := by
      rw [map_add] at e
      simp only [matrix_toLin_fromCols, mulVec_mul_assoc, matrix_toLin_neg_apply, Sum.elim_inl, Sum.elim_inr]
      linear_combination (norm := abel) -e
    exact this ▸ (L.pow κ).1.sub_mem hl' (h_convex_comb_3 hl)
  · obtain ⟨_, ⟨z, ⟨hz₀, hz⟩, rfl⟩, l, hl, rfl⟩ := submodule_sup_mem_iff.1 h
    obtain ⟨hy, hy'⟩ := mem_sub_sup.1 hz₀
    refine ⟨submodule_sup_mem_iff.2 ⟨_, ⟨_, hy, rfl⟩, l, hl, by simp [matrix_toLin_fromCols]⟩, mem_sub_comap.2 <|
      submodule_sup_mem_iff.2 ⟨_, ⟨_, hy', rfl⟩, _, (L.pow κ).1.add_mem (mem_sub_comap.1 hz) (h_convex_comb_3 hl), ?_⟩⟩
    simp only [matrix_toLin_fromCols, mulVec_mul_assoc, matrix_toLin_neg_apply, mulVec_zero_2, map_add, add_zero]
    abel

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.submodule_lattice_relation
