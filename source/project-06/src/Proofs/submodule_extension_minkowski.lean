import Proofs.scalar_extension_lattices
import Proofs.block_diag_matrix_rank

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant NumberField Module

private def block_diagonal_basis_matrix {𝔽 n : Type} [Field 𝔽] [Algebra ℚ 𝔽] (b : Basis n ℚ 𝔽) (ι : Type) [DecidableEq ι] :
    Matrix ι (ι × n) 𝔽 :=
  Matrix.of fun i p => if i = p.1 then b p.2 else 0

private theorem left_mul_matrix_algebra_map {𝔽 n ι κ : Type} [Field 𝔽] [Algebra ℚ 𝔽] [Fintype n] [DecidableEq n]
    (b : Basis n ℚ 𝔽) (t : Matrix κ ι ℚ) :
    left_mul_matrix_block_algebraic_number_theory_minkowski_2 b (t.map (algebraMap ℚ 𝔽)) = Matrix.blockDiagonal fun _ : n => t :=
  galois_correspondence_rank.blockExpand_map_algebraMap_eq_blockDiagonal b t

private theorem block_diag_sub_module_map {M : finite_strict_complete_distance.{0} ℚ} {ι κ J : Type} [Fintype ι] [Fintype κ] [Fintype J] [DecidableEq J]
    (t : Matrix κ ι ℚ) (B : M.Sub κ) :
    (matroid_structure_entropy_decomposition_determinant_2.Sub.Sub_prod fun _ : J => B).reindex_T (Matrix.blockDiagonal fun _ : J => t) = matroid_structure_entropy_decomposition_determinant_2.Sub.Sub_prod fun _ : J => B.reindex_T t :=
  matroid_structure_entropy_decomposition_determinant_2.Sub.ext fun x => by simp only [matroid_structure_entropy_decomposition_determinant_2.Sub.mem_sub_comap, matroid_structure_entropy_decomposition_determinant_2.Sub.mem_sub_iSup, galois_correspondence_rank.blockDiagonal_col]

namespace filter_extension_data
variable {A : adelic_structure} {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}
  (E : filter_extension_data A.toadmissible_structure_entropy_decomposition_determinant 𝔽 ω)

private theorem flat_index_cardinality : (0 : ℝ) < Fintype.card (Fin (finrank ℚ 𝔽)) := by
  rw [Fintype.card_fin]; exact_mod_cast Module.finrank_pos

private theorem e_le_iff_sub_le {ι : Type} [Fintype ι] {S T : E.B.M.Sub ι} : E.st.e ι S ≤ E.st.e ι T ↔ S ≤ T := by
  refine ⟨fun h => ?_, fun h => OrderHomClass.mono (E.st.e ι) h⟩
  have h1 : E.st.e ι (S ⊓ T) = E.st.e ι S := by rw [map_inf, inf_eq_left.2 h]
  have h2 : finite_strict_complete_distance.log_cubed_bound (S ⊓ T) = finite_strict_complete_distance.log_cubed_bound S := by
    have h3 := congrArg finite_strict_complete_distance.log_cubed_bound h1
    rw [E.st.log_cubed_bound, E.st.log_cubed_bound] at h3
    exact mul_left_cancel₀ flat_index_cardinality.ne' h3
  exact inf_eq_left.1 (inf_le_left.eq_of_not_lt fun hlt => (finite_strict_complete_distance.val_strictMono_x hlt).ne h2)

private theorem e_injective {ι : Type} [Fintype ι] : Function.Injective (E.st.e ι) := fun _ _ h =>
  le_antisymm (E.e_le_iff_sub_le.1 h.le) (E.e_le_iff_sub_le.1 h.ge)

private theorem ext_bot_eq_bot {ι : Type} [Fintype ι] : E.ext ι ⊥ = ⊥ :=
  E.e_injective (by rw [map_bot (E.st.e ι), E.poly_eq_of_sum_type]; exact matroid_structure_entropy_decomposition_determinant_2.Sub.submodule_iinf_bot)

private theorem ext_inf_eq_inf {ι : Type} [Fintype ι] (U V : A.M.Sub ι) : E.ext ι (U ⊓ V) = E.ext ι U ⊓ E.ext ι V :=
  E.e_injective (by rw [map_inf (E.st.e ι), E.poly_eq_of_sum_type, E.poly_eq_of_sum_type, E.poly_eq_of_sum_type]; exact matroid_structure_entropy_decomposition_determinant_2.Sub.submodule_iinf_inf_distrib (fun _ => U) fun _ => V)

private theorem ext_sup_eq_sup {ι : Type} [Fintype ι] (U V : A.M.Sub ι) : E.ext ι (U ⊔ V) = E.ext ι U ⊔ E.ext ι V :=
  E.e_injective (by rw [map_sup (E.st.e ι), E.poly_eq_of_sum_type, E.poly_eq_of_sum_type, E.poly_eq_of_sum_type]; exact matroid_structure_entropy_decomposition_determinant_2.Sub.sub_sup_sup_commute (fun _ => U) fun _ => V)

private theorem ext_map_matrix_commute {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℚ) (U : A.M.Sub ι) :
    E.ext κ (U.map t) = (E.ext ι U).map (t.map (algebraMap ℚ 𝔽)) :=
  E.e_injective (by rw [E.st.map, E.poly_eq_of_sum_type, E.poly_eq_of_sum_type, left_mul_matrix_algebra_map, galois_correspondence_rank.blockDiag_map_submodule])

private theorem ext_preimage_matrix_commute {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℚ) (U : A.M.Sub κ) :
    E.ext ι (U.reindex_T t) = (E.ext κ U).reindex_T (t.map (algebraMap ℚ 𝔽)) :=
  E.e_injective (by rw [E.st.comap, E.poly_eq_of_sum_type, E.poly_eq_of_sum_type, left_mul_matrix_algebra_map, block_diag_sub_module_map])

private theorem ext_preserves_dim {ι : Type} [Fintype ι] (U : A.M.Sub ι) : finite_strict_complete_distance.log_cubed_bound (E.ext ι U) = finite_strict_complete_distance.log_cubed_bound U := by
  have h := E.st.log_cubed_bound (E.ext ι U)
  rw [E.poly_eq_of_sum_type, finite_strict_complete_distance.entropy_pi_eq_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  exact (mul_left_cancel₀ flat_index_cardinality.ne' h).symm

private theorem ext_preserves_pairing_submodule_extension_transfer {ι : Type} [Fintype ι] (U V : A.M.Sub ι) : valued_lattice.join_meet_val_diff (E.ext ι U) (E.ext ι V) = valued_lattice.join_meet_val_diff U V := by
  rw [valued_lattice.join_meet_val_diff, valued_lattice.join_meet_val_diff, ← E.ext_sup_eq_sup, ← E.ext_inf_eq_inf, finite_strict_complete_distance.val_unfold, finite_strict_complete_distance.val_unfold, finite_strict_complete_distance.val_unfold,
    finite_strict_complete_distance.val_unfold, E.ext_preserves_dim, E.ext_preserves_dim]

private theorem scalar_map_le_self {ι : Type} [Fintype ι] [DecidableEq ι] (c : 𝔽) (S : E.B.M.Sub ι) :
    S.map (c • (1 : Matrix ι ι 𝔽)) ≤ S := by
  rintro _ ⟨x, hx, rfl⟩
  rw [matrix_toLin_smul_apply, mulVec_one_x]
  exact S.1.smul_mem c hx

private theorem basis_repr_product_identity {n : Type} [Fintype n] [DecidableEq n] (b : Basis n ℚ 𝔽) (j k : n) :
    ∑ m, b.repr 1 m * b.repr (b j * b m) k = if j = k then 1 else 0 := by
  have h : ∑ m, b.repr 1 m • (b j * b m) = b j := by
    simp_rw [← mul_smul_comm, ← Finset.mul_sum, b.sum_repr, mul_one]
  have h2 := congrArg (fun y => b.repr y k) h
  simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply, smul_eq_mul,
    b.repr_self, Finsupp.single_apply] at h2
  exact h2

private theorem ext_st_roundtrip {ι : Type} [Fintype ι] [DecidableEq ι] (S : E.B.M.Sub ι) :
    (E.ext _ (E.st.e ι S)).map (block_diagonal_basis_matrix E.b ι) = S := by
  refine E.e_injective ?_
  rw [E.st.map, E.poly_eq_of_sum_type]
  refine le_antisymm ?_ fun x hx => ?_
  · rintro _ ⟨v, boolean_component_weight, rfl⟩
    have key : entropy_decomposition_determinant.base_tag_true A.M.W (left_mul_matrix_block_algebraic_number_theory_minkowski_2 E.b (block_diagonal_basis_matrix E.b ι)) v =
        ∑ m, entropy_decomposition_determinant.base_tag_true A.M.W (left_mul_matrix_block_algebraic_number_theory_minkowski_2 E.b (E.b m • (1 : Matrix ι ι 𝔽))) fun p => v (p, m) := by
      funext ⟨i, k⟩
      simp only [mulVec_apply_x, Finset.sum_apply, left_mul_matrix_block_algebraic_number_theory_minkowski_2, block_diagonal_basis_matrix, Matrix.of_apply, Matrix.smul_apply,
        Matrix.one_apply, Algebra.leftMulMatrix_eq_repr_mul, Fintype.sum_prod_type]
      simp only [smul_eq_mul, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, map_zero, Finsupp.coe_zero, Pi.zero_apply,
        zero_smul, apply_ite (fun y : 𝔽 => E.b.repr y k), ite_smul, Finset.sum_ite_irrel, Finset.sum_const_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [mul_comm]
    rw [key]
    refine (E.st.e ι S).1.sum_mem fun m _ => ?_
    have hle : (E.st.e ι S).map (left_mul_matrix_block_algebraic_number_theory_minkowski_2 E.b (E.b m • (1 : Matrix ι ι 𝔽))) ≤ E.st.e ι S := by
      rw [← E.st.map]; exact OrderHomClass.mono _ (E.scalar_map_le_self _ S)
    exact hle ⟨_, matroid_structure_entropy_decomposition_determinant_2.Sub.mem_sub_iSup.1 boolean_component_weight m, rfl⟩
  · refine ⟨fun q => E.b.repr 1 q.2 • x q.1, matroid_structure_entropy_decomposition_determinant_2.Sub.mem_sub_iSup.2 fun m => (E.st.e ι S).1.smul_mem (E.b.repr 1 m) hx, ?_⟩
    funext ⟨i, k⟩
    simp only [mulVec_apply_x, left_mul_matrix_block_algebraic_number_theory_minkowski_2, block_diagonal_basis_matrix, Matrix.of_apply, Algebra.leftMulMatrix_eq_repr_mul, Fintype.sum_prod_type]
    simp only [ite_mul, zero_mul, map_zero, Finsupp.coe_zero, Pi.zero_apply, zero_smul,
      apply_ite (fun y : 𝔽 => E.b.repr y k), ite_smul, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true, smul_smul, ← Finset.sum_smul]
    simp only [mul_comm _ (E.b.repr 1 _), basis_repr_product_identity, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]

private theorem free_implies_ext_free {ι : Type} [Fintype ι] {S : E.B.M.Sub ι} (h : matroid_structure_entropy_decomposition_determinant_2.sub_module_closure_inductive E.B.step_family ι S) :
    matroid_structure_entropy_decomposition_determinant_2.sub_module_closure_inductive A.step_family (ι × Fin (finrank ℚ 𝔽)) (E.st.e ι S) := by
  induction h with
  | gen hU =>
    obtain ⟨x, a, hx, rfl⟩ := hU
    rw [E.step, E.poly_eq_of_sum_type]
    exact matroid_structure_entropy_decomposition_determinant_2.sub_module_closure_inductive.Sub_prod fun _ => matroid_structure_entropy_decomposition_determinant_2.sub_module_closure_inductive.gen ⟨x, a, hx, rfl⟩
  | bot => rw [map_bot]; exact matroid_structure_entropy_decomposition_determinant_2.sub_module_closure_inductive.bot _
  | inf _ _ a b => rw [map_inf]; exact a.inf b
  | sup _ _ a b => rw [map_sup]; exact a.sup b
  | map t _ a => rw [E.st.map]; exact a.map _
  | comap t _ a => rw [E.st.comap]; exact a.comap _

private theorem ext_free_implies_free {ι : Type} [Fintype ι] {U : A.M.Sub ι} (h : matroid_structure_entropy_decomposition_determinant_2.sub_module_closure_inductive A.step_family ι U) :
    matroid_structure_entropy_decomposition_determinant_2.sub_module_closure_inductive E.B.step_family ι (E.ext ι U) := by
  induction h with
  | gen hU =>
    obtain ⟨x, a, hx, rfl⟩ := hU
    rw [← E.step]
    exact matroid_structure_entropy_decomposition_determinant_2.sub_module_closure_inductive.gen ⟨x, a, hx, rfl⟩
  | bot => rw [E.ext_bot_eq_bot]; exact matroid_structure_entropy_decomposition_determinant_2.sub_module_closure_inductive.bot _
  | inf _ _ a b => rw [E.ext_inf_eq_inf]; exact a.inf b
  | sup _ _ a b => rw [E.ext_sup_eq_sup]; exact a.sup b
  | map t _ a => rw [E.ext_map_matrix_commute]; exact a.map _
  | comap t _ a => rw [E.ext_preimage_matrix_commute]; exact a.comap _

private theorem exists_approximate_subcover {ι : Type} [Fintype ι] (S : E.B.M.Sub ι) (ε : ℝ) (hε : 0 < ε) :
    ∃ S', matroid_structure_entropy_decomposition_determinant_2.sub_module_closure_inductive E.B.step_family ι S' ∧ valued_lattice.join_meet_val_diff S S' < ε := by
  classical
  obtain ⟨Y, hY, hd⟩ := A.dense _ (E.st.e ι S) ε hε
  refine ⟨(E.ext _ Y).map (block_diagonal_basis_matrix E.b ι), (E.ext_free_implies_free hY).map _, ?_⟩
  calc valued_lattice.join_meet_val_diff S ((E.ext _ Y).map (block_diagonal_basis_matrix E.b ι))
      = valued_lattice.join_meet_val_diff ((E.ext _ (E.st.e ι S)).map (block_diagonal_basis_matrix E.b ι)) ((E.ext _ Y).map (block_diagonal_basis_matrix E.b ι)) := by
        rw [E.ext_st_roundtrip]
    _ ≤ valued_lattice.join_meet_val_diff (E.ext _ (E.st.e ι S)) (E.ext _ Y) := finite_strict_complete_distance.rel_map_le_matroid_filtration_valuation _ _ _
    _ = valued_lattice.join_meet_val_diff (E.st.e ι S) Y := E.ext_preserves_pairing_submodule_extension_transfer _ _
    _ < ε := hd

end filter_extension_data

theorem existence_of_base_change_algebraic_number_theory_minkowski_3 : existence_of_base_change_algebraic_number_theory_minkowski_2 := fun _ _ _ _ _ E =>
  ⟨fun _ _ _ h => E.free_implies_ext_free h, fun _ _ _ h => E.ext_free_implies_free h, fun _ _ S ε hε => E.exists_approximate_subcover S ε hε⟩

end bounded_height_framework.algebraic_number_theory_minkowski
