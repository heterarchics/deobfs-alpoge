module

public import Proofs.polynomial_shift_coefficient_matrix
public import Proofs.iterative_submodule_telescoping
public import Proofs.cyclotomic_padic_valuations
public import Proofs.padic_val_matrix_rel

@[expose] public section

noncomputable section

namespace spectral_character_approximation.arithmetic_geometry_heights.indicator_matrix_lattice_bounds

open entropy_decomposition_determinant entropy_decomposition_determinant.matroid_structure_entropy_decomposition_determinant_3 entropy_decomposition_determinant.matrix_step_filtration_foundations Matrix Polynomial

variable {A : matroid_structure_entropy_decomposition_determinant_3} {k : ℕ} (F : labeled_edge_structure A k)

namespace block_matrix_kernel_factorization

theorem mem_ker_iff_matVecMul_zero {R : Type} [CommRing R] {M : matroid_structure_entropy_decomposition_determinant_4.{0} R} {ι κ : Type} [Fintype ι] [Fintype κ]
    (r : Matrix κ ι R) (x : ι → M.W) :
    x ∈ (matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 r (⊥ : M.Sub κ)).1 ↔ base_tag_true M.W r x = 0 := by
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.mem_preimage_iff_x, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_bot_coe, Submodule.mem_bot]

theorem complementary_projection_sum_one (m : ℕ) : diagonal_low_cutoff F m + diagonal_high_cutoff F m = 1 := by
  ext p q
  simp only [diagonal_low_cutoff, diagonal_high_cutoff, Matrix.add_apply, Matrix.diagonal_apply, Matrix.one_apply]
  split_ifs <;> omega

theorem matVecMul_diagonal {R : Type} [CommRing R] {M : matroid_structure_entropy_decomposition_determinant_4.{0} R} {ι : Type} [Fintype ι] [DecidableEq ι]
    (d : ι → R) (x : ι → M.W) (q : ι) : base_tag_true M.W (Matrix.diagonal d) x q = d q • x q := by
  rw [mulVec_apply_x]
  simp [Matrix.diagonal_apply, ite_smul]

theorem matVecMul_diagonal_indicator {R : Type} [CommRing R] {M : matroid_structure_entropy_decomposition_determinant_4.{0} R} {ι : Type} [Fintype ι] [DecidableEq ι]
    (P : ι → Prop) [DecidablePred P] (x : ι → M.W) (q : ι) :
    base_tag_true M.W (Matrix.diagonal fun p => if P p then (1 : R) else 0) x q = if P q then x q else 0 := by
  rw [matVecMul_diagonal]
  split_ifs <;> simp

theorem mem_ker_of_column_map_iff_comp_zero {R : Type} [CommRing R] {M : matroid_structure_entropy_decomposition_determinant_4.{0} R} {ι κ : Type} [Fintype ι] [Fintype κ]
    (f : κ → ι) (x : ι → M.W) : x ∈ (matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (ite_choice R f) (⊥ : M.Sub κ)).1 ↔ x ∘ f = 0 := by
  rw [mem_ker_iff_matVecMul_zero, reindex_map_apply_eq_comp]

theorem matVecMul_decompose_split {R : Type} [CommRing R] {M : matroid_structure_entropy_decomposition_determinant_4.{0} R} {ι κ : Type} [Fintype ι] [DecidableEq ι]
    [Fintype κ] (l h : Matrix ι ι R) (hlh : l + h = 1) (r : Matrix κ ι R) (x : ι → M.W)
    (hl : base_tag_true M.W l x = 0) : base_tag_true M.W (r * h) x = base_tag_true M.W r x := by
  rw [tensor_action_mul]
  congr 1
  have := matrix_vec_mul_add l h x
  rw [hlh, matrix_vec_mul_one, hl, zero_add] at this
  exact this.symm

def block_diagonal_matrix_house_bound_infrastructure (b m : ℕ) : Matrix (Fin b × Fin k) (Fin b × Fin k) ℤ :=
  Matrix.of fun alg_hom_rename term_kyxtyl => if alg_hom_rename.2 = term_kyxtyl.2 then
    (((F.node_polynomial_product_step_function_and_node_energy alg_hom_rename.2).comp (Polynomial.X + Polynomial.C (F.node alg_hom_rename.2))) ^ (2 * F.pair_relation_def - m) *
      (Polynomial.X : ℤ[X]) ^ (term_kyxtyl.1 : ℕ)).coeff alg_hom_rename.1 else 0

theorem block_matrix_det_nonsingular (b m : ℕ) : (block_diagonal_matrix_house_bound_infrastructure F b m).det ≠ 0 := by
  rw [← Matrix.det_reindex_self (toLex : Fin b × Fin k ≃ Lex (Fin b × Fin k)),
    Matrix.det_of_lowerTriangular]
  · rw [Finset.prod_ne_zero_iff]
    intro i _
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, block_diagonal_matrix_house_bound_infrastructure, Matrix.of_apply, if_true,
      Polynomial.coeff_mul_X_pow', le_refl, Nat.sub_self]
    rw [cyclotomic_padic_bound.composed_polynomial_constant_coefficient F]
    exact pow_ne_zero _ (cyclotomic_padic_bound.node_weight_nonzero F _)
  · intro i j hij
    rw [OrderDual.toDual_lt_toDual] at hij
    have h := Prod.Lex.lt_iff.1 hij
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, block_diagonal_matrix_house_bound_infrastructure, Matrix.of_apply,
      Polynomial.coeff_mul_X_pow']
    split_ifs with h1 h2
    · exfalso
      rcases h with h | ⟨_, h'⟩
      · exact absurd h2 (not_le.2 (Fin.lt_def.1 h))
      · have h_coeff_eq_5 : (ofLex i).2 = (ofLex j).2 := h1
        rw [h_coeff_eq_5] at h'
        exact lt_irrefl _ h'
    · rfl
    · rfl

def box_add_at_index (b m : ℕ) (h : m + b ≤ 2 * F.pair_relation_def) (alg_hom_rename : Fin b × Fin k) : Fin (2 * F.pair_relation_def) × Fin k :=
  (⟨m + alg_hom_rename.1, by have := alg_hom_rename.1.isLt; omega⟩, alg_hom_rename.2)

theorem shift_index_injective {b m : ℕ} (h : m + b ≤ 2 * F.pair_relation_def) : Function.Injective (box_add_at_index F b m h) := by
  intro c c' he
  simp only [box_add_at_index, Prod.mk.injEq, Fin.mk.injEq] at he
  exact Prod.ext (Fin.ext (by omega)) he.2

theorem matrix_factorization {b m : ℕ} (h : m + b ≤ 2 * F.pair_relation_def) :
    polynomial_coefficient_matrix_indicator_matrix_lattice_bounds F b m = block_diagonal_matrix_house_bound_infrastructure F b m * ite_choice ℤ (box_add_at_index F b m h) := by
  classical
  ext alg_hom_rename q
  rw [Matrix.mul_apply]
  by_cases hq : ∃ term_kyxtyl, box_add_at_index F b m h term_kyxtyl = q
  · obtain ⟨term_kyxtyl, rfl⟩ := hq
    rw [Finset.sum_eq_single term_kyxtyl]
    · simp [polynomial_coefficient_matrix_indicator_matrix_lattice_bounds, block_diagonal_matrix_house_bound_infrastructure, ite_choice, box_add_at_index]
    · intro c _ hc
      simp only [ite_choice]
      rw [if_neg, mul_zero]
      intro he
      exact hc (shift_index_injective F h he.symm)
    · simp
  · rw [Finset.sum_eq_zero]
    · simp only [polynomial_coefficient_matrix_indicator_matrix_lattice_bounds, Matrix.of_apply]
      split_ifs with h1
      · rw [Polynomial.coeff_mul_X_pow', if_neg]
        intro hle
        have hj := alg_hom_rename.1.isLt
        apply hq
        refine ⟨(⟨(q.1 : ℕ) - m, by omega⟩, q.2), ?_⟩
        exact Prod.ext (Fin.ext (by simp only [box_add_at_index]; omega)) rfl
      · rfl
    · intro c _
      simp only [ite_choice]
      rw [if_neg, mul_zero]
      intro he
      exact hq ⟨c, he.symm⟩

end block_matrix_kernel_factorization

open block_matrix_kernel_factorization in
theorem lattice_bound_via_antitone (ℓ : Nat.Primes) {b : ℕ} (hb : 1 ≤ b) (h_ceil_bound_13 : b ∣ 2 * F.pair_relation_def)
    {B : ℕ → integral_element_structure A.M} (hB : Antitone B) (hfin : ∀ i, (B i).bdd_above_condition) {t : ℕ} (ht : t < 2 * F.pair_relation_def / b) :
    iterative_intersection_lifted_coefficients.Z_F_property (A.pl ℓ).T ((A.stab_preserved_under ℓ (F.product_submodule_step_function_and_node_energy b B)).map F.interpolation_matrix) (fun s => iterative_intersection_lifted_coefficients.eval_shift_matrix F b (s * b)) t ≤
      (A.stab_preserved_under ℓ (F.product_submodule_step_function_and_node_energy b B) ⊓ matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (diagonal_low_cutoff F (t * b)) ⊥).map F.interpolation_matrix := by
  classical
  have hX : A.stab_preserved_under ℓ (F.product_submodule_step_function_and_node_energy b B) ∈ (A.pl ℓ).T.C _ := (A.approx_dual_basis ℓ _).1.1
  induction t with
  | zero =>
    have h0 : diagonal_low_cutoff F (0 * b) = 0 := by
      ext p q
      simp [diagonal_low_cutoff, Matrix.diagonal_apply]
    rw [h0, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_zero_eq_top, inf_top_eq]
    exact le_rfl
  | succ t ih =>
    have ht' : t < 2 * F.pair_relation_def / b := by omega
    have hle : t * b + b ≤ 2 * F.pair_relation_def :=
      calc t * b + b = (t + 1) * b := (add_one_mul t b).symm
        _ ≤ 2 * F.pair_relation_def / b * b := Nat.mul_le_mul_right _ ht.le
        _ ≤ 2 * F.pair_relation_def := Nat.div_mul_le_self _ _
    rw [iterative_intersection_lifted_coefficients.Z_F_property]
    refine (inf_le_inf_right _ (ih ht')).trans ?_
    rw [← matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_inf_comap_eq, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_compose]
    refine matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_mono _ ?_
    have hZC : A.stab_preserved_under ℓ (F.product_submodule_step_function_and_node_energy b B) ⊓ matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (diagonal_low_cutoff F (t * b)) ⊥ ⊓
        matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (iterative_intersection_lifted_coefficients.eval_shift_matrix F b (t * b) * F.interpolation_matrix) ⊥ ∈ (A.pl ℓ).T.C _ :=
      (A.pl ℓ).T.inf_map_2 _ _ ((A.pl ℓ).T.inf_map_2 _ _ hX _ ((A.pl ℓ).T.bot_mem' _)) _
        ((A.pl ℓ).T.bot_mem' _)
    have ha : A.stab_preserved_under ℓ (F.product_submodule_step_function_and_node_energy b B) ⊓ matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (diagonal_low_cutoff F (t * b)) ⊥ ⊓
        matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (iterative_intersection_lifted_coefficients.eval_shift_matrix F b (t * b) * F.interpolation_matrix) ⊥ ≤
        matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (block_diagonal_matrix_house_bound_infrastructure F b (t * b) * ite_choice ℤ (box_add_at_index F b (t * b) hle)) ⊥ := by
      rw [matroid_structure_entropy_decomposition_determinant_4.Sub.le_iff_forall_b_le]
      intro x hx
      rw [matroid_structure_entropy_decomposition_determinant_4.Sub.submodule_inf_carrier, matroid_structure_entropy_decomposition_determinant_4.Sub.submodule_inf_carrier] at hx
      have hx1 := (mem_ker_iff_matVecMul_zero _ _).1 hx.1.2
      have hx2 := (mem_ker_iff_matVecMul_zero _ _).1 hx.2
      rw [mem_ker_iff_matVecMul_zero, ← matrix_factorization, ← product_identity_for_F F hle,
        matVecMul_decompose_split _ _ (complementary_projection_sum_one F (t * b)) _ x hx1]
      exact hx2
    have corollary_Q : (A.stab_preserved_under ℓ (F.product_submodule_step_function_and_node_energy b B) ⊓ matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (diagonal_low_cutoff F (t * b)) ⊥ ⊓
        matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (iterative_intersection_lifted_coefficients.eval_shift_matrix F b (t * b) * F.interpolation_matrix) ⊥).map (ite_choice ℤ (box_add_at_index F b (t * b) hle)) = ⊥ := by
      have hY := (A.pl ℓ).T.map_preserves (ite_choice ℤ (box_add_at_index F b (t * b) hle)) _ hZC
      have hk := entropy_decomposition_determinant.shifted_submodule_shift.injective_mulvec_inf_trivial A ℓ (entropy_decomposition_determinant.shifted_submodule_shift.nonsingular_matrix_mulvec_injective (block_matrix_det_nonsingular F b (t * b))) hY
      rwa [inf_eq_left.2 (matroid_structure_entropy_decomposition_determinant_4.Sub.map_le_iff_le_comap_2.2 (by rw [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_compose]; exact ha))] at hk
    have hc := matroid_structure_entropy_decomposition_determinant_4.Sub.map_le_iff_le_comap_2.1 corollary_Q.le
    refine le_inf (inf_le_left.trans inf_le_left) ?_
    rw [matroid_structure_entropy_decomposition_determinant_4.Sub.le_iff_forall_b_le]
    intro x hx
    have hx' := hx
    rw [matroid_structure_entropy_decomposition_determinant_4.Sub.submodule_inf_carrier, matroid_structure_entropy_decomposition_determinant_4.Sub.submodule_inf_carrier] at hx'
    have hx1 := (mem_ker_iff_matVecMul_zero _ _).1 hx'.1.2
    have hx3 := (mem_ker_of_column_map_iff_comp_zero _ x).1 (matroid_structure_entropy_decomposition_determinant_4.Sub.le_iff_forall_b_le.1 hc hx)
    rw [mem_ker_iff_matVecMul_zero]
    funext q
    unfold diagonal_low_cutoff
    simp only [matVecMul_diagonal_indicator, Pi.zero_apply]
    split_ifs with hq
    · by_cases hq' : (q.1 : ℕ) < t * b
      · have := congrFun hx1 q
        unfold diagonal_low_cutoff at this
        simp only [matVecMul_diagonal_indicator, if_pos hq', Pi.zero_apply] at this
        exact this
      · have norm_inv_two_rat_le_one : (q.1 : ℕ) < t * b + b := by rwa [add_one_mul] at hq
        have e : box_add_at_index F b (t * b) hle (⟨(q.1     : ℕ) - t * b, by omega⟩, q.2) = q :=
          Prod.ext (Fin.ext (by simp only [box_add_at_index]; omega)) rfl
        have := congrFun hx3 (⟨(q.1 : ℕ) - t * b,   by omega⟩, q.2)
        rw [Function.comp_apply, e] at this
        exact this
    · rfl

end spectral_character_approximation.arithmetic_geometry_heights.indicator_matrix_lattice_bounds
