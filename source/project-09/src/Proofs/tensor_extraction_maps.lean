module

public import Proofs.block_diag_matrix_rank

@[expose] public section

open scoped BigOperators TensorProduct
open Filter
noncomputable section
namespace entropy_decomposition_determinant.galois_correspondence_rank
universe u

variable {K K' F : Type} [Field K] [Field K'] [Field F] [Algebra K K'] [Algebra K F] [Algebra F K']
  [IsScalarTower K F K'] {W : Type u} [AddCommGroup W] [Module K W] {n ι κ : Type} [Fintype n] [DecidableEq n]

def mv_polynomial_var_image (l : K' →ₗ[K] K) : K' ⊗[K] W →ₗ[K] W := (TensorProduct.lid K W).toLinearMap ∘ₗ l.rTensor W

@[simp] theorem tensor_lsmul_equiv_apply (l : K' →ₗ[K] K) (a : K') (w : W) : mv_polynomial_var_image l (a ⊗ₜ[K] w) = l a • w := by simp [mv_polynomial_var_image]

theorem smul_component (l : K' →ₗ[K] K) (c : K') (y : K' ⊗[K] W) :
    mv_polynomial_var_image l (c • y) = mv_polynomial_var_image (l ∘ₗ LinearMap.mulLeft K c) y := by
  induction y with
  | add y z hy hz => simp [hy, hz]
  | tmul a w => simp [TensorProduct.smul_tmul']

def multiset_nil (K' : Type) [Field K'] [Algebra K K'] (x : ι → W) : ι → K' ⊗[K] W := fun i => 1 ⊗ₜ x i

def inj (K' : Type) [Field K'] [Algebra K K'] [Algebra F K'] (b : Module.Basis n K F) (x : ι × n → W) :
    ι → K' ⊗[K] W := fun i => ∑ l, algebraMap F K' (b l) ⊗ₜ x (i, l)

def submodule_x (b : Module.Basis n K F) (π : K' →ₗ[F] F) (l : n) : K' →ₗ[K] K := b.coord l ∘ₗ π.restrictScalars K

def tensor_extraction (b : Module.Basis n K F) (π : K' →ₗ[F] F) (y : ι → K' ⊗[K] W) : ι × n → W :=
  fun p => mv_polynomial_var_image (submodule_x b π p.2) (y p.1)

variable (b : Module.Basis n K F) (π : K' →ₗ[F] F)

omit [Fintype n] [DecidableEq n] in
@[simp] theorem coord_comp_apply (l : n) (a : K') : submodule_x b π l a = b.repr (π a) l := rfl

omit [IsScalarTower K F K'] [DecidableEq n] in
theorem basis_injection_additive_galois_correspondence_rank_2 (x x' : ι × n → W) : inj K' b (x + x') = inj K' b x + inj K' b x' := by
  funext i
  simp [inj, TensorProduct.tmul_add, Finset.sum_add_distrib]

omit [IsScalarTower K F K'] [DecidableEq n] in
theorem basis_injection_zero_galois_correspondence_rank_2 : inj K' b (0 : ι × n → W) = 0 := by
  funext i
  simp [inj]

omit [Fintype n] [DecidableEq n] in
theorem tensor_extraction_additive (y y' : ι → K' ⊗[K] W) : tensor_extraction b π (y + y') = tensor_extraction b π y + tensor_extraction b π y' := by
  funext p
  simp [tensor_extraction]

omit [Fintype n] [DecidableEq n] in
theorem tensor_extraction_zero : tensor_extraction b π (0 : ι → K' ⊗[K] W) = 0 := by
  funext p
  simp [tensor_extraction]

omit [IsScalarTower K F K'] [DecidableEq n] in
theorem basis_injection_expand_galois_correspondence_rank_2 (x : ι × n → W) : inj K' b x = ∑ l, algebraMap F K' (b l) • multiset_nil (K := K) K' fun i => x (i, l) := by
  funext i
  simp [inj, multiset_nil, TensorProduct.smul_tmul', Algebra.smul_def]

def block_diagonal_basis_matrix (b : Module.Basis n K F) (ι : Type) [DecidableEq ι] : Matrix ι (ι × n) F :=
  Matrix.of fun i p => if i = p.1 then b p.2 else 0

omit [IsScalarTower K F K'] [DecidableEq n] in
theorem matrix_mul_inj_equals_inj [Fintype ι] [DecidableEq ι] (x : ι × n → W) :
    base_tag_true (K' ⊗[K] W) ((block_diagonal_basis_matrix b ι).map (algebraMap F K')) (multiset_nil K' x) = inj K' b x := by
  funext i
  simp [mulVec_apply_x, block_diagonal_basis_matrix, multiset_nil, inj, Fintype.sum_prod_type, apply_ite (algebraMap F K'), TensorProduct.smul_tmul',
    Algebra.smul_def]

omit [DecidableEq n] in
theorem basis_repr_tensor_identity_galois_correspondence_rank_2 (s : F) (w : W) :
    ∑ l, algebraMap F K' (b l) ⊗ₜ[K] (b.repr s l • w) = algebraMap F K' s ⊗ₜ[K] w := by
  conv_rhs => rw [← b.sum_repr s, map_sum, TensorProduct.sum_tmul]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← TensorProduct.smul_tmul, Algebra.smul_def, Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply]

theorem matrix_inj_commute [Fintype ι] (t : Matrix κ ι F) (x : ι × n → W) :
    inj K' b (base_tag_true W (blockExpand b t) x) = base_tag_true (K' ⊗[K] W) (t.map (algebraMap F K')) (inj K' b x) := by
  funext k
  simp only [inj, mulVec_apply_x, blockExpand_entry, TensorProduct.tmul_sum, Fintype.sum_prod_type, Matrix.map_apply,
    Finset.smul_sum, TensorProduct.smul_tmul', smul_eq_mul, ← map_mul, ← basis_repr_tensor_identity_galois_correspondence_rank_2 b (t k _ * _)]
  exact Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_comm)

theorem coord_comp_algebraMap_expand (s : F) (y : K' ⊗[K] W) (l : n) :
    mv_polynomial_var_image (submodule_x b π l) (algebraMap F K' s • y) = ∑ m, Algebra.leftMulMatrix b s l m • mv_polynomial_var_image (submodule_x b π m) y := by
  induction y with
  | add y z hy hz => simp only [smul_add, map_add, hy, hz, Finset.sum_add_distrib]
  | tmul a w =>
    simp only [TensorProduct.smul_tmul', tensor_lsmul_equiv_apply, coord_comp_apply, algebraMap_smul, map_smul, smul_smul,
      ← Finset.sum_smul, smul_eq_mul]
    rw [← Algebra.leftMulMatrix_mulVec_repr]
    rfl

theorem tensor_matrix_map_commute [Fintype ι] (t : Matrix κ ι F) (y : ι → K' ⊗[K] W) :
    tensor_extraction b π (base_tag_true (K' ⊗[K] W) (t.map (algebraMap F K')) y) = base_tag_true W (blockExpand b t) (tensor_extraction b π y) := by
  funext p
  simp only [tensor_extraction, mulVec_apply_x, map_sum, Matrix.map_apply, coord_comp_algebraMap_expand, blockExpand, Matrix.of_apply,
    Fintype.sum_prod_type]

theorem inj_left_inverse_of_pi_one (h : π 1 = 1) (x : ι × n → W) : tensor_extraction b π (inj K' b x) = x := by
  funext p
  have e : ∀ s : F, π (algebraMap F K' s) = s := fun s => by
    rw [Algebra.algebraMap_eq_smul_one, map_smul, h, smul_eq_mul, mul_one]
  simp [tensor_extraction, inj, e, Finsupp.single_apply]

theorem exists_unital_linear_map_to_base_galois_correspondence_rank_2 (F K' : Type) [Field F] [Field K'] [Algebra F K'] : ∃ π : K' →ₗ[F] F, π 1 = 1 :=
  Module.Projective.exists_dual_eq_one F (one_ne_zero : (1 : K') ≠ 0)

omit [DecidableEq n] in
theorem basis_tensor_expansion_converges {J : Type} (c : Module.Basis J F K') (y : K' ⊗[K] W) : ∀ᶠ s : Finset J in atTop,
    ∑ j ∈ s, c j • ∑ l, algebraMap F K' (b l) ⊗ₜ[K] mv_polynomial_var_image (submodule_x b (c.coord j) l) y = y := by
  induction y with
  | add y z hy hz =>
    filter_upwards [hy, hz] with s e e'
    simp only [map_add, TensorProduct.tmul_add, Finset.sum_add_distrib, smul_add, e, e']
  | tmul a w =>
    filter_upwards [eventually_ge_atTop (c.repr a).support] with s hs
    simp only [tensor_lsmul_equiv_apply, coord_comp_apply, basis_repr_tensor_identity_galois_correspondence_rank_2, TensorProduct.smul_tmul', ← TensorProduct.sum_tmul]
    congr 1
    conv_rhs => rw [← c.linearCombination_repr a, Finsupp.linearCombination_apply,
      Finsupp.sum_of_support_subset _ hs _ (by simp)]
    simp [Algebra.smul_def, mul_comm]

omit [DecidableEq n] in
theorem submodule_membership_via_projections_galois_correspondence_rank [Finite ι] {S : Submodule K' (ι → K' ⊗[K] W)} {y : ι → K' ⊗[K] W}
    (h : ∀ π : K' →ₗ[F] F, inj K' b (tensor_extraction b π y) ∈ S) : y ∈ S := by
  let c := Module.Basis.ofVectorSpace F K'
  obtain ⟨s, hs⟩ := (eventually_all.2 fun i => basis_tensor_expansion_converges b c (y i)).exists
  have e : ∑ j ∈ s, c j • inj K' b (tensor_extraction b (c.coord j) y) = y := funext fun i => by
    rw [← hs i, Finset.sum_apply]
    rfl
  rw [← e]
  exact S.sum_mem fun j _ => S.smul_mem _ (h _)

end entropy_decomposition_determinant.galois_correspondence_rank
