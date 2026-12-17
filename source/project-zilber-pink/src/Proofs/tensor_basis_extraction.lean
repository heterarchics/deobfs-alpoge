module

public import Proofs.block_diag_submodule_rank

@[expose] public section

open scoped BigOperators TensorProduct
open Filter
noncomputable section
namespace entropy_decomposition_determinant.galois_correspondence_rank
universe u

variable {K K' F : Type} [Field K] [Field K'] [Field F] [Algebra K K'] [Algebra K F] [Algebra F K']
  [IsScalarTower K F K'] {W : Type u} [AddCommGroup W] [Module K W] {n ι κ : Type} [Fintype n]
  [DecidableEq n]

def submodule_finite_support_basis (l : K' →ₗ[K] K) : K' ⊗[K] W →ₗ[K] W := (TensorProduct.lid K W).toLinearMap ∘ₗ l.rTensor W

@[simp] theorem tensor_eval_apply (l : K' →ₗ[K] K) (a : K') (w : W) : submodule_finite_support_basis l (a ⊗ₜ[K] w) = l a • w := by
  simp [submodule_finite_support_basis]

theorem smul_coord (l : K' →ₗ[K] K) (c : K') (y : K' ⊗[K] W) :
    submodule_finite_support_basis l (c • y) = submodule_finite_support_basis (l ∘ₗ LinearMap.mulLeft K c) y := by
  induction y using TensorProduct.inductionOn with
  | tmul a w => simp [TensorProduct.smul_tmul']
  | add y y' hy hy' => simp [smul_add, hy, hy']

def one_2 (K' : Type) [Field K'] [Algebra K K'] (x : ι → W) : ι → K' ⊗[K] W := fun i => 1 ⊗ₜ x i

def inj (K' : Type) [Field K'] [Algebra K K'] [Algebra F K'] (b : Module.Basis n K F)
    (x : ι × n → W) :
    ι → K' ⊗[K] W := fun i => ∑ l, algebraMap F K' (b l) ⊗ₜ x (i, l)

def four_point_cayley_matrix (b : Module.Basis n K F) (π : K' →ₗ[F] F) (l : n) : K' →ₗ[K] K :=
  b.coord l ∘ₗ π.restrictScalars K

def tensor_extraction (b : Module.Basis n K F) (π : K' →ₗ[F] F) (y : ι → K' ⊗[K] W) : ι × n → W :=
  fun p => submodule_finite_support_basis (four_point_cayley_matrix b π p.2) (y p.1)

variable (b : Module.Basis n K F) (π : K' →ₗ[F] F)

omit [Fintype n] [DecidableEq n] in
@[simp] theorem coord_comp_apply (l : n) (a : K') : four_point_cayley_matrix b π l a = b.repr (π a) l := rfl

omit [IsScalarTower K F K'] [DecidableEq n] in
theorem block_diagonal_submatrix_mulVec_injective (x x' : ι × n → W) : inj K' b (x + x') = inj K' b x + inj K' b x' := by
  funext i; simp [inj, TensorProduct.tmul_add, Finset.sum_add_distrib]

omit [IsScalarTower K F K'] [DecidableEq n] in
theorem basis_injection_zero_galois_correspondence_rank_3 : inj K' b (0 : ι × n → W) = 0 := by
  funext i; simp [inj]

omit [Fintype n] [DecidableEq n] in
theorem inverse_map_additive (y y' : ι → K' ⊗[K] W) : tensor_extraction b π (y + y') = tensor_extraction b π y + tensor_extraction b π y' := by
  funext p; simp [tensor_extraction]

omit [Fintype n] [DecidableEq n] in
theorem inverse_map_zero : tensor_extraction b π (0 : ι → K' ⊗[K] W) = 0 := by
  funext p; simp [tensor_extraction]

omit [IsScalarTower K F K'] [DecidableEq n] in
theorem basis_injection_expand_galois_correspondence_rank_3 (x : ι × n → W) :
    inj K' b x = ∑ l, algebraMap F K' (b l) • one_2 (K := K) K' fun i => x (i, l) := by
  funext i
  simp [inj, one_2, Finset.sum_apply, TensorProduct.smul_tmul', Algebra.algebraMap_eq_smul_one]

def block_diagonal_basis_matrix (b : Module.Basis n K F) (ι : Type) [DecidableEq ι] : Matrix ι (ι × n) F :=
  Matrix.of fun i p => if i = p.1 then b p.2 else 0

omit [IsScalarTower K F K'] [DecidableEq n] in
theorem basis_injection_via_matrix [Fintype ι] [DecidableEq ι] (x : ι × n → W) :
    multiplicative_action_instance (K' ⊗[K] W) ((block_diagonal_basis_matrix b ι).map (algebraMap F K')) (one_2 K' x) = inj K' b x := by
  funext i
  simp [mulVec_apply_x, inj, one_2, block_diagonal_basis_matrix, Fintype.sum_prod_type, apply_ite, ite_smul,
    TensorProduct.smul_tmul', Algebra.algebraMap_eq_smul_one]

omit [DecidableEq n] in
theorem basis_repr_tensor_identity_galois_correspondence_rank_3 (s : F) (w : W) :
    ∑ l, algebraMap F K' (b l) ⊗ₜ[K] (b.repr s l • w) = algebraMap F K' s ⊗ₜ[K] w := by
  conv_rhs => rw [← b.sum_repr s, map_sum, TensorProduct.sum_tmul]
  simp [TensorProduct.tmul_smul, TensorProduct.smul_tmul', Algebra.smul_def,
    IsScalarTower.algebraMap_apply K F K']

theorem basis_injection_matrix_commute [Fintype ι] (t : Matrix κ ι F) (x : ι × n → W) :
    inj K' b (multiplicative_action_instance W (blockExpand b t) x) = multiplicative_action_instance (K' ⊗[K] W) (t.map (algebraMap F K')) (inj K' b x) := by
  funext k
  simp only [inj, mulVec_apply_x, TensorProduct.tmul_sum, Matrix.map_apply, Finset.smul_sum,
    TensorProduct.smul_tmul', smul_eq_mul, ← map_mul]
  rw [Finset.sum_comm]
  simp only [basis_matrix_repr_entry, basis_repr_tensor_identity_galois_correspondence_rank_3, Fintype.sum_prod_type]

theorem coord_eval_algebra_smul (s : F) (y : K' ⊗[K] W) (l : n) :
    submodule_finite_support_basis (four_point_cayley_matrix b π l) (algebraMap F K' s • y) =
      ∑ m, Algebra.leftMulMatrix b s l m • submodule_finite_support_basis (four_point_cayley_matrix b π m) y := by
  induction y using TensorProduct.inductionOn with
  | tmul a w =>
    simp [TensorProduct.smul_tmul', ← Algebra.leftMulMatrix_mulVec_repr, Matrix.mulVec, dotProduct,
      Finset.sum_smul, smul_smul]
  | add y y' hy hy' => simp only [smul_add, map_add, hy, hy', Finset.sum_add_distrib]

theorem inverse_map_matrix_commute [Fintype ι] (t : Matrix κ ι F) (y : ι → K' ⊗[K] W) :
    tensor_extraction b π (multiplicative_action_instance (K' ⊗[K] W) (t.map (algebraMap F K')) y) = multiplicative_action_instance W (blockExpand b t) (tensor_extraction b π y) := by
  funext p
  simp only [tensor_extraction, mulVec_apply_x, map_sum, Matrix.map_apply, coord_eval_algebra_smul, Fintype.sum_prod_type]
  rfl

theorem inverse_map_left_inverse_galois_correspondence_rank (h : π 1 = 1) (x : ι × n → W) : tensor_extraction b π (inj K' b x) = x := by
  funext p
  simp [tensor_extraction, inj, Algebra.algebraMap_eq_smul_one, h, Finsupp.single_apply]

theorem exists_unital_linear_map_to_base_galois_correspondence_rank_3 (F K' : Type) [Field F] [Field K'] [Algebra F K'] :
    ∃ π : K' →ₗ[F] F, π 1 = 1 :=
  Module.Projective.exists_dual_eq_one F one_ne_zero

omit [DecidableEq n] in
theorem basis_decomposition_convergence {J : Type} (c : Module.Basis J F K') (y : K' ⊗[K] W) :
    ∀ᶠ s : Finset J in atTop,
    ∑ j ∈ s, c j • ∑ l, algebraMap F K' (b l) ⊗ₜ[K] submodule_finite_support_basis (four_point_cayley_matrix b (c.coord j) l) y = y := by
  induction y using TensorProduct.inductionOn with
  | tmul a w =>
    refine eventually_atTop.2 ⟨(c.repr a).support, fun s hs => ?_⟩
    simp only [tensor_eval_apply, coord_comp_apply, basis_repr_tensor_identity_galois_correspondence_rank_3, TensorProduct.smul_tmul', smul_eq_mul,
      ← TensorProduct.sum_tmul, Module.Basis.coord_apply]
    conv_rhs => rw [← c.linearCombination_repr a,
      Finsupp.linearCombination_apply_of_mem_supported F ((Finsupp.mem_supported F _).2 hs)]
    simp [Algebra.smul_def, mul_comm]
  | add y y' hy hy' =>
    filter_upwards [hy, hy'] with s h h'
    simp only [map_add, TensorProduct.tmul_add, Finset.sum_add_distrib, smul_add, h, h']

omit [DecidableEq n] in
theorem submodule_membership_via_injectivity [Finite ι] {S : Submodule K' (ι → K' ⊗[K] W)} {y : ι → K' ⊗[K] W}
    (h : ∀ π : K' →ₗ[F] F, inj K' b (tensor_extraction b π y) ∈ S) : y ∈ S := by
  let c := Module.Basis.ofVectorSpace F K'
  obtain ⟨s, hs⟩ := (eventually_all.2 fun i => basis_decomposition_convergence b c (y i)).exists
  convert S.sum_mem fun j (_ : j ∈ s) => S.smul_mem (c j) (h (c.coord j))
  funext i
  simpa [inj, tensor_extraction] using (hs i).symm

end entropy_decomposition_determinant.galois_correspondence_rank
