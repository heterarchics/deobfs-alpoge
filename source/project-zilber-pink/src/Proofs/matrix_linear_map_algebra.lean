module

public import Mathlib

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
universe u

def multiplicative_action_instance {R : Type} [CommRing R] (W : Type u) [AddCommGroup W] [Module R W] {ι κ : Type} [Fintype ι]
    (t : Matrix κ ι R) : (ι → W) →ₗ[R] (κ → W) where
  toFun x k := ∑ i, t k i • x i
  map_add' x y := by ext k; simp [Finset.sum_add_distrib]
  map_smul' c x := by ext k; simp [Finset.smul_sum, smul_comm c]
def sum_submodule {R : Type} [CommRing R] {W : Type u} [AddCommGroup W] [Module R W] {ι κ : Type}
    (A : Submodule R (ι → W)) (B : Submodule R (κ → W)) : Submodule R (ι ⊕ κ → W) :=
  A.comap (LinearMap.funLeft R W Sum.inl) ⊓ B.comap (LinearMap.funLeft R W Sum.inr)

section Calculus
variable {R : Type} [CommRing R] {W : Type u} [AddCommGroup W] [Module R W] {ι κ μ ι' κ' : Type}

theorem mulVec_apply_x [Fintype ι] (t : Matrix κ ι R) (x : ι → W) (k : κ) :
    multiplicative_action_instance W t x k = ∑ i, t k i • x i := rfl
theorem group_action_mul_compat_group_action_lie_algebra [Fintype ι] [Fintype κ] (s : Matrix μ κ R) (t : Matrix κ ι R) :
    multiplicative_action_instance W (s * t) = multiplicative_action_instance W s ∘ₗ multiplicative_action_instance W t := by
  ext x k
  simp only [mulVec_apply_x, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, mul_smul,
    LinearMap.comp_apply]
  exact Finset.sum_comm
theorem witt_matrix_action_mul [Fintype ι] [Fintype κ] (s : Matrix μ κ R) (t : Matrix κ ι R) (x : ι → W) :
    multiplicative_action_instance W s (multiplicative_action_instance W t x) = multiplicative_action_instance W (s * t) x := by
  rw [group_action_mul_compat_group_action_lie_algebra]; rfl
@[simp] theorem group_action_identity_group_action_lie_algebra_3 [Fintype ι] [DecidableEq ι] :
    multiplicative_action_instance W (1 : Matrix ι ι R) = LinearMap.id := by
  ext x k; simp [mulVec_apply_x, Matrix.one_apply]
@[simp] theorem matrix_to_linear_map_zero [Fintype ι] : multiplicative_action_instance W (0 : Matrix κ ι R) = 0 := by
  ext x k; simp [mulVec_apply_x]
theorem matrix_to_linear_map_add [Fintype ι] (s t : Matrix κ ι R) : multiplicative_action_instance W (s + t) = multiplicative_action_instance W s + multiplicative_action_instance W t := by
  ext x k; simp [mulVec_apply_x, add_smul, Finset.sum_add_distrib]
theorem group_action_neg_invariant_group_action_lie_algebra [Fintype ι] (t : Matrix κ ι R) : multiplicative_action_instance W (-t) = -multiplicative_action_instance W t := by
  ext x k; simp [mulVec_apply_x, neg_smul]
theorem matrix_to_linear_map_sub [Fintype ι] (s t : Matrix κ ι R) : multiplicative_action_instance W (s - t) = multiplicative_action_instance W s - multiplicative_action_instance W t := by
  ext x k; simp [mulVec_apply_x, sub_smul]
theorem matrix_to_linear_map_smul [Fintype ι] (c : R) (t : Matrix κ ι R) : multiplicative_action_instance W (c • t) = c • multiplicative_action_instance W t := by
  ext x k; simp [mulVec_apply_x, mul_smul, Finset.smul_sum]
theorem graded_map_preserves_zero [Fintype ι] (x : ι → W) : multiplicative_action_instance W (0 : Matrix κ ι R) x = 0 := by
  simp
theorem matrix_vec_mul_add [Fintype ι] (s t : Matrix κ ι R) (x : ι → W) :
    multiplicative_action_instance W (s + t) x = multiplicative_action_instance W s x + multiplicative_action_instance W t x := by
  rw [matrix_to_linear_map_add]; rfl
theorem action_neg_invariant [Fintype ι] (t : Matrix κ ι R) (x : ι → W) : multiplicative_action_instance W (-t) x = -multiplicative_action_instance W t x := by
  rw [group_action_neg_invariant_group_action_lie_algebra]; rfl
theorem matrix_vec_mul_sub [Fintype ι] (s t : Matrix κ ι R) (x : ι → W) :
    multiplicative_action_instance W (s - t) x = multiplicative_action_instance W s x - multiplicative_action_instance W t x := by
  rw [matrix_to_linear_map_sub]; rfl
theorem matrix_vec_mul_smul [Fintype ι] (c : R) (t : Matrix κ ι R) (x : ι → W) :
    multiplicative_action_instance W (c • t) x = c • multiplicative_action_instance W t x := by
  rw [matrix_to_linear_map_smul]; rfl
theorem gl_rep_one [Fintype ι] [DecidableEq ι] (x : ι → W) : multiplicative_action_instance W (1 : Matrix ι ι R) x = x := by
  simp
theorem action_composition_group_action_height_bounds_2 [Fintype ι] [Fintype κ] (s : Matrix μ κ R) (t : Matrix κ ι R) (x : ι → W) :
    multiplicative_action_instance W (s * t) x = multiplicative_action_instance W s (multiplicative_action_instance W t x) := by
  rw [group_action_mul_compat_group_action_lie_algebra]; rfl
theorem matrix_toLin_fromRows [Fintype ι] (s : Matrix κ ι R) (t : Matrix κ' ι R) (x : ι → W) :
    multiplicative_action_instance W (Matrix.fromRows s t) x = Sum.elim (multiplicative_action_instance W s x) (multiplicative_action_instance W t x) := by
  funext k; cases k <;> simp [mulVec_apply_x]
theorem matrix_vec_mul_fromCols [Fintype ι] [Fintype ι'] (s : Matrix κ ι R) (t : Matrix κ ι' R)
    (x : ι ⊕ ι' → W) :
    multiplicative_action_instance W (Matrix.fromCols s t) x = multiplicative_action_instance W s (fun i => x (.inl i)) +
      multiplicative_action_instance W t fun k => x (.inr k) := by
  funext k; simp [mulVec_apply_x, Fintype.sum_sum_type]
theorem block_diag_matrix_vec [Fintype ι] [Fintype ι'] (a : Matrix κ ι R) (b : Matrix κ ι' R)
    (c : Matrix κ' ι R)
    (d : Matrix κ' ι' R) (x : ι ⊕ ι' → W) : multiplicative_action_instance W (Matrix.fromBlocks a b c d) x =
      Sum.elim (multiplicative_action_instance W a (fun i => x (.inl i)) + multiplicative_action_instance W b fun k => x (.inr k))
        (multiplicative_action_instance W c (fun i => x (.inl i)) + multiplicative_action_instance W d fun k => x (.inr k)) := by
  funext k; cases k <;> simp [mulVec_apply_x, Fintype.sum_sum_type]
theorem matrix_vec_mul_submatrix [Fintype ι] [Fintype ι'] (t : Matrix κ ι R) (f : κ' → κ) (e : ι' ≃ ι)
    (x : ι' → W) :
    multiplicative_action_instance W (t.submatrix f e) x = multiplicative_action_instance W t (x ∘ e.symm) ∘ f := by
  funext k
  exact Fintype.sum_equiv e _ _ fun i => by simp
open Classical in
def ite_choice (R : Type) [CommRing R] (f : κ → ι) : Matrix κ ι R := fun k i => if i = f k then 1 else 0
@[simp] theorem diagonal_matrix_eq_funLeft [Fintype ι] (f : κ → ι) : multiplicative_action_instance W (ite_choice R f) = LinearMap.funLeft R W f := by
  ext x k
  simp [mulVec_apply_x, ite_choice]
  exact (Finset.sum_eq_single (f k) (fun i _ h => if_neg h) (by simp)).trans (if_pos rfl)
theorem reindex_map_apply_eq_comp [Fintype ι] (f : κ → ι) (x : ι → W) : multiplicative_action_instance W (ite_choice R f) x = x ∘ f := by
  rw [diagonal_matrix_eq_funLeft]; rfl
theorem diagonal_matrix_mul [Fintype κ] (g : μ → κ) (f : κ → ι) : ite_choice R g * ite_choice R f = ite_choice R (f ∘ g) := by
  ext k i
  simp only [ite_choice, Matrix.mul_apply, ite_mul, one_mul, zero_mul]
  exact (Finset.sum_eq_single (g k) (fun j _ h => if_neg h) (by simp)).trans (if_pos rfl)
theorem diagonal_matrix_id [DecidableEq ι] : ite_choice R (id : ι → ι) = 1 := by
  ext i j
  by_cases h : i = j
  · subst h; simp [ite_choice]
  · simp [ite_choice, Matrix.one_apply, h, Ne.symm h]
theorem diagonal_matrix_map {S : Type} [CommRing S] (φ : R →+* S) (f : κ → ι) : (ite_choice R f).map φ = ite_choice S f := by
  ext k i; by_cases h : i = f k <;> simp [ite_choice, h]
theorem sum_mem_iff_inl_inr {A : Submodule R (ι → W)} {B : Submodule R (κ → W)} {x : ι ⊕ κ → W} :
    x ∈ sum_submodule A B ↔ (fun i => x (.inl i)) ∈ A ∧ (fun k => x (.inr k)) ∈ B := Iff.rfl
end Calculus

end entropy_decomposition_determinant
