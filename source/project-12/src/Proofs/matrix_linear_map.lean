module

public import Mathlib

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
universe u

def base_tag_true {R : Type} [CommRing R] (W : Type u) [AddCommGroup W] [Module R W] {ι κ : Type} [Fintype ι]
    (t : Matrix κ ι R) : (ι → W) →ₗ[R] (κ → W) where
  toFun x k := ∑ i, t k i • x i
  map_add' x y := by ext k; simp [Finset.sum_add_distrib]
  map_smul' c x := by ext k; simp [Finset.smul_sum, smul_comm c]
def Sub_sum {R : Type} [CommRing R] {W : Type u} [AddCommGroup W] [Module R W] {ι κ : Type}
    (A : Submodule R (ι → W)) (B : Submodule R (κ → W)) : Submodule R (ι ⊕ κ → W) :=
  A.comap (LinearMap.funLeft R W Sum.inl) ⊓ B.comap (LinearMap.funLeft R W Sum.inr)

section Calculus
variable {R : Type} [CommRing R] {W : Type u} [AddCommGroup W] [Module R W] {ι κ μ ι' κ' : Type}

theorem mulVec_apply_x [Fintype ι] (t : Matrix κ ι R) (x : ι → W) (k : κ) : base_tag_true W t x k = ∑ i, t k i • x i := rfl
theorem matrix_linear_map_comp [Fintype ι] [Fintype κ] (s : Matrix μ κ R) (t : Matrix κ ι R) :
    base_tag_true W (s * t) = base_tag_true W s ∘ₗ base_tag_true W t := by
  ext1 x; funext m
  simp only [mulVec_apply_x, LinearMap.comp_apply, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, mul_smul]
  exact Finset.sum_comm
theorem matrix_apply_mul [Fintype ι] [Fintype κ] (s : Matrix μ κ R) (t : Matrix κ ι R) (x : ι → W) :
    base_tag_true W s (base_tag_true W t x) = base_tag_true W (s * t) x := by rw [matrix_linear_map_comp]; rfl
@[simp] theorem matrix_linear_map_one [Fintype ι] [DecidableEq ι] : base_tag_true W (1 : Matrix ι ι R) = LinearMap.id := by
  refine LinearMap.ext fun x => funext fun k => ?_
  simp [mulVec_apply_x, Matrix.one_apply]
@[simp] theorem matrix_linear_map_zero [Fintype ι] : base_tag_true W (0 : Matrix κ ι R) = 0 := by
  refine LinearMap.ext fun x => funext fun k => ?_
  simp [mulVec_apply_x]
theorem matrix_toLin_add [Fintype ι] (s t : Matrix κ ι R) : base_tag_true W (s + t) = base_tag_true W s + base_tag_true W t := by
  refine LinearMap.ext fun x => funext fun k => ?_
  simp [mulVec_apply_x, add_smul, Finset.sum_add_distrib]
theorem matrix_toLin_neg [Fintype ι] (t : Matrix κ ι R) : base_tag_true W (-t) = -base_tag_true W t := by
  refine LinearMap.ext fun x => funext fun k => ?_
  simp [mulVec_apply_x]
theorem matrix_toLin_sub [Fintype ι] (s t : Matrix κ ι R) : base_tag_true W (s - t) = base_tag_true W s - base_tag_true W t := by
  rw [sub_eq_add_neg, matrix_toLin_add, matrix_toLin_neg, sub_eq_add_neg]
theorem matrix_toLin_smul [Fintype ι] (c : R) (t : Matrix κ ι R) : base_tag_true W (c • t) = c • base_tag_true W t := by
  refine LinearMap.ext fun x => funext fun k => ?_
  simp [mulVec_apply_x, Finset.smul_sum, mul_smul]
theorem mulVec_zero_2 [Fintype ι] (x : ι → W) : base_tag_true W (0 : Matrix κ ι R) x = 0 := by rw [matrix_linear_map_zero]; rfl
theorem mulVec_add_2 [Fintype ι] (s t : Matrix κ ι R) (x : ι → W) : base_tag_true W (s + t) x = base_tag_true W s x + base_tag_true W t x := by
  rw [matrix_toLin_add]; rfl
theorem matrix_toLin_neg_apply [Fintype ι] (t : Matrix κ ι R) (x : ι → W) : base_tag_true W (-t) x = -base_tag_true W t x := by rw [matrix_toLin_neg]; rfl
theorem matrix_toLin_sub_apply [Fintype ι] (s t : Matrix κ ι R) (x : ι → W) : base_tag_true W (s - t) x = base_tag_true W s x - base_tag_true W t x := by
  rw [matrix_toLin_sub]; rfl
theorem matrix_toLin_smul_apply [Fintype ι] (c : R) (t : Matrix κ ι R) (x : ι → W) : base_tag_true W (c • t) x = c • base_tag_true W t x := by
  rw [matrix_toLin_smul]; rfl
theorem mulVec_one_x [Fintype ι] [DecidableEq ι] (x : ι → W) : base_tag_true W (1 : Matrix ι ι R) x = x := by rw [matrix_linear_map_one]; rfl
theorem mulVec_mul_assoc [Fintype ι] [Fintype κ] (s : Matrix μ κ R) (t : Matrix κ ι R) (x : ι → W) :
    base_tag_true W (s * t) x = base_tag_true W s (base_tag_true W t x) := (matrix_apply_mul s t x).symm
theorem matrix_toLin_fromRows [Fintype ι] (s : Matrix κ ι R) (t : Matrix κ' ι R) (x : ι → W) :
    base_tag_true W (Matrix.fromRows s t) x = Sum.elim (base_tag_true W s x) (base_tag_true W t x) := by
  funext k; cases k <;> simp [mulVec_apply_x]
theorem matrix_toLin_fromCols [Fintype ι] [Fintype ι'] (s : Matrix κ ι R) (t : Matrix κ ι' R) (x : ι ⊕ ι' → W) :
    base_tag_true W (Matrix.fromCols s t) x = base_tag_true W s (fun i => x (.inl i)) + base_tag_true W t fun k => x (.inr k) := by
  funext k; simp [mulVec_apply_x, Fintype.sum_sum_type]
theorem matrix_toLin_fromBlocks [Fintype ι] [Fintype ι'] (a : Matrix κ ι R) (b : Matrix κ ι' R) (c : Matrix κ' ι R)
    (d : Matrix κ' ι' R) (x : ι ⊕ ι' → W) : base_tag_true W (Matrix.fromBlocks a b c d) x =
      Sum.elim (base_tag_true W a (fun i => x (.inl i)) + base_tag_true W b fun k => x (.inr k))
        (base_tag_true W c (fun i => x (.inl i)) + base_tag_true W d fun k => x (.inr k)) := by
  funext k; cases k <;> simp [mulVec_apply_x, Fintype.sum_sum_type]
theorem matrix_toLin_submatrix [Fintype ι] [Fintype ι'] (t : Matrix κ ι R) (f : κ' → κ) (e : ι' ≃ ι) (x : ι' → W) :
    base_tag_true W (t.submatrix f e) x = base_tag_true W t (x ∘ e.symm) ∘ f := by
  funext k
  simp only [mulVec_apply_x, Matrix.submatrix_apply, Function.comp_apply]
  exact Fintype.sum_equiv e _ _ fun i => by simp

open Classical in
def pick_element (R : Type) [CommRing R] (f : κ → ι) : Matrix κ ι R := fun k i => if i = f k then 1 else 0
@[simp] theorem reindex_map_eq_funLeft [Fintype ι] (f : κ → ι) : base_tag_true W (pick_element R f) = LinearMap.funLeft R W f := by
  refine LinearMap.ext fun x => funext fun k => ?_
  rw [mulVec_apply_x, Finset.sum_eq_single (f k) (fun i _ h => by simp [pick_element, h]) (by simp)]
  simp [pick_element, LinearMap.funLeft_apply]
theorem reindex_map_apply_eq_comp [Fintype ι] (f : κ → ι) (x : ι → W) : base_tag_true W (pick_element R f) x = x ∘ f := by
  rw [reindex_map_eq_funLeft]; rfl
theorem reindex_mul_reindex [Fintype κ] (g : μ → κ) (f : κ → ι) : pick_element R g * pick_element R f = pick_element R (f ∘ g) := by
  ext m i
  rw [Matrix.mul_apply, Finset.sum_eq_single (g m) (fun i _ h => by simp [pick_element, h]) (by simp)]
  simp [pick_element]
theorem reindex_id_eq_one [DecidableEq ι] : pick_element R (id : ι → ι) = 1 := by
  ext i j; simp [pick_element, Matrix.one_apply, eq_comm]
theorem reindex_map_ring_hom {S : Type} [CommRing S] (φ : R →+* S) (f : κ → ι) : (pick_element R f).map φ = pick_element S f := by
  ext k i; simp [pick_element, apply_ite φ]
theorem sum_mem_iff_inl_inr {A : Submodule R (ι → W)} {B : Submodule R (κ → W)} {x : ι ⊕ κ → W} :
    x ∈ Sub_sum A B ↔ (fun i => x (.inl i)) ∈ A ∧ (fun k => x (.inr k)) ∈ B := Iff.rfl
end Calculus

end entropy_decomposition_determinant
