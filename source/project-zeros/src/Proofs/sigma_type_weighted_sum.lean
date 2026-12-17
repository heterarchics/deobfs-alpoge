module

public import Proofs.integral_matrix_bilinear

@[expose] public section

open Finset Filter Topology

namespace entropy_decomposition_determinant

set_option linter.unusedSectionVars false

variable {V V' : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)] [∀ v, Fintype (Z v)]

def singletons_iInf {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → V → Type}
    (T : ∀ i, (∀ v, X i v) → ℚ) (z : ∀ v, Σ i, X i v) : ℚ :=
  ∑ i, if h : ∀ v, (z v).1 = i then T i fun v => h v ▸ (z v).2 else 0

variable {ι : Type} [Fintype ι] [DecidableEq ι] {W : ι → V → Type}

def dependent_single_component (T : ∀ i, (∀ v, W i v) → ℚ) (i : ι) (z : ∀ v, Σ i, W i v) : ℚ :=
  if h : ∀ v, (z v).1 = i then T i fun v => h v ▸ (z v).2 else 0

theorem sigma_weighted_sum_decomposition (T : ∀ i, (∀ v, W i v) → ℚ) :
    singletons_iInf T = ∑ i, dependent_single_component T i :=
  funext fun z => by rw [Finset.sum_apply]; rfl

theorem component_sum_eval_at_constant (T : ∀ i, (∀ v, W i v) → ℚ) (i : ι) (x : ∀ v, W i v) :
    dependent_single_component T i (fun v => ⟨i, x v⟩) = T i x :=
  dif_pos fun _ => rfl

theorem nonzero_component_sum_implies_fixed_index {T : ∀ i, (∀ v, W i v) → ℚ} {i : ι} {z : ∀ v, Σ i, W i v}
    (h : dependent_single_component T i z ≠ 0) (v : V) :
    (z v).1 = i :=
  of_not_not fun boolean_component_weight => h (dif_neg fun h' => boolean_component_weight (h' v))

theorem nonzero_component_sum_in_range {T : ∀ i, (∀ v, W i v) → ℚ} {i : ι} {z : ∀ v, Σ i, W i v}
    (h : dependent_single_component T i z ≠ 0) (v : V) : z v ∈ Set.range (Sigma.mk (β := fun i => W i v) i) :=
  nonzero_component_sum_implies_fixed_index h v ▸ ⟨(z v).2, rfl⟩

theorem sigma_weighted_sum_at_constant [Nonempty V] (T : ∀ i, (∀ v, W i v) → ℚ) (i : ι) (x : ∀ v, W i v) :
    singletons_iInf T (fun v => ⟨i, x v⟩) = T i x := by
  rw [sigma_weighted_sum_decomposition, Finset.sum_apply, Fintype.sum_eq_single i, component_sum_eval_at_constant]
  exact fun _ hj => dif_neg fun h => hj (h (Classical.arbitrary V)).symm

theorem nonzero_sigma_weighted_sum_is_constant {T : ∀ i, (∀ v, W i v) → ℚ} {z : ∀ v, Σ i, W i v}
    (h : singletons_iInf T z ≠ 0) :
    ∃ (i : ι) (x : ∀ v, W i v), z = fun v => ⟨i, x v⟩ := by
  rw [sigma_weighted_sum_decomposition, Finset.sum_apply] at h
  obtain ⟨i, -, hi⟩ := exists_ne_zero_of_sum_ne_zero h
  choose x hx using nonzero_component_sum_in_range hi
  exact ⟨i, x, funext fun v => (hx v).symm⟩

theorem integral_sigma_weighted_sum_decomposition [∀ i v, Fintype (W i v)] (A : ∀ v, X v → (Σ i, W i v) → ℚ)
    (T : ∀ i, (∀ v, W i v) → ℚ) :
    factor_sum_product A (singletons_iInf T) = ∑ i, factor_sum_product (fun v x y => A v x ⟨i, y⟩) (T i) := by
  rw [sigma_weighted_sum_decomposition, contraction_finset_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [embedding_invariance_entropy_decomposition_determinant A (fun _ => Sigma.mk i) (fun _ => sigma_mk_injective)
    fun _ => nonzero_component_sum_in_range]
  simp only [component_sum_eval_at_constant]

end entropy_decomposition_determinant
