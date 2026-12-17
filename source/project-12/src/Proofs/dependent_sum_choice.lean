module

public import Proofs.contraction_operator_properties

@[expose] public section

open Finset Filter Topology

namespace entropy_decomposition_determinant

set_option linter.unusedSectionVars false

variable {V V' : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (Z v)]

def singletons_iInf {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → V → Type} (T : ∀ i, (∀ v, X i v) → ℚ)
    (z : ∀ v, Σ i, X i v) : ℚ :=
  ∑ i, if h : ∀ v, (z v).1 = i then T i fun v => h v ▸ (z v).2 else 0

variable {ι : Type} [Fintype ι] [DecidableEq ι] {W : ι → V → Type}

def dependent_single_component (T : ∀ i, (∀ v, W i v) → ℚ) (i : ι) (z : ∀ v, Σ i, W i v) : ℚ :=
  if h : ∀ v, (z v).1 = i then T i fun v => h v ▸ (z v).2 else 0

theorem dependent_sum_decomposition_entropy_decomposition_determinant (T : ∀ i, (∀ v, W i v) → ℚ) : singletons_iInf T = ∑ i, dependent_single_component T i := by
  funext z
  simp only [singletons_iInf, dependent_single_component, Finset.sum_apply]

theorem dependent_component_consistent (T : ∀ i, (∀ v, W i v) → ℚ) (i : ι) (x : ∀ v, W i v) :
    dependent_single_component T i (fun v => ⟨i, x v⟩) = T i x :=
  dite_eq_left fun _ => rfl

theorem dependent_choice_first_component_eq_index {T : ∀ i, (∀ v, W i v) → ℚ} {i : ι} {z : ∀ v, Σ i, W i v} (h : dependent_single_component T i z ≠ 0) (v : V) :
    (z v).1 = i := by
  by_contra boolean_component_weight
  exact h (dite_eq_right fun cubic_diophantine_bound_for_helper_fn => boolean_component_weight (cubic_diophantine_bound_for_helper_fn v))

theorem dependent_choice_first_component_in_range {T : ∀ i, (∀ v, W i v) → ℚ} {i : ι} {z : ∀ v, Σ i, W i v} (h : dependent_single_component T i z ≠ 0)
    (v : V) : z v ∈ Set.range (Sigma.mk (β := fun i => W i v) i) := by
  obtain rfl := dependent_choice_first_component_eq_index h v
  exact ⟨(z v).2, rfl⟩

theorem dependent_choice_constant_section_eval [Nonempty V] (T : ∀ i, (∀ v, W i v) → ℚ) (i : ι) (x : ∀ v, W i v) :
    singletons_iInf T (fun v => ⟨i, x v⟩) = T i x := by
  rw [dependent_sum_decomposition_entropy_decomposition_determinant, Finset.sum_apply, Fintype.sum_eq_single i, dependent_component_consistent]
  intro j hj
  by_contra kernel_nonzero_3
  exact hj (dependent_choice_first_component_eq_index kernel_nonzero_3 (Classical.arbitrary V)).symm

theorem dependent_choice_nonzero_implies_constant_section {T : ∀ i, (∀ v, W i v) → ℚ} {z : ∀ v, Σ i, W i v} (h : singletons_iInf T z ≠ 0) :
    ∃ (i : ι) (x : ∀ v, W i v), z = fun v => ⟨i, x v⟩ := by
  rw [dependent_sum_decomposition_entropy_decomposition_determinant, Finset.sum_apply] at h
  obtain ⟨i, -, hi⟩ := exists_ne_zero_of_sum_ne_zero h
  choose x hx using dependent_choice_first_component_in_range hi
  exact ⟨i, x, funext fun v => (hx v).symm⟩

theorem dependent_choice_sum_decomposition [∀ i v, Fintype (W i v)] (A : ∀ v, X v → (Σ i, W i v) → ℚ) (T : ∀ i, (∀ v, W i v) → ℚ) :
    tensor_contraction A (singletons_iInf T) = ∑ i, tensor_contraction (fun v x y => A v x ⟨i, y⟩) (T i) := by
  classical
  rw [dependent_sum_decomposition_entropy_decomposition_determinant, contraction_finset_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [contraction_embedding A (fun v => Sigma.mk (β := fun i => W i v) i) (fun _ => sigma_mk_injective)
    fun _ => dependent_choice_first_component_in_range]
  simp only [dependent_component_consistent]

end entropy_decomposition_determinant
