import Proofs.growth_tower_bounds

namespace bounded_height_framework.decomposition_data_divisor_weight_renamings

open MvPolynomial elimination_height_bounds

namespace auxiliary_system_extend

variable {τ F : Type} [Fintype τ] [DecidableEq τ] [Field F]

def cast_succ_2 (D : Finset τ) (u : D → F) (l : τ) : F := if h : l ∈ D then u ⟨l, h⟩ else 0

theorem matrix_mulvec_as_sum (x : τ → F) (D : Finset τ) (P : τ → MvPolynomial τ ℤ) (u : D → F) (i : D) :
    (Matrix.mulVec (Matrix.of fun i j : D => aeval x (pderiv j.1 (P i.1))) u) i =
      ∑ l, aeval x (pderiv l (P i.1)) * cast_succ_2 D u l := by
  rw [← Finset.sum_subset (Finset.subset_univ D) (fun l _ hl => by simp [cast_succ_2, hl]),
    ← Finset.sum_coe_sort D]
  simp [Matrix.mulVec, dotProduct, cast_succ_2]

theorem jacobian_det_nonzero_jacobian_determinant_valuation_bound (x : τ → F) (D : Finset τ) (P : τ → MvPolynomial τ ℤ)
    (h : ∀ w : τ → F, (∀ l ∉ D, w l = 0) → (∀ i ∈ D, ∑ l, aeval x (pderiv l (P i)) * w l = 0) → w = 0) :
    (Matrix.of fun i j : D => aeval x (pderiv j.1 (P i.1))).det ≠ 0 := by
  intro det_bound_divisibility
  obtain ⟨u, hu, h_mul_vec_zero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr det_bound_divisibility
  apply hu
  have hw := h (cast_succ_2 D u) (fun l hl => by simp [cast_succ_2, hl]) (fun i hi => by
    rw [← matrix_mulvec_as_sum x D P u ⟨i, hi⟩, h_mul_vec_zero]; rfl)
  funext j
  simpa [cast_succ_2] using congrFun hw j.1

theorem jacobian_determinant_nonzero_implies_trivial_kernel (x : τ → F) (D : Finset τ) (P : τ → MvPolynomial τ ℤ)
    (det_bound_divisibility : (Matrix.of fun i j : D => aeval x (pderiv j.1 (P i.1))).det ≠ 0) (w : τ → F)
    (hw0 : ∀ l ∉ D, w l = 0) (height_bound_bilinear : ∀ i ∈ D, ∑ l, aeval x (pderiv l (P i)) * w l = 0) : w = 0 := by
  have group_morphism_eq_of_hom_eq : cast_succ_2 D (fun j => w j.1) = w := by
    funext l
    by_cases hl : l ∈ D <;> simp [cast_succ_2, hl, hw0]
  have hM : Matrix.mulVec (Matrix.of fun i j : D => aeval x (pderiv j.1 (P i.1))) (fun j : D => w j.1) = 0 := by
    funext i
    rw [matrix_mulvec_as_sum, group_morphism_eq_of_hom_eq]
    exact height_bound_bilinear i.1 i.2
  by_contra kernel_nonzero
  apply det_bound_divisibility
  refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨fun j => w j.1, fun h0 => kernel_nonzero ?_, hM⟩
  rw [← group_morphism_eq_of_hom_eq, h0]
  funext l
  simp [cast_succ_2]

omit [Fintype τ] [DecidableEq τ] in
theorem valuation_bound_monotone_in_degree {β : τ → Bool} {n n' : ℕ} {G : MvPolynomial τ ℤ} (h : choice_admissibility β n G) (hn : n ≤ n') :
    choice_admissibility β n' G :=
  ⟨h.1, h.2.1.trans hn, fun α => (h.2.2 α).trans hn⟩

end auxiliary_system_extend

open auxiliary_system_extend in
theorem main_result_45 : auxiliary_system_extend := by
  intro τ F _ _ _ β x n n' S v H s boolean_component_weight hn hH hx hs hderiv hbase
  have hvs := boolean_component_weight s hs
  have kernel_nonzero : ∀ l ∈ S.D, l ≠ s := fun l hl h => hs (h ▸ hl)
  refine ⟨⟨insert s S.D, Function.update S.R s H, ?_, ?_, ?_, ?_⟩, rfl⟩
  · intro l hl
    rcases Finset.mem_insert.mp hl with rfl | hl
    · simpa using hH
    · rw [Function.update_of_ne (kernel_nonzero l hl)]
      exact valuation_bound_monotone_in_degree (S.small l hl) hn
  · intro l hl
    rcases Finset.mem_insert.mp hl with rfl | hl
    · simpa using hx
    · rw [Function.update_of_ne (kernel_nonzero l hl)]
      exact S.zero l hl
  · apply jacobian_det_nonzero_jacobian_determinant_valuation_bound
    intro w hw0 height_bound_bilinear
    have hw' : (fun l => w l - w s * v s l) = 0 := by
      refine jacobian_determinant_nonzero_implies_trivial_kernel x S.D S.R S.jacobian _ (fun l hl => ?_) (fun i hi => ?_)
      · by_cases hls : l = s
        · subst hls
          simp [hvs.1 l hs]
        · have hl' : l ∉ insert s S.D := by simp [hls, hl]
          simp [hw0 l hl', hvs.1 l hl, Ne.symm hls]
      · have h1 := height_bound_bilinear i (Finset.mem_insert_of_mem hi)
        rw [Function.update_of_ne (kernel_nonzero i hi)] at h1
        have h2 := hvs.2 i hi
        simp only [mul_sub, Finset.sum_sub_distrib, h1, zero_sub, neg_eq_zero]
        rw [show ∑ l, aeval x (pderiv l (S.R i)) * (w s * v s l) =
            w s * ∑ l, v s l * aeval x (pderiv l (S.R i)) by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun l _ => by ring, h2, mul_zero]
    have hw : ∀ l, w l = w s * v s l := fun l => sub_eq_zero.mp (congrFun hw' l)
    have hs0 : w s = 0 := by
      have h1 := height_bound_bilinear s (Finset.mem_insert_self s S.D)
      simp only [Function.update_self] at h1
      have h2 : w s * ∑ l, v s l * aeval x (pderiv l H) = 0 := by
        rw [← h1, Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ => by rw [hw l]; ring
      exact (mul_eq_zero.mp h2).resolve_right hderiv
    funext l
    rw [hw l, hs0, zero_mul]
    rfl
  · intro l hl hβ l' hl'
    rcases Finset.mem_insert.mp hl with rfl | hl
    · simp only [Function.update_self] at hl'
      exact hbase hβ l' hl'
    · rw [Function.update_of_ne (kernel_nonzero l hl)] at hl'
      exact S.base l hl hβ l' hl'

end bounded_height_framework.decomposition_data_divisor_weight_renamings
