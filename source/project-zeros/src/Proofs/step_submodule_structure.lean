module

public import Proofs.pi_map_submodule_rank
public import Proofs.linear_factor_splits
public import Proofs.submodule_matrix_action

@[expose] public section

noncomputable section
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant

section Frame
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K}

def step_sub_from_integer (z : M.F) (c : ℤ) (e : ℕ) : M.Sub (Fin e) :=
  matrix_step_filtration_foundations.singletons_iInf fun i : Fin e => z.step ((c : ℝ) - (i : ℝ))

theorem step_sub_membership_iff {z : M.F} {c : ℤ} {e : ℕ} {x : Fin e → M.W} :
    x ∈ (step_sub_from_integer z c e).1 ↔ ∀ j : Fin e, (fun _ : Unit => x j) ∈ (z.step ((c : ℝ) - (j : ℝ))).1 :=
  matrix_step_filtration_foundations.pi_mem_iff_forall _ _

theorem linear_combination_index_formula (α β : K) {e : ℕ} (x : Fin e → M.W) (i : Fin (e + 1)) :
    base_tag_true M.W (matrix_step_filtration_foundations.bidiagonal_matrix α β e) x i =
      (if h : 0 < (i : ℕ) then α • x ⟨(i : ℕ) - 1, by omega⟩ else 0) +
        (if h : (i : ℕ) < e then β • x ⟨i, h⟩ else 0) := by
  rw [mulVec_apply_x]
  simp only [matrix_step_filtration_foundations.bidiagonal_matrix, add_smul, ite_smul, zero_smul, Finset.sum_add_distrib]
  congr 1
  · split_ifs with h
    · rw [Finset.sum_eq_single ⟨(i : ℕ) - 1, by omega⟩]
      · rw [if_pos (by simp; omega)]
      · intro b _ hb
        rw [if_neg]
        intro h'
        apply hb
        ext
        simp
        omega
      · intro h'
        exact absurd (Finset.mem_univ _) h'
    · rw [Finset.sum_eq_zero]
      intro j _
      rw [if_neg]
      omega
  · split_ifs with h
    · rw [Finset.sum_eq_single ⟨i, h⟩]
      · rw [if_pos rfl]
      · intro b _ hb
        rw [if_neg]
        intro h'
        apply hb
        ext
        simp
        omega
      · intro h'
        exact absurd (Finset.mem_univ _) h'
    · rw [Finset.sum_eq_zero]
      intro j _
      rw [if_neg]
      omega

end Frame

section step_finite_decomposition
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K}

theorem sub_unit_closed_under_addition {S : M.Sub Unit} {u w : M.W} (hu : (fun _ : Unit => u) ∈ S.1)
    (hw : (fun _ : Unit => w) ∈ S.1) : (fun _ : Unit => u + w) ∈ S.1 :=
  S.1.add_mem hu hw

theorem sub_unit_closed_under_smul {S : M.Sub Unit} (c : K) {u : M.W} (hu : (fun _ : Unit => u) ∈ S.1) :
    (fun _ : Unit => c • u) ∈ S.1 :=
  S.1.smul_mem c hu

theorem sub_unit_closed_under_subtraction {S : M.Sub Unit} {u w : M.W} (hu : (fun _ : Unit => u) ∈ S.1)
    (hw : (fun _ : Unit => w) ∈ S.1) : (fun _ : Unit => u - w) ∈ S.1 :=
  S.1.sub_mem hu hw

theorem zero_function_in_submodule (S : M.Sub Unit) : (fun _ : Unit => (0 : M.W)) ∈ S.1 :=
  S.1.zero_mem

theorem step_monotone_membership (z : M.F) {a b : ℝ} (h : a ≤ b) {u : M.W} (hu : (fun _ : Unit => u) ∈ (z.step b).1) :
    (fun _ : Unit => u) ∈ (z.step a).1 :=
  matroid_structure_entropy_decomposition_determinant_4.Sub.le_iff_forall_b_le.1 (z.anti h) hu

theorem le_scaled_sub (z : M.F) (c : ℤ) (e : ℕ) (α β : K) :
    step_sub_from_integer z c e ≤ matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (matrix_step_filtration_foundations.bidiagonal_matrix α β e) (step_sub_from_integer z c (e + 1)) := by
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.le_iff_forall_b_le]
  intro x hx
  rw [step_sub_membership_iff] at hx
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.mem_preimage_iff_x, step_sub_membership_iff]
  intro i
  rw [linear_combination_index_formula]
  apply sub_unit_closed_under_addition
  · split_ifs with h
    · apply sub_unit_closed_under_smul
      refine step_monotone_membership z ?_ (hx ⟨(i : ℕ) - 1, by omega⟩)
      simp only [Fin.val_mk]
      rw [Nat.cast_sub (by omega)]
      push_cast
      linarith
    · exact zero_function_in_submodule _
  · split_ifs with h
    · exact sub_unit_closed_under_smul β (hx ⟨i, h⟩)
    · exact zero_function_in_submodule _

theorem unit_scale_identity (z : M.F) (c : ℤ) (e : ℕ) :
    matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (matrix_step_filtration_foundations.bidiagonal_matrix (1 : K) 0 e) (step_sub_from_integer z (c + 1) (e + 1)) = step_sub_from_integer z c e := by
  apply le_antisymm
  · rw [matroid_structure_entropy_decomposition_determinant_4.Sub.le_iff_forall_b_le]
    intro x hx
    rw [matroid_structure_entropy_decomposition_determinant_4.Sub.mem_preimage_iff_x, step_sub_membership_iff] at hx
    rw [step_sub_membership_iff]
    intro j
    have boolean_component_weight : base_tag_true M.W (matrix_step_filtration_foundations.bidiagonal_matrix (1 : K) 0 e) x ⟨(j : ℕ) + 1, by omega⟩ = x j := by
      rw [linear_combination_index_formula, dif_pos (by simp)]
      simp
    have h1 := hx ⟨(j : ℕ) + 1, by omega⟩
    rw [boolean_component_weight] at h1
    convert h1 using 3
    simp only [Fin.val_mk]
    push_cast
    ring
  · rw [matroid_structure_entropy_decomposition_determinant_4.Sub.le_iff_forall_b_le]
    intro x hx
    rw [step_sub_membership_iff] at hx
    rw [matroid_structure_entropy_decomposition_determinant_4.Sub.mem_preimage_iff_x, step_sub_membership_iff]
    intro i
    rw [linear_combination_index_formula]
    apply sub_unit_closed_under_addition
    · split_ifs with h
      · apply sub_unit_closed_under_smul
        have h2 := hx ⟨(i : ℕ) - 1, by omega⟩
        convert h2 using 3
        simp only [Fin.val_mk]
        rw [Nat.cast_sub (by omega)]
        push_cast
        ring
      · exact zero_function_in_submodule _
    · split_ifs with h
      · rw [zero_smul]; exact zero_function_in_submodule _
      · exact zero_function_in_submodule _

end step_finite_decomposition

section twisted_all_steps_in_complement
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K}

theorem scale_identity (z : M.F) (c : ℤ) (e : ℕ) (α : K) {β : K} (hβ : β ≠ 0) :
    matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (matrix_step_filtration_foundations.bidiagonal_matrix α β e) (step_sub_from_integer z c (e + 1)) = step_sub_from_integer z c e := by
  refine le_antisymm ?_ (le_scaled_sub z c e α β)
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.le_iff_forall_b_le]
  intro x hx
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.mem_preimage_iff_x, step_sub_membership_iff] at hx
  rw [step_sub_membership_iff]
  have key : ∀ (j : ℕ) (hj : j < e), (fun _ : Unit => x ⟨j, hj⟩) ∈ (z.step ((c : ℝ) - (j : ℝ))).1 := by
    intro j
    induction j with
    | zero =>
      intro hj
      have h1 := hx ⟨0, by omega⟩
      rw [linear_combination_index_formula, dif_neg (by simp), dif_pos (by simpa using hj), zero_add] at h1
      have h2 := sub_unit_closed_under_smul β⁻¹ h1
      simp only [smul_smul, inv_mul_cancel₀ hβ, one_smul] at h2
      simpa using h2
    | succ j ih =>
      intro hj
      have h1 := hx ⟨j + 1, by omega⟩
      rw [linear_combination_index_formula, dif_pos (by simp), dif_pos (by simpa using hj)] at h1
      have decay_bounds_2 : (fun _ : Unit => α • x ⟨j, by omega⟩) ∈
          (z.step ((c : ℝ) - (((⟨j + 1, by omega⟩ : Fin (e + 1)) : ℕ) : ℝ))).1 := by
        apply sub_unit_closed_under_smul
        refine step_monotone_membership z ?_ (ih (by omega))
        simp only [Fin.val_mk]
        push_cast
        linarith
      have h3 : (fun _ : Unit => β • x ⟨j + 1, hj⟩) ∈
          (z.step ((c : ℝ) - (((⟨j + 1, by omega⟩ : Fin (e + 1)) : ℕ) : ℝ))).1 := by
        have h4 := sub_unit_closed_under_subtraction h1 decay_bounds_2
        have bounded_rational_projection_from_linear_map : (fun _ : Unit => β • x ⟨j + 1, hj⟩) =
            (fun _ : Unit => α • x ⟨j, by omega⟩ + β • x ⟨j + 1, hj⟩ - α • x ⟨j, by omega⟩) := by
          funext
          abel
        rw [bounded_rational_projection_from_linear_map]
        exact h4
      have h5 := sub_unit_closed_under_smul β⁻¹ h3
      simp only [smul_smul, inv_mul_cancel₀ hβ, one_smul] at h5
      simpa using h5
  intro j
  exact key j j.2

end twisted_all_steps_in_complement

section Transport
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K}

theorem matrix_scale_commute {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (α β : K) (e : ℕ)
    (D : M.Sub (Fin (e + 1))) :
    matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (matrix_step_filtration_foundations.bidiagonal_matrix α β e) (matroid_structure_entropy_decomposition_determinant_4.Sub.map (matrix_step_filtration_foundations.matrix_from_poly_coeffs g (e + 1)) D) =
      matroid_structure_entropy_decomposition_determinant_4.Sub.map (matrix_step_filtration_foundations.matrix_from_poly_coeffs g e)
        (matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (matrix_step_filtration_foundations.bidiagonal_matrix (α * g⁻¹ 0 0 + β * g⁻¹ 1 0) (α * g⁻¹ 0 1 + β * g⁻¹ 1 1) e) D) := by
  rw [matrix_step_filtration_foundations.step_data_invariance_submodule.submodule_map_inverse_relation hg, matrix_step_filtration_foundations.step_data_invariance_submodule.submodule_map_inverse_relation hg, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_compose,
    matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_compose, matrix_step_filtration_foundations.linear_product_factorization_valuations.matrix_recurrence_identity_linear_product_factorization_valuations_3]

end Transport

end additive_combinatorics_sieve
