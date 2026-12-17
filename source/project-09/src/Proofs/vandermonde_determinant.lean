module
public import Proofs.determinant_height_bound_property

@[expose] public section

noncomputable section

namespace bounded_height_framework.effective_nullstellensatz_projective.sigma_ideal_homogeneous_decomposition

open Function Matrix

namespace cramer_rule_determinant

variable {F : Type} [Field F] {κ : Type} {n : ℕ}

def eval_matrix_vandermonde_determinant_identities (z : κ → F) (y : Fin n → κ → F) (I : Fin (n + 1) → κ) : Matrix (Fin (n + 1)) (Fin (n + 1)) F :=
  Matrix.of fun j i => (Fin.cons z y : Fin (n + 1) → κ → F) j (I i)

theorem eval_matrix_det_equals_wronskian (z : κ → F) (y : Fin n → κ → F) (I : Fin (n + 1) → κ) :
    (eval_matrix_vandermonde_determinant_identities z y I).det = wronskian_determinant_effective_nullstellensatz_projective z y I :=
  rfl

omit [Field F] in
theorem eval_matrix_update_col [CommRing F] [DecidableEq κ] (z : κ → F) (y : Fin n → κ → F) (I : Fin (n + 1) → κ) (i : Fin (n + 1)) (l : κ) :
    (eval_matrix_vandermonde_determinant_identities z y I).updateCol i (fun k => (Fin.cons z y : Fin (n + 1) → κ → F) k l) =
      eval_matrix_vandermonde_determinant_identities z y (update I i l) := by
  ext j i'
  rw [Matrix.updateCol_apply]
  by_cases h : i' = i
  · subst h
    simp [eval_matrix_vandermonde_determinant_identities]
  · simp [eval_matrix_vandermonde_determinant_identities, h]

theorem vandermonde_column_update_ratio [DecidableEq κ] (z : κ → F) (y : Fin n → κ → F) (I : Fin (n + 1) → κ)
    (l : κ) (i : Fin (n + 1)) :
    ((eval_matrix_vandermonde_determinant_identities z y I)⁻¹ *ᵥ fun k => (Fin.cons z y : Fin (n + 1) → κ → F) k l) i =
      wronskian_determinant_effective_nullstellensatz_projective z y (update I i l) / wronskian_determinant_effective_nullstellensatz_projective z y I := by
  rw [Matrix.inv_def, Matrix.smul_mulVec, ← Matrix.cramer_eq_adjugate_mulVec, Pi.smul_apply,
    Matrix.cramer_apply, eval_matrix_update_col, eval_matrix_det_equals_wronskian, eval_matrix_det_equals_wronskian, Ring.inverse_eq_inv',
    smul_eq_mul, div_eq_inv_mul]

theorem vandermonde_permutation_sign (z : κ → F) (y : Fin n → κ → F) (I : Fin (n + 1) → κ) (σ : Equiv.Perm (Fin (n + 1))) :
    wronskian_determinant_effective_nullstellensatz_projective z y (I ∘ σ) = Equiv.Perm.sign σ * wronskian_determinant_effective_nullstellensatz_projective z y I :=
  Matrix.det_permute' σ (eval_matrix_vandermonde_determinant_identities z y I)

theorem vandermonde_nonvanishing_extension [DecidableEq κ] (z : κ → F) (y : Fin n → κ → F) (b : κ) (hp : wronskian_determinant_effective_nullstellensatz_projective z y ≠ 0)
    (hb : z b ≠ 0) : ∃ I : Fin (n + 1) → κ, I 0 = b ∧ wronskian_determinant_effective_nullstellensatz_projective z y I ≠ 0 := by
  obtain ⟨I, hI⟩ := Function.ne_iff.mp hp
  replace hI : wronskian_determinant_effective_nullstellensatz_projective z y I ≠ 0 := hI
  set M := eval_matrix_vandermonde_determinant_identities z y I
  set u := M⁻¹ *ᵥ fun k => (Fin.cons z y : Fin (n + 1) → κ → F) k b
  have det_bound_divisibility : IsUnit M.det := (isUnit_iff_ne_zero).mpr hI
  have hu : u ≠ 0 := by
    intro h0
    have h_mul_vec_zero : M *ᵥ u = fun k => (Fin.cons z y : Fin (n + 1) → κ → F) k b := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M det_bound_divisibility, Matrix.one_mulVec]
    rw [h0, Matrix.mulVec_zero] at h_mul_vec_zero
    exact hb (by simpa using (congrFun h_mul_vec_zero 0).symm)
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hu
  have hj' : wronskian_determinant_effective_nullstellensatz_projective z y (update I j b) ≠ 0 := by
    intro h0
    apply hj
    simp only [u, M, vandermonde_column_update_ratio z y I, h0, zero_div, Pi.zero_apply]
  refine ⟨update I j b ∘ Equiv.swap 0 j, by simp, ?_⟩
  rw [vandermonde_permutation_sign]
  rcases Int.units_eq_one_or (Equiv.Perm.sign (Equiv.swap 0 j)) with h | h <;> simp [h, hj']

theorem inverse_minor_det_product (M : Matrix (Fin (n + 1)) (Fin (n + 1)) F) (hM : M.det ≠ 0) :
    (Matrix.of fun j k : Fin n => M⁻¹ j.succ k.succ).det * M.det = M 0 0 := by
  set A := M⁻¹.updateRow 0 (Pi.single 0 1)
  have h_extra_24 : A * M = (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) F).updateRow 0 (M 0) := by
    ext j i
    cases j using Fin.cases with
    | zero => simp [A, Matrix.mul_apply, Pi.single_apply]
    | succ j =>
      rw [Matrix.updateRow_ne (Fin.succ_ne_zero j), Matrix.mul_apply]
      simp only [A, Matrix.updateRow_ne (Fin.succ_ne_zero j)]
      rw [← Matrix.mul_apply, Matrix.nonsing_inv_mul M ((isUnit_iff_ne_zero).mpr hM)]
  have hA : A.det = (Matrix.of fun j k : Fin n => M⁻¹ j.succ k.succ).det := by
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
    simp [A, Fin.succ_ne_zero, Matrix.submatrix]
  have hB : ((1 : Matrix (Fin (n + 1)) (Fin (n + 1)) F).updateRow 0 (M 0)).det = M 0 0 := by
    rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
    have h1 : (Matrix.of fun i j : Fin n => if i = j then (1 : F) else 0) = 1 := by
      ext i j
      simp [Matrix.one_apply]
    simp [Matrix.one_apply, Fin.succ_ne_zero, Matrix.submatrix, h1]
  rw [← hA, ← Matrix.det_mul, h_extra_24, hB]

end cramer_rule_determinant

open cramer_rule_determinant

theorem module_vandermonde_bundle : cramer_rule_determinant := by
  intro F _ v r n z y b hp hb
  obtain ⟨I₁, h_vandermonde_ext, hI₁⟩ := vandermonde_nonvanishing_extension z y b hp hb
  have : Nonempty {J : Fin (n + 1) → Fin (r + 1) // J 0 = b} := ⟨⟨I₁, h_vandermonde_ext⟩⟩
  obtain ⟨⟨I, pairing_le_b⟩, hmax⟩ :=
    Finite.exists_max fun J : {J : Fin (n + 1) → Fin (r + 1) // J 0 = b} => v (wronskian_determinant_effective_nullstellensatz_projective z y J)
  have hpos : 0 < v (wronskian_determinant_effective_nullstellensatz_projective z y I) :=
    (v.pos hI₁).trans_le (hmax ⟨I₁, h_vandermonde_ext⟩)
  have hI : wronskian_determinant_effective_nullstellensatz_projective z y I ≠ 0 := v.pos_iff.mp hpos
  refine ⟨Matrix.of fun j k => (eval_matrix_vandermonde_determinant_identities z y I)⁻¹ j.succ k.succ, fun j => (eval_matrix_vandermonde_determinant_identities z y I)⁻¹ j.succ 0, fun j l => ?_, ?_⟩
  · have height_bound_bilinear : ∑ k, (Matrix.of fun j k : Fin n => (eval_matrix_vandermonde_determinant_identities z y I)⁻¹ j.succ k.succ) j k * y k l +
        (eval_matrix_vandermonde_determinant_identities z y I)⁻¹ j.succ 0 * z l =
        ((eval_matrix_vandermonde_determinant_identities z y I)⁻¹ *ᵥ fun k => (Fin.cons z y : Fin (n + 1) → Fin (r + 1) → F) k l) j.succ := by
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, add_comm]
      simp
    rw [height_bound_bilinear, vandermonde_column_update_ratio z y I, map_div₀, div_le_one hpos]
    exact hmax ⟨update I j.succ l, by rw [update_of_ne (Fin.succ_ne_zero j).symm, pairing_le_b]⟩
  · have det_bound_divisibility := inverse_minor_det_product (eval_matrix_vandermonde_determinant_identities z y I) (by rwa [eval_matrix_det_equals_wronskian])
    have h_eq_identity : eval_matrix_vandermonde_determinant_identities z y I 0 0 = z b := by simp [eval_matrix_vandermonde_determinant_identities, pairing_le_b]
    rw [eval_matrix_det_equals_wronskian, h_eq_identity] at det_bound_divisibility
    rw [← det_bound_divisibility, map_mul]
    exact mul_le_mul_of_nonneg_left 
      (le_ciSup (Set.finite_range fun J => v (wronskian_determinant_effective_nullstellensatz_projective z y J)).bddAbove I) (v.nonneg _)

end bounded_height_framework.effective_nullstellensatz_projective.sigma_ideal_homogeneous_decomposition
