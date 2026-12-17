module
public import Proofs.schur_complement_transform
public import Proofs.symplectic_block_construction
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.LinearAlgebra.Matrix.Block

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open Matrix Complex

variable {g : ℕ}

open scoped ContDiff

private theorem det_eq_prod_of_upper_triangular {m R : Type} [Fintype m] [DecidableEq m] [CommRing R]
    (M : Matrix m m R) (b : m → Fin 4) (h : ∀ i j, i ≠ j → b j ≤ b i → M i j = 0) :
    M.det = ∏ i, M i i := by
  have hM : M.BlockTriangular b := fun i j hij =>
    h i j (fun e => by subst e; exact lt_irrefl _ hij) hij.le
  have hd : ∀ k, M.toSquareBlock b k = diagonal fun i : {a // b a = k} => M i i := by
    intro k
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [toSquareBlock_def]
    · rw [diagonal_apply_ne _ hij, toSquareBlock_def, of_apply]
      exact h _ _ (fun e => hij (Subtype.ext e)) (by rw [i.2, j.2])
  rw [hM.det_fintype]
  simp_rw [hd, det_diagonal]
  exact Fintype.prod_fiberwise b fun i => M i i

private theorem linear_map_add_single_edge (x : extended_domain_as_option g → ℂ) (t : ℂ) (p : upper_triangle_indices g) :
    matrix_from_extended_function (x + t • Pi.single (some p) 1) = matrix_from_extended_function x + t • symmetric_single_entry_matrix p := by
  simp only [matrix_from_extended_function, matrix_from_symmetric_function, Pi.add_apply, Pi.smul_apply, add_smul, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single p]
  · simp
  · intro q _ hq
    simp [hq]
  · simp

private theorem linear_map_add_single_none (x : extended_domain_as_option g → ℂ) (t : ℂ) :
    matrix_from_extended_function (x + t • Pi.single none 1) = matrix_from_extended_function x := by
  simp [matrix_from_extended_function]

private theorem edge_matrix_entry_formula (p : upper_triangle_indices g) (a c : Fin g) :
    symmetric_single_entry_matrix p a c =
      (if p.1.1 = a ∧ p.1.2 = c then 1 else 0) + (if p.1.2 = a ∧ p.1.1 = c then 1 else 0) := by
  simp [symmetric_single_entry_matrix, Matrix.single_apply]

private theorem edge_matrix_offdiag_unchanged (τ : Matrix (Fin g) (Fin g) ℂ) (t : ℂ)
    (p : upper_triangle_indices g) {a c : Fin g} (h : ¬(p.1.1 = a ∧ p.1.2 = c)) (h' : ¬(p.1.2 = a ∧ p.1.1 = c)) :
    (τ + t • symmetric_single_entry_matrix p) a c = τ a c := by
  simp [edge_matrix_entry_formula, h, h']

private theorem transformed_matrix_entry_formula (τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ)
    (p : upper_triangle_indices (g + 1)) :
    matrix_to_symmetric_form (matrix_invert_step τ) p =
      if p.1.1 = 0 then (if p.1.2 = 0 then -1 / τ 0 0 / 2 else τ 0 p.1.2 / τ 0 0)
      else if p.1.1 = p.1.2 then (τ p.1.1 p.1.2 - τ p.1.1 0 * τ 0 p.1.2 / τ 0 0) / 2
      else τ p.1.1 p.1.2 - τ p.1.1 0 * τ 0 p.1.2 / τ 0 0 := by
  obtain ⟨⟨i, j⟩, hij⟩ := p
  have hij' : i ≤ j := hij
  simp only [matrix_to_symmetric_form, matrix_invert_step, of_apply]
  by_cases hi : i = 0
  · subst hi
    by_cases hj : j = 0
    · subst hj
      simp
    · simp [hj, Ne.symm hj]
  · have hj : j ≠ 0 := fun h => hi (le_antisymm (h ▸ hij') (Fin.zero_le _))
    by_cases e : i = j
    · subst e
      simp [hi]
    · simp [hi, hj, e]

private theorem transformed_matrix_entry_congruence {σ τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ}
    (p : upper_triangle_indices (g + 1)) (h_val_bound_12 : σ 0 0 = τ 0 0) (eval_sum_result : σ p.1.1 0 = τ p.1.1 0)
    (height_zero_one_bound : σ 0 p.1.2 = τ 0 p.1.2) (hd_one_one : σ p.1.1 p.1.2 = τ p.1.1 p.1.2) :
    matrix_to_symmetric_form (matrix_invert_step σ) p = matrix_to_symmetric_form (matrix_invert_step τ) p := by
  rw [transformed_matrix_entry_formula, transformed_matrix_entry_formula, h_val_bound_12, eval_sum_result, height_zero_one_bound, hd_one_one]

private theorem period_matrix_diagonal_nonzero {y : extended_domain_as_option (g + 1) → ℂ} (hy : symmetric_positive_definite_complex_matrix (matrix_from_extended_function y)) :
    matrix_from_extended_function y 0 0 ≠ 0 := by
  intro h
  have := hy.2.diag_pos (i := 0)
  simp [h] at this

private theorem neg_i_times_period_entry_in_slit_plane {y : extended_domain_as_option (g + 1) → ℂ} (hy : symmetric_positive_definite_complex_matrix (matrix_from_extended_function y)) :
    -I * matrix_from_extended_function y 0 0 ∈ slitPlane := by
  have := hy.2.diag_pos (i := 0)
  rw [mem_slitPlane_iff]
  left
  simpa using this

private theorem period_matrix_entry_smooth (i j : Fin g) :
    ContDiff ℂ ∞ (fun y : extended_domain_as_option g → ℂ => matrix_from_extended_function y i j) := by
  simp only [matrix_from_extended_function, matrix_from_symmetric_function, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  fun_prop

theorem theta_transform_smooth_on_domain :
    ContDiffOn ℂ ∞ (extend_action_with_factor (g := g + 1) matrix_invert_step schur_prefactor) (invertible_matrix_opens (g + 1)) := by
  have hE : ∀ i j : Fin (g + 1), ContDiffOn ℂ ∞ (fun y : extended_domain_as_option (g + 1) → ℂ => matrix_from_extended_function y i j)
      (invertible_matrix_opens (g + 1)) := fun i j => (period_matrix_entry_smooth i j).contDiffOn
  have h0 : ∀ y ∈ (invertible_matrix_opens (g + 1) : Set (extended_domain_as_option (g + 1) → ℂ)), matrix_from_extended_function y 0 0 ≠ 0 :=
    fun y hy => period_matrix_diagonal_nonzero hy
  refine contDiffOn_pi.2 fun o => ?_
  cases o with
  | none =>
    have hc : ContDiffOn ℂ ∞ (fun u : ℂ => u ^ (-(1 / 2 : ℂ))) slitPlane :=
      (DifferentiableOn.cpow_const differentiableOn_id fun u hu => hu).contDiffOn isOpen_slitPlane
    have hf := hc.comp ((contDiffOn_const (c := -I)).mul (hE 0 0)) fun y hy => neg_i_times_period_entry_in_slit_plane hy
    exact (contDiff_apply ℂ ℂ (none : extended_domain_as_option (g + 1))).contDiffOn.mul hf
  | some p =>
    simp only [extend_action_with_factor, Option.elim_some, transformed_matrix_entry_formula]
    split_ifs
    · exact (contDiffOn_const.div (hE 0 0) h0).div_const 2
    · exact (hE 0 _).div (hE 0 0) h0
    · exact ((hE _ _).sub (((hE _ 0).mul (hE 0 _)).div (hE 0 0) h0)).div_const 2
    · exact (hE _ _).sub (((hE _ 0).mul (hE 0 _)).div (hE 0 0) h0)


private def index_case_classifier : extended_domain_as_option (g + 1) → Fin 4
  | none => 2
  | some p => if p.1.1 = 0 then (if p.1.2 = 0 then 3 else 1) else 0

private def pair_multiplicity_gaussian_theta_transformations (p : upper_triangle_indices (g + 1)) : ℕ :=
  if p.1.1 = 0 then (if p.1.2 = 0 then 2 else 1) else 0

private theorem pair_multiplicity_sum : ∑ p : upper_triangle_indices (g + 1), pair_multiplicity_gaussian_theta_transformations p = g + 2 := by
  have h := Finset.sum_subtype (F := inferInstance) (Finset.univ.filter fun q : Fin (g + 1) × Fin (g + 1) => q.1 ≤ q.2)
    (p := fun q : Fin (g + 1) × Fin (g + 1) => q.1 ≤ q.2) (by simp)
    (fun q : Fin (g + 1) × Fin (g + 1) => if q.1 = 0 then (if q.2 = 0 then 2 else 1) else 0)
  rw [show ∑ p : upper_triangle_indices (g + 1), pair_multiplicity_gaussian_theta_transformations p = ∑ p : upper_triangle_indices (g + 1),
    (fun q : Fin (g + 1) × Fin (g + 1) => if q.1 = 0 then (if q.2 = 0 then 2 else 1) else 0) p.1 from rfl,
    ← h, Finset.sum_filter, Fintype.sum_prod_type, Fin.sum_univ_succ]
  simp [Fin.sum_univ_succ, Fin.succ_ne_zero]
  omega

private theorem fderiv_via_directional_deriv {F : (extended_domain_as_option (g + 1) → ℂ) → extended_domain_as_option (g + 1) → ℂ}
    {x : extended_domain_as_option (g + 1) → ℂ} (hF : DifferentiableAt ℂ F x) (q o : extended_domain_as_option (g + 1)) :
    fderiv ℂ F x (Pi.single q 1) o = deriv (fun t : ℂ => F (x + t • Pi.single q 1) o) 0 := by
  have hl : HasDerivAt (fun t : ℂ => x + t • (Pi.single q 1 : extended_domain_as_option (g + 1) → ℂ)) (Pi.single q 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const (Pi.single q 1 : extended_domain_as_option (g + 1) → ℂ)).const_add x
  have h := hF.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℂ) hl (by simp)
  exact ((hasDerivAt_pi.1 h) o).deriv.symm

theorem theta_transform_determinant_formula (x : invertible_matrix_opens (g + 1)) :
    LinearMap.det (fderiv ℂ (extend_action_with_factor (g := g + 1) matrix_invert_step schur_prefactor) x.1 :
        (extended_domain_as_option (g + 1) → ℂ) →ₗ[ℂ] extended_domain_as_option (g + 1) → ℂ) =
      (-I) ^ (g + 2) * schur_prefactor (matrix_from_extended_function x.1) ^ (2 * (g + 1) + 3) := by
  have hx : symmetric_positive_definite_complex_matrix (matrix_from_extended_function x.1) := x.2
  have hF : DifferentiableAt ℂ (extend_action_with_factor (g := g + 1) matrix_invert_step schur_prefactor) x.1 :=
    (theta_transform_smooth_on_domain.contDiffAt ((invertible_matrix_opens (g + 1)).isOpen.mem_nhds x.2)).differentiableAt
      (by simp)
  have h0 : matrix_from_extended_function x.1 0 0 ≠ 0 := period_matrix_diagonal_nonzero hx
  have hnone : ∀ t : ℂ, extend_action_with_factor (g := g + 1) matrix_invert_step schur_prefactor (x.1 + t • Pi.single none 1) none =
      (x.1 none + t) * schur_prefactor (matrix_from_extended_function x.1) := by
    intro t
    simp [extend_action_with_factor, linear_map_add_single_none]
  have hsome : ∀ (t : ℂ) (p q : upper_triangle_indices (g + 1)),
      extend_action_with_factor (g := g + 1) matrix_invert_step schur_prefactor (x.1 + t • Pi.single (some q) 1) (some p) =
        matrix_to_symmetric_form (matrix_invert_step (matrix_from_extended_function x.1 + t • symmetric_single_entry_matrix q)) p := by
    intro t p q
    simp [extend_action_with_factor, linear_map_add_single_edge]
  rw [← LinearMap.det_toMatrix']
  rw [det_eq_prod_of_upper_triangular _ index_case_classifier ?_]
  · simp only [LinearMap.toMatrix'_apply, ContinuousLinearMap.coe_coe, fderiv_via_directional_deriv hF]
    rw [Fintype.prod_option]
    have hκ : deriv (fun t : ℂ => extend_action_with_factor (g := g + 1) matrix_invert_step schur_prefactor
        (x.1 + t • Pi.single none 1) none) 0 = schur_prefactor (matrix_from_extended_function x.1) := by
      simp only [hnone]
      have h := (hasDerivAt_id' (0 : ℂ)).const_add (x.1 none) |>.mul_const (schur_prefactor (matrix_from_extended_function x.1))
      exact h.deriv.trans (one_mul _)
    have hp : ∀ p : upper_triangle_indices (g + 1), deriv (fun t : ℂ => extend_action_with_factor (g := g + 1) matrix_invert_step
        schur_prefactor (x.1 + t • Pi.single (some p) 1) (some p)) 0 =
          (matrix_from_extended_function x.1 0 0)⁻¹ ^ pair_multiplicity_gaussian_theta_transformations p := by
      intro p
      simp only [hsome]
      obtain ⟨⟨i, j⟩, hij⟩ := p
      have hij' : i ≤ j := hij
      simp only [pair_multiplicity_gaussian_theta_transformations]
      by_cases hi : i = 0
      · subst hi
        by_cases hj : j = 0
        · subst hj
          simp only [↓reduceIte]
          have h1 : HasDerivAt (fun t : ℂ => matrix_from_extended_function x.1 0 0 + 2 * t) 2 0 := by
            simpa using ((hasDerivAt_id' (0 : ℂ)).const_mul 2).const_add (matrix_from_extended_function x.1 0 0)
          have h2 := (h1.inv (by simpa using h0)).neg.div_const 2
          have h3 : HasDerivAt (fun t : ℂ => -(matrix_from_extended_function x.1 0 0 + 2 * t)⁻¹ / 2)
              ((matrix_from_extended_function x.1 0 0)⁻¹ ^ 2) 0 := by
            convert h2 using 1
            rw [mul_zero, add_zero, inv_pow]
            field_simp
          refine (h3.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)).deriv
          simp [transformed_matrix_entry_formula, edge_matrix_entry_formula]
          ring
        · simp only [hj, ↓reduceIte]
          have h3 : HasDerivAt (fun t : ℂ => (matrix_from_extended_function x.1 0 j + t) / matrix_from_extended_function x.1 0 0)
              ((matrix_from_extended_function x.1 0 0)⁻¹ ^ 1) 0 := by
            convert ((hasDerivAt_id' (0 : ℂ)).const_add (matrix_from_extended_function x.1 0 j)).div_const (matrix_from_extended_function x.1 0 0) using 1
            simp
          refine (h3.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)).deriv
          simp [transformed_matrix_entry_formula, edge_matrix_entry_formula, hj, Ne.symm hj]
      · have hj : j ≠ 0 := fun h => hi (le_antisymm (h ▸ hij') (Fin.zero_le _))
        simp only [hi, ↓reduceIte, pow_zero]
        by_cases e : i = j
        · subst e
          have h3 : HasDerivAt (fun t : ℂ =>
              (matrix_from_extended_function x.1 i i + 2 * t - matrix_from_extended_function x.1 i 0 * matrix_from_extended_function x.1 0 i / matrix_from_extended_function x.1 0 0) / 2)
              1 0 := by
            convert ((((hasDerivAt_id' (0 : ℂ)).const_mul 2).const_add (matrix_from_extended_function x.1 i i)).sub_const
              (matrix_from_extended_function x.1 i 0 * matrix_from_extended_function x.1 0 i / matrix_from_extended_function x.1 0 0)).div_const 2 using 1
            ring
          refine (h3.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)).deriv
          simp [transformed_matrix_entry_formula, edge_matrix_entry_formula, hi]
          ring
        · have h3 : HasDerivAt (fun t : ℂ =>
              matrix_from_extended_function x.1 i j + t - matrix_from_extended_function x.1 i 0 * matrix_from_extended_function x.1 0 j / matrix_from_extended_function x.1 0 0) 1 0 :=
            ((hasDerivAt_id' (0 : ℂ)).const_add (matrix_from_extended_function x.1 i j)).sub_const _
          refine (h3.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)).deriv
          simp [transformed_matrix_entry_formula, edge_matrix_entry_formula, hi, hj, e, Ne.symm e]
    rw [hκ, Finset.prod_congr rfl fun p _ => hp p, Finset.prod_pow_eq_pow_sum, pair_multiplicity_sum]
    have hf2 : schur_prefactor (matrix_from_extended_function x.1) ^ 2 = (-I * matrix_from_extended_function x.1 0 0)⁻¹ := by
      rw [schur_prefactor, ← cpow_nat_mul, show ((2 : ℕ) : ℂ) * -(1 / 2 : ℂ) = -1 by push_cast; ring,
        cpow_neg_one]
    rw [show schur_prefactor (matrix_from_extended_function x.1) ^ (2 * (g + 1) + 3) =
      schur_prefactor (matrix_from_extended_function x.1) * (schur_prefactor (matrix_from_extended_function x.1) ^ 2) ^ (g + 2) by ring, hf2, mul_inv,
      mul_pow]
    have hI : (-I) ^ (g + 2) * (-I)⁻¹ ^ (g + 2) = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ (neg_ne_zero.2 I_ne_zero), one_pow]
    linear_combination (-(schur_prefactor (matrix_from_extended_function x.1) * (matrix_from_extended_function x.1 0 0)⁻¹ ^ (g + 2))) * hI
  · intro o q h_base_change_pos hb
    rw [LinearMap.toMatrix'_apply, ContinuousLinearMap.coe_coe, fderiv_via_directional_deriv hF]
    suffices h : (fun t : ℂ => extend_action_with_factor (g := g + 1) matrix_invert_step schur_prefactor
        (x.1 + t • Pi.single q 1) o) = fun _ => extend_action_with_factor (g := g + 1) matrix_invert_step schur_prefactor x.1 o by
      rw [h, deriv_const]
    funext t
    cases q with
    | none =>
      cases o with
      | none => exact absurd rfl h_base_change_pos
      | some p => simp [extend_action_with_factor, linear_map_add_single_none]
    | some q =>
      obtain ⟨⟨a, c⟩, hac⟩ := q
      have a_le_c : a ≤ c := hac
      cases o with
      | none =>
        simp only [index_case_classifier] at hb
        have hq : ¬(a = 0 ∧ c = 0) := by
          rintro ⟨rfl, rfl⟩
          simp at hb
        have h_val_bound_12 : (matrix_from_extended_function x.1 + t • symmetric_single_entry_matrix ⟨(a, c), hac⟩) 0 0 = matrix_from_extended_function x.1 0 0 :=
          edge_matrix_offdiag_unchanged _ _ _ hq fun h => hq ⟨h.2, h.1⟩
        simp [extend_action_with_factor, linear_map_add_single_edge, schur_prefactor, h_val_bound_12]
      | some p =>
        obtain ⟨⟨i, j⟩, hij⟩ := p
        have hij' : i ≤ j := hij
        have kernel_nonzero : ¬(a = i ∧ c = j) := by
          rintro ⟨rfl, rfl⟩
          exact h_base_change_pos rfl
        simp only [index_case_classifier] at hb
        rw [hsome, show extend_action_with_factor (g := g + 1) matrix_invert_step schur_prefactor x.1 (some ⟨(i, j), hij⟩) =
          matrix_to_symmetric_form (matrix_invert_step (matrix_from_extended_function x.1)) ⟨(i, j), hij⟩ from rfl]
        apply transformed_matrix_entry_congruence <;>
          apply edge_matrix_offdiag_unchanged <;>
          simp only [Fin.ext_iff, Fin.le_def, Fin.val_zero] at hb kernel_nonzero a_le_c hij' ⊢ <;>
          split_ifs at hb <;> omega

end bounded_height_framework_2.gaussian_theta_transformations
