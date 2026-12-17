module

public import Proofs.witt_vector_teichmuller_axioms
public import Proofs.teichmuller_approximation
public import Proofs.row_ops_independence
public import Proofs.cotorsion_add_identities
public import Proofs.zeta_measure_existence
public import Proofs.probabilistic_independence
public import Proofs.sum_map_equivariance

@[expose] public section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.witt_vector_p_adic_framework.witt_vector_fundamentals.witt_vector_teichmuller_main_properties
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space spectral_character_approximation.witt_vector_p_adic_framework
open entropy_decomposition_determinant.module_map_teichmuller (sub_equiv_mapped_inductive corner_distance_structure transported_element)

namespace elementary_matrix_witt

variable {p : ℕ} {σ : Type} [DecidableEq σ]

section section_block
variable [Fact p.Prime]

def elem_matrix_add_one (α γ : σ) (y : witt_vector_over_Zp p) : Matrix σ σ (witt_vector_over_Zp p) := 1 + Matrix.single α γ y

theorem elem_matrix_mul [Fintype σ] {α γ : σ} (kernel_nonzero_2 : α ≠ γ) (x y : witt_vector_over_Zp p) : elem_matrix_add_one α γ x * elem_matrix_add_one α γ y = elem_matrix_add_one α γ (x + y) := by
  simp only [elem_matrix_add_one, add_mul, mul_add, one_mul, mul_one, Matrix.single_mul_single_of_ne _ _ _ _ kernel_nonzero_2.symm, add_zero,
    Matrix.single_add]
  abel

theorem elem_matrix_is_unit [Fintype σ] {α γ : σ} (kernel_nonzero_2 : α ≠ γ) (y : witt_vector_over_Zp p) : IsUnit (elem_matrix_add_one α γ y) :=
  IsUnit.of_mul_eq_one (elem_matrix_add_one α γ (-y)) (by rw [elem_matrix_mul kernel_nonzero_2, add_neg_cancel, elem_matrix_add_one, Matrix.single_zero, add_zero])

theorem unit_matrix_satisfies_dual_frame_condition [Fintype σ] {w : Matrix σ σ (witt_vector_over_Zp p)} (h : IsUnit w) : matrix_linear_independent w := by
  have h' := h.map (WittVector.constantCoeff (p := p) (R := probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)).mapMatrix
  have := Matrix.linearIndependent_rows_of_isUnit h'
  unfold matrix_linear_independent
  convert this using 1
  funext a l
  simp [Matrix.row, WittVector.constantCoeff_apply]

theorem elem_matrix_update_row_eq {α γ : σ} (kernel_nonzero_2 : α ≠ γ) (y : witt_vector_over_Zp p) :
    (1 : Matrix σ σ (witt_vector_over_Zp p)).updateRow α (Pi.single α (1 : witt_vector_over_Zp p) + y • (Pi.single γ (1 : witt_vector_over_Zp p) : σ → witt_vector_over_Zp p)) =
      elem_matrix_add_one α γ y := by
  refine Matrix.ext fun r c => ?_
  by_cases hr : r = α
  · subst hr
    by_cases hc : c = r
    · subst hc; simp [elem_matrix_add_one, Matrix.updateRow_apply, kernel_nonzero_2.symm]
    · by_cases hc' : c = γ
      · subst hc'; simp [elem_matrix_add_one, Matrix.updateRow_apply, hc, Matrix.one_apply_ne kernel_nonzero_2]
      · simp [elem_matrix_add_one, Matrix.updateRow_apply, hc, hc', Ne.symm hc, Ne.symm hc']
  · simp [elem_matrix_add_one, Matrix.updateRow_apply, hr, Ne.symm hr]


def int_elem_matrix (α γ : σ) (c : ℤ) : Matrix σ σ ℤ := 1 + Matrix.single α γ c

theorem int_elem_matrix_map_cast (α γ : σ) (c : ℤ) :
    (int_elem_matrix α γ c).map (Int.cast : ℤ → witt_vector_over_Zp p) = elem_matrix_add_one α γ (c : witt_vector_over_Zp p) := by
  refine Matrix.ext fun r c => ?_
  simp only [int_elem_matrix, elem_matrix_add_one, Matrix.map_apply, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]
  split_ifs <;> simp

omit [Fact p.Prime] in
theorem elem_matrix_action_on_E [Fintype σ] {n : ℕ} (E : σ → product_finite_type → ZMod (p ^ n)) {α γ : σ} (kernel_nonzero_2 : α ≠ γ) (c : ℕ) :
    (fun β ω => ∑ δ, ((int_elem_matrix α γ ((p : ℤ) ^ c)) β δ : ZMod (p ^ n)) * E δ ω) =
      Function.update E α (fun ω => E α ω + (p : ZMod (p ^ n)) ^ c * 1 * E γ ω) := by
  funext β ω
  by_cases hβ : β = α
  · subst hβ
    simp [int_elem_matrix, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply, add_mul, Finset.sum_add_distrib]
  · simp [int_elem_matrix, hβ, Ne.symm hβ, Matrix.add_apply, Matrix.one_apply]

theorem antitone_elem_matrix_teichmuller {n : ℕ} (b : Fin n → ℝ≥0) {l l' : ℕ} (h : l ≤ l') : tag_of b l' ≤ tag_of b l := by
  unfold tag_of
  refine Finset.sum_le_sum fun j _ => ?_
  split_ifs with h1 h2 <;> first | exact le_rfl | positivity | omega

def diag_scale_matrix (γ : σ) (s : witt_vector_over_Zp p) (w : Matrix σ σ (witt_vector_over_Zp p)) : Matrix σ σ (witt_vector_over_Zp p) :=
  Matrix.of fun r c => (if r = γ then s else 1) * w r c

theorem diag_scale_is_unit [Fintype σ] (γ : σ) {s : witt_vector_over_Zp p} (hs : IsUnit s) {w : Matrix σ σ (witt_vector_over_Zp p)} (hw : IsUnit w) :
    IsUnit (diag_scale_matrix γ s w) := by
  have e : diag_scale_matrix γ s w = Matrix.diagonal (fun r => if r = γ then s else 1) * w := by
    refine Matrix.ext fun r c => ?_
    simp [diag_scale_matrix, Matrix.diagonal_mul]
  rw [e]
  refine IsUnit.mul ((Matrix.isUnit_diagonal).2 (Pi.isUnit_iff.2 fun r => ?_)) hw
  split_ifs
  · exact hs
  · exact isUnit_one

theorem teichmuller_elem_conjugation {α γ : σ} (kernel_nonzero_2 : α ≠ γ) (t : (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)ˣ) (z : witt_vector_over_Zp p) :
    teichmuller_column_update_algebraic_number_theory_minkowski_2 γ t (diag_scale_matrix γ (WittVector.teichmuller p ((t⁻¹ : (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)ˣ) : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) (elem_matrix_add_one α γ z)) =
      elem_matrix_add_one α γ (z * WittVector.teichmuller p (t : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) := by
  have ht : WittVector.teichmuller p (t : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) * WittVector.teichmuller p ((t⁻¹ : (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)ˣ) : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) = 1 := by
    rw [← map_mul, Units.mul_inv, map_one]
  simp only [Units.val_inv_eq_inv_val] at ht
  refine Matrix.ext fun r c => ?_
  by_cases hc : c = γ
  · subst hc
    by_cases hr : r = c
    · subst hr
      simp only [teichmuller_column_update_algebraic_number_theory_minkowski_2, diag_scale_matrix, elem_matrix_add_one, Matrix.of_apply, Matrix.add_apply, Matrix.single_apply, ite_true, kernel_nonzero_2,
        false_and, ite_false, add_zero, Matrix.one_apply_eq, mul_one, Units.val_inv_eq_inv_val]
      exact ht
    · by_cases h_case_eq_2 : r = α
      · subst h_case_eq_2; simp [teichmuller_column_update_algebraic_number_theory_minkowski_2, diag_scale_matrix, elem_matrix_add_one, Matrix.single_apply, hr, mul_comm]
      · simp [teichmuller_column_update_algebraic_number_theory_minkowski_2, diag_scale_matrix, elem_matrix_add_one, Matrix.single_apply, hr, Ne.symm h_case_eq_2, Matrix.one_apply_ne hr]
  · by_cases hr : r = γ
    · subst hr; simp [teichmuller_column_update_algebraic_number_theory_minkowski_2, diag_scale_matrix, elem_matrix_add_one, Matrix.single_apply, hc, Ne.symm hc, Matrix.one_apply_ne (Ne.symm hc)]
    · simp [teichmuller_column_update_algebraic_number_theory_minkowski_2, diag_scale_matrix, elem_matrix_add_one, Matrix.single_apply, hc, Ne.symm hc, hr]

theorem teichmuller_diag_identity (γ : σ) (t : (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)ˣ) :
    teichmuller_column_update_algebraic_number_theory_minkowski_2 γ t (1 : Matrix σ σ (witt_vector_over_Zp p)) = diag_scale_matrix γ (WittVector.teichmuller p (t : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) 1 := by
  refine Matrix.ext fun r c => ?_
  by_cases hc : c = γ
  · subst hc
    by_cases hr : r = c
    · subst hr; simp [teichmuller_column_update_algebraic_number_theory_minkowski_2, diag_scale_matrix]
    · simp [teichmuller_column_update_algebraic_number_theory_minkowski_2, diag_scale_matrix, hr, Matrix.one_apply_ne hr]
  · by_cases hr : r = c
    · subst hr; simp [teichmuller_column_update_algebraic_number_theory_minkowski_2, diag_scale_matrix, hc]
    · simp [teichmuller_column_update_algebraic_number_theory_minkowski_2, diag_scale_matrix, hc, Matrix.one_apply_ne hr]

end section_block

section Rule
variable [Fact p.Prime] [Fintype σ]
variable [NeZero p] {W : probabilistic_independence_bounds.alg_closure_zmod_p_probabilistic_independence_bounds p} {n : ℕ} {ζ : greedy_basis_inductive W n} {ξ : encoding_function_type W n}

theorem integral_invariance_under_diag (hU : unit_row_scaling_property ξ) (E : σ → product_finite_type → ZMod (p ^ n)) (a : σ × Fin n → ℝ≥0) (γ : σ) {s : witt_vector_over_Zp p}
    (hs : IsUnit s) {w : Matrix σ σ (witt_vector_over_Zp p)} (hE : uniform_random_variable fun ω β => E β ω) (hw : IsUnit w) :
    ξ E (diag_scale_matrix γ s w) a = ξ E w a :=
  hU E w a (fun r => if r = γ then s else 1) hE (unit_matrix_satisfies_dual_frame_condition hw) fun r => by
    split_ifs
    · exact hs
    · exact isUnit_one

theorem elem_matrix_integral_vanishes (lim : p_adic_separation_and_convergence) (hξ : zeta_xi_axioms ζ ξ) (hU : unit_row_scaling_property ξ) (a : σ × Fin n → ℝ≥0) {α γ : σ}
    (kernel_nonzero_2 : α ≠ γ) (i : ℕ) (h_pos_zero_two : ∀ m, tag_of (fun j => a (α, j)) (m + i) ≤ tag_of (fun j => a (γ, j)) m) (k : ℕ) :
    ∀ j, n ≤ j + k → ∀ (E : σ → product_finite_type → ZMod (p ^ n)) (χ : witt_vector_over_Zp p), (uniform_random_variable fun ω β => E β ω) →
      ξ E (elem_matrix_add_one α γ ((p : witt_vector_over_Zp p) ^ (i + j) * χ)) a = ζ E a := by
  induction k with
  | zero =>
    intro j hj E χ hE
    rw [hξ.congr E _ 1 a hE (unit_matrix_satisfies_dual_frame_condition (elem_matrix_is_unit kernel_nonzero_2 _)) ?_, hξ.base E a hE]
    intro r c
    have e : elem_matrix_add_one α γ ((p : witt_vector_over_Zp p) ^ (i + j) * χ) r c - (1 : Matrix σ σ (witt_vector_over_Zp p)) r c =
        Matrix.single α γ ((p : witt_vector_over_Zp p) ^ (i + j) * χ) r c := by
      simp [elem_matrix_add_one]
    rw [e, Matrix.single_apply]
    split_ifs
    · exact Dvd.dvd.mul_right (pow_dvd_pow _ (by omega)) _
    · exact dvd_zero _
  | succ k ih =>
    intro j hj E χ hE
    obtain ⟨t, χ', hχ'⟩ := teichmuller_approximation_in_p_adic_completion p 1 χ
    simp only [pow_one, Finset.range_one, Finset.sum_singleton, pow_zero, one_mul] at hχ'
    have hχ : χ = WittVector.teichmuller p (t 0) + p * χ' := by rw [← hχ']; ring1
    by_cases h0 : t 0 = 0
    · have e : (p : witt_vector_over_Zp p) ^ (i + j) * χ = (p : witt_vector_over_Zp p) ^ (i + (j + 1)) * χ' := by
        rw [hχ, h0, WittVector.teichmuller_zero]; ring1
      rw [e]
      exact ih (j + 1) (by omega) E χ' hE
    set u : (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)ˣ := Units.mk0 (t 0) h0
    set s : witt_vector_over_Zp p := WittVector.teichmuller p ((u⁻¹ : (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)ˣ) : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)
    have height_one_spectrum_of_maximal : WittVector.teichmuller p (u : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) * s = 1 := by
      rw [← map_mul, Units.mul_inv, map_one]
    have hs : IsUnit s := IsUnit.of_mul_eq_one _ (by rw [mul_comm]; exact height_one_spectrum_of_maximal)
    set z : witt_vector_over_Zp p := (p : witt_vector_over_Zp p) ^ (i + j) + (p : witt_vector_over_Zp p) ^ (i + (j + 1)) * (χ' * s)
    have hz : z * WittVector.teichmuller p (u : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) = (p : witt_vector_over_Zp p) ^ (i + j) * χ := by
      rw [hχ]
      have hts' := height_one_spectrum_of_maximal
      simp only [u, Units.val_mk0] at hts'
      simp only [z, u, Units.val_mk0]
      linear_combination ((p : witt_vector_over_Zp p) ^ (i + (j + 1)) * χ') * hts'
    have hF := elem_matrix_action_on_E (p := p) E kernel_nonzero_2 (i + j)
    have h_k_exists_2 : uniform_random_variable fun ω β => ∑ δ, ((int_elem_matrix α γ ((p : ℤ) ^ (i + j))) β δ : ZMod (p ^ n)) * E δ ω := by
      have hF' : ∀ β ω, ∑ δ, ((int_elem_matrix α γ ((p : ℤ) ^ (i + j))) β δ : ZMod (p ^ n)) * E δ ω =
          Function.update E α (fun ω => E α ω + (p : ZMod (p ^ n)) ^ (i + j) * 1 * E γ ω) β ω := fun β ω =>
        congrFun (congrFun hF β) ω
      simp only [hF']
      convert row_ops_weighted_comb.independence_add_right hE kernel_nonzero_2 isUnit_one ((p : ZMod (p ^ n)) ^ (i + j) * 1) using 3
      simp [Function.update_apply]
    have tag_bound : ∀ m, tag_of (fun l => a (α, l)) (m + (i + j)) ≤ tag_of (fun l => a (γ, l)) m := fun m =>
      (antitone_elem_matrix_teichmuller _ (by omega)).trans (h_pos_zero_two m)
    have hmid : ξ E (elem_matrix_add_one α γ z) a = ζ E a := by
      have e : elem_matrix_add_one α γ z = elem_matrix_add_one α γ ((p : witt_vector_over_Zp p) ^ (i + (j + 1)) * (χ' * s)) *
          (int_elem_matrix α γ ((p : ℤ) ^ (i + j))).map (Int.cast : ℤ → witt_vector_over_Zp p) := by
        have hz' : (p : witt_vector_over_Zp p) ^ (i + (j + 1)) * (χ' * s) + (((p : ℤ) ^ (i + j) : ℤ) : witt_vector_over_Zp p) = z := by
          simp only [z]; push_cast; ring
        rw [int_elem_matrix_map_cast, elem_matrix_mul kernel_nonzero_2, hz']
      rw [e, ← hξ.pull E _ _ a hE h_k_exists_2 (unit_matrix_satisfies_dual_frame_condition (elem_matrix_is_unit kernel_nonzero_2 _)),
        ih (j + 1) (by omega) _ (χ' * s) h_k_exists_2, hF, hξ.rel_update E a α γ (i + j) 1 kernel_nonzero_2 hE tag_bound]
    obtain ⟨N, -, hN⟩ := hξ.normalized_transfer_map E γ hE
    have hA := hN (diag_scale_matrix γ s (elem_matrix_add_one α γ z)) a u (unit_matrix_satisfies_dual_frame_condition (diag_scale_is_unit γ hs (elem_matrix_is_unit kernel_nonzero_2 z)))
    beta_reduce at hA
    rw [teichmuller_elem_conjugation kernel_nonzero_2, hz, integral_invariance_under_diag hU E a γ hs hE (elem_matrix_is_unit kernel_nonzero_2 z), hmid] at hA
    have hB := hN (1 : Matrix σ σ (witt_vector_over_Zp p)) a u (unit_matrix_satisfies_dual_frame_condition isUnit_one)
    beta_reduce at hB
    rw [teichmuller_diag_identity, integral_invariance_under_diag hU E a γ (IsUnit.of_mul_eq_one _ height_one_spectrum_of_maximal) hE isUnit_one,
      hξ.base E a hE] at hB
    exact (lim p W.M _).2.1 _ _ hA hB

end Rule

end elementary_matrix_witt

open elementary_matrix_witt in
theorem witt_vector_row_update_invariance_main : elementary_matrix_witt := by
  intro lim p _ _ W n ζ ξ κ _ _ _ hξ _ hU σ _ _ E a α γ i χ kernel_nonzero_2 hE h_pos_zero_two
  rw [elem_matrix_update_row_eq kernel_nonzero_2]
  simpa using elem_matrix_integral_vanishes lim hξ hU a kernel_nonzero_2 i h_pos_zero_two n 0 (by omega) E χ hE


end spectral_character_approximation.witt_vector_p_adic_framework.witt_vector_fundamentals.witt_vector_teichmuller_main_properties
