import Proofs.witt_vector_functional_properties
import Proofs.approximation_distance_conv
import Proofs.row_ops_mod_pn
import Proofs.witt_vector_elementary_matrix
import Proofs.teichmuller_matrix_approximation

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.pair_nonvanishing_indexed_family
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant.module_map_teichmuller (sub_equiv_mapped_inductive witt_congruence_pair map_field_element)

namespace elementary_matrix_witt

variable {p : ℕ} {σ : Type} [DecidableEq σ]

section section_block
variable [Fact p.Prime]

def elem_matrix_add_one (α γ : σ) (y : witt_vector_over_Zp p) : Matrix σ σ (witt_vector_over_Zp p) := 1 + Matrix.single α γ y

theorem teichmuller_entry_mul [Fintype σ] {α γ : σ} (kernel_nonzero : α ≠ γ) (x y : witt_vector_over_Zp p) : elem_matrix_add_one α γ x * elem_matrix_add_one α γ y =
    elem_matrix_add_one α γ (x + y) := by
  simp only [elem_matrix_add_one, add_mul, mul_add, one_mul, mul_one,
      Matrix.single_mul_single_of_ne _ _ _ _ kernel_nonzero.symm, add_zero,
    Matrix.single_add]
  abel

theorem teichmuller_entry_isUnit [Fintype σ] {α γ : σ} (kernel_nonzero : α ≠ γ) (y : witt_vector_over_Zp p) : IsUnit (elem_matrix_add_one α γ y) :=
  IsUnit.of_mul_eq_one (elem_matrix_add_one α γ (-y)) (by
      rw [teichmuller_entry_mul kernel_nonzero, add_neg_cancel, elem_matrix_add_one, Matrix.single_zero, add_zero])

theorem unit_matrix_satisfies_dual_frame_condition [Fintype σ] {w : Matrix σ σ (witt_vector_over_Zp p)} (h : IsUnit w) : matrix_submodule_retraction w := by
  have h' := h.map (WittVector.constantCoeff (p := p) (R := probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)).mapMatrix
  have := Matrix.linearIndependent_rows_of_isUnit h'
  unfold matrix_submodule_retraction
  convert this using 1
  funext a l
  simp [Matrix.row, WittVector.constantCoeff_apply]

theorem row_add_update_decomposition {α γ : σ} (kernel_nonzero : α ≠ γ) (y : witt_vector_over_Zp p) :
    (1 : Matrix σ σ (witt_vector_over_Zp p)).updateRow α
        (Pi.single α (1 : witt_vector_over_Zp p) + y • (Pi.single γ (1 : witt_vector_over_Zp p) : σ → witt_vector_over_Zp p)) =
      elem_matrix_add_one α γ y := by
  refine Matrix.ext fun r c => ?_
  by_cases hr : r = α
  · subst hr
    by_cases hc : c = r
    · subst hc; simp [elem_matrix_add_one, Matrix.updateRow_apply, kernel_nonzero.symm]
    · by_cases hc' : c = γ
      · subst hc'; simp [elem_matrix_add_one, Matrix.updateRow_apply, hc, Matrix.one_apply_ne kernel_nonzero]
      · simp [elem_matrix_add_one, Matrix.updateRow_apply, hc, hc', Ne.symm hc, Ne.symm hc']
  · simp [elem_matrix_add_one, Matrix.updateRow_apply, hr, Ne.symm hr]

def int_elem_matrix (α γ : σ) (c : ℤ) : Matrix σ σ ℤ := 1 + Matrix.single α γ c

theorem teichmuller_entry_int_cast_compat (α γ : σ) (c : ℤ) :
    (int_elem_matrix α γ c).map (Int.cast : ℤ → witt_vector_over_Zp p) = elem_matrix_add_one α γ (c : witt_vector_over_Zp p) := by
  refine Matrix.ext fun r c => ?_
  simp only [int_elem_matrix, elem_matrix_add_one, Matrix.map_apply, Matrix.add_apply, Matrix.one_apply,
      Matrix.single_apply]
  split_ifs <;> simp

omit [Fact p.Prime] in
theorem teichmuller_entry_function_update [Fintype σ] {n : ℕ} (E : σ → product_finite_type → ZMod (p ^ n)) {α γ : σ} (kernel_nonzero : α ≠ γ)
    (c : ℕ) :
    (fun β ω => ∑ δ, ((int_elem_matrix α γ ((p : ℤ) ^ c)) β δ : ZMod (p ^ n)) * E δ ω) =
      Function.update E α (fun ω => E α ω + (p : ZMod (p ^ n)) ^ c * 1 * E γ ω) := by
  funext β ω
  by_cases hβ : β = α
  · subst hβ
    simp [int_elem_matrix, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply, add_mul,
        Finset.sum_add_distrib]
  · simp [int_elem_matrix, hβ, Ne.symm hβ, Matrix.add_apply, Matrix.one_apply]

theorem antitone_elem_matrix_teichmuller {n : ℕ} (b : Fin n → ℝ≥0) {l l' : ℕ} (h : l ≤ l') : tag_of b l' ≤ tag_of b l := by
  unfold tag_of
  refine Finset.sum_le_sum fun j _ => ?_
  split_ifs with h1 h2 <;> first | exact le_rfl | positivity | omega

def diag_scale_matrix (γ : σ) (s : witt_vector_over_Zp p) (w : Matrix σ σ (witt_vector_over_Zp p)) : Matrix σ σ (witt_vector_over_Zp p) :=
  Matrix.of fun r c => (if r = γ then s else 1) * w r c

theorem isUnit_2 [Fintype σ] (γ : σ) {s : witt_vector_over_Zp p} (hs : IsUnit s) {w : Matrix σ σ (witt_vector_over_Zp p)}
    (hw : IsUnit w) :
    IsUnit (diag_scale_matrix γ s w) := by
  have e : diag_scale_matrix γ s w = Matrix.diagonal (fun r => if r = γ then s else 1) * w := by
    refine Matrix.ext fun r c => ?_
    simp [diag_scale_matrix, Matrix.diagonal_mul]
  rw [e]
  refine IsUnit.mul ((Matrix.isUnit_diagonal).2 (Pi.isUnit_iff.2 fun r => ?_)) hw
  split_ifs
  · exact hs
  · exact isUnit_one

theorem teichmuller_commute {α γ : σ} (kernel_nonzero : α ≠ γ) (t : (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)ˣ) (z : witt_vector_over_Zp p) :
    teichmuller_column_update_algebraic_number_theory_minkowski_3 γ t (diag_scale_matrix γ (WittVector.teichmuller p
        ((t⁻¹ : (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)ˣ) : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (elem_matrix_add_one α γ z)) =
      elem_matrix_add_one α γ (z * WittVector.teichmuller p (t : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) := by
  have ht : WittVector.teichmuller p (t : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) * WittVector.teichmuller p
      ((t⁻¹ : (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)ˣ) : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) = 1 := by
    rw [← map_mul, Units.mul_inv, map_one]
  simp only [Units.val_inv_eq_inv_val] at ht
  refine Matrix.ext fun r c => ?_
  by_cases hc : c = γ
  · subst hc
    by_cases hr : r = c
    · subst hr
      simp only [teichmuller_column_update_algebraic_number_theory_minkowski_3, diag_scale_matrix, elem_matrix_add_one, Matrix.of_apply, Matrix.add_apply,
          Matrix.single_apply, ite_true, kernel_nonzero,
        false_and, ite_false, add_zero, Matrix.one_apply_eq, mul_one, Units.val_inv_eq_inv_val]
      exact ht
    · by_cases h_case_eq : r = α
      · subst h_case_eq; simp [teichmuller_column_update_algebraic_number_theory_minkowski_3, diag_scale_matrix, elem_matrix_add_one, Matrix.single_apply, hr, mul_comm]
      · simp [teichmuller_column_update_algebraic_number_theory_minkowski_3, diag_scale_matrix, elem_matrix_add_one, Matrix.single_apply, hr, Ne.symm h_case_eq,
            Matrix.one_apply_ne hr]
  · by_cases hr : r = γ
    · subst hr; simp [teichmuller_column_update_algebraic_number_theory_minkowski_3, diag_scale_matrix, elem_matrix_add_one, Matrix.single_apply, hc, Ne.symm hc,
          Matrix.one_apply_ne (Ne.symm hc)]
    · simp [teichmuller_column_update_algebraic_number_theory_minkowski_3, diag_scale_matrix, elem_matrix_add_one, Matrix.single_apply, hc, Ne.symm hc, hr]

theorem identity_matrix_elem_matrix_teichmuller (γ : σ) (t : (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)ˣ) :
    teichmuller_column_update_algebraic_number_theory_minkowski_3 γ t (1 : Matrix σ σ (witt_vector_over_Zp p)) =
        diag_scale_matrix γ (WittVector.teichmuller p (t : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) 1 := by
  refine Matrix.ext fun r c => ?_
  by_cases hc : c = γ
  · subst hc
    by_cases hr : r = c
    · subst hr; simp [teichmuller_column_update_algebraic_number_theory_minkowski_3, diag_scale_matrix]
    · simp [teichmuller_column_update_algebraic_number_theory_minkowski_3, diag_scale_matrix, hr, Matrix.one_apply_ne hr]
  · by_cases hr : r = c
    · subst hr; simp [teichmuller_column_update_algebraic_number_theory_minkowski_3, diag_scale_matrix, hc]
    · simp [teichmuller_column_update_algebraic_number_theory_minkowski_3, diag_scale_matrix, hc, Matrix.one_apply_ne hr]

end section_block

section Rule
variable [Fact p.Prime] [Fintype σ]
variable [NeZero p] {W : probabilistic_independence_bounds.alg_closure_zmod_p_probabilistic_independence_bounds p} {n : ℕ} {ζ : greedy_basis_inductive W n} {ξ : morphism_family_type W n}

theorem preserves_xi (hU : unit_row_scaling_invariance ξ) (E : σ → product_finite_type → ZMod (p ^ n)) (a : σ × Fin n → ℝ≥0) (γ : σ)
    {s : witt_vector_over_Zp p}
    (hs : IsUnit s) {w : Matrix σ σ (witt_vector_over_Zp p)} (hE : uniform_random_variable fun ω β => E β ω) (hw : IsUnit w) :
    ξ E (diag_scale_matrix γ s w) a = ξ E w a :=
  hU E w a (fun r => if r = γ then s else 1) hE (unit_matrix_satisfies_dual_frame_condition hw) fun r => by
    split_ifs
    · exact hs
    · exact isUnit_one

theorem teichmuller_entry_xi_eq_zeta (lim : p_adic_separation_and_convergence) (hξ : xi_structure ζ ξ) (hU : unit_row_scaling_invariance ξ) (a : σ × Fin n → ℝ≥0)
    {α γ : σ}
    (kernel_nonzero : α ≠ γ) (i : ℕ) (h_pos_zero_two : ∀ m, tag_of (fun j => a (α, j)) (m + i) ≤ tag_of (fun j => a (γ, j)) m)
    (k : ℕ) :
    ∀ j, n ≤ j + k → ∀ (E : σ → product_finite_type → ZMod (p ^ n)) (χ : witt_vector_over_Zp p), (uniform_random_variable fun ω β => E β ω) →
      ξ E (elem_matrix_add_one α γ ((p : witt_vector_over_Zp p) ^ (i + j) * χ)) a = ζ E a := by
  induction k with
  | zero =>
    intro j hj E χ hE
    rw [hξ.congr E _ 1 a hE (unit_matrix_satisfies_dual_frame_condition (teichmuller_entry_isUnit kernel_nonzero _)) ?_, hξ.base E a hE]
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
    set u : (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)ˣ := Units.mk0 (t 0) h0
    set s : witt_vector_over_Zp p := WittVector.teichmuller p ((u⁻¹ : (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)ˣ) : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
    have height_one_spectrum_of_maximal : WittVector.teichmuller p (u : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) * s = 1 := by
      rw [← map_mul, Units.mul_inv, map_one]
    have hs : IsUnit s := IsUnit.of_mul_eq_one _ (by rw [mul_comm]; exact height_one_spectrum_of_maximal)
    set z : witt_vector_over_Zp p := (p : witt_vector_over_Zp p) ^ (i + j) + (p : witt_vector_over_Zp p) ^ (i + (j + 1)) * (χ' * s)
    have hz : z * WittVector.teichmuller p (u : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) = (p : witt_vector_over_Zp p) ^ (i + j) * χ := by
      rw [hχ]
      have hts' := height_one_spectrum_of_maximal
      simp only [u, Units.val_mk0] at hts'
      simp only [z, u, Units.val_mk0]
      linear_combination ((p : witt_vector_over_Zp p) ^ (i + (j + 1)) * χ') * hts'
    have hF := teichmuller_entry_function_update (p := p) E kernel_nonzero (i + j)
    have h_k_exists : uniform_random_variable fun ω β => ∑ δ, ((int_elem_matrix α γ ((p : ℤ) ^ (i + j))) β δ : ZMod (p ^ n)) * E
        δ ω := by
      have hF' : ∀ β ω, ∑ δ, ((int_elem_matrix α γ ((p : ℤ) ^ (i + j))) β δ : ZMod (p ^ n)) * E δ ω =
          Function.update E α (fun ω => E α ω + (p : ZMod (p ^ n)) ^ (i + j) * 1 * E γ ω) β ω :=
              fun β ω =>
        congrFun (congrFun hF β) ω
      simp only [hF']
      convert row_ops_weighted_comb.independence_add_left hE kernel_nonzero isUnit_one ((p : ZMod (p ^ n)) ^ (i + j) * 1) using 3
      simp [Function.update_apply]
    have tag_bound : ∀ m, tag_of (fun l => a (α, l)) (m + (i + j)) ≤ tag_of (fun l => a (γ, l)) m := fun m =>
      (antitone_elem_matrix_teichmuller _ (by omega)).trans (h_pos_zero_two m)
    have hmid : ξ E (elem_matrix_add_one α γ z) a = ζ E a := by
      have e : elem_matrix_add_one α γ z = elem_matrix_add_one α γ ((p : witt_vector_over_Zp p) ^ (i + (j + 1)) * (χ' * s)) *
          (int_elem_matrix α γ ((p : ℤ) ^ (i + j))).map (Int.cast : ℤ → witt_vector_over_Zp p) := by
        have hz' : (p : witt_vector_over_Zp p) ^ (i + (j + 1)) * (χ' * s) +
            (((p : ℤ) ^ (i + j) : ℤ) : witt_vector_over_Zp p) = z := by
          simp only [z]; push_cast; ring
        rw [teichmuller_entry_int_cast_compat, teichmuller_entry_mul kernel_nonzero, hz']
      rw [e, ← hξ.pull E _ _ a hE h_k_exists (unit_matrix_satisfies_dual_frame_condition (teichmuller_entry_isUnit kernel_nonzero _)),
        ih (j + 1) (by omega) _ (χ' * s) h_k_exists, hF, hξ.shear_map E a α γ (i + j) 1 kernel_nonzero hE tag_bound]
    obtain ⟨N, -, hN⟩ := hξ.normalized_weyl_element E γ hE
    have hA := hN (diag_scale_matrix γ s (elem_matrix_add_one α γ z)) a u
        (unit_matrix_satisfies_dual_frame_condition (isUnit_2 γ hs (teichmuller_entry_isUnit kernel_nonzero z)))
    beta_reduce at hA
    rw [teichmuller_commute kernel_nonzero, hz, preserves_xi hU E a γ hs hE (teichmuller_entry_isUnit kernel_nonzero z),
        hmid] at hA
    have hB := hN (1 : Matrix σ σ (witt_vector_over_Zp p)) a u (unit_matrix_satisfies_dual_frame_condition isUnit_one)
    beta_reduce at hB
    rw [identity_matrix_elem_matrix_teichmuller, preserves_xi hU E a γ (IsUnit.of_mul_eq_one _ height_one_spectrum_of_maximal) hE isUnit_one,
      hξ.base E a hE] at hB
    exact (lim p W.M _).2.1 _ _ hA hB

end Rule

end elementary_matrix_witt

open elementary_matrix_witt in
theorem instance_witt_vector_teichmuller_main_properties : elementary_matrix_witt := by
  intro lim p _ _ W n ζ ξ κ _ _ _ hξ _ hU σ _ _ E a α γ i χ kernel_nonzero hE h_pos_zero_two
  rw [row_add_update_decomposition kernel_nonzero]
  simpa using teichmuller_entry_xi_eq_zeta lim hξ hU a kernel_nonzero i h_pos_zero_two n 0 (by omega) E χ hE

end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.pair_nonvanishing_indexed_family

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.pair_nonvanishing_indexed_family
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant.module_map_teichmuller (sub_equiv_mapped_inductive witt_congruence_pair map_field_element)

namespace sparse_matrix_entropy_witt_vector

variable {p : ℕ} [Fact p.Prime]

theorem unit_scalar_preserves_distance_sparse_matrix_entropy_witt_vector {L : Type*} [valued_complete_lattice L] (e : entropy_decomposition_determinant.module_map_teichmuller.val_preserving_equiv_subgroup L) (x y : step_function_structure_entropy_decomposition_determinant L) :
    dist (e • x) (e • y) = dist x y :=
  step_function_structure_entropy_decomposition_determinant.norm_preserving_implies_dist_preserving _ _ _ (entropy_decomposition_determinant.module_map_teichmuller.val_preserving_equiv_subgroup.smul_distance_invariant e x y)

def integer_sign_vector {A B : Type} [DecidableEq A] [DecidableEq B] (b : B) (l : A) (d : ℤ) :
    Matrix Unit (A ⊕ B) ℤ :=
  Matrix.of fun _ x => (Pi.single (Sum.inr b) 1 : A ⊕ B → ℤ) x + d *
      (Pi.single (Sum.inl l) 1 : A ⊕ B → ℤ) x

theorem elementary_matrix_sum_eval {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] {q : ℕ}
    (b : B) (l : A) (d : ℤ)
    (Y : A ⊕ B → ZMod q) (u : Unit) :
    ∑ x, ((integer_sign_vector b l d u x : ℤ) : ZMod q) * Y x = Y (Sum.inr b) + d * Y (Sum.inl l) := by
  simp [integer_sign_vector, add_mul, Finset.sum_add_distrib, Pi.single_apply]

theorem elementary_matrix_preserves {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] {q : ℕ}
    [NeZero q]
    {Y : A ⊕ B → product_finite_type → ZMod q} (hY : uniform_random_variable fun ω α => Y α ω) (b : B) (l : A) (d : ℤ) :
    uniform_random_variable fun ω => Y (Sum.inr b) ω + d * Y (Sum.inl l) ω := by
  let f : (A ⊕ B → ZMod q) →+ ZMod q :=
    { toFun := fun g => g (Sum.inr b) + d * g (Sum.inl l), map_zero' := by simp,
      map_add' := fun _ _ => by simp only [Pi.add_apply]; ring }
  have hf : Function.Surjective f := fun x => ⟨Pi.single (Sum.inr b) x, by simp [f]⟩
  exact hY.comp (probabilistic_independence_bounds.surj_hom_preserves_independence f hf)

theorem trivial_index {q : ℕ} [NeZero q] {E : product_finite_type → ZMod q} (hE : uniform_random_variable E) : uniform_random_variable fun ω (_ : Unit) =>
    E ω := by
  let f : ZMod q →+ (Unit → ZMod q) :=
    { toFun := fun x _ => x, map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hf : Function.Surjective f := fun g => ⟨g (), funext fun _ => rfl⟩
  exact hE.comp (probabilistic_independence_bounds.surj_hom_preserves_independence f hf)

theorem coeff_zero_nonzero_implies {C : Type} (w : Matrix Unit C (witt_vector_over_Zp p)) (x : C) (h : (w () x).coeff 0 ≠ 0) :
    matrix_submodule_retraction w := by
  refine linearIndependent_unique_iff.2 fun e => h ?_
  exact congrFun e x

theorem shifted_eval_eq_restricted_eval {W : probabilistic_independence_bounds.alg_closure_zmod_p_probabilistic_independence_bounds p} [NeZero p] {n : ℕ} {ζ : greedy_basis_inductive W n}
    {ξ : morphism_family_type W n} {κ : ℝ}
    (rule : good_morphism_structure ζ ξ κ) {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    {Y : A ⊕ B → product_finite_type → ZMod (p ^ n)} (hY : uniform_random_variable fun ω α => Y α ω) (b : B) (l : A) (d : ℤ)
    (a : Unit × Fin n → ℝ≥0) :
    ξ Y ((integer_sign_vector b l d).map (Int.cast : ℤ → witt_vector_over_Zp p)) a =
      ζ (fun _ : Unit => fun ω => Y (Sum.inr b) ω + d * Y (Sum.inl l) ω) a := by
  have hU := trivial_index (elementary_matrix_preserves hY b l d)
  have e : (fun (u : Unit) ω => ∑ x, ((integer_sign_vector b l d u x : ℤ) : ZMod (p ^ n)) * Y x ω) =
      fun _ ω => Y (Sum.inr b) ω + d * Y (Sum.inl l) ω :=
    funext fun u => funext fun ω => elementary_matrix_sum_eval b l d (fun x => Y x ω) u
  have pull := rule.pull Y (integer_sign_vector b l d) (1 : Matrix Unit Unit (witt_vector_over_Zp p)) a hY
    (by simpa only [elementary_matrix_sum_eval] using hU)
    (coeff_zero_nonzero_implies _ () (by simp))
  rw [e, Matrix.one_mul, rule.base _ a hU] at pull
  exact pull.symm

theorem entropy_subtraction_bound {q : ℕ} {U X X' : product_finite_type → ZMod q} (hX : probabilistic_independence_bounds.Loc X) (hX' : probabilistic_independence_bounds.Loc X')
    (d : ℤ) :
    probabilistic_independence_bounds.H (fun ω => (U ω + d * X ω) - (U ω + d * X' ω)) ≤ probabilistic_independence_bounds.H fun ω =>
        X ω - X' ω := by
  have e : (fun ω => (U ω + d * X ω) - (U ω + d * X' ω)) = fun ω => (d : ZMod q) * (X ω - X' ω) :=
    funext fun ω => by ring
  rw [e]
  exact probabilistic_independence_bounds.entropy_monotone_deterministic_map ((hX.shifted_pair hX').pair_is_dependent fun ω ω' h => congrArg (fun x => x.1 - x.2) h)
    fun ω ω' h => congrArg (fun x => (d : ZMod q) * x) h

theorem dist_bound_via_entropy {W : probabilistic_independence_bounds.alg_closure_zmod_p_probabilistic_independence_bounds p} [NeZero p] {n : ℕ} {ζ : greedy_basis_inductive W n}
    {ξ : morphism_family_type W n} {κ κ₁ : ℝ}
    {l : ℝ≥0} (rule : good_morphism_structure ζ ξ κ) (hz : minkowski_functional_axioms ζ κ κ₁ l) {A B : Type} [Fintype A]
        [DecidableEq A] [Fintype B]
    [DecidableEq B] {Z Z' : A → product_finite_type → ZMod (p ^ n)} {V : B → product_finite_type → ZMod (p ^ n)}
    (hY : uniform_random_variable fun ω α => Sum.elim Z V α ω) (hY' : uniform_random_variable fun ω α => Sum.elim Z' V α ω) (b : B)
    (k : A) (d : ℤ)
    (j : Fin n) :
    dist (ξ (Sum.elim Z V) ((integer_sign_vector b k d).map (Int.cast : ℤ → witt_vector_over_Zp p)) (Pi.single ((), j) 1))
        (ξ (Sum.elim Z' V) ((integer_sign_vector b k d).map (Int.cast : ℤ → witt_vector_over_Zp p)) (Pi.single ((), j) 1)) ≤
      4 * l * √(probabilistic_independence_bounds.H fun ω => Z k ω - Z' k ω) := by
  rw [shifted_eval_eq_restricted_eval rule hY, shifted_eval_eq_restricted_eval rule hY']
  refine (hz.mod _ _ _ (elementary_matrix_preserves hY b k d) (elementary_matrix_preserves hY' b k d)).trans ?_
  have morphism_evaluation_at_points : probabilistic_independence_bounds.Loc fun ω => Z k ω := hY.1.pair_is_dependent fun ω ω' e => congrFun e (Sum.inl k)
  have hZ' : probabilistic_independence_bounds.Loc fun ω => Z' k ω := hY'.1.pair_is_dependent fun ω ω' e => congrFun e (Sum.inl k)
  have hH := entropy_subtraction_bound (U := V b) morphism_evaluation_at_points hZ' d
  have hs : ∑ i, (Pi.single ((), j) 1 : Unit × Fin n → ℝ≥0) ((), i) = 1 := by simp [Pi.single_apply]
  simp only [Sum.elim_inr, Sum.elim_inl, hs, NNReal.coe_one, mul_one]
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hH) (by positivity)

theorem zero_coefficient_indicator_equals_sparse_sign_vector {A B : Type} [DecidableEq A] [DecidableEq B] (b : B) (k : A) (c : ℕ) :
    pair_indicator_matrix_entry b k c (0 : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) = (integer_sign_vector b k 0).map (Int.cast : ℤ → witt_vector_over_Zp p) := by
  ext u x
  rcases x with x | x <;> simp [pair_indicator_matrix_entry, integer_sign_vector, Pi.single_apply]

theorem teichmuller_shifted_matrix_eq {A B : Type} [DecidableEq A] [DecidableEq B] (b : B) (k : A) (c : ℕ)
    (t : (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)ˣ) :
    teichmuller_column_update_algebraic_number_theory_minkowski_3 (Sum.inr b) t (pair_indicator_matrix_entry b k c (t : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) = Matrix.of fun u x =>
      WittVector.teichmuller p (t : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) * (integer_sign_vector b k ((p : ℤ) ^ c)).map
          (Int.cast : ℤ → witt_vector_over_Zp p) u x := by
  ext u x
  rcases x with x | x <;> simp [pair_indicator_matrix_entry, integer_sign_vector, teichmuller_column_update_algebraic_number_theory_minkowski_3, Pi.single_apply] <;> split_ifs <;>
      simp [mul_comm]

end sparse_matrix_entropy_witt_vector

open sparse_matrix_entropy_witt_vector diagonal_teichmuller_approximation in
theorem strong_bounded_distance_condition_witt_vector_teichmuller_main_properties_2 : sparse_matrix_entropy_witt_vector := by
  intro h_intro_6 p _ _ W n ζ ξ κ _ _ _ _ rule κ₁ l hz A B _ _ _ _ Z Z' V hY hY' h_g_d_c b k c t j
  by_cases ht : t = 0
  · subst ht
    rw [zero_coefficient_indicator_equals_sparse_sign_vector]
    exact dist_bound_via_entropy rule hz hY hY' b k 0 j
  set unit_type_decidable : (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)ˣ := Units.mk0 t ht
  set r := (integer_sign_vector b k ((p : ℤ) ^ c)).map (Int.cast : ℤ → witt_vector_over_Zp p)
  set a : Unit × Fin n → ℝ≥0 := Pi.single ((), j) 1
  obtain ⟨N, hN, hN'⟩ := h_g_d_c b
  have h_extra_12 : matrix_submodule_retraction (pair_indicator_matrix_entry b k c t) := coeff_zero_nonzero_implies _ (Sum.inr b) (by simp [pair_indicator_matrix_entry])
  have height_bound_bilinear : matrix_submodule_retraction r := coeff_zero_nonzero_implies _ (Sum.inr b) (by simp [r, integer_sign_vector])
  have hu : ∀ _ : Unit, IsUnit (WittVector.teichmuller p t) :=
      fun _ => unit_type_decidable.isUnit.map (WittVector.teichmuller p)
  have scale : ∀ {Y : A ⊕ B → product_finite_type → ZMod (p ^ n)}, (uniform_random_variable fun ω α => Y α ω) →
      ξ Y (teichmuller_column_update_algebraic_number_theory_minkowski_3 (Sum.inr b) unit_type_decidable (pair_indicator_matrix_entry b k c t)) a = ξ Y r a := fun hY => by
    rw [show t = (unit_type_decidable : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) from rfl, teichmuller_shifted_matrix_eq]
    exact rule.unit _ _ _ _ hY height_bound_bilinear hu
  set T := fun D => entropy_decomposition_determinant.module_map_teichmuller.units_to_order_iso (N.tor p D (inverse_iterate_frobenius_units_algebraic_number_theory_minkowski_3 D unit_type_decidable))
  have eventual_property_implies_finite_dim_extension : ∀ {Y : A ⊕ B → product_finite_type → ZMod (p ^ n)}, (uniform_random_variable fun ω α => Y α ω) →
      tor_semi_invariance_property ζ ξ Y (Sum.inr b) N →
        ∃ e : ℝ, ∀ᶠ D in atTop, witt_congruence_pair (T D • ξ Y (pair_indicator_matrix_entry b k c t) a) (ξ Y r a) (e / (p : ℝ) ^ D) :=
    fun hY hN => by
      rw [← scale hY]
      exact hN.2 (pair_indicator_matrix_entry b k c t) a unit_type_decidable h_extra_12
  obtain ⟨c₁, h₁⟩ := eventual_property_implies_finite_dim_extension hY hN
  obtain ⟨c₂, h₂⟩ := eventual_property_implies_finite_dim_extension hY' hN'
  have h_dist_bound_7 : ∀ (y y' : W.M.F) (e : ℝ), 0 ≤ e → witt_congruence_pair y y' e → dist y y' ≤ e :=
    fun y y' e he h => (h_intro_6 p W.M fun _ => y).2.2 y y' e W.mass he h
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨D, obtain_extra, d_bound, h_cardinality_bound, closure_bound⟩ := (h₁.and
      (h₂.and ((c_over_p_pow_D_tends_to_zero (p := p) c₁ (half_pos hε)).and
    (c_over_p_pow_D_tends_to_zero (p := p) c₂ (half_pos hε))))).exists
  have d₁ := h_dist_bound_7 _ _ _ (half_pos hε).le (obtain_extra.mono h_cardinality_bound)
  have d₂ := h_dist_bound_7 _ _ _ (half_pos hε).le (d_bound.mono closure_bound)
  have bound := dist_bound_via_entropy rule hz hY hY' b k ((p : ℤ) ^ c) j
  rw [← unit_scalar_preserves_distance_sparse_matrix_entropy_witt_vector (T D)]
  rw [dist_comm] at d₂
  linarith [dist_triangle4 (T D • ξ (Sum.elim Z V) (pair_indicator_matrix_entry b k c t) a) (ξ (Sum.elim Z V) r a)
      (ξ (Sum.elim Z' V) r a)
    (T D • ξ (Sum.elim Z' V) (pair_indicator_matrix_entry b k c t) a)]

end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.pair_nonvanishing_indexed_family

end

end
