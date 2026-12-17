import Proofs.rational_bound_monotone
import Proofs.centralizer_adjoin_approx
import Proofs.rational_approx_bounds

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.B.bounded_pseudoinverse_matrix_approx.Q
open Matrix almost_complex_lattice_automorphic almost_complex_lattice_automorphic.L
open approximation_growth_bounds (growth_param_conditions E Le)

variable {B j R : ℕ} {q : ℚ}
theorem height_invariance_under_inverse (h : rational_bounded_by B q) : rational_bounded_by B q⁻¹ := by
  rcases eq_or_ne q 0 with rfl | z
  · rwa [_root_.inv_zero]
  exact ⟨by simpa [Rat.num_inv, Int.natAbs_mul, Int.natAbs_sign_of_ne_zero (Rat.num_ne_zero.2 z)] using h.2,
    by rw [Rat.den_inv_of_ne_zero z]; exact h.1⟩
theorem predicate_multiplicative_over_product {ι : Type} {f : ι → ℚ} (s : Finset ι) (h : ∀ i, rational_bounded_by B (f i)) : rational_bounded_by (B ^ s.card) (∏ i ∈ s, f i) := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨by simp, by simp⟩
  | cons a s ha ih => rw [Finset.prod_cons, Finset.card_cons, pow_succ']; exact bounded_mul_monotonicity_growth_bounds (h a) ih
section
variable {κ : Type} [Fintype κ] [DecidableEq κ] {M : Matrix κ κ ℚ} (g : growth_param_conditions R) (l : Fintype.card κ ≤ R) (h : matrix_entry_bound_diophantine_approximation_bounds_7 j R M)
include g l h
theorem path_lifting_at_shifted_index_five : bounded_at_level (j + 5) R M.det := by
  rw [det_apply]
  refine bounded_at_level.height_sum_le_bounded_arithmetic_instances_3 g (Fintype.card_perm (α := κ) ▸ (Le.le_of_le_R l).le_factorial) fun σ => ?_
  have : bounded_at_level (j + 2) R (∏ i, M (σ i) i) := ⟨_, predicate_multiplicative_over_product _ fun i => (h _ i).bound_witness g, Le.pow (fun _ => le_rfl) (.le_of_le_R l)⟩
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e | e <;> rw [e]
  · rwa [one_smul]
  · rw [Units.neg_smul, one_smul]; exact this.neg_2
theorem matrix_entrywise_approx_at_shifted_index_six : matrix_entry_bound_diophantine_approximation_bounds_7 (j + 6) R M⁻¹ := by
  rw [inv_def, Ring.inverse_eq_inv']
  refine matrix_entry_bound_diophantine_approximation_bounds_7.smul ((path_lifting_at_shifted_index_five g l h).imp fun _ a => ⟨height_invariance_under_inverse a.1, a.2⟩) fun x y => adjugate_apply M x y ▸ path_lifting_at_shifted_index_five g l fun u v => ?_
  rw [updateRow_apply, Pi.single_apply]
  split_ifs
  exacts [bounded_at_level.one_2, bounded_at_level.ite_bound False bounded_at_level.one_2, h u v]
end
theorem linear_combination_of_evaluations : almost_complex_lattice_automorphic.centralizer_adjoin_approximation.pseudo_inverse_existence := fun a b _ _ R A g la lb h => by
  classical
  obtain ⟨κ, _, _, f, l, e⟩ := rapid_growth_sequence A
  have m : ∀ j, matrix_entry_bound_diophantine_approximation_bounds_7 j R (A.submatrix id f) := fun j x y => .le_of_le_R (h _ _) le_rfl
  have t : ∀ j, matrix_entry_bound_diophantine_approximation_bounds_7 j R (A.submatrix id f)ᵀ := fun j x y => m j y x
  exact ⟨_, e, fun x y => bounded_at_level.approximate_function (k := 0) g (matrix_entry_bound_diophantine_approximation_bounds_7.mul g (l.trans lb) (matrix_entry_bound_diophantine_approximation_bounds_7.mul g (l.trans lb) (fun x y => matrix_entry_bound_diophantine_approximation_bounds_7.one_2 x (f y))
    (matrix_entrywise_approx_at_shifted_index_six g (l.trans lb) (matrix_entry_bound_diophantine_approximation_bounds_7.mul g la (t 0) (m 0)))) (t _) x y)⟩
end fast_growing_bounds_algebraic.B.bounded_pseudoinverse_matrix_approx.Q
