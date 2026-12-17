import Proofs.fast_growing_bounds_algebraic
import Proofs.tower_bound_arithmetic

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.algebraic_group_decomposition
open almost_complex_lattice_automorphic almost_complex_lattice_automorphic.algebraic_group_decomposition
open frobenius_lift_framework (graded_structure)
variable {F F' : ℕ → ℕ} {R k n : ℕ} {P : ∀ {n l : ℕ}, graded_structure n l → ℕ → lie_algebra_basis_structure l → Prop} {X : Prop} {e : X = almost_complex_lattice_automorphic.algebraic_group_decomposition.holds_free_lattice_evaluation P}

variable (F P) in
def bounded_gap_property : Prop := ∀ n l (H : graded_structure n l), Std H → ∀ R, growth_param_conditions R → Sc R H.L → ∃ c ≤ F R, 0 < c ∧ ∀ Λ, P H c Λ
variable (F X) in
def state_type_bounded_approximation_arrays (_ : X = almost_complex_lattice_automorphic.algebraic_group_decomposition.holds_free_lattice_evaluation P) : Prop := bounded_gap_property F P
theorem bounded_gap_property.mono (h : bounded_gap_property F P) (a : ∀ R, growth_param_conditions R → F R ≤ F' R) : bounded_gap_property F' P := fun n l H σ R b s =>
  (h n l H σ R b s).imp fun _ c => ⟨c.1.trans (a R b), c.2⟩
theorem R_at_least_99 (h : growth_param_conditions R) : 99 ≤ R := le_trans (by norm_num) h
theorem partial_sum_bound_by_A (h : growth_param_conditions R) (a : k < R) : structure_equiv_lift R k ≤ A 1 R := by
  have p : ∀ x, 2 ^ x ≤ ack 3 x := fun x => by have := Nat.one_le_two_pow (n := x); rw [ack_three, pow_add]; omega
  have q : ∀ {x y}, x ≤ y → 2 ^ x ≤ ack 3 y := fun b => (p _).trans (ack_mono_right 3 b)
  have r := Nat.lt_two_pow_self (n := R)
  have s : R * R ≤ 2 ^ R := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' ((by omega : 4 ≤ 99).trans (R_at_least_99 h))
    clear * -
    induction m with
    | zero => norm_num
    | succ m ih => rw [add_right_comm, pow_succ]; nlinarith
  calc structure_equiv_lift R k ≤ (2 ^ R) ^ R ^ k := Nat.pow_le_pow_left r.le _
    _ = 2 ^ R ^ (k + 1) := by rw [← pow_mul, pow_succ']
    _ ≤ ack 3 (ack 3 (ack 4 R)) := q (((Nat.pow_le_pow_left r.le _).trans (pow_mul 2 R _).ge).trans
      (q (((Nat.mul_le_mul_left R a).trans s).trans ((p R).trans (ack_mono_left R (by omega : 3 ≤ 4))))))
    _ = ack 4 (R + 1 + 1) := by rw [ack_succ_succ, ack_succ_succ]
    _ ≤ ack 6 R := (ack_succ_right_le_ack_succ_left _ _).trans (ack_succ_right_le_ack_succ_left _ _)
theorem spectrum_integer_gap_bound (g : fast_growing_structure F) (h : growth_param_conditions R) (a : k ≤ 98 := by omega) : structure_equiv_lift R k ≤ F R := (partial_sum_bound_by_A h (by have := R_at_least_99 h; omega)).trans
  ((Function.monotone_iterate_of_id_le (f := ack 6) (fun x => (lt_ack_right 6 x).le) (by omega : 1 ≤ 9) R).trans (g.le R))
theorem state_type_bounded_approximation_arrays.to (h : state_type_bounded_approximation_arrays (structure_equiv_lift · k) X e) (g : fast_growing_structure F) (a : k ≤ 98 := by omega) : state_type_bounded_approximation_arrays F X e := bounded_gap_property.mono h fun _ b => spectrum_integer_gap_bound g b a
theorem constant_coeff_preserves_vanishing_pair {L : structure_alt_jac n} (h : growth_param_conditions R) (s : Sc R L) : 99 ≤ R ∧ n ≤ R ∧ R ≤ structure_equiv_lift R 3 ∧ (n + 1) ^ n ≤ structure_equiv_lift R 3 ∧ n ^ n ≤ structure_equiv_lift R 3 ∧ n ^ n * n ≤ structure_equiv_lift R 3 ∧
    99 * structure_equiv_lift R 3 ≤ structure_equiv_lift R 4 ∧ 99 * structure_equiv_lift R 4 ≤ structure_equiv_lift R 5 ∧ 99 * structure_equiv_lift R 5 ≤ structure_equiv_lift R 6 ∧ 99 * structure_equiv_lift R 6 ≤ structure_equiv_lift R 7 := by
  have a := R_at_least_99 h
  have b := s.1
  have c : (n + 1) ^ (n + 1) ≤ structure_equiv_lift R 3 := (Nat.pow_le_pow_left (show n + 1 ≤ R ^ 2 by nlinarith) _).trans
    ((pow_mul R 2 _).ge.trans (Nat.pow_le_pow_right (by omega) (by nlinarith [Nat.mul_le_mul a a])))
  have d := (Nat.pow_le_pow_right n.succ_pos n.le_succ).trans c
  exact ⟨a, b, iterate_extensive a, d, (Nat.pow_le_pow_left n.le_succ _).trans d, (Nat.pow_le_pow_left n.le_succ (n + 1)).trans c,
    verschiebung_mul a, verschiebung_mul a, verschiebung_mul a, verschiebung_mul a⟩

end fast_growing_bounds_algebraic.algebraic_group_decomposition
