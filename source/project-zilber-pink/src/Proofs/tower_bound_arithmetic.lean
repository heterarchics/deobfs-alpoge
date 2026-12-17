import Proofs.graded_algebra_submonoids

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.algebraic_group_decomposition
open Matrix almost_complex_lattice_automorphic
variable {n N l l₀ R t d e k : ℕ} {x y : ℤ}

def Sc (R : ℕ) (L : structure_alt_jac n) : Prop := n ≤ R ∧ ∀ i a b, |L.c i a b| ≤ R
def structure_equiv_lift (R k : ℕ) : ℕ := R ^ R ^ k
def compatible_homomorphism_data (t d : ℕ) (x : ℤ) : Prop := x.natAbs ≤ t ^ d
theorem compatible_homomorphism_data.mul (a : compatible_homomorphism_data t d x) (b : compatible_homomorphism_data t e y) : compatible_homomorphism_data t (d + e) (x * y) := by rw [compatible_homomorphism_data, Int.natAbs_mul, pow_add]; exact Nat.mul_le_mul a b
theorem compatible_homomorphism_data.le (a : compatible_homomorphism_data t d x) (h : 99 ≤ t) (b : d ≤ e := by omega) : compatible_homomorphism_data t e x := a.trans (Nat.pow_le_pow_right (by omega) b)
theorem compatible_homomorphism_data.sub_2 (a : compatible_homomorphism_data t d x) (h : 99 ≤ t) (b : compatible_homomorphism_data t d y) : compatible_homomorphism_data t (d + 1) (x - y) :=
  (Int.natAbs_sub_le _ _).trans ((add_le_add a b).trans (by rw [pow_succ]; nlinarith [Nat.zero_le (t ^ d)]))
theorem bounded_zero_factorial_bound_arithmetic_structure : compatible_homomorphism_data t d 0 := Nat.zero_le _
theorem bounded_one_factorial_bound_arithmetic_structure (h : 99 ≤ t) : compatible_homomorphism_data t d 1 := Nat.one_le_pow _ _ (by omega)
theorem matrix_times_vector_as_linear_combination {ι : Type} [Fintype ι] {f : ι → ℤ} (c : Fintype.card ι ≤ t) (a : ∀ i, compatible_homomorphism_data t d (f i)) : compatible_homomorphism_data t (d + 1) (∑ i, f i) :=
  (Int.natAbs_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun i _ => a i).trans (by
    rw [pow_succ', smul_eq_mul]; exact Nat.mul_le_mul_right _ c))
theorem bounded_prod_factorial_bound_arithmetic_structure {ι : Type} {s : Finset ι} {f : ι → ℤ} (a : ∀ i, compatible_homomorphism_data t d (f i)) : compatible_homomorphism_data t (d * s.card) (∏ i ∈ s, f i) := by
  rw [compatible_homomorphism_data, pow_mul, show (∏ i ∈ s, f i).natAbs = ∏ i ∈ s, (f i).natAbs from map_prod Int.natAbsHom _ _]
  exact Finset.prod_le_pow_card _ _ _ fun i _ => a i
theorem matrix_product_entry_bound_factorial_bound_arithmetic_structure {A B : sq_matrix n ℤ} (c : n ≤ t) (a : ∀ i j, compatible_homomorphism_data t d (A i j)) (b : ∀ i j, compatible_homomorphism_data t e (B i j)) (i j) : compatible_homomorphism_data t (d + e + 1) ((A * B) i j) :=
  matrix_times_vector_as_linear_combination (by simpa using c) fun k => (a i k).mul (b k j)
theorem determinant_height_bound_factorial_bound_arithmetic_structure {A : sq_matrix n ℤ} (h : 99 ≤ t) (c : n ≤ t) (a : ∀ i j, compatible_homomorphism_data t d (A i j)) : compatible_homomorphism_data t ((d + 1) * t) A.det := by
  have := Matrix.det_le (abv := AbsoluteValue.abs) (A := A) (x := (t ^ d : ℕ)) fun i j => by
    rw [AbsoluteValue.abs_apply, Int.abs_eq_natAbs]; exact_mod_cast a i j
  rw [AbsoluteValue.abs_apply, Int.abs_eq_natAbs, Fintype.card_fin, nsmul_eq_mul] at this
  refine (show _ ≤ n.factorial * (t ^ d) ^ n by exact_mod_cast this).trans ?_
  rw [add_mul, one_mul, pow_add, pow_mul, mul_comm]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (Nat.pow_pos (by omega)) c)
    (n.factorial_le_pow.trans ((Nat.pow_le_pow_left c _).trans (Nat.pow_le_pow_right (by omega) c)))
theorem iterated_bound_succ (h : 99 ≤ R) (a : d ≤ e) : structure_equiv_lift R d ≤ structure_equiv_lift R e := Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right (by omega) a)
theorem iterate_extensive (h : 99 ≤ R) : R ≤ structure_equiv_lift R k := by simpa [structure_equiv_lift] using iterated_bound_succ h (Nat.zero_le k)
theorem height_function_power_bound (h : 99 ≤ R) (a : d ≤ R ^ e) : structure_equiv_lift R k ^ d ≤ structure_equiv_lift R (k + e) := by
  rw [structure_equiv_lift, structure_equiv_lift, ← pow_mul, pow_add]; exact Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left _ a)
theorem verschiebung_mul (h : 99 ≤ R) : 99 * structure_equiv_lift R k ≤ structure_equiv_lift R (k + 1) :=
  (Nat.mul_le_mul_right _ (h.trans (iterate_extensive h))).trans ((sq _).symm.trans_le (height_function_power_bound h (by rw [pow_one]; omega)))
theorem compatible_homomorphism_data.iterated_power_tower_bounded_height_finiteness (a : compatible_homomorphism_data R d x) (h : 99 ≤ R) (b : d ≤ R ^ k) : x.natAbs ≤ structure_equiv_lift R k := a.le h b
theorem Sc.c {L : structure_alt_jac n} (s : Sc R L) (i a b) : compatible_homomorphism_data R 1 (L.c i a b) := by
  have := s.2 i a b; rw [Int.abs_eq_natAbs] at this; rw [compatible_homomorphism_data, pow_one]; exact_mod_cast this
theorem Sc.transpose_relation {L : structure_alt_jac n} (s : Sc R L) (i j) : compatible_homomorphism_data R 4 (transpose_relation L ℤ i j) := matrix_times_vector_as_linear_combination (by simpa using s.1) fun a => matrix_product_entry_bound_factorial_bound_arithmetic_structure s.1 (s.c i) (s.c j) a a
theorem Sc.commutator_x {L : structure_alt_jac n} (s : Sc R L) (h : 99 ≤ R) (i j a b) : compatible_homomorphism_data R 4 ((L.c i * L.c j - L.c j * L.c i) a b) :=
  (matrix_product_entry_bound_factorial_bound_arithmetic_structure s.1 (s.c i) (s.c j) a b).sub_2 h (matrix_product_entry_bound_factorial_bound_arithmetic_structure s.1 (s.c j) (s.c i) a b)

theorem base_b_vector_uniqueness (B : ℕ) : ∀ (l : ℕ) (v : Fin l → ℤ), (∀ k, (v k).natAbs < B) → v ⬝ᵥ (fun k => (B : ℤ) ^ k.1) = 0 → v = 0
  | 0, _, _, _ => Subsingleton.elim _ _
  | l + 1, v, a, e => by
    have e' : v 0 + B * Fin.tail v ⬝ᵥ (fun k => (B : ℤ) ^ k.1) = 0 := by
      simpa [dotProduct, Fin.sum_univ_succ, Finset.mul_sum, pow_succ', Fin.tail, mul_left_comm] using e
    have z : v 0 = 0 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs ⟨_, (eq_neg_of_add_eq_zero_left e').trans (mul_neg _ _).symm⟩ (by simpa using a 0)
    rw [z, zero_add] at e'
    have := base_b_vector_uniqueness B l _ (fun k => a k.succ) ((mul_eq_zero.1 e').resolve_left (by have := a 0; omega))
    exact funext (Fin.cases z (congrFun this))
theorem bounded_annihilator_existence (h : 99 ≤ t) (c : l ≤ t) (d : ℕ) : ∃ μ : Fin l → ℤ, ∀ v, (∀ k, compatible_homomorphism_data t d (v k)) → (v ⬝ᵥ μ = 0 → v = 0) ∧ compatible_homomorphism_data t (d + (d + 1) * t + 1) (v ⬝ᵥ μ) :=
  ⟨_, fun v a => ⟨base_b_vector_uniqueness (t ^ (d + 1)) l v fun k => (a k).trans_lt (Nat.pow_lt_pow_right (by omega) (by omega)), matrix_times_vector_as_linear_combination (by simpa using c) fun k =>
    (a k).mul (by rw [compatible_homomorphism_data, Int.natAbs_pow, Int.natAbs_natCast, pow_mul]; exact Nat.pow_le_pow_right (Nat.pow_pos (by omega)) (by omega))⟩⟩

end fast_growing_bounds_algebraic.algebraic_group_decomposition
