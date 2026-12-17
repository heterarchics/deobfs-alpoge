import Proofs.fast_growing_bounds_algebraic_2
import Proofs.fast_growing_bounds_algebraic
import Proofs.quadratic_form_bounds_7
import Proofs.adjoint_nilpotent_bilinear
import Proofs.matrix_exponential_convergence

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.analytic_diophantine_approximation.nilpotent_adjoint_growth_bounds
open almost_complex_lattice_automorphic almost_complex_lattice_automorphic.data_bundle_almost_complex_lattice_automorphic almost_complex_lattice_automorphic.L Matrix Finset
open Complex (I ofReal)
variable {n a X k k' : ℕ}

theorem map_additivity_witt_vector_filtration_construction (j k x : ℕ) : iterated_power_tower_bounded_height_finiteness (j + k) x = iterated_power_tower_bounded_height_finiteness j (iterated_power_tower_bounded_height_finiteness k x) := by
  induction j with
  | zero => rw [zero_add]; rfl
  | succ j ih => rw [Nat.succ_add, iterated_power_tower_bounded_height_finiteness, ih, iterated_power_tower_bounded_height_finiteness]
theorem monotone_in_second_arg_approximation_data_main (k : ℕ) {a b : ℕ} (l : a ≤ b) : iterated_power_tower_bounded_height_finiteness k a ≤ iterated_power_tower_bounded_height_finiteness k b := k.rec l fun _ => Nat.pow_le_pow_right two_pos
theorem iterate_extensive (k x : ℕ) : x ≤ iterated_power_tower_bounded_height_finiteness k x := k.rec le_rfl fun _ h => h.trans Nat.lt_two_pow_self.le
theorem power_eight_le_two_pow (b : growth_param_conditions X) : X ^ 8 ≤ 2 ^ X := by
  have h := @Nat.lt_two_pow_self (X / 16)
  refine (Nat.pow_le_pow_left (show X ≤ 2 ^ (X / 16) * 2 ^ (X / 16) from ?_) 8).trans ?_
  · generalize 2 ^ (X / 16) = y at h
    unfold growth_param_conditions at b
    exact le_trans (by omega : X ≤ 16 * y) (Nat.mul_le_mul_right _ (by omega))
  · rw [← pow_add, ← pow_mul]
    exact Nat.pow_le_pow_right two_pos (by omega)
theorem conditional_select (b : growth_param_conditions X) (h : k ≤ k') : X ^ k ≤ X ^ k' := Nat.pow_le_pow_right (lt_of_lt_of_le (by decide) b) h
theorem p_ne_two_jet_integral_uniqueness (b : growth_param_conditions X) (h : k ≤ 9 * X ^ 2) : (X : ℝ) ^ k ≤ iterated_power_tower_bounded_height_finiteness 2 X := by
  have : X * k ≤ 2 ^ X := le_trans (le_trans (Nat.mul_le_mul_left X (h.trans (Nat.mul_le_mul_right _ (le_trans (by decide) b))))
    ((show _ = X ^ 4 by ring).trans_le (conditional_select b (by decide)))) (power_eight_le_two_pow b)
  exact_mod_cast ((Nat.pow_le_pow_left Nat.lt_two_pow_self.le k).trans_eq (pow_mul ..).symm).trans (Nat.pow_le_pow_right two_pos this)
theorem partial_sum_bound_by_A (h : k ≤ 7 * X) : iterated_power_tower_bounded_height_finiteness k X ≤ ack 6 X := by
  have t : ∀ k, iterated_power_tower_bounded_height_finiteness k X ≤ ack 4 (X + k) := fun k => by
    induction k with
    | zero => exact (lt_ack_right 4 X).le
    | succ k ih =>
      rw [← add_assoc, show 4 = 3 + 1 from rfl, ack_succ_succ, ack_three, iterated_power_tower_bounded_height_finiteness, pow_add]
      have h1 : 2 ^ iterated_power_tower_bounded_height_finiteness k X ≤ 2 ^ ack (3 + 1) (X + k) := Nat.pow_le_pow_right two_pos ih
      have h2 := Nat.two_pow_pos (ack (3 + 1) (X + k))
      generalize 2 ^ ack (3 + 1) (X + k) = y at h1 h2 ⊢
      omega
  refine (t k).trans ((ack_mono_right 4 (show _ ≤ ack 3 X from ?_)).trans (ack_ack_lt_ack_max_add_two 4 3 X).le)
  have := @Nat.lt_two_pow_self X
  rw [ack_three, pow_add]
  omega

theorem rank_in_subset {ι α : Type} [Fintype ι] [Preorder α] (μ : ι → α) {x : ι → ℝ} {C K : ℝ} (k : 1 ≤ K) (c : 0 ≤ C)
    (h : ∀ i M, C ≤ M → (∀ j, μ j < μ i → x j ≤ M) → x i ≤ K * M) (i : ι) : x i ≤ K ^ Fintype.card ι * C := by
  classical
  have : ∀ r i, (univ.filter fun j => μ j < μ i).card < r → x i ≤ K ^ r * C := fun r => by
    induction r with
    | zero => intro i l; omega
    | succ r ih =>
      intro i l
      rw [pow_succ', mul_assoc]
      refine h i _ (le_mul_of_one_le_left c (one_le_pow₀ k)) fun j e =>
        ih j (lt_of_lt_of_le (card_lt_card ((ssubset_iff_of_subset fun p m => ?_).2 ⟨j, by simpa using e, by simp⟩)) (Nat.le_of_lt_succ l))
      simp only [mem_filter, mem_univ, true_and] at m ⊢
      exact m.trans e
  exact this _ i (card_lt_card (filter_ssubset.2 ⟨i, mem_univ _, lt_irrefl _⟩))
theorem submatrix_2 {b x : vec_2 n ℝ} {S M : ℝ} (h : ∀ j, |b j| ≤ S) (h' : ∀ j, b j ≠ 0 → |x j| ≤ M) (m : 0 ≤ M) : |∑ j, b j * x j| ≤ n * (S * M) := by
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ (S * M) fun j _ => ?_).trans_eq (by simp))
  have s := (abs_nonneg _).trans (h j)
  by_cases e : b j = 0
  · rw [e, zero_mul, abs_zero]; positivity
  · rw [abs_mul]; exact mul_le_mul (h j) (h' j e) (abs_nonneg _) s

def shift_le_out (X k : ℕ) (M : sq_matrix n ℝ) : Prop := ∀ i j, |M i j| ≤ (X : ℝ) ^ k
def vector_bounded_by_power (X k : ℕ) (v : vec_2 n ℝ) : Prop := ∀ i, |v i| ≤ (X : ℝ) ^ k
section
variable {M M' Q : sq_matrix n ℝ} {v v' : vec_2 n ℝ}
theorem iterate_R_ge_two (b : growth_param_conditions X) : (2 : ℝ) ≤ X := by exact_mod_cast le_trans (by decide) b
theorem probability_x (b : growth_param_conditions X) (h : k ≤ k') : (X : ℝ) ^ k ≤ X ^ k' := by exact_mod_cast conditional_select b h
theorem dot_product (l : n ≤ X) (h : vector_bounded_by_power X k v) (h' : vector_bounded_by_power X k' v') : |v ⬝ᵥ v'| ≤ (X : ℝ) ^ (k + k' + 1) :=
  (submatrix_2 h (fun j _ => h' j) (by positivity)).trans (by rw [pow_succ', pow_add]; gcongr)
theorem big_O_add (b : growth_param_conditions X) {x y : ℝ} (h : |x| ≤ (X : ℝ) ^ k) (h' : |y| ≤ (X : ℝ) ^ k) : |x| + |y| ≤ (X : ℝ) ^ (k + 1) := by
  have := mul_le_mul_of_nonneg_left (iterate_R_ge_two b) (show 0 ≤ (X : ℝ) ^ k by positivity)
  rw [pow_succ]; linarith
theorem shift_le_out.mul (l : n ≤ X) (h : shift_le_out X k M) (h' : shift_le_out X k' M') : shift_le_out X (k + k' + 1) (M * M') := fun i j => dot_product l (h i) fun r => h' r j
theorem shift_le_out.map_submodule_by_linear (l : n ≤ X) (h : shift_le_out X k M) (h' : vector_bounded_by_power X k' v) : vector_bounded_by_power X (k + k' + 1) (M *ᵥ v) := fun i => dot_product l (h i) h'
theorem shift_le_out.transpose_2 (h : shift_le_out X k M) : shift_le_out X k Mᵀ := fun i j => h j i
theorem shift_le_out.add (b : growth_param_conditions X) (h : shift_le_out X k M) (h' : shift_le_out X k M') : shift_le_out X (k + 1) (M + M') := fun i j => (abs_add_le _ _).trans (big_O_add b (h i j) (h' i j))
theorem shift_le_out.up {Y : ℕ} (h : shift_le_out X k M) (l : (X : ℝ) ^ k ≤ Y) : shift_le_out Y 1 M := fun i j => (h i j).trans (l.trans_eq (pow_one _).symm)
theorem T_maps_B_to_L (h : ‖v‖ ≤ X) : vector_bounded_by_power X 1 v := fun i => (norm_le_pi_norm v i).trans (h.trans_eq (pow_one _).symm)
theorem shift_le_out.action_preserves_membership {P : sq_matrix n ℤ} (b : growth_param_conditions X) (l : n ≤ X) (d : P.det ≠ 0) (h : shift_le_out X k (matrix_quadratic_form_bounds.int_matrix_to_real_matrix_quadratic_form_bounds P)) : shift_le_out X (n + k * n) (matrix_quadratic_form_bounds.int_matrix_to_real_matrix_quadratic_form_bounds P)⁻¹ := fun i j => by
  have d1 : 1 ≤ |(matrix_quadratic_form_bounds.int_matrix_to_real_matrix_quadratic_form_bounds P).det| := by
    rw [show (matrix_quadratic_form_bounds.int_matrix_to_real_matrix_quadratic_form_bounds P).det = P.det from ((Int.castRingHom ℝ).map_det P).symm]
    exact_mod_cast Int.one_le_abs d
  have := det_le (A := (matrix_quadratic_form_bounds.int_matrix_to_real_matrix_quadratic_form_bounds P).updateRow j (Pi.single i 1)) (abv := AbsoluteValue.abs) (x := (X : ℝ) ^ k) fun r s => by
    have := probability_x b k.zero_le
    rw [updateRow_apply, Pi.single_apply]
    split_ifs
    exacts [by simpa using this, by simp, h r s]
  rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, abs_mul, Ring.inverse_eq_inv', abs_inv, adjugate_apply, pow_add, pow_mul]
  refine (mul_le_of_le_one_left (abs_nonneg _) (inv_le_one_of_one_le₀ d1)).trans (this.trans ?_)
  rw [Fintype.card_fin, nsmul_eq_mul]
  gcongr
  exact_mod_cast (Nat.factorial_le_pow n).trans (Nat.pow_le_pow_left l n)
theorem cons_bit (h : Q.PosSemidef) (u v : vec_2 n ℝ) : (u ⬝ᵥ Q *ᵥ v) ^ 2 ≤ (u ⬝ᵥ Q *ᵥ u) * (v ⬝ᵥ Q *ᵥ v) := by
  have s : v ⬝ᵥ Q *ᵥ u = u ⬝ᵥ Q *ᵥ v := by
    rw [dotProduct_mulVec, ← mulVec_transpose, show Qᵀ = Q from h.1, dotProduct_comm]
  have := discrim_le_zero (a := u ⬝ᵥ Q *ᵥ u) (b := 2 * (u ⬝ᵥ Q *ᵥ v)) (c := v ⬝ᵥ Q *ᵥ v) fun t =>
    (h.dotProduct_mulVec_nonneg (t • u + v)).trans_eq (by
      simp only [star_trivial, mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, s, smul_eq_mul]
      ring)
  rw [discrim] at this
  linarith
theorem pos_semidef_offdiag_bound (h : Q.PosSemidef) {i j} {C : ℝ} (p : Q i i ≤ C) (q : Q j j ≤ C) : |Q i j| ≤ C := by
  have := cons_bit h (Pi.single i 1) (Pi.single j 1)
  have c := h.diag_nonneg (i := j)
  simp only [mulVec_single_one, single_dotProduct, one_mul, col_apply] at this
  exact abs_le_of_sq_le_sq' (this.trans ((mul_le_mul p q c (c.trans q)).trans_eq (sq C).symm)) (c.trans q) |> abs_le.2
theorem sq_le_diag_times_quadratic_form (h : Q.PosSemidef) (e : Q * M = 1) (i) : v i ^ 2 ≤ M i i * (v ⬝ᵥ Q *ᵥ v) := by
  have := cons_bit h v (M *ᵥ Pi.single i 1)
  rw [mulVec_mulVec, e, one_mulVec] at this
  simpa only [dotProduct_single, mul_one, mulVec_single_one, col_apply, mul_comm] using this

variable (l : Fin n → Fin a → ℤ)
def braid_structure (M : sq_matrix n ℝ) : Prop := ∀ r j, ¬ l j < l r → M r j = 0
def digit_weighted_with_piecewise_gamma (m : Fin a) : sq_matrix n ℝ := diagonal fun i => l i m
variable {l}
theorem braid_structure.add (h : braid_structure l M) (h' : braid_structure l M') : braid_structure l (M + M') := fun r j e => by rw [Matrix.add_apply, h r j e, h' r j e, add_zero]
theorem braid_structure.sub_2 (h : braid_structure l M) (h' : braid_structure l M') : braid_structure l (M - M') := fun r j e => by rw [Matrix.sub_apply, h r j e, h' r j e, sub_zero]
theorem braid_structure.mul (h : braid_structure l M) (h' : braid_structure l M') : braid_structure l (M * M') := fun r j e => mul_apply.trans <| sum_eq_zero fun s _ => by
  by_cases c : l s < l r
  · rw [h' s j fun c' => e (c'.trans c), mul_zero]
  · rw [h r s c, zero_mul]
theorem braid_structure.probability_x (h : braid_structure l M) (h' : braid_structure l M') (m m') : braid_structure l ((digit_weighted_with_piecewise_gamma l m + M) * (digit_weighted_with_piecewise_gamma l m' + M') - diagonal fun i => (l i m : ℝ) * l i m') := by
  rw [show _ - _ = digit_weighted_with_piecewise_gamma l m * M' + M * digit_weighted_with_piecewise_gamma l m' + M * M' by rw [← diagonal_mul_diagonal, digit_weighted_with_piecewise_gamma, digit_weighted_with_piecewise_gamma]; noncomm_ring]
  exact braid_structure.add (fun r j e => by simp [digit_weighted_with_piecewise_gamma, h r j e, h' r j e]) (h.mul h')
theorem braid_structure.transpose_2 (h : braid_structure l M) : M.trace = 0 := sum_eq_zero fun i _ => h i i (lt_irrefl _)
theorem lam_ge_1 {x : ℝ} {z : ℤ} (h : z ≠ 0) : |x| ≤ |z * x| := by
  rw [abs_mul]; exact le_mul_of_one_le_left (abs_nonneg _) (by exact_mod_cast Int.one_le_abs h)
theorem equiv_extension_pointwise_iff (b : growth_param_conditions X) (x : n ≤ X) (T : Fin a → Prop) (h : ∀ m, T m → ∃ B, braid_structure l B ∧ shift_le_out X 1 B ∧ (digit_weighted_with_piecewise_gamma l m + B) *ᵥ v = 0)
    (h0 : ∀ i, (∀ m, T m → l i m = 0) → |v i| ≤ (X : ℝ) ^ k) : vector_bounded_by_power X (2 * n + k) v := fun i => by
  have matrix_right_inverse : 1 ≤ (X : ℝ) ^ 2 := (pow_zero _).symm.trans_le (probability_x b (by decide))
  refine (rank_in_subset l (x := fun i => |v i|) matrix_right_inverse (C := (X : ℝ) ^ k) (by positivity) (fun i M c ih => ?_) i).trans_eq (by rw [Fintype.card_fin]; ring)
  have m0 : 0 ≤ M := le_trans (by positivity) c
  by_cases e : ∀ m, T m → l i m = 0
  · exact ((h0 i e).trans c).trans (le_mul_of_one_le_left m0 matrix_right_inverse)
  push Not at e
  obtain ⟨m, t, e⟩ := e
  obtain ⟨B, s, d, z⟩ := h m t
  have := congrFun z i
  rw [add_mulVec, Pi.add_apply, digit_weighted_with_piecewise_gamma, mulVec_diagonal, Pi.zero_apply, add_eq_zero_iff_eq_neg] at this
  refine (lam_ge_1 e).trans ?_
  rw [this, abs_neg]
  refine (submatrix_2 (d i) (fun j u => ih j (not_not.1 fun w => u (s i j w))) m0).trans ?_
  rw [sq, pow_one, mul_assoc]; gcongr
theorem identity_lift_in_equivalence_class (b : growth_param_conditions X) (x : n ≤ X) {χ : vec_2 n ℝ} (c0 : ∀ i, 0 < χ i) (analytic : ∀ i j, l i ≤ l j → χ j ≤ χ i)
    (h : ∀ m, ∃ B, braid_structure l B ∧ shift_le_out X 1 B ∧ (digit_weighted_with_piecewise_gamma l m + B)ᵀ * Q = Q * (digit_weighted_with_piecewise_gamma l m + B))
    (h0 : ∀ i j, l i = l j → |Q i j| ≤ X * χ i) (i j) : |Q i j| ≤ (X : ℝ) ^ (3 * (n * n) + 1) * χ i := by
  have matrix_right_inverse : 1 ≤ (X : ℝ) ^ 3 := (pow_zero _).symm.trans_le (probability_x b (by decide))
  refine (div_le_iff₀ (c0 i)).1 ((rank_in_subset (fun p : Fin n × Fin n => -(l p.1 + l p.2)) (x := fun p => |Q p.1 p.2| / χ p.1) matrix_right_inverse (C := X)
    (by positivity) (fun ⟨i, j⟩ M c ih => (div_le_iff₀ (c0 i)).2 ?_) (i, j)).trans_eq (by simp [pow_succ, pow_mul]))
  have m0 : 0 ≤ M * χ i := mul_nonneg (le_trans (by positivity) c) (c0 i).le
  rw [mul_assoc]
  by_cases e : l i = l j
  · exact ((h0 i j e).trans (mul_le_mul_of_nonneg_right c (c0 i).le)).trans (le_mul_of_one_le_left m0 matrix_right_inverse)
  obtain ⟨m, e⟩ := Function.ne_iff.1 e
  obtain ⟨B, s, d, z⟩ := h m
  have := congrFun (congrFun z i) j
  rw [transpose_add, add_mul, mul_add, Matrix.add_apply, Matrix.add_apply, digit_weighted_with_piecewise_gamma, diagonal_transpose, diagonal_mul, mul_diagonal] at this
  have u1 := submatrix_2 (x := fun r => Q r j) (d · i) (fun r u => have w := not_not.1 fun w => u (s r i w)
    ((div_le_iff₀ (c0 r)).1 (ih (r, j) (neg_lt_neg (add_lt_add_left w _)))).trans
      (mul_le_mul_of_nonneg_left (analytic _ _ w.le) (le_trans (by positivity) c))) m0
  have double_submodule_via_product := submatrix_2 (x := fun r => Q i r) (d · j) (fun r u =>
    (div_le_iff₀ (c0 i)).1 (ih (i, r) (neg_lt_neg (add_lt_add_right (not_not.1 fun w => u (s r j w)) _)))) m0
  refine (lam_ge_1 (sub_ne_zero.2 e)).trans ?_
  rw [show ((l i m - l j m : ℤ) : ℝ) * Q i j = ∑ r, B r j * Q i r - ∑ r, B r i * Q r j by
    simp only [mul_apply, transpose_apply, mul_comm (Q i _)] at this; push_cast; linarith]
  refine (abs_sub _ _).trans ((add_le_add double_submodule_via_product u1).trans ?_)
  rw [← two_mul, pow_one, pow_three, mul_assoc, mul_assoc]
  gcongr
  exact iterate_R_ge_two b
end

variable {D : data_bundle_almost_complex_lattice_automorphic} {x y w w' : vec_2 D.n ℝ}
theorem integer_cast_bound_at_level {z : ℤ} (h : |z| ≤ X) : |(z : ℝ)| ≤ (X : ℝ) ^ 1 := by rw [pow_one]; exact_mod_cast h
theorem opaque_D_monotone_in_second_arg {Y : ℕ} (s : choice_admissibility D.L X) (u : X ≤ Y) : choice_admissibility D.L Y := ⟨s.1.trans u, fun i j k => (s.2 i j k).trans (Nat.cast_le.2 u)⟩
theorem option_condition (s : choice_admissibility D.L X) (h : vector_bounded_by_power X k w) : shift_le_out X (k + 1 + 1) (ad D.L ℝ w) := fun i j => by
  rw [ad, Matrix.sum_apply]
  exact dot_product s.1 h (v' := fun r => D.L.c r i j) fun r => integer_cast_bound_at_level (s.2 r i j)
theorem specific_ad_norm_bound_four (s : choice_admissibility D.L X) : shift_le_out X 4 (transpose_relation D.L ℝ) := fun i j => by
  have c : ∀ i, shift_le_out X 1 (matrix_quadratic_form_bounds.int_matrix_to_real_matrix_quadratic_form_bounds (D.L.c i)) := fun i j r => integer_cast_bound_at_level (s.2 i j r)
  simpa [transpose_relation, trace, matrix_quadratic_form_bounds.int_matrix_to_real_matrix_quadratic_form_bounds, dotProduct, mul_apply] using
    dot_product s.1 (k' := 0) (v' := 1) (fun r => (c i).mul s.1 (c j) r r) fun r => by simp

variable (X) (N h : Fin a → vec_2 D.n ℝ) (p p' : sq_matrix D.n ℝ) (l : Fin D.n → Fin a → ℤ) (ℓ : Fin a → ℝ)
def U (r : Fin a → ℝ) : vec_2 D.n ℝ := ∑ j, r j • N j
def flow_relation (r : Fin a → ℝ) (x y : vec_2 D.n ℝ) : Prop := D.structure_morphism_data (I • unit_conjugate (U N r)) x y
def prod_pow_units (k j : Fin a) : ℝ := if j ≤ k then 1 else 0
abbrev p_adic_condition (h : vec_2 D.n ℝ) (c : ℤ) (w : vec_2 D.n ℝ) : Prop := ad D.L ℝ h *ᵥ w = (c : ℝ) • w
def q (y : vec_2 D.n ℝ) : sq_matrix D.n ℝ := pᵀ * D.real_quadratic_operator y * p
def property_z_monotone_in_R (w : vec_2 D.n ℝ) : sq_matrix D.n ℝ := p' * ad D.L ℝ w * p
def shifted_finsupp_construction : sq_matrix D.n ℝ := NormedSpace.exp (ad D.L ℝ (∑ m, ℓ m • h m))
def E (i : Fin D.n) : ℝ := Real.exp (∑ m, ℓ m * l i m)
def p_adic_field_data (y : vec_2 D.n ℝ) : Prop := ∀ i, q p y i i ≤ X * E l ℓ i ^ 2
structure cartan_matrix_condition : Prop where
  b : growth_param_conditions X
  sl : choice_admissibility D.L X
  e : p * p' = 1
  specialized_vector : ∀ m i, p_adic_condition (h m) (l i m) (pᵀ i)
  dom : ∀ i k j, 0 < l i k → 0 ≤ l i j
  two : ∀ k, ∀ j ≤ k, p_adic_condition (h k) 2 (N j)
  sz : shift_le_out X 1 p ∧ shift_le_out X 1 p' ∧ shift_le_out X 1 (transpose_relation D.L ℝ)⁻¹ ∧ ∀ k, ‖h k‖ ≤ X
  fl : ∀ x ∈ D.X, ∀ r, (0 ≤ r → ∃ y, flow_relation N r x y) ∧ ∀ y, flow_relation N r x y → ∀ r' y', flow_relation N r' y y' ↔ flow_relation N (r' + r) x y'
  global_lift_condition : ∀ Y, X ≤ Y → ∀ k, ∀ x ∈ D.X, shift_le_out Y 5 (D.real_quadratic_operator x) → ∀ t, 0 ≤ t → ∀ y, flow_relation N (t • prod_pow_units k) x y → ∀ i, q p y i i * (1 + t) ^ l i k ≤ iterated_power_tower_bounded_height_finiteness 6 Y
  hg : ∀ k, ∀ x ∈ D.X, ∃ w₁ w₂, p_adic_condition (h k) 1 w₁ ∧ p_adic_condition (h k) 2 w₂ ∧ ∀ u y, p_adic_condition (h k) 2 u → D.structure_morphism_data (I • unit_conjugate u) x y → eigenvector_equation D.L y (h k + w₁ + w₂)
def structure_involution_properties (k : ℕ) (y : vec_2 D.n ℝ) : Prop := y ∈ D.X ∧ (∃ ℓ ≤ 0, (∀ m : Fin a, m < k → ℓ m = 0) ∧ p_adic_field_data X p l ℓ y) ∧
  ∀ m : Fin a, k ≤ m → ∃ w, braid_structure l (property_z_monotone_in_R p p' w) ∧ shift_le_out X 1 (property_z_monotone_in_R p p' w) ∧ ∀ r : Fin a → ℝ, (∀ j : Fin a, k ≤ j → r j = 0) →
    ∀ y', flow_relation N r y y' → eigenvector_equation D.L y' (h m + w)
variable {N X h p p' l ℓ}
theorem span_covers_top (b : Fin a → ℤ) (e : ∀ m, ℓ m ≠ 0 → p_adic_condition (h m) (b m) w) : shifted_finsupp_construction h ℓ *ᵥ w = Real.exp (∑ m, ℓ m * b m) • w :=
  (almost_complex_lattice_automorphic.N.matrix_exponential_convergence.matrix_exp_properties_hold.1 _ _).1 _ _ (by
    rw [ad_finset_sum, sum_mulVec, sum_smul]
    refine sum_congr rfl fun m _ => ?_
    by_cases c : ℓ m = 0
    · simp [c, ad_zero_simultaneous_diagonalization_lie]
    · rw [ad_smul_linear_bilinear_symplectic_bounds, smul_mulVec, e m c, smul_smul])
theorem option_elim_nat (c : vec_2 D.n ℝ) : c ⬝ᵥ q p y *ᵥ c = (p *ᵥ c) ⬝ᵥ D.real_quadratic_operator y *ᵥ p *ᵥ c := by
  rw [q, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
theorem imaginary_part_posSemidef_bound (hy : y ∈ D.X) : (q p y).PosSemidef := (X_mem_domain_of_L hy).2.posSemidef.conjTranspose_mul_mul_same p
theorem mod_p_ring_hom (w : vec_2 D.n ℝ) : w ⬝ᵥ D.real_quadratic_operator y *ᵥ w = -(ad D.L ℝ w * ad D.L ℝ (left_mult_conjugation D.L y *ᵥ w)).trace := by
  rw [← ad_trace_bilinear_form, mulVec_mulVec, ← dotProduct_neg, ← neg_mulVec]; rfl
theorem U_linearity (t : ℝ) (r : Fin a → ℝ) : U N (t • r) = t • U N r := by simp only [U, smul_sum, smul_assoc, Pi.smul_apply]
theorem origin_point : D.e2 (I • unit_conjugate (U N 0)) = 1 := by
  rw [show I • unit_conjugate (U N 0) = 0 from funext fun i => by simp [U, unit_conjugate]]; simp [e2, ad_zero_simultaneous_diagonalization_lie]
theorem diag_self (hx : x ∈ D.X) : flow_relation N 0 x x := ⟨hx, by simp [origin_point]⟩
namespace cartan_matrix_condition
variable (s : cartan_matrix_condition X N h p p' l)
include s
theorem up {Y : ℕ} (u : X ≤ Y) : cartan_matrix_condition Y N h p p' l :=
  have c : (X : ℝ) ≤ Y := Nat.cast_le.2 u
  have d := (pow_one _).trans_le c
  { s with
    b := le_trans s.b u, sl := opaque_D_monotone_in_second_arg s.sl u
    sz := ⟨s.sz.1.up d, s.sz.2.1.up d, s.sz.2.2.1.up d, fun k => (s.sz.2.2.2 k).trans c⟩, global_lift_condition := fun Z z => s.global_lift_condition Z (u.trans z) }
theorem e' : p' * p = 1 := mul_eq_one_comm.1 s.e
theorem etale_and_subring : p'ᵀ * pᵀ = 1 := by rw [← transpose_mul, s.e, transpose_one]
theorem abs_bound : property_z_monotone_in_R p p' w * property_z_monotone_in_R p p' w' = p' * (ad D.L ℝ w * ad D.L ℝ w') * p := by
  simp only [property_z_monotone_in_R, Matrix.mul_assoc]; rw [← Matrix.mul_assoc p, s.e, Matrix.one_mul]
theorem gcd_succ_eq_9999 : (ad D.L ℝ w * ad D.L ℝ w').trace = (property_z_monotone_in_R p p' w * property_z_monotone_in_R p p' w').trace := by
  rw [s.abs_bound, trace_mul_cycle p', s.e, Matrix.one_mul]
theorem volume_bound_measure : property_z_monotone_in_R p p' w *ᵥ p' *ᵥ w' = p' *ᵥ ad D.L ℝ w *ᵥ w' := by
  simp only [property_z_monotone_in_R, mulVec_mulVec, Matrix.mul_assoc, s.e, Matrix.mul_one]
theorem recursive_sequence_def (m) : property_z_monotone_in_R p p' (h m + w) = digit_weighted_with_piecewise_gamma l m + property_z_monotone_in_R p p' w := by
  have : ad D.L ℝ (h m) * p = p * digit_weighted_with_piecewise_gamma l m := Matrix.ext fun r i => (congrFun (s.specialized_vector m i) r).trans (by simp [digit_weighted_with_piecewise_gamma, mul_comm])
  rw [property_z_monotone_in_R, ad_additive_adjoint_structure_constants, mul_add, add_mul, Matrix.mul_assoc, this, ← Matrix.mul_assoc, s.e', Matrix.one_mul]; rfl
theorem coefficient_zero_on_inr (m) : property_z_monotone_in_R p p' (h m) = digit_weighted_with_piecewise_gamma l m := by simpa [property_z_monotone_in_R, ad_zero_simultaneous_diagonalization_lie] using s.recursive_sequence_def (w := 0) m
theorem wt {m i} {c : ℤ} (e : p_adic_condition (h m) c w) (u : (p' *ᵥ w) i ≠ 0) : l i m = c := by
  have := congrFun (s.volume_bound_measure (w := h m) (w' := w)) i
  rw [s.coefficient_zero_on_inr, digit_weighted_with_piecewise_gamma, mulVec_diagonal, e, mulVec_smul] at this
  exact_mod_cast mul_right_cancel₀ u this
theorem trace_zero_sl2_subalgebra {m} {c : ℤ} (e : p_adic_condition (h m) c w) (c0 : 0 < c) : braid_structure l (property_z_monotone_in_R p p' w) := fun r j u => by
  have : w = ∑ i, (p' *ᵥ w) i • pᵀ i := by
    rw [← vecMul_eq_sum, vecMul_transpose, mulVec_mulVec, s.e, one_mulVec]
  rw [property_z_monotone_in_R, this, ad_finset_sum, mul_sum, sum_mul, Matrix.sum_apply]
  refine sum_eq_zero fun i _ => ?_
  rw [ad_smul_linear_bilinear_symplectic_bounds, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
  refine mul_eq_zero.2 (or_iff_not_imp_left.2 fun v => not_not.1 fun v' => u ?_)
  have z : ∀ m, l r m = l i m + l j m := fun m =>
    s.wt (w := ad D.L ℝ (pᵀ i) *ᵥ pᵀ j) ((ad_mul_eigenvalue_sum (s.specialized_vector m i) (s.specialized_vector m j)).trans (by rw [Int.cast_add])) v'
  have o := c0.trans_eq (s.wt e v).symm
  exact Pi.lt_def.2 ⟨fun m' => (le_add_of_nonneg_left (s.dom _ _ m' o)).trans_eq (z m').symm, m, (lt_add_of_pos_left _ o).trans_eq (z m).symm⟩
theorem sym (hy : y ∈ D.X) (e : eigenvector_equation D.L y w) : (property_z_monotone_in_R p p' w)ᵀ * q p y = q p y * property_z_monotone_in_R p p' w := by
  have : (ad D.L ℝ w)ᵀ * D.real_quadratic_operator y = D.real_quadratic_operator y * ad D.L ℝ w := eigenvector_equation.sym (X_mem_domain_of_L hy) e
  simp only [property_z_monotone_in_R, q, transpose_mul, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc p'ᵀ, s.etale_and_subring, Matrix.one_mul, ← Matrix.mul_assoc p, s.e, Matrix.one_mul, ← Matrix.mul_assoc _ (D.real_quadratic_operator y), this, Matrix.mul_assoc]
theorem mapped_G_satisfies_condition (hy : y ∈ D.X) {m m'} (e : eigenvector_equation D.L y (h m + w)) (e' : eigenvector_equation D.L y (h m' + w')) (u : braid_structure l (property_z_monotone_in_R p p' w)) (u' : braid_structure l (property_z_monotone_in_R p p' w')) :
    (digit_weighted_with_piecewise_gamma l m + property_z_monotone_in_R p p' w) *ᵥ p' *ᵥ (h m' + w') = 0 := by
  rw [← s.recursive_sequence_def, s.volume_bound_measure, show ad D.L ℝ _ *ᵥ _ = 0 from not_not.1 fun z => ((X_mem_domain_of_L hy).2.dotProduct_mulVec_pos z).ne' ?_, mulVec_zero]
  have v : braid_structure l (property_z_monotone_in_R p p' (ad D.L ℝ (h m + w) *ᵥ (h m' + w'))) := by
    rw [property_z_monotone_in_R, ad_antisymmetry_lie_algebra_adjoint_properties, mul_sub, sub_mul, ← s.abs_bound, ← s.abs_bound, s.recursive_sequence_def, s.recursive_sequence_def]
    simpa [mul_comm] using (u.probability_x u' m m').sub_2 (u'.probability_x u m' m)
  refine (mod_p_ring_hom (ad D.L ℝ _ *ᵥ _)).trans ?_
  rw [(left_mult_matrix_is_invertible (X_mem_domain_of_L hy).1).commutator_x, e, e', ad_negation_simultaneous_diagonalization_lie, neg_mulVec, mulVec_neg, neg_neg, s.gcd_succ_eq_9999, (v.mul v).transpose_2, neg_zero]
theorem on_implies (u : vector_bounded_by_power X k w) : shift_le_out X (k + 6) (property_z_monotone_in_R p p' w) := fun i j =>
  ((s.sz.2.1.mul s.sl.1 (option_condition s.sl u)).mul s.sl.1 s.sz.1 i j).trans (probability_x s.b (by omega))
theorem to_rat_alg_hom {m} (e : eigenvector_equation D.L y (h m + w)) (u : braid_structure l (property_z_monotone_in_R p p' w)) : (h m + w) ⬝ᵥ D.real_quadratic_operator y *ᵥ (h m + w) ≤ (X : ℝ) ^ 15 := by
  have v : vector_bounded_by_power X 7 fun i => l i m := fun i => by simpa [s.coefficient_zero_on_inr, digit_weighted_with_piecewise_gamma] using s.on_implies (T_maps_B_to_L (s.sz.2.2.2 m)) i i
  rw [mod_p_ring_hom, e, ad_negation_simultaneous_diagonalization_lie, mul_neg, trace_neg, neg_neg, s.gcd_succ_eq_9999, s.recursive_sequence_def, sub_eq_zero.1 ((trace_sub _ _).symm.trans (u.probability_x u m m).transpose_2), trace_diagonal]
  exact (le_abs_self _).trans (dot_product s.sl.1 v v)
theorem map_submodule_by_linear (ℓ) (y : vec_2 D.n ℝ) : q p y = diagonal (E l ℓ) * q p (shifted_finsupp_construction h ℓ *ᵥ y) * diagonal (E l ℓ) := by
  have g : parabolic_automorphism_structure D.L (shifted_finsupp_construction h ℓ) := exp_conjugation_formula _
  have i : shifted_finsupp_construction h ℓ * _ = 1 := exp_delta_mul_exp_neg_delta _
  have e : shifted_finsupp_construction h ℓ * p = p * diagonal (E l ℓ) := Matrix.ext fun r i => (congrFun (span_covers_top (l i) fun m _ => s.specialized_vector m i) r).trans (by simp [E, mul_comm])
  have m : D.real_quadratic_operator y = (shifted_finsupp_construction h ℓ)ᵀ * D.real_quadratic_operator (shifted_finsupp_construction h ℓ *ᵥ y) * shifted_finsupp_construction h ℓ := by
    show -(_ * left_mult_conjugation D.L y) = _ * -(_ * left_mult_conjugation D.L _) * _
    rw [g.left_mult_conjugation i, mul_neg, neg_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, g.transpose_relation i, Matrix.mul_assoc,
      mul_eq_one_comm.1 i, Matrix.mul_one]
  rw [q, m, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← transpose_mul, Matrix.mul_assoc, e, transpose_mul, diagonal_transpose]
  simp only [q, Matrix.mul_assoc]
theorem quadratic_form_diagonal_entry (ℓ) (y : vec_2 D.n ℝ) (i) : q p y i i = q p (shifted_finsupp_construction h ℓ *ᵥ y) i i * E l ℓ i ^ 2 := by
  rw [s.map_submodule_by_linear ℓ y, mul_diagonal, diagonal_mul]; ring
theorem scaled_y0 (hy : y ∈ D.X) (u : p_adic_field_data X p l ℓ y) : shift_le_out X 5 (D.real_quadratic_operator (shifted_finsupp_construction h ℓ *ᵥ y)) := by
  have v : ∀ i, q p (shifted_finsupp_construction h ℓ *ᵥ y) i i ≤ X ^ 1 := fun i =>
    le_of_mul_le_mul_right (((s.quadratic_form_diagonal_entry ℓ y i).symm.trans_le (u i)).trans_eq (by rw [pow_one])) (pow_pos (Real.exp_pos _) 2)
  have := (s.sz.2.1.transpose_2.mul s.sl.1 (fun i j => pos_semidef_offdiag_bound (imaginary_part_posSemidef_bound (exp_ad_preserves_set _ hy)) (v i) (v j))).mul s.sl.1 s.sz.2.1
  rwa [q, ← Matrix.mul_assoc, ← Matrix.mul_assoc, s.etale_and_subring, Matrix.one_mul, Matrix.mul_assoc, s.e, Matrix.mul_one] at this
theorem low (hy : y ∈ D.X) (u : p_adic_field_data X p l ℓ y) (c : vec_2 D.n ℝ) (i) : E l ℓ i ^ 2 * c i ^ 2 ≤ (X : ℝ) ^ 13 * (c ⬝ᵥ q p y *ᵥ c) := by
  have z : shifted_finsupp_construction h ℓ *ᵥ y ∈ D.X := exp_ad_preserves_set _ hy
  have n := s.sl.1
  have κ := s.sz.2.2.1
  have B := s.sz.2.1.mul n (((κ.mul n (s.scaled_y0 hy u)).mul n κ).mul n s.sz.2.1.transpose_2) i i
  have d : IsUnit (transpose_relation D.L ℝ).det := (M_nonsingular D.mem).isUnit
  have := sq_le_diag_times_quadratic_form (v := diagonal (E l ℓ) *ᵥ c) (imaginary_part_posSemidef_bound (p := p) z) (M := p' * ((transpose_relation D.L ℝ)⁻¹ * D.real_quadratic_operator (shifted_finsupp_construction h ℓ *ᵥ y) * (transpose_relation D.L ℝ)⁻¹ * p'ᵀ)) (by
    show _ * -(_ * left_mult_conjugation D.L _) * _ * (_ * (_ * -(_ * left_mult_conjugation D.L _) * _ * _)) = _
    simp only [mul_neg, neg_mul, neg_neg, Matrix.mul_assoc, nonsing_inv_mul_cancel_left _ _ d]
    rw [← Matrix.mul_assoc p, s.e, Matrix.one_mul, ← Matrix.mul_assoc (left_mult_conjugation _ _), left_mult_involution (X_mem_domain_of_L z).1, Matrix.one_mul,
      mul_nonsing_inv_cancel_left _ _ d, mul_eq_one_comm.1 s.etale_and_subring]) i
  rw [mulVec_diagonal, mul_pow] at this
  rw [s.map_submodule_by_linear ℓ y, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec c, ← mulVec_transpose, diagonal_transpose]
  exact this.trans (mul_le_mul_of_nonneg_right ((le_abs_self _).trans B) ((imaginary_part_posSemidef_bound z).dotProduct_mulVec_nonneg (diagonal (E l ℓ) *ᵥ c)))
theorem tail_zero_implies_bounded {m} {r : Fin a → ℝ} (z : ∀ j, m < j → r j = 0) : p_adic_condition (h m) 2 (U N r) := by
  rw [p_adic_condition, U, mulVec_sum, smul_sum]
  refine sum_congr rfl fun j _ => ?_
  rcases le_or_gt j m with c | c
  · rw [mulVec_smul, s.two m j c, smul_comm]
  · simp [z j c]
theorem extend_negative_coefficient (k : Fin a) (hx : x ∈ D.X) (z : ∀ m : Fin a, m < k.1 + 1 → ℓ m = 0) (u : p_adic_field_data X p l ℓ x) {t : ℝ} (t0 : 0 ≤ t)
    (tr : flow_relation N (t • prod_pow_units k) x y) : ∃ c ≤ 0, p_adic_field_data (iterated_power_tower_bounded_height_finiteness 6 X) p l (ℓ + Pi.single k c) y := by
  have mv : D.structure_morphism_data (I • unit_conjugate (shifted_finsupp_construction h ℓ *ᵥ _)) (shifted_finsupp_construction h ℓ *ᵥ x) (shifted_finsupp_construction h ℓ *ᵥ y) := almost_complex_lattice_automorphic.N.special_point_condition.co_exp_ad_eq_xi _ _ _ _ tr
  rw [U_linearity, mulVec_smul, span_covers_top (h := h) (w := U N (prod_pow_units k)) (fun _ => 2) fun m c => s.tail_zero_implies_bounded fun j v => ite_eq_right fun v' => c (z m (by omega)), smul_smul, ← U_linearity] at mv
  generalize e : t * _ = t' at mv
  have t1 : 0 ≤ t' := e ▸ mul_nonneg t0 (Real.exp_pos _).le
  refine ⟨-Real.log (1 + t') / 2, by have := Real.log_nonneg (le_add_of_nonneg_right t1); linarith, fun i => ?_⟩
  have S' := s.global_lift_condition X le_rfl k _ (exp_ad_preserves_set _ hx) (s.scaled_y0 hx u) t' t1 _ mv i
  rw [← Real.rpow_intCast,
    Real.rpow_def_of_pos (by positivity), ← le_mul_inv_iff₀ (Real.exp_pos _), ← Real.exp_neg] at S'
  rw [s.quadratic_form_diagonal_entry ℓ y]
  refine (mul_le_mul_of_nonneg_right S' (sq_nonneg _)).trans_eq ?_
  simp only [E, Pi.add_apply, add_mul, sum_add_distrib, Pi.single_apply, ite_mul, zero_mul, sum_ite_eq', mem_univ, if_true, sq,
    mul_assoc, ← Real.exp_add]
  congr 2; ring
theorem existence_of_witness_unit_matrix_conjugation_properties (k : Fin a) (v : structure_involution_properties X N h p p' l (k + 1) x) : ∃ w, braid_structure l (property_z_monotone_in_R p p' w) ∧ shift_le_out (iterated_power_tower_bounded_height_finiteness 2 X) 1 (property_z_monotone_in_R p p' w) ∧
    ∀ r : Fin a → ℝ, (∀ j : Fin a, k.1 + 1 ≤ j → r j = 0) → ∀ y', flow_relation N r x y' → eigenvector_equation D.L y' (h k + w) := by
  obtain ⟨hx, ⟨ℓ, -, z, u⟩, v⟩ := v
  obtain ⟨w₁, w₂, a1, a2, H⟩ := s.hg k x hx
  have trace_zero_sl2_subalgebra : braid_structure l (property_z_monotone_in_R p p' (w₁ + w₂)) := by
    rw [property_z_monotone_in_R, ad_additive_adjoint_structure_constants, mul_add, add_mul]; exact (s.trace_zero_sl2_subalgebra a1 one_pos).add (s.trace_zero_sl2_subalgebra a2 two_pos)
  rw [add_assoc] at H
  generalize w₁ + w₂ = w at trace_zero_sl2_subalgebra H
  have P := fun (r : Fin a → ℝ) (c : ∀ j : Fin a, k.1 + 1 ≤ j → r j = 0) y' (t : flow_relation N r x y') =>
    H _ y' (s.tail_zero_implies_bounded c) t
  have P0 := P 0 (fun _ _ => rfl) x (diag_self hx)
  have e : p *ᵥ p' *ᵥ (h k + w) = h k + w := by rw [mulVec_mulVec, s.e, one_mulVec]
  have n := s.sl.1
  have B := s.sz.1.map_submodule_by_linear n (equiv_extension_pointwise_iff (k := 14) (v := p' *ᵥ (h k + w)) s.b n (k.1 + 1 ≤ ·) (fun m c => let ⟨w', a, b, c⟩ := v m c
    ⟨_, a, b, s.mapped_G_satisfies_condition hx (c 0 (fun _ _ => rfl) x (diag_self hx)) P0 a trace_zero_sl2_subalgebra⟩) fun i c => abs_le_of_sq_le_sq (by
      have := s.low hx u (p' *ᵥ (h k + w)) i
      rw [E, sum_eq_zero fun m _ => by rcases lt_or_ge m.1 (k + 1) with d | d <;> simp [z m, c m, d], Real.exp_zero, one_pow, one_mul, option_elim_nat, e] at this
      exact this.trans ((mul_le_mul_of_nonneg_left (s.to_rat_alg_hom P0 trace_zero_sl2_subalgebra) (by positivity)).trans_eq (by ring))) (by positivity))
  rw [e] at B
  refine ⟨w, trace_zero_sl2_subalgebra, (s.on_implies (k := 1 + (2 * D.n + 14) + 1 + 1) fun i => ?_).up (p_ne_two_jet_integral_uniqueness s.b ?_), P⟩
  · rw [show w i = (h k + w) i - h k i by simp]
    exact (abs_sub _ _).trans (big_O_add s.b (B i) ((T_maps_B_to_L (s.sz.2.2.2 k) i).trans (probability_x s.b (by omega))))
  · have : 65536 ≤ X := s.b
    nlinarith
theorem approx_star (k : Fin a) (v : structure_involution_properties X N h p p' l (k + 1) x) {t : ℝ} (t0 : 0 ≤ t)
    (tr : flow_relation N (t • prod_pow_units k) x y) : structure_involution_properties (iterated_power_tower_bounded_height_finiteness 6 X) N h p p' l k y := by
  have W : ∀ m : Fin a, k.1 ≤ m → ∃ w, braid_structure l (property_z_monotone_in_R p p' w) ∧ shift_le_out (iterated_power_tower_bounded_height_finiteness 6 X) 1 (property_z_monotone_in_R p p' w) ∧ _ := fun m c =>
    (eq_or_lt_of_le c).elim (fun e => Fin.ext e ▸ (s.existence_of_witness_unit_matrix_conjugation_properties k v).imp fun _ => .imp_right (.imp_left fun b => b.up (by
      rw [pow_one, map_additivity_witt_vector_filtration_construction 4 2]; exact_mod_cast iterate_extensive 4 _)))
    fun e => (v.2.2 m e).imp fun _ => .imp_right (.imp_left fun b => b.up (by rw [pow_one]; exact_mod_cast iterate_extensive 6 _))
  obtain ⟨hx, ⟨ℓ, p_adic_prime_nonzero, z, u⟩, -⟩ := v
  obtain ⟨c, c0, u'⟩ := s.extend_negative_coefficient k hx z u t0 tr
  refine ⟨tr.1, ⟨_, add_nonpos p_adic_prime_nonzero (Pi.single_nonpos.2 c0), fun m e => ?_, u'⟩, fun m c => (W m c).imp fun w => .imp_right (.imp_right
    fun P r height_zero_real y' t' => P (r + t • prod_pow_units k) (fun j e => ?_) y' (((s.fl x hx _).2 y tr _ _).1 t'))⟩
  · rw [Pi.add_apply, z m (by omega), Pi.single_eq_of_ne (by omega), add_zero]
  · simp [height_zero_real j (by omega), prod_pow_units, show ¬ j ≤ k by omega]
theorem fin (v : structure_involution_properties X N h p p' l 0 y) {Y : ℕ} (c : iterated_power_tower_bounded_height_finiteness 2 X ≤ Y) : ∃ χ, matrix_quadratic_form_bounds.p_adic_condition (1 / Y) (q p y) χ := by
  obtain ⟨hy, ⟨ℓ, p_adic_prime_nonzero, -, u⟩, v⟩ := v
  have n := s.sl.1
  have b : 65536 ≤ X := s.b
  have c' : ∀ k ≤ 9 * X ^ 2, (X : ℝ) ^ k ≤ Y := fun k e => (p_ne_two_jet_integral_uniqueness s.b e).trans (Nat.cast_le.2 c)
  have y0_in_domain_X : (0 : ℝ) < Y := (pow_pos (two_pos.trans_le (nilpotent_adjoint_growth_bounds.iterate_R_ge_two s.b)) 0).trans_le (c' 0 (Nat.zero_le _))
  have c0 : ∀ i, 0 < E l ℓ i ^ 2 := fun i => pow_pos (Real.exp_pos _) 2
  refine ⟨_, (imaginary_part_posSemidef_bound hy).1, c0, fun i j => ?_, fun m => ?_⟩ <;> rw [one_div, inv_mul_le_iff₀ y0_in_domain_X]
  · refine (identity_lift_in_equivalence_class s.b n c0 (fun i j e => pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.2 (sum_le_sum fun m _ =>
      mul_le_mul_of_nonpos_left (Int.cast_le.2 (e m)) (p_adic_prime_nonzero m))) 2) (fun m => ?_) (fun i j e => pos_semidef_offdiag_bound (imaginary_part_posSemidef_bound hy) (u i)
        ((u j).trans_eq (by rw [E, E, e]))) i j).trans (mul_le_mul_of_nonneg_right (c' _ (by nlinarith)) (c0 i).le)
    obtain ⟨w, a, b, c⟩ := v m (Nat.zero_le _)
    exact ⟨_, a, b, s.recursive_sequence_def m ▸ s.sym hy (c 0 (fun _ _ => rfl) y (diag_self hy))⟩
  · refine (sum_le_card_nsmul _ _ _ fun i _ => s.low hy u m i).trans ?_
    rw [card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right (le_trans ?_ (c' 14 (by nlinarith))) ((imaginary_part_posSemidef_bound hy).dotProduct_mulVec_nonneg m)
    rw [pow_succ' _ 13]; gcongr
theorem all (hx : x ∈ D.X) (b : shift_le_out X 1 (q p x)) {T : ℕ → ℝ} (analytic : Antitone T) (z : ∀ k, a ≤ k → T k = 0)
    (j : ℕ) : ∀ k, k + j = a → ∀ y, flow_relation N (fun i => T (max i k)) x y → structure_involution_properties (iterated_power_tower_bounded_height_finiteness (6 * j) X) N h p p' l k y := by
  have spec_condition_a : ∀ k, 0 ≤ T k := fun k => (z _ (le_max_left a k)).symm.trans_le (analytic (le_max_right a k))
  induction j with
  | zero =>
    rintro k rfl y t
    rw [show (fun i : Fin (k + 0) => T (max i k)) = 0 from funext fun i => z _ (le_max_right _ _)] at t
    obtain rfl : y = x := (((eventual_algebraicity_holds D).2.2 x hx).2.2.2 _ x (origin_point (N := N) ▸ ⟨by simp, by simp⟩) (diag_self hx)).1 y t
    exact ⟨hx, ⟨0, le_rfl, fun _ _ => rfl, fun i => by simpa [E, iterated_power_tower_bounded_height_finiteness] using (le_abs_self _).trans (b i i)⟩, fun m c => by omega⟩
  | succ j ih =>
    intro k e y t
    obtain ⟨y₁, t₁⟩ := (s.fl x hx fun i => T (max i (k + 1))).1 fun i => spec_condition_a _
    rw [mul_add, add_comm, map_additivity_witt_vector_filtration_construction]
    refine (s.up (iterate_extensive _ X)).approx_star ⟨k, by omega⟩ (ih (k + 1) (by omega) _ t₁) (sub_nonneg.2 (analytic k.le_succ)) (((s.fl x hx _).2 _ t₁ _ _).2 ?_)
    convert t using 1
    ext i
    rcases le_or_gt i.1 k with c | c
    · simp [prod_pow_units, Fin.le_def, c, max_eq_right (c.trans k.le_succ)]
    · simp [prod_pow_units, Fin.le_def, c, c.le]
end cartan_matrix_condition


end fast_growing_bounds_algebraic.analytic_diophantine_approximation.nilpotent_adjoint_growth_bounds
