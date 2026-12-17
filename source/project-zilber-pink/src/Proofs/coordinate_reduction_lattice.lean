import Proofs.m_classification_level_zero

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.LT
open Matrix Finset almost_complex_lattice_automorphic.Lie
variable {ι : Type} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℤ} {u v p q : ι → ℤ} {P : (ι → ℤ) → Prop}

variable (M) in
def zeta_norm_bounds (i : ι) (v : ι → ℤ) : ι → ℤ := v - Pi.single i ((v ᵥ* M) i)
theorem basis_vector_is_reduced (i : ι) : local_solution_data_group_action_analytic_solution M (Pi.single i 1) := ⟨i, 0, .z, (sub_zero _).symm⟩
theorem reduce_coordinate_shift (i j : ι) (m : ι → ℤ) : Pi.single i 1 - (m + Pi.single j ((M i - m ᵥ* M) j)) = zeta_norm_bounds M j (Pi.single i 1 - m) := by
  rw [zeta_norm_bounds, sub_vecMul, single_one_vecMul, sub_add_eq_sub_sub]; rfl
theorem reduce_preserves_reduced (h : local_solution_data_group_action_analytic_solution M v) (j : ι) : local_solution_data_group_action_analytic_solution M (zeta_norm_bounds M j v) :=
  let ⟨i, m, o, e⟩ := h; ⟨i, _, o.s m j, e ▸ (reduce_coordinate_shift i j m).symm⟩
theorem reduced_by_induction (a : ∀ i, P (Pi.single i 1)) (c : ∀ v i, P v → P (zeta_norm_bounds M i v)) (h : local_solution_data_group_action_analytic_solution M v) : P v := by
  obtain ⟨i, m, o, rfl⟩ := h
  induction o with
  | z => exact (sub_zero (Pi.single i 1 : ι → ℤ)).symm ▸ a i
  | s m j _ ih => exact (reduce_coordinate_shift i j m).symm ▸ c _ j ih
theorem negation_preserves_reduced (t : ∀ i, M i i = 2) (h : local_solution_data_group_action_analytic_solution M v) : local_solution_data_group_action_analytic_solution M (-v) := reduced_by_induction (P := fun v => local_solution_data_group_action_analytic_solution M (-v))
  (fun i => by convert reduce_preserves_reduced (basis_vector_is_reduced (M := M) i) i using 1; ext j; by_cases q : j = i <;> simp [zeta_norm_bounds, q, t])
  (fun v i k => by convert reduce_preserves_reduced k i using 1; rw [zeta_norm_bounds, zeta_norm_bounds, neg_vecMul, Pi.neg_apply, Pi.single_neg]; abel) h
theorem reduce_involution (t : ∀ i, M i i = 2) (i : ι) : zeta_norm_bounds M i (zeta_norm_bounds M i v) = v := by
  ext j; by_cases q : j = i <;> simp [zeta_norm_bounds, q, t, sub_vecMul]; ring
theorem reduce_dot_product (i : ι) : zeta_norm_bounds M i v ⬝ᵥ p = v ⬝ᵥ p - (v ᵥ* M) i * p i := by rw [zeta_norm_bounds, sub_dotProduct, single_dotProduct]
theorem bounded_coordinates (h : dominant_weight_condition M p) (i : ι) : |p i| ≤ 1 := by simpa using h _ (basis_vector_is_reduced i)
theorem constant_solution_symmetric (h : finite_type_cartan_matrix M) (s : Mᵀ = M) {R : Type} [CommRing R] [IsDomain R] [CharZero R] {d : ι → R}
    (e : ∀ i j, (M i j : R) * d j = M j i * d i) (i j : ι) : d j = d i :=
  (h.con {j | d j = d i} ⟨i, rfl⟩ fun a k b z => (mul_left_cancel₀ (Int.cast_ne_zero.2 z)
    ((e a b).trans (congrArg (fun x : ℤ => (x : R) * d a) (congrFun₂ s a b)))).trans k).ge trivial
variable (M) in
structure positive_definite_form_structure (N : (ι → ℤ) →ₗ[ℤ] (ι → ℤ) →ₗ[ℤ] ℚ) : Prop where
  eval_shift_hom : finite_type_cartan_matrix M
  sym : Mᵀ = M
  pos : ∀ v, v ≠ 0 → 0 < v ⬝ᵥ M *ᵥ v
  unique_solution_bound : ∀ p, ∃ (δ : ℤ) (v : ι → ℤ), 0 < δ ∧ M *ᵥ v = δ • p
  mapped_G_satisfies_condition : ∀ p q, N p q = N q p
  scaling_factor_existence : ∀ v p, N (M *ᵥ v) p = (v ⬝ᵥ p : ℤ)
theorem exists_positive_definite_form (h : finite_type_cartan_matrix M) (s : Mᵀ = M) : ∃ N, positive_definite_form_structure M N := by
  obtain ⟨d, d1, d2⟩ := h.pos
  have embed_to_r_vector : ∀ v, v ≠ 0 → 0 < v ⬝ᵥ M *ᵥ v := fun v n => by
    obtain ⟨i, -⟩ := Function.ne_iff.1 n
    have := d2.dotProduct_mulVec_pos n
    rw [show d = fun _ => d i from funext (constant_solution_symmetric h s (fun a b => by simpa using d2.1.apply b a) i), ← mulVec_mulVec,
      diagonal_const_mulVec, mulVec_smul, dotProduct_smul] at this
    exact (mul_pos_iff_of_pos_left (d1 i)).1 this
  have dt : M.det ≠ 0 := fun z => let ⟨v, n, e⟩ := exists_mulVec_eq_zero_iff.2 z; by simpa [e] using embed_to_r_vector v n
  have cm : ∀ p q, p ⬝ᵥ adjugate M *ᵥ q = q ⬝ᵥ adjugate M *ᵥ p := fun p q => by
    rw [dotProduct_mulVec, ← mulVec_transpose, adjugate_transpose, s, dotProduct_comm]
  refine ⟨LinearMap.mk₂ ℤ (fun p q => (p ⬝ᵥ adjugate M *ᵥ q : ℤ) / M.det) (by simp [add_div]) (fun c m n => by
    rw [smul_dotProduct]; simp [mul_div_assoc]) (by simp [mulVec_add, add_div]) (fun c m n => by
    rw [mulVec_smul, dotProduct_smul]; simp [mul_div_assoc]), h, s, embed_to_r_vector, fun p => ⟨_, M.det • adjugate M *ᵥ p,
    mul_self_pos.2 dt, by rw [mulVec_smul, mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec, mul_smul]⟩,
    fun p q => congrArg (fun x : ℤ => (x : ℚ) / M.det) (cm p q), fun v p => ?_⟩
  rw [LinearMap.mk₂_apply, cm, mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, dotProduct_smul, dotProduct_comm, smul_eq_mul,
    Int.cast_mul, mul_div_cancel_left₀ _ (Int.cast_ne_zero.2 dt)]
variable (M) in
def full_partition_conditions (a b : ℤ) : Prop := ∃ (θ : ι → ℤ) (Y : ι → ι → ℤ), θ ⬝ᵥ M *ᵥ θ = 2 ∧
  ∀ i, 1 ≤ θ i ∧ (θ i = 1 → M *ᵥ Y i = (12 : ℤ) • Pi.single i 1 ∧ a ≤ Y i i ∧ Y i i ≤ b)

namespace positive_definite_form_structure
variable {N : (ι → ℤ) →ₗ[ℤ] (ι → ℤ) →ₗ[ℤ] ℚ} (h : positive_definite_form_structure M N)
include h
theorem vec_mul_matrix_col_expansion (v : ι → ℤ) : v ᵥ* M = M *ᵥ v := by rw [← mulVec_transpose, h.sym]
theorem col_dot_symm (u v : ι → ℤ) : u ⬝ᵥ M *ᵥ v = v ⬝ᵥ M *ᵥ u := by rw [dotProduct_mulVec, h.vec_mul_matrix_col_expansion, dotProduct_comm]
theorem row (i : ι) : M *ᵥ Pi.single i 1 = M i := by rw [← h.vec_mul_matrix_col_expansion, single_one_vecMul]; rfl
theorem norm_of_matrix_mul_vec (v p : ι → ℤ) : N p (M *ᵥ v) = (v ⬝ᵥ p : ℤ) := (h.mapped_G_satisfies_condition _ _).trans (h.scaling_factor_existence v p)
theorem norm_self_positive (n : p ≠ 0) : 0 < N p p := by
  obtain ⟨δ, v, d, e⟩ := h.unique_solution_bound p
  have a := h.scaling_factor_existence v (M *ᵥ v)
  have b : (0 : ℚ) < (v ⬝ᵥ M *ᵥ v : ℤ) := Int.cast_pos.2 (h.pos v fun z => smul_ne_zero d.ne' n (by rw [← e, z, mulVec_zero]))
  rw [← a, e, map_smul, map_smul, LinearMap.smul_apply] at b
  exact (smul_pos_iff_of_pos_left d).1 ((smul_pos_iff_of_pos_left d).1 b)
theorem integrable_zero_2 (n : N p p ≤ 0) : p = 0 := by_contra fun z => (h.norm_self_positive z).not_ge n
theorem q_nonneg (p : ι → ℤ) : 0 ≤ N p p := le_of_not_gt fun n => by simp [h.integrable_zero_2 n.le] at n
theorem e_is_idempotent (a b : ℤ) (p q : ι → ℤ) : N (a • p + b • q) (a • p + b • q) = a ^ 2 * N p p + 2 * a * b * N p q + b ^ 2 * N q q := by
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, h.mapped_G_satisfies_condition q p]
  simp only [zsmul_eq_mul]
  ring
theorem identity_2 (a : v ⬝ᵥ M *ᵥ v = 2) : N (p - (v ⬝ᵥ p) • M *ᵥ v) (p - (v ⬝ᵥ p) • M *ᵥ v) = N p p := by
  have := h.e_is_idempotent 1 (-(v ⬝ᵥ p)) p (M *ᵥ v)
  rw [one_smul, neg_smul, ← sub_eq_add_neg, h.scaling_factor_existence, h.norm_of_matrix_mul_vec, a] at this
  rw [this]; push_cast; ring
theorem exp_decay_factor (i : ι) : Pi.single i 1 ⬝ᵥ M *ᵥ Pi.single i 1 = 2 := by rw [h.row, single_dotProduct, h.eval_shift_hom.two, one_mul]
theorem dot_product_shift_identity_bilinear_form_root_geometry (i : ι) : v ⬝ᵥ (p - p i • M i) = zeta_norm_bounds M i v ⬝ᵥ p := by
  rw [reduce_dot_product, dotProduct_sub, dotProduct_smul, ← h.row, h.col_dot_symm, single_dotProduct, h.vec_mul_matrix_col_expansion, one_mul, smul_eq_mul, mul_comm]
theorem inner_product_of_Z_up (i : ι) (u v : ι → ℤ) : zeta_norm_bounds M i u ⬝ᵥ M *ᵥ zeta_norm_bounds M i v = u ⬝ᵥ M *ᵥ v := by
  nth_rw 2 [← reduce_involution (v := u) h.eval_shift_hom.two i]
  rw [← h.dot_product_shift_identity_bilinear_form_root_geometry (v := zeta_norm_bounds M i u), ← h.row, ← mulVec_smul, ← mulVec_sub, ← Pi.single_smul, smul_eq_mul, mul_one, ← h.vec_mul_matrix_col_expansion v]; rfl
theorem is_root_implies_self_pairing_two (r : local_solution_data_group_action_analytic_solution M v) : v ⬝ᵥ M *ᵥ v = 2 := reduced_by_induction (P := fun v => v ⬝ᵥ M *ᵥ v = 2) h.exp_decay_factor (fun v i k => (h.inner_product_of_Z_up i v v).trans k) r
theorem mu_is (n : N p p < 2) : dominant_weight_condition M p := fun v r => by
  have := (h.q_nonneg _).trans_eq (h.e_is_idempotent 2 (-(v ⬝ᵥ p)) p (M *ᵥ v))
  rw [h.scaling_factor_existence, h.norm_of_matrix_mul_vec, h.is_root_implies_self_pairing_two r] at this
  have k : (v ⬝ᵥ p) ^ 2 < 2 ^ 2 := by rify; qify at this; exact_mod_cast (by push_cast at this; linarith : ((v ⬝ᵥ p : ℤ) : ℚ) ^ 2 < 4)
  exact Int.lt_add_one_iff.1 (abs_lt_of_sq_lt_sq k zero_le_two)
theorem iterate_R_ge_two (a : u ⬝ᵥ M *ᵥ u = 2) (b : v ⬝ᵥ M *ᵥ v = 2) (c : 2 ≤ u ⬝ᵥ M *ᵥ v) : u = v := by_contra fun n => by
  have := h.pos _ (sub_ne_zero.2 n)
  rw [mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, h.col_dot_symm v u] at this
  omega
theorem exists_equiv_pair_condition (a : u ⬝ᵥ M *ᵥ u = 2) (b : v ⬝ᵥ M *ᵥ v = 2) (c : u ⬝ᵥ M *ᵥ v ≤ -2) : -u = v :=
  h.iterate_R_ge_two (by simpa [mulVec_neg] using a) b (by rw [neg_dotProduct]; omega)
theorem unit_dot_product_implies_local_solution_data (a : v ⬝ᵥ M *ᵥ v = 2) : local_solution_data_group_action_analytic_solution M v := by
  induction e : ∑ i, (v i).natAbs using Nat.strong_induction_on generalizing v with | _ n ih => ?_
  obtain ⟨i, -, p⟩ := exists_lt_of_sum_lt (s := univ) (f := fun _ => 0) (g := fun i => v i * (M *ᵥ v) i)
    (sum_const_zero.trans_lt (two_pos.trans_eq a.symm))
  by_cases q : 2 ≤ (M *ᵥ v) i
  · exact h.iterate_R_ge_two (h.exp_decay_factor i) a (by simpa using q) ▸ basis_vector_is_reduced i
  by_cases q' : (M *ᵥ v) i ≤ -2
  · exact h.exists_equiv_pair_condition (h.exp_decay_factor i) a (by simpa using q') ▸ negation_preserves_reduced h.eval_shift_hom.two (basis_vector_is_reduced i)
  have l : (zeta_norm_bounds M i v i).natAbs < (v i).natAbs := by
    rw [zeta_norm_bounds, Pi.sub_apply, Pi.single_eq_same, h.vec_mul_matrix_col_expansion]
    obtain k | k | k : (M *ᵥ v) i = 1 ∨ (M *ᵥ v) i = 0 ∨ (M *ᵥ v) i = -1 := by omega
    all_goals rw [k] at p ⊢; omega
  refine reduce_involution (v := v) h.eval_shift_hom.two i ▸ reduce_preserves_reduced (ih _ (e ▸ sum_lt_sum (fun j _ => ?_) ⟨i, mem_univ i, l⟩) ((h.inner_product_of_Z_up i v v).trans a) rfl) i
  by_cases k : j = i
  exacts [k ▸ l.le, by simp [zeta_norm_bounds, k]]
theorem induction_2 (c : ∀ v i, P v → P (zeta_norm_bounds M i v)) {i : ι} (a : P (Pi.single i 1)) (r : local_solution_data_group_action_analytic_solution M v) : P v := by
  refine reduced_by_induction (fun j => (h.eval_shift_hom.con {j | P (Pi.single j 1)} ⟨i, a⟩ fun i a j z => ?_).ge trivial) c r
  by_cases d : i = j
  · exact d ▸ a
  have k : ∀ i j, i ≠ j → M i j ≤ -1 → M i j = -1 := fun i j d l => by_contra fun n => by
    simpa [d] using congrFun (h.exists_equiv_pair_condition (h.exp_decay_factor i) (h.exp_decay_factor j) (by rw [h.col_dot_symm, h.row, single_dotProduct]; omega)) i
  have := off_diagonal_entries_bounded h.eval_shift_hom d z
  refine (congrArg P (funext fun l => ?_)).mp (c _ i (c _ j a))
  simp only [zeta_norm_bounds, sub_vecMul, single_vecMul, Pi.sub_apply, Pi.smul_apply, row_apply, h.eval_shift_hom.two, k i j d this.1,
    k j i (Ne.symm d) this.2, Pi.single_apply, smul_eq_mul]
  split_ifs <;> omega
theorem affine_set (c : ∀ p i, P (p - p i • M i) → P p) (a : ∀ p, dominant_weight_condition M p → 0 ≤ p → P p) (m : dominant_weight_condition M p) : P p := by
  obtain ⟨δ, ρ, d, e⟩ := h.unique_solution_bound 1
  induction k : (∑ i, |ρ i| - ρ ⬝ᵥ p).toNat using Nat.strong_induction_on generalizing p with | _ n ih => ?_
  by_cases z : 0 ≤ p
  · exact a p m z
  obtain ⟨i, l⟩ := not_forall.1 z
  have m' : dominant_weight_condition M (p - p i • M i) := fun v r => h.dot_product_shift_identity_bilinear_form_root_geometry i ▸ m _ (reduce_preserves_reduced r i)
  have b : ρ ⬝ᵥ (p - p i • M i) ≤ ∑ i, |ρ i| := sum_le_sum fun j _ => (le_abs_self _).trans
    ((abs_mul _ _).trans_le (mul_le_of_le_one_right (abs_nonneg _) (bounded_coordinates m' j)))
  refine c p i (ih _ ?_ m' rfl)
  have := mul_neg_of_pos_of_neg d (not_le.1 l)
  rw [h.dot_product_shift_identity_bilinear_form_root_geometry, reduce_dot_product, h.vec_mul_matrix_col_expansion, e, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one] at b ⊢
  omega
theorem swap_limit {a b : ℤ} (t : full_partition_conditions M a b) (m : dominant_weight_condition M p) : N p p = 0 ∨ a ≤ 12 * N p p ∧ 12 * N p p ≤ b := by
  obtain ⟨θ, Y, t1, t2⟩ := t
  refine h.affine_set (P := fun p => N p p = 0 ∨ a ≤ 12 * N p p ∧ 12 * N p p ≤ b) (fun p i k => ?_) (fun p m z => ?_) m
  · have := h.identity_2 (p := p) (h.exp_decay_factor i)
    rw [single_dotProduct, one_mul, h.row] at this
    exact this ▸ k
  refine (em (p = 0)).imp (fun e => by simp [e]) fun n => ?_
  obtain ⟨i, n⟩ := Function.ne_iff.1 n
  have l := (abs_le.1 (m θ (h.unit_dot_product_implies_local_solution_data t1))).2
  have g : ∀ j, p j ≤ θ j * p j := fun j => le_mul_of_one_le_left (z j) (t2 j).1
  have p1 : p i = 1 := (abs_le.1 (bounded_coordinates m i)).2.antisymm ((z i).lt_of_ne' n)
  obtain rfl : p = Pi.single i 1 := funext fun j => by
    by_cases q : j = i
    · rw [q, p1, Pi.single_eq_same]
    · have := (add_le_sum (f := fun j => θ j * p j) (fun j _ => (z j).trans (g j)) (mem_univ j) (mem_univ i) q).trans l
      rw [Pi.single_eq_of_ne q]
      exact le_antisymm (by linarith [g i, g j]) (z j)
  obtain ⟨one_le_y_x, y2⟩ := (t2 i).2 (le_antisymm (by simpa using l) (t2 i).1)
  have := h.scaling_factor_existence (Y i) (Pi.single i 1)
  rw [one_le_y_x, map_smul, LinearMap.smul_apply, zsmul_eq_mul, dotProduct_single, mul_one, Int.cast_ofNat] at this
  rw [this]; exact_mod_cast y2
theorem dual_basis_subtraction_identity (ϖ m : ι → ℤ) (i : ι) : ϖ - (m + Pi.single i ((ϖ - m ᵥ* M) i)) ᵥ* M = ϖ - m ᵥ* M - (ϖ - m ᵥ* M) i • M i := by
  rw [add_vecMul, single_vecMul, sub_add_eq_sub_sub]; rfl
theorem transpose_preserves_dominant_weight_condition (t : paired_relation_structure M q p) (n : p ≠ 0) : dominant_weight_condition Mᵀ q := fun v r => by
  obtain ⟨i, n⟩ := Function.ne_iff.1 n
  simpa using h.induction_2 (P := fun v => ∀ m, weight_lattice_closure M q m → |v ⬝ᵥ (q - m ᵥ* M)| ≤ 1) (i := i) (fun v j k m o => by
    rw [← h.dot_product_shift_identity_bilinear_form_root_geometry, ← h.dual_basis_subtraction_identity]; exact k _ (o.s m j)) (fun m o => by
    have a := t _ _ (o.s m i) o
    have b := t _ _ o (o.s m i)
    rw [add_sub_cancel_left, single_dotProduct] at a
    rw [sub_add_cancel_left, neg_dotProduct, single_dotProduct] at b
    rw [single_dotProduct, one_mul]
    exact (le_mul_of_one_le_right (abs_nonneg _) (Int.one_le_abs n)).trans ((abs_mul _ _).symm.trans_le (abs_le'.2 ⟨a, b⟩)))
    (h.sym ▸ r) 0 .z
end positive_definite_form_structure

end almost_complex_lattice_automorphic.LT
