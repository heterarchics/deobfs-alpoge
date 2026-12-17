module
public import Proofs.torsion_modular_construction

@[expose] public section

namespace valuation_height_bounds_4.theta_function_inner_product

open Real UpperHalfPlane Matrix
open scoped MatrixGroups

variable {p : ℕ} [Fact p.Prime]

def cross_product_with_matrix_action (J : Matrix (Fin 2) (Fin 2) (ZMod p)) (v : Fin 2 → ZMod p) : ZMod p :=
  v 0 * (J *ᵥ v) 1 - v 1 * (J *ᵥ v) 0

theorem off_diagonal_entry_nonzero (hp : 5 ≤ p) {J : Matrix (Fin 2) (Fin 2) (ZMod p)} {a b : Fin 2 → ZMod p}
    {c : ZMod p} (hc : c ≠ 0) (haJ : a ᵥ* J = c • a) (h_left_kernel_3 : b ᵥ* J = -c • b) (ha0 : a 0 ≠ 0)
    (corollary_Q : b 0 ≠ 0) : J 1 0 ≠ 0 := by
  intro eval_sum_result
  have apply_single_index := congrFun haJ 0
  have lie_adjugation_intertwining := congrFun h_left_kernel_3 0
  simp only [vecMul, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul, eval_sum_result, mul_zero,
    add_zero] at apply_single_index lie_adjugation_intertwining
  have h1 : J 0 0 = c := by
    have : a 0 * (J 0 0 - c) = 0 := by linear_combination apply_single_index
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left ha0)
  have h2 : J 0 0 = -c := by
    have : b 0 * (J 0 0 + c) = 0 := by linear_combination lie_adjugation_intertwining
    exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.1 this).resolve_left corollary_Q)
  have h2p : (2 : ZMod p) ≠ 0 := by
    have : ((2 : ℕ) : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      intro hd
      have := Nat.le_of_dvd (by norm_num) hd
      omega
    exact_mod_cast this
  have : 2 * c = 0 := by linear_combination h2 - h1
  exact hc ((mul_eq_zero.1 this).resolve_left h2p)

theorem diagonal_sum_and_determinant_constraints (hp : 5 ≤ p) {J : Matrix (Fin 2) (Fin 2) (ZMod p)} {a b : Fin 2 → ZMod p}
    {c : ZMod p} (hc : c ≠ 0) (haJ : a ᵥ* J = c • a) (h_left_kernel_3 : b ᵥ* J = -c • b) (ha0 : a 0 ≠ 0)
    (corollary_Q : b 0 ≠ 0) : J 1 1 = -J 0 0 ∧ J 0 0 * J 1 1 - J 0 1 * J 1 0 = -c ^ 2 := by
  have apply_single_index := congrFun haJ 0
  have E2 := congrFun haJ 1
  have lie_adjugation_intertwining := congrFun h_left_kernel_3 0
  have weight_decomposition_proximity := congrFun h_left_kernel_3 1
  simp only [vecMul, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul] at apply_single_index E2 lie_adjugation_intertwining weight_decomposition_proximity
  have valuation_subring_matrix_transfer : (J 0 0 - c) * (J 1 1 - c) - J 0 1 * J 1 0 = 0 := by
    have : a 0 * ((J 0 0 - c) * (J 1 1 - c) - J 0 1 * J 1 0) = 0 := by
      linear_combination (J 1 1 - c) * apply_single_index - J 1 0 * E2
    exact (mul_eq_zero.1 this).resolve_left ha0
  have lie_adjoint_and_bilinear_forms : (J 0 0 + c) * (J 1 1 + c) - J 0 1 * J 1 0 = 0 := by
    have : b 0 * ((J 0 0 + c) * (J 1 1 + c) - J 0 1 * J 1 0) = 0 := by
      linear_combination (J 1 1 + c) * lie_adjugation_intertwining - J 1 0 * weight_decomposition_proximity
    exact (mul_eq_zero.1 this).resolve_left corollary_Q
  have h2p : (2 : ZMod p) ≠ 0 := by
    have : ((2 : ℕ) : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      intro hd
      have := Nat.le_of_dvd (by norm_num) hd
      omega
    exact_mod_cast this
  have pred_trace : J 0 0 + J 1 1 = 0 := by
    have : (2 * c) * (J 0 0 + J 1 1) = 0 := by linear_combination lie_adjoint_and_bilinear_forms - valuation_subring_matrix_transfer
    exact (mul_eq_zero.1 this).resolve_left (mul_ne_zero h2p hc)
  refine ⟨by linear_combination pred_trace, ?_⟩
  linear_combination valuation_subring_matrix_transfer + c * pred_trace

theorem sl2_preserves_cross_product (g : SL(2, ZMod p)) (v w : Fin 2 → ZMod p) :
    (g.1 *ᵥ v) 0 * (g.1 *ᵥ w) 1 - (g.1 *ᵥ v) 1 * (g.1 *ᵥ w) 0 = v 0 * w 1 - v 1 * w 0 := by
  have det_bound_divisibility : g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 = 1 := by
    have := g.2
    rwa [det_fin_two] at this
  simp only [mulVec, dotProduct, Fin.sum_univ_two]
  linear_combination (v 0 * w 1 - v 1 * w 0) * det_bound_divisibility

theorem cross_product_sign_under_stabilizer {J : Matrix (Fin 2) (Fin 2) (ZMod p)} {g : SL(2, ZMod p)}
    (hg : g ∈ stabilizer_orbit_set J) (v : Fin 2 → ZMod p) :
    cross_product_with_matrix_action J (g.1 *ᵥ v) = cross_product_with_matrix_action J v ∨ cross_product_with_matrix_action J (g.1 *ᵥ v) = -cross_product_with_matrix_action J v := by
  simp only [stabilizer_orbit_set, Finset.mem_filter, Finset.mem_univ, true_and] at hg
  rcases hg with h | h
  · left
    have left_kernel_of_one_minus_eps : J *ᵥ (g.1 *ᵥ v) = g.1 *ᵥ (J *ᵥ v) := by rw [mulVec_mulVec, mulVec_mulVec, h]
    unfold cross_product_with_matrix_action
    rw [left_kernel_of_one_minus_eps, sl2_preserves_cross_product]
  · right
    have h' : J * g.1 = -(g.1 * J) := by rw [h, neg_neg]
    have left_kernel_of_one_minus_eps : J *ᵥ (g.1 *ᵥ v) = -(g.1 *ᵥ (J *ᵥ v)) := by
      rw [mulVec_mulVec, mulVec_mulVec, h', neg_mulVec]
    unfold cross_product_with_matrix_action
    rw [left_kernel_of_one_minus_eps]
    have := sl2_preserves_cross_product g v (J *ᵥ v)
    simp only [Pi.neg_apply]
    linear_combination -this

theorem stabilizer_element_structure (hp : 5 ≤ p) {J : Matrix (Fin 2) (Fin 2) (ZMod p)}
    {a b : Fin 2 → ZMod p} {c : ZMod p} (hc : c ≠ 0) (haJ : a ᵥ* J = c • a)
    (h_left_kernel_3 : b ᵥ* J = -c • b) (ha0 : a 0 ≠ 0) (corollary_Q : b 0 ≠ 0) {g : SL(2, ZMod p)}
    (hg : g ∈ stabilizer_orbit_set J) (eval_sum_result : g 1 0 = 0) (h1 : g ≠ 1) (h2 : g ≠ -1) :
    g 1 1 = -g 0 0 ∧ g 0 1 * J 1 0 = -2 * J 0 0 * g 0 0 ∧ g 0 0 ^ 2 = -1 := by
  have h_j_pow_eq_u_pow := off_diagonal_entry_nonzero hp hc haJ h_left_kernel_3 ha0 corollary_Q
  have det_bound_divisibility : g.1 0 0 * g.1 1 1 = 1 := by
    have := g.2
    rw [det_fin_two, eval_sum_result, mul_zero, sub_zero] at this
    exact this
  simp only [stabilizer_orbit_set, Finset.mem_filter, Finset.mem_univ, true_and] at hg
  rcases hg with h | h
  · exfalso
    have frame_e1_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant := congrFun (congrFun h 1) 0
    have block_matrix_product_first_entry := congrFun (congrFun h 0) 0
    simp only [mul_apply, Fin.sum_univ_two, eval_sum_result, zero_mul, mul_zero, zero_add, add_zero] at frame_e1_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant block_matrix_product_first_entry
    have hd : g.1 1 1 = g.1 0 0 := by
      have : J 1 0 * (g.1 1 1 - g.1 0 0) = 0 := by linear_combination frame_e1_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant
      exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left h_j_pow_eq_u_pow)
    have hb : g.1 0 1 = 0 := by
      have : J 1 0 * g.1 0 1 = 0 := by linear_combination block_matrix_product_first_entry
      exact (mul_eq_zero.1 this).resolve_left h_j_pow_eq_u_pow
    rw [hd] at det_bound_divisibility
    have hsq : (g.1 0 0 - 1) * (g.1 0 0 + 1) = 0 := by linear_combination det_bound_divisibility
    rcases mul_eq_zero.1 hsq with hx | hx
    · apply h1
      have hx' : g.1 0 0 = 1 := sub_eq_zero.1 hx
      ext i j
      fin_cases i <;> fin_cases j <;> simp [hx', hb, eval_sum_result, hd]
    · apply h2
      have hx' : g.1 0 0 = -1 := eq_neg_of_add_eq_zero_left hx
      ext i j
      fin_cases i <;> fin_cases j <;> simp [hx', hb, eval_sum_result, hd]
  · have frame_e1_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant := congrFun (congrFun h 1) 0
    have block_matrix_product_first_entry := congrFun (congrFun h 0) 0
    simp only [Matrix.neg_apply, mul_apply, Fin.sum_univ_two, eval_sum_result, zero_mul, mul_zero, zero_add,
      add_zero] at frame_e1_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant block_matrix_product_first_entry
    have hd : g.1 1 1 = -g.1 0 0 := by
      have : J 1 0 * (g.1 1 1 + g.1 0 0) = 0 := by linear_combination frame_e1_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant
      exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.1 this).resolve_left h_j_pow_eq_u_pow)
    refine ⟨hd, by linear_combination block_matrix_product_first_entry, ?_⟩
    rw [hd] at det_bound_divisibility
    linear_combination -det_bound_divisibility

theorem stabilizer_diagonal_entry_squared_is_neg_one (hp : 5 ≤ p) {J : Matrix (Fin 2) (Fin 2) (ZMod p)}
    {a b : Fin 2 → ZMod p} {c : ZMod p} (hc : c ≠ 0) (haJ : a ᵥ* J = c • a)
    (h_left_kernel_3 : b ᵥ* J = -c • b) (ha0 : a 0 ≠ 0) (corollary_Q : b 0 ≠ 0) {g : SL(2, ZMod p)}
    (hg : g ∈ stabilizer_orbit_set J) (eval_sum_result : g 1 0 = 0) (h1 : g ≠ 1) (h2 : g ≠ -1) :
    g 0 0 ^ 2 = -1 :=
  (stabilizer_element_structure hp hc haJ h_left_kernel_3 ha0 corollary_Q hg eval_sum_result h1 h2).2.2

theorem sqrt_neg_one_count_bound :
    (Finset.univ.filter fun x : ZMod p => x ^ 2 = -1).card ≤ 2 := by
  by_cases kernel_nonzero : (Finset.univ.filter fun x : ZMod p => x ^ 2 = -1).Nonempty
  · obtain ⟨r, hr⟩ := kernel_nonzero
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
    calc (Finset.univ.filter fun x : ZMod p => x ^ 2 = -1).card ≤ ({r, -r} : Finset (ZMod p)).card := by
          refine Finset.card_le_card fun x hx => ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
          have : (x - r) * (x + r) = 0 := by linear_combination hx - hr
          rcases mul_eq_zero.1 this with h | h
          · simp [sub_eq_zero.1 h]
          · simp [eq_neg_of_add_eq_zero_left h]
      _ ≤ 2 := Finset.card_le_two
  · rw [Finset.not_nonempty_iff_eq_empty.1 kernel_nonzero]
    simp

theorem borel_subgroup_upper_triangular_card_le_two (hp : 5 ≤ p) {J : Matrix (Fin 2) (Fin 2) (ZMod p)}
    {a b : Fin 2 → ZMod p} {c : ZMod p} (hc : c ≠ 0) (haJ : a ᵥ* J = c • a)
    (h_left_kernel_3 : b ᵥ* J = -c • b) (ha0 : a 0 ≠ 0) (corollary_Q : b 0 ≠ 0) :
    ((stabilizer_orbit_set J).filter fun g => g 1 0 = 0 ∧ g ≠ 1 ∧ g ≠ -1).card ≤ 2 := by
  have h_j_pow_eq_u_pow := off_diagonal_entry_nonzero hp hc haJ h_left_kernel_3 ha0 corollary_Q
  refine le_trans (Finset.card_le_card_of_injOn (fun g : SL(2, ZMod p) => g 0 0) ?_ ?_)
    sqrt_neg_one_count_bound
  · intro g hg
    simp only [Finset.coe_filter, Set.mem_setOf_eq] at hg
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq]
    exact stabilizer_diagonal_entry_squared_is_neg_one hp hc haJ h_left_kernel_3 ha0 corollary_Q hg.1 hg.2.1 hg.2.2.1 hg.2.2.2
  · intro g hg g' hg' hgg
    simp only [Finset.coe_filter, Set.mem_setOf_eq] at hg hg'
    simp only at hgg
    obtain ⟨d1, c1, -⟩ := stabilizer_element_structure hp hc haJ h_left_kernel_3 ha0 corollary_Q hg.1 hg.2.1 hg.2.2.1 hg.2.2.2
    obtain ⟨d2, c2, -⟩ :=
      stabilizer_element_structure hp hc haJ h_left_kernel_3 ha0 corollary_Q hg'.1 hg'.2.1 hg'.2.2.1 hg'.2.2.2
    have height_zero_one_bound : g.1 0 1 = g'.1 0 1 := by
      have : J 1 0 * (g.1 0 1 - g'.1 0 1) = 0 := by linear_combination c1 - c2 - 2 * J 0 0 * hgg
      exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left h_j_pow_eq_u_pow)
    ext i j
    fin_cases i <;> fin_cases j
    · exact hgg
    · exact height_zero_one_bound
    · simp [hg.2.1, hg'.2.1]
    · simp only [Fin.mk_one, Fin.isValue]
      rw [d1, d2, hgg]



theorem two_ne_zero_in_zmod_p_theta_function_inner_product (hp : 5 ≤ p) : (2 : ZMod p) ≠ 0 := by
  intro h
  have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at h'
  have := Nat.le_of_dvd (by norm_num) h'
  omega

theorem trace_two_of_fixed_vector {h : SL(2, ZMod p)} {v : Fin 2 → ZMod p} (boolean_component_weight : v ≠ 0)
    (hfix : h.1 *ᵥ v = v) : h 0 0 + h 1 1 = 2 := by
  have h0 : (h.1 - 1) *ᵥ v = 0 := by rw [sub_mulVec, one_mulVec, hfix, sub_self]
  have det_bound_divisibility : (h.1 - 1).det = 0 := Matrix.exists_mulVec_eq_zero_iff.1 ⟨v, boolean_component_weight, h0⟩
  have moller_column_decomposition : h.1.det = 1 := h.2
  rw [det_fin_two] at det_bound_divisibility moller_column_decomposition
  simp only [Matrix.sub_apply, one_apply_eq, one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
    one_apply_ne (by decide : (1 : Fin 2) ≠ 0), sub_zero] at det_bound_divisibility
  linear_combination moller_column_decomposition - det_bound_divisibility

theorem stabilizer_element_with_fixed_vector_is_identity (hp : 5 ≤ p) {J : Matrix (Fin 2) (Fin 2) (ZMod p)} {c : ZMod p}
    (hc : c ≠ 0) (hl : J 1 0 ≠ 0) (pred_trace : J 1 1 = -J 0 0)
    (det_bound_divisibility : J 0 0 * J 1 1 - J 0 1 * J 1 0 = -c ^ 2) {h : SL(2, ZMod p)}
    (hh : h.1 * J = J * h.1 ∨ h.1 * J = -(J * h.1)) {v : Fin 2 → ZMod p} (boolean_component_weight : v ≠ 0)
    (hfix : h.1 *ᵥ v = v) : h = 1 := by
  have htwo := trace_two_of_fixed_vector boolean_component_weight hfix
  have h2 := two_ne_zero_in_zmod_p_theta_function_inner_product hp
  have moller_column_decomposition : h 0 0 * h 1 1 - h 0 1 * h 1 0 = 1 := by
    have hd : h.1.det = 1 := h.2
    rwa [det_fin_two] at hd
  have hC : J 0 0 ^ 2 + J 0 1 * J 1 0 = c ^ 2 := by
    rw [pred_trace] at det_bound_divisibility
    linear_combination -det_bound_divisibility
  rcases hh with hh | hh
  · have block_matrix_product_first_entry := congrFun (congrFun hh 0) 0
    have frame_e1_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant := congrFun (congrFun hh 1) 0
    simp only [mul_apply, Fin.sum_univ_two] at block_matrix_product_first_entry frame_e1_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant
    have h1 : h 0 1 * J 1 0 = J 0 1 * h 1 0 := by linear_combination block_matrix_product_first_entry
    have h3 : J 1 0 * (h 0 0 - h 1 1) = 2 * J 0 0 * h 1 0 := by
      rw [pred_trace] at frame_e1_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant
      linear_combination -frame_e1_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant
    have hz : 4 * c ^ 2 * h 1 0 ^ 2 = 0 := by
      linear_combination (-4 * h 1 0 ^ 2) * hC -
        (2 * J 0 0 * h 1 0 + J 1 0 * (h 0 0 - h 1 1)) * h3 - 4 * J 1 0 * h 1 0 * h1 +
        J 1 0 ^ 2 * (h 0 0 + h 1 1 + 2) * htwo - 4 * J 1 0 ^ 2 * moller_column_decomposition
    have h4 : (4 : ZMod p) ≠ 0 := by
      have : (4 : ZMod p) = 2 * 2 := by norm_num
      rw [this]
      exact mul_ne_zero h2 h2
    have hz' : h 1 0 = 0 := by
      rcases mul_eq_zero.1 hz with h' | h'
      · rcases mul_eq_zero.1 h' with h'' | h''
        · exact absurd h'' h4
        · exact absurd (pow_eq_zero_iff two_ne_zero |>.1 h'') hc
      · exact pow_eq_zero_iff two_ne_zero |>.1 h'
    have hy : h 0 1 = 0 := by
      rw [hz', mul_zero] at h1
      exact (mul_eq_zero.1 h1).resolve_right hl
    have hxw : h 0 0 = h 1 1 := by
      rw [hz', mul_zero] at h3
      have := (mul_eq_zero.1 h3).resolve_left hl
      linear_combination this
    have hx : h 0 0 = 1 := by
      have : 2 * (h 0 0 - 1) = 0 := by linear_combination htwo + hxw
      have := (mul_eq_zero.1 this).resolve_left h2
      linear_combination this
    ext i j
    fin_cases i <;> fin_cases j
    · simpa using hx
    · simpa using hy
    · simpa using hz'
    · simpa [← hxw] using hx
  · have frame_e1_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant := congrFun (congrFun hh 1) 0
    simp only [mul_apply, Fin.sum_univ_two, Matrix.neg_apply] at frame_e1_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant
    rw [pred_trace] at frame_e1_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant
    have hs : J 1 0 * (h 0 0 + h 1 1) = 0 := by linear_combination frame_e1_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant
    have := (mul_eq_zero.1 hs).resolve_left hl
    rw [htwo] at this
    exact absurd this h2

theorem stabilizer_inverse_symmetry {J : Matrix (Fin 2) (Fin 2) (ZMod p)} {g : SL(2, ZMod p)} {s : ZMod p}
    (hs : s * s = 1) (e : g.1 * J = s • (J * g.1)) : (g⁻¹).1 * J = s • (J * (g⁻¹).1) := by
  have hl : (g⁻¹).1 * g.1 = 1 := congrArg Subtype.val (inv_mul_cancel g)
  have hr : g.1 * (g⁻¹).1 = 1 := congrArg Subtype.val (mul_inv_cancel g)
  have e' : J * g.1 = s • (g.1 * J) := by
    rw [e, smul_smul, hs, one_smul]
  calc (g⁻¹).1 * J = (g⁻¹).1 * (J * g.1) * (g⁻¹).1 := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, hr, Matrix.mul_one]
    _ = s • ((g⁻¹).1 * g.1 * J * (g⁻¹).1) := by
        rw [e', Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc (g⁻¹).1 g.1 J]
    _ = s • (J * (g⁻¹).1) := by rw [hl, Matrix.one_mul]

theorem stabilizer_element_twisted_commutation {J : Matrix (Fin 2) (Fin 2) (ZMod p)} {g : SL(2, ZMod p)}
    (hg : g ∈ stabilizer_orbit_set J) : ∃ s : ZMod p, s * s = 1 ∧ (s = 1 ∨ s = -1) ∧
      g.1 * J = s • (J * g.1) := by
  simp only [stabilizer_orbit_set, Finset.mem_filter, Finset.mem_univ, true_and] at hg
  rcases hg with h | h
  · exact ⟨1, by ring, Or.inl rfl, by rw [h, one_smul]⟩
  · exact ⟨-1, by ring, Or.inr rfl, by rw [h, neg_one_smul]⟩

theorem stabilizer_action_on_vector_injective (hp : 5 ≤ p) {J : Matrix (Fin 2) (Fin 2) (ZMod p)}
    {a b : Fin 2 → ZMod p} {c : ZMod p} (hc : c ≠ 0) (haJ : a ᵥ* J = c • a)
    (h_left_kernel_3 : b ᵥ* J = -c • b) (ha0 : a 0 ≠ 0) (corollary_Q : b 0 ≠ 0) {v : Fin 2 → ZMod p} (boolean_component_weight : v ≠ 0)
    {g g' : SL(2, ZMod p)} (hg : g ∈ stabilizer_orbit_set J) (hg' : g' ∈ stabilizer_orbit_set J)
    (e : g.1 *ᵥ v = g'.1 *ᵥ v) : g = g' := by
  have hl := off_diagonal_entry_nonzero hp hc haJ h_left_kernel_3 ha0 corollary_Q
  obtain ⟨pred_trace, det_bound_divisibility⟩ := diagonal_sum_and_determinant_constraints hp hc haJ h_left_kernel_3 ha0 corollary_Q
  obtain ⟨s, hss, hs1, hs⟩ := stabilizer_element_twisted_commutation hg
  obtain ⟨s', hss', h_integral_elem, hs'⟩ := stabilizer_element_twisted_commutation hg'
  have hi := stabilizer_inverse_symmetry hss' hs'
  have hm : (g'⁻¹ * g).1 = (g'⁻¹).1 * g.1 := rfl
  have H_product_rule : (g'⁻¹ * g).1 * J = (s * s') • (J * (g'⁻¹ * g).1) := by
    rw [hm, Matrix.mul_assoc, hs, Matrix.mul_smul, ← Matrix.mul_assoc, hi,
      Matrix.smul_mul, smul_smul, Matrix.mul_assoc]
  have bounded_dep_constant : (g'⁻¹ * g).1 * J = J * (g'⁻¹ * g).1 ∨ (g'⁻¹ * g).1 * J = -(J * (g'⁻¹ * g).1) := by
    rcases hs1 with rfl | rfl <;> rcases h_integral_elem with rfl | rfl
    · left; simpa using H_product_rule
    · right; simpa using H_product_rule
    · right; simpa using H_product_rule
    · left; simpa using H_product_rule
  have hfix : (g'⁻¹ * g).1 *ᵥ v = v := by
    have l_ne_one : (g'⁻¹).1 * g'.1 = 1 := congrArg Subtype.val (inv_mul_cancel g')
    rw [hm, ← mulVec_mulVec, e, mulVec_mulVec, l_ne_one, one_mulVec]
  have h1 := stabilizer_element_with_fixed_vector_is_identity hp hc hl pred_trace det_bound_divisibility bounded_dep_constant boolean_component_weight hfix
  exact (inv_mul_eq_one.1 h1).symm

theorem stabilizer_fiber_card_le_two (hp : 5 ≤ p) {J : Matrix (Fin 2) (Fin 2) (ZMod p)}
    {a b : Fin 2 → ZMod p} {c : ZMod p} (hc : c ≠ 0) (haJ : a ᵥ* J = c • a)
    (h_left_kernel_3 : b ᵥ* J = -c • b) (ha0 : a 0 ≠ 0) (corollary_Q : b 0 ≠ 0) {v : Fin 2 → ZMod p} (boolean_component_weight : v ≠ 0)
    (w : Fin 2 → ZMod p) : ((stabilizer_orbit_set J).filter fun g => g.1 *ᵥ v = w).card ≤ 2 := by
  refine (Finset.card_le_one.2 fun g hg g' hg' => ?_).trans (by norm_num)
  simp only [Finset.mem_filter] at hg hg'
  exact stabilizer_action_on_vector_injective hp hc haJ h_left_kernel_3 ha0 corollary_Q boolean_component_weight hg.1 hg'.1 (hg.2.trans hg'.2.symm)

theorem stabilizer_card_le_two_p (hp : 5 ≤ p) {J : Matrix (Fin 2) (Fin 2) (ZMod p)}
    {a b : Fin 2 → ZMod p} {c : ZMod p} (hc : c ≠ 0) (haJ : a ᵥ* J = c • a)
    (h_left_kernel_3 : b ᵥ* J = -c • b) (ha0 : a 0 ≠ 0) (corollary_Q : b 0 ≠ 0) :
    (stabilizer_orbit_set J).card ≤ 2 * p := by
  have hl := off_diagonal_entry_nonzero hp hc haJ h_left_kernel_3 ha0 corollary_Q
  obtain ⟨pred_trace, det_bound_divisibility⟩ := diagonal_sum_and_determinant_constraints hp hc haJ h_left_kernel_3 ha0 corollary_Q
  set α : Fin 2 → ZMod p := ![c + J 0 0, J 1 0] with h_alpha_def
  have hα : α ≠ 0 := fun h => hl (by simpa [α] using congrFun h 1)
  have h_j_mul_v_alpha : J *ᵥ α = c • α := by
    ext i
    fin_cases i
    · simp only [α, mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.isValue]
      rw [pred_trace] at det_bound_divisibility
      linear_combination -det_bound_divisibility
    · simp only [α, mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Pi.smul_apply, smul_eq_mul, Fin.mk_one, Fin.isValue]
      rw [pred_trace]
      ring
  have hK : ∀ μ : ZMod p, (Finset.univ.filter fun u : Fin 2 → ZMod p => J *ᵥ u = μ • u).card ≤ p := by
    intro μ
    calc (Finset.univ.filter fun u : Fin 2 → ZMod p => J *ᵥ u = μ • u).card
        ≤ (Finset.univ : Finset (ZMod p)).card := by
          refine Finset.card_le_card_of_injOn (fun u => u 1) (by intro u _; simp) ?_
          intro u hu u' hu' e
          simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hu hu'
          have h1 := congrFun hu 1
          have h_coeff_eq_4 := congrFun hu' 1
          simp only [mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul] at h1 h_coeff_eq_4
          have e' : u 1 = u' 1 := e
          have h0 : u 0 = u' 0 := by
            apply mul_left_cancel₀ hl
            linear_combination h1 - h_coeff_eq_4 + (μ - J 1 1) * e'
          funext i
          fin_cases i
          · exact h0
          · exact e'
      _ = p := by simp [ZMod.card]
  have hinj : Set.InjOn (fun g : SL(2, ZMod p) => g.1 *ᵥ α) (stabilizer_orbit_set J) :=
    fun g hg g' hg' e => stabilizer_action_on_vector_injective hp hc haJ h_left_kernel_3 ha0 corollary_Q hα hg hg' e
  have hsub : (stabilizer_orbit_set J).image (fun g : SL(2, ZMod p) => g.1 *ᵥ α) ⊆
      (Finset.univ.filter fun u : Fin 2 → ZMod p => J *ᵥ u = c • u) ∪
        (Finset.univ.filter fun u : Fin 2 → ZMod p => J *ᵥ u = (-c) • u) := by
    intro u hu
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hu
    simp only [stabilizer_orbit_set, Finset.mem_filter, Finset.mem_univ, true_and] at hg
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hg with h | h
    · left
      rw [mulVec_mulVec, ← h, ← mulVec_mulVec, h_j_mul_v_alpha, mulVec_smul]
    · right
      have h' : J * g.1 = -(g.1 * J) := by rw [h, neg_neg]
      rw [mulVec_mulVec, h', neg_mulVec, ← mulVec_mulVec, h_j_mul_v_alpha, mulVec_smul]
      simp
  calc (stabilizer_orbit_set J).card
      = ((stabilizer_orbit_set J).image fun g : SL(2, ZMod p) => g.1 *ᵥ α).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := Finset.card_union_le _ _
    _ ≤ p + p := add_le_add (hK c) (hK (-c))
    _ = 2 * p := by ring

end valuation_height_bounds_4.theta_function_inner_product
