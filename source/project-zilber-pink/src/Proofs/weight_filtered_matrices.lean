import Proofs.pade_approx_presentation
import Proofs.pair_triple_doubling

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.torus_integral_analyticity
open Matrix almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2 almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.filtration_structure_filtration_weight_decomposition
open frobenius_lift_framework (graded_structure)
variable {n l p N : ℕ} {H : graded_structure n l} {μ : Fin l → ℤ} {A : Type} [CommRing A] {φ : A →+* A} {g g' u G' Γ : sq_matrix n A} {Z x : vec_2 n A}
variable (H μ) in
def to_onnf_abbrev (g : sq_matrix n A) : sq_matrix n A := of fun i j => if H.wt i ⬝ᵥ μ = H.wt j ⬝ᵥ μ then g i j else 0
variable (H μ) in
def fast_growing_structure (g : sq_matrix n A) : Prop := ∀ i j, H.wt i ⬝ᵥ μ ≠ H.wt j ⬝ᵥ μ → g i j = 0
theorem dot_product_neg_one_iff_zero : strict_weight_vanishing H (-μ) g ↔ ∀ i j, H.wt j ⬝ᵥ μ < H.wt i ⬝ᵥ μ → g i j = 0 := by simp only [strict_weight_vanishing, dotProduct_neg, neg_lt_neg_iff]
theorem filtered_poly_mul (a : strict_weight_vanishing H (-μ) g) (b : strict_weight_vanishing H (-μ) g') : to_onnf_abbrev H μ (g * g') = to_onnf_abbrev H μ g * to_onnf_abbrev H μ g' := by
  ext i j
  rw [dot_product_neg_one_iff_zero] at a b
  simp only [to_onnf_abbrev, of_apply, Matrix.mul_apply]
  split_ifs with h
  · refine Finset.sum_congr rfl fun m _ => ?_
    rcases lt_trichotomy (H.wt m ⬝ᵥ μ) (H.wt i ⬝ᵥ μ) with c | c | c
    · simp [a i m c]
    · rw [if_pos c.symm, if_pos (c.trans h)]
    · simp [b m j (h ▸ c)]
  · exact (Finset.sum_eq_zero fun m _ => by
      split_ifs with c d
      exacts [absurd (c.trans d) h, mul_zero _, zero_mul _, zero_mul _]).symm
theorem fast_growing_structure.eq (a : fast_growing_structure H μ g) : to_onnf_abbrev H μ g = g := Matrix.ext fun i j => by
  rw [to_onnf_abbrev, of_apply]; split_ifs with h
  exacts [rfl, (a i j h).symm]
theorem fast_growing_structure.lo (a : fast_growing_structure H μ g) : strict_weight_vanishing H (-μ) g := dot_product_neg_one_iff_zero.2 fun i j h => a i j h.ne'
theorem argmin_idempotent : fast_growing_structure H μ (to_onnf_abbrev H μ g) := fun _ _ h => if_neg h
theorem weight_condition_diagonal (d : Fin n → A) : fast_growing_structure H μ (diagonal d) := fun _ _ h => diagonal_apply_ne _ fun e => h (e ▸ rfl)
theorem filtered_poly_linear_map : to_onnf_abbrev H μ (g.map φ) = (to_onnf_abbrev H μ g).map φ := Matrix.ext fun i j => by simp [to_onnf_abbrev, apply_ite φ]
theorem weight_condition_iff : fast_growing_structure H μ g ↔ ∀ i j, g i j ≠ 0 → H.wt i - H.wt j ∈ algebraic_group_decomposition.weight_ker_subgroup ⊤ μ := forall₂_congr fun i j =>
  not_imp_comm.trans (imp_congr_right fun _ => by
    rw [← sub_eq_zero, ← sub_dotProduct]; exact ⟨fun h => ⟨trivial, h⟩, fun h => h.2⟩)
theorem fast_growing_structure.weight_condition_commute_frobenius (a : fast_growing_structure H μ g) : Commute g (weight_condition_commute_frobenius p H μ A) := Matrix.ext fun i j => by
  rw [filtration_structure_module_map_teichmuller_2.weight_condition_commute_frobenius, mul_diagonal, diagonal_mul, mul_comm]
  by_cases c : H.wt i ⬝ᵥ μ = H.wt j ⬝ᵥ μ
  · rw [c]
  · rw [a i j c, mul_zero, mul_zero]
theorem frobenius_power_action {s : ℕ} (h : ∀ i, x i ≠ 0 → H.wt i ⬝ᵥ μ + s = 1) : (weight_condition_commute_frobenius p H μ A ^ N) *ᵥ x = (p : A) ^ (s * N) • x := funext fun i => by
  rw [weight_condition_commute_frobenius, diagonal_pow, mulVec_diagonal, Pi.smul_apply, smul_eq_mul, Pi.pow_apply, pow_mul]
  by_cases c : x i = 0
  · rw [c, mul_zero, mul_zero]
  · rw [show (1 - H.wt i ⬝ᵥ μ).toNat = s by have := h i c; omega]
variable (E : filtration_structure_filtration_weight_decomposition.hypothesis_structure_nonzero_weights H μ A)
include E
omit E in
theorem ex_properties (z : main_arithmetic_geometry_results H μ ⊤ Z) : strict_weight_vanishing H (-μ) (ex H Z) ∧ to_onnf_abbrev H μ (ex H Z) = 1 := by
  have a := filtration_structure_filtration_weight_decomposition.hypothesis_structure_nonzero_weights.lo z
  have b := a.mul (U := {s | s ⬝ᵥ μ = -2}) a fun s (c : _ = _) t (d : _ = _) => by rw [Set.mem_setOf, add_dotProduct, c, d]; rfl
  have q : ∀ i j, H.wt j ⬝ᵥ μ ≤ H.wt i ⬝ᵥ μ → ex H Z i j = (1 : sq_matrix n A) i j := fun i j h => by
    rw [ex, Matrix.add_apply, Matrix.add_apply, Matrix.smul_apply, pow_two,
      not_not.1 (mt (a i j) (by rw [Set.mem_setOf, sub_dotProduct]; omega)),
      not_not.1 (mt (b i j) (by rw [Set.mem_setOf, sub_dotProduct]; omega)), smul_zero, add_zero, add_zero]
  refine ⟨dot_product_neg_one_iff_zero.2 fun i j h => (q i j h.le).trans (one_apply_ne fun e => h.ne (e ▸ rfl)), Matrix.ext fun i j => ?_⟩
  rw [to_onnf_abbrev, of_apply]; split_ifs with h
  exacts [q i j h.ge, (one_apply_ne fun e : i = j => h (e ▸ rfl)).symm]
variable (r : IsRegular (p : A))
include r
theorem equiv_torus_element (N : ℕ) : ∀ g, weight_condition_and_lattice_diff H ⊤ g → strict_weight_vanishing H (-μ) g → ∃ g', weight_condition_and_lattice_diff H ⊤ g' ∧ weight_condition_commute_frobenius p H μ A ^ N * g = g' * weight_condition_commute_frobenius p H μ A ^ N := by
  induction N with
  | zero => exact fun g a _ => ⟨g, a, by simp⟩
  | succ N ih =>
    intro g a b
    have e := E.neg_2.commute_with_element (p := p) b
    obtain ⟨g', c, d⟩ := ih _ (E.neg_2.regular_p_transfer_right_factor r a e) (iff_nonneg.2 (mem_implies_mem_transformed (iff_nonneg.1 b)))
    have f : weight_condition_commute_frobenius p H μ A * g = coprimality_of_Z_up p H (-μ) g * weight_condition_commute_frobenius p H μ A := regular_scalar_cancellation (r.pow 2) (by
      have h := E.product_mu_neg_mu (p := p)
      have h' := (weight_condition_diagonal _).weight_condition_commute_frobenius.eq.trans h
      rw [← mul_one (_ * g), ← mul_smul_comm, ← h', ← one_mul (coprimality_of_Z_up p H (-μ) g * _), ← smul_mul_assoc, ← h, mul_assoc, mul_assoc,
        ← mul_assoc g, ← mul_assoc (weight_condition_commute_frobenius p H (-μ) A), ← e]
      rfl)
    exact ⟨g', c, by rw [pow_succ, mul_assoc, f, ← mul_assoc, d, mul_assoc]⟩
theorem frobenius_division_existence (a : weight_condition_and_lattice_diff H ⊤ g) (b : strict_weight_vanishing H (-μ) g) (N : ℕ) : ∃ k, weight_condition_and_lattice_diff H ⊤ k ∧ iterate_map_multiply φ (weight_condition_commute_frobenius p H μ A * g) N = k * weight_condition_commute_frobenius p H μ A ^ N := by
  induction N with
  | zero => exact ⟨1, one_weight_support_and_adic_conditions, by simp [iterate_map_multiply]⟩
  | succ N ih =>
    obtain ⟨k, c, d⟩ := ih
    obtain ⟨g', e, f⟩ := equiv_torus_element E r (N + 1) g a b
    exact ⟨_, bounded_mul_F (map_weight_support_and_adic_conditions_3 c φ) e, by
      rw [iterate_map_multiply, d, Matrix.map_mul, Matrix.map_pow, map_weight_support_and_adic_conditions_4, mul_assoc, ← mul_assoc _ _ g, ← pow_succ, f, mul_assoc]⟩
theorem split (a : p_adic_field_data p H ⊤ N Γ) (b : strict_weight_vanishing H (-μ) Γ) : p_adic_field_data p H (algebraic_group_decomposition.weight_ker_subgroup ⊤ μ) N (to_onnf_abbrev H μ Γ) ∧
    ∃ k, weight_condition_and_lattice_diff H ⊤ k ∧ weight_condition_commute_frobenius p H μ A ^ N * Γ = k * (weight_condition_commute_frobenius p H μ A ^ N * to_onnf_abbrev H μ Γ) := by
  have y := E.triple_vec_difference_divisibility r a b
  generalize hY : Γ *ᵥ E.h - (p : A) ^ N • E.h = Y at y
  have y' : main_arithmetic_geometry_results H μ ⊤ (-Y) := fun i h => y i (neg_ne_zero.1 h)
  have d : ∀ N, p_adic_field_data p H ⊤ N (weight_condition_commute_frobenius p H μ A ^ N) := fun N => by
    induction N with
    | zero => exact zero_case_weight_support_and_adic_conditions one_weight_support_and_adic_conditions
    | succ N ih => exact pow_succ (weight_condition_commute_frobenius p H μ A) N ▸ additive_weight_support_and_adic_conditions ih (E.pair_implies_triple_at_one ⟨1, one_weight_support_and_adic_conditions, (mul_one _).symm⟩)
  have dg : fast_growing_structure H μ (weight_condition_commute_frobenius p H μ A ^ N) := by rw [weight_condition_commute_frobenius, diagonal_pow]; exact weight_condition_diagonal _
  have t := (additive_weight_support_and_adic_conditions (zero_case_weight_support_and_adic_conditions (p := p) (E.ex_mul_vec_eq_id y')) (additive_weight_support_and_adic_conditions (d N) a)).1
  have t1 := t E.h
  rw [← mulVec_mulVec, ← mulVec_mulVec, eq_add_of_sub_eq hY, mulVec_add, mulVec_smul, frobenius_power_action (s := 2) fun i h => by rw [(y i h).1]; rfl,
    frobenius_power_action (s := 1) fun i h => by rw [show H.wt i = 0 from E.h_satisfies_weight_zero i h, zero_dotProduct]; rfl, smul_smul, ← pow_add, one_mul, two_mul,
    ← smul_add, mulVec_smul, mulVec_add, E.ex_properties y' y, E.ex_mul_vec_add_shift y', add_comm E.h, add_neg_cancel_left, L.ad_smul_linear_bilinear_symplectic_bounds, smul_mul_assoc,
    zero_add, E.ad_h_maps_to_mu] at t1
  have t2 : fast_growing_structure H μ (ex H (-Y) * (weight_condition_commute_frobenius p H μ A ^ N * Γ)) := fun i j h => by
    have := congrFun (congrFun (regular_scalar_cancellation (r.pow _) t1) i) j
    rw [weight_diagonal_matrix, mul_diagonal, diagonal_mul, mul_comm, ← sub_eq_zero, ← sub_mul, ← Int.cast_sub] at this
    refine (isUnit_of_dvd_unit ?_ E.scaled_matrix_entry_expansion).mul_right_eq_zero.1 this
    have := abs_le.1 (E.w i); have := abs_le.1 (E.w j)
    have : H.wt j ⬝ᵥ μ - H.wt i ⬝ᵥ μ ∣ 6 := by
      generalize hz : H.wt j ⬝ᵥ μ - H.wt i ⬝ᵥ μ = z
      obtain rfl | rfl | rfl | rfl : z = -2 ∨ z = -1 ∨ z = 1 ∨ z = 2 := by omega
      all_goals decide
    exact_mod_cast Int.cast_dvd_cast (α := A) _ _ this
  have sum_bounded_by_next_growth := t2.eq
  rw [filtered_poly_mul (ex_properties y').1 (relation_mul_limit_integral_valuation dg.lo b), filtered_poly_mul dg.lo b, (ex_properties y').2, one_mul, dg.eq] at sum_bounded_by_next_growth
  obtain ⟨Γ', e⟩ := a.2.1
  have t_is_divisible_by_p := isRegular_of_isLeftRegular_det (regular_det_of_regular_p r a).left
  have s : fast_growing_structure H μ ((p : A) ^ (2 * N) • (1 : sq_matrix n A)) := by rw [smul_one_eq_diagonal]; exact weight_condition_diagonal _
  have b' : strict_weight_vanishing H (-μ) Γ' := cancel_2 b (regular_det_of_regular_p r a) (by
    rw [show Γ' * Γ = (p : A) ^ (2 * N) • 1 from t_is_divisible_by_p.left (by
      dsimp only; rw [← mul_assoc, e, smul_mul_assoc, mul_smul_comm, one_mul, mul_one])]
    exact s.lo)
  refine ⟨⟨fun x => (isRegular_of_isLeftRegular_det (regular_det_of_regular_p r (d N)).left).left (regular_scalar_cancellation (r.pow N) ?_),
    ⟨to_onnf_abbrev H μ Γ', by rw [← filtered_poly_mul b b', e, s.eq]⟩, weight_condition_iff.1 argmin_idempotent⟩, _, E.ex_mul_vec_eq_id y, by
      rw [sum_bounded_by_next_growth, ← mul_assoc, mul_eq_one_comm.1 (E.ex_negation_inverse y), one_mul]⟩
  have := t x
  rw [← sum_bounded_by_next_growth, ← mulVec_mulVec, ← mul_assoc (ad _ _ _), ← (d N).1, zero_add, pow_add, mul_smul, mul_assoc, smul_mul_assoc, mul_assoc] at this
  dsimp only
  rw [mul_smul_comm, this]
omit r in
theorem truncated_composition_in_kernel (P : p_adic_complete_regular p A) (z : main_arithmetic_geometry_results H μ ⊤ Z) (hu : weight_condition_and_lattice_diff H (algebraic_group_decomposition.weight_ker_subgroup ⊤ μ) u) (h : IsUnit (restricted_submatrix_determinant H μ G'))
    (q : Pair p H μ ⊤ φ N (weight_condition_commute_frobenius p H μ A * ex H Z * u) G' Γ) : ∃ Γ₀ w k, p_adic_field_data p H (algebraic_group_decomposition.weight_ker_subgroup ⊤ μ) N Γ₀ ∧ Γ₀.map φ * u = w * Γ₀ ∧
      weight_condition_and_lattice_diff H ⊤ k ∧ exponent_q_P φ (weight_condition_commute_frobenius p H μ A * ex H Z * u) Γ N = k * (Γ₀ * weight_condition_commute_frobenius p H μ A ^ N) := by
  rw [mul_assoc] at q ⊢
  obtain ⟨k, g, matrix_right_inverse, -, g1, g2, c⟩ := E.lift_is_valuation P φ q.wn.2 h
  have u1 := weight_condition_iff.2 hu.2
  have c1 := sandwich_mul_distrib q.mapped_G_satisfies_condition c
  have index_three := relation_mul_limit_integral_valuation (ex_properties z).1 u1.lo
  have b := E.indicator_energy_bound P g1 index_three g2 c1 (bounded_det_F (bounded_mul_F (E.ex_mul_vec_eq_id z) ⟨hu.1, fun _ _ _ => trivial⟩))
  obtain ⟨a, k', matrix_left_inverse, e⟩ := split E P.1 (N := N) (by simpa using additive_weight_support_and_adic_conditions (zero_case_weight_support_and_adic_conditions (p := p) matrix_right_inverse) q.up) b
  obtain ⟨k'', unit_shift_lemma, e'⟩ := frobenius_division_existence (φ := φ) E P.1 g1 g2 N
  have dg : fast_growing_structure H μ (weight_condition_commute_frobenius p H μ A) := weight_condition_diagonal _
  have c2 := congrArg (to_onnf_abbrev H μ) c1
  rw [filtered_poly_mul (relation_mul_limit_integral_valuation dg.lo g2) b, filtered_poly_mul dg.lo g2, filtered_poly_mul (quotient_ker_map_first b φ) (relation_mul_limit_integral_valuation dg.lo index_three), filtered_poly_mul dg.lo index_three, filtered_poly_mul (ex_properties z).1 u1.lo,
    (ex_properties z).2, one_mul, dg.eq, u1.eq, ← mul_assoc (to_onnf_abbrev H μ _), argmin_idempotent.weight_condition_commute_frobenius.eq, filtered_poly_linear_map, mul_assoc, mul_assoc] at c2
  have pair_four_eq_neg_2 := map_weight_support_and_adic_conditions_3 matrix_right_inverse (φ ^ N : A →+* A)
  refine ⟨_, _, _, a, (regular_element_cancellation_weight_support_and_adic_conditions P.1 c2).symm, bounded_mul_F (action_inverse_id pair_four_eq_neg_2) (bounded_mul_F unit_shift_lemma matrix_left_inverse), ?_⟩
  rw [(argmin_idempotent.weight_condition_commute_frobenius.pow_right N).eq, mul_assoc, mul_assoc, ← e, ← mul_assoc k'', ← e', phi_galois_cocycle_identity c1, Matrix.map_mul, mul_assoc,
    nonsing_inv_mul_cancel_left _ _ (bounded_det_F pair_four_eq_neg_2), exponent_q_P]
end almost_complex_lattice_automorphic.torus_integral_analyticity
