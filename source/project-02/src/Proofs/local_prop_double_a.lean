import Proofs.valuation_determinant_bounds

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.Loc

open Module reduced_basis_valuation Val
open scoped NNReal Classical

theorem local_prop_double_a_instance : local_implication_double_a := by
  intro T hI L Ω F _ _ _ _ _ _ t₀ hB X b S M hM β hn
  have hC := T.extended_scheme_structure_instance.def_X
  have hm := T.loc.fill L Ω F t₀ hB X b S M hM
  have co := T.loc.coord L Ω F t₀ hB X b S M hM
  have sp := (T.loc.split L Ω F t₀ hB X b S M hM β).2
  obtain ⟨-, -, -, j_cusp_form_discriminant_decay, h_main_implication, -⟩ := hI L Ω F t₀ hB X b S M hM β
  have := hB.char
  have := alg_closed_char_zero_with_transcendental_ext.char_zero_k (k := Ω) (F := F)
  have product_le_exponential : b.1 2⁻¹ = 1 := by simpa [map_ofNat] using b.b_algebraMap_ne_zero (inv_ne_zero (two_ne_zero' L))
  obtain ⟨c, c0, c1, c2⟩ := (hM.par β).2.2 hn
  have matrix_divisibility_implies_subspace_preservation := congrArg (M.v (S.H_dominates_image β).1) c2
  rw [map_mul, (co _).2.2.1, mul_one, hM.ext] at matrix_divisibility_implies_subspace_preservation
  obtain ⟨ξ, rfl⟩ := hB.exists_rational_root c two_pos
  have h_k_witness : ξ ≠ 0 := fun h => c0 (by simp [h])
  have sub_poly_eval : b.1 ξ < 1 := by
    rw [map_pow] at c1
    exact lt_of_pow_lt_pow_left₀ 2 zero_le (by rwa [one_pow])
  have x1 : M.par β ∈ M.ring hC β := (hM.par β).1
  have parameter_y_at_least_one : M.par (S.H_dominates_image β) ∈ M.ring hC β := by
    have := (hM.par (S.H_dominates_image β)).1
    rwa [M.module_map_invariance] at this
  have pt : ∀ ζ, ζ ^ 2 = ξ ^ 2 → b.1 ζ = b.1 ξ → ∃ l : F →ₗ[Ω] Ω, l 1 = 1 ∧ ∀ a ∈ M.ring hC β,
      b.1 (l a - algebraMap L Ω (M.ev β a)) < 1 ∧ ∀ a' ∈ M.ring hC β,
        l (M.par β * a + M.par (S.H_dominates_image β) * a') = ζ * l (a + a') := fun ζ derivation_pair_in_closure total_scale => by
    obtain ⟨p, ⟨p1, p2⟩, -⟩ := (co β).2.1 ζ ⟨total_scale ▸ sub_poly_eval, fun _ => by
      rw [matrix_divisibility_implies_subspace_preservation, total_scale, map_pow, sq]
      exact mul_lt_of_lt_one_right (pos_iff_ne_zero.mpr ((map_ne_zero _).mpr h_k_witness)) sub_poly_eval⟩
    let U : Submodule Ω F := ⟨⟨⟨{a | p.upper_tail_sup 0 a}, hC.multiplicative_to_additive_valuation Ω F p 0 _ _⟩, .inl rfl⟩, fun e a h => by
      simpa [Algebra.smul_def] using p.field_valuation_mul hC.valuation_log_index_multiplicative_height_valuation_decompositio (p.zero_algebraMap hC.trivial_on_base e) h⟩
    have va := fun {a a'} => p.val_add_height_bound_valuation_framework hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.multiplicative_to_additive_valuation hC.trivial_on_base hC.val_residue_approx (a := a) (b := a')
    have vec_mul_matrix_col_expansion := fun {a a'} => p.valuation_val_mul hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.multiplicative_to_additive_valuation hC.trivial_on_base hC.val_residue_approx (a := a) (b := a')
    obtain ⟨l, hl⟩ := LinearMap.exists_extend (p := U)
      ⟨⟨fun a => p.val a.1, fun a a' => va a.2 a'.2⟩, fun e a => p.smul_fst_commutes hC e a.2⟩
    have l1 : ∀ a ∈ M.ring hC β, l a = p.val a := fun a h => LinearMap.congr_fun hl ⟨a, h.1 p p1⟩
    have two_pow_le_ack_three : p.val (M.par (S.H_dominates_image β)) = ζ := mul_left_cancel₀ (show ζ ≠ 0 from fun h => c0 (by simp [← derivation_pair_in_closure, h])) <| by
      rw [← sq, derivation_pair_in_closure, ← p2, ← vec_mul_matrix_col_expansion (x1.1 p p1) (parameter_y_at_least_one.1 p p1), c2, p.val_algebraMap_eq_id hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.multiplicative_to_additive_valuation hC.trivial_on_base hC.val_residue_approx]
    refine ⟨l, (l1 1 (one_mem _)).trans (p.ring_hom_preserves_one_discriminant_height_main hC), fun a h => ⟨l1 a h ▸ (hm.value β a h).2 p p1, fun a' h' => ?_⟩⟩
    rw [map_add, map_add, l1 _ (mul_mem x1 h), l1 _ (mul_mem parameter_y_at_least_one h'), vec_mul_matrix_col_expansion (x1.1 p p1) (h.1 p p1),
      vec_mul_matrix_col_expansion (parameter_y_at_least_one.1 p p1) (h'.1 p p1), p2, two_pow_le_ack_three, l1 a h, l1 a' h', mul_add]
  obtain ⟨l, l1, q_times_H1_times_exp_le_H1_pi⟩ := pt ξ rfl rfl
  obtain ⟨m, m1, double_poly_map⟩ := pt (-ξ) (neg_sq ξ) (b.1.map_neg ξ)
  have le : ∀ l : F →ₗ[Ω] Ω, ∀ a, b.1 (l a - algebraMap L Ω (M.ev β a)) < 1 → b.1 (l a) ≤ 1 := fun l a h => by
    simpa using b.1.map_add_le h.le (b.b_algebraMap_le_one (M.ev β a))
  have relation_monotone_zero_level : ∀ a ∈ M.ring hC β, b.1 (l a - m a) ≤ b.1 ξ := fun a h => by
    obtain ⟨e, -, u, hu, v, frame_derivative_formula, rfl⟩ := sp a h
    have k := (M.ring hC β).add_mem hu frame_derivative_formula
    have : l (algebraMap Ω F e + M.par β * u + M.par (S.H_dominates_image β) * v) -
        m (algebraMap Ω F e + M.par β * u + M.par (S.H_dominates_image β) * v) = ξ * (l (u + v) + m (u + v)) := by
      rw [add_assoc, l.map_add, m.map_add, (q_times_H1_times_exp_le_H1_pi u hu).2 v frame_derivative_formula, (double_poly_map u hu).2 v frame_derivative_formula, Algebra.algebraMap_eq_smul_one,
        map_smul, map_smul, l1, m1]
      ring
    rw [this, map_mul]
    exact mul_le_of_le_one_right' (b.1.map_add_le (le l _ (q_times_H1_times_exp_le_H1_pi _ k).1) (le m _ (double_poly_map _ k).1))
  have smul_2 : ∀ a, par_span_condition M β a → b.1 (((2⁻¹ : Ω) • (l + m)) a) ≤ b.1 (ξ ^ 2) := by
    rintro _ ⟨u, hu, v, frame_derivative_formula, rfl⟩
    rw [LinearMap.smul_apply, LinearMap.add_apply, (q_times_H1_times_exp_le_H1_pi u hu).2 v frame_derivative_formula, (double_poly_map u hu).2 v frame_derivative_formula, smul_eq_mul, map_mul, product_le_exponential,
      one_mul, neg_mul, ← sub_eq_add_neg, ← mul_sub, sq, map_mul, map_mul]
    exact mul_le_mul_right (relation_monotone_zero_level _ ((M.ring hC β).add_mem hu frame_derivative_formula)) _
  have one_le_I1 : ((2⁻¹ : Ω) • (l + m)) 1 = 1 := by
    rw [LinearMap.smul_apply, LinearMap.add_apply, l1, m1, smul_eq_mul]
    norm_num
  refine ⟨(2⁻¹ : Ω) • (l + m), one_le_I1, fun a h => ⟨?_, matrix_divisibility_implies_subspace_preservation ▸ ⟨smul_2 a, fun h' => ?_⟩⟩⟩
  · have : ((2⁻¹ : Ω) • (l + m)) a - algebraMap L Ω (M.ev β a) =
        2⁻¹ * (l a - algebraMap L Ω (M.ev β a) + (m a - algebraMap L Ω (M.ev β a))) := by
      rw [LinearMap.smul_apply, LinearMap.add_apply, smul_eq_mul]
      ring
    rw [this, map_mul, product_le_exponential, one_mul]
    exact b.1.map_add_lt (q_times_H1_times_exp_le_H1_pi a h).1 (double_poly_map a h).1
  · obtain ⟨e, -, u, hu, v, frame_derivative_formula, rfl⟩ := sp a h
    have k := b.1.map_sub_le h' (smul_2 _ ⟨u, hu, v, frame_derivative_formula, rfl⟩)
    rw [← map_sub, add_assoc, add_sub_cancel_right, Algebra.algebraMap_eq_smul_one, map_smul, one_le_I1, smul_eq_mul,
      mul_one] at k
    refine ⟨u + M.par (S.H_dominates_image β) * algebraMap Ω F (e / ξ ^ 2), (M.ring hC β).add_mem hu (mul_mem parameter_y_at_least_one
      (M.alg_map_mem_valuation_ideal hC hM.tocompatible_valuation_axioms β (by rw [map_div₀]; exact div_le_one_of_le₀ k zero_le))), v, frame_derivative_formula, ?_⟩
    rw [mul_add, ← mul_assoc, c2, ← map_mul, mul_div_cancel₀ _ c0]
    ring

end bounded_height_framework.scheme_height_bounds.Loc
