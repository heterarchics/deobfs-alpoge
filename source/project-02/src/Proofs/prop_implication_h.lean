import Proofs.eigenvalue_decomposition
import Proofs.valuation_reduction_map_2
import Proofs.valuation_ring_hom_props_3

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation.lattice_reduction_main

open Module Finset
open scoped NNReal Classical

theorem prop_implication_h_instance : prop_a_implies_prop_e := by
  intro hA hK hC hP left_kernel_of_one_minus_eps L Ω F _ _ _ _ _ _ t hb hg C r d₀ d a₀ a hs b q e c hq he
  obtain ⟨hu, ⟨w, hw, hwu⟩, hint⟩ := (hA.mean L Ω t hb).pair_AD_satisfies C.N b
  obtain ⟨d0, downward_map, -⟩ := hC L Ω t hb C.N b d₀ hs.edge_point.1 hs.edge_point.2 w hw hwu
  obtain ⟨-, aeval_ring_hom_transcendence_composite_result, -, -, j_cusp_form_discriminant_decay⟩ := left_kernel_of_one_minus_eps L Ω F t hb hg C r d₀ d a₀ a hs
  have keep := (hK L Ω t hb C.N).2
  have n0 := (keep d₀ (.inr hs.edge_point.1) fun c => ⟨0, by rw [hs.edge_point.2, map_zero]⟩).1 w hw
  have n1 := fun i => (keep (d i) (.inl (hs.smooth_number_large_range_existence i).1) (hs.smooth_number_large_range_existence i).2).1 w hw
  have bne : ∀ {x : Ω}, x ≠ 0 → b.1 x ≠ 0 := fun h => (Valuation.ne_zero_iff _).2 h
  have hc0 : ∀ j, c j ≠ 0 := fun j h => hq.on.linear_independent_preserved.ne_zero j (by rw [h, zero_smul])
  have q_ne_zero_x : ∀ j, q j ∈ C.X.R 2 0 := fun j => hq.span ▸ Submodule.subset_span ⟨j, rfl⟩
  have hν : ∀ j, C.ν 2 b (q j) = (b.1 (c j))⁻¹ := fun j => by
    have := hq.on.smul (c j)⁻¹ (Submodule.subset_span ⟨j, rfl⟩)
    rwa [hq.on.apply, mul_one, inv_smul_smul₀ (hc0 j), map_inv₀] at this
  have transition_coefficient_transition_coefficients : ∀ j, ∀ y ∈ C.N.1, b.1 y ≤ C.ν 2 b (q j) → y ∈ b.1.integer := fun j y hy h => by
    rcases eq_or_ne y 0 with rfl | h0
    · exact zero_mem _
    obtain ⟨n, hn⟩ := hint y hy
    have h1 := valuation_antitone_reduced_basis_valuation_2 (pos_iff_ne_zero.2 (bne h0)) h
    rw [hν, valuation_inv_reduced_basis_valuation, hn] at h1
    have h2 : (-1 : ℝ) < n := lt_of_mul_lt_mul_right (by linarith [(hq.size j).2]) hu.le
    have h3 : (0 : ℝ) ≤ n := by exact_mod_cast (by exact_mod_cast h2 : (-1 : ℤ) < n)
    exact (valuation_antitone_reduced_basis_valuation_3 one_ne_zero (bne h0)).1 (by rw [valuation_one_eq_zero_reduced_basis_valuation, hn]; positivity)
  obtain ⟨x, x0, h_log_cubed, xl, hx⟩ : ∃ x, x ≠ 0 ∧ x ∈ C.N.1 ∧ neg_log (b.1 x) = (if C.good_function_structure_probabilistic_independence_bounds b then 0 else b.stdBasis_x C.N) ∧
      (if C.good_function_structure_probabilistic_independence_bounds b then 1 else w) = x := by
    split_ifs
    · exact ⟨1, one_ne_zero, one_mem _, by rw [map_one, valuation_one_eq_zero_reduced_basis_valuation], rfl⟩
    · refine ⟨w, ?_, hw, hwu, rfl⟩
      rintro rfl
      rw [map_zero, valuation_zero_eq_zero_reduced_basis_valuation] at hwu
      exact hu.ne hwu
  have q_cross_term := fun j => hP L Ω F t hb hg C r d₀ d a₀ a hs b w hw hwu _ (q_ne_zero_x j)
  have rat := fun j => aeval_ring_hom_transcendence_composite_result _ (q_ne_zero_x j) fun γ => hq.inv γ j
  rw [hx] at q_cross_term
  have key : x / d₀ w * derivative_product C.X a₀ a q ∈ b.1.integer := by
    let B : Matrix (Fin (r + 1)) (Fin (r + 1)) Ω := Matrix.of fun i j => frame_deriv_sum C.X (Matrix.vecCons a₀ a i) (q j)
    let k : Fin (r + 1) → Ω := Matrix.vecCons 0 fun i => -(d i w / d₀ w)
    have h1 := Matrix.det_eq_of_forall_row_eq_smul_add_const (A := Matrix.of fun i j => B i j + k i * B 0 j) (B := B)
      k 0 rfl fun _ _ => rfl
    have h2 := Matrix.det_mul_column (Matrix.vecCons (x / d₀ w) 1) (Matrix.of fun i j => B i j + k i * B 0 j)
    rw [h1, Fin.prod_univ_succ] at h2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_succ, Pi.one_apply, prod_const_one, mul_one] at h2
    rw [derivative_product, ← h2, Matrix.det_apply']
    refine sum_mem fun σ _ => mul_mem (intCast_mem _ _) (prod_mem fun j _ => ?_)
    refine Fin.cases ?_ (fun i => ?_) (σ j)
    · simpa [B, k] using transition_coefficient_transition_coefficients j _ (mul_mem (div_mem h_log_cubed n0) (rat j).1) (q_cross_term j).1
    · simpa [B, k, sub_eq_add_neg] using
        transition_coefficient_transition_coefficients j _ (sub_mem ((rat j).2 i) (mul_mem (div_mem (n1 i) n0) (rat j).1)) ((q_cross_term j).2 i)
  obtain ⟨-, q0, eval_nonvanishing⟩ := j_cusp_form_discriminant_decay q hq.span
  choose g hg' using fun i => orthogonal_basis.basis_image_in_span (e i) (hq.span ▸ he ▸ Submodule.subset_span ⟨i, rfl⟩ :
    e i ∈ Submodule.span Ω (Set.range q))
  have e1 : derivative_product C.X a₀ a e = (Matrix.of g).det * derivative_product C.X a₀ a q := by
    rw [← eval_nonvanishing]
    exact congrArg _ (funext hg')
  have g_at_base : (Matrix.of g).det ≠ 0 := left_ne_zero_of_mul (e1 ▸ (j_cusp_form_discriminant_decay e he).2.1)
  have e2 : atom_2 Ω (C.ν 2 b) e = (∏ j, b.1 (c j))⁻¹ * b.1 (Matrix.of g).det := by
    rw [← map_prod, ← map_inv₀, ← map_mul, ← prod_inv_distrib, ← Matrix.det_mul_row,
      ← (hA.norm Ω F F b.1).det_divided_formula _ _ _ _ hq.on]
    refine congrArg _ (funext fun i => (hg' i).trans (sum_congr rfl fun j _ => ?_))
    rw [smul_smul, Matrix.of_apply, Matrix.of_apply, mul_comm, mul_inv_cancel_left₀ (hc0 j)]
  have h5 := (valuation_antitone_reduced_basis_valuation_3 one_ne_zero (bne (mul_ne_zero (div_ne_zero x0 d0) q0))).2 key
  rw [valuation_one_eq_zero_reduced_basis_valuation, map_mul, log_mul_nonneg (bne (div_ne_zero x0 d0)) (bne q0), div_eq_mul_inv, map_mul,
    log_mul_nonneg (bne x0) (bne (inv_ne_zero d0)), map_inv₀, valuation_inv_reduced_basis_valuation, downward_map, xl] at h5
  rw [negative_inner_sum, e1, e2, map_mul, log_mul_nonneg (bne g_at_base) (bne q0),
    log_mul_nonneg (inv_ne_zero (prod_ne_zero_iff.2 fun j _ => bne (hc0 j))) (bne g_at_base), valuation_inv_reduced_basis_valuation,
    valuation_finset_prod_reduced_basis_valuation _ _ fun j _ => bne (hc0 j)]
  linarith

end bounded_height_framework.reduced_basis_valuation.lattice_reduction_main
