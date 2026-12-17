module
public import Proofs.bounded_linear_iteration
public import Proofs.trivial_size_measure
public import Proofs.tree_matrix_places

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module diophantine_approximation_height_bounds Polynomial IntermediateField valuation_derivation_degree.V char_p_frobenius_coefficients
open bounded_height_framework.V.algebraic_independence_bounding
open scoped Polynomial.Bivariate

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

variable {G : ℕ → ℕ} {hT : combined_properties_bundle_structure} {s : graph_data_with_weight_condition} {d b : ℕ} {Ω : Type} {V : reduced_family_structure hT s d Ω}
  {pivot : Fin (fiber_dim_formula s.σ.g 4)} {A : ℕ} {c δ : ℝ} {Λ : Set (configuration_data s)} {o : Ω}
  {h : auxiliary_data_structure_linear_recurrence_and_polynomial_bounds V pivot A c δ o} {D : cell_solution_data s Λ (V.X o).F}

private theorem matrix_inverse_via_adjugate {α K : Type*} [Fintype α] [DecidableEq α] [Field K] {N B : Matrix α α K}
    (hN : N * B = 1) : N = B.det⁻¹ • B.adjugate := by
  rw [← Matrix.inv_eq_left_inv hN, Matrix.inv_def, Ring.inverse_eq_inv']

private theorem configuration_data.size_bound_iterated_growth_linear_recurrence_and_polynomial_bounds_4 {R : Type} [CommRing R] (ν : subadditive_monotone_functional R) (hG : good_function_structure_probabilistic_independence_bounds G) (t : configuration_data s)
    {inverse_tendsto_to_one : fiber_index_type s.σ.g → R} {computable_inv_computable_function_closure_2 : R} (ht : ∀ i, ν.size (inverse_tendsto_to_one i) ≤ b) (hq : ν.size computable_inv_computable_function_closure_2 ≤ b) (hA : A ≤ b)
    (c : extended_fiber_index s.σ.g) : ν.size (t.loc_scale A inverse_tendsto_to_one computable_inv_computable_function_closure_2 c) ≤ G^[1] b := by
  rcases c with i | _ | _
  · exact ν.size_ite_le_iterated_bound hG (ν.size_ite_le_iterated_bound hG (hG.up (i := 0) (ht i) (Nat.zero_le 1)) (ν.two_pow_q_le_C hG (i := 0) hq hA)) (ν.lam_ge_1 hG)
  · exact ν.size_ite_le_iterated_bound hG (ν.lam_ge_1 hG) (ν.size_zero_le_iterated_bound hG)
  · exact ν.lam_ge_1 hG

theorem auxiliary_data_structure_linear_recurrence_and_polynomial_bounds.divisor_data_condition.support_size_decreases (hG : good_function_structure_probabilistic_independence_bounds G) (hs : s.model_bounded b) (hd : d ≤ b) (hV : V.model_bounded b) (hA : A ≤ b)
    (hc : c ≤ b) (hD : h.divisor_data_condition D) (hΛ : h.pair_from_finset = Λ) :
    D.classes.model_bounded (trivial_size_measure _) (iterated_99_composition^[7] G b) ∧
      (∀ f, ∀ z ∈ D.curry_at_pair (configuration_data.degree_threshold_bound Λ A pivot) f,
        (make_size_from_height_scaled (V.X o).F (V.J o)).size z ≤ iterated_99_composition^[7] G b) ∧
      ∀ f, (make_size_from_height_scaled (V.X o).F (V.J o)).size (D.summand_weight (configuration_data.degree_threshold_bound Λ A pivot) f) ≤ iterated_99_composition^[7] G b := by
  classical
  set ν := make_size_from_height_scaled (V.X o).F (V.J o)
  have hinv : ∀ x : (V.X o).F, ν.size x⁻¹ = ν.size x := fun x => size_inv_eq_size x
  have h_extra_13 : c * V.J o ≤ b * max 1 (V.J o) := by
    have left_kernel_of_one_minus_eps : 1 ≤ V.J o := (V.X o).size_L_at_least_one.trans (V.size_le o)
    rw [max_eq_right left_kernel_of_one_minus_eps]
    exact mul_le_mul_of_nonneg_right hc (by linarith)
  have hq : ν.size (h.q : (V.X o).F) ≤ b := size_nat_le_of_log_bound (h.log_denominator_bound.trans h_extra_13)
  have hU : ν.size (h.U : (V.X o).F) ≤ b := size_nat_le_of_log_bound (h.log_numerator_bound_linear_recurrence_and_polynomial_bounds.trans h_extra_13)
  have h_q_inv_le_j : ν.size (h.q : (V.X o).F)⁻¹ ≤ b := (hinv _).trans_le hq
  have eval2_homogeneous_scaling_compatible_embedding_lifting : ∀ l c, ν.size (h.loc_scale l c) ≤ G^[1] b := fun l =>
    l.size_bound_iterated_growth_linear_recurrence_and_polynomial_bounds_4 ν hG (fun i => (hinv _).trans_le (size_from_height_scaled_le_iff.mpr ((h.h_height_bound_30 i).trans h_extra_13))) h_q_inv_le_j hA
  have hε : ∀ f, (configuration_data.degree_threshold_bound Λ A pivot).ε f ≤ G^[1] b := fun f =>
    ((configuration_data.degree_threshold_bound Λ A pivot).epsilon_upper_bound_one_over_hundred f).trans hG.lam_ge_1
  have hH : good_function_structure_probabilistic_independence_bounds (iterated_99_composition^[6] G) := hG.iterate_f_omega_is_fast_growing 6
  have up : ∀ {x n l : ℕ}, n ≤ 10 ^ 9 → x ≤ G^[n] b → 1 ≤ l → x ≤ iterated_99_composition^[l] G b := fun hn hx hl =>
    hG.iterate_bound_monotone_fast_growing_iterate_bounds_3 (k := 1) (by rw [Function.iterate_one]; exact hG.bounded_iterate_implies_one_step hn hx) hl
  have wronskian_valuation_bounds_2 : G^[1] b ≤ (iterated_99_composition^[6] G)^[1] b := by
    rw [Function.iterate_one (f := iterated_99_composition^[6] G)]
    exact up (n := 1) (by norm_num) le_rfl (by norm_num)
  have low : ∀ {x n : ℕ}, n ≤ 10 ^ 9 → x ≤ G^[n] b → x ≤ iterated_99_composition^[7] G b := fun hn hx => up hn hx (by norm_num)
  have top : ∀ {x n : ℕ}, n ≤ 10 ^ 9 → x ≤ (iterated_99_composition^[6] G)^[n] b → x ≤ iterated_99_composition^[7] G b := fun hn hx =>
    hG.bounded_composite_iterate_bound hn hx
  have h_log_height_3 : ∀ f η, (D.classes.table f η).model_bounded ν ((iterated_99_composition^[6] G)^[2] b) := fun f η => by
    have hb : b ≤ (iterated_99_composition^[6] G)^[1] b := hH.le_iterate_self 1 b
    have := reduced_family_structure.model_bounded.pivot_count_bound hG (hs.mono hb) (hd.trans hb) (hV.mono hb) o η
      (fun c => (eval2_homogeneous_scaling_compatible_embedding_lifting f.1 c).trans wronskian_valuation_bounds_2) (hD.table f η)
    exact ⟨fun c => hG.iterate_composition_bound_fast_growing_iterate_bounds_3 le_rfl (this.eqn c), fun γ => hG.iterate_composition_bound_fast_growing_iterate_bounds_3 le_rfl (this.trace γ)⟩
  refine ⟨⟨fun _ _ => trivial_size_le_n _, fun f η => (h_log_height_3 f η).intermediate_bound.mono (top (n := 2) (by norm_num) le_rfl)⟩,
    fun f z hz => ?_, fun f => ?_⟩
  · simp only [cell_solution_data.curry_at_pair, table_data.curry_at_pair, hilbert_iancu_auxiliary_data.bad_prime_set, bivariate_coeff_range, coeff_range, Set.mem_union,
      Set.mem_insert_iff, Set.mem_iUnion, Set.mem_range] at hz
    rcases hz with ((rfl | ⟨η, -, (⟨c', nat_log_eval, rfl⟩ | ⟨γ, k, rfl⟩)⟩) | ⟨a, rfl⟩) | ⟨j, rfl⟩
    · rw [hD.computable_inv_computable_function_closure_2]
      exact low (n := 2) (by norm_num) (ν.two_pow_q_le_C hG (hG.up (i := 0) h_q_inv_le_j (Nat.zero_le 1)) (hε f))
    · exact top (n := 4) (by norm_num) (ν.coeff_bound_via_house hH (ν.poly_height_instance.coeff_bound_via_house hH ((h_log_height_3 f η).eqn c') _) _)
    · exact top (n := 3) (by norm_num) (ν.coeff_bound_via_house hH ((h_log_height_3 f η).trace γ) _)
    · rw [hD.θ]
      have ht : ν.size (h.t ⟨valuation_subring_structure.step_5a17_reduction s.σ.g s.σ.two_le, a⟩) ≤ b :=
        size_from_height_scaled_le_iff.mpr ((h.h_height_bound_30 _).trans h_extra_13)
      exact low (n := 4) (by norm_num) (ν.size_ite_le_iterated_bound hG (ν.dual_scalar_mul_le hG (hG.up (i := 0) ht (by norm_num))
        (ν.two_pow_q_le_C hG (hG.up (i := 0) h_q_inv_le_j (by norm_num)) (hG.iterate_bound_1000 (i := 0) (by norm_num)))) (ν.lam_ge_1 hG))
    · obtain ⟨N, hN⟩ : ∃ N, N * (V.C o).matrix_from_tree (V.f o) f.1 (h.loc_scale f.1) = 1 := by
        rcases (hΛ.symm ▸ f.2 : f.1 ∈ h.pair_from_finset) with ⟨l, hl⟩ | ⟨v, boolean_component_weight⟩
        · obtain ⟨N, hN, -⟩ := (h.finite_place_cond l).inverse
          exact ⟨N, by rw [← hl]; exact hN⟩
        · obtain ⟨N, hN, -⟩ := (h.infinite_place_cond v).inverse
          exact ⟨N, by rw [← boolean_component_weight]; exact hN⟩
      rw [hD.M f N hN j, matrix_inverse_via_adjugate hN, Matrix.smul_apply, smul_eq_mul]
      have hB : ∀ l a, ν.size ((V.C o).matrix_from_tree (V.f o) f.1 (h.loc_scale f.1) l a) ≤ (iterated_99_composition^[6] G)^[7] b := by
        intro l a
        rw [global_covering_structure.matrix_from_tree, Matrix.of_apply, ← (hD.table f (f.1.line l)).trace]
        exact hH.up (ν.coeff_bound_via_house hH ((h_log_height_3 f _).trace _) _) (by norm_num)
      have hcard : Nat.card (Fin (fiber_dim_formula s.σ.g 4)) ≤ (iterated_99_composition^[6] G)^[7] b :=
        hH.fin_card_le_iterated_growth (fiber_dim_formula_iterate_upper_bound hH (hH.weight_dominate 3 hs.model.genus_2) (hH.iterate_bound_1000 (i := 1) (by norm_num)))
      have h_witness_33 := ν.dual_scalar_mul_le hH (by rw [hinv]; exact ν.size_matrix_det_le_iterated_bound hH hcard hB) (ν.size_adjugate_entry_le_iterated_bound hH hcard hB pivot j)
      have he : f.1.sym2_nat_abs_sq ≤ 1 := (configuration_data.degree_threshold_bound Λ A pivot).epsilon_upper_bound_one_over_hundred f
      have neg_log_finite_place := ν.dual_scalar_mul_le hH (hH.weight_dominate 12 hU)
        (ν.two_pow_q_le_C hH (hH.weight_dominate 11 hq) (hH.iterate_bound_1000 (x := 8 * f.1.sym2_nat_abs_sq) (i := 9) (by omega)))
      exact top (n := 15) (by norm_num) (ν.dual_scalar_mul_le hH (ν.dual_scalar_mul_le hH neg_log_finite_place (hH.up ((eval2_homogeneous_scaling_compatible_embedding_lifting _ _).trans wronskian_valuation_bounds_2) (by norm_num)))
        (hH.up h_witness_33 (by norm_num)))
  · rw [cell_solution_data.summand_weight, hD.h_coefficient_2, hD.computable_inv_computable_function_closure_2]
    exact low (n := 3) (by norm_num) (ν.dual_scalar_mul_le hG (hG.up (i := 0) ((hinv _).trans_le hU) (by norm_num))
      (ν.two_pow_q_le_C hG (hG.up (i := 0) h_q_inv_le_j (Nat.zero_le 1)) (hε f)))

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
