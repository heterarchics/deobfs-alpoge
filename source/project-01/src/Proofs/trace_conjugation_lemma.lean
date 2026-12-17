import Proofs.integer_matrix_bounds
import Proofs.int_matrix_to_real
set_option autoImplicit false
noncomputable section
namespace theta_abelian_variety_heights.P.lattice_symplectic_injectivity
open Matrix complex_torus_lattice complex_torus_lattice.P.full_hypotheses
open matrix_quadratic_form_bounds (valuation_ring_structure real_matrix fin_g_coproduct symm_implies cast_to_complex)
open Fintype (card)

theorem trace_invariance_under_conjugation_lattice_symplectic_injectivity {ι : Type} [Fintype ι] {g g' b E F : Matrix ι ι ℤ} (h : g * F * gᵀ = F) (h' : g'ᵀ * E * g' = E) :
    (F * ((g' * b * g)ᵀ * E * (g' * b * g))).trace = (F * (bᵀ * E * b)).trace := by
  have : F * ((g' * b * g)ᵀ * E * (g' * b * g)) = F * gᵀ * (bᵀ * (g'ᵀ * E * g') * b) * g := by
    simp only [transpose_mul, Matrix.mul_assoc]
  rw [this, h', trace_mul_cycle, ← Matrix.mul_assoc g, h]

theorem conj {A : Type} [Monoid A] {g g' b j j' : A} (e1 : g * j = j' * g) (e2 : g' * j' = j * g') (c : b * j' = j' * b) :
    g' * b * g * j = j * (g' * b * g) := by
  rw [mul_assoc, e1, ← mul_assoc, mul_assoc g', c, ← mul_assoc, e2]
  simp only [mul_assoc]

theorem gen (numeral_result : order_bound_under_map) (G_is_well_defined : dual_lattice_covering_bound) (proj_comp_distrib : invariant_diagonal_intersection) (uniform_approximation_bound_from_weight : approximation_bound_from_weight) (adj : list_extension_degree_bound) (num : ackermann_growth_bounds_3) {h R : ℕ} {k : matrix_quadratic_form_bounds.matrix_bound_from_data.field_structure_def} {W : valuation_ring_structure h}
    (sc : Sc h R) (fd : FiniteDimensional ℚ k) (fiber_over_set : Over k W) (a : real_matrix h ℤ) (ha : integer_matrix_cocycle ℝ a * -cast_to_complex W = -cast_to_complex W * integer_matrix_cocycle ℝ a) :
    a ∈ AddSubgroup.closure {b : real_matrix h ℤ | integer_matrix_cocycle ℝ b * -cast_to_complex W = -cast_to_complex W * integer_matrix_cocycle ℝ b ∧
      (J (Fin h) ℤ * (bᵀ * -J (Fin h) ℤ * b)).trace ≤ power_sum_product_bound 99 R (Module.finrank ℚ k)} := by
  obtain ⟨γ, 𝔥, red, adm, sum_is_type_fn⟩ := numeral_result h R k W sc fd fiber_over_set
  obtain ⟨sigma_tendsto_at_top, sc⟩ := sc
  obtain ⟨-, rR, hR⟩ := sc h le_rfl
  have core : Core (matrix_quadratic_form_bounds.H_det_one γ.1 W) _ := ⟨red, G_is_well_defined h R _ _ 𝔥 sigma_tendsto_at_top hR adm sum_is_type_fn⟩
  obtain ⟨hact, homogeneous_submodule_as_span, -, hα⟩ := matrix_quadratic_form_bounds.helper_lemma h
  have h1 : (γ⁻¹).1 * γ.1 = 1 := congrArg Subtype.val (inv_mul_cancel γ)
  have hgi : integer_matrix_cocycle ℝ (γ⁻¹).1 * integer_matrix_cocycle ℝ γ.1 = 1 := by rw [← int_matrix_cast_mul, h1, P.integer_to_real_matrix_mapping.matrix_to_real_identity]
  have hcx : cast_to_complex (matrix_quadratic_form_bounds.H_det_one γ.1 W) = integer_matrix_cocycle ℝ γ.1 * cast_to_complex W * integer_matrix_cocycle ℝ (γ⁻¹).1 := by
    have := ((hα _ (homogeneous_submodule_as_span γ).1).2 W fiber_over_set.1).2.1
    rw [← hact] at this
    rw [this, P.integer_to_real_matrix_mapping.toR_map_int_cast, Matrix.inv_eq_left_inv hgi]
  clear red adm sum_is_type_fn hact homogeneous_submodule_as_span hα
  generalize matrix_quadratic_form_bounds.H_det_one γ.1 W = τ at core hcx
  generalize Module.finrank ℚ k = d at core ⊢
  have e1 : integer_matrix_cocycle ℝ γ.1 * -cast_to_complex W = -cast_to_complex τ * integer_matrix_cocycle ℝ γ.1 := by
    rw [hcx, Matrix.neg_mul, Matrix.mul_assoc, hgi, Matrix.mul_one, Matrix.mul_neg]
  have e2 : integer_matrix_cocycle ℝ (γ⁻¹).1 * -cast_to_complex τ = -cast_to_complex W * integer_matrix_cocycle ℝ (γ⁻¹).1 := by
    rw [hcx, Matrix.mul_neg, Matrix.mul_assoc, ← Matrix.mul_assoc, hgi, Matrix.one_mul, Matrix.neg_mul]
  have m := core.1.1
  have c2 : card (fin_g_coproduct h) = h + h := by simp
  have o : integer_matrix_cocycle ℝ (1 : real_matrix h ℤ) * -cast_to_complex τ = -cast_to_complex τ * integer_matrix_cocycle ℝ (1 : real_matrix h ℤ) := by rw [P.integer_to_real_matrix_mapping.matrix_to_real_identity, Matrix.one_mul, Matrix.mul_one]
  obtain ⟨N, hN, pr, -⟩ := (proj_comp_distrib (fin_g_coproduct h) h R _ τ (-cast_to_complex τ) sigma_tendsto_at_top hR ⟨1, 1, Matrix.mul_one 1, o, o⟩ m).2 core
  have poly_f : (0 : ℝ) < matrix_quadratic_form_bounds.N.subgroup_map h := Nat.cast_pos.2 (matrix_quadratic_form_bounds.N.positivity_siegel_theta_bound_2 h)
  obtain ⟨c', pi_form_sum, c0, main_theorem_chain_3_main_implication_chains⟩ := matrix_quadratic_form_bounds.transform_inverse_bound_unconditional h (1 / matrix_quadratic_form_bounds.N.subgroup_map h) (one_div_pos.2 poly_f) R sigma_tendsto_at_top (by omega)
    (by rw [one_div, inv_inv]; exact Nat.cast_le.2 rR)
  have hypotheses_implication_chain := (main_theorem_chain_3_main_implication_chains τ core.1).1
  rw [← tau_matrix_decomposition m] at hypotheses_implication_chain
  have sum_is_type_fn := uniform_approximation_bound_from_weight (fin_g_coproduct h) (approximation_growth_bounds.E 2 R) N c' _ _ _ (sigma_tendsto_at_top.E 2) (approximation_growth_bounds.T_lower_bound_via_x 2 (by omega)) c0 pi_form_sum hypotheses_implication_chain
    (adj Unit (fin_g_coproduct h) (.orthogonal_rep_trivial (-cast_to_complex τ)) 1 _ ⊥ (cont_diff_at_fderiv_phi_symm m)).1 pr
  have residual_vector : power_sum_product_bound 12 (approximation_growth_bounds.E 2 R) N ≤ power_sum_product_bound 19 R d := by
    rw [power_sum_product_bound, approximation_growth_bounds.E_add_cancel]
    exact num.1 14 18 19 R N d sigma_tendsto_at_top (by omega) (by omega) (hN.trans (num.1 4 17 18 R _ d sigma_tendsto_at_top (by omega) (by omega)
      (num.1 9 16 17 R _ d sigma_tendsto_at_top (by omega) (by omega) le_rfl)))
  have parameter_y_at_least_one := k_le_two_r_pow_k 19 R d
  have h_zero_set_cover : power_sum_product_bound 19 R d ^ 7 ≤ power_sum_product_bound 99 R d := ((num.2.1 0 R _ sigma_tendsto_at_top).2.2 7 (le_trans (by norm_num) sigma_tendsto_at_top)).2.1.trans
    (num.1 1 19 99 R _ d sigma_tendsto_at_top (by omega) (by omega) le_rfl)
  generalize power_sum_product_bound 19 R d = Y at residual_vector parameter_y_at_least_one h_zero_set_cover
  generalize power_sum_product_bound 99 R d = Z at h_zero_set_cover ⊢
  generalize power_sum_product_bound 12 (approximation_growth_bounds.E 2 R) N = X at residual_vector sum_is_type_fn
  have eigenvalue_condition_pullback : 1 ≤ Y := le_trans (by norm_num) (le_trans sigma_tendsto_at_top parameter_y_at_least_one)
  have discriminant_coeff : card (fin_g_coproduct h) ≤ Y := by omega
  have upper_half_digit := sum_is_type_fn ((P.integer_to_real_matrix_mapping.lattice_equiv_commutes_with_real_matrix (.orthogonal_rep_trivial (-cast_to_complex τ)) (γ.1 * a * (γ⁻¹).1)).2 (by rw [int_matrix_cast_mul, int_matrix_cast_mul]; exact conj e2 e1 ha))
  have a_prime_decomposition : a = (γ⁻¹).1 * (γ.1 * a * (γ⁻¹).1) * γ.1 := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, h1, Matrix.mul_one, ← Matrix.mul_assoc, h1, Matrix.one_mul]
  rw [a_prime_decomposition]
  clear a_prime_decomposition
  generalize γ.1 * a * (γ⁻¹).1 = x at upper_half_digit
  induction upper_half_digit using AddSubgroup.closure_induction with
  | mem b hb =>
    refine AddSubgroup.subset_closure ⟨by rw [int_matrix_cast_mul, int_matrix_cast_mul]; exact conj e1 e2 hb.1.1, ?_⟩
    rw [trace_invariance_under_conjugation_lattice_symplectic_injectivity (SymplecticGroup.mem_iff.1 γ.2) (by
      rw [Matrix.mul_neg, Matrix.neg_mul, SymplecticGroup.mem_iff'.1 (γ⁻¹).2])]
    have box_power : ∀ i l, |b i l| ≤ Y := fun i l => (hb.2 i l).trans (Nat.cast_le.2 residual_vector)
    have box_scalar_multiple := triple_matrix_product_entry_bound (p := bᵀ) (fun i l => box_power l i) (fun i l => (neg_j_entry_bound_by_one i l).trans (Nat.one_le_cast.2 eigenvalue_condition_pullback)) box_power discriminant_coeff
    have card_le_two_pow_threshold := product_of_powers_of_two_bound (p := J (Fin h) ℤ) (A := 1) (fun i l => by simpa using neg_j_entry_bound_by_one i l) box_scalar_multiple discriminant_coeff
    refine (Finset.sum_le_card_nsmul _ _ _ fun i _ => (le_abs_self _).trans (card_le_two_pow_threshold i i)).trans ?_
    have : card (fin_g_coproduct h) * (Y * (1 * Y ^ 5)) ≤ Z := (Nat.mul_le_mul_right _ discriminant_coeff).trans ((show _ = Y ^ 7 by ring).trans_le h_zero_set_cover)
    rw [nsmul_eq_mul, Finset.card_univ]
    exact_mod_cast this
  | zero => rw [Matrix.mul_zero, Matrix.zero_mul]; exact zero_mem _
  | add x y _ _ hx hy => rw [Matrix.mul_add, Matrix.add_mul]; exact add_mem hx hy
  | neg x _ hx => rw [Matrix.mul_neg, Matrix.neg_mul]; exact neg_mem hx

end theta_abelian_variety_heights.P.lattice_symplectic_injectivity
