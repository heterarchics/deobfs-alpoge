module
public import Proofs.weighted_ideal_membership

public section

noncomputable section
namespace bounded_height_framework.height_bound_framework.polynomial_data_structure
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework.height_bound_monomial_system bounded_height_framework.height_bound_framework

namespace conditional_polynomial_degree_bounds

section subalgebra_extension_existence
variable {K : Type} [Field K] {d r : ℕ}

def conditional_polynomial_piece (root_of_power_in_ring_of_integers : ℕ) (E : ℕ → ℕ) (h : Fin d → MvPolynomial (Fin 2) K) (δ : Fin d → ℕ) (j : ℕ) (i : Fin d) :
    MvPolynomial (move_type r × Fin d) K :=
  if j ≤ (i : ℕ) then monomial_times_evaluated_poly K d r root_of_power_in_ring_of_integers h i else quadratic_over_linear_bound K d r root_of_power_in_ring_of_integers (E ((i : ℕ) + 1)) δ i

theorem product_of_polynomial_pieces (root_of_power_in_ring_of_integers : ℕ) (E : ℕ → ℕ) (h : Fin d → MvPolynomial (Fin 2) K) (δ : Fin d → ℕ) (j : ℕ) :
    factored_polynomial K d r root_of_power_in_ring_of_integers E h δ j = ∏ i, conditional_polynomial_piece (r := r) root_of_power_in_ring_of_integers E h δ j i := by
  unfold factored_polynomial conditional_polynomial_piece
  rw [Finset.prod_ite]
  congr 2
  ext i
  simp [not_le]

theorem recursive_polynomial_degree_bound_conditional_polynomial_degree_bounds (root_of_power_in_ring_of_integers : ℕ) (E : ℕ → ℕ) (h : Fin d → MvPolynomial (Fin 2) K) (δ : Fin d → ℕ) {j : ℕ}
    (hj : j < d) :
    factored_polynomial K d r root_of_power_in_ring_of_integers E h δ j = monomial_times_evaluated_poly K d r root_of_power_in_ring_of_integers h ⟨j, hj⟩ *
        ∏ i ∈ Finset.univ.erase ⟨j, hj⟩, conditional_polynomial_piece (r := r) root_of_power_in_ring_of_integers E h δ j i ∧
      factored_polynomial K d r root_of_power_in_ring_of_integers E h δ (j + 1) = quadratic_over_linear_bound K d r root_of_power_in_ring_of_integers (E (j + 1)) δ ⟨j, hj⟩ *
        ∏ i ∈ Finset.univ.erase ⟨j, hj⟩, conditional_polynomial_piece (r := r) root_of_power_in_ring_of_integers E h δ j i := by
  refine ⟨?_, ?_⟩ <;> rw [product_of_polynomial_pieces, ← Finset.mul_prod_erase _ _ (Finset.mem_univ (⟨j, hj⟩ : Fin d))]
  · simp [conditional_polynomial_piece]
  · congr 1
    · simp [conditional_polynomial_piece]
    · refine Finset.prod_congr rfl fun i hmem => ?_
      have kernel_nonzero : (i : ℕ) ≠ j := fun e => (Finset.mem_erase.1 hmem).1 (Fin.ext e)
      simp only [conditional_polynomial_piece]
      by_cases h1 : j ≤ (i : ℕ)
      · simp [h1, show j + 1 ≤ (i : ℕ) by omega]
      · simp [h1, show ¬j + 1 ≤ (i : ℕ) by omega]

theorem total_degree_mul_le_add_degree_bound_frobenius_twist {σ : Type} {x y : MvPolynomial σ K} {m n : ℕ} (hx : x.totalDegree ≤ m)
    (hy : y.totalDegree ≤ n) : (x * y).totalDegree ≤ m + n :=
  (totalDegree_mul x y).trans (add_le_add hx hy)

theorem constant_polynomial_degree_zero_conditional_polynomial_degree_bounds {σ : Type} (c : K) (n : ℕ) : (C c ^ n : MvPolynomial σ K).totalDegree ≤ 0 := by
  rw [← map_pow, totalDegree_C]

theorem homogeneous_component_degree_bound_conditional_polynomial_degree_bounds (h : Fin d → MvPolynomial (Fin 2) K) (δ : Fin d → ℕ) (i : Fin d)
    (hh : (h i).IsHomogeneous (δ i)) : (evaluate_two_var_poly K d r h i).totalDegree ≤ δ i := by
  have e : evaluate_two_var_poly K d r h i = rename ![(move_type.index_zero_index_type_constructors_3, i), (move_type.index_one_index_type_constructors_3, i)] (h i) := by
    unfold evaluate_two_var_poly
    congr 1
    exact algHom_ext fun k => by fin_cases k <;> simp
  rw [e]
  refine (totalDegree_rename_le _ _).trans ?_
  by_cases h0 : h i = 0
  · simp [h0]
  · exact (hh.totalDegree h0).le

theorem variable_product_degree_bound (s : Finset (Fin d)) :
    (∏ i ∈ s, (X (move_type.index_zero_index_type_constructors_3, i) : MvPolynomial (move_type r × Fin d) K)).totalDegree ≤ d := by
  refine (totalDegree_finsetProd _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ 1 fun i _ => ?_).trans ?_
  · rw [totalDegree_X]
  · simpa using Finset.card_le_univ s

theorem derived_polynomial_degree_bound (root_of_power_in_ring_of_integers : ℕ) (h : Fin d → MvPolynomial (Fin 2) K) (δ : Fin d → ℕ) (i : Fin d)
    (hh : (h i).IsHomogeneous (δ i)) : (monomial_times_evaluated_poly K d r root_of_power_in_ring_of_integers h i).totalDegree ≤ root_of_power_in_ring_of_integers + δ i :=
  total_degree_mul_le_add_degree_bound_frobenius_twist (totalDegree_X_pow _ _).le (homogeneous_component_degree_bound_conditional_polynomial_degree_bounds h δ i hh)

theorem auxiliary_polynomial_degree_bound_conditional_polynomial_degree_bounds (root_of_power_in_ring_of_integers e : ℕ) (δ : Fin d → ℕ) (i : Fin d) :
    (quadratic_over_linear_bound K d r root_of_power_in_ring_of_integers e δ i).totalDegree ≤ root_of_power_in_ring_of_integers + δ i + e * d :=
  total_degree_mul_le_add_degree_bound_frobenius_twist (totalDegree_X_pow _ _).le
    ((totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (variable_product_degree_bound _)))

end subalgebra_extension_existence

theorem eval_bounded_by_degree {ι : Type} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime] {dep : ι → ℕ}
    (h0 : ∀ l, 1 ≤ dep l) {K : Type} [Field K] (f : MvPolynomial ι K) {n : ℕ} (hf : f.totalDegree ≤ n) :
    map_stab p dep K f ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 (n : ℝ) := by
  rw [f.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  refine mem_closed_sublevel_iff.2 fun b hb => ?_
  rw [mem_valuation_set_iff_val_eq.1 (algebra_map_homogeneous_degree_bound (p := p) h0 (isHomogeneous_monomial _ rfl)) b hb]
  exact Nat.cast_le.2 ((le_totalDegree ha).trans hf)

theorem quantity_identities (q s l m κ d r : ℕ) (hd : 1 ≤ d) (hq : 1 ≤ q) (hr : 2 ≤ r) {j : ℕ} (hj : j < d) :
    bound_q_s_l_m q s l m ≤ bound_with_kappa q s l m κ ∧ κ + 1 ≤ bound_with_kappa q s l m κ ∧
      bound_with_kappa q s l m κ ≤ power_sum_coefficient_sequence d q s l m κ (j + 1) ∧
      (∀ i < j, power_sum_coefficient_sequence d q s l m κ (i + 1) ≤ power_sum_coefficient_sequence d q s l m κ (j + 1)) ∧
      8 * d * power_sum_coefficient_sequence d q s l m κ (j + 1) ≤ power_sum_coefficient_sequence d q s l m κ (d + 1) ∧
      50 * d * power_sum_coefficient_sequence d q s l m κ (d + 1) ≤ global_bound_constant d q r s l m κ / 2 := by
  have z_sub_x_ne_zero : 1 ≤ 8 * d := by omega
  refine ⟨by unfold bound_with_kappa; omega, by unfold bound_with_kappa; omega, ?_, fun i hi => ?_, ?_, ?_⟩
  · simp only [power_sum_coefficient_sequence]
    exact Nat.le_mul_of_pos_left _ (Nat.pow_pos z_sub_x_ne_zero)
  · simp only [power_sum_coefficient_sequence]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right z_sub_x_ne_zero (by omega))
  · simp only [power_sum_coefficient_sequence]
    calc 8 * d * ((8 * d) ^ (j + 1) * bound_with_kappa q s l m κ) = (8 * d) ^ (j + 2) * bound_with_kappa q s l m κ := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right z_sub_x_ne_zero (by omega))
  · rw [Nat.le_div_iff_mul_le (by norm_num)]
    have h4 : 1 ≤ r ^ 4 := Nat.one_le_pow _ _ (by omega)
    have hqr : 1 ≤ q * r ^ 4 := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
    unfold global_bound_constant
    calc 50 * d * power_sum_coefficient_sequence d q s l m κ (d + 1) * 2 = 100 * d * 1 * power_sum_coefficient_sequence d q s l m κ (d + 1) := by ring
      _ ≤ 100 * d * (q * r ^ 4) * (bound_q_m q m + bound_m_times_base s l m + bound_q_s_l_m q s l m + power_sum_coefficient_sequence d q s l m κ (d + 1)) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ hqr) (Nat.le_add_left _ _)
      _ = _ := by ring

theorem frobenius_membership_in_lattice (polynomial_evaluation_main_result : frobenius_coefficient_identities) (witt_vector_map_rename_properties_2 : witt_vector_map_rename_properties) (p : ℕ) [Fact p.Prime] (d q r m k K' : ℕ)
    (hk : 1 ≤ k) (L : WittVectorDataStructure p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) d q) (i : Fin d) :
    map_stab p (constant_level_map d r m) _ (quadratic_relation_polynomial_weighted_homogeneous_ideal_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) d r (twisted_gl_map p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) m (L.witt_vector_data i 2)) i) ∈
      submodule_from_polynomials p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) d r m k (L.bounded_coeff_set r K') := by
  obtain ⟨is_unit_preserved_under_ring_map, scaled_eval_bound_2, -⟩ := witt_vector_map_rename_properties_2 p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) d r m k (L.bounded_coeff_set r K') i
  have e : quadratic_relation_polynomial_weighted_homogeneous_ideal_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) d r (twisted_gl_map p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) m (L.witt_vector_data i 2)) i =
      rename (fun y => (y, i)) (map (twisted_gl_map p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) m) (L.bounded_coeff_set r K' i 4)) := by
    simp [quadratic_relation_polynomial_weighted_homogeneous_ideal_bound, WittVectorDataStructure.bounded_coeff_set, constraint_vector]
  rw [e, ← scaled_eval_bound_2]
  exact is_unit_preserved_under_ring_map (Submodule.mem_map_of_mem (polynomial_evaluation_main_result p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) r m k (L.bounded_coeff_set r K' i) 4 hk))

end conditional_polynomial_degree_bounds

open conditional_polynomial_degree_bounds in
theorem module_weighted_homogeneous_ideal_bound : conditional_polynomial_degree_bounds := by
  intro polynomial_evaluation_main_result witt_vector_map_rename_properties_2 l_pos q s l m κ d r k hd hq hr hk p _ hkp L h δ hh j hj
  obtain ⟨h_param_ineq, h_constants, h_bound_ge, h_eisenstein_data, h_iso, hN⟩ := quantity_identities q s l m κ d r hd hq hr hj
  set i0 : Fin d := ⟨j, hj⟩
  set algebraic_closure_zmod_p_probabilistic_independence_bounds_2 := probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p
  set coefficient_with_base := bound_q_s_l_m q s l m
  set E := power_sum_coefficient_sequence d q s l m κ (j + 1)
  set G' := power_sum_coefficient_sequence d q s l m κ (d + 1)
  set B := bound_with_kappa q s l m κ
  set N := global_bound_constant d q r s l m κ / 2
  set c := twisted_gl_map p algebraic_closure_zmod_p_probabilistic_independence_bounds_2 m (L.witt_vector_data i0 2)
  have hc : c ≠ 0 := ((L.valuation_algebraMap_eq_one_valuation_dominance_algebraic_indepe i0 2).map (twisted_gl_map p algebraic_closure_zmod_p_probabilistic_independence_bounds_2 m)).ne_zero
  obtain ⟨Q₁, Q₂, Q₃, h1, h2, h3, hE⟩ := l_pos algebraic_closure_zmod_p_probabilistic_independence_bounds_2 d r h δ E c i0 (hh i0).1 (hh i0).2.1 hc
  obtain ⟨h_scaled_product_cont, h_f_succ_eq⟩ := recursive_polynomial_degree_bound_conditional_polynomial_degree_bounds (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_2) (r := r) coefficient_with_base (power_sum_coefficient_sequence d q s l m κ) h δ hj
  set R := ∏ i ∈ Finset.univ.erase i0, conditional_polynomial_piece (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_2) (r := r) coefficient_with_base (power_sum_coefficient_sequence d q s l m κ) h δ j i
  set P := ∏ i ∈ Finset.univ.erase i0, (X (move_type.index_zero_index_type_constructors_3, i) : MvPolynomial (move_type r × Fin d) algebraic_closure_zmod_p_probabilistic_independence_bounds_2) with hP
  set a := (X (move_type.index_zero_index_type_constructors_3, i0) : MvPolynomial (move_type r × Fin d) algebraic_closure_zmod_p_probabilistic_independence_bounds_2) with ha
  set u := (C c⁻¹ ^ E : MvPolynomial (move_type r × Fin d) algebraic_closure_zmod_p_probabilistic_independence_bounds_2) with hu
  have H_product_rule : (∏ i, (X (move_type.index_zero_index_type_constructors_3, i) : MvPolynomial (move_type r × Fin d) algebraic_closure_zmod_p_probabilistic_independence_bounds_2)) ^ E = a ^ E * P ^ E := by
    rw [← mul_pow, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i0)]
  have hu1 : u * C c ^ E = 1 := by
    rw [hu, ← mul_pow, ← C_mul, inv_mul_cancel₀ hc, C_1, one_pow]
  have key : factored_polynomial algebraic_closure_zmod_p_probabilistic_independence_bounds_2 d r coefficient_with_base (power_sum_coefficient_sequence d q s l m κ) h δ (j + 1) =
      factored_polynomial algebraic_closure_zmod_p_probabilistic_independence_bounds_2 d r coefficient_with_base (power_sum_coefficient_sequence d q s l m κ) h δ j * (u * P ^ E * Q₁) +
        (∏ i, (X (move_type.index_zero_index_type_constructors_3, i) : MvPolynomial (move_type r × Fin d) algebraic_closure_zmod_p_probabilistic_independence_bounds_2)) ^ E * (u * a ^ coefficient_with_base * R * Q₂) +
        quadratic_relation_polynomial_weighted_homogeneous_ideal_bound algebraic_closure_zmod_p_probabilistic_independence_bounds_2 d r c i0 * (u * a ^ coefficient_with_base * P ^ E * R * Q₃) := by
    rw [h_f_succ_eq, h_scaled_product_cont, H_product_rule]
    simp only [quadratic_over_linear_bound, monomial_times_evaluated_poly]
    rw [← hP, ← ha]
    linear_combination (u * (a ^ coefficient_with_base * P ^ E * R)) * hE - (a ^ δ i0 * (a ^ coefficient_with_base * P ^ E * R)) * hu1
  have hδ : δ i0 ≤ κ := (hh i0).2.2
  have hfac : ∀ i : Fin d, (conditional_polynomial_piece (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_2) (r := r) coefficient_with_base (power_sum_coefficient_sequence d q s l m κ) h δ j i).totalDegree ≤
      2 * B + E * d := by
    intro i
    have hi := (hh i).2.2
    unfold conditional_polynomial_piece
    split_ifs with hji
    · have := derived_polynomial_degree_bound (r := r) coefficient_with_base h δ i (hh i).2.1
      nlinarith
    · have e1 := auxiliary_polynomial_degree_bound_conditional_polynomial_degree_bounds (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_2) (r := r) coefficient_with_base (power_sum_coefficient_sequence d q s l m κ ((i : ℕ) + 1)) δ i
      have e2 := Nat.mul_le_mul_right d (h_eisenstein_data i (by omega))
      omega
  have h_has_fderiv : R.totalDegree ≤ 2 * (d * B) + d * (E * d) := by
    rw [show 2 * (d * B) + d * (E * d) = d * (2 * B + E * d) by ring]
    refine (totalDegree_finsetProd _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun i _ => hfac i).trans ?_)
    rw [smul_eq_mul]
    exact Nat.mul_le_mul_right _ ((Finset.card_le_univ _).trans (by simp))
  have h_divides : (P ^ E).totalDegree ≤ E * d :=
    (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (variable_product_degree_bound _))
  have haK : (a ^ coefficient_with_base).totalDegree ≤ coefficient_with_base := (totalDegree_X_pow _ _).le
  have hu0 : u.totalDegree ≤ 0 := constant_polynomial_degree_zero_conditional_polynomial_degree_bounds _ _
  have h_e_le_g : E ≤ G' := (Nat.le_mul_of_pos_left E (by omega)).trans h_iso
  have b_le_g : B ≤ G' := h_bound_ge.trans h_e_le_g
  have disc_formula : E * d ≤ G' :=
    ((Nat.mul_le_mul_left E (show d ≤ 8 * d by omega)).trans (le_of_eq (by ring))).trans h_iso
  have d_hyp : d * (E * d) ≤ d * G' := Nat.mul_le_mul_left d disc_formula
  have d_le_b : d * B ≤ d * G' := Nat.mul_le_mul_left d b_le_g
  have h_le_mul_2 : G' ≤ d * G' := Nat.le_mul_of_pos_left _ hd
  have hN' : 50 * (d * G') ≤ N := (le_of_eq (by ring)).trans hN
  have h0 : ∀ y : move_type r × Fin d, 1 ≤ constant_level_map d r m y := fun _ => Nat.succ_pos m
  have hD : ∀ y : MvPolynomial (move_type r × Fin d) algebraic_closure_zmod_p_probabilistic_independence_bounds_2, y.totalDegree ≤ N →
      map_stab p (constant_level_map d r m) _ y ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (constant_level_map d r m) _ 1 (N : ℝ) := fun y hy => eval_bounded_by_degree h0 y hy
  have from_membership : 1 ≤ k := by
    have : 1 ≤ B := by omega
    have : 1 ≤ G' := by omega
    have : 50 * d * G' ≤ global_bound_constant d q r s l m κ := hN.trans (Nat.div_le_self _ _)
    have : 1 ≤ d * G' := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
    have : 50 * d * G' = 50 * (d * G') := by ring
    omega
  rw [key, map_add, map_add]
  refine add_mem (add_mem ?_ ?_) ?_ <;> rw [map_mul] <;> refine Submodule.mul_mem_mul ?_ (hD _ ?_)
  · exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  · have := total_degree_mul_le_add_degree_bound_frobenius_twist (total_degree_mul_le_add_degree_bound_frobenius_twist hu0 h_divides) h1
    omega
  · refine Submodule.mem_sup_left (Submodule.mem_sup_left ?_)
    rw [map_pow, map_prod]
    exact Submodule.mem_span_singleton_self _
  · have := total_degree_mul_le_add_degree_bound_frobenius_twist (total_degree_mul_le_add_degree_bound_frobenius_twist (total_degree_mul_le_add_degree_bound_frobenius_twist hu0 haK) h_has_fderiv) h2
    omega
  · exact Submodule.mem_sup_left (Submodule.mem_sup_right (frobenius_membership_in_lattice polynomial_evaluation_main_result witt_vector_map_rename_properties_2 p d q r m k _ from_membership L i0))
  · have := total_degree_mul_le_add_degree_bound_frobenius_twist (total_degree_mul_le_add_degree_bound_frobenius_twist (total_degree_mul_le_add_degree_bound_frobenius_twist (total_degree_mul_le_add_degree_bound_frobenius_twist hu0 haK) h_divides) h_has_fderiv) h3
    omega

end bounded_height_framework.height_bound_framework.polynomial_data_structure
