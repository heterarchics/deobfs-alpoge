import Proofs.weighted_bound_estimates
import Proofs.frobenius_witt_coefficients_2
import Proofs.polynomial_weight_bounds_2
import Proofs.weighted_ideal_valuation_bound

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.monic_homogeneous_degree_condition.polynomial_data_structure
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework.height_bound_monomial_system bounded_height_framework.algebraic_number_theory_minkowski
open bounded_height_framework.height_bound_framework (intersection_submodule_height_bound_framework_4 bound_q_s_l_m bound_r_s_l_m bound_s_l_m_alt bound_q_m bound_s_l_m global_bound_constant bound_m_times_base power_sum_coefficient_sequence evaluation_submodule_height_bound_framework_4 homogeneous_decomposition_height_bound_framework_4)
open bounded_height_framework.height_bound_framework.polynomial_data_structure (graded_subgroup_construction witt_vector_coefficient_valuation_bounds weighted_homogeneous_ideal_bound polynomial_weight_bounds weight_power_map bound_div_16 restricted_evaluation_sum twisted_gl_map
  main_result_weighted_homogeneous_ideal_bound_2 evaluation_bound_product_theorem)
open entropy_decomposition_determinant.module_map_teichmuller.prime_factorization_radical_bounds (ex ex_bounds_prime_factorization_radical_bounds_2)

namespace witt_subring_supported_away
open poly_radius_norm_bounds witt_main_theorem_part1

section Free
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ}

variable (p K r m) in
def final_conditional_pair (u : tree_node_tree_pullback_submodule (ring_dim r m)) : Subring (WittVector p (computable_with_exp_bound K (ring_dim r m))) :=
  (WittVector.map (supported K {v : tree_node_tree_pullback_submodule (ring_dim r m) | v ≠ u}).val.toRingHom).range

theorem mem_witt_subring_iff_coeff_supported {u : tree_node_tree_pullback_submodule (ring_dim r m)} {x : WittVector p (computable_with_exp_bound K (ring_dim r m))} :
    x ∈ final_conditional_pair p K r m u ↔ ∀ j, x.coeff j ∈ supported K {v : tree_node_tree_pullback_submodule (ring_dim r m) | v ≠ u} := by
  constructor
  · rintro ⟨x', rfl⟩ j
    rw [WittVector.map_coeff]
    exact (x'.coeff j).2
  · intro h
    refine ⟨WittVector.mk p fun j => ⟨x.coeff j, h j⟩, ?_⟩
    ext j
    simp [WittVector.map_coeff]

theorem coeff_vars_avoid_u {u : tree_node_tree_pullback_submodule (ring_dim r m)} {x : WittVector p (computable_with_exp_bound K (ring_dim r m))}
    (hx : x ∈ final_conditional_pair p K r m u) (j : ℕ) : u ∉ (x.coeff j).vars := fun h => by
  have := mem_supported.1 (mem_witt_subring_iff_coeff_supported.1 hx j) (Finset.mem_coe.2 h)
  exact this rfl

theorem map_C_mem (u : tree_node_tree_pullback_submodule (ring_dim r m)) (c : WittVector p K) :
    WittVector.map (C : K →+* computable_with_exp_bound K (ring_dim r m)) c ∈ final_conditional_pair p K r m u :=
  mem_witt_subring_iff_coeff_supported.2 fun j => by
    rw [WittVector.map_coeff]
    exact Subalgebra.algebraMap_mem _ _

theorem teichmuller_neq_u_mem {u : tree_node_tree_pullback_submodule (ring_dim r m)} {l : move_type r} (hl : l ≠ u.1.1) :
    teichm_ller_lift p (ring_dim r m) K l ∈ final_conditional_pair p K r m u :=
  mem_witt_subring_iff_coeff_supported.2 fun j => by
    simp only [teichm_ller_lift, WittVector.coeff_mk]
    split_ifs with h
    · exact (X_mem_supported (R := K)).2 fun he => hl (by rw [← he])
    · exact zero_mem _

theorem teichmuller_supported_mem {u : tree_node_tree_pullback_submodule (ring_dim r m)} {c : computable_with_exp_bound K (ring_dim r m)}
    (hc : c ∈ supported K {v : tree_node_tree_pullback_submodule (ring_dim r m) | v ≠ u}) : WittVector.teichmuller p c ∈ final_conditional_pair p K r m u :=
  ⟨WittVector.teichmuller p ⟨c, hc⟩, by rw [WittVector.map_teichmuller]; rfl⟩

theorem exists_inverse_truncation_bound [CharP K p] (hInv : graded_subgroup_construction) (y : WittVector p (computable_with_exp_bound K (ring_dim r m))) :
    ∃ w : WittVector p (computable_with_exp_bound K (ring_dim r m)),
      WittVector.truncate (m + 1) (y * w) =
        WittVector.truncate (m + 1) (WittVector.teichmuller p (y.coeff 0 ^ (m + 1))) ∧
      (∀ lam : ℝ, 0 ≤ lam → coeff_in_hull_condition p K r m 1 lam y → coeff_in_hull_condition p K r m 1 (m * lam) w) ∧
      ∀ u, y ∈ final_conditional_pair p K r m u → w ∈ final_conditional_pair p K r m u := by
  classical
  obtain ⟨w, h1, h2, h3⟩ := hInv p K (ring_dim r m) m y
  refine ⟨WittVector.mk p fun j => if j ≤ m then w.coeff j else 0, ?_, ?_, ?_⟩
  · have ht : WittVector.truncate (m + 1) (WittVector.mk p fun j => if j ≤ m then w.coeff j else 0) =
        WittVector.truncate (m + 1) w := by
      ext i
      simp [WittVector.coeff_truncate, Nat.lt_succ_iff.mp i.2]
    rw [map_mul, ht, ← map_mul, h1]
  · intro lam is_homogeneous_2 hy j hj
    simp only [WittVector.coeff_mk, hj, ↓reduceIte]
    exact h2 1 lam is_homogeneous_2 (fun _ => zero_le_one) hy j hj
  · intro u hy
    refine mem_witt_subring_iff_coeff_supported.2 fun j => ?_
    simp only [WittVector.coeff_mk]
    split_ifs with hj
    · refine mem_supported.2 fun v boolean_component_weight => ?_
      intro he
      exact h3 u (fun i _ => coeff_vars_avoid_u hy i) j hj (he ▸ boolean_component_weight)
    · exact zero_mem _

end Free

section Algebra
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ}

theorem C_c_mem_one_zero (c : K) : (C c : computable_with_exp_bound K (ring_dim r m)) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim r m) K 1 0 := by
  classical
  refine mem_closed_sublevel_iff.2 fun a ha => ?_
  rw [mem_support_iff, coeff_C] at ha
  split_ifs at ha with h
  · rw [← h]
    exact (map_zero (Finsupp.weight fun v : tree_node_tree_pullback_submodule (ring_dim r m) => (1 : move_type r → ℝ) v.1.1 * eqn_to_divisor p v)).le
  · exact absurd rfl ha

theorem expansion_formula_witt_subring_supported_away_3 {q : ℕ} (K' : ℕ) (g₀ : WittVector p K) (θ : Fin q → WittVector p K)
    (s₀ n₀ M : WittVector p K) :
    evaluate_polynomials p K r m (polynomial_from_product p K r K' g₀ θ s₀ n₀ M) 1 =
      WittVector.map C n₀ * eval2_witt_map_weighted_homogeneous_ideal_bound p K r m (C g₀ * ∏ u, (X 1 - C (θ u) * X 0)) -
        (∏ j, teichm_ller_lift p (ring_dim r m) K (move_type.index_var j) ^ ex r j) * teichm_ller_lift p (ring_dim r m) K move_type.epsilon_index := by
  rw [witt_vector_polynomial_factorization]
  simp [evaluate_polynomials, polynomial_from_product, constraint_system_algebraic_number_theory_minkowski, eval₂_prod]

omit [Fact p.Prime] in
theorem power_product (G : ℕ) :
    map_stab p (ring_dim r m) K (witt_product_polynomial K r) ^ G = ∏ j, variable_to_witt p K r m (move_type.index_var j) ^ ((ex r j - 1) * G) := by
  rw [witt_product_polynomial, map_prod, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [map_pow, ← pow_mul]
  rfl

theorem map_decomposition_witt_subring_supported_away_3 [CharP K p] {q : ℕ} (K' : ℕ) (g₀ : WittVector p K) (θ : Fin q → WittVector p K)
    (s₀ n₀ M : WittVector p K) :
    map_stab p (ring_dim r m) K (map (twisted_gl_map p K m) (polynomial_from_product p K r K' g₀ θ s₀ n₀ M 4)) =
      variable_to_witt p K r m move_type.eta_index * variable_to_witt p K r m move_type.index_zero_index_type_constructors_3 +
        variable_to_witt p K r m move_type.theta_index * variable_to_witt p K r m move_type.index_one_index_type_constructors_3 - C (twisted_gl_map p K m M) := by
  simp [polynomial_from_product, constraint_system_algebraic_number_theory_minkowski, variable_to_witt, MvPolynomial.algebraMap_eq]

theorem homogeneous_aeval_mem {h : MvPolynomial (Fin 2) K} {n : ℕ} (hh : h.IsHomogeneous n) :
    map_stab p (ring_dim r m) K (aeval ![X move_type.index_zero_index_type_constructors_3, X move_type.index_one_index_type_constructors_3] h) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim r m) K 1 n := by
  rw [h.as_sum, map_sum, map_sum]
  refine Submodule.sum_mem _ fun d hd => ?_
  have hw : d 0 + d 1 = n := by
    have := hh (mem_support_iff.1 hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using this
  rw [aeval_monomial, map_mul, Finsupp.prod_fintype _ _ (fun i => pow_zero _), Fin.prod_univ_two,
    AlgHom.commutes, ← Algebra.smul_def]
  refine Submodule.smul_mem _ _ ?_
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_mul, map_pow]
  refine valuation_set_monotone_valuation_set_filtration_properties (mul_mem_valuation_set_graded_ideal_witt_constructions_2 (pow_mem_valuation_set_graded_ideal_witt_constructions_2 (evaluation_in_weighted_set 1 move_type.index_zero_index_type_constructors_3) (d 0))
    (pow_mem_valuation_set_graded_ideal_witt_constructions_2 (evaluation_in_weighted_set 1 move_type.index_one_index_type_constructors_3) (d 1))) ?_
  rw [← hw]
  simp

theorem factor_divisibility {n : ℕ} (y : Fin n → move_type r) (N : Fin n → ℕ) (S : Finset (Fin n)) {γ : ℝ} :
    ∀ {Q R : computable_with_exp_bound K (ring_dim r m)}, Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim r m) K 1 γ →
      Q = (∏ j ∈ S, variable_to_witt p K r m (y j) ^ N j) * R → R ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim r m) K 1 γ := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro Q R hQ h
    rw [Finset.prod_empty, one_mul] at h
    rwa [← h]
  | insert a S ha ih =>
    intro Q R hQ h
    rw [Finset.prod_insert ha, mul_assoc] at h
    have h' := valuation_divisibility_descent_holds p K r m (y a) (N a) Q _ 1 γ h hQ
    refine ih (valuation_set_monotone_valuation_set_filtration_properties h' ?_) rfl
    simp only [Pi.one_apply, mul_one]
    linarith [(Nat.cast_nonneg (N a) : (0 : ℝ) ≤ N a)]

end Algebra

section parameter_constraints_germ_weight_and_complexity_bounds

theorem numeric_inequality_e_s_l_m {s l m e : ℕ} (he : 2 ≤ e) (hl : 5 * s + 2 ≤ l) :
    (((e - 1) * bound_s_l_m_alt s l m : ℕ) : ℝ) ≤
      ((8 * (m + 1) ^ 2 : ℕ) : ℝ) * (((e : ℝ) - 1) * l - s * e) - (e + m + 1) := by
  obtain ⟨e, rfl⟩ : ∃ e', e = e' + 2 := ⟨e - 2, by omega⟩
  unfold bound_s_l_m_alt spectral_decomposition_core
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 2 * s + 1 ≤ l), show e + 2 - 1 = e + 1 by omega]
  push_cast
  have hs : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have he0 : (0 : ℝ) ≤ e := Nat.cast_nonneg e
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  nlinarith [mul_nonneg (mul_nonneg hs he0) (sq_nonneg ((m : ℝ) + 1)), mul_nonneg he0 (sq_nonneg (m : ℝ)),
    mul_nonneg he0 hm, sq_nonneg (m : ℝ)]

theorem bound_on_B1_evaluation {q r s l m κ : ℕ} (hq : 1 ≤ q) (hr : 2 ≤ r) :
    2 * bound_q_s_l_m q s l m + (8 * q + 2 * r ^ 4 + 2 * r ^ 2 + 2) * bound_m_times_base s l m ≤ bound_div_16 q r s l m κ := by
  unfold bound_div_16
  rw [Nat.le_div_iff_mul_le (by norm_num)]
  unfold global_bound_constant
  have pow_k_eq_16 : 16 ≤ r ^ 4 := by
    have := Nat.pow_le_pow_left hr 4
    simpa using this
  have norm_inv_two_real_le_one : r ^ 2 ≤ r ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hq4 : q * 16 ≤ q * r ^ 4 := Nat.mul_le_mul_left q pow_k_eq_16
  have h_r_le_r_pow4 : r ^ 4 ≤ q * r ^ 4 := Nat.le_mul_of_pos_left _ hq
  have hA : 32 ≤ 100 * q * r ^ 4 := by nlinarith
  have hB : 16 * (8 * q + 2 * r ^ 4 + 2 * r ^ 2 + 2) ≤ 100 * q * r ^ 4 := by nlinarith
  have hle : bound_m_times_base s l m + bound_q_s_l_m q s l m ≤
      bound_q_m q m + bound_m_times_base s l m + bound_q_s_l_m q s l m + power_sum_coefficient_sequence 1 q s l m κ (1 + 1) := by omega
  calc (2 * bound_q_s_l_m q s l m + (8 * q + 2 * r ^ 4 + 2 * r ^ 2 + 2) * bound_m_times_base s l m) * 16
      = 32 * bound_q_s_l_m q s l m + 16 * (8 * q + 2 * r ^ 4 + 2 * r ^ 2 + 2) * bound_m_times_base s l m := by ring
    _ ≤ 100 * q * r ^ 4 * bound_q_s_l_m q s l m + 100 * q * r ^ 4 * bound_m_times_base s l m :=
        Nat.add_le_add (Nat.mul_le_mul_right _ hA) (Nat.mul_le_mul_right _ hB)
    _ = 100 * q * r ^ 4 * (bound_m_times_base s l m + bound_q_s_l_m q s l m) := by ring
    _ ≤ 100 * q * r ^ 4 * (bound_q_m q m + bound_m_times_base s l m + bound_q_s_l_m q s l m + power_sum_coefficient_sequence 1 q s l m κ (1 + 1)) :=
        Nat.mul_le_mul_left _ hle
    _ = 100 * 1 * q * r ^ 4 * (bound_q_m q m + bound_m_times_base s l m + bound_q_s_l_m q s l m + power_sum_coefficient_sequence 1 q s l m κ (1 + 1)) := by
        ring

def def_witt_subring_supported_away_3 (q r m : ℕ) : ℝ := (m + 1) * q + q + ((r : ℝ) ^ 2 + 1) * r ^ 2 + 1 + m * q

end parameter_constraints_germ_weight_and_complexity_bounds

end witt_subring_supported_away

open witt_subring_supported_away witt_main_theorem_part1 poly_radius_norm_bounds in
theorem witt_main_theorem_part2_witt_vector_decomposition_3 : witt_subring_supported_away := by
  intro hInv hW hRoot h_last_component_3 h_param_7 h_intro_var_32 q s l m κ r k hq hr hl hk p _ K _ _ g₀ θ s₀ n₀ M hg₀ hθ hs₀ hn₀ hM P N₀
    hP hhom
  classical
  by_cases hP0 : P = 0
  · simp [hP0]
  have hω : ∀ l : move_type r, (0 : ℝ) ≤ (1 : move_type r → ℝ) l := fun _ => zero_le_one
  have hU : ∀ l : move_type r, coeff_in_hull_condition p K r m 1 1 (teichm_ller_lift p (ring_dim r m) K l) := fun l => coeff_in_hull_condition.teichm_ller_lift hW hω l
  have hPdeg : P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 ((bound_s_l_m s l m : ℕ) : ℝ) := by
    have h := (Submodule.mem_inf.1 hP).1
    have he : (2 * (((8 * (m + 1) ^ 2 : ℕ) : ℝ) * ((l : ℝ) + s))) = ((bound_s_l_m s l m : ℕ) : ℝ) := by
      unfold bound_s_l_m spectral_decomposition_core
      push_cast
      ring
    rwa [he] at h
  have hframe : ∀ v (e : ℕ), 1 ≤ e → e ≤ r ^ 2 →
      P ∈ evaluation_submodule_height_bound_framework_4 p K m (θ v) e (((8 * (m + 1) ^ 2 : ℕ) : ℝ) * (((e : ℝ) - 1) * l - s * e)) := by
    intro v e h1 h2
    have h := (Submodule.mem_inf.1 hP).2
    simp only [Submodule.mem_iInf] at h
    exact h v e h1 h2
  have hN : N₀ ≤ p ^ m * bound_s_l_m s l m := (weighted_homogeneous_bound_weighted_bound_estimates_2 hhom).2 _ hP0 hPdeg
  have h_le_k_2 := le_k_from_bound hq hr hk
  have mul_ineq : (bound_s_l_m s l m : ℝ) ≤ k := by exact_mod_cast h_le_k_2
  have hD1 : 1 ≤ bound_s_l_m s l m := by
    unfold bound_s_l_m spectral_decomposition_core
    exact Nat.mul_pos (Nat.mul_pos (by norm_num) (by positivity)) (by omega)
  have from_membership : 1 ≤ k := hD1.trans h_le_k_2
  have zero_character_bounded_denominator : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hD0 : (0 : ℝ) ≤ bound_s_l_m s l m := Nat.cast_nonneg _
  have hS0 : (0 : ℝ) ≤ ((r : ℝ) ^ 2 + 1) * r ^ 2 := by positivity
  have h_norm_nonzero : 0 ≤ def_witt_subring_supported_away_3 q r m := by unfold def_witt_subring_supported_away_3; positivity
  obtain ⟨c', hc'⟩ : ∃ c' : WittVector p K, c' * n₀ = 1 := ⟨↑hn₀.unit⁻¹, IsUnit.val_inv_mul hn₀⟩
  obtain ⟨eigenvector_equation, hPp⟩ : ∃ eigenvector_equation : WittVector p (computable_with_exp_bound K (ring_dim r m)),
      eigenvector_equation = ∏ j, teichm_ller_lift p (ring_dim r m) K (move_type.index_var j) ^ ex r j := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : WittVector p (computable_with_exp_bound K (ring_dim r m)),
      Y = WittVector.map C c' * eigenvector_equation * teichm_ller_lift p (ring_dim r m) K move_type.epsilon_index := ⟨_, rfl⟩
  have hsplit : eval2_witt_map_weighted_homogeneous_ideal_bound p K r m (C g₀ * ∏ u, (X 1 - C (θ u) * X 0)) =
      WittVector.map C c' * evaluate_polynomials p K r m (polynomial_from_product p K r (bound_q_m q m) g₀ θ s₀ n₀ M) 1 + Y := by
    have h1 : WittVector.map (C : K →+* computable_with_exp_bound K (ring_dim r m)) c' * WittVector.map C n₀ = 1 := by
      rw [← map_mul, hc', map_one]
    rw [expansion_formula_witt_subring_supported_away_3, hY, hPp]
    linear_combination (-eval2_witt_map_weighted_homogeneous_ideal_bound p K r m (C g₀ * ∏ u, (X 1 - C (θ u) * X 0))) * h1
  have h_linear_map_3 : ∀ t : WittVector p K, coeff_in_hull_condition p K r m 1 1
      (teichm_ller_lift p (ring_dim r m) K move_type.index_one_index_type_constructors_3 - WittVector.map C t * teichm_ller_lift p (ring_dim r m) K move_type.index_zero_index_type_constructors_3) := fun t => by
    have h := (hU move_type.index_one_index_type_constructors_3).sub_2 hW hω zero_le_one (by norm_num)
      ((coeff_in_hull_condition.const hW hω t).mul hW hω le_rfl zero_le_one (hU move_type.index_zero_index_type_constructors_3))
    exact h.mono (by norm_num)
  have hy : ∀ v, coeff_in_hull_condition p K r m 1 q (interpolation_product p K r m g₀ θ v) := fun v => by
    have h := (coeff_in_hull_condition.const (r := r) (m := m) hW hω g₀).mul hW hω le_rfl
      (mul_nonneg (Nat.cast_nonneg _) zero_le_one)
      (coeff_in_hull_condition.finset_prod_x hW hω zero_le_one (Finset.univ.erase v) (fun w => teichm_ller_lift p (ring_dim r m) K move_type.index_one_index_type_constructors_3 -
        WittVector.map C (θ w) * teichm_ller_lift p (ring_dim r m) K move_type.index_zero_index_type_constructors_3) fun w _ => h_linear_map_3 (θ w))
    unfold interpolation_product
    refine h.mono ?_
    rw [zero_add, mul_one, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]
    exact_mod_cast Nat.sub_le q 1
  have h_orthogonal_4 : coeff_in_hull_condition p K r m 1 q (eval2_witt_map_weighted_homogeneous_ideal_bound p K r m (C g₀ * ∏ u, (X 1 - C (θ u) * X 0))) := by
    rw [witt_vector_polynomial_factorization]
    refine ((coeff_in_hull_condition.const hW hω g₀).mul hW hω le_rfl (mul_nonneg (Nat.cast_nonneg _) zero_le_one)
      (coeff_in_hull_condition.finset_prod_x hW hω zero_le_one Finset.univ (fun u => teichm_ller_lift p (ring_dim r m) K move_type.index_one_index_type_constructors_3 -
        WittVector.map C (θ u) * teichm_ller_lift p (ring_dim r m) K move_type.index_zero_index_type_constructors_3) fun u _ => h_linear_map_3 (θ u))).mono (le_of_eq ?_)
    simp
  have coeff_in_hull : coeff_in_hull_condition p K r m 1 (((r : ℝ) ^ 2 + 1) * r ^ 2) eigenvector_equation := by
    rw [hPp]
    have h := coeff_in_hull_condition.finset_prod_x (p := p) (K := K) (r := r) (m := m) hW hω (by positivity : (0 : ℝ) ≤ (r : ℝ) ^ 2)
      Finset.univ (fun j => teichm_ller_lift p (ring_dim r m) K (move_type.index_var j) ^ ex r j) fun j _ =>
        ((hU _).pow hW hω zero_le_one (ex r j)).mono (by
          rw [mul_one]
          exact_mod_cast (ex_bounds_prime_factorization_radical_bounds_2 (by omega) j).2)
    refine h.mono (le_of_eq ?_)
    simp
  have h_continuous_ext : coeff_in_hull_condition p K r m 1 (((r : ℝ) ^ 2 + 1) * r ^ 2 + 1) Y := by
    rw [hY]
    refine (((coeff_in_hull_condition.const hW hω c').mul hW hω le_rfl hS0 coeff_in_hull).mul hW hω (by positivity) zero_le_one
      (hU move_type.epsilon_index)).mono (le_of_eq ?_)
    ring
  have hrel : coeff_in_hull_condition p K r m 1 (q + ((r : ℝ) ^ 2 + 1) * r ^ 2 + 1)
      (evaluate_polynomials p K r m (polynomial_from_product p K r (bound_q_m q m) g₀ θ s₀ n₀ M) 1) := by
    rw [expansion_formula_witt_subring_supported_away_3, ← hPp]
    refine (((coeff_in_hull_condition.const hW hω n₀).mul hW hω le_rfl zero_character_bounded_denominator h_orthogonal_4).sub_2 hW hω (by positivity) (by positivity)
      (coeff_in_hull.mul hW hω hS0 zero_le_one (hU move_type.epsilon_index))).mono ?_
    exact max_le (by linarith) (by linarith)
  choose w hw1 exists_lift_with_decomposition h_decomp_4 using fun v => exists_inverse_truncation_bound (r := r) (m := m) hInv (interpolation_product p K r m g₀ θ v)
  have interp_in_final_cond : ∀ v j, interpolation_product p K r m g₀ θ v ∈ final_conditional_pair p K r m (valuation_divisibility_descent.witt_index_pair_witt_vector_ghost_component_ball_bounds r m (move_type.index_var j)) :=
    fun v j => Subring.mul_mem _ (map_C_mem _ g₀) (Subring.prod_mem _ fun u _ => Subring.sub_mem _
      (teichmuller_neq_u_mem (by intro h; cases h)) (Subring.mul_mem _ (map_C_mem _ _) (teichmuller_neq_u_mem (by intro h; cases h))))
  have bounded_integral_power_and_root : ∀ v, ∃ R, R ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim r m) K 1 ((((m : ℝ) + 1) * q + def_witt_subring_supported_away_3 q r m) * bound_s_l_m s l m) ∧
      (interpolation_product p K r m g₀ θ v).coeff 0 ^ (p ^ m * ((m + 1) * bound_s_l_m s l m)) * ev K _ (base_pair p K r m) P -
          map_stab p (ring_dim r m) K (witt_product_polynomial K r) ^ bound_s_l_m_alt s l m * R ∈
        submodule_from_polys p K r m k (polynomial_from_product p K r (bound_q_m q m) g₀ θ s₀ n₀ M) *
          weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim r m) K 1 ((def_witt_subring_supported_away_3 q r m + m * q + (m + 1) * q) * bound_s_l_m s l m) := by
    intro v
    have h_lam_nonneg : (0 : ℝ) ≤ ((m : ℝ) + 1) * q := by positivity
    have hc : (interpolation_product p K r m g₀ θ v).coeff 0 ^ (m + 1) ∈
        weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim r m) K 1 (((m : ℝ) + 1) * q / p ^ m) := by
      have := pow_mem_valuation_set_graded_ideal_witt_constructions_2 (hy v).poly_radius_coeff_zero (m + 1)
      rw [mul_div_assoc]
      push_cast at this
      exact this
    have hL := ((coeff_in_hull_condition.poly_radius_teichmuller hW hω h_lam_nonneg hc).mul hW hω h_lam_nonneg zero_le_one (hU move_type.index_zero_index_type_constructors_3)).mono
      (show ((m : ℝ) + 1) * q + 1 ≤ def_witt_subring_supported_away_3 q r m by unfold def_witt_subring_supported_away_3; nlinarith)
    have hwc : coeff_in_hull_condition p K r m 1 (m * q) (w v) := exists_lift_with_decomposition v q zero_character_bounded_denominator (hy v)
    have h_chain_a_bound := h_continuous_ext.mul hW hω (by positivity) (by positivity) hwc
    have hX2 := (((coeff_in_hull_condition.const hW hω (θ v)).mul hW hω le_rfl h_norm_nonzero hL).add hW hω (by linarith) (by positivity)
      h_chain_a_bound).mono (max_le (by linarith) (by unfold def_witt_subring_supported_away_3; nlinarith))
    have implies_euclidean_plane := (((coeff_in_hull_condition.const hW hω c').mul hW hω le_rfl (by positivity) hrel).mul hW hω (by positivity)
      (by positivity) hwc).mono (show 0 + (q + ((r : ℝ) ^ 2 + 1) * r ^ 2 + 1) + m * q ≤ def_witt_subring_supported_away_3 q r m by
        unfold def_witt_subring_supported_away_3; nlinarith)
    have h1 := hRoot p K r m k q g₀ θ v (polynomial_from_product p K r (bound_q_m q m) g₀ θ s₀ n₀ M) 1 c' Y (w v) P N₀
      (bound_s_l_m s l m) (def_witt_subring_supported_away_3 q r m) (m * q) (hw1 v) hsplit hhom hN mul_ineq h_norm_nonzero (by positivity) hL hX2 hwc
    have hcF : ∀ j, (interpolation_product p K r m g₀ θ v).coeff 0 ^ (m + 1) ∈
        supported K {x : tree_node_tree_pullback_submodule (ring_dim r m) | x ≠ valuation_divisibility_descent.witt_index_pair_witt_vector_ghost_component_ball_bounds r m (move_type.index_var j)} := fun j =>
      Subalgebra.pow_mem _ (mem_witt_subring_iff_coeff_supported.1 (interp_in_final_cond v j) 0) _
    have h_val_bound_12 : ∀ j, WittVector.teichmuller p ((interpolation_product p K r m g₀ θ v).coeff 0 ^ (m + 1)) *
        teichm_ller_lift p (ring_dim r m) K move_type.index_zero_index_type_constructors_3 ∈ final_conditional_pair p K r m (valuation_divisibility_descent.witt_index_pair_witt_vector_ghost_component_ball_bounds r m (move_type.index_var j)) := fun j =>
      Subring.mul_mem _ (teichmuller_supported_mem (hcF j)) (teichmuller_neq_u_mem (by intro h; cases h))
    generalize WittVector.teichmuller p ((interpolation_product p K r m g₀ θ v).coeff 0 ^ (m + 1)) *
      teichm_ller_lift p (ring_dim r m) K move_type.index_zero_index_type_constructors_3 = L at h1 hL hX2 h_val_bound_12
    generalize WittVector.map C c' * evaluate_polynomials p K r m (polynomial_from_product p K r (bound_q_m q m) g₀ θ s₀ n₀ M) 1 *
      w v = E at h1 implies_euclidean_plane
    have ideal_restriction_norm_bound := main_result_weighted_homogeneous_ideal_bound_2 p K (ring_dim r m) m 1 P ![L, WittVector.map C (θ v) * L + Y * w v] ![0, E]
      (def_witt_subring_supported_away_3 q r m) (bound_s_l_m s l m) h_norm_nonzero hω (fun i j hj => by
        fin_cases i
        · exact ⟨hL j hj, by simp⟩
        · exact ⟨hX2 j hj, implies_euclidean_plane j hj⟩) hPdeg
    have log_height_division_bound : ∀ j, ∃ R, restricted_evaluation_sum p K m P ![L, WittVector.map C (θ v) * L + Y * w v] ![0, E] =
        variable_to_witt p K r m (move_type.index_var j) ^ ((ex r j - 1) * bound_s_l_m_alt s l m) * R := by
      intro j
      by_cases he : ex r j ≤ 1
      · exact ⟨_, by rw [Nat.sub_eq_zero_of_le he, zero_mul, pow_zero, one_mul]⟩
      replace he : 2 ≤ ex r j := by omega
      have witt_vector_eq : Y * w v = teichm_ller_lift p (ring_dim r m) K (move_type.index_var j) ^ ex r j *
          (WittVector.map C c' * (∏ j' ∈ Finset.univ.erase j, teichm_ller_lift p (ring_dim r m) K (move_type.index_var j') ^ ex r j') *
            teichm_ller_lift p (ring_dim r m) K move_type.epsilon_index * w v) := by
        rw [hY, hPp, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
        ring
      rw [witt_vector_eq]
      have u_ne_zero : WittVector.map C c' * (∏ j' ∈ Finset.univ.erase j, teichm_ller_lift p (ring_dim r m) K (move_type.index_var j') ^ ex r j') *
          teichm_ller_lift p (ring_dim r m) K move_type.epsilon_index * w v ∈ final_conditional_pair p K r m (valuation_divisibility_descent.witt_index_pair_witt_vector_ghost_component_ball_bounds r m (move_type.index_var j)) :=
        Subring.mul_mem _ (Subring.mul_mem _ (Subring.mul_mem _ (map_C_mem _ c')
        (Subring.prod_mem _ fun j' hj' => Subring.pow_mem _ (teichmuller_neq_u_mem (by
          intro h
          exact Finset.ne_of_mem_erase hj' (Sum.inr_injective h))) _))
        (teichmuller_neq_u_mem (by intro h; cases h))) (h_decomp_4 v _ (interp_in_final_cond v j))
      exact h_last_component_3 p K r m (θ v) (ex r j) _ P (move_type.index_var j) _ _ _ _
        (hframe v (ex r j) (ex_bounds_prime_factorization_radical_bounds_2 (by omega) j).1 (ex_bounds_prime_factorization_radical_bounds_2 (by omega) j).2) (numeric_inequality_e_s_l_m he hl)
        fun i _ => ⟨coeff_vars_avoid_u (h_val_bound_12 j) i, coeff_vars_avoid_u u_ne_zero i⟩
    generalize restricted_evaluation_sum p K m P ![L, WittVector.map C (θ v) * L + Y * w v] ![0, E] = Q at h1 ideal_restriction_norm_bound log_height_division_bound
    obtain ⟨R', hR'⟩ := h_param_7 p K r m (r ^ 2 + 1) (fun j => move_type.index_var j) (fun j => (ex r j - 1) * bound_s_l_m_alt s l m)
      Q (fun a b h => Sum.inr_injective h) log_height_division_bound
    have h_witt_eval := factor_divisibility _ _ Finset.univ ideal_restriction_norm_bound hR'
    refine ⟨((interpolation_product p K r m g₀ θ v).coeff 0 ^ (m + 1)) ^ (p ^ m * bound_s_l_m s l m - N₀) * R',
      valuation_set_monotone_valuation_set_filtration_properties (mul_mem_valuation_set_graded_ideal_witt_constructions_2 (pow_mem_valuation_set_graded_ideal_witt_constructions_2 hc _) h_witt_eval) ?_, ?_⟩
    · have hp0 : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
      have hE : ((p ^ m * bound_s_l_m s l m - N₀ : ℕ) : ℝ) ≤ (p : ℝ) ^ m * bound_s_l_m s l m := by
        exact_mod_cast Nat.sub_le _ _
      have h2 : ((p ^ m * bound_s_l_m s l m - N₀ : ℕ) : ℝ) * (((m : ℝ) + 1) * q / p ^ m) ≤
          ((m : ℝ) + 1) * q * bound_s_l_m s l m :=
        calc _ ≤ ((p : ℝ) ^ m * bound_s_l_m s l m) * (((m : ℝ) + 1) * q / p ^ m) :=
              mul_le_mul_of_nonneg_right hE (by positivity)
          _ = ((m : ℝ) + 1) * q * bound_s_l_m s l m := by field_simp
      nlinarith
    · rw [show map_stab p (ring_dim r m) K (witt_product_polynomial K r) ^ bound_s_l_m_alt s l m *
          (((interpolation_product p K r m g₀ θ v).coeff 0 ^ (m + 1)) ^ (p ^ m * bound_s_l_m s l m - N₀) * R') =
          ((interpolation_product p K r m g₀ θ v).coeff 0 ^ (m + 1)) ^ (p ^ m * bound_s_l_m s l m - N₀) * Q by
        rw [hR', power_product]
        ring]
      exact h1
  choose R h_sign_order_bounds h_aux_result_2 using bounded_integral_power_and_root
  have hg' : twisted_gl_map p K m g₀ ≠ 0 := (hg₀.map (twisted_gl_map p K m)).ne_zero
  have h_theta_2 : Function.Injective fun v => twisted_gl_map p K m (θ v) := fun a b h => hθ (iterateFrobenius_inj K p m h)
  have h_idx_bound : 2 * (bound_q_s_l_m q s l m : ℝ) + 2 * (def_witt_subring_supported_away_3 q r m + (m + 1) * q) * bound_s_l_m s l m ≤
      bound_div_16 q r s l m κ := by
    have h : ((2 * bound_q_s_l_m q s l m + (8 * q + 2 * r ^ 4 + 2 * r ^ 2 + 2) * bound_m_times_base s l m : ℕ) : ℝ) ≤
        bound_div_16 q r s l m κ := by exact_mod_cast bound_on_B1_evaluation (s := s) (l := l) (m := m) (κ := κ) hq hr
    have hC : (bound_m_times_base s l m : ℝ) = (m + 1) * bound_s_l_m s l m := by
      unfold bound_m_times_base
      push_cast
      ring
    push_cast at h
    rw [hC] at h
    unfold def_witt_subring_supported_away_3
    have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    nlinarith [mul_nonneg (mul_nonneg zero_character_bounded_denominator (by positivity : (0 : ℝ) ≤ (m : ℝ) + 1)) hD0,
      mul_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * (r : ℝ) ^ 4 + 2 * r ^ 2 + 2) hm0) hD0]
  have one_le_lambda : 1 ≤ def_witt_subring_supported_away_3 q r m := by
    unfold def_witt_subring_supported_away_3
    nlinarith [mul_nonneg hm0 zero_character_bounded_denominator]
  have hK0 : (0 : ℝ) ≤ bound_q_s_l_m q s l m := Nat.cast_nonneg _
  set Z := (Submodule.span K {map_stab p (ring_dim r m) K (witt_product_polynomial K r) ^ bound_s_l_m_alt s l m} ⊔
    submodule_from_polys p K r m k (polynomial_from_product p K r (bound_q_m q m) g₀ θ s₀ n₀ M)) *
      weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim r m) K 1 (bound_div_16 q r s l m κ : ℝ) with morphism_evaluation_at_points
  have h_gamma_bound : ∀ {x : computable_with_exp_bound K (ring_dim r m)} {γ : ℝ}, γ ≤ bound_div_16 q r s l m κ →
      x ∈ submodule_from_polys p K r m k (polynomial_from_product p K r (bound_q_m q m) g₀ θ s₀ n₀ M) * weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim r m) K 1 γ →
        x ∈ Z := fun hγ hx =>
    SetLike.le_def.1 (mul_le_mul' le_sup_right fun y hy => valuation_set_monotone_valuation_set_filtration_properties hy hγ) hx
  have h_sum_eq_zero : ∀ {x : computable_with_exp_bound K (ring_dim r m)} {γ : ℝ}, γ ≤ bound_div_16 q r s l m κ → x ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim r m) K 1 γ →
      map_stab p (ring_dim r m) K (witt_product_polynomial K r) ^ bound_s_l_m_alt s l m * x ∈ Z := fun hγ hx =>
    Submodule.mul_mem_mul (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)) (valuation_set_monotone_valuation_set_filtration_properties hx hγ)
  have pos_semidef_sum : ev K _ (base_pair p K r m) P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim r m) K 1 (bound_s_l_m s l m) := by
    have h := evaluation_bound_product_theorem p K (ring_dim r m) m 1 2 (base_pair p K r m) 1 (bound_s_l_m s l m) P zero_le_one hω
      (fun i j hj => by
        fin_cases i
        · simpa [base_pair] using hU move_type.index_zero_index_type_constructors_3 j hj
        · simpa [base_pair] using hU move_type.index_one_index_type_constructors_3 j hj) hPdeg
    rwa [one_mul] at h
  have hmono : ∀ i ≤ bound_q_s_l_m q s l m, (variable_to_witt p K r m move_type.eta_index ^ i *
      variable_to_witt p K r m move_type.theta_index ^ (bound_q_s_l_m q s l m - i)) *
        (variable_to_witt p K r m move_type.index_zero_index_type_constructors_3 ^ i * variable_to_witt p K r m move_type.index_one_index_type_constructors_3 ^ (bound_q_s_l_m q s l m - i)) *
          ev K _ (base_pair p K r m) P ∈ Z := by
    intro i hi
    obtain ⟨hh, h_shifted_eval, hsum⟩ := h_intro_var_32 K q (bound_m_times_base s l m) (bound_q_s_l_m q s l m) (twisted_gl_map p K m g₀)
      (fun v => twisted_gl_map p K m (θ v)) hq hg' h_theta_2 (bound_le_weighted_bound_estimates hl) (X 0 ^ i * X 1 ^ (bound_q_s_l_m q s l m - i)) (by
        have := (isHomogeneous_X_pow (R := K) (0 : Fin 2) i).mul (isHomogeneous_X_pow (1 : Fin 2) (bound_q_s_l_m q s l m - i))
        rwa [Nat.add_sub_cancel' hi] at this)
    have scaled_eval_bound_2 : variable_to_witt p K r m move_type.index_zero_index_type_constructors_3 ^ i * variable_to_witt p K r m move_type.index_one_index_type_constructors_3 ^ (bound_q_s_l_m q s l m - i) =
        ∑ v, map_stab p (ring_dim r m) K (aeval ![X move_type.index_zero_index_type_constructors_3, X move_type.index_one_index_type_constructors_3] (hh v)) *
          (interpolation_product p K r m g₀ θ v).coeff 0 ^ (p ^ m * ((m + 1) * bound_s_l_m s l m)) := by
      have h := congrArg (fun f => map_stab p (ring_dim r m) K (aeval ![X move_type.index_zero_index_type_constructors_3, X move_type.index_one_index_type_constructors_3] f)) hsum
      simp only [map_pow, map_sum, map_mul, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one, aeval_coeff_zero_power_p] at h
      rw [variable_to_witt, variable_to_witt, h]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [← pow_mul, bound_m_times_base]
    have hμ : variable_to_witt p K r m move_type.eta_index ^ i * variable_to_witt p K r m move_type.theta_index ^ (bound_q_s_l_m q s l m - i) ∈
        weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim r m) K 1 (bound_q_s_l_m q s l m) := by
      refine valuation_set_monotone_valuation_set_filtration_properties (mul_mem_valuation_set_graded_ideal_witt_constructions_2 (pow_mem_valuation_set_graded_ideal_witt_constructions_2 (evaluation_in_weighted_set 1 move_type.eta_index) i)
        (pow_mem_valuation_set_graded_ideal_witt_constructions_2 (evaluation_in_weighted_set 1 move_type.theta_index) _)) (le_of_eq ?_)
      simp [Nat.cast_sub hi]
    rw [scaled_eval_bound_2, Finset.mul_sum, Finset.sum_mul]
    refine Z.sum_mem fun v _ => ?_
    have h_log_height_eq_2 := homogeneous_aeval_mem (p := p) (r := r) (m := m) (h_shifted_eval v)
    have h_avg_point_mem : map_stab p (ring_dim r m) K (aeval ![X move_type.index_zero_index_type_constructors_3, X move_type.index_one_index_type_constructors_3] (hh v)) ∈
        weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim r m) K 1 (bound_q_s_l_m q s l m) :=
      valuation_set_monotone_valuation_set_filtration_properties h_log_height_eq_2 (by exact_mod_cast Nat.sub_le _ _)
    rw [show (variable_to_witt p K r m move_type.eta_index ^ i * variable_to_witt p K r m move_type.theta_index ^ (bound_q_s_l_m q s l m - i)) *
        (map_stab p (ring_dim r m) K (aeval ![X move_type.index_zero_index_type_constructors_3, X move_type.index_one_index_type_constructors_3] (hh v)) *
          (interpolation_product p K r m g₀ θ v).coeff 0 ^ (p ^ m * ((m + 1) * bound_s_l_m s l m))) *
            ev K _ (base_pair p K r m) P =
        map_stab p (ring_dim r m) K (witt_product_polynomial K r) ^ bound_s_l_m_alt s l m *
          ((variable_to_witt p K r m move_type.eta_index ^ i * variable_to_witt p K r m move_type.theta_index ^ (bound_q_s_l_m q s l m - i)) *
            map_stab p (ring_dim r m) K (aeval ![X move_type.index_zero_index_type_constructors_3, X move_type.index_one_index_type_constructors_3] (hh v)) * R v) +
        (map_stab p (ring_dim r m) K (aeval ![X move_type.index_zero_index_type_constructors_3, X move_type.index_one_index_type_constructors_3] (hh v)) *
          (variable_to_witt p K r m move_type.eta_index ^ i * variable_to_witt p K r m move_type.theta_index ^ (bound_q_s_l_m q s l m - i))) *
          ((interpolation_product p K r m g₀ θ v).coeff 0 ^ (p ^ m * ((m + 1) * bound_s_l_m s l m)) *
              ev K _ (base_pair p K r m) P -
            map_stab p (ring_dim r m) K (witt_product_polynomial K r) ^ bound_s_l_m_alt s l m * R v) by ring]
    refine Z.add_mem (h_sum_eq_zero ?_ (mul_mem_valuation_set_graded_ideal_witt_constructions_2 (mul_mem_valuation_set_graded_ideal_witt_constructions_2 hμ h_avg_point_mem) (h_sign_order_bounds v))) (h_gamma_bound ?_ (ideal_weighted_mul_additivity (h_aux_result_2 v) (mul_mem_valuation_set_graded_ideal_witt_constructions_2 h_avg_point_mem hμ)))
    · nlinarith [mul_nonneg (add_nonneg h_norm_nonzero (by positivity : (0 : ℝ) ≤ ((m : ℝ) + 1) * q)) hD0]
    · nlinarith [mul_nonneg (add_nonneg h_norm_nonzero (by positivity : (0 : ℝ) ≤ ((m : ℝ) + 1) * q)) hD0,
        mul_nonneg (by unfold def_witt_subring_supported_away_3; nlinarith : (0 : ℝ) ≤ def_witt_subring_supported_away_3 q r m + q - m * q + (m + 1) * q) hD0]
  obtain ⟨sum_type_with_bool_pair, h_good_structure_bound⟩ : ∃ sum_type_with_bool_pair : computable_with_exp_bound K (ring_dim r m), sum_type_with_bool_pair = variable_to_witt p K r m move_type.eta_index * variable_to_witt p K r m move_type.index_zero_index_type_constructors_3 +
      variable_to_witt p K r m move_type.theta_index * variable_to_witt p K r m move_type.index_one_index_type_constructors_3 := ⟨_, rfl⟩
  have hLK : sum_type_with_bool_pair ^ bound_q_s_l_m q s l m * ev K _ (base_pair p K r m) P ∈ Z := by
    rw [h_good_structure_bound, add_pow, Finset.sum_mul]
    refine Z.sum_mem fun i hi => ?_
    have hi' : i ≤ bound_q_s_l_m q s l m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    rw [show (variable_to_witt p K r m move_type.eta_index * variable_to_witt p K r m move_type.index_zero_index_type_constructors_3) ^ i *
        (variable_to_witt p K r m move_type.theta_index * variable_to_witt p K r m move_type.index_one_index_type_constructors_3) ^ (bound_q_s_l_m q s l m - i) *
          ((bound_q_s_l_m q s l m).choose i : computable_with_exp_bound K (ring_dim r m)) * ev K _ (base_pair p K r m) P =
        (bound_q_s_l_m q s l m).choose i • ((variable_to_witt p K r m move_type.eta_index ^ i *
          variable_to_witt p K r m move_type.theta_index ^ (bound_q_s_l_m q s l m - i)) *
            (variable_to_witt p K r m move_type.index_zero_index_type_constructors_3 ^ i * variable_to_witt p K r m move_type.index_one_index_type_constructors_3 ^ (bound_q_s_l_m q s l m - i)) *
              ev K _ (base_pair p K r m) P) by rw [nsmul_eq_mul]; ring]
    exact nsmul_mem (hmono i hi') _
  have h4 : sum_type_with_bool_pair - C (twisted_gl_map p K m M) ∈ submodule_from_polys p K r m k (polynomial_from_product p K r (bound_q_m q m) g₀ θ s₀ n₀ M) := by
    rw [h_good_structure_bound, ← map_decomposition_witt_subring_supported_away_3]
    exact evaluation_conjugate_membership p K r m k _ 4 from_membership
  have good_structure_in_weight_submodule : sum_type_with_bool_pair ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim r m) K 1 2 := by
    rw [h_good_structure_bound]
    refine add_mem (valuation_set_monotone_valuation_set_filtration_properties (mul_mem_valuation_set_graded_ideal_witt_constructions_2 (evaluation_in_weighted_set 1 _) (evaluation_in_weighted_set 1 _)) ?_)
      (valuation_set_monotone_valuation_set_filtration_properties (mul_mem_valuation_set_graded_ideal_witt_constructions_2 (evaluation_in_weighted_set 1 _) (evaluation_in_weighted_set 1 _)) ?_) <;> norm_num
  have h_geom_sum : (∑ i ∈ Finset.range (bound_q_s_l_m q s l m), sum_type_with_bool_pair ^ i * C (twisted_gl_map p K m M) ^ (bound_q_s_l_m q s l m - 1 - i)) ∈
      weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim r m) K 1 (2 * bound_q_s_l_m q s l m) := by
    refine Submodule.sum_mem _ fun i hi => valuation_set_monotone_valuation_set_filtration_properties (mul_mem_valuation_set_graded_ideal_witt_constructions_2 (pow_mem_valuation_set_graded_ideal_witt_constructions_2 good_structure_in_weight_submodule i) (pow_mem_valuation_set_graded_ideal_witt_constructions_2 (C_c_mem_one_zero _) _)) ?_
    have : (i : ℝ) ≤ bound_q_s_l_m q s l m := by exact_mod_cast (Finset.mem_range.1 hi).le
    rw [mul_zero, add_zero]
    linarith
  have h_c_le_t : C (twisted_gl_map p K m M) ^ bound_q_s_l_m q s l m * ev K _ (base_pair p K r m) P ∈ Z := by
    rw [show C (twisted_gl_map p K m M) ^ bound_q_s_l_m q s l m * ev K _ (base_pair p K r m) P =
        sum_type_with_bool_pair ^ bound_q_s_l_m q s l m * ev K _ (base_pair p K r m) P - (sum_type_with_bool_pair - C (twisted_gl_map p K m M)) *
          ((∑ i ∈ Finset.range (bound_q_s_l_m q s l m), sum_type_with_bool_pair ^ i * C (twisted_gl_map p K m M) ^ (bound_q_s_l_m q s l m - 1 - i)) *
            ev K _ (base_pair p K r m) P) by
      linear_combination (ev K _ (base_pair p K r m) P) * (geom_sum₂_mul sum_type_with_bool_pair (C (twisted_gl_map p K m M)) (bound_q_s_l_m q s l m))]
    refine Z.sub_mem hLK (h_gamma_bound ?_ (Submodule.mul_mem_mul h4 (mul_mem_valuation_set_graded_ideal_witt_constructions_2 h_geom_sum pos_semidef_sum)))
    nlinarith [mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ 2 * (def_witt_subring_supported_away_3 q r m + (m + 1) * q) by nlinarith) hD0]
  have h_tm_bound : twisted_gl_map p K m M ^ bound_q_s_l_m q s l m ≠ 0 := pow_ne_zero _ (hM.map (twisted_gl_map p K m)).ne_zero
  rw [show ev K _ (base_pair p K r m) P = (twisted_gl_map p K m M ^ bound_q_s_l_m q s l m)⁻¹ •
      (C (twisted_gl_map p K m M) ^ bound_q_s_l_m q s l m * ev K _ (base_pair p K r m) P) by
    rw [← C_pow, C_mul', inv_smul_smul₀ h_tm_bound]]
  exact Z.smul_mem _ h_c_le_t

end bounded_height_framework.algebraic_number_theory_minkowski.monic_homogeneous_degree_condition.polynomial_data_structure
