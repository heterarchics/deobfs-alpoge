import Proofs.witt_vector_index_type
import Proofs.witt_vector_poly_radius

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.witt_vector_height_bounds.polynomial_data_structure
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework.height_bound_monomial_system bounded_height_framework.algebraic_number_theory_minkowski

namespace witt_weight_descent_prop

abbrev witt_poly_var (r m : ℕ) (y : move_type r) : tree_node_tree_pullback_submodule (ring_dim r m) := ⟨(y, 0), Nat.succ_pos m⟩

theorem eq_X_pow_variable_to_witt_power_monomial (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ) (y : move_type r) :
    variable_to_witt p K r m y = X (witt_poly_var r m y) ^ p ^ m := by
  simp [variable_to_witt, map_stab, teichm_ller_lift, ring_dim, witt_poly_var]

theorem frobenius_power_is_monomial (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ) (y : move_type r)
    (N : ℕ) :
    variable_to_witt p K r m y ^ N = monomial (Finsupp.single (witt_poly_var r m y) (p ^ m * N)) 1 := by
  rw [eq_X_pow_variable_to_witt_power_monomial, ← pow_mul, X_pow_eq_monomial]

theorem frobenius_single_support (p : ℕ) [Fact p.Prime] (r m : ℕ) (y : move_type r) (N : ℕ)
    (ω : move_type r → ℝ) :
    degree_2 p ω (Finsupp.single (witt_poly_var r m y) (p ^ m * N)) = N * ω y := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  rw [degree_2, Finsupp.weight_single, nsmul_eq_mul]
  simp only [monomial_weight, ring_dim]
  push_cast
  field_simp
  ring

end witt_weight_descent_prop

open witt_weight_descent_prop in
theorem witt_weight_descent_property : witt_weight_descent_prop := by
  intro p _ K _ r m y N Q R ω γ hQ hmem
  rw [weight_le_submodule_graded_ideal_witt_constructions_2, mem_restrictSupport_iff] at hmem ⊢
  intro a ha
  have hs : Finsupp.single (witt_poly_var r m y) (p ^ m * N) + a ∈ Q.support := by
    rw [mem_support_iff, hQ, frobenius_power_is_monomial, coeff_monomial_mul, one_mul]
    exact mem_support_iff.mp (Finset.mem_coe.mp ha)
  have total_coeff_degree : degree_2 p ω (Finsupp.single (witt_poly_var r m y) (p ^ m * N) + a) ≤ γ :=
      hmem (Finset.mem_coe.mpr hs)
  rw [weighted_sum_additive_in_finsupp, frobenius_single_support] at total_coeff_degree
  show degree_2 p ω a ≤ γ - N * ω y
  linarith

end bounded_height_framework.algebraic_number_theory_minkowski.witt_vector_height_bounds.polynomial_data_structure

end

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.witt_vector_height_bounds.polynomial_data_structure
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework.height_bound_monomial_system bounded_height_framework.algebraic_number_theory_minkowski
open bounded_height_framework.height_bound_framework.polynomial_data_structure (twisted_gl_map)

namespace frobenius_coefficient_identities

theorem ghost_map_coeff_zero_frobenius (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (r m : ℕ)
    (f : MvPolynomial (move_type r) (WittVector p K)) :
    map_stab p (ring_dim r m) K (map (twisted_gl_map p K m) f) =
      (eval₂ (WittVector.map (C : K →+* computable_with_exp_bound K (ring_dim r m))) (teichm_ller_lift p (ring_dim r m) K) f).coeff
          0 ^ p ^ m := by
  have : CharP (computable_with_exp_bound K (ring_dim r m)) p :=
    charP_of_injective_algebraMap (MvPolynomial.C_injective _ K) p
  have : ExpChar (computable_with_exp_bound K (ring_dim r m)) p := ExpChar.prime (Fact.out : p.Prime)
  have h : (map_stab p (ring_dim r m) K).toRingHom.comp (map (twisted_gl_map p K m)) =
      (iterateFrobenius (computable_with_exp_bound K (ring_dim r m)) p m).comp
        ((WittVector.constantCoeff (p := p)).comp
          (eval₂Hom (WittVector.map (C : K →+* computable_with_exp_bound K (ring_dim r m))) (teichm_ller_lift p (ring_dim r m) K))) := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) (fun y => ?_)
    · simp [twisted_gl_map, iterateFrobenius_def, WittVector.constantCoeff_apply, WittVector.map_coeff,
        MvPolynomial.algebraMap_eq]
    · simp [map_stab, iterateFrobenius_def, WittVector.constantCoeff_apply, ring_dim]
  have := RingHom.congr_fun h f
  simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      coe_eval₂Hom,
    iterateFrobenius_def, WittVector.constantCoeff_apply] at this
  exact this

theorem frobenius_single_support (p : ℕ) [Fact p.Prime] {ι : Type} (m : ℕ) (v : tree_node_tree_pullback_submodule (fun _ : ι => m + 1))
    (boolean_component_weight : v.1.2 = 0) : degree_2 p (1 : ι → ℝ) (Finsupp.single v (p ^ m)) = 1 := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp only [degree_2, Finsupp.weight_apply, Pi.one_apply, one_mul]
  rw [Finsupp.sum_single_index (by simp)]
  simp only [monomial_weight, nsmul_eq_mul, Nat.cast_pow, boolean_component_weight, zero_add]
  field_simp
  ring

end frobenius_coefficient_identities

open frobenius_coefficient_identities in
theorem witt_vector_ideal_membership_witt_vector_decomposition_3 : frobenius_coefficient_identities := by
  intro p _ K _ _ r m k ρ j hk
  let v : tree_node_tree_pullback_submodule (fun _ : Fin 5 => m + 1) := ⟨(j, 0), Nat.succ_pos m⟩
  have hsupp : (X v ^ p ^ m : computable_with_exp_bound K (fun _ : Fin 5 => m + 1)).support =
      {Finsupp.single v (p ^ m)} := by
    classical
    rw [X_pow_eq_monomial]
    simp [support_monomial]
  have total_coeff_degree := frobenius_single_support p m v rfl
  refine Submodule.mem_map.2 ⟨X v ^ p ^ m, Submodule.mem_inf.2 ⟨?_, ?_⟩, ?_⟩
  · refine (mem_closed_superlevel_iff (p := p)).2 fun a ha => ?_
    rw [hsupp, Finset.mem_singleton] at ha
    subst ha
    exact total_coeff_degree.ge
  · refine (mem_closed_sublevel_iff (p := p)).2 fun a ha => ?_
    rw [hsupp, Finset.mem_singleton] at ha
    subst ha
    rw [total_coeff_degree]
    exact_mod_cast hk
  · rw [ghost_map_coeff_zero_frobenius]
    simp only [AlgHom.toLinearMap_apply, map_pow, ev_coeff_at_X]
    rfl

end bounded_height_framework.algebraic_number_theory_minkowski.witt_vector_height_bounds.polynomial_data_structure

end

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.witt_vector_height_bounds.polynomial_data_structure
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework.height_bound_monomial_system bounded_height_framework.algebraic_number_theory_minkowski
open bounded_height_framework.height_bound_framework (submodule_intersection_construction_height_bound_framework_4 bound_q_s_l_m bound_r_s_l_m bound_s_l_m_alt bound_q_m bound_s_l_m global_bound_constant bound_m_times_base power_sum_coefficient_sequence
  evaluation_submodule_height_bound_framework_4 homogeneous_decomposition_statement_height_bound_framework_4)
open bounded_height_framework.height_bound_framework.polynomial_data_structure (graded_subgroup_construction norm_closure_properties weighted_homogeneous_ideal_bound witt_p_weight bound_div_16 restricted_evaluation_sum twisted_gl_map)

namespace weighted_bound_estimates
open poly_radius_norm_bounds

section Misc
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ}

theorem unit_formula (a : grid_index_type (const_fin_fun 2 (m + 1))) :
    degree_2 p 1 a = (Finsupp.weight (witt_p_weight p (const_fin_fun 2 (m + 1))) a : ℝ) / p ^ m := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp only [degree_2, Finsupp.weight_apply, Finsupp.sum, witt_p_weight, monomial_weight, Pi.one_apply, one_mul,
      smul_eq_mul]
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [const_fin_fun]
  rw [pow_succ, pow_succ, mul_div_mul_right _ _ hp]
  ring

theorem weighted_homogeneous_bound_weighted_bound_estimates_3 {P : computable_with_exp_bound K (const_fin_fun 2 (m + 1))} {N₀ : ℕ}
    (hP : P.IsWeightedHomogeneous (witt_p_weight p (const_fin_fun 2 (m + 1))) N₀) :
    P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 ((N₀ : ℝ) / p ^ m) ∧
      ∀ D : ℕ, P ≠ 0 → P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 (D : ℝ) → N₀ ≤ p ^ m * D := by
  have hp0 : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  have total_coeff_degree : ∀ a ∈ P.support, degree_2 p 1 a = (N₀ : ℝ) / p ^ m := fun a ha => by
    rw [unit_formula, hP (mem_support_iff.1 ha)]
  refine ⟨mem_closed_sublevel_iff.2 fun a ha => (total_coeff_degree a ha).le, fun D kernel_nonzero hD => ?_⟩
  obtain ⟨a, ha⟩ : P.support.Nonempty :=
      Finset.nonempty_iff_ne_empty.2 fun h => kernel_nonzero (support_eq_empty.1 h)
  have h := mem_closed_sublevel_iff.1 hD a ha
  rw [total_coeff_degree a ha, div_le_iff₀ hp0] at h
  exact_mod_cast (by linarith : (N₀ : ℝ) ≤ (p : ℝ) ^ m * D)

theorem witt_element_in_weighted_ball (ω : move_type r → ℝ) (y : move_type r) :
    variable_to_witt p K r m y ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim r m) K ω (ω y) := by
  have h := witt_weight_descent_prop.frobenius_power_is_monomial p K r m y 1
  rw [pow_one] at h
  rw [h]
  refine mem_closed_sublevel_iff.2 fun a ha => ?_
  rw [Finset.mem_singleton.1 (support_monomial_subset ha), witt_weight_descent_prop.frobenius_single_support]
  simp

theorem homogeneous_poly_evaluation_weight_bound {q : ℕ} {τ : move_type r → ℝ} {h : MvPolynomial (Fin 2) K} {n : ℕ}
    (hh : h.IsHomogeneous n) :
    map_stab p (ring_dim r m) K (aeval ![X move_type.index_zero_index_type_constructors_3, X move_type.index_one_index_type_constructors_3] h) ∈
      weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim r m) K τ (n * height_bound_max_expression q r τ) := by
  rw [h.as_sum, map_sum, map_sum]
  refine Submodule.sum_mem _ fun d hd => ?_
  have hw : d 0 + d 1 = n := by
    have := hh (mem_support_iff.1 hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using this
  rw [aeval_monomial, map_mul, Finsupp.prod_fintype _ _ (fun i => pow_zero _), Fin.prod_univ_two,
    AlgHom.commutes, ← Algebra.smul_def]
  refine Submodule.smul_mem _ _ ?_
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_mul, map_pow]
  refine weighted_set_monotone (mul_mem_valuation_set_graded_ideal_witt_constructions_2 (pow_mem_valuation_set_graded_ideal_witt_constructions_2 (witt_element_in_weighted_ball τ move_type.index_zero_index_type_constructors_3) (d 0))
    (pow_mem_valuation_set_graded_ideal_witt_constructions_2 (witt_element_in_weighted_ball τ move_type.index_one_index_type_constructors_3) (d 1))) ?_
  rw [← hw]
  push_cast
  nlinarith [tau_one_leq (q := q) (τ := τ), tau_two_leq (q := q) (τ := τ),
    (Nat.cast_nonneg (d 0) : (0 : ℝ) ≤ d 0), (Nat.cast_nonneg (d 1) : (0 : ℝ) ≤ d 1)]

theorem ideal_weighted_mul_additivity {I : Submodule K (computable_with_exp_bound K (ring_dim r m))} {a b : ℝ} {x H : computable_with_exp_bound K (ring_dim r m)}
    (hx : x ∈ I * weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim r m) K 1 a) (hH : H ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim r m) K 1 b) :
    H * x ∈ I * weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim r m) K 1 (a + b) := by
  refine Submodule.mul_induction_on hx (fun i hi n hn => ?_) (fun x y hx hy => ?_)
  · rw [mul_left_comm]
    exact Submodule.mul_mem_mul hi (by rw [add_comm]; exact mul_mem_valuation_set_graded_ideal_witt_constructions_2 hH hn)
  · rw [mul_add]
    exact add_mem hx hy

end Misc

section parameter_constraints_structure_lattice_approximation_construction

theorem bound_le_weighted_bound_estimates {q s l m : ℕ} (hl : 5 * s + 2 ≤ l) : q * bound_m_times_base s l m ≤ bound_q_s_l_m q s l m := by
  unfold bound_m_times_base bound_s_l_m bound_q_s_l_m bound_q_m bound_s_l_m_alt
  have h : 2 * (l + s) ≤ 4 * (l - (2 * s + 1)) := by omega
  calc q * ((m + 1) * (2 * spectral_decomposition_core m * (l + s))) = q * (m + 1) * spectral_decomposition_core m * (2 * (l + s)) := by ring
    _ ≤ q * (m + 1) * spectral_decomposition_core m * (4 * (l - (2 * s + 1))) := Nat.mul_le_mul_left _ h
    _ = 4 * q * (m + 1) * (spectral_decomposition_core m * (l - (2 * s + 1))) := by ring

theorem bound_upper_weighted_bound_estimates {r s l m : ℕ} (hr : 2 ≤ r) (hl : 5 * s + 2 ≤ l) :
    (bound_r_s_l_m r s l m : ℝ) ≤
      ((8 * (m + 1) ^ 2 : ℕ) : ℝ) * (((r : ℝ) - 1) * l - s * r) - (r + m + 1) := by
  obtain ⟨r, rfl⟩ : ∃ r', r = r' + 2 := ⟨r - 2, by omega⟩
  have h1 : (s + 1) * (r + 2) ≤ (r + 2 - 1) * l := by
    rw [show r + 2 - 1 = r + 1 by omega]
    nlinarith
  unfold bound_r_s_l_m spectral_decomposition_core
  rw [Nat.cast_mul, Nat.cast_sub h1, Nat.cast_mul, Nat.cast_mul, show r + 2 - 1 = r + 1 by omega]
  push_cast
  have key : (r : ℝ) + 2 + m + 1 ≤ 8 * ((m : ℝ) + 1) ^ 2 * ((r : ℝ) + 2) := by
    nlinarith [mul_nonneg (Nat.cast_nonneg m : (0 : ℝ) ≤ m) (Nat.cast_nonneg r : (0 : ℝ) ≤ r),
      sq_nonneg (m : ℝ), mul_nonneg (sq_nonneg (m : ℝ)) (Nat.cast_nonneg r : (0 : ℝ) ≤ r),
      (Nat.cast_nonneg m : (0 : ℝ) ≤ m), (Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
  linarith [key]

theorem bound_at_one {q r : ℕ} (hq : 1 ≤ q) : height_bound_max_expression q r 1 ≤ r + 1 := by
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have h0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  unfold height_bound_max_expression
  simp only [Pi.one_apply, mul_one]
  refine max_le (by linarith) (max_le (by linarith) ?_)
  exact div_le_self (by linarith) hq'

theorem triple_product_upper_bound {q r s l m κ : ℕ} (hr : 2 ≤ r) :
    3 * q * (r + 1) * (bound_m_times_base s l m + bound_q_s_l_m q s l m) ≤ bound_div_16 q r s l m κ := by
  unfold bound_div_16
  rw [Nat.le_div_iff_mul_le (by norm_num)]
  have h4 : 48 * (r + 1) ≤ 100 * r ^ 4 := by nlinarith [pow_le_pow_left₀ (Nat.zero_le 2) hr 3]
  unfold global_bound_constant
  have hle : bound_m_times_base s l m + bound_q_s_l_m q s l m ≤
      bound_q_m q m + bound_m_times_base s l m + bound_q_s_l_m q s l m + power_sum_coefficient_sequence 1 q s l m κ (1 + 1) := by omega
  calc 3 * q * (r + 1) * (bound_m_times_base s l m + bound_q_s_l_m q s l m) * 16
      = q * (48 * (r + 1)) * (bound_m_times_base s l m + bound_q_s_l_m q s l m) := by ring
    _ ≤ q * (100 * r ^ 4) * (bound_q_m q m + bound_m_times_base s l m + bound_q_s_l_m q s l m + power_sum_coefficient_sequence 1 q s l m κ
        (1 + 1)) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ h4) hle
    _ = 100 * 1 * q * r ^ 4 * (bound_q_m q m + bound_m_times_base s l m + bound_q_s_l_m q s l m + power_sum_coefficient_sequence 1 q s l m κ
        (1 + 1)) := by
      ring

end parameter_constraints_structure_lattice_approximation_construction

section sum_formula_property

theorem conjunction_of_two_weighted_upper_bounds {q r s l m κ : ℕ} (hq : 1 ≤ q) (hr : 2 ≤ r) :
    (((m + 1) * ((q : ℝ) - 1) + 1) * height_bound_max_expression q r 1 + m * (((q : ℝ) - 1) * height_bound_max_expression q r 1) +
        (m + 1) * q) *
          (bound_s_l_m s l m : ℝ) +
        ((bound_q_s_l_m q s l m - (q - 1) * bound_m_times_base s l m : ℕ) : ℝ) * height_bound_max_expression q r 1 ≤
            bound_div_16 q r s l m κ ∧
      (bound_q_s_l_m q s l m + bound_s_l_m s l m : ℝ) * height_bound_max_expression q r 1 ≤ bound_div_16 q r s l m κ := by
  have hχ : height_bound_max_expression q r 1 ≤ r + 1 := bound_at_one hq
  have h_embed_exists : 0 ≤ height_bound_max_expression q r 1 := nonneg_poly_radius_norm_bounds_3 fun _ => zero_le_one
  have hcap : ((3 * q * (r + 1) * (bound_m_times_base s l m + bound_q_s_l_m q s l m) : ℕ) : ℝ) ≤
      bound_div_16 q r s l m κ := by
    exact_mod_cast triple_product_upper_bound hr
  have hK : ((bound_q_s_l_m q s l m - (q - 1) * bound_m_times_base s l m : ℕ) : ℝ) ≤ bound_q_s_l_m q s l m := by
    exact_mod_cast Nat.sub_le _ _
  have hC : (bound_m_times_base s l m : ℝ) = (m + 1) * bound_s_l_m s l m := by
    unfold bound_m_times_base
    push_cast
    ring
  push_cast at hcap
  rw [hC] at hcap
  have integral_valued_implies_bounded_denominator : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hD0 : (0 : ℝ) ≤ bound_s_l_m s l m := Nat.cast_nonneg _
  have hK0 : (0 : ℝ) ≤ bound_q_s_l_m q s l m := Nat.cast_nonneg _
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  have hX : (0 : ℝ) ≤ (m + 1) * q * (r + 1) := by positivity
  have e1 : ((m + 1) * ((q : ℝ) - 1) + 1) * height_bound_max_expression q r 1 ≤ (m + 1) * q * (r + 1) := by
    have h : (m + 1) * ((q : ℝ) - 1) + 1 ≤ (m + 1) * q := by nlinarith
    calc _ ≤ ((m + 1) * q) * height_bound_max_expression q r 1 := mul_le_mul_of_nonneg_right h h_embed_exists
      _ ≤ (m + 1) * q * (r + 1) := mul_le_mul_of_nonneg_left hχ (by positivity)
  have e2 : m * (((q : ℝ) - 1) * height_bound_max_expression q r 1) ≤ (m + 1) * q * (r + 1) := by
    have h : ((q : ℝ) - 1) * height_bound_max_expression q r 1 ≤ q * (r + 1) := by nlinarith
    nlinarith
  have eval_rename_sum_inr_eq_aeval_map : ((m : ℝ) + 1) * q ≤ (m + 1) * q * (r + 1) := by nlinarith
  have bounded_rational_projection_from_linear_map : ((bound_q_s_l_m q s l m - (q - 1) * bound_m_times_base s l m : ℕ) : ℝ) * height_bound_max_expression q r 1 ≤
      bound_q_s_l_m q s l m * (r + 1) :=
    mul_le_mul hK hχ h_embed_exists hK0
  constructor
  · calc _ ≤ (3 * ((m + 1) * q * (r + 1))) * (bound_s_l_m s l m : ℝ) + bound_q_s_l_m q s l m * (r + 1) :=
          add_le_add (mul_le_mul_of_nonneg_right (by linarith) hD0) bounded_rational_projection_from_linear_map
      _ ≤ 3 * q * (r + 1) * ((m + 1) * bound_s_l_m s l m + bound_q_s_l_m q s l m) := by
          nlinarith [mul_nonneg (mul_nonneg hK0 (by linarith : (0 : ℝ) ≤ r + 1))
              (by linarith : (0 : ℝ) ≤ 3 * q - 1)]
      _ ≤ bound_div_16 q r s l m κ := hcap
  · calc (bound_q_s_l_m q s l m + bound_s_l_m s l m : ℝ) * height_bound_max_expression q r 1 ≤
          (bound_q_s_l_m q s l m + bound_s_l_m s l m) * (r + 1) :=
          mul_le_mul_of_nonneg_left hχ (by positivity)
      _ ≤ 3 * q * (r + 1) * ((m + 1) * bound_s_l_m s l m + bound_q_s_l_m q s l m) := by
          nlinarith [mul_nonneg (mul_nonneg hK0 (by linarith : (0 : ℝ) ≤ r + 1))
              (by linarith : (0 : ℝ) ≤ 3 * q - 1),
            mul_nonneg (mul_nonneg hD0 (by linarith : (0 : ℝ) ≤ r + 1)) hm0,
            mul_nonneg (mul_nonneg hD0 (by linarith : (0 : ℝ) ≤ r + 1))
                (by linarith : (0 : ℝ) ≤ 3 * q - 1),
            mul_nonneg (mul_nonneg (mul_nonneg hD0 (by linarith : (0 : ℝ) ≤ r + 1)) hm0)
              (by linarith : (0 : ℝ) ≤ 3 * q - 1)]
      _ ≤ bound_div_16 q r s l m κ := hcap

theorem bound_s_l_m_le_threshold {q r s l m κ k : ℕ} (hq : 1 ≤ q) (hr : 2 ≤ r)
    (hk : global_bound_constant 1 q r s l m κ ≤ k) :
    bound_s_l_m s l m ≤ k := by
  have h1 := triple_product_upper_bound (q := q) (s := s) (l := l) (m := m) (κ := κ) hr
  have h2 : bound_div_16 q r s l m κ ≤ global_bound_constant 1 q r s l m κ := Nat.div_le_self _ _
  have h3 : bound_s_l_m s l m ≤ bound_m_times_base s l m := Nat.le_mul_of_pos_left _ (Nat.succ_pos m)
  have h4 : bound_m_times_base s l m + bound_q_s_l_m q s l m ≤ 3 * q * (r + 1) * (bound_m_times_base s l m + bound_q_s_l_m q s l m) :=
    Nat.le_mul_of_pos_left _ (by positivity)
  omega

end sum_formula_property

end weighted_bound_estimates

open weighted_bound_estimates poly_radius_norm_bounds in
theorem main_approximation_result_witt_vector_decomposition : weighted_bound_estimates := by
  intro hInv hW hRoot h_last_component_2 h_eval_bound h_root h_intro_var_24 q s l m κ r k hq hr hl hk p _ K _ _ g₀ θ s₀ n₀ M hg₀ hθ hs₀
      hn₀ hM P N₀
    hP hhom
  classical
  by_cases hP0 : P = 0
  · refine ⟨0, ?_, zero_mem _, fun τ _ => zero_mem _⟩
    simp [hP0]
  have hPdeg : P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 ((bound_s_l_m s l m : ℕ) : ℝ) := by
    have h := (Submodule.mem_inf.1 hP).1
    have he : (2 * (((8 * (m + 1) ^ 2 : ℕ) : ℝ) * ((l : ℝ) + s))) = ((bound_s_l_m s l m : ℕ) : ℝ) := by
      unfold bound_s_l_m spectral_decomposition_core
      push_cast
      ring
    rwa [he] at h
  have hframe : ∀ v, P ∈ evaluation_submodule_height_bound_framework_4 p K m (θ v) r
      (((8 * (m + 1) ^ 2 : ℕ) : ℝ) * (((r : ℝ) - 1) * l - s * r)) := by
    intro v
    have h := (Submodule.mem_inf.1 hP).2
    simp only [Submodule.mem_iInf] at h
    exact h v r (by omega) (by nlinarith)
  obtain ⟨sup_tangent_det_pos, h_product_bound_3⟩ := weighted_homogeneous_bound_weighted_bound_estimates_3 hhom
  have hN : N₀ ≤ p ^ m * bound_s_l_m s l m := h_product_bound_3 _ hP0 hPdeg
  obtain ⟨c', hc'⟩ : ∃ c' : WittVector p K, c' * s₀ ^ r = 1 :=
    ⟨(↑hs₀.unit⁻¹ : WittVector p K) ^ r, by rw [← mul_pow, IsUnit.val_inv_mul, one_pow]⟩
  obtain ⟨Y, hY⟩ : ∃ Y : WittVector p (computable_with_exp_bound K (ring_dim r m)),
      Y = WittVector.map C c' * teichm_ller_lift p (ring_dim r m) K move_type.beta ^ r * teichm_ller_lift p
          (ring_dim r m) K move_type.index_type_constructor := ⟨_, rfl⟩
  have h_card_sum_bound : ∀ τ : move_type r → ℝ, (∀ x, 0 ≤ τ x) → coeff_in_hull_condition p K r m τ (q * height_bound_max_expression q r τ) Y :=
      fun τ hτ => by
    rw [hY]
    exact norm_bound_beta_power_times_gen hW hτ hq c'
  have hsplit : eval2_witt_map_weighted_homogeneous_ideal_bound p K r m (C g₀ * ∏ u, (X 1 - C (θ u) * X 0)) =
      WittVector.map C c' * evaluate_witt_polynomials p K r m
          (construct_polynomials_from_witt_data p K r (bound_q_m q m) g₀ θ s₀ n₀ M) 0 + Y := by
    have h1 : WittVector.map (C : K →+* computable_with_exp_bound K (ring_dim r m)) c' * WittVector.map C s₀ ^ r = 1 := by
      rw [← map_pow, ← map_mul, hc', map_one]
    rw [coefficient_zero_of, hY]
    linear_combination (-eval2_witt_map_weighted_homogeneous_ideal_bound p K r m (C g₀ * ∏ u, (X 1 - C (θ u) * X 0))) * h1
  choose w hw1 exists_lift_with_decomposition h_decomp_3 using fun v => exists_inverse_mod_truncation (r := r) (m := m) hInv
      (interpolation_product p K r m g₀ θ v)
  have interp_in_final_cond : ∀ v, interpolation_product p K r m g₀ θ v ∈ witt_subring_no_beta p K r m := fun v =>
    Subring.mul_mem _ (map_const_in_special_ideal g₀) (Subring.prod_mem _ fun u _ => Subring.sub_mem _
      (teichmuller_gen_in_special_ideal (by simp)) (Subring.mul_mem _ (map_const_in_special_ideal _) (teichmuller_gen_in_special_ideal (by simp))))
  have log_height_division_bound : ∀ v, ∃ R, restricted_evaluation_sum p K m P
      ![WittVector.teichmuller p ((interpolation_product p K r m g₀ θ v).coeff 0 ^ (m + 1)) * teichm_ller_lift p
          (ring_dim r m) K move_type.index_zero_index_type_constructors_3,
        WittVector.map C (θ v) * (WittVector.teichmuller p
            ((interpolation_product p K r m g₀ θ v).coeff 0 ^ (m + 1)) *
          teichm_ller_lift p (ring_dim r m) K move_type.index_zero_index_type_constructors_3) + Y * w v]
      ![0, WittVector.map C c' * evaluate_witt_polynomials p K r m
          (construct_polynomials_from_witt_data p K r (bound_q_m q m) g₀ θ s₀ n₀ M) 0 * w v] =
        variable_to_witt p K r m move_type.beta ^ bound_r_s_l_m r s l m * R := by
    intro v
    have h_chain_a_bound : Y * w v = teichm_ller_lift p (ring_dim r m) K move_type.beta ^ r *
        (WittVector.map C c' * teichm_ller_lift p (ring_dim r m) K move_type.index_type_constructor * w v) := by
      rw [hY]
      ring
    rw [h_chain_a_bound]
    have hc : (interpolation_product p K r m g₀ θ v).coeff 0 ^ (m + 1) ∈
        supported K {x : tree_node_tree_pullback_submodule (ring_dim r m) | x ≠ excluded_valuation_at_beta r m} :=
      Subalgebra.pow_mem _ (mem_special_ideal_iff_coeff.1 (interp_in_final_cond v) 0) _
    have hL := Subring.mul_mem _ (teichmuller_of_supported_in_radius hc)
        (teichmuller_gen_in_special_ideal (p := p) (K := K) (r := r) (m := m)
      (l := move_type.index_zero_index_type_constructors_3) (by simp))
    have hU := Subring.mul_mem _ (Subring.mul_mem _ (map_const_in_special_ideal c')
        (teichmuller_gen_in_special_ideal (p := p) (K := K)
      (r := r) (m := m) (l := move_type.index_type_constructor) (by simp))) (h_decomp_3 v (interp_in_final_cond v))
    exact h_last_component_2 p K r m (θ v) r _ P move_type.beta _ _ _ (bound_r_s_l_m r s l m) (hframe v) (bound_upper_weighted_bound_estimates hr hl)
      fun j _ => ⟨special_ideal_coeff_vars hL j, special_ideal_coeff_vars hU j⟩
  choose R hR using log_height_division_bound
  have integral_valued_implies_bounded_denominator : (0 : ℝ) ≤ (q : ℝ) - 1 := by
    have : (1 : ℝ) ≤ q := by exact_mod_cast hq
    linarith
  have h_sign_order_bounds : ∀ τ : move_type r → ℝ, (∀ x, 0 ≤ τ x) → ∀ v,
      ((interpolation_product p K r m g₀ θ v).coeff 0 ^ (m + 1)) ^ (p ^ m * bound_s_l_m s l m - N₀) * R v ∈
        weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim r m) K τ ((((q : ℝ) - 1) *
                                                              ((m + 1) * (bound_s_l_m s l m : ℝ)) + bound_s_l_m s l m) *
          height_bound_max_expression q r τ - bound_r_s_l_m r s l m * τ move_type.beta) := by
    intro τ hτ v
    have hy := norm_bound_poly_radius_norm_bounds_3_3 (m := m) hW hτ hq g₀ θ v
    have total_coeff_degree := witt_vector_power_product_membership hW h_eval_bound hτ hq (θ v) hy
      (exists_lift_with_decomposition v τ _ (mul_nonneg integral_valued_implies_bounded_denominator (nonneg_poly_radius_norm_bounds_3 hτ)) hτ hy)
      (h_card_sum_bound τ hτ) (witt_vector_approximation_step hW hτ hq (bound_q_m q m) c' g₀ θ s₀ n₀ M)
      P N₀ (bound_s_l_m s l m) sup_tangent_det_pos hN
    refine h_root p K r m move_type.beta (bound_r_s_l_m r s l m) _ _ τ _ ?_ total_coeff_degree
    rw [hR v]
    ring
  have hg' : twisted_gl_map p K m g₀ ≠ 0 := (hg₀.map (twisted_gl_map p K m)).ne_zero
  have h_theta_2 : Function.Injective fun v => twisted_gl_map p K m (θ v) :=
      fun a b h => hθ (iterateFrobenius_inj K p m h)
  obtain ⟨hh, h_shifted_eval, hsum⟩ := h_intro_var_24 K q (bound_m_times_base s l m) (bound_q_s_l_m q s l m) (twisted_gl_map p K m g₀)
    (fun v => twisted_gl_map p K m (θ v)) hq hg' h_theta_2 (bound_le_weighted_bound_estimates hl) (X 0 ^ bound_q_s_l_m q s l m)
        (isHomogeneous_X_pow _ _)
  have scaled_eval_bound : variable_to_witt p K r m move_type.index_zero_index_type_constructors_3 ^ bound_q_s_l_m q s l m = ∑ v, map_stab p (ring_dim r m) K
      (aeval ![X move_type.index_zero_index_type_constructors_3, X move_type.index_one_index_type_constructors_3] (hh v)) *
        (interpolation_product p K r m g₀ θ v).coeff 0 ^ (p ^ m * ((m + 1) * bound_s_l_m s l m)) := by
    have h := congrArg (fun f => map_stab p (ring_dim r m) K
        (aeval ![X move_type.index_zero_index_type_constructors_3, X move_type.index_one_index_type_constructors_3] f)) hsum
    simp only [map_pow, map_sum, map_mul, aeval_X, Matrix.cons_val_zero, eval_poly_coeff_zero_pow] at h
    rw [variable_to_witt, h]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← pow_mul, bound_m_times_base]
  obtain ⟨h_sum_bound_8, h_weighted_bound⟩ := conjunction_of_two_weighted_upper_bounds (s := s) (l := l) (m := m) (κ := κ) hq hr
  have hKC : (q - 1) * bound_m_times_base s l m ≤ bound_q_s_l_m q s l m :=
    (Nat.mul_le_mul_right _ (Nat.sub_le _ _)).trans (bound_le_weighted_bound_estimates hl)
  have h_bound_eq : ((bound_q_s_l_m q s l m - (q - 1) * bound_m_times_base s l m : ℕ) : ℝ) =
      bound_q_s_l_m q s l m - ((q : ℝ) - 1) * ((m + 1) * bound_s_l_m s l m) := by
    rw [Nat.cast_sub hKC, Nat.cast_mul, Nat.cast_sub hq]
    unfold bound_m_times_base
    push_cast
    ring
  have h_tau_bound_2 : ∀ τ : move_type r → ℝ, (∀ x, 0 ≤ τ x) →
      ∑ v, map_stab p (ring_dim r m) K (aeval ![X move_type.index_zero_index_type_constructors_3, X move_type.index_one_index_type_constructors_3] (hh v)) *
          (((interpolation_product p K r m g₀ θ v).coeff 0 ^ (m + 1)) ^ (p ^ m * bound_s_l_m s l
              m - N₀) * R v) ∈
        weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim r m) K τ ((bound_q_s_l_m q s l m + bound_s_l_m s l m) * height_bound_max_expression q r τ -
          bound_r_s_l_m r s l m * τ move_type.beta) := by
    intro τ hτ
    refine Submodule.sum_mem _ fun v _ =>
        weighted_set_monotone (mul_mem_valuation_set_graded_ideal_witt_constructions_2 (homogeneous_poly_evaluation_weight_bound (q := q) (h_shifted_eval v)) (h_sign_order_bounds τ hτ v)) ?_
    rw [h_bound_eq]
    nlinarith
  refine ⟨_, ?_, weighted_set_monotone (h_tau_bound_2 1 fun _ => zero_le_one) ?_, h_tau_bound_2⟩
  · rw [scaled_eval_bound, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Submodule.sum_mem _ fun v _ => ?_
    have hτ1 : ∀ l : move_type r, (0 : ℝ) ≤ (1 : move_type r → ℝ) l := fun _ => zero_le_one
    have hy := norm_bound_poly_radius_norm_bounds_3_3 (m := m) hW hτ1 hq g₀ θ v
    have hw := exists_lift_with_decomposition v 1 _ (mul_nonneg integral_valued_implies_bounded_denominator (nonneg_poly_radius_norm_bounds_3 hτ1)) hτ1 hy
    obtain ⟨-, hL, hx1, -⟩ := witt_vector_teichmuller_product_bound hW hτ1 hq (θ v) hy hw (h_card_sum_bound 1 hτ1)
      (witt_vector_approximation_step hW hτ1 hq (bound_q_m q m) c' g₀ θ s₀ n₀ M)
    have h1 := hRoot p K r m k q g₀ θ v (construct_polynomials_from_witt_data p K r (bound_q_m q m) g₀ θ s₀ n₀ M) 0 c' Y
        (w v) P N₀
      (bound_s_l_m s l m) _ _ (hw1 v) hsplit hhom hN (by exact_mod_cast bound_s_l_m_le_threshold hq hr hk)
      (mul_nonneg (by nlinarith) (nonneg_poly_radius_norm_bounds_3 hτ1)) (mul_nonneg (Nat.cast_nonneg _)
        (mul_nonneg integral_valued_implies_bounded_denominator (nonneg_poly_radius_norm_bounds_3 hτ1))) hL hx1 hw
    have h2 := ideal_weighted_mul_additivity h1 (homogeneous_poly_evaluation_weight_bound (q := q) (τ := 1) (h_shifted_eval v))
    have h3 : map_stab p (ring_dim r m) K (aeval ![X move_type.index_zero_index_type_constructors_3, X move_type.index_one_index_type_constructors_3] (hh v)) *
        (interpolation_product p K r m g₀ θ v).coeff 0 ^ (p ^ m * ((m + 1) * bound_s_l_m s l m)) *
          ev K (const_fin_fun 2 (m + 1)) (base_pair p K r m) P -
        variable_to_witt p K r m move_type.beta ^ bound_r_s_l_m r s l m *
          (map_stab p (ring_dim r m) K (aeval ![X move_type.index_zero_index_type_constructors_3, X move_type.index_one_index_type_constructors_3] (hh v)) *
            (((interpolation_product p K r m g₀ θ v).coeff 0 ^ (m + 1)) ^ (p ^ m * bound_s_l_m s l
                m - N₀) * R v)) =
        map_stab p (ring_dim r m) K (aeval ![X move_type.index_zero_index_type_constructors_3, X move_type.index_one_index_type_constructors_3] (hh v)) *
          ((interpolation_product p K r m g₀ θ v).coeff 0 ^ (p ^ m * ((m + 1) * bound_s_l_m s l m)) *
            ev K (const_fin_fun 2 (m + 1)) (base_pair p K r m) P -
          ((interpolation_product p K r m g₀ θ v).coeff 0 ^ (m + 1)) ^ (p ^ m * bound_s_l_m s l m - N₀) *
            restricted_evaluation_sum p K m P
              ![WittVector.teichmuller p ((interpolation_product p K r m g₀ θ v).coeff 0 ^ (m + 1)) *
                  teichm_ller_lift p (ring_dim r m) K move_type.index_zero_index_type_constructors_3,
                WittVector.map C (θ v) *
                    (WittVector.teichmuller p ((interpolation_product p K r m g₀ θ v).coeff 0 ^ (m + 1)) *
                  teichm_ller_lift p (ring_dim r m) K move_type.index_zero_index_type_constructors_3) + Y * w v]
              ![0, WittVector.map C c' * evaluate_witt_polynomials p K r m
                  (construct_polynomials_from_witt_data p K r (bound_q_m q m) g₀ θ s₀ n₀ M) 0 *
                w v]) := by
      rw [hR v]
      ring
    rw [h3]
    refine SetLike.le_def.1 (mul_le_mul' le_rfl ?_) h2
    exact fun x hx => weighted_set_monotone hx h_sum_bound_8
  · simp only [Pi.one_apply, mul_one]
    have : (0 : ℝ) ≤ bound_r_s_l_m r s l m := Nat.cast_nonneg _
    linarith

end bounded_height_framework.algebraic_number_theory_minkowski.witt_vector_height_bounds.polynomial_data_structure

end
