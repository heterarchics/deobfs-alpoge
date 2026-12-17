import Proofs.witt_vector_evaluation_2
import Proofs.witt_vector_valuation_rename

noncomputable section
namespace multivariate_polynomial_homogeneous.polynomial_system_degree_bounds.witt_vector_filtration_2
open bounded_height_framework bounded_height_framework.diophantine_approximation_bounds_2 bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

section degrees
variable {p : ℕ} [Fact p.Prime] {σ : Type} {m : ℕ} {K : Type} [Field K] {ω : σ → ℝ}

private theorem valuation_bound_membership (l : σ) {b : ℝ} (hb : ω l ≤ b) :
    map_stab p (fun _ : σ => m + 1) K (X l) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : σ => m + 1) K ω b := by
  have e : map_stab p (fun _ : σ => m + 1) K (X l) =
      monomial (Finsupp.single (⟨(l, 0), Nat.succ_pos m⟩ : tree_node_tree_pullback_submodule fun _ : σ => m + 1) (p ^ m)) 1 := by
    rw [map_stab, aeval_X, ← X_pow_eq_monomial]
    simp only [teichm_ller_lift, WittVector.coeff_mk]
    first
      | (rw [dif_pos (Nat.succ_pos m)]; first | rfl | simp)
      | rfl
      | simp
  rw [e]
  refine mem_closed_sublevel_iff.2 fun x hx => ?_
  rw [Finset.mem_singleton.1 (support_monomial_subset hx)]
  refine le_trans (le_of_eq ?_) hb
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  refine (witt_filtration_valuation_bound.witt_vector_single_valuation (p := p) (ω := ω) _ _).trans ?_
  show ((p ^ m : ℕ) : ℝ) * (ω l * ((p : ℝ) ^ (0 + 1) / (p : ℝ) ^ (m + 1))) = ω l
  rw [zero_add, pow_one, Nat.cast_pow, pow_succ]
  field_simp

private theorem one_in_norm_ball : (1 : computable_with_exp_bound K fun _ : σ => m + 1) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p
    (fun _ : σ => m + 1) K ω 0 := by
  refine mem_closed_sublevel_iff.2 fun a ha => ?_
  rw [← C_1, C_apply] at ha
  rw [Finset.mem_singleton.1 (support_monomial_subset ha)]
  simp [field_extension_degree]

private theorem weight_set_power {Q : computable_with_exp_bound K fun _ : σ => m + 1} {a : ℝ}
    (hQ : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : σ => m + 1) K ω a)
    (n : ℕ) : Q ^ n ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : σ => m + 1) K ω (n * a) := by
  induction n with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul]
    exact one_in_norm_ball
  | succ n ih =>
    rw [pow_succ]
    have h := mul_mem_valuation_set_graded_ideal_witt_constructions_2 ih hQ
    have e : (n : ℝ) * a + a = ((n + 1 : ℕ) : ℝ) * a := by push_cast; ring
    rwa [e] at h

private theorem norm_ball_product_sum {ι : Type} (s : Finset ι) (f : ι → computable_with_exp_bound K fun _ : σ => m + 1)
    (a : ι → ℝ)
    (h : ∀ i ∈ s, f i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : σ => m + 1) K ω (a i)) :
    ∏ i ∈ s, f i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : σ => m + 1) K ω (∑ i ∈ s, a i) := by
  classical
  revert h
  refine Finset.induction_on s ?_ ?_
  · intro _
    rw [Finset.prod_empty, Finset.sum_empty]
    exact one_in_norm_ball
  · intro i s hi ih h
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact mul_mem_valuation_set_graded_ideal_witt_constructions_2 (h i (Finset.mem_insert_self i s))
        (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end degrees

private theorem monomial_weight_bound {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {m d : ℕ} {ι : Type}
    (ω : ι × Fin d → ℝ) (u v : ι) (T κ : ℕ) {b : ℝ}
    (hb : ∑ i : Fin d, ((T : ℝ) * ω (u, i) + κ * ω (v, i)) ≤ b) :
    map_stab p (fun _ : ι × Fin d => m + 1) K (∏ i : Fin d, X (u, i) ^ T * X (v, i) ^ κ) ∈
      weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι × Fin d => m + 1) K ω b := by
  rw [map_prod]
  have h := norm_ball_product_sum (p := p) (K := K) (m := m) (ω := ω) Finset.univ
    (fun i : Fin d => map_stab p (fun _ : ι × Fin d => m + 1) K (X (u, i) ^ T * X (v, i) ^ κ))
    (fun i => (T : ℝ) * ω (u, i) + κ * ω (v, i)) fun i _ => by
      rw [map_mul, map_pow, map_pow]
      exact mul_mem_valuation_set_graded_ideal_witt_constructions_2 (weight_set_power (valuation_bound_membership _ le_rfl) T)
          (weight_set_power (valuation_bound_membership _ le_rfl) κ)
  exact mem_closed_sublevel_iff.2 fun x hx => (mem_closed_sublevel_iff.1 h x hx).trans hb

section lattice_bounds_conjunction
variable (N q d t u : ℕ)

theorem recursive_sequence_equality : ∀ j, recursive_degree_bound_height_and_lattice_definitions_3 d (composite_bound_function_witt_vector_filtration_2 N q d t) (step_increment_witt_vector_filtration_2 N q d t u) j = recursive_sequence_bound_witt_vector_filtration_2 N q d t u j
  | 0 => rfl
  | 1 => rfl
  | j + 2 => by
    rw [recursive_degree_bound_height_and_lattice_definitions_3, recursive_sequence_bound_witt_vector_filtration_2, recursive_sequence_equality (j + 1)]
    rfl

theorem lower_bound_on_key_parameter : 1 ≤ grand_bound_to_the_eight N q d t u := by
  unfold grand_bound_to_the_eight
  exact Nat.one_le_pow _ _ (by omega)

private theorem triple_inequality_on_parameters (hd : 1 ≤ d) :
    N * (scaled_offset N q t + offset_bound_height_and_lattice_definitions N q) ≤ quadratic_form_height_and_lattice_definitions N q d t ∧ d * N ≤ quadratic_form_height_and_lattice_definitions N q d t ∧ 1 ≤ scaled_offset N q t + offset_bound_height_and_lattice_definitions N q := by
  have hs : 1 ≤ offset_bound_height_and_lattice_definitions N q := by unfold offset_bound_height_and_lattice_definitions; omega
  refine ⟨?_, ?_, by omega⟩
  swap
  · have a2 : d * N ≤ d * N ^ 2 := Nat.mul_le_mul_left d (Nat.le_self_pow (by norm_num) N)
    have a3 : d * N ^ 2 * 1 ≤ d * N ^ 2 * (2 * (scaled_offset N q t + offset_bound_height_and_lattice_definitions N q)) :=
        Nat.mul_le_mul_left _ (by omega)
    have e : d * N ^ 2 * (2 * (scaled_offset N q t + offset_bound_height_and_lattice_definitions N q)) =
        2 * d * N ^ 2 * (scaled_offset N q t + offset_bound_height_and_lattice_definitions N q) := by ring
    unfold quadratic_form_height_and_lattice_definitions
    omega
  unfold quadratic_form_height_and_lattice_definitions
  have h1 : N ≤ 2 * d * N ^ 2 := by
    rcases Nat.eq_zero_or_pos N with h | h
    · simp [h]
    · nlinarith
  have := Nat.mul_le_mul_right (scaled_offset N q t + offset_bound_height_and_lattice_definitions N q) h1
  omega

theorem nonnegativity_of_weighted_sum_witt_vector_filtration_2 (hd : 1 ≤ d) (c : Fin d → Fin N → ℝ) (h' : ℝ)
    (hc : ∀ ρ i, -(2 * d * N : ℝ) ≤ c ρ i ∧ c ρ i ≤ 1) (hh : 0 ≤ h') (x : index_type_injections N q d) :
    0 ≤ node_weight_assignment N q d t c h' x := by
  obtain ⟨hA, h_val_nonneg, hls⟩ := triple_inequality_on_parameters N q d t hd
  have hA' : (N : ℝ) * (scaled_offset N q t + offset_bound_height_and_lattice_definitions N q) ≤ quadratic_form_height_and_lattice_definitions N q d t := by exact_mod_cast hA
  have h_lift_kahler_eq : (d : ℝ) * N ≤ quadratic_form_height_and_lattice_definitions N q d t := by exact_mod_cast h_val_nonneg
  have h_bound_9 : (1 : ℝ) ≤ scaled_offset N q t + offset_bound_height_and_lattice_definitions N q := by exact_mod_cast hls
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have valuation_bound_submodule_2 : (0 : ℝ) ≤ N := by positivity
  have he : (0 : ℝ) ≤ 1 / (2 * scaled_product_param N q d t) := by positivity
  have hl : (0 : ℝ) ≤ scaled_offset N q t := by positivity
  have hs : (0 : ℝ) ≤ offset_bound_height_and_lattice_definitions N q := by positivity
  rcases x with _ | _ | ⟨ρ, i, b⟩ | ρ | _ | _ | _ | k
  · simp only [node_weight_assignment]; norm_num
  · simp only [node_weight_assignment]; positivity
  · simp only [node_weight_assignment]
    have h1 := (hc ρ i).1
    have h2 : (2 * d * N : ℝ) ≤ 2 * quadratic_form_height_and_lattice_definitions N q d t := by nlinarith
    linarith
  · simp only [node_weight_assignment]
    have hsum : ∑ i, c ρ i ≤ N := by
      calc ∑ i, c ρ i ≤ ∑ _i : Fin N, (1 : ℝ) := Finset.sum_le_sum fun i _ => (hc ρ i).2
        _ = N := by simp
    have h1 : (scaled_offset N q t : ℝ) * ∑ i, c ρ i ≤ scaled_offset N q t * N := mul_le_mul_of_nonneg_left hsum hl
    nlinarith
  · simp only [node_weight_assignment]; positivity
  · simp only [node_weight_assignment]; positivity
  · simp only [node_weight_assignment]; positivity
  · fin_cases k <;> simp [node_weight_assignment] <;> positivity

end lattice_bounds_conjunction

theorem polynomial_membership_in_ideal (hR : frobenius_constant_coeff_ideal_membership_witt_vector_filtration_2) (p : ℕ) [Fact p.Prime] (N q d t u : ℕ) (R : Type)
    [CommRing R]
    (σ : Fin d → (R →+* WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))) (B : Fin q → Matrix (Fin N) (Fin N) R)
    (h_lift_growth_bound : Fin d → Fin q)
    (M M₀ : ℤ) (pair_element : ℕ) (j₁ j₂ : Fin N) (i : Fin d) :
    map_stab p (fun _ : index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
             (X (index_type_injections.var_six, i) * X (index_type_injections.a, i) + X (index_type_injections.var_seven, i) * X (index_type_injections.var_four, i) - C (M₀ : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) ∈
      evaluation_submodule_bounded_height_framework p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (squared_base_times_linear_param N q t + 1) (grand_bound_to_the_eight N q d t u)
        (eval_witt_vector_polynomial_map p N q d t σ B h_lift_growth_bound M M₀ pair_element j₁ j₂ (squared_base_times_linear_param N q t + 1)) := by
  have h := hR N q d t u p R σ B h_lift_growth_bound M M₀ pair_element j₁ j₂ (.inr (.inr (.inr (.inr 3)))) i
      (lower_bound_on_key_parameter N q d t u)
  have hx : define_auxiliary_polynomial_witt_vector_filtration_2 N q d t R B h_lift_growth_bound M M₀ pair_element j₁ j₂ (.inr (.inr (.inr (.inr 3)))) =
      X index_type_injections.var_six * X index_type_injections.a + X index_type_injections.var_seven * X index_type_injections.var_four - C (M₀ : R) := rfl
  rw [hx] at h
  simpa only [map_sub, map_add, map_mul, rename_X, map_X, rename_C, map_C, RingHom.coe_comp,
      Function.comp_apply,
    map_intCast] using h

theorem main_hypothesis_chain_c_step : main_hypothesis_chain_c := by
  intro hS hC h_root_intro hR N q d t u hN hd p _ hp R _ σ B h_lift_growth_bound M M₀ pair_element j₁ j₂ j_eq_j_prime hj hM h_continuous_bound det_bound_divisibility c h' hc hh
  obtain ⟨h, δ, h_last, hF⟩ := hS N q d t u hN hd p hp R σ B h_lift_growth_bound M M₀ pair_element j₁ j₂ j_eq_j_prime hj hM h_continuous_bound det_bound_divisibility c
      h' hc hh
  obtain ⟨degree_le_x, hk⟩ := h_root_intro N q d t u hN hd
  have hwa : node_weight_assignment N q d t c h' index_type_injections.a = (1 + 1 / (4 * d)) * h' := rfl
  have hwc : node_weight_assignment N q d t c h' index_type_injections.var_four = (1 + 1 / (4 * d)) * h' := rfl
  have h_energy_bound : node_weight_assignment N q d t c h' index_type_injections.constant_1 =
      (2 * quadratic_form_height_and_lattice_definitions N q d t + 1 / (2 * scaled_product_param N q d t)) * scaled_product_param N q d t + 2 * quadratic_form_height_and_lattice_definitions N q d t := rfl
  have h_weight_eq : node_weight_assignment N q d t c h' index_type_injections.g = N := rfl
  obtain ⟨ex, hex⟩ := hC p (index_type_injections N q d) (variable_type_height_and_lattice_definitions N q d) d (squared_base_times_linear_param N q t) (grand_bound_to_the_eight N q d t u)
    (half_degree_bound N q d t u) (composite_bound_function_witt_vector_filtration_2 N q d t) (d * (cubic_expansion_param N q d t + composite_bound_function_witt_vector_filtration_2 N q d t))
    (eval_witt_vector_polynomial_map p N q d t σ B h_lift_growth_bound M M₀ pair_element j₁ j₂ (squared_base_times_linear_param N q t + 1)) select_variable_index (node_weight_assignment N q d t c h')
        (weighted_sum_sequence N q d t u h')
    (secondary_sequence_with_step N q d t u) (step_increment_witt_vector_filtration_2 N q d t u) index_type_injections.a index_type_injections.var_four index_type_injections.var_six index_type_injections.var_seven M₀ (witt_product_of_frobenius_powers p N q d t)
    (d * (cubic_expansion_param N q d t * ((2 * quadratic_form_height_and_lattice_definitions N q d t + 1 / (2 * scaled_product_param N q d t)) * scaled_product_param N q d t + 2 * quadratic_form_height_and_lattice_definitions N q d t) +
      composite_bound_function_witt_vector_filtration_2 N q d t * N)) h δ hd (by simp [index_type_injections.a, index_type_injections.var_four, index_type_injections.one_2]) h_continuous_bound
    (nonnegativity_of_weighted_sum_witt_vector_filtration_2 N q d t hd c h' hc hh)
    (fun j hj1 _ => by
      obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      refine ⟨rfl, rfl, ?_⟩
      rw [hwa, hwc, max_self, recursive_sequence_equality]
      exact le_rfl)
    (by rw [recursive_sequence_equality]; exact degree_le_x) hk
    (fun i => polynomial_membership_in_ideal hR p N q d t u R σ B h_lift_growth_bound M M₀ pair_element j₁ j₂ i) h_last
    (monomial_weight_bound _ _ _ _ _ (by
      simp only [Pi.one_apply, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
      push_cast
      exact le_rfl))
    (monomial_weight_bound _ _ _ _ _ (by
      simp only [h_energy_bound, h_weight_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact le_rfl))
    hF
  refine ⟨ex, ?_⟩
  rw [Finset.prod_mul_distrib, map_mul]
  exact hex

end multivariate_polynomial_homogeneous.polynomial_system_degree_bounds.witt_vector_filtration_2
