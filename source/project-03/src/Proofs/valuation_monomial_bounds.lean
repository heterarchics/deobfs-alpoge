module
public import Proofs.witt_vector_eval_construction
public import Proofs.witt_vector_valuation_rename

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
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

private theorem one_in_valuation_set : (1 : computable_with_exp_bound K fun _ : σ => m + 1) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : σ => m + 1) K ω 0 := by
  refine mem_closed_sublevel_iff.2 fun a ha => ?_
  rw [← C_1, C_apply] at ha
  rw [Finset.mem_singleton.1 (support_monomial_subset ha)]
  simp [field_extension_degree]

private theorem weight_set_power {Q : computable_with_exp_bound K fun _ : σ => m + 1} {a : ℝ} (hQ : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : σ => m + 1) K ω a)
    (n : ℕ) : Q ^ n ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : σ => m + 1) K ω (n * a) := by
  induction n with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul]
    exact one_in_valuation_set
  | succ n ih =>
    rw [pow_succ]
    have h := norm_set_mul ih hQ
    have e : (n : ℝ) * a + a = ((n + 1 : ℕ) : ℝ) * a := by push_cast; ring
    rwa [e] at h

private theorem valuation_product_rule_height_and_lattice_definitions {ι : Type} (s : Finset ι) (f : ι → computable_with_exp_bound K fun _ : σ => m + 1) (a : ι → ℝ)
    (h : ∀ i ∈ s, f i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : σ => m + 1) K ω (a i)) :
    ∏ i ∈ s, f i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : σ => m + 1) K ω (∑ i ∈ s, a i) := by
  classical
  revert h
  refine Finset.induction_on s ?_ ?_
  · intro _
    rw [Finset.prod_empty, Finset.sum_empty]
    exact one_in_valuation_set
  · intro i s hi ih h
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact norm_set_mul (h i (Finset.mem_insert_self i s)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end degrees

private theorem valuation_monomial_bound_height_and_lattice_definitions {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {m d : ℕ} {ι : Type}
    (ω : ι × Fin d → ℝ) (u v : ι) (T κ : ℕ) {b : ℝ}
    (hb : ∑ i : Fin d, ((T : ℝ) * ω (u, i) + κ * ω (v, i)) ≤ b) :
    map_stab p (fun _ : ι × Fin d => m + 1) K (∏ i : Fin d, X (u, i) ^ T * X (v, i) ^ κ) ∈
      weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι × Fin d => m + 1) K ω b := by
  rw [map_prod]
  have h := valuation_product_rule_height_and_lattice_definitions (p := p) (K := K) (m := m) (ω := ω) Finset.univ
    (fun i : Fin d => map_stab p (fun _ : ι × Fin d => m + 1) K (X (u, i) ^ T * X (v, i) ^ κ))
    (fun i => (T : ℝ) * ω (u, i) + κ * ω (v, i)) fun i _ => by
      rw [map_mul, map_pow, map_pow]
      exact norm_set_mul (weight_set_power (valuation_bound_membership _ le_rfl) T) (weight_set_power (valuation_bound_membership _ le_rfl) κ)
  exact mem_closed_sublevel_iff.2 fun x hx => (mem_closed_sublevel_iff.1 h x hx).trans hb

section lattice_bounds_conjunction
variable (N q d t u : ℕ)

theorem sequence_coincidence : ∀ j, recursive_degree_bound_height_and_lattice_definitions_3 d (auxiliary_degree_composition N q d t) (recurrence_term N q d t u) j = recursive_sequence_height_and_lattice_definitions N q d t u j
  | 0 => rfl
  | 1 => rfl
  | j + 2 => by
    rw [recursive_degree_bound_height_and_lattice_definitions_3, recursive_sequence_height_and_lattice_definitions, sequence_coincidence (j + 1)]
    rfl

theorem pos_height_and_lattice_definitions : 1 ≤ large_bound_to_eighth N q d t u := by
  unfold large_bound_to_eighth
  exact Nat.one_le_pow _ _ (by omega)

private theorem auxiliary_bounds_conjunction (hd : 1 ≤ d) :
    N * (scaled_offset N q t + offset_bound_height_and_lattice_definitions N q) ≤ quadratic_form_height_and_lattice_definitions N q d t ∧ d * N ≤ quadratic_form_height_and_lattice_definitions N q d t ∧ 1 ≤ scaled_offset N q t + offset_bound_height_and_lattice_definitions N q := by
  have hs : 1 ≤ offset_bound_height_and_lattice_definitions N q := by unfold offset_bound_height_and_lattice_definitions; omega
  refine ⟨?_, ?_, by omega⟩
  swap
  · have a2 : d * N ≤ d * N ^ 2 := Nat.mul_le_mul_left d (Nat.le_self_pow (by norm_num) N)
    have a3 : d * N ^ 2 * 1 ≤ d * N ^ 2 * (2 * (scaled_offset N q t + offset_bound_height_and_lattice_definitions N q)) := Nat.mul_le_mul_left _ (by omega)
    have e : d * N ^ 2 * (2 * (scaled_offset N q t + offset_bound_height_and_lattice_definitions N q)) = 2 * d * N ^ 2 * (scaled_offset N q t + offset_bound_height_and_lattice_definitions N q) := by ring
    unfold quadratic_form_height_and_lattice_definitions
    omega
  unfold quadratic_form_height_and_lattice_definitions
  have h1 : N ≤ 2 * d * N ^ 2 := by
    rcases Nat.eq_zero_or_pos N with h | h
    · simp [h]
    · nlinarith
  have := Nat.mul_le_mul_right (scaled_offset N q t + offset_bound_height_and_lattice_definitions N q) h1
  omega

theorem weight_function_nonneg_height_and_lattice_definitions (hd : 1 ≤ d) (c : Fin d → Fin N → ℝ) (h' : ℝ)
    (hc : ∀ ρ i, -(2 * d * N : ℝ) ≤ c ρ i ∧ c ρ i ≤ 1) (hh : 0 ≤ h') (x : case_sum_type N q d (squared_growth_rate_bound N t)) :
    0 ≤ case_split_real_bound N q d t c h' x := by
  obtain ⟨hA, h_val_nonneg, hls⟩ := auxiliary_bounds_conjunction N q d t hd
  have hA' : (N : ℝ) * (scaled_offset N q t + offset_bound_height_and_lattice_definitions N q) ≤ quadratic_form_height_and_lattice_definitions N q d t := by exact_mod_cast hA
  have h_lift_kahler_eq : (d : ℝ) * N ≤ quadratic_form_height_and_lattice_definitions N q d t := by exact_mod_cast h_val_nonneg
  have h_bound_11 : (1 : ℝ) ≤ scaled_offset N q t + offset_bound_height_and_lattice_definitions N q := by exact_mod_cast hls
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have valuation_bound_submodule_2 : (0 : ℝ) ≤ N := by positivity
  have he : (0 : ℝ) ≤ 1 / (2 * linear_in_d_bound N q d t) := by positivity
  have hl : (0 : ℝ) ≤ scaled_offset N q t := by positivity
  have hs : (0 : ℝ) ≤ offset_bound_height_and_lattice_definitions N q := by positivity
  rcases x with _ | _ | ⟨ρ, i, b⟩ | ρ | _ | _ | _ | k
  · simp only [case_split_real_bound]; norm_num
  · simp only [case_split_real_bound]; positivity
  · simp only [case_split_real_bound]
    have h1 := (hc ρ i).1
    have h2 : (2 * d * N : ℝ) ≤ 2 * quadratic_form_height_and_lattice_definitions N q d t := by nlinarith
    linarith
  · simp only [case_split_real_bound]
    have hsum : ∑ i, c ρ i ≤ N := by
      calc ∑ i, c ρ i ≤ ∑ _i : Fin N, (1 : ℝ) := Finset.sum_le_sum fun i _ => (hc ρ i).2
        _ = N := by simp
    have h1 : (scaled_offset N q t : ℝ) * ∑ i, c ρ i ≤ scaled_offset N q t * N := mul_le_mul_of_nonneg_left hsum hl
    nlinarith
  · simp only [case_split_real_bound]; positivity
  · simp only [case_split_real_bound]; positivity
  · simp only [case_split_real_bound]; positivity
  · fin_cases k <;> simp [case_split_real_bound] <;> positivity

end lattice_bounds_conjunction

theorem poly_in_ideal_membership (hR : frobenius_membership_statement) (p : ℕ) [Fact p.Prime] (N q d t u : ℕ) (R : Type) [CommRing R]
    (σ : Fin d → (R →+* WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))) (B : Fin q → Matrix (Fin N) (Fin N) R) (h_lift_growth_bound : Fin d → Fin q)
    (M M₀ : ℤ) (pair_element : ℕ) (j₁ j₂ : Fin N) (i : Fin d) :
    map_stab p (fun _ : case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
             (X (case_sum_type.Q_times_opaque_zero_le_J, i) * X (case_sum_type.a, i) + X (case_sum_type.var_seven, i) * X (case_sum_type.var_four, i) - C (M₀ : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) ∈
      evaluation_submodule_bounded_height_framework p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (power_of_four_bound N q t + 1) (large_bound_to_eighth N q d t u)
        (eval_matrix_witt_vector p N q d t σ B h_lift_growth_bound M M₀ pair_element j₁ j₂ (power_of_four_bound N q t + 1)) := by
  have h := hR N q d t u p R σ B h_lift_growth_bound M M₀ pair_element j₁ j₂ (.inr (.inr (.inr (.inr 3)))) i (pos_height_and_lattice_definitions N q d t u)
  have hx : parametrized_polynomial_family N q d t R B h_lift_growth_bound M M₀ pair_element j₁ j₂ (.inr (.inr (.inr (.inr 3)))) =
      X case_sum_type.Q_times_opaque_zero_le_J * X case_sum_type.a + X case_sum_type.var_seven * X case_sum_type.var_four - C (M₀ : R) := rfl
  rw [hx] at h
  simpa only [map_sub, map_add, map_mul, rename_X, map_X, rename_C, map_C, RingHom.coe_comp, Function.comp_apply,
    map_intCast] using h

theorem secondary_implication_chain_height_and_lattice_definitions_3 : secondary_implication_chain_height_and_lattice_definitions_2 := by
  intro hS hC h_root_intro hR N q d t u hN hd p _ hp R _ σ B h_lift_growth_bound M M₀ pair_element j₁ j₂ j_eq_j_prime hj hM h_continuous_bound det_bound_divisibility c h' hc hh
  obtain ⟨h, δ, h_last_2, hF⟩ := hS N q d t u hN hd p hp R σ B h_lift_growth_bound M M₀ pair_element j₁ j₂ j_eq_j_prime hj hM h_continuous_bound det_bound_divisibility c h' hc hh
  obtain ⟨degree_le_2, hk⟩ := h_root_intro N q d t u hN hd
  have hwa : case_split_real_bound N q d t c h' case_sum_type.a = (1 + 1 / (4 * d)) * h' := rfl
  have hwc : case_split_real_bound N q d t c h' case_sum_type.var_four = (1 + 1 / (4 * d)) * h' := rfl
  have h_energy_bound : case_split_real_bound N q d t c h' case_sum_type.constant_1 =
      (2 * quadratic_form_height_and_lattice_definitions N q d t + 1 / (2 * linear_in_d_bound N q d t)) * linear_in_d_bound N q d t + 2 * quadratic_form_height_and_lattice_definitions N q d t := rfl
  have h_weight_eq : case_split_real_bound N q d t c h' case_sum_type.g = N := rfl
  obtain ⟨ex, hex⟩ := hC p (case_sum_type N q d (squared_growth_rate_bound N t)) (variable_sum_type N q d (squared_growth_rate_bound N t)) d (power_of_four_bound N q t) (large_bound_to_eighth N q d t u)
    (half_of_bound N q d t u) (auxiliary_degree_composition N q d t) (d * (cubic_expression N q d t + auxiliary_degree_composition N q d t))
    (eval_matrix_witt_vector p N q d t σ B h_lift_growth_bound M M₀ pair_element j₁ j₂ (power_of_four_bound N q t + 1)) select_variable_by_index (case_split_real_bound N q d t c h') (recursive_real_sequence_height_and_lattice_definitions N q d t u h')
    (recursive_sequence_step N q d t u) (recurrence_term N q d t u) case_sum_type.a case_sum_type.var_four case_sum_type.Q_times_opaque_zero_le_J case_sum_type.var_seven M₀ (product_of_polynomials_height_and_lattice_definitions p N q d t)
    (d * (cubic_expression N q d t * ((2 * quadratic_form_height_and_lattice_definitions N q d t + 1 / (2 * linear_in_d_bound N q d t)) * linear_in_d_bound N q d t + 2 * quadratic_form_height_and_lattice_definitions N q d t) +
      auxiliary_degree_composition N q d t * N)) h δ hd (by simp [case_sum_type.a, case_sum_type.var_four, case_sum_type.one_2]) h_continuous_bound
    (weight_function_nonneg_height_and_lattice_definitions N q d t hd c h' hc hh)
    (fun j hj1 _ => by
      obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      refine ⟨rfl, rfl, ?_⟩
      rw [hwa, hwc, max_self, sequence_coincidence]
      exact le_rfl)
    (by rw [sequence_coincidence]; exact degree_le_2) hk
    (fun i => poly_in_ideal_membership hR p N q d t u R σ B h_lift_growth_bound M M₀ pair_element j₁ j₂ i) h_last_2
    (valuation_monomial_bound_height_and_lattice_definitions _ _ _ _ _ (by
      simp only [Pi.one_apply, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      exact le_rfl))
    (valuation_monomial_bound_height_and_lattice_definitions _ _ _ _ _ (by
      simp only [h_energy_bound, h_weight_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact le_rfl))
    hF
  refine ⟨ex, ?_⟩
  rw [Finset.prod_mul_distrib, map_mul]
  exact hex

end bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
