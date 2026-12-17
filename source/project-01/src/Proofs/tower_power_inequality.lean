import Proofs.abelian_variety_heights_2
set_option autoImplicit false

theorem theta_abelian_variety_heights.P.height_bound_setup.le_of_le_default {g x : ℕ} (h : g + 65536 ≤ x) : 16 ^ (8 * g) + (8 * g + 1) * ((8 * g + 1) * 4 ^ 2) ^ (8 * g) + 5 ≤ x ^ x ^ x ^ x ^ x := by
  have x0 : 0 < x := by omega
  have a : (8 * g + 1) * 4 ^ 2 ≤ x ^ 2 := by nlinarith
  have h1 : 16 ^ (8 * g) ≤ (x ^ 2) ^ (8 * g + 1) := (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (pow_pos x0 2) (Nat.le_succ _))
  have h2 : (8 * g + 1) * ((8 * g + 1) * 4 ^ 2) ^ (8 * g) ≤ (x ^ 2) ^ (8 * g + 1) := by
    rw [pow_succ' (x ^ 2)]
    exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left a _)
  have h3 : 5 ≤ (x ^ 2) ^ (8 * g + 1) := le_trans (by omega) (Nat.le_self_pow (Nat.succ_ne_zero _) _)
  have h4 := Nat.mul_le_mul_right ((x ^ 2) ^ (8 * g + 1)) (show 3 ≤ x by omega)
  have h5 : x * (x ^ 2) ^ (8 * g + 1) ≤ x ^ x ^ x ^ x ^ x := by
    rw [← pow_mul, ← pow_succ']
    exact Nat.pow_le_pow_right x0 (le_trans (by omega) (Nat.pow_le_pow_right x0 ((show 2 ≤ x by omega).trans (Nat.le_self_pow (pow_pos x0 x).ne' x))))
  generalize (8 * g + 1) * ((8 * g + 1) * 4 ^ 2) ^ (8 * g) = b at h2 ⊢
  generalize (x ^ 2) ^ (8 * g + 1) = y at h1 h2 h3 h4 h5
  generalize 16 ^ (8 * g) = c at h1 ⊢
  exact le_trans (by omega) (h4.trans h5)

theorem theta_abelian_variety_heights.P.base_iteration_existence_corollary (growack_function_properties_holds : theta_abelian_variety_heights.growack_function_properties) (injective_spanning_property_holds : theta_abelian_variety_heights.injective_spanning_property) (unified_property_quantifier_holds : theta_abelian_variety_heights.unified_property_via_partial_derivative_reduction) (differentiable_division_implies_base_property : theta_abelian_variety_heights.base_property_specialization) (main_implication_5 : theta_abelian_variety_heights.galois_equivariance_property_theta_abelian_variety_heights) : theta_abelian_variety_heights.base_iteration_existence := by
  intro K _ A m c s T _ x τ ρ p n
  obtain ⟨a1, a2, a3, a_le_t_minus_invR_times_J_with_Q⟩ := injective_spanning_property_holds _ _ _ _ _ _ s.ex_mem_degree_sum T x τ ρ p
  obtain ⟨t1, t2, bound_on_bind_one_pow_height_bound_parameters, o, l, t, integral_operator_analytic, l1, symplectic_action_implies_matrix_en⟩ := (main_implication_5 _ _ _ _ _ _ s.ex_mem_degree_sum s.k fun γ N h => (s.law γ N h).imp fun _ h => ⟨h.1, h.2.1, trivial⟩).1
  have b := ((height_bound_setup.le_of_le_default (g := A.dim) le_rfl).trans (Nat.self_le_factorial _)).trans
    ((growack_function_properties_holds.2.2.1 0 _ _ (growack_function_properties_holds.2.1 0 _)).trans (growack_function_properties_holds.2.2.2.2.1 _ (by decide) _ (Nat.pos_of_ne_zero n)))
  have e : Fintype.card ((Fin (8 * A.dim) → Fin 4) × (Fin (8 * A.dim) → Fin 4)) = 16 ^ (8 * A.dim) := by
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    exact (mul_pow 4 4 _).symm
  exact ⟨s.fd.1, ⟨(congrArg (· + _ + 5) e).trans_le b, Nat.mul_pos (Nat.succ_pos _) (pow_pos (Nat.mul_pos (Nat.succ_pos _) (by decide)) _),
    ((show 2 ≤ 16 by decide).trans (Nat.le_self_pow (Nat.mul_ne_zero (by decide) n) 16)).trans_eq e.symm⟩, a1, a2, a3, a_le_t_minus_invR_times_J_with_Q, unified_property_quantifier_holds _ _ _ _ _ _ s.ex_mem_degree_sum T x τ ρ p,
    differentiable_division_implies_base_property _ _ _ _ _ _ s.ex_mem_degree_sum T x τ ρ p, t1, t2, bound_on_bind_one_pow_height_bound_parameters, o, l, t, integral_operator_analytic, l1.trans (((Nat.le_add_right _ _).trans (Nat.le_add_right _ 5)).trans b), symplectic_action_implies_matrix_en⟩
