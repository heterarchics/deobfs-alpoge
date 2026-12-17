import Proofs.abelian_variety_heights
import Proofs.valuation_height_bounds_6
set_option autoImplicit false

open theta_abelian_variety_heights Matrix in
theorem theta_abelian_variety_heights.P.main_result_four_hypotheses (growack_function_properties_holds : theta_abelian_variety_heights.growack_function_properties) (hk : theta_abelian_variety_heights.tensor_extension_with_matrix_compatibility) (r_log_bound : theta_abelian_variety_heights.height_inequality_from_valuation_bound_theta_abelian_variety_heights) (rational_theta_series : theta_abelian_variety_heights.existence_filter_structure) : theta_abelian_variety_heights.height_nonneg_seminorm_bound := by
  classical
  intro ι T D _ _ _ k R β x ξ τ M H ⟨u, r, F, G, hH, nz, hy⟩
  have c0 : 0 ≤ ht (co F G) := (hk _ _ (co F G) (co F G)).1
  refine ⟨c0.trans hH, fun m a => ?_⟩
  obtain ⟨Δ, delta_ne_zero, -, hΔ⟩ := rational_theta_series ι ι (Fin r) R 4 β F G (by have := M.le.1; omega) nz
  obtain ⟨o, n, t, n0, nR, h1, h2⟩ := M.tor.explicit_5x5_matrix
  have l1 : n ≤ iterated_power_tower_bounded_height_finiteness 2 R := nR.trans ((Nat.le_add_right _ _).trans (growack_function_properties_holds.2.1 2 R))
  have sum_type_cardinality_bound : iterated_power_tower_bounded_height_finiteness 2 R ≤ iterated_power_tower_bounded_height_finiteness 3 R := growack_function_properties_holds.1 2 3 R R (by omega) le_rfl
  generalize iterated_power_tower_bounded_height_finiteness 2 R = N at hΔ l1 sum_type_cardinality_bound
  generalize iterated_power_tower_bounded_height_finiteness 3 R = N' at sum_type_cardinality_bound ⊢
  obtain ⟨l, hl⟩ : ∃ l, u (Pi.single o 1) l ≠ 0 := Function.ne_iff.1 ((LinearEquiv.map_ne_zero_iff u).2 fun e => by simpa using congrFun e o)
  have coeff_of_finset_monomial_sum_outside : co F G ≠ 0 := fun e => one_ne_zero (congrFun e none)
  refine uniform_intertwining_mod_n.le_of_le_default n0 l1 sum_type_cardinality_bound c0 hH (r_log_bound _ _ _ _ (co F G) (co F G) (Δ * (n * u (Pi.single o 1) l) ^ 3) 3 N (n ^ 3 * N)
    (mul_ne_zero delta_ne_zero (pow_ne_zero 3 (mul_ne_zero (Nat.cast_ne_zero.2 n0.ne') hl))) coeff_of_finset_monomial_sum_outside coeff_of_finset_monomial_sum_outside (mul_pos (pow_pos n0 3) (n0.trans_le l1)) fun v => ?_)
  have m0 : ∀ {α : Type} (y : α → Q), 0 ≤ valuation_subring_not_mem_iff v y := fun y => Real.iSup_nonneg fun _ => v.nonneg _
  have kronecker_delta_index : ∀ C, 0 ≤ wt v C := fun C => by unfold wt; split_ifs <;> positivity
  have trivial_type_class : 0 ≤ wt v N * valuation_subring_not_mem_iff v (co F G) ^ N := mul_nonneg (kronecker_delta_index N) (pow_nonneg (m0 _) N)
  have nat_index_eq := uniform_intertwining_mod_n.orbit_action (fun b => valuation_subring_not_mem_iff v (u (ξ b))) (v Δ) _ (fun _ => m0 _) (v.nonneg Δ) trivial_type_class
    (fun b => ((M.tor.fin b).image fun y => valuation_subring_not_mem_iff v (u y)).subset (by rintro _ ⟨j, rfl⟩; exact ⟨_, ⟨j, rfl⟩, rfl⟩)) fun b => by
      by_cases e : u (ξ b) = 0
      · have : valuation_subring_not_mem_iff v (u (ξ b)) = 0 := by rw [e]; simp [valuation_subring_not_mem_iff]
        show v Δ * valuation_subring_not_mem_iff v (u (ξ b)) ^ 4 ≤ _
        rw [this, zero_pow (by norm_num),     mul_zero]
        exact mul_nonneg trivial_type_class (m0 _)
      · have := (hΔ v).2 _ e (hy b).1
        rwa [(hy b).2] at this
  have period_matrix_col0 : wt v (n ^ 3 * N) = wt v n ^ 3 * wt v N := by unfold wt; split_ifs <;> simp
  have c1 : 1 ≤ valuation_subring_not_mem_iff v (co F G) := Finite.le_ciSup_of_le none (map_one v).ge
  have tau_le_W : 0 ≤ wt v n ^ 3 * (wt v N * valuation_subring_not_mem_iff v (co F G) ^ N) := mul_nonneg (pow_nonneg (kronecker_delta_index n) 3) trivial_type_class
  rw [period_matrix_col0, mul_assoc (wt v n ^ 3)]
  refine le_trans (uniform_intertwining_mod_n.val_sup_cubic_bound v _ _ _ tau_le_W fun p => ?_) (le_mul_of_one_le_right tau_le_W c1)
  obtain ⟨b, h_q_4, h_36, e⟩ := h1 (a p.1) p.2
  obtain ⟨ζ, hζ, e1, e2⟩ := h2 b
  show _ * v (ξ (a p.1) p.2) ^ 3 ≤ _
  rw [e, map_mul v h_q_4, uniform_intertwining_mod_n.exists_root_extending_independent_tuple v h_36, one_mul]
  have := uniform_intertwining_mod_n.one_2 v n0 u o l (fun j => ξ (b + t j)) ζ (ξ b o) Δ _ hζ e1 e2 fun j => nat_index_eq (b + t j)
  first | exact this | (unfold wt; convert this)
