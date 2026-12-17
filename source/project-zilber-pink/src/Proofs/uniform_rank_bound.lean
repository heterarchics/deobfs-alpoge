import Proofs.rational_root_height_bound
import Proofs.bounded_integral_element_algebra

set_option autoImplicit false
namespace fast_growing_bounds_algebraic.K.bounded_integral_element_bounds
open Module IntermediateField

theorem exists_uniform_rank_bound (bounded_complex_number_property_holds_root_norm_and_integrality : bounded_complex_number) {R : ℕ} (tower_one_lower_bound : 4 ≤ R) : ∃ c, OpSubgroupStructure R 20 c ∧ ∀ (σ τ : Type) [Fintype σ] [Fintype τ] (x : σ → ℂ) (z : τ → ℂ) k η,
    Fintype.card σ ≤ R → Fintype.card τ ≤ R → lattice_reindexing_linear_maps k η x → triangular_group_structure ℂ R x z → ∀ c' ≥ c, ∃ k', k ≤ k' ∧ finrank ℚ k' ≤ c' * finrank ℚ k ∧
      lattice_reindexing_linear_maps k' (c' * (η + 1)) z := by
  obtain ⟨-, d, product_sum_eval, -⟩ := index_type_constructor bounded_complex_number_property_holds_root_norm_and_integrality tower_one_lower_bound (root_set_finite_in_char_zero R).toFinset fun z => (root_set_finite_in_char_zero R).mem_toFinset.1
  obtain ⟨K, d, f, m⟩ : ∃ K : IntermediateField ℚ ℂ, OpSubgroupStructure R 6 (finrank ℚ K) ∧ FiniteDimensional ℚ K ∧ ∀ z, vanishing_ideal_cone_geometry R z → z ∈ K :=
    ⟨_, d, product_sum_eval.to_finiteDimensional, fun z a => subset_adjoin _ _ ((root_set_finite_in_char_zero R).mem_toFinset.2 a)⟩
  have r : OpSubgroupStructure R 0 R := ⟨tower_one_lower_bound, le_rfl⟩
  have t : OpSubgroupStructure R 0 2 := r.of_exists_and_bound (by omega)
  have o := r.add (t.of_exists_and_bound one_le_two)
  have height_bound_implications : 1 ≤ (R + 1) ^ (R + 1) * (R.factorial * (R + 1)) := Nat.succ_le_of_lt (by positivity)
  refine ⟨_, (((d.mul (r.pow r)).add ((t.mul ((o.pow o).mul (r.bounded_factorial_instance.mul o))).pow r)).add (r.mul r)).mono (by omega),
    fun σ τ _ _ x z k η n n' ⟨_, eta_pos, s, s0, hs⟩ scaling_factor_existence c l => ?_⟩
  have e1 : 1 ≤ Real.exp η ^ R := one_le_pow₀ (Real.one_le_exp eta_pos)
  obtain ⟨k', a, b, g, s', s1, w⟩ := cons_zero_extend (k := k ⊔ K) (h := ((R + 1) ^ (R + 1) * (R.factorial * (R + 1)) : ℕ) * Real.exp η ^ R) (by omega) n'
    (one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.2 height_bound_implications) e1) z fun j => by
      obtain ⟨P, ⟨p, q⟩, e, u, e'⟩ := scaling_factor_existence (j, ())
      obtain ⟨Q, q_bracket_bound, pm_identity, ev_negation_identity⟩ := teichm_ller_lift (ι := σ × Unit) (k := k ⊔ K) (h := (R.factorial * (R + 1) : ℕ)) (P := P) p (r := R.factorial)
        (v := fun i => x i.1) (fun i => ⟨mul_mem ((k ⊔ K).natCast_mem _) ((le_sup_right : K ≤ k ⊔ K) (m _ (q i))), (bounded_complex_number_property_holds_root_norm_and_integrality R _ (q i)).2.2.2.2.1, fun θ => by
          rw [map_mul, map_natCast, norm_mul, Complex.norm_natCast, Nat.cast_mul, Nat.cast_succ]
          exact mul_le_mul_of_nonneg_left (bounded_complex_number_property_holds_root_norm_and_integrality R _ ((bounded_complex_number_property_holds_root_norm_and_integrality R _ (q i)).2.2.2.1 θ)).1 (Nat.cast_nonneg _)⟩)
        (mul_one s ▸ bounded_integral_element_diophantine_approximation_valuation_3.mono (hs none) le_sup_left le_rfl) fun i => bounded_integral_element_diophantine_approximation_valuation_3.mono (hs (some i.1)) le_sup_left le_rfl
      refine ⟨Q, fun y => mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.2 R.factorial_ne_zero) (pow_ne_zero R s0)) e'
        ((ev_negation_identity u).symm.trans (by rw [y, Polynomial.eval_zero])), q_bracket_bound, fun i => (pm_identity i).mono le_rfl ?_, (ev_negation_identity _).trans (mul_eq_zero_of_right _ e)⟩
      rw [← mul_assoc, ← Nat.cast_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Nat.mul_le_mul_right _ ((support_function_set (ι := σ × Unit ⊕ Unit) p).trans
        (Nat.pow_le_pow_right R.succ_pos (by simpa using n))))) (zero_le_one.trans e1)
  refine ⟨k', le_sup_left.trans a, g.trans ((Nat.mul_le_mul_right _ (finrank_sup_le k K)).trans ?_), b, by positivity, s', s1,
    fun i => (w i).mono le_rfl ?_⟩
  · rw [mul_assoc, mul_comm]; exact Nat.mul_le_mul_right _ (by omega)
  · generalize (R + 1) ^ (R + 1) * (R.factorial * (R + 1)) = N at l
    rw [← mul_assoc, mul_pow, ← pow_mul, ← Real.exp_nat_mul, mul_add, mul_one, add_comm, Real.exp_add]
    refine mul_le_mul (le_trans ?_ ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp c)))
      (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (by omega)) eta_pos)) (Real.exp_pos _).le (Real.exp_pos _).le
    exact_mod_cast (by omega : (2 * N) ^ R ≤ c)

theorem from_height_bound_thue_siegel (bounded_complex_number_property_holds_root_norm_and_integrality : bounded_complex_number) : solution_set_linear_encoding := fun σ τ _ _ R x z k η tower_one_lower_bound n n' h r =>
  have tower_one_lower_bound : 65536 ≤ R := tower_one_lower_bound
  (exists_uniform_rank_bound bounded_complex_number_property_holds_root_norm_and_integrality (R := R) (by omega)).elim fun _ c => c.2 σ τ x z k η n n' h r _ (c.1.fin (by omega))

end fast_growing_bounds_algebraic.K.bounded_integral_element_bounds
