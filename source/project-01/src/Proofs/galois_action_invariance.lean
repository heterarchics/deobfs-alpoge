import Proofs.abelian_variety_heights
import Proofs.nonarch_valuation_bounds
set_option autoImplicit false

namespace theta_abelian_variety_heights.P.valuation_bounds_and_convergence_compatibility
open Matrix
variable {ι T G : Type} [Fintype ι] [AddCommGroup T] [AddCommGroup G] {x : T → ι → Q} {L : arithmetic_geometry_heights ι}
theorem curry_pair (c : additive_characteroid_structure x L) (φ : G →+ T) : additive_characteroid_structure (fun a => x (φ a)) L := ⟨fun _ => c.ne _, fun a b => by
  rw [map_add, map_sub]
  exact c.add _ _⟩
theorem cons_bit (c : additive_characteroid_structure x L) (s : Q →+* Q) : additive_characteroid_structure (fun a => s ∘ x a) (L.map s) := ⟨fun a e => c.ne a (funext fun i => (map_eq_zero s).1 (congrFun e i)), fun a b => by
  obtain ⟨r, poly_f, e⟩ := c.add a b
  refine ⟨s r, (map_ne_zero s).2 poly_f, funext fun p => ?_⟩
  have u : to_function (product_powers 2 (s ∘ x a)) (product_powers 2 (s ∘ x b)) = s ∘ to_function (product_powers 2 (x a)) (product_powers 2 (x b)) := funext fun w => by simp only [to_function, product_powers, Function.comp_apply, map_mul, map_prod]
  refine (congrArg (fun z => (L.map s *ᵥ z) p) u).trans ((RingHom.map_mulVec s L _ p).symm.trans ((congrArg s (congrFun e p)).trans ?_))
  simp only [to_function, Pi.smul_apply, smul_eq_mul, Function.comp_apply, map_mul]⟩
theorem hermitian_norm {k : irreducible_bounded_degree} {z : ι → Q} (n : z ≠ 0) (h : CompatibleResidueMapClass k z) : ∃ y o, closure_under_ops_analytic_closure_operations k y ∧ sieve_parameter_conditions z y ∧ y o = 1 := by
  obtain ⟨y, i, c, c0, rfl⟩ := h
  obtain ⟨o, u⟩ := Function.ne_iff.1 (right_ne_zero_of_smul n)
  exact ⟨(y o)⁻¹ • y, o, fun l => mul_mem (inv_mem (i o)) (i l), ⟨c * y o, mul_ne_zero c0 u, by rw [smul_smul, mul_inv_cancel_right₀ u]⟩, inv_mul_cancel₀ u⟩
theorem hb (hk : tensor_extension_with_matrix_compatibility) {y : ι → Q} {o : ι} (e : y o = 1) (s : Q →+* Q) : ht (one_2 (to_function y (s ∘ y))) ≤ 2 * ht y := by
  have e' : (s ∘ y) o = 1 := (congrArg s e).trans (map_one s)
  refine ((hk _ _ (to_function y (s ∘ y)) _).2.2.2.2.2.1 fun j => .inr ?_).trans_eq ?_
  · cases j with
    | none => exact ⟨(o, o), 1, .one, ((one_mul _).trans ((congrArg₂ (· * ·) e e').trans (one_mul 1))).symm⟩
    | some j => exact ⟨j, 1, .one, (one_mul _).symm⟩
  · rw [(hk _ _ y (s ∘ y)).2.2.2.1 (Function.ne_iff.2 ⟨o, e.trans_ne one_ne_zero⟩) (Function.ne_iff.2 ⟨o, e'.trans_ne one_ne_zero⟩), (hk _ _ y y).2.2.1, two_mul]
theorem weight_function_sieve_bilinear_intersection_axioms (joint_vanishing_ideal : growack_function_properties) {c R : ℕ} (l : c + 5 ≤ R) : ∃ B : ℕ, 9 ≤ B ∧ iterated_power_tower_bounded_height_finiteness 1 R ≤ B ∧ iterated_power_tower_bounded_height_finiteness 1 (R * R) ≤ B ∧ iterated_power_tower_bounded_height_finiteness 3 R ≤ B ∧ ((2 * 1 + 1) ^ c * (2 * 1 + 1) ^ c) ^ 2 ≤ B ∧ B ^ 4 ≤ iterated_power_tower_bounded_height_finiteness 5 R := by
  obtain ⟨t1, t2, bound_on_bind_one_pow_height_bound_parameters, symplectic_action_implies_matrix_en, -⟩ := joint_vanishing_ideal
  have a := t2 3 R
  have b := t1 1 3 R R (by omega) le_rfl
  have r : R * R ≤ iterated_power_tower_bounded_height_finiteness 1 R := (sq R).ge.trans ((power_sum_product_bound (by omega) (Nat.le_mul_self R |>.trans' (by omega))).trans (bound_on_bind_one_pow_height_bound_parameters 0 R R ((Nat.le_add_right _ _).trans (t2 0 R))))
  have d := (t1 1 1 _ _ le_rfl r).trans (symplectic_action_implies_matrix_en 1 1 R)
  have e := (bound_on_bind_one_pow_height_bound_parameters 3 R _ le_rfl).trans (t1 4 5 R R (by omega) le_rfl)
  replace d : iterated_power_tower_bounded_height_finiteness 1 (R * R) ≤ iterated_power_tower_bounded_height_finiteness 3 R := d
  generalize iterated_power_tower_bounded_height_finiteness 3 R = A at a b d e
  generalize iterated_power_tower_bounded_height_finiteness 5 R = E at e
  generalize iterated_power_tower_bounded_height_finiteness 1 (R * R) = a₂ at d
  generalize iterated_power_tower_bounded_height_finiteness 1 R = a₁ at b
  have s : A ≤ A ^ A := Nat.le_self_pow (by omega) A
  exact ⟨A ^ A, le_trans (by omega) s, b.trans s, d.trans s, s, three_pow_2c_le_a_pow_a (by omega), (pow_mul A A 4).ge.trans ((power_sum_product_bound (by omega) (Nat.mul_le_mul_left A (by omega))).trans e)⟩
end theta_abelian_variety_heights.P.valuation_bounds_and_convergence_compatibility

open theta_abelian_variety_heights.P.valuation_bounds_and_convergence_compatibility Module Matrix in
theorem theta_abelian_variety_heights.P.main_theorem_galois_action_invariance (joint_vanishing_ideal : theta_abelian_variety_heights.growack_function_properties) (hk : theta_abelian_variety_heights.tensor_extension_with_matrix_compatibility) (ql : theta_abelian_variety_heights.frobenius_degree_bound) (bound_span : theta_abelian_variety_heights.finite_zero_set_witness) (opaque_theorem_10 : theta_abelian_variety_heights.bilinear_orthogonality_extension) (orbit_set_is_closed : theta_abelian_variety_heights.transcendence_conditions) (sep : theta_abelian_variety_heights.polynomial_root_separation_bound_number_theoretic_transfer) (ex_mem_degree_sum : theta_abelian_variety_heights.exists_reduction_family) (main_result_54 : theta_abelian_variety_heights.approximation_height_bound_theta_abelian_variety_heights) (partition_of_unity_cell_measure_stabilizer : theta_abelian_variety_heights.valuation_bound_condition_theta_abelian_variety_heights) : theta_abelian_variety_heights.galois_action_invariance := by
  intro ι T D _ _ _ k R β x ξ τ m K G _ ρ ψ S t H i t0 j h
  obtain ⟨L, E, e, approx_zero_diophantine_approximation_main_3, b⟩ := ex_mem_degree_sum ι T D k R β x ξ τ m
  obtain ⟨⟨-, field_extension_valuation_closure⟩, existence_of_t_and_pi⟩ := main_result_54 ι T D k R β x ξ τ m L E e
  have g := partition_of_unity_cell_measure_stabilizer ι T D k R β x ξ τ m L E e
  have c := e.box_set
  have shifted_cl_index : Fintype.card ι + 5 ≤ R := (Nat.add_le_add_right (Nat.le_add_right _ β) 5).trans m.le.1
  have fd := m.fd
  have H0 : 0 ≤ H := (hk _ Unit _ 0).1.trans (j 0 Fin.elim0)
  have h0 : 0 ≤ ht (co L E) := (hk _ Unit _ 0).1
  replace b := b H j
  obtain ⟨B, s1, s2, main_theorem_chain_2_main_implication_chains, main_theorem_chain_3_main_implication_chains, hypotheses_implication_chain, e6_weight_finset⟩ := weight_function_sieve_bilinear_intersection_axioms joint_vanishing_ideal (c := Fintype.card ι) (R := R) shifted_cl_index
  have ch := fun (s : Q ≃ₐ[K] Q) p => opaque_theorem_10 ι ι G _ _ _ _ 1 1 p S (curry_pair c (ψ.comp (ρ s).toAddMonoidHom)) (cons_bit (curry_pair c ψ) s.toRingEquiv.toRingHom)
  generalize (2 * 1 + 1) ^ Fintype.card ι * (2 * 1 + 1) ^ Fintype.card ι = n at hypotheses_implication_chain ch
  generalize ht (co L E) = η at existence_of_t_and_pi g h0 b
  generalize iterated_power_tower_bounded_height_finiteness 3 R = a₃ at existence_of_t_and_pi g main_theorem_chain_3_main_implication_chains
  generalize iterated_power_tower_bounded_height_finiteness 1 R = a₁ at b s2
  generalize iterated_power_tower_bounded_height_finiteness 5 R = a₅ at e6_weight_finset ⊢
  have w : ∀ a ∈ AddSubgroup.closure S, (∀ s, ρ s a = a) ∧ CompatibleResidueMapClass k (x (ψ a)) := fun a u => by
    induction u using AddSubgroup.closure_induction with
    | mem a u => exact ⟨(h a u).1, (h a u).2.1⟩
    | zero => exact ⟨fun s => map_zero _, by rw [map_zero]; exact approx_zero_diophantine_approximation_main_3⟩
    | add a a' _ _ p p' => exact ⟨fun s => by rw [map_add, p.1, p'.1], by rw [map_add]; exact ((orbit_set_is_closed ι T x L c).2 k e.closure_under_ops_3 _ _ p.2 p'.2).1⟩
    | neg a _ p => exact ⟨fun s => by rw [map_neg, p.1], by rw [map_neg, ← zero_sub]; exact ((orbit_set_is_closed ι T x L c).2 k e.closure_under_ops_3 _ _ approx_zero_diophantine_approximation_main_3 p.2).2⟩
  have ws : ∀ a : galois_setting S n, a.1 ∈ AddSubgroup.closure S := by
    rintro ⟨_, l, -, u, rfl⟩
    exact list_sum_mem fun a p => (u a p).elim (fun z => AddSubgroup.subset_closure z) fun z => neg_mem_iff.1 (AddSubgroup.subset_closure z)
  choose y o parameter_y_at_least_one y2 h_zero_set_cover using fun a : galois_setting S n => hermitian_norm (c.ne _) (w _ (ws a)).2
  have hy : ∀ a, ht (y a) ≤ n ^ 2 * t + a₃ * (η + 1) := fun a => ((hk ι ι _ 0).2.1 _ (y2 a)).ge.trans ((existence_of_t_and_pi _).trans (add_le_add
    ((ql G (fun a => quadratic_limit_function (ht ∘ x) (ψ a)) ⟨fun _ => field_extension_valuation_closure.1 _, fun a a' => by
      simp only [map_add, map_sub]
      exact field_extension_valuation_closure.2 _ _⟩).2.2 S n t t0 (fun a u => (h a u).2.2) _ a.2) le_rfl))
  obtain ⟨A, _, f, F, pair_zero_eq_eq, f1, pair_four_eq_and⟩ := subfield_gen k
  have z0 : 0 ≤ 2 * (n ^ 2 * t + a₃ * (η + 1)) := by positivity
  have sp := fun σ => bound_span _ (ι × ι) (F σ) (R * R) _ (fun a => to_function (y a) (f σ ∘ y a)) (f1 σ).1 ((Fintype.card_prod ι ι).trans_le
    (Nat.mul_self_le_mul_self ((Nat.le_add_right _ 5).trans shifted_cl_index))) z0 fun a => ⟨fun p => mul_mem ((f1 σ).2.2 _ (parameter_y_at_least_one a p.1)).1 ((f1 σ).2.2 _ (parameter_y_at_least_one a p.2)).2,
      (hb hk (h_zero_set_cover a) _).trans (mul_le_mul_of_nonneg_left (hy a) zero_le_two)⟩
  generalize iterated_power_tower_bounded_height_finiteness 1 (R * R) = a₂ at sp main_theorem_chain_2_main_implication_chains
  obtain ⟨N, theta_nonvanishing_bound, height_bound_implications, N2⟩ := combine_two_height_bounds g (sqrt_2 sp)
  refine ⟨N, theta_nonvanishing_bound, height_bound_implications.trans ((le_trans (add_le_add le_rfl ?_) (le_of_le_default (Nat.one_le_cast.2 finrank_pos) (Nat.ofNat_le_cast.2 s1) H0 t0 h0 b
    (Nat.cast_le.2 s2) (Nat.cast_le.2 main_theorem_chain_2_main_implication_chains) (Nat.cast_le.2 main_theorem_chain_3_main_implication_chains) (Nat.cast_nonneg _) (n := n ^ 2) (by exact_mod_cast hypotheses_implication_chain) (by exact_mod_cast e6_weight_finset)))), fun v u e' s r a p r1 poly_f z => ?_⟩
  · refine (Finset.sum_le_card_nsmul _ _ _ fun σ _ => ?_).trans ((nsmul_eq_mul _ _).trans_le (mul_le_mul_of_nonneg_right (Nat.cast_le.2 pair_zero_eq_eq) (by positivity)))
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by exact_mod_cast (f1 σ).2.1) (Nat.cast_nonneg _)) (add_nonneg z0 zero_le_one)
  obtain ⟨σ, pair_five_eq_ex⟩ := pair_four_eq_and s.toRingEquiv.toRingHom fun c => (congrArg _ (eq_ratCast _ c)).trans ((map_ratCast _ c).trans (eq_ratCast _ c).symm)
  have cross_term_matrix := (N2 v u e').2 σ
  have fs : ∀ a, f σ ∘ y a = s ∘ y a := fun a => funext fun l => pair_five_eq_ex _ (parameter_y_at_least_one a l)
  simp only [fs] at cross_term_matrix
  have snoc_extend : to_function (x (ψ (ρ s a))) (s ∘ x (ψ a)) ∈ Submodule.span Q (Set.range fun a => to_function (y a) (s ∘ y a)) := global_map fun φ d => (rho_mul_inv_eq_one φ _).symm.trans (z 1 _ fun a' l =>
    (rho_mul_inv_eq_one φ _).trans ((rho_inv_mul_eq_one φ (x (ψ (ρ s a'))) (s ∘ x (ψ a'))).symm.trans (ch s _ (fun a' l => (rho_inv_mul_eq_one φ (x (ψ (ρ s a'))) (s ∘ x (ψ a'))).trans (by
      obtain ⟨γ, -, e⟩ := y2 ⟨a', l⟩
      replace e : x (ψ a') = γ • y ⟨a', l⟩ := e
      have : to_function (x (ψ (ρ s a'))) (s ∘ x (ψ a')) = (γ * s γ) • to_function (y ⟨a', l⟩) (s ∘ y ⟨a', l⟩) := by
        rw [(w a' (ws ⟨a', l⟩)).1, e]
        funext q
        show γ * y _ q.1 * s (γ * y _ q.2) = γ * s γ * (y _ q.1 * s (y _ q.2))
        rw [map_mul, mul_mul_mul_comm]
      exact (congrArg (φ ⬝ᵥ ·) this).trans ((dotProduct_smul _ _ _).trans (smul_eq_zero_of_right _ (d _))))) a' l)))
  have nz : to_function (x (ψ (ρ s a))) (s ∘ x (ψ a)) ≠ 0 := (Function.ne_iff.1 (c.ne (ψ (ρ s a)))).elim fun l p => (Function.ne_iff.1 (c.ne (ψ a))).elim fun l' p' =>
    Function.ne_iff.2 ⟨(l, l'), mul_ne_zero p ((map_ne_zero s).2 p')⟩
  refine i (sub_eq_zero.1 (m.inj _ _ (sep ι T x L v r _ _ c u (N2 v u e').1 r1 (by rw [← map_sub, ← map_nsmul, smul_sub, ← map_nsmul, poly_f, map_zero, sub_zero, map_zero])
    fun l l' => minor_determinant_bound (s := s.toRingEquiv.toRingHom) u p (c.ne _) (c.ne _) (cross_term_matrix (l, l') (l', l) (fun a d => ?_) _ snoc_extend nz))))
  have d' : ∀ l, v (y a l) ≤ 1 := fun l => by simpa only [to_function, Function.comp_apply, h_zero_set_cover, map_one, mul_one] using d (l, o a)
  exact sym (s := s.toRingEquiv.toRingHom) u p (d' l) (d' l')
