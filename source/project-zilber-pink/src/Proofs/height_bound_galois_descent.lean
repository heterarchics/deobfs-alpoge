import Proofs.bounded_growth_height
import Proofs.schmidt_subspace_height

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace almost_complex_lattice_automorphic.H.geometric_nullstellensatz_condition
open matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds almost_complex_lattice_automorphic.N fast_growing_bounds_algebraic.bounded_growth_height_transcendence
open approximation_growth_bounds (E E_geq_R_monotone_lower_bound E_add_cancel E_mono_left growth_param_conditions)
attribute [local irreducible] approximation_growth_bounds.E
variable {K : Type} [Field K] [CharZero K] [IsAlgClosed K] {n X Y : ℕ}

def height_bound_with_degree_condition (x : Fin n → K) (Φ : Finset K) (Y : ℕ) : Prop := ∃ (Ψ B : Finset K) (N A : ℕ), Φ ⊆ Ψ ∧ 0 < N ∧
  (0 < A ∧ N ≤ Y ∧ A ≤ Y ∧ Ψ.card ≤ Y) ∧ (∀ ψ ∈ Ψ, ψ ≠ 0 ∧ theta_function_properties_trace_identities_and_valuation_bounds x ψ Y) ∧ (∀ b ∈ B, theta_function_properties_trace_identities_and_valuation_bounds x b Y) ∧
    ∀ a, ∃ t, structure_equiv_lift x Ψ B N a t ∧ ∀ i, theta_function_properties_trace_identities_and_valuation_bounds t (A * x i) Y
section
open Polynomial
theorem finite_set_covers_field_embeddings {x : Fin n → K} {φ : K} (h : theta_function_properties_trace_identities_and_valuation_bounds x φ X) : ∃ s : Finset K, s.card ≤ X ∧ (∀ r ∈ s, theta_function_properties_trace_identities_and_valuation_bounds x r X) ∧
    ∀ (L : Type) [Field L] (j : K →+* L) (ι : L ≃+* L), (∀ i, ι (j (x i)) = j (x i)) → ∃ r ∈ s, j r = ι (j φ) := by
  classical
  obtain ⟨P, monomial_to_poly, e⟩ := h
  have p0 := (monomial_to_poly.1.map (eval_ring_hom_transcendence_valuation_bounds_3 x)).ne_zero
  obtain ⟨s, s1, s2⟩ := exists_root_at_places monomial_to_poly x
  refine ⟨s, s1, fun r hr => ⟨P, monomial_to_poly, (s2 r).1 hr⟩, fun L _ j ι hι => ?_⟩
  have z : ((P.map (eval_ring_hom_transcendence_valuation_bounds_3 x)).map j).IsRoot (ι (j φ)) := by
    have := congrArg ((ι : L →+* L).comp j) e
    rwa [hom_eval₂, map_zero, show ((ι : L →+* L).comp j).comp (eval_ring_hom_transcendence_valuation_bounds_3 x) = j.comp (eval_ring_hom_transcendence_valuation_bounds_3 x) from RingHom.ext
      (aeval_in_subfield (((ι : L →+* L).comp j).eqLocus j) hι), ← eval_map, ← Polynomial.map_map] at this
  obtain ⟨r, hr⟩ := (IsAlgClosed.splits _).mem_range_of_isRoot p0 z
  exact ⟨r, (s2 r).2 ((eval_map _ _).symm.trans ((isRoot_map_iff j.injective).1 (hr ▸ z))), hr⟩

theorem algebraic_dependence_factorization_height_bound_galois_descent {x : Fin (n + 1) → K} (hx : AlgebraicIndependent ℚ x) {F : MvPolynomial (Fin (n + 1)) ℤ} (ackermann_13 : F ≠ 0) (hX : growth_param_conditions X)
    (w_field_2 : n + 1 ≤ X) (hF : polynomial_height_bounds_2.analytic_path_structure F X) : ∃ (x' : Fin n → K) (P : Finset K) (y : K) (N : ℕ) (S : Multiset K) (μ : ℕ) (ν : ℤ) (k : ℕ), 0 < N ∧
      (N ≤ E 5 X ∧ P.card ≤ E 5 X ∧ ∀ i, theta_function_properties_trace_identities_and_valuation_bounds (fun o : Option (Fin n) => o.elim y x') (μ * x i) (E 5 X)) ∧
      (∀ i, theta_function_properties_trace_identities_and_valuation_bounds x (x' i) (E 5 X)) ∧ theta_function_properties_trace_identities_and_valuation_bounds x y (E 5 X) ∧ y ∈ P ∧ (∀ p ∈ P, p ≠ 0 ∧ theta_function_properties_trace_identities_and_valuation_bounds x' (p - y) (E 5 X)) ∧
      (∀ A : Subring K, (∀ i, x' i ∈ A) → y ∈ A → (N : K)⁻¹ ∈ A → ∀ i, x i ∈ A) ∧ (∀ p ∈ S, p ∈ P) ∧ μ ∣ N ∧ ν ∣ N ∧
      (μ : ℤ) ^ k * eval_ring_hom_transcendence_valuation_bounds_3 x F = ν * S.prod := by
  classical
  obtain ⟨c, ν, Q, weight_bound_mul, hc, hd, dX, hl, hQ, ev⟩ := polynomial_height_bounds_2.apply_equiv_x form_preservation_diophantine.poly_q_is holds_free_lattice_evaluation.apply_equiv_x ackermann_13 hF
  replace ev := ev K (fun i => x i - c i * (x 0 / c 0)) (x 0 / c 0)
  simp only [sub_add_cancel] at ev
  have c0 : (c 0 : K) ≠ 0 := Nat.cast_ne_zero.2 (hc 0).1.ne'
  replace hQ : ∀ k, polynomial_height_bounds_2.analytic_path_structure (Q.coeff k) (E 1 X) := fun k => polynomial_height_bounds_2.mv_poly_height_bound_mono (hQ k) (single_index hX)
  have h1 := hX.E 1
  have h2 := h1.E 1
  have h3 := h2.E 1
  have l1 := E_geq_R_monotone_lower_bound 1 X
  have choice_q_H_pi_bound := E_geq_R_monotone_lower_bound 1 (E 1 X)
  have m_divisible_by_three := E_geq_R_monotone_lower_bound 1 (E 1 (E 1 X))
  have le_H_plus_one_times_pi : E 1 (E 1 (E 1 (E 1 (E 1 X)))) ≤ E 5 X := by simp only [E_add_cancel]; rfl
  have choice_cp_log_q_bound : E 1 (E 1 (E 1 X)) ≤ E 5 X := ((E_geq_R_monotone_lower_bound 1 _).trans (E_geq_R_monotone_lower_bound 1 _)).trans le_H_plus_one_times_pi
  have variable_in_iterated_poly_has_degree_one : ∀ i, c i ≤ E 1 (E 1 X) := fun i => (le_trans (hc i).2 (single_index hX)).trans choice_q_H_pi_bound
  have nu_le_x : ν.natAbs ≤ E 1 (E 1 X) := le_trans (polynomial_height_bounds_2.mv_poly_const_height_bound_iff (hl ▸ hQ _)) (single_index h1)
  have c1 := variable_in_iterated_poly_has_degree_one 0
  obtain ⟨x', hx'⟩ : ∃ x' : Fin n → K, ∀ i, x' i = c 0 * x i.succ - c i.succ * x 0 := ⟨_, fun _ => rfl⟩
  have hw : ∀ i, theta_function_properties_trace_identities_and_valuation_bounds x' (c 0 * (x i - c i * (x 0 / c 0))) (E 1 (E 1 X)) := fun i => by
    refine Fin.cases ?_ (fun i => ?_) i
    · rw [mul_div_cancel₀ _ c0, sub_self, mul_zero]
      exact bounded_zero_bounded_growth_height_transcendence h2
    · rw [mul_sub, mul_left_comm, mul_div_cancel₀ _ c0, ← hx']
      exact bounded_var h2 i
  have lc : eval_ring_hom_transcendence_valuation_bounds_3 (fun i => x i - c i * (x 0 / c 0)) Q.leadingCoeff = ν := by rw [leadingCoeff, hd, hl, eq_intCast, map_intCast]
  have hr : ∀ ρ ∈ (Q.map (eval_ring_hom_transcendence_valuation_bounds_3 fun i => x i - c i * (x 0 / c 0))).roots,
      theta_function_properties_trace_identities_and_valuation_bounds x' (c 0 ^ polynomial_height_bounds_2.scaling_factor_existence (E 1 (E 1 X)) * (ν * ρ)) (E 1 (E 1 (E 1 X))) := fun ρ h => trace_divisibility_bound _ _ K x' _ _ _ _ h2 (by rw [Fintype.card_fin]; omega)
    (hc 0).1 c1 hw (lc ▸ lead h1 (by omega) hQ ((eval_map _ ρ).symm.trans (isRoot_of_mem_roots h)))
  have nat_matrix_to_int := (card_roots' (Q.map (eval_ring_hom_transcendence_valuation_bounds_3 fun i => x i - c i * (x 0 / c 0)))).trans (natDegree_map_le.trans (hd.le.trans dX))
  rw [(IsAlgClosed.splits _).eval_eq_prod_roots, leadingCoeff_map_of_leadingCoeff_ne_zero _
    (lc ▸ Int.cast_ne_zero.2 weight_bound_mul), lc] at ev
  generalize (Q.map (eval_ring_hom_transcendence_valuation_bounds_3 fun i => x i - c i * (x 0 / c 0))).roots = Z at hr ev nat_matrix_to_int
  obtain ⟨M, derivation_mul_valuation_bound_valuation_quadratic_form_bounds⟩ : ∃ M, M = c 0 ^ polynomial_height_bounds_2.scaling_factor_existence (E 1 (E 1 X)) * (ν * ν).natAbs := ⟨_, rfl⟩
  have M0 : 0 < M := derivation_mul_valuation_bound_valuation_quadratic_form_bounds ▸ mul_pos (pow_pos (hc 0).1 _) (Int.natAbs_pos.2 (mul_ne_zero weight_bound_mul weight_bound_mul))
  have MX : M * c 0 * ν.natAbs ≤ E 1 (E 1 (E 1 X)) := by rw [derivation_mul_valuation_bound_valuation_quadratic_form_bounds, Int.natAbs_mul]; exact single_index h2
  have good_point_struct : M ≤ E 1 (E 1 (E 1 X)) := by rw [derivation_mul_valuation_bound_valuation_quadratic_form_bounds, Int.natAbs_mul]; exact single_index h2
  have hM : (M : K) = c 0 ^ polynomial_height_bounds_2.scaling_factor_existence (E 1 (E 1 X)) * (ν * ν) := by
    rw [derivation_mul_valuation_bound_valuation_quadratic_form_bounds, Nat.cast_mul, Nat.cast_pow, ← Int.cast_natCast (Int.natAbs _), Int.natAbs_of_nonneg (mul_self_nonneg ν), Int.cast_mul]
  have ln : ∀ {τ : Type} [Fintype τ] {T : τ → K} {a b z : K} (u v : ℤ), theta_function_properties_trace_identities_and_valuation_bounds T a (E 1 (E 1 (E 1 X))) → theta_function_properties_trace_identities_and_valuation_bounds T b (E 1 (E 1 (E 1 X))) →
      u.natAbs ≤ E 1 (E 1 (E 1 X)) → v.natAbs ≤ E 1 (E 1 (E 1 X)) → z = u * a - v * b → theta_function_properties_trace_identities_and_valuation_bounds T z (E 5 X) :=
    fun u v a b c d e => e ▸ (a.linear_combination_of_evaluations h3 b u v c d).mono le_H_plus_one_times_pi
  have m0 : (M : K) ≠ 0 := Nat.cast_ne_zero.2 M0.ne'
  have triangular_action_conditions : 0 < M * c 0 * ν.natAbs := mul_pos (mul_pos M0 (hc 0).1) (Int.natAbs_pos.2 weight_bound_mul)
  refine ⟨x', insert (M * x 0) (Z.map fun ρ => M * c 0 * (x 0 / c 0 - ρ)).toFinset, M * x 0, _,
    Z.map fun ρ => M * c 0 * (x 0 / c 0 - ρ), M * c 0, ν, Z.card, triangular_action_conditions, ⟨MX.trans choice_cp_log_q_bound, (Finset.card_insert_le _ _).trans
      ((Nat.succ_le_succ ((Multiset.toFinset_card_le _).trans ((Multiset.card_map _ _).trans_le nat_matrix_to_int))).trans
        (le_trans (single_index (a := X + 1) hX) (by omega))), Fin.cases (ln (c 0) 0 (bounded_var h3 none) (bounded_zero_bounded_growth_height_transcendence h3) (c1.trans m_divisible_by_three) (Nat.zero_le _)
          (by simp only [Option.elim]; push_cast; ring)) fun i => ln M (-c i.succ) (bounded_var h3 (some i)) (bounded_var h3 none) good_point_struct
            ((Int.natAbs_neg _).trans_le ((variable_in_iterated_poly_has_degree_one _).trans m_divisible_by_three)) (by simp only [Option.elim, hx']; push_cast; ring)⟩,
    fun i => ln (c 0) (c i.succ) (bounded_var h3 _) (bounded_var h3 _) (c1.trans m_divisible_by_three) ((variable_in_iterated_poly_has_degree_one _).trans m_divisible_by_three) (by rw [hx']; simp; rfl),
    ln M 0 (bounded_var h3 0) (bounded_zero_bounded_growth_height_transcendence h3) good_point_struct (Nat.zero_le _) (by simp),
    Finset.mem_insert_self _ _, fun p hp => ?_, fun A a b d => ?_, fun p h => Finset.mem_insert_of_mem (Multiset.mem_toFinset.2 h),
    dvd_mul_right _ _, Int.natAbs_dvd.1 (Int.natCast_dvd_natCast.2 (dvd_mul_left _ _)), ?_⟩
  · obtain rfl | hp := Finset.mem_insert.1 hp
    · exact ⟨mul_ne_zero m0 (hx.ne_zero 0), by rw [sub_self]; exact bounded_zero_bounded_growth_height_transcendence (hX.E 5)⟩
    obtain ⟨ρ, h, rfl⟩ := Multiset.mem_map.1 (Multiset.mem_toFinset.1 hp)
    refine ⟨mul_ne_zero (mul_ne_zero m0 c0) fun e => (algebraic_independence_implies_property hx).spectrum_ncard ackermann_13 (ev.symm.trans (mul_eq_zero_of_right _
      (Multiset.prod_eq_zero (Multiset.mem_map.2 ⟨ρ, h, e⟩)))), ?_⟩
    refine ln 0 (c 0 * ν) (hr ρ h) (hr ρ h) (Nat.zero_le _) (by rw [Int.natAbs_mul, Int.natAbs_natCast]; exact single_index h2) ?_
    rw [hM]
    push_cast
    field_simp
    ring
  · have x0 : x 0 ∈ A := inv_mul_cancel_left₀ m0 (x 0) ▸ mul_mem (inverse_divisor_in_subring d triangular_action_conditions ((dvd_mul_right _ _).mul_right _)) b
    refine Fin.cases x0 fun i => inv_mul_cancel_left₀ c0 (x i.succ) ▸ mul_mem (inverse_divisor_in_subring d triangular_action_conditions ((dvd_mul_left _ _).mul_right _)) ?_
    exact sub_add_cancel (c 0 * x i.succ) (c i.succ * x 0) ▸ add_mem (hx' i ▸ a i) (mul_mem (natCast_mem _ _) x0)
  · rw [Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate, adjoin_aeval_eq, ← ev]
    push_cast
    ring

end

theorem height_bound_extension {x : Fin n → K} {Φ : Finset K} (hX : growth_param_conditions X) (l : E 1 (E 1 (E 1 X)) ≤ Y)
    (H : ∀ F, F ≠ 0 → polynomial_height_bounds_2.analytic_path_structure F (E 1 (E 1 X)) → height_bound_with_degree_condition x {eval_ring_hom_transcendence_valuation_bounds_3 x F} Y) (adjoin_range_c : Φ.card ≤ X) (hΦ : ∀ φ ∈ Φ, φ ≠ 0 ∧ theta_function_properties_trace_identities_and_valuation_bounds x φ X) : height_bound_with_degree_condition x Φ (E 1 Y) := by
  classical
  choose! s s0 s1 s2 using fun φ (h : φ ∈ Φ) => finite_set_covers_field_embeddings (hΦ φ h).2
  obtain ⟨F, ackermann_13, solve_linear_system, hF'⟩ := divisibility_lift_from_elements (T := x) (hX.E 1) (Φ ∪ Φ.biUnion fun φ => (s φ).image (· - φ)) ((Finset.card_union_le _ _).trans
    ((Nat.add_le_add_left (Finset.card_biUnion_le_card_mul _ _ X fun φ m => Finset.card_image_le.trans (s0 φ m)) _).trans (single_index hX)))
    fun d h => by
    obtain h | h := Finset.mem_union.1 h
    · exact (hΦ d h).2.up 1
    obtain ⟨φ, m, h⟩ := Finset.mem_biUnion.1 h
    obtain ⟨r, h', rfl⟩ := Finset.mem_image.1 h
    exact (s1 φ m r h').sub_2 hX (hΦ φ m).2
  have hF := fun d h => (hF' d h).bounded_mem
  obtain ⟨Ψ, B, N, A₁, sub, triangular_action_conditions, ⟨mem_A_zero_iff, integer_matrix_one, total_scale, power_p_minus_one_in_closure⟩, hΨ, hB, H⟩ := H F ackermann_13 solve_linear_system
  have h_le_self_pow_4 : X ≤ Y := (((E_geq_R_monotone_lower_bound 1 X).trans (E_geq_R_monotone_lower_bound 1 _)).trans (E_geq_R_monotone_lower_bound 1 _)).trans l
  have discriminant_coeff := adjoin_range_c.trans h_le_self_pow_4
  have mF := sub (Finset.mem_singleton_self _)
  have h_coeff_eq_15 : ∀ ψ ∈ Ψ ∪ Φ, ψ ≠ 0 ∧ theta_function_properties_trace_identities_and_valuation_bounds x ψ (E 1 Y) := fun ψ h => ((Finset.mem_union.1 h).elim (hΨ ψ) fun h =>
    (hΦ ψ h).imp_right (·.mono h_le_self_pow_4)).imp_right (·.up 1)
  have h2' : ∀ b ∈ B ∪ Finset.image (eval_ring_hom_transcendence_valuation_bounds_3 x F / ·) _, theta_function_properties_trace_identities_and_valuation_bounds x b (E 1 Y) := fun b h => theta_function_properties_trace_identities_and_valuation_bounds.up
    ((Finset.mem_union.1 h).elim (hB b) fun h => (Finset.forall_mem_image (p := fun b => theta_function_properties_trace_identities_and_valuation_bounds x b Y)).2 (fun d m => (hF' d m).mono l) b h) 1
  have h1 := fun ψ h => (h_coeff_eq_15 ψ h).imp_right theta_function_properties_trace_identities_and_valuation_bounds.bounded_mem
  have h2 := fun b h => (h2' b h).bounded_mem
  refine ⟨_, _, N, A₁, Finset.subset_union_right, triangular_action_conditions, ⟨mem_A_zero_iff, integer_matrix_one.trans (E_geq_R_monotone_lower_bound 1 Y), total_scale.trans (E_geq_R_monotone_lower_bound 1 Y),
    (Finset.card_union_le _ _).trans (single_index (hX.mono h_le_self_pow_4))⟩, h_coeff_eq_15, h2', fun a => (H a).imp fun t iterated_power_tower_bounded_height_finiteness => ⟨?_, fun i => (iterated_power_tower_bounded_height_finiteness.2 i).up 1⟩⟩
  replace iterated_power_tower_bounded_height_finiteness := iterated_power_tower_bounded_height_finiteness.1
  have sp : weight_data_structure_analytic_structural_axioms x t (Ψ ∪ Φ) Ψ (B ∪ Finset.image (eval_ring_hom_transcendence_valuation_bounds_3 x F / ·) (Φ ∪ Φ.biUnion fun φ => (s φ).image (· - φ))) := fun L _ j ι h => by
    obtain ⟨f1, f2⟩ | ⟨ψ, m, ψ', m', b, graded_alg_hom_iterated, e⟩ := iterated_power_tower_bounded_height_finiteness.M_of L j ι h
    · by_cases f : ∀ φ ∈ Φ, ι (j φ) = j φ
      · exact .inl ⟨fun ψ h => (Finset.mem_union.1 h).elim (f1 ψ) (f ψ), f2⟩
      obtain ⟨φ, m, ne⟩ : ∃ φ ∈ Φ, ι (j φ) ≠ j φ := by simpa using f
      obtain ⟨r, hr, e⟩ := s2 φ m L j ι f2
      refine .inr ⟨φ, Finset.mem_union_right _ m, _, mF, _, Finset.mem_union_right _ (Finset.mem_image_of_mem _
        (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨φ, m, Finset.mem_image_of_mem _ hr⟩))), ?_⟩
      rw [map_div₀, map_sub, e, mul_div_cancel₀ _ (sub_ne_zero.2 ne)]
    · exact .inr ⟨ψ, Finset.mem_union_left _ m, ψ', m', b, Finset.mem_union_left _ graded_alg_hom_iterated, e⟩
  refine ⟨fun i => Finset.mem_union_left _ (iterated_power_tower_bounded_height_finiteness.mem i), iterated_power_tower_bounded_height_finiteness.int, fun L _ j ι h => (sp L j ι h).imp_right
    fun ⟨ψ, m, ψ', m', h⟩ => ⟨ψ, m, ψ', Finset.mem_union_left _ m', h⟩, fun L _ _ j 𝒪 z A c φ m => ?_⟩
  have M := iterated_power_tower_bounded_height_finiteness.ord L j 𝒪 z A (c.mono triangular_action_conditions dvd_rfl (fun i => ⟨i, rfl⟩) Finset.subset_union_left)
  have az : ∀ O ∈ 𝒪, ∀ b ∈ over_element_in_subring x, j b ∈ O := fun O o b hb => mem_iff_valuation_subring_transcendence_valuation_bounds_2.1 hb (O.comap j) (iterated_power_tower_bounded_height_finiteness.int _ (fun k =>
    O.mem_of_valuation_le_one _ ((c.t1 O o k).trans (pow_le_one' (c.integer_matrix_one O o) _)))
      (show j _ ∈ O by rw [map_inv₀, map_natCast]; exact c.height_bound_implications O o))
  refine (Finset.mem_union.1 m).elim (M φ) fun m' => c.u4 φ m (fun O o integer_matrix_one g pair_relation_preserves_integrality fx => (sp L j g fx).elim (·.1 φ m)
    fun ⟨ψ, h, ψ', h', b, hb, e⟩ => absurd ?_ (value_group_mul_lt_one (valuation_le_instance (az O o b (h2 b hb))) (pair_relation_preserves_integrality _ (az O o ψ (h1 ψ h).2))).ne) fun O o => ?_
  · rw [← map_mul, mul_comm, e, M ψ' h' O o, integer_matrix_one, one_pow]
  · refine (pow_le_pow_of_le_one zero_le (c.integer_matrix_one O o) (c.le _ (Finset.mem_union_left _ mF))).trans ((M _ mF O o).ge.trans ?_)
    rw [← mul_div_cancel₀ (eval_ring_hom_transcendence_valuation_bounds_3 x F) (hΦ φ m').1, map_mul, map_mul]
    exact mul_le_of_le_one_right' (valuation_le_instance (az O o _ (hF φ (Finset.mem_union_left _ m'))))

theorem base_case_height_bound_height_bound_galois_descent (hX : growth_param_conditions X) (x : Fin 0 → K) (F : MvPolynomial (Fin 0) ℤ) (ackermann_13 : F ≠ 0) (hF : polynomial_height_bounds_2.analytic_path_structure F X) : height_bound_with_degree_condition x {eval_ring_hom_transcendence_valuation_bounds_3 x F} (E 1 X) := by
  obtain ⟨c, rfl⟩ := MvPolynomial.C_surjective (Fin 0) F
  have c0 : c ≠ 0 := MvPolynomial.C_ne_zero.1 ackermann_13
  have s : theta_function_properties_trace_identities_and_valuation_bounds x (eval_ring_hom_transcendence_valuation_bounds_3 x (.C c)) (E 1 X) := (ideal_smul_adjoin_characterization hX hF).up 1
  rw [eq_intCast, map_intCast] at s ⊢
  refine ⟨_, ∅, _, 1, subset_rfl, Int.natAbs_pos.2 c0, ⟨one_pos, le_trans (polynomial_height_bounds_2.mv_poly_const_height_bound_iff hF) (single_index hX), single_index hX,
    (Finset.card_singleton _).trans_le (single_index hX)⟩, fun ψ h => Finset.mem_singleton.1 h ▸ ⟨Int.cast_ne_zero.2 c0,
    s⟩, by simp, fun a => ⟨x, ⟨(·.elim0), fun _ h _ => h, fun L _ j ι h => .inl ⟨by simp, h⟩,
      fun L _ _ j 𝒪 z A k ψ h => k.double_submodule_via_product ψ h 0 fun O o => ?_⟩, (·.elim0)⟩⟩
  rw [Finset.mem_singleton.1 h, map_intCast, pow_zero]
  exact integral_in_valuation_subring (k.height_bound_implications O o) (Int.natAbs_pos.2 c0) (Int.dvd_natAbs.2 dvd_rfl)

theorem inductive_step_height_bound_height_bound_galois_descent (hX : growth_param_conditions X) (w_field_2 : n + 1 ≤ X) (l : E 1 (E 5 X) ≤ Y) (ih : ∀ (x : Fin n → K) (Φ : Finset K), AlgebraicIndependent ℚ x →
    Φ.card ≤ E 1 (E 5 X) → (∀ φ ∈ Φ, φ ≠ 0 ∧ theta_function_properties_trace_identities_and_valuation_bounds x φ (E 1 (E 5 X))) → height_bound_with_degree_condition x Φ Y) {x : Fin (n + 1) → K} (hx : AlgebraicIndependent ℚ x)
    (F : MvPolynomial (Fin (n + 1)) ℤ) (ackermann_13 : F ≠ 0) (hF : polynomial_height_bounds_2.analytic_path_structure F X) : height_bound_with_degree_condition x {eval_ring_hom_transcendence_valuation_bounds_3 x F} (E 1 (E 1 (E 1 (E 1 Y)))) := by
  classical
  obtain ⟨x', P, y, N, S, μ, ν, k, triangular_action_conditions, ⟨n1, shift_two, degree_triple⟩, h_digit_weighted, a2, a3, hP', hA, hS, d0, d2, e⟩ := algebraic_dependence_factorization_height_bound_galois_descent hx ackermann_13 hX w_field_2 hF
  have d1 := Int.natCast_dvd_natCast.2 d0
  have hP := fun p h => (hP' p h).imp_right theta_function_properties_trace_identities_and_valuation_bounds.bounded_mem
  have p_adic_prime_nonzero := E_geq_R_monotone_lower_bound 5 X
  have h5 := hX.E 5
  generalize E 5 X = Z at *
  have ZY := (E_geq_R_monotone_lower_bound 1 Z).trans l
  have hY := h5.mono ZY
  have l1 := E_geq_R_monotone_lower_bound 1 Y
  have choice_q_H_pi_bound := E_geq_R_monotone_lower_bound 1 (E 1 Y)
  have m_divisible_by_three := E_geq_R_monotone_lower_bound 1 (E 1 (E 1 Y))
  have choice_cp_log_q_bound := E_geq_R_monotone_lower_bound 1 (E 1 (E 1 (E 1 Y)))
  have az : ∀ b, theta_function_properties_trace_identities_and_valuation_bounds x' b Y → theta_function_properties_trace_identities_and_valuation_bounds x b (E 1 Y) := fun b h => h.transpose_2 hY (by rw [Fintype.card_fin]; omega) fun i => (h_digit_weighted i).mono ZY
  have i_two_ge_one : AlgebraicIndependent ℚ x' := by
    obtain ⟨T, rfl, h⟩ := prepend_element_to_fin_tuple y x'
    obtain ⟨b, c⟩ := (h (· ∈ integral_closure_with_rationals T)).1 (mem_adjoin_of_mem_transcendence_valuation_bounds T)
    exact (algebraic_independence_via_span hx (hA (integral_closure_with_rationals T) c b (by simpa using mem_adjoin_of_ratCast T (N : ℚ)⁻¹))).comp _ (Fin.succ_injective n)
  obtain ⟨Ψ, B, N', A₁, sub, n_ne_zero, ⟨mem_A_zero_iff, integer_matrix_one, total_scale, power_p_minus_one_in_closure⟩, hΨ, hB, H⟩ := ih x' ((Finset.image₂ (· - ·) P P).erase 0) i_two_ge_one
    (Finset.card_erase_le.trans ((Finset.card_image₂_le _ _ _).trans (single_index h5)))
    fun d h => ⟨Finset.ne_of_mem_erase h, by
      obtain ⟨p, m, q, m', e⟩ := Finset.mem_image₂.1 (Finset.mem_of_mem_erase h)
      rw [← e, ← sub_sub_sub_cancel_right p q y]
      exact (hP' p m).2.sub_2 h5 (hP' q m').2⟩
  have relation_monotone_zero_level : ∀ p ∈ P, ∀ q ∈ P, p = q ∨ p - q ∈ Ψ := fun p m q m' => (eq_or_ne p q).imp_right fun ne =>
    sub (Finset.mem_erase.2 ⟨sub_ne_zero.2 ne, Finset.mem_image₂_of_mem m m'⟩)
  obtain ⟨Ω, omega_map, cs⟩ : ∃ Ω : Finset K, Ω.card ≤ P.card + Ψ.card + 1 ∧ ∀ p : K → Prop, (∀ ψ ∈ Ω, p ψ) ↔ p (eval_ring_hom_transcendence_valuation_bounds_3 x F) ∧ (∀ ψ ∈ P, p ψ) ∧ ∀ ψ ∈ Ψ, p ψ :=
    ⟨insert (eval_ring_hom_transcendence_valuation_bounds_3 x F) (P ∪ Ψ), (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (Finset.card_union_le _ _)), fun p => by rw [Finset.forall_mem_insert, Finset.forall_mem_union]⟩
  obtain ⟨s0, s1, s2⟩ := (cs (· ∈ Ω)).1 fun _ => id
  have topologically_generates := mul_pos triangular_action_conditions n_ne_zero
  have μ1 : μ ≤ E 1 (E 1 (E 1 Y)) := (Nat.le_of_dvd triangular_action_conditions d0).trans (by omega)
  have u0 := mul_pos (pow_pos mem_A_zero_iff (polynomial_height_bounds_2.scaling_factor_existence Y)) mem_A_zero_iff
  have u1 : A₁ ^ polynomial_height_bounds_2.scaling_factor_existence Y * A₁ ≤ E 1 Y := single_index hY
  have double_submodule_via_product := u1.trans (choice_q_H_pi_bound.trans m_divisible_by_three)
  have triple_product_of_t_minus_one_is_zero : N * N' ≤ E 1 Y := single_index hY
  have u4 : P.card + Ψ.card + 1 ≤ E 1 Y := single_index hY
  have h3 := ((hY.E 1).E 1).E 1
  refine ⟨Ω, B, _, (A₁ ^ polynomial_height_bounds_2.scaling_factor_existence Y * A₁) ^ polynomial_height_bounds_2.scaling_factor_existence (E 1 (E 1 (E 1 Y))) * μ, Finset.singleton_subset_iff.2 s0, topologically_generates,
    ⟨mul_pos (pow_pos u0 _) (Nat.pos_of_dvd_of_pos d0 triangular_action_conditions), by omega, single_index h3, by omega⟩, (cs _).2 ⟨⟨(algebraic_independence_implies_property hx).spectrum_ncard ackermann_13,
      (ideal_smul_adjoin_characterization hX hF).mono (by omega)⟩, fun p m => (hP' p m).imp_right fun h => by
        simpa using ((az _ (h.mono ZY)).linear_combination_of_evaluations (hY.E 1) (a2.mono (by omega)) 1 (-1) (single_index hY) (single_index hY)).mono choice_cp_log_q_bound,
      fun ψ m => (hΨ ψ m).imp_right fun h => (az ψ h).mono (by omega)⟩, fun b h => (az b (hB b h)).mono (by omega), fun a => ?_⟩
  obtain ⟨t, iterated_power_tower_bounded_height_finiteness, submatrix_2⟩ := H a
  obtain ⟨p, mp, max_bound_bounded_arithmetic_instances_3_2⟩ := P.exists_max_image a ⟨y, a3⟩
  obtain ⟨T, T1, hT⟩ := prepend_element_to_fin_tuple p t
  have sz : ∀ i, theta_function_properties_trace_identities_and_valuation_bounds T (((A₁ ^ polynomial_height_bounds_2.scaling_factor_existence Y * A₁) ^ polynomial_height_bounds_2.scaling_factor_existence (E 1 (E 1 (E 1 Y))) * μ : ℕ) * x i) (E 1 (E 1 (E 1 (E 1 Y)))) := fun i => by
    replace submatrix_2 := fun i => (submatrix_2 i).project_all (T' := T) Fin.succ (congrFun T1)
    have q := trace_divisibility_bound _ _ K T x' _ Y A₁ hY (by rw [Fintype.card_fin]; omega) mem_A_zero_iff total_scale submatrix_2 ((hP' p mp).2.mono ZY)
    rw [Nat.cast_mul, Nat.cast_pow, mul_assoc]
    refine trace_divisibility_bound _ _ K T _ _ _ _ h3 (by rw [Fintype.card_option, Fintype.card_fin]; omega) u0 double_submodule_via_product (Option.forall.2 ⟨?_, fun i => ?_⟩)
      ((degree_triple i).mono (by omega))
    · convert ((hT (theta_function_properties_trace_identities_and_valuation_bounds T · (E 1 Y))).1 (bounded_var (hY.E 1))).1.linear_combination_of_evaluations (hY.E 1) q (A₁ ^ polynomial_height_bounds_2.scaling_factor_existence Y * A₁ : ℕ) A₁ u1 (total_scale.trans l1) using 1
      simp only [Option.elim]; push_cast; ring
    · convert ((submatrix_2 i).up 1).linear_combination_of_evaluations (hY.E 1) q (A₁ ^ polynomial_height_bounds_2.scaling_factor_existence Y : ℕ) 0 ((Nat.le_mul_of_pos_right _ mem_A_zero_iff).trans u1) (Nat.zero_le _) using 1
      simp only [Option.elim]; push_cast; ring
  refine ⟨T, ⟨(hT (· ∈ Ω)).2 ⟨s1 p mp, fun i => s2 _ (iterated_power_tower_bounded_height_finiteness.mem i)⟩, fun O o h => ?_, fun L _ j ι h => ?_, fun L _ _ j 𝒪 z A c => ?_⟩, sz⟩
  · obtain ⟨o, o'⟩ := (hT (· ∈ O)).1 o
    have := iterated_power_tower_bounded_height_finiteness.int O o' (inverse_divisor_in_subring h topologically_generates (dvd_mul_left _ _))
    exact hA O.toSubring this ((subring_membership_equiv_by_difference (S := O.toSubring) (mem_iff_valuation_subring_transcendence_valuation_bounds_2.1 (hP p mp).2 O this)).1 o)
      (inverse_divisor_in_subring (A := O) h topologically_generates (dvd_mul_right _ _))
  · obtain ⟨h, h'⟩ := (hT fun b => ι (j b) = j b).1 h
    refine (iterated_power_tower_bounded_height_finiteness.M_of L j ι h').imp (fun ⟨f1, f2⟩ => ?_) fun ⟨ψ, m, ψ', m', h⟩ => ⟨ψ, s2 _ m, ψ', s2 _ m', h⟩
    have l_fixes_vector_c : ∀ q ∈ P, ι (j q) = j q := fun q m => (relation_monotone_zero_level q m p mp).elim (fun e => by rw [e, h]) fun d =>
      (subring_membership_equiv_by_difference (S := ((ι : L →+* L).comp j).eqLocus j) (f1 _ d)).2 h
    have bracket_mul_vec_commute_phi := hA (((ι : L →+* L).comp j).eqLocus j) f2 (l_fixes_vector_c y a3) (show ι (j _) = j _ by simp)
    exact ⟨(cs fun ψ => ι (j ψ) = j ψ).2 ⟨aeval_in_subfield _ bracket_mul_vec_commute_phi F, l_fixes_vector_c, f1⟩, bracket_mul_vec_commute_phi⟩
  have M := iterated_power_tower_bounded_height_finiteness.ord L j 𝒪 z A (c.mono topologically_generates (dvd_mul_left _ _) (fun i => ⟨i.succ, (congrFun T1 i).symm⟩) s2)
  have h_lattice_decomp : ∀ q ∈ P, spanning_communicator_condition j 𝒪 z (a q) q := fun q m => c.u1 q (s1 q m) fun O o => by
    have l := ((hT fun b => O.valuation (j b) ≤ O.valuation z ^ a b).1 (c.t1 O o)).1.trans
      (pow_le_pow_of_le_one zero_le (c.integer_matrix_one O o) (max_bound_bounded_arithmetic_instances_3_2 q m))
    obtain e | d := relation_monotone_zero_level q m p mp
    · rwa [← e] at l
    have := O.valuation.map_add_le ((M _ d O o).trans_le (pow_le_pow_of_le_one zero_le (c.integer_matrix_one O o)
      (c.triple_product_of_t_minus_one_is_zero q (s1 q m) p (s1 p mp) (s2 _ d) (max_bound_bounded_arithmetic_instances_3_2 q m)))) l
    rwa [← map_add, sub_add_cancel] at this
  refine (cs fun ψ => spanning_communicator_condition j 𝒪 z (a ψ) ψ).2 ⟨c.double_submodule_via_product _ s0 (S.map a).sum fun O o => ?_, h_lattice_decomp, M⟩
  have h := inverse_divisor_in_subring (c.height_bound_implications O o) topologically_generates (dvd_mul_right _ _)
  have := congrArg (fun b => O.valuation (j b)) e
  simp only [map_mul, map_pow, map_intCast, integral_in_valuation_subring h triangular_action_conditions d1, integral_in_valuation_subring h triangular_action_conditions d2, one_pow, one_mul] at this
  exact this.trans (valuation_multiplicative_height_bound_galois_descent S (fun q m => h_lattice_decomp q (hS q m)) O o)

theorem main_height_bound_theorem_height_bound_galois_descent (n : ℕ) : ∀ (X : ℕ), growth_param_conditions X → n ≤ X → ∀ (x : Fin n → K) (Φ : Finset K), AlgebraicIndependent ℚ x → Φ.card ≤ X →
    (∀ φ ∈ Φ, φ ≠ 0 ∧ theta_function_properties_trace_identities_and_valuation_bounds x φ X) → height_bound_with_degree_condition x Φ (E (13 * n + 4) X) := by
  induction n with
  | zero => exact fun X hX _ x _ _ c h => by simpa only [E_add_cancel] using height_bound_extension hX le_rfl (base_case_height_bound_height_bound_galois_descent ((hX.E 1).E 1) x) c h
  | succ n ih =>
    intro X hX l x Φ i c h
    have h2 := (hX.E 1).E 1
    have choice_q_H_pi_bound := l.trans ((E_geq_R_monotone_lower_bound 1 X).trans (E_geq_R_monotone_lower_bound 1 _))
    have := height_bound_extension hX (by simp only [E_add_cancel]; exact E_mono_left (by omega) X) (inductive_step_height_bound_height_bound_galois_descent h2 choice_q_H_pi_bound (E_geq_R_monotone_lower_bound _ _) (ih _ ((h2.E 5).E 1)
      ((Nat.le_of_succ_le choice_q_H_pi_bound).trans ((E_geq_R_monotone_lower_bound 5 _).trans (E_geq_R_monotone_lower_bound 1 _)))) i) c h
    simp only [E_add_cancel] at this
    convert this using 2
    omega

theorem _root_.fast_growing_bounds_algebraic.bounded_growth_height_transcendence.mono : fast_growing_bounds_algebraic.bounded_growth_height_transcendence.main_specialization_theorem_analytic_structural_axioms := by
  intro n K _ _ _ x Φ X Y hX w_field_2 l hx adjoin_range_c hΦ
  classical
  obtain ⟨Ψ, B, N, A₁, sub, triangular_action_conditions, ⟨mem_A_zero_iff, integer_matrix_one, total_scale, power_p_minus_one_in_closure⟩, hΨ, hB, H⟩ := main_height_bound_theorem_height_bound_galois_descent n X hX w_field_2 x Φ hx adjoin_range_c hΦ
  have one_point_weighted_sum_probabilistic_independence_bounds := growth_param_conditions.E hX (13 * n + 4)
  have h_norm_eq_3 := w_field_2.trans (E_geq_R_monotone_lower_bound (13 * n + 4) X)
  replace l : E 1 (E 1 (E 1 (E (13 * n + 4) X))) ≤ Y := le_trans (by simp only [E_add_cancel]; exact E_mono_left (by omega) X) l
  generalize E (13 * n + 4) X = Z at *
  have choice_q_H_pi_bound := (E_geq_R_monotone_lower_bound 1 _).trans l
  have l1 := (E_geq_R_monotone_lower_bound 1 _).trans choice_q_H_pi_bound
  have p_adic_prime_nonzero := (E_geq_R_monotone_lower_bound 1 _).trans l1
  obtain ⟨M, derivation_mul_valuation_bound_valuation_quadratic_form_bounds⟩ : ∃ M, M = A₁ ^ polynomial_height_bounds_2.scaling_factor_existence Z := ⟨_, rfl⟩
  have m_def : 0 < N * M := derivation_mul_valuation_bound_valuation_quadratic_form_bounds ▸ mul_pos triangular_action_conditions (pow_pos mem_A_zero_iff _)
  refine ⟨Ψ, _, (E 1 (E 1 Z)).factorial, sub, m_def, Nat.factorial_pos _, derivation_mul_valuation_bound_valuation_quadratic_form_bounds ▸ le_trans (single_index one_point_weighted_sum_probabilistic_independence_bounds) l1, le_trans (single_index ((one_point_weighted_sum_probabilistic_independence_bounds.E 1).E 1)) l,
    power_p_minus_one_in_closure.trans p_adic_prime_nonzero, fun ψ m => (hΨ ψ m).imp_right (·.mono p_adic_prime_nonzero), fun a => (H a).imp fun t ⟨iterated_power_tower_bounded_height_finiteness, submatrix_2⟩ => ?_⟩
  have val_in_ring_of_int : ∀ b ∈ over_element_in_subring x, b ∈ integral_closure_with_rationals t := fun b h => mem_iff_valuation_subring_transcendence_valuation_bounds_3.2 fun O o r => mem_iff_valuation_subring_transcendence_valuation_bounds_2.1 h O (iterated_power_tower_bounded_height_finiteness.int O o (by simpa using r (N : ℚ)⁻¹))
  have sz : ∀ b ∈ Ψ ∪ B, theta_function_properties_trace_identities_and_valuation_bounds t ((N * M : ℕ) * b) (E 1 (E 1 Z)) := fun b h => by
    rw [Nat.cast_mul, mul_assoc, derivation_mul_valuation_bound_valuation_quadratic_form_bounds, Nat.cast_pow]
    exact ((bounded_nat one_point_weighted_sum_probabilistic_independence_bounds integer_matrix_one).up 1).mul (one_point_weighted_sum_probabilistic_independence_bounds.E 1) (trace_divisibility_bound _ _ K t x b Z A₁ one_point_weighted_sum_probabilistic_independence_bounds ((Fintype.card_fin n).trans_le h_norm_eq_3) mem_A_zero_iff total_scale submatrix_2
      ((Finset.mem_union.1 h).elim (fun h => (hΨ b h).2) (hB b)))
  have az := fun b h => (sz b h).bounded_mem
  have h_az_mem_union := fun ψ m => az ψ (Finset.mem_union_left _ m)
  refine ⟨⟨algebraic_independence_via_span hx fun i => val_in_ring_of_int _ (T_i_in x i), iterated_power_tower_bounded_height_finiteness.mem, h_az_mem_union, fun L _ _ _ j => ?_⟩, fun ψ m => (sz ψ (Finset.mem_union_left _ m)).mono choice_q_H_pi_bound⟩
  have he : ∀ ι : L ≃+* L, (∀ i, ι (j (t i)) = j (t i)) → ∀ ψ ∈ Ψ, (ι ^ (E 1 (E 1 Z)).factorial) (j ψ) = j ψ := fun ι h ψ m => by
    obtain ⟨s, s0, -, hs⟩ := finite_set_covers_field_embeddings (sz ψ (Finset.mem_union_left _ m))
    have := affine_transform (s.image j) (fun i => Finset.mem_image.2 (hs L j (ι ^ i) fun k => matrix_power_fixpoint (h k) i)) (Finset.card_image_le.trans s0)
    rw [map_mul j, map_natCast j, map_mul, map_natCast] at this
    exact mul_left_cancel₀ (Nat.cast_ne_zero.2 m_def.ne') this
  refine ⟨fun ι h => ⟨he ι h, (iterated_power_tower_bounded_height_finiteness.M_of L j ι h).imp And.left fun ⟨ψ, m, ψ', m', b, hb, e⟩ => ⟨ψ, m, ψ', m', _,
    az b (Finset.mem_union_right _ hb), by rw [map_mul j, map_natCast, mul_left_comm, e]⟩⟩,
    fun σ _ T i₀ f W q V A E' hT mu_prime_at_base hf hq q0 q_bracket_bound hN ha O o ψ m => ?_⟩
  rw [pow_mul, ← map_pow]
  exact iterated_power_tower_bounded_height_finiteness.ord L j _ _ A ((cast_to_complex automorphism_power_factorization_height_bound_galois_descent p_independent_element_in_units hT (Nat.factorial_pos _) mu_prime_at_base h_az_mem_union he hf hq q0 q_bracket_bound hN ha).mono m_def (dvd_mul_right _ _)
    (fun i => ⟨i, rfl⟩) subset_rfl) ψ m O o

end almost_complex_lattice_automorphic.H.geometric_nullstellensatz_condition
