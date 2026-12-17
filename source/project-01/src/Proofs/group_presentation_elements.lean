import Proofs.height_bound_nullstellensatz
import Proofs.coefficient_valuation_bounds
set_option autoImplicit false

namespace parametrization_bound_main_framework.P
end parametrization_bound_main_framework.P
namespace effective_nullstellensatz_2.P
open parametrization_bound_main_framework parametrization_bound_main_framework.P
variable [height_bound_class]
open MvPolynomial hiding funext
open reduction_valuation_roth E291425 transcendence_bounded_freeness hilbert_function_degree_bounds bounded_height_framework_2.V.primcodable_structure Finset Matrix
noncomputable section
attribute [local irreducible] hilbert_function_degree_bounds.iterated_power_tower_bounded_height_finiteness
variable {M κ δ k j G m g₁ g : ℕ} {U : ℝ} {D : diagonal_structure M κ δ} {R : main_construction_height_bound_dynamical_systems D k j G U} (Γ : generic_point_structure R m g₁ g)
abbrev index_type_main := (Σ a : Fin 2, Fin (Γ.r a) × (Fin (M + 1) → Fin (Γ.E + 1 + a + 1))) ⊕ (Fin (M + 1) × Fin (Γ.r 0)) × Option (Fin (Γ.r 1)) ⊕
  Σ a, (Fin m → Fin (Γ.r a)) × (Fin m → Fin (Γ.r a))
abbrev index_type_option := Option (Σ a, Fin m → Fin (Γ.r a))
abbrev index_type_full_coefficient_valuation_bounds := (Fin R.s ⊕ Fin m × Fin (M + 1)) ⊕ index_type_main Γ ⊕ index_type_option Γ
abbrev extended_index_type_sieve_bilinear_intersection_axioms := Fin (Γ.r 1) ⊕ Fin (M + 1) × Fin (Γ.r 0) ⊕ Σ a, (Fin m → Fin (Γ.r a)) × (Fin m → Fin (Γ.r a))
section
variable {A B : Type} [CommRing A] [CommRing B] (u : index_type_full_coefficient_valuation_bounds Γ → A)
def generator_map_coefficient_valuation_bounds (a : Fin 2) (l : Fin (Γ.r a)) (i : Fin m) : A := weighted_homogeneous_sum_height_bounds (fun μ => u (.inr (.inl (.inl ⟨a, l, μ⟩)))) fun l => u (.inl (.inr (i, l)))
def relation_element_coefficient_valuation_bounds (a : Fin 2) (J : Fin m → Fin (Γ.r a)) : A := ∑ T, u (.inr (.inl (.inr (.inr ⟨a, J, T⟩)))) * ∏ i, generator_map_coefficient_valuation_bounds Γ u a (T i) i
def bounded_poly_property : Option (extended_index_type_sieve_bilinear_intersection_axioms Γ) → A
  | none => (∏ w, u (.inr (.inl (.inr (.inl (w, none)))))) * ((∏ a, (of fun i l => generator_map_coefficient_valuation_bounds Γ u a l (Γ.em a i)).det *
      (of fun J J' => u (.inr (.inl (.inr (.inr ⟨a, J, J'⟩))))).det) * ∏ o, u (.inr (.inr o)))
  | some (.inl l) => generator_map_coefficient_valuation_bounds Γ u 1 l Γ.i₀ - u (.inl (.inr (Γ.i₀, (Γ.if_then_pick l).1))) * generator_map_coefficient_valuation_bounds Γ u 0 (Γ.if_then_pick l).2 Γ.i₀
  | some (.inr (.inl w)) => u (.inr (.inl (.inr (.inl (w, none))))) * (u (.inl (.inr (Γ.i₀, w.1))) * generator_map_coefficient_valuation_bounds Γ u 0 w.2 Γ.i₀) -
      ∑ l, u (.inr (.inl (.inr (.inl (w, some l))))) * generator_map_coefficient_valuation_bounds Γ u 1 l Γ.i₀
  | some (.inr (.inr t)) => u (.inr (.inr (some ⟨t.1, t.2.1⟩))) * relation_element_coefficient_valuation_bounds Γ u t.1 t.2.2 - u (.inr (.inr (some ⟨t.1, t.2.2⟩))) * relation_element_coefficient_valuation_bounds Γ u t.1 t.2.1
theorem aeval_presentation_element [Algebra ℤ A] (o) : aeval (R := ℤ) u (bounded_poly_property Γ X o) = bounded_poly_property Γ u o := by
  have p : ∀ a l i, aeval (R := ℤ) u (generator_map_coefficient_valuation_bounds Γ X a l i) = generator_map_coefficient_valuation_bounds Γ u a l i := fun a l i =>
    (ring_hom_commutes_with_cubic_polynomial (aeval u : MvPolynomial _ ℤ →ₐ[ℤ] A).toRingHom _ _).trans (congrArg₂ weighted_homogeneous_sum_height_bounds (funext fun _ => aeval_X u _) (funext fun _ => aeval_X u _))
  have d : ∀ {τ : Type} [Fintype τ] [DecidableEq τ] (f : τ → τ → MvPolynomial (index_type_full_coefficient_valuation_bounds Γ) ℤ), aeval u (of f).det = (of fun i l => aeval u (f i l)).det :=
    fun f => AlgHom.map_det _ _
  rcases o with _ | _ | _ | _ <;> simp only [bounded_poly_property, relation_element_coefficient_valuation_bounds, map_mul, map_sub, map_sum, map_prod, aeval_X, p, d]
end
attribute [local irreducible] coeff_bound_at_level_j_m weighted_homogeneous_sum_height_bounds in
theorem word_length_bound_coefficient_valuation_bounds (h : M ≤ m) (h' : g₁ ≤ m) (o) : coeff_bound_at_level_j_m 12 m (bounded_poly_property Γ X o) := by
  have l := Γ.le
  have r : ∀ a, Γ.r a ≤ m := Fin.forall_fin_two.2 ⟨by omega, by omega⟩
  have c : ∀ a n, Fintype.card (Fin m → Fin (Γ.r a)) ≤ T (n + 2) m := fun a n => pi_card_le_T fin_card_le_T (fin_card_le_T (by have := r a; omega))
  have p : ∀ a l i, coeff_bound_at_level_j_m 4 m (generator_map_coefficient_valuation_bounds Γ X a l i) := fun a l i => height_bound_coefficient_valuation_bounds_2 h (by have := a.2; omega) (fun _ => variable_satisfies_coeff_bound _) fun _ => variable_satisfies_coeff_bound _
  have s : ∀ a J, coeff_bound_at_level_j_m 7 m (relation_element_coefficient_valuation_bounds Γ X a J) := fun a J => height_sum_coefficient_valuation_bounds (c a 4) fun T => (variable_satisfies_coeff_bound _).mul (height_prod fin_card_le_T fun i => p _ _ _)
  rcases o with _ | _ | _ | _ <;> rw [bounded_poly_property]
  · exact (coeff_bound_at_level_j_m.mul (j := 9) (height_prod (prod_card_le_T fin_card_le_T fin_card_le_T) fun _ => variable_satisfies_coeff_bound _) (coeff_bound_at_level_j_m.mul (height_prod fin_card_le_T fun a => (height_matrix_det_coefficient_valuation_bounds (fin_card_le_T (by have := r a; omega))
      fun _ _ => p _ _ _).mul (height_matrix_det_coefficient_valuation_bounds (c a 2) fun _ _ => variable_satisfies_coeff_bound _)) (height_prod (option_card_le_T (sigma_card_le_T fun a => c a 3)) fun _ => variable_satisfies_coeff_bound _))).up
  · exact (coeff_bound_at_level_j_m.sub_2 (j := 5) (p _ _ _).up ((variable_satisfies_coeff_bound _).mul (p _ _ _))).up
  · exact (((variable_satisfies_coeff_bound _).mul ((variable_satisfies_coeff_bound _).mul (p _ _ _))).sub_2 (height_sum_coefficient_valuation_bounds fin_card_le_T fun _ => (variable_satisfies_coeff_bound _).mul (p _ _ _))).up
  · exact (((variable_satisfies_coeff_bound _).mul (s _ _)).sub_2 ((variable_satisfies_coeff_bound _).mul (s _ _))).up
theorem growth_bounds_and_global_properties {a x : ℕ} (h : a ≤ 9 * x + 999) : T a x ≤ W x := (tower_function_upper_bound a x).trans (iterate_monotone_approximation_growth_bounds
  ((show a + x + 4 ≤ 10 * (x + 200) by omega).trans (T_monotone_in_both_args (product_closed_under_T (j := 0) (m := x) constant_bound_in_T constant_bound_in_T))) 1)
theorem W_monotone {x y : ℕ} (h : x ≤ y) : W x ≤ W y := iterate_monotone_approximation_growth_bounds (shifted_iterate_monotone le_rfl h) 1
theorem W_ge_identity (x : ℕ) : x ≤ W x := (shifted_iterate_le_self 0 x).trans (growth_bounds_and_global_properties zero_le)
theorem parametric_inequality_bound_diophantine_height_inequalities {h e s t k w m U V : ℝ} (e0 : 0 < e) (l : m ≤ e) (kronecker_delta_index : 0 ≤ w * U) (q : e * h ≤ (s + 1) * e * (s * (k * U)) + m * (w * U) +
    e * ((s + t) * (k * U) + V)) : h ≤ ((s + 1) * s * k + w + (s + t) * k) * U + V :=
  le_of_mul_le_mul_left (by nlinarith [mul_le_mul_of_nonneg_right l kronecker_delta_index]) e0

attribute [local irreducible] W hilbert_function_degree_bounds.T weighted_homogeneous_sum_height_bounds weighted_sum_sieve_parameters_and_approximation in
set_option maxHeartbeats 1600000 in
theorem chain_to_matrix_bound_holds_height_bounds : chain_to_matrix_bound := fun main_result_137 gen h_chain_bound_2 helper_prop_in_P M κ δ D k G ok k' j m G₀ U ceil_t_pow mul_decompose_succ valuation_ratio_of_bases g_at_base g1 subfield_containment_prop low R => by
  have integral_operator_analytic := ok.le
  have l1 := R.le
  have sum_type_cardinality_bound := (shifted_iterate_le_self 50 j).trans valuation_ratio_of_bases
  have two := D.two
  obtain ⟨Γ⟩ := gen M κ δ k' j G₀ U D R (by omega) mul_decompose_succ m valuation_ratio_of_bases (main_result_137 M κ δ k' j G₀ U D R (by omega) mul_decompose_succ)
  obtain ⟨nil, snoc⟩ := h_chain_bound_2 M κ δ k' j G₀ U D R (by omega) mul_decompose_succ (W (W m)) g_at_base
  have H1_pi_plus_terms_le_exp_T := Γ.le.trans valuation_ratio_of_bases
  have r : ∀ a, Γ.r a ≤ m := Fin.forall_fin_two.2 ⟨by omega, by omega⟩
  have cf : ∀ a n, Fintype.card (Fin m → Fin (Γ.r a)) ≤ T (n + 2) m := fun a n => pi_card_le_T fin_card_le_T (fin_card_le_T (by have := r a; omega))
  have wl : ∀ a n, k' ≤ n → Γ.w a ≤ T 2 n := fun a n h => (Γ.tower_bound_170 a).trans (product_closed_under_T constant_bound_in_T ((add_assoc _ _ _).trans_le (sum_closed_under_T constant_bound_in_T constant_bound_in_T)))
  obtain ⟨c, φ, H⟩ := helper_prop_in_P Γ.L _ _ (index_type_main Γ) (index_type_option Γ) (extended_index_type_sieve_bilinear_intersection_axioms Γ) (Fin 2) _ (fun a => Fin m → Fin (Γ.r a)) Γ.n (T (9 * m + 120) m) (δ ^ m) Γ.derivation_structure_standard_etale_charts Γ.v
    (index_reindexing_map R m ∘ Γ.S) (Sum.elim (fun t => Γ.c t.1 t.2.1 t.2.2) (Sum.elim (fun t => Γ.d t.1 t.2) fun t => Γ.C t.1 t.2.1 t.2.2)) Γ.p (bounded_poly_property Γ X)
    (fun a J => some ⟨a, J⟩) none (fun a => succ_from_bound R (Γ.w a) m X) R.b ok.deg Γ.main_result_3_2 Γ.fg_implies_finite_span
    (T_monotone_in_both_args (sum_closed_under_T (j := 8) (sum_closed_under_T (sum_closed_under_T (sum_card_le_T (sigma_card_le_T fun a => prod_card_le_T (fin_card_le_T (by have := r a; omega)) (pi_card_le_T fin_card_le_T (fin_card_le_T (by have := a.2; omega))))
      (sum_card_le_T (prod_card_le_T (prod_card_le_T fin_card_le_T fin_card_le_T) (option_card_le_T fin_card_le_T)) (sigma_card_le_T fun a => prod_card_le_T (cf a 0) (cf a 0)))) (option_card_le_T (sigma_card_le_T fun a => cf a 2))) (power_closed_under_T constant_bound_in_T constant_bound_in_T))
      ((Fin.sum_univ_two _).trans_le (sum_closed_under_T (sum_closed_under_T (cf 0 4) (prod_card_le_T (option_card_le_T fin_card_le_T) (pi_card_le_T fin_card_le_T fin_card_le_T))) (sum_closed_under_T (cf 1 4) (prod_card_le_T (option_card_le_T fin_card_le_T) (pi_card_le_T fin_card_le_T fin_card_le_T)))))))
    (pow_pos (by omega) m) (Sum.rec (fun _ => Γ.deg.1 _ _ _) (Sum.rec (fun _ => Γ.deg.2.1 _ _) fun _ => Γ.deg.2.2.1 _ _ _)) Γ.deg.2.2.2
    (fun o => (word_length_bound_coefficient_valuation_bounds Γ (by omega) valuation_ratio_of_bases o).up) (fun a o => (height_bound_coefficient_valuation_bounds_3 R (by omega) (by omega) le_rfl le_rfl (T_monotone_in_both_args (wl a m (by omega))) o).up)
    (fun o => by
      rw [aeval_presentation_element]
      rcases o with _ | l | w | t <;> simp only [bounded_poly_property, relation_element_coefficient_valuation_bounds, generator_map_coefficient_valuation_bounds, Sum.elim_inl, Sum.elim_inr, ← Γ.hP, sub_eq_zero]
      exacts [iff_of_false (mul_ne_zero (prod_ne_zero_iff.2 fun w _ => (Γ.hd w).1) (mul_ne_zero (prod_ne_zero_iff.2 fun a _ =>
        mul_ne_zero (Γ.ind a) (Γ.det a)) (prod_ne_zero_iff.2 fun o _ => Γ.ne o))) fun h => h rfl, iff_of_true (Γ.generic_point_eq l) nofun,
        iff_of_true (Γ.hd w).2 nofun, iff_of_true (Γ.prop _ _ _) nofun]) (Γ.ne none) fun a J => by
      rw [funext (aeval_X_2 R (Γ.w a) m Γ.v)]; exact Γ.reg a J
  obtain ⟨u, hu⟩ : ∃ u : (Fin m → Fin (M + 1) → carrier_type) → index_type_full_coefficient_valuation_bounds Γ → dual_algebraic_closure_Q, ∀ z, u z =
    Sum.elim (fun l => ((Sum.elim R.b z.uncurry l : carrier_type) : dual_algebraic_closure_Q)) (Sum.elim c (φ z.uncurry)) := ⟨_, fun _ => rfl⟩
  replace H := fun (z : Fin m → Fin (M + 1) → carrier_type) (h : ∀ i, (fun l => (z i l : dual_algebraic_closure_Q)) ∈ D.P (W (W m)) ∧ z i (R.e 0) = 1 ∧
      eval (fun l => (z i l : dual_algebraic_closure_Q)) R.Δ ≠ 0) => H z.uncurry (u z) (hu z) (by
    convert Γ.spec (fun i l => z i l) fun i => ⟨(h i).1.2.1, congrArg Subtype.val (h i).2.1, (h i).2.2⟩ using 1
    rw [hu]; exact funext (Sum.rec (fun _ => rfl) fun _ => rfl))
  simp only [aeval_presentation_element, aeval_X_2] at H
  have nat_index_eq : (1 : ℝ) ≤ k' := Nat.one_le_cast.2 (by omega)
  have hb : ∀ i, weighted_sum_sieve_parameters_and_approximation ![1, (R.b i : dual_algebraic_closure_Q)] ≤ k' * U := fun i => by
    rw [show ![1, (R.b i : dual_algebraic_closure_Q)] = algebraMap carrier_type dual_algebraic_closure_Q ∘ ![1, R.b i] from funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩), C.jacobian_nonvanishing_height_bounds.norm_compatible_with_embedding]
    exact R.low i
  have half_rank : δ ^ m * 1 ≤ W (W m) := ((mul_one _).trans_le ((T_inequality_via_sum_indices 2 0 ((Le.le_of_le_R constant_bound_in_T).pow (Le.le_of_le_R constant_bound_in_T)) le_rfl).trans
    (growth_bounds_and_global_properties (x := m) (by omega)))).trans (W_ge_identity _)
  have lw : ∀ x ∈ D.P 1, weighted_sum_sieve_parameters_and_approximation x ≤ U := fun x h => one_mulVec x ▸ low x h
  have ww : W (T 9 (T (9 * m + 120) m)) ≤ W (W m) := W_monotone ((tower_le_monotone le_rfl).trans (growth_bounds_and_global_properties (by omega)))
  have H2 := fun z h (e : ¬ has_small_degree_annihilator (W (W m)) (Sum.elim R.b (Function.uncurry z) ∘ index_reindexing_map R m)) => (H z h).2 (k' * U)
    (one_le_mul_of_one_le_of_one_le nat_index_eq subfield_containment_prop)
    (fun ⟨Q, a, b, d⟩ => e (B.eigenvalue_lattice_bounds.multi_poly_index_map Γ.S Γ.S.injective (fun _ => rfl) ⟨Q, a, C.approximation_maps_construction.monotone_in_degree_ball_containment_valuation_properties ww b, d⟩)) (by
      rw [hu]
      refine Sum.rec hb fun p => le_trans ?_ (((embedding_data_multivariate_system_framework.composition_height_bound_birational_change _ ![R.e 0, p.2]).trans (lw _ (D.P_monotone_decreasing (le_trans (Nat.mul_pos (pow_pos (by omega) m) one_pos) half_rank) (h p.1).1))).trans
        (le_mul_of_one_le_left (by linarith) nat_index_eq))
      exact le_of_eq (congrArg weighted_sum_sieve_parameters_and_approximation (funext (Fin.forall_fin_two.2 ⟨congrArg Subtype.val (h p.1).2.1.symm, rfl⟩))))
  have snoc_extend : ∀ l < m, ∀ x, gt_implies_trivial_gt R (W (W m)) l x → ∃ H, D.exists_nonvanishing_homogeneous (W (W (W m))) H ∧ ∀ z ∈ D.P (W (W (W m))), eval z H ≠ 0 → gt_implies_trivial_gt R (W (W m)) (l + 1) (Fin.snoc x z) :=
    fun l q x h => (snoc l x h).imp fun H a => ⟨⟨a.1.1, a.1.2.imp fun e b => ⟨b.1.trans ((tower_le_monotone (k := 2) (by
      have := (W_ge_identity m).trans (W_ge_identity _)
      exact sum_closed_under_T (sum_closed_under_T constant_bound_in_T constant_bound_in_T) (product_closed_under_T constant_bound_in_T constant_bound_in_T))).trans (growth_bounds_and_global_properties (by omega))), b.2⟩⟩, fun z h => a.2 z (D.P_monotone_decreasing (W_ge_identity _) h)⟩
  obtain ⟨_, _, z₀, h₀, e₀⟩ : ∃ x, gt_implies_trivial_gt R (W (W m)) m x := Nat.le_induction (P := fun l _ => l ≤ m → ∃ x, gt_implies_trivial_gt R (W (W m)) l x)
    (fun _ => ⟨_, nil⟩) (fun l _ i q => (i (by omega)).elim fun x h => (snoc_extend l q x h).elim fun H a =>
      (ok.dense H ⟨a.1.1, a.1.2.imp fun e b => ⟨b.1.trans g1, b.2⟩⟩).elim fun z b => ⟨_, a.2 z (D.P_monotone_decreasing g1 b.1) b.2⟩) m m.zero_le le_rfl
  replace h₀ := fun i => (h₀ i).2.2
  have n₀ := (H2 z₀ h₀ e₀).1
  simp only [bounded_poly_property, mul_ne_zero_iff, prod_ne_zero_iff, mem_univ, forall_const] at n₀
  obtain ⟨P, hP⟩ : ∃ P : ∀ a, Fin (Γ.r a) → tangent_space_structure M dual_algebraic_closure_Q, ∀ a l, P a l = C.main_result_6_2 fun μ => c (.inl ⟨a, l, μ⟩) := ⟨_, fun _ _ => rfl⟩
  have hom : ∀ a l, (P a l).IsHomogeneous (Γ.E + 1 + a) := fun a l => hP a l ▸ homogeneous_poly_is_homogeneous_coefficient_valuation_bounds _
  have ev : ∀ z a l i, generator_map_coefficient_valuation_bounds Γ (u z) a l i = aeval (fun l => (z i l : dual_algebraic_closure_Q)) (P a l) := fun z a l i => by rw [hP, aeval_of_homogeneous_poly_eq_witness, hu]; rfl
  have nonunit_shift_preserves_nonunit : ∀ z t, u z (.inr (.inl t)) = c t := fun z t => by rw [hu]; rfl
  have coordinate_condition_implies_unit_variable : ∀ z t, u z (.inl (.inr t)) = z t.1 t.2 := fun z t => by rw [hu]; rfl
  have hx : ∀ i l, (X i * P 0 l).IsHomogeneous (Γ.E + 1 + 1) := fun i l => by
    rw [mul_comm]
    exact (hom 0 l).mul (isHomogeneous_X dual_algebraic_closure_Q i)
  have vanishing_lifting : ∀ Q : tangent_space_structure M dual_algebraic_closure_Q, Q.IsHomogeneous (Γ.E + 1 + 1) → ∀ o, (∀ y : Fin (M + 1) → carrier_type, bounded_poly_property Γ (u fun _ => y) (some o) =
      aeval (fun l => (y l : dual_algebraic_closure_Q)) Q) → Q ∈ D.I := fun Q q o h => by_contra fun n => by
    obtain ⟨d0, e, d1, d2⟩ := R.off
    obtain ⟨x, a, b⟩ := ok.dense (Q * (R.Δ * X (R.e 0))) ⟨fun t => (D.prime.mem_or_mem t).elim n fun t => (D.prime.mem_or_mem t).elim d0
      fun t => X_ne_zero _ (R.ind (X 0) (by rwa [rename_X])), _, le_trans ((sum_closed_under_T (j := 0) constant_bound_in_T constant_bound_in_T).trans ((growth_bounds_and_global_properties (x := m) (by omega)).trans
        ((W_ge_identity _).trans (W_ge_identity _)))) g1, q.mul (d2.mul (isHomogeneous_X _ _))⟩
    simp only [map_mul, eval_X, mul_ne_zero_iff] at b
    obtain ⟨y, parameter_y_at_least_one, y2, h_zero_set_cover⟩ := normalize_nonzero_coord a b.2.2
    rw [h_zero_set_cover, GoodValuationFamily.ev_smul_tree_pullback_submodule_2 q, GoodValuationFamily.ev_smul_tree_pullback_submodule_2 d2] at b
    exact right_ne_zero_of_mul b.1 ((h y).symm.trans ((H _ fun _ => ⟨D.P_monotone_decreasing ((W_ge_identity _).trans g1) y2, parameter_y_at_least_one, right_ne_zero_of_mul b.2.1⟩).1 o))
  refine ⟨⟨⟨Γ.E, Γ.r, P, hom, fun a => Fintype.linearIndependent_iff.2 fun t e => congrFun (eq_zero_of_mulVec_eq_zero (n₀.2.1 a).1
    (funext fun i => ?_)), le_antisymm (Submodule.span_le.2 (Set.range_subset_iff.2 fun l => Submodule.subset_span ⟨Γ.if_then_pick l,
      (Ideal.Quotient.eq.2 (vanishing_lifting _ ((hom 1 l).sub (hx _ _)) (.inl l) fun y => by
        simp only [bounded_poly_property, ev, coordinate_condition_implies_unit_variable, map_sub, map_mul, aeval_X])).symm⟩)) (Submodule.span_le.2 (Set.range_subset_iff.2 fun w => ?_)), Γ.pos⟩,
    Γ.le, fun a => of fun J J' => c (.inr (.inr ⟨a, J, J'⟩)), fun a => by simpa only [nonunit_shift_preserves_nonunit] using (n₀.2.1 a).2, gt_implies_trivial_gt R (W (W m)), nil,
    fun l x t t0 ⟨s, z, h, e⟩ => ⟨fun i => t i * s i, z, fun i => ⟨mul_ne_zero (t0 i) (h i).1, by rw [mul_smul, ← (h i).2.1], (h i).2.2⟩, e⟩,
    snoc_extend, fun x ⟨s, z, h, e⟩ a => ?_⟩⟩
  · have : aeval (fun l => (z₀ (Γ.em a i) l : dual_algebraic_closure_Q)) (∑ l, t l • P a l) = 0 := (h₀ _).1.2.1 (Ideal.Quotient.eq_zero_iff_mem.1
      ((map_sum (Ideal.Quotient.mkₐ dual_algebraic_closure_Q D.I) _ _).trans e))
    simpa only [map_sum, map_smul, smul_eq_mul, mulVec, dotProduct, of_apply, ev, mul_comm, Pi.zero_apply] using this
  · have := Ideal.Quotient.eq.2 (vanishing_lifting (c (.inr (.inl (w, none))) • (X w.1 * P 0 w.2) - ∑ l, c (.inr (.inl (w, some l))) • P 1 l)
      ((homogeneousSubmodule _ dual_algebraic_closure_Q _).sub_mem (Submodule.smul_mem _ _ (hx _ _)) (Submodule.sum_mem _ fun l _ =>
        Submodule.smul_mem _ _ (hom 1 l))) (.inr (.inl w)) fun y => by
          simp only [bounded_poly_property, ev, coordinate_condition_implies_unit_variable, nonunit_shift_preserves_nonunit, map_sub, map_mul, map_sum, map_smul, smul_eq_mul, aeval_X])
    refine (Submodule.smul_mem_iff _ ((nonunit_shift_preserves_nonunit z₀ _).symm.trans_ne (n₀.1 w))).1 ?_
    rw [show c (.inr (.inl (w, none))) • Ideal.Quotient.mk D.I (X w.1 * P 0 w.2) = ∑ l, c (.inr (.inl (w, some l))) •
      Ideal.Quotient.mk D.I (P 1 l) from this.trans (map_sum (Ideal.Quotient.mkₐ dual_algebraic_closure_Q D.I) _ _)]
    exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
  have h' := fun i => (h i).2.2
  obtain ⟨n, q⟩ := H2 z h' e
  simp only [bounded_poly_property, mul_ne_zero_iff, prod_ne_zero_iff, mem_univ, forall_const] at n
  replace q := q a fun O b => by
    choose l p using fun i => sup_valuation_attained_coefficient_valuation_bounds O (z i)
    refine ⟨∏ i, X (.inr (i, l i)) ^ Γ.w a, (valuation_formula_coefficient_valuation_bounds R O _ _ _).trans ?_⟩
    rw [max_eq_left (show value_group_of_family O (Sum.elim R.b z.uncurry ∘ .inl) ≤ 1 from Finset.sup_le fun i _ => (O.valuation_le_one_iff _).2 (b i)),
      one_pow, one_mul, map_prod, map_prod, ← prod_pow]
    exact prod_congr rfl fun i _ => (congrArg (· ^ _) (map_aeval_2 R ok (h' i).1 O b m)).trans (by rw [p, map_pow, aeval_X, map_pow, pow_right_comm]; rfl)
  obtain ⟨t, ht⟩ : ∃ t : dual_algebraic_closure_Q, (of fun J J' => c (.inr (.inr ⟨a, J, J'⟩))) *ᵥ to_function (P a) x = t • fun J => u z (.inr (.inr (some ⟨a, J⟩))) := by
    rcases isEmpty_or_nonempty (Fin m → Fin (Γ.r a)) with _ | ⟨⟨J₀⟩⟩
    · exact ⟨0, Subsingleton.elim _ _⟩
    refine ⟨(∏ i, s i ^ (Γ.E + 1 + a)) * (relation_element_coefficient_valuation_bounds Γ (u z) a J₀ / u z (.inr (.inr (some ⟨a, J₀⟩)))), funext fun J => ?_⟩
    have choice_I2_lower_bound : u z (.inr (.inr (some ⟨a, J₀⟩))) * relation_element_coefficient_valuation_bounds Γ (u z) a J = u z (.inr (.inr (some ⟨a, J⟩))) * relation_element_coefficient_valuation_bounds Γ (u z) a J₀ :=
      sub_eq_zero.1 ((H z h').1 (.inr (.inr ⟨a, J₀, J⟩)))
    show _ = _ * _ * u z (.inr (.inr (some ⟨a, J⟩)))
    rw [mul_assoc, div_mul_eq_mul_div, mul_comm (relation_element_coefficient_valuation_bounds Γ _ a J₀), ← choice_I2_lower_bound, mul_div_cancel_left₀ _ (n.2.2 _), relation_element_coefficient_valuation_bounds, mul_sum]
    refine sum_congr rfl fun T _ => ?_
    rw [mul_left_comm, nonunit_shift_preserves_nonunit, ← prod_mul_distrib]
    exact congrArg _ (prod_congr rfl fun i _ => by rw [ev, (h i).2.1]; exact GoodValuationFamily.ev_smul_tree_pullback_submodule_2 (hom a _) _ _)
  have box_power : weighted_sum_sieve_parameters_and_approximation (succ_from_bound R (Γ.w a) m (u z ∘ .inl)) ≤ (R.s + 1) * (δ ^ m : ℕ) * (R.s * (k' * U)) + m * (Γ.w a * U) := by
    rw [hu]
    refine (valuation_mul_pair_le (fun o : Option (Fin R.s) => o.elim 1 (fun i => (R.b i : dual_algebraic_closure_Q)) ^ ((R.s + 1) * δ ^ m)) fun J : Fin m → Fin (M + 1) =>
      ∏ i, (fun x l => weighted_homogeneous_sum_height_bounds ((fun i => (R.b i : dual_algebraic_closure_Q)) ∘ R.f l) x)^[m] (fun l => (z i l : dual_algebraic_closure_Q)) (J i) ^ Γ.w a).trans (add_le_add ?_
        ((valuation_prod_le_sum_coefficient_valuation_bounds m fun i l => (fun x l => weighted_homogeneous_sum_height_bounds ((fun i => (R.b i : dual_algebraic_closure_Q)) ∘ R.f l) x)^[m] (fun l => (z i l : dual_algebraic_closure_Q)) l ^ Γ.w a).trans
          ((sum_le_card_nsmul _ _ (Γ.w a * U) fun i _ => ?_).trans_eq (by rw [card_fin, nsmul_eq_mul]))))
    · rw [height_pow_reduction_valuation_roth, Nat.cast_mul, Nat.cast_succ]
      exact mul_le_mul_of_nonneg_left ((valuation_option_elim_le _).trans ((sum_le_card_nsmul _ _ _ fun i _ => hb i).trans_eq
        (by rw [card_fin, nsmul_eq_mul]))) (by positivity)
    · obtain ⟨t, y, p, e⟩ := iterated_map_scalar_decomposition R ok m 1 (D.P_monotone_decreasing half_rank (h' i).1)
      rw [height_pow_reduction_valuation_roth, e]
      exact mul_le_mul_of_nonneg_left ((scalar_mult_norm_le t y).trans (lw y p)) (Nat.cast_nonneg _)
  rw [Fintype.card_fin] at q
  refine (congrArg weighted_sum_sieve_parameters_and_approximation ht).trans_le ((scalar_mult_norm_le _ _).trans (le_trans (le_of_eq (congrArg weighted_sum_sieve_parameters_and_approximation (funext fun J => congrFun (hu z) _))) ((parametric_inequality_bound_diophantine_height_inequalities (Nat.cast_pos.2 (pow_pos
    (by omega) m)) (Nat.cast_le.2 (Nat.lt_pow_self two).le) (mul_nonneg (Nat.cast_nonneg _) (by linarith)) (q.trans (add_le_add box_power le_rfl))).trans
      (add_le_add (mul_le_mul_of_nonneg_right ?_ (by linarith)) (mul_le_mul_of_nonneg_right (Nat.cast_le.2 ww) (zero_le_one.trans height_bound_class.one))))))
  exact_mod_cast (sum_closed_under_T (j := 6) (T_monotone_in_both_args (sum_closed_under_T (product_closed_under_T (product_closed_under_T constant_bound_in_T constant_bound_in_T) constant_bound_in_T) (wl a k' le_rfl))) (product_closed_under_T constant_bound_in_T constant_bound_in_T) :
    (R.s + 1) * R.s * k' + Γ.w a + (R.s + 1) * k' ≤ T 7 k')

end
end effective_nullstellensatz_2.P
