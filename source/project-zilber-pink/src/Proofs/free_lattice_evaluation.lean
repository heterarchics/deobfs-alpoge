import Proofs.structural_property_lifting
import Proofs.monotone_in_bound
import Proofs.homogeneous_element_algebra

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.C.jacobian_nonvanishing_height_bounds
open MvPolynomial hiding funext
open almost_complex_lattice_automorphic almost_complex_lattice_automorphic.evaluation_subspace Fintype
open evaluation_subspace.P (local_inclusion_map_is_injective_graded_algebra_evaluation_complex)
open arithmetic_galois_representation_data (structure_equiv_lift algebraic_closure_Q_in_C)
open M (variable_radius_two multiplicative_submultiplicative galois_analytic_division_framework bounded_integral_matrix field_data)
open tower_exp_and_integral_bounds (denominator_monotone mv_poly_height_bound_mono constant_polynomial_valuation variable_satisfies rank_preserved_under_injective_rename)
open scoped Classical
variable {T : structure_equiv_lift} {m : T.main_structure_graded_algebra_evaluation_complex} {R R' b e j n : ℕ} {F : ℕ → ℕ} {x : T.X} {Φ u : T.R} {f : T.F}

theorem val_map_mul {G : Subgroup T.G} {z : ℂ} (h : Val G x f z) (q : T.φ f * T.ι u = T.ι Φ) : z * T.ev x u = T.ev x Φ := by
  obtain ⟨_, p, -, g, -, -, -, g_at_base, a, c⟩ := h
  refine mul_right_cancel₀ g_at_base ?_
  rw [mul_right_comm, c, ← map_mul, ← map_mul]
  exact congrArg _ (local_inclusion_map_is_injective_graded_algebra_evaluation_complex (by rw [map_mul, map_mul, ← a, ← q, mul_right_comm]))
theorem beta_characterization_via_ring_hom (h : field_data x) : ∃ ε, height_growth_structure x ε := by
  obtain ⟨L, ε, a, -⟩ := valuation_subring_existence_frame_derivation_lift T ⊥ x
  have : ∀ f, f ∈ L := fun f => by
    obtain ⟨j, p, g, p1, g1, e⟩ := (T.range_characterization_of_embedding _).1 ⟨f, rfl⟩
    obtain rfl | g_at_base := eq_or_ne g 0
    · rw [(map_eq_zero T.φ).1 (e.trans (by simp))]; exact L.zero_mem
    have := (map_ne_zero_iff _ h).2 g_at_base
    exact ((a f _).1 ⟨j, p, valuation_bot_universal p, g, valuation_bot_universal g, p1, g1, this, e ▸ div_mul_cancel₀ _ ((map_ne_zero_iff _ local_inclusion_map_is_injective_graded_algebra_evaluation_complex).2 g_at_base),
      div_mul_cancel₀ _ this⟩).1
  exact ⟨ε.comp ((RingHom.id _).codRestrict L this), h, fun f => (a f _).2 ⟨this f, rfl⟩⟩
theorem monotone_in_ring_extension (h : galois_analytic_division_framework m R) (l : R ≤ R') : galois_analytic_division_framework m R' := ⟨le_trans h.1 l, h.2.1.trans l, h.2.2.1.trans l, h.2.2.2.1.trans l,
  h.2.2.2.2.1.trans l, fun w a w' a' q => h.2.2.2.2.2 w a w' a' fun P Q p r => q P Q (mv_poly_height_bound_mono p l) (mv_poly_height_bound_mono r l)⟩
theorem preserves_property_up (h : multiplicative_submultiplicative m R Φ) (l : R ≤ R') : multiplicative_submultiplicative m R' Φ := h.imp fun _ q => ⟨mv_poly_height_bound_mono q.1 l, q.2⟩
theorem family_predicate_lift (h : galois_analytic_division_framework m b) : bounded_complexity_structure b fun j => multiplicative_submultiplicative m (A j b) := relation_holds_for_all_levels (c := algebraMap algebraic_closure_Q_in_C T.R) (ρ := m.z) h.1 h.2.1
theorem nonvanishing_evaluation_implies_nonzero (h : T.ev x u ≠ 0) : T.ι u ≠ 0 := (map_ne_zero_iff _ local_inclusion_map_is_injective_graded_algebra_evaluation_complex).2 fun z => h (by rw [z, map_zero])
theorem nonvanishing_components {a : local_chart_structure_nonvanishing_interpolation m n} (h : a.monotone_predicate_le x) : variable_radius_two m x (a.I 0) ≠ 0 ∧ T.ev x (m.J a.I) ≠ 0 := mul_ne_zero_iff.1 ((map_mul _ _ _).symm.trans_ne h)
theorem eval_option_to_var {i : m.κ} (z : T.ι (m.z i) ≠ 0) (h : multiplicative_submultiplicative m (A j b) Φ) (d : T.cyclic_vector_property_cartan_subalgebra_spectral e Φ) :
    ∃ y, T.φ y * T.ι (m.z i) ^ e = T.ι Φ ∧ strong_transcendental_witness b (coeff_ring_hom T) (preimage_ratio_under_phi m i) j y := by
  obtain ⟨P, p, rfl⟩ := h
  obtain ⟨h1, h2⟩ := valuation_sum_decomposition_frame_derivation_lift_3 d (fun i => aeval_homogeneous_has_bounded_order m (homogeneousComponent_isHomogeneous i P))
    (show _ = ∑ i ∈ Finset.range (P.totalDegree + 1), _ by rw [← map_sum, sum_homogeneousComponent])
  have s : ∀ a, (homogeneousComponent e P).coeff a = 0 ∨ (homogeneousComponent e P).coeff a = P.coeff a := fun a => by
    rw [coeff_homogeneousComponent]; split_ifs <;> simp
  refine ⟨eval_hom_at_i0 m i (homogeneousComponent e P), ?_, _, ⟨(Finset.sup_mono fun a v => mem_support_iff.2 fun w => mem_support_iff.1 v
    ((s a).elim id (·.trans w))).trans p.1, fun a => (s a).elim (· ▸ tower_exp_and_integral_bounds.zero_bounded_tower_exp_and_integral_bounds (tower_exp_and_integral_bounds.predicate_implies_R_at_least_one (p.2 a))) (· ▸ p.2 a)⟩, rfl⟩
  rw [eval_hom_phi_formula m i z (homogeneousComponent_isHomogeneous e P), div_mul_cancel₀ _ (pow_ne_zero _ z)]
  by_cases l : e ∈ Finset.range (P.totalDegree + 1)
  · rw [h1 e l, if_pos rfl]
  · rw [h2 l, homogeneousComponent_eq_zero _ _ (by simpa using l), map_zero]
theorem eval_monomial_eq (c : m.κ →₀ ℕ) : m.monomial_two_var c = aeval m.z (monomial c (1 : algebraic_closure_Q_in_C)) := by rw [aeval_monomial, map_one, one_mul]; rfl
theorem monomial_one_is_unit (h : galois_analytic_division_framework m b) {c} (k : c ∈ m.χ) : analytic_path_structure b (monomial c (1 : algebraic_closure_Q_in_C)) :=
  ⟨(isHomogeneous_monomial _ (m.degree_eq_e.2 c k)).totalDegree_le.trans h.2.2.1, tower_exp_and_integral_bounds.integral_monomial_coeff ((bounded_complexity_holds_for_K h.1).cross_block_apply (j := 0) (.inr (.inl rfl))) _⟩
theorem predicate_holds_for_index (a : local_chart_structure_nonvanishing_interpolation m n) (h : a.monotone_predicate_le x) : T.cyclic_vector_property_cartan_subalgebra_spectral (T.k * (T.n + 1) + 1) (m.J a.I) := by
  obtain ⟨I, rfl, t, d, ht⟩ := a
  exact vanishing_from_ratio_condition m I t (fun b => (ht b).1) fun z => h (by rw [z, mul_zero, map_zero])
theorem omega_T_property (g : fast_growing_structure F) (partial_in_weierstrass : M.h_prime_avoidance_finite_basis F) (valuation_implies_property_preservation : property_preservation F) (matrix_eq_entrywise : M.main_conclusion_algebraic_characterization F) (s : bounded_integral_matrix m R) (a : local_chart_structure_nonvanishing_interpolation m n) (h : a.monotone_predicate_le x) (i l) : ∃ r,
    T.cyclic_vector_property_cartan_subalgebra_spectral (T.k * (T.n + 1) + 1) r ∧ multiplicative_submultiplicative m (F^[8] R) r ∧ T.φ (a.d i (preimage_ratio_under_phi m (a.I 0) l)) * T.ι (m.J a.I) = T.ι r := by
  obtain ⟨r, r1, r2, minimum_exponential_sum_implies_zero_derivative⟩ : ∃ r ∈ T.span_implies m.Γ, T.cyclic_vector_property_cartan_subalgebra_spectral (T.k * (T.n + 1) + 1) r ∧ T.φ (a.d i (preimage_ratio_under_phi m (a.I 0) l)) * T.ι (m.J a.I) = T.ι r := by
    obtain ⟨I, rfl, t, d, ht⟩ := a
    exact derivation_image_in_valuation_ring m I t d (fun b => (ht b).1) (fun i b => (ht b).2 i) x h i l
  obtain ⟨ξ, ge⟩ := (partial_in_weierstrass T m R s.1).2.1
  obtain ⟨ε, p⟩ := beta_characterization_via_ring_hom ge
  have s' := fun j : ℕ => monotone_in_ring_extension s.1 (J.iterated_ack5_le_ack6 g j.zero_le R)
  have st := fun j => (Function.iterate_succ_apply' F j R).ge
  have v : a.monotone_predicate_le ξ := (map_ne_zero_iff _ ge).2 fun z => h (by rw [z, map_zero])
  have v0 := (nonvanishing_components v).1
  have o := le_trans (by decide : 1 ≤ 65536) s.1.1
  have t : K.R.lie_algebra_data R (variable_radius_two m ξ) (ε (preimage_ratio_under_phi m (a.I 0) l)) :=
    ⟨Polynomial.C (X (a.I 0)) * Polynomial.X + Polynomial.C (-X l), Polynomial.natDegree_linear_le.trans o,
      fun k => by
        rcases k with _ | _ | k
        · simpa using show analytic_path_structure R (-X l : MvPolynomial m.κ algebraic_closure_Q_in_C) from ⟨by simpa using o, fun a => by
            rw [coeff_neg, coeff_X]; exact (bounded_complexity_holds_for_K s.1.1).cross_block_apply (j := 0) (by split_ifs <;> simp)⟩
        · simpa using variable_satisfies o (a.I 0)
        · simpa [Polynomial.coeff_X] using constant_polynomial_valuation (σ := m.κ) (tower_exp_and_integral_bounds.zero_bounded_tower_exp_and_integral_bounds (K := algebraic_closure_Q_in_C) o), by
        rw [Polynomial.eval₂_add, Polynomial.eval₂_mul_X, Polynomial.eval₂_C, Polynomial.eval₂_C, map_neg, add_neg_eq_zero, mul_comm]
        simpa only [RingHom.coe_coe, aeval_X, variable_radius_two] using val_map_mul (p.2 _) ((congrArg (· * _) (phi_of_preimage_ratio m (a.I 0) l)).trans
          (div_mul_cancel₀ _ (nonvanishing_evaluation_implies_nonzero v0))), fun z => v0 (by simpa using congrArg (·.coeff 1) z)⟩
  obtain ⟨q, q_bracket_bound, pm_identity, ev_negation_identity, four_arg_typed_product⟩ : K.R.lie_algebra_data (F^[3] R) (variable_radius_two m ξ) (ε (a.d i (preimage_ratio_under_phi m (a.I 0) l))) := K.R.eval_preserves (K.R.algebraic_degree_monotone_algebraic_closure_and_lie_algebra
    (valuation_implies_property_preservation T m _ (s' 2) ξ ε p n a i _ v (K.R.algebraic_degree_monotone_algebraic_closure_and_lie_algebra (K.R.bounded_algebraic_implies_algebraic s.1.1 s.1.2.1 t) (diophantine_approximation_and_covering.A_9i_le_iterated_F (i := 0) g R))) (st 2)) ()
  obtain ⟨P, p1, p2⟩ := s.2 a.I
  have c := bounded_complexity_holds_for_mv_polynomials (K := algebraic_closure_Q_in_C) (s' 3).1 (s' 3).2.1
  have w : aeval (variable_radius_two m ξ) P = T.ev ξ (m.J a.I) := by rw [p2, ev_commutes_with_aeval_frame_derivation_lift_3]; rfl
  have B := s.1.1
  refine ⟨r, r2, preserves_property_up (((matrix_eq_entrywise T m _ (s' 7) r).2 ?_).2.2.1 _ ((gl_scaling_invariance.ad B (gl_scaling_invariance.filter_mul_step B (gl_scaling_invariance.base_three_property_automorphism_valuation_transfer s.1.2.2.2.2.1) (gl_scaling_invariance.ad B (j := 0) s.1.2.2.2.1 o))
    (gl_scaling_invariance.base_three_property_automorphism_valuation_transfer o)).trans (diophantine_approximation_and_covering.A_9i_le_iterated_F (i := 0) g R)) r2 r1) (st 7), minimum_exponential_sum_implies_zero_derivative⟩
  rw [Function.iterate_succ_apply']
  refine (matrix_eq_entrywise T m _ (s' 6) r).1 ξ ge (K.R.algebraic_degree_monotone_algebraic_closure_and_lie_algebra (K.R.bounded_algebraic_implies_algebraic (s' 4).1 (s' 4).2.1 ⟨q.scaleRoots P, (q.natDegree_scaleRoots P).trans_le
    (q_bracket_bound.trans (J.iterated_ack5_le_ack6 g (by decide) R)), fun k => ?_, ?_, fun z => four_arg_typed_product (Polynomial.ext fun k => ?_)⟩) (diophantine_approximation_and_covering.A_9i_le_iterated_F g R))
  · exact mv_poly_height_bound_mono (q.coeff_scaleRoots P k ▸ c.mul (c.le (i := 0) (pm_identity k)) (c.pow (j := 0) (mv_poly_height_bound_mono p1 (J.iterated_ack5_le_ack6 g (a := 0) (by decide) R))
      ((Nat.sub_le _ _).trans q_bracket_bound))) (diophantine_approximation_and_covering.A_9i_le_iterated_F g R)
  · rw [← val_map_mul (p.2 _) minimum_exponential_sum_implies_zero_derivative, mul_comm, ← w]
    exact Polynomial.scaleRoots_eval₂_eq_zero _ ev_negation_identity
  · simpa [w, (nonvanishing_components v).2] using congrArg (·.coeff k) z
section
variable {B σ : Type} [CommRing B] [Fintype σ] {q : Fin 2 → algebraic_closure_Q_in_C}
theorem conv (g : growth_param_conditions R') (n : card (Fin 2 ⊕ σ) ≤ R') (l : A j b ≤ R') (h : ∀ z, vanishing_ideal_cone_geometry (A j b) z → bounded_by_iterated R' q z) {c : algebraic_closure_Q_in_C →+* B} {ρ : σ → B}
    {y : B} (p : strong_transcendental_witness b c ρ j y) : bounded_by_iterated (A 4 R') (Sum.elim (c ∘ q) ρ) y := by
  obtain ⟨P, p, rfl⟩ := p
  obtain ⟨Q, u, v⟩ := (relation_holds_for_all_levels (c := algebraMap ℤ B) (ρ := Sum.elim (c ∘ q) ρ) g n).ev (j := 0) (f := c) (g := ρ)
    ((Fintype.card_le_of_injective _ Sum.inr_injective).trans n) (p.1.trans l) (fun a =>
      let ⟨Q, u, v⟩ := h _ (p.2 a)
      (congrArg (strong_transcendental_witness R' · (Sum.elim (c ∘ q) ρ) 0 _) (RingHom.ext_int _ _)).mp (S_element_ring_hom_map (c := algebraMap ℤ algebraic_closure_Q_in_C) (ρ := q) c Sum.inl_injective
        (fun _ => rfl) ⟨Q, (galois_height_and_weighted_combinations.two_polynomial_properties_equiv g).1 u, v⟩))
    fun t => base_case_rho_t_in_relation g (Sum.inr t)
  exact ⟨Q, (galois_height_and_weighted_combinations.two_polynomial_properties_equiv (gl_scaling_invariance.tower_one_lower_bound g)).2 u, v⟩
omit [Fintype σ] in
theorem tuple_sub {ρ : σ → B} {y : B} {S : Subring B} (s : ∀ i, ρ i ∈ S) (h : bounded_by_iterated R ρ y) : ∃ v : y ∈ S, bounded_by_iterated R (fun i => (⟨ρ i, s i⟩ : S)) ⟨y, v⟩ := by
  obtain ⟨P, p, rfl⟩ := h
  have e : aeval ρ P = (aeval (fun i => (⟨ρ i, s i⟩ : S)) P).1 := (comp_aeval_apply (f := fun i => (⟨ρ i, s i⟩ : S)) S.subtype.toIntAlgHom P).symm
  exact ⟨(congrArg (· ∈ S) e).mpr (Subtype.prop _), P, p, Subtype.ext e⟩
end
theorem smul_zero_is_zero (pt : hodge_locus_property) (s : galois_analytic_division_framework m b) (a : extended_chart_data m n) (a0 : T.ev x a.u ≠ 0) (trace_zero_sl2_subalgebra : multiplicative_submultiplicative m (A 7 b) a.u) (l : A 10 b ≤ R') {q : Fin 2 → algebraic_closure_Q_in_C}
    (k : card (Fin 2 ⊕ Option m.κ) ≤ b) (sq : ∀ i, vanishing_ideal_cone_geometry R' (q i)) {ρ : Fin 2 ⊕ Option m.κ → a.A}
    (r1 : ∀ i, T.φ (ρ (.inl i)) = T.ι (algebraMap algebraic_closure_Q_in_C T.R (q i))) (r2 : ∀ i, T.φ (ρ (.inr (some i))) = T.ι (m.z i) / T.ι (m.z (a.I 0)))
    (minimum_exponential_sum_implies_zero_derivative : T.φ (ρ (.inr none)) * T.ι a.u = T.ι (m.z (a.I 0) ^ a.e)) : complex_invariance R' fun ξ : _ → ℂ => ∃ y : a.A →+* ℂ, ξ = y ∘ ρ := by
  rintro w _ w' ξ h ⟨y, rfl⟩
  obtain ⟨-, ex, al⟩ := (pt T m n).1 a
  obtain ⟨P, p, trace_zero_sl2_subalgebra⟩ := trace_zero_sl2_subalgebra
  have v : ∀ x ε, a.shift_le_x x ε → variable_radius_two m x (a.I 0) ≠ 0 ∧ (∀ i, ε (ρ (.inl i)) = q i) ∧ (∀ i, ε (ρ (.inr (some i))) * variable_radius_two m x (a.I 0) = variable_radius_two m x i) ∧
      ε (ρ (.inr none)) * T.ev x a.u = variable_radius_two m x (a.I 0) ^ a.e := fun x ε t =>
    have z := (nonvanishing_components (evaluation_subspace.P.nonvanishing_ev_implies_condition a t.1)).1
    ⟨z, fun i => by simpa using val_map_mul (u := 1) (t.2 _) ((congrArg _ T.ι.map_one).trans ((mul_one _).trans (r1 i))), fun i => val_map_mul (t.2 _)
      (by rw [r2, div_mul_cancel₀ _ (nonvanishing_evaluation_implies_nonzero z)]), (val_map_mul (t.2 _) minimum_exponential_sum_implies_zero_derivative).trans (map_pow _ _ _)⟩
  have exists_derivative_operator : ∀ x, T.ev x a.u = aeval (variable_radius_two m x) P := fun x => by rw [trace_zero_sl2_subalgebra, ev_commutes_with_aeval_frame_derivation_lift_3]; rfl
  obtain ⟨g, x₀, t⟩ := al (fun z => a0 (by rw [z, map_zero])) y
  obtain ⟨z, v1, v2, v3⟩ := v _ _ t
  have e0 : variable_radius_two m ((Units.mk0 _ z)⁻¹ • x₀) = g ∘ (y ∘ ρ) ∘ .inr ∘ some := funext fun i => (m.integer_matrix_one i _ _).trans (by
    rw [pow_one, Units.val_inv_eq_inv_val, Units.val_mk0, inv_mul_eq_iff_eq_mul₀ z, mul_comm]; exact (v2 i).symm)
  have i_two_ge_one := Sum.inr_injective (α := Fin 2) |>.comp (Option.some_injective m.κ)
  obtain ⟨x₁, e1⟩ := s.2.2.2.2.2 _ _ _ _ (equiv_composed_with_ring_equiv_and_injection h g i_two_ge_one ((gl_scaling_invariance.base_three_property_automorphism_valuation_transfer le_rfl).trans l)) ⟨_, e0⟩
  have h' := equiv_composed_with_ring_equiv_and_injection h g Function.injective_id le_rfl
  have c := bounded_complexity_holds_for_mv_polynomials (K := algebraic_closure_Q_in_C) s.1 k
  have o : 1 ≤ A 7 b := gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements s.1 (by decide)
  have u0 : variable_radius_two m x₁ (a.I 0) = 1 := (congrFun e1 _).trans (tower_exp_and_integral_bounds.equiv_preserves_constant_value h' (denominator_monotone ((bounded_complexity_holds_for_K s.1).cross_block_apply (.inr (.inl rfl))) l)
    (mul_right_cancel₀ z ((v2 _).trans (one_mul _).symm)))
  have u1 : g (ξ (.inr none)) * T.ev x₁ a.u = 1 := by
    have := equiv_preserves_vanishing h' (mv_poly_height_bound_mono (c.sub_2 (c.mul (variable_satisfies o (.inr none)) (rank_preserved_under_injective_rename i_two_ge_one p)) (c.cross_block_apply (.inr (.inl rfl)))) l) (by
      rw [map_sub, map_mul, aeval_X, aeval_rename, map_one, sub_eq_zero]
      refine (congrArg _ ((congrArg (aeval · P) e0.symm).trans ((exists_derivative_operator _).symm.trans (a.hu.1 _ _)))).trans ((mul_left_comm _ _ _).trans
        ((congrArg _ v3).trans ?_))
      rw [← mul_pow, Units.val_inv_eq_inv_val, Units.val_mk0, inv_mul_cancel₀ z, one_pow])
    rw [map_sub, map_mul, aeval_X, aeval_rename, map_one, sub_eq_zero] at this
    rwa [exists_derivative_operator, e1]
  obtain ⟨ε, t⟩ := ex x₁ (right_ne_zero_of_mul_eq_one u1)
  obtain ⟨-, w_of_EE_identity, w_of_WEx_identity, W_cubed_zero⟩ := v _ _ t
  refine ⟨g.symm.toRingHom.comp ε, funext fun i => g.eq_symm_apply.2 ?_⟩
  rcases i with i | _ | i
  · exact (tower_exp_and_integral_bounds.equiv_preserves_constant_value h' (K.dependence_transfer.algebraic_element_preserved_forward (algebraMap algebraic_closure_Q_in_C ℂ) (sq i)) (v1 i)).trans (w_of_EE_identity i).symm
  · exact mul_right_cancel₀ t.1 (u1.trans (W_cubed_zero.trans (by rw [u0, one_pow])).symm)
  · exact (congrFun e1 i).symm.trans ((w_of_WEx_identity i).symm.trans (by rw [u0, mul_one]))
theorem ring (pt : hodge_locus_property) (s : bounded_integral_matrix m b) (a : local_chart_structure_nonvanishing_interpolation m n) (h : a.monotone_predicate_le x) {c} (k : c ∈ m.χ) (scalar_coefficient_map : T.ev x (m.monomial_two_var c) ≠ 0) (coordinate_condition_implies_unit_variable : T.ev x u ≠ 0) {E : ℕ}
    (is_unit_det_of_is_unit : T.cyclic_vector_property_cartan_subalgebra_spectral (E * (T.k * (T.n + 1) + 2)) u) (A_succ2_E1 : E ≤ A 1 b) (trace_zero_sl2_subalgebra : multiplicative_submultiplicative m (A 6 b) u) (l : A 30 b ≤ R') {q : Fin 2 → algebraic_closure_Q_in_C}
    (cd : card (Fin 2 ⊕ Option m.κ) ≤ b) (sq : ∀ i, vanishing_ideal_cone_geometry R' (q i)) (matrix_map_subtype : ∀ z, vanishing_ideal_cone_geometry (A 30 b) z → bounded_by_iterated R' q z)
    (du : ∀ i l, ∃ r, T.cyclic_vector_property_cartan_subalgebra_spectral (T.k * (T.n + 1) + 1) r ∧ multiplicative_submultiplicative m b r ∧ T.φ (a.d i (preimage_ratio_under_phi m (a.I 0) l)) * T.ι (m.J a.I) = T.ι r) :
    ∃ (a' : extended_chart_data m n) (ρ : Fin 2 ⊕ Option m.κ → a'.A) (υ : Option m.κ → T.F), a'.tolocal_chart_structure_nonvanishing_interpolation = a ∧ T.ev x a'.u ≠ 0 ∧ multiplicative_submultiplicative m (A 7 b) a'.u ∧
      ↑a'.cs = Set.range q ∧ valuation_subring_compatibility_p_adic_valuation_galois_3 (A 4 R') ρ ∧ (∀ i, T.φ (ρ (.inl i)) = T.ι (algebraMap algebraic_closure_Q_in_C T.R (q i))) ∧
      (∀ i, T.φ (ρ (.inr (some i))) = T.ι (m.z i) / T.ι (m.z (a.I 0))) ∧ ∀ S, S = strong_transcendental_witness b (coeff_ring_hom T) υ →
      (∀ f, S 30 f → ∃ v : f ∈ a'.A, bounded_by_iterated (A 4 R') ρ ⟨f, v⟩) ∧ (∀ i, S 0 (a.t i) ∧ (∀ t, S 12 (a.d i (ρ t))) ∧ ∀ j f, 12 ≤ j → S j f → S (j + 3) (a.d i f)) ∧
      (∀ f, morphism_compatibility_structure b m a (multiplicative_submultiplicative m b) f → S 9 f) ∧ ∀ f, T.φ f * T.ι u = T.ι (m.z (a.I 0) * m.J a.I) ^ E → S 3 f := by
  have B := s.1.1
  have B' : growth_param_conditions R' := (gl_scaling_invariance.tower_one_lower_bound B).trans l
  have z0 : T.ι (m.z (a.I 0)) ≠ 0 := nonvanishing_evaluation_implies_nonzero (nonvanishing_components h).1
  have r := family_predicate_lift s.1
  have product_height : T.cyclic_vector_property_cartan_subalgebra_spectral m.e (m.monomial_two_var c) := eval_monomial_eq c ▸ aeval_homogeneous_has_bounded_order m (isHomogeneous_monomial _ (m.degree_eq_e.2 c k))
  have submatrix_2 : multiplicative_submultiplicative m (A 0 b) (m.monomial_two_var c) := ⟨_, monomial_one_is_unit s.1 k, eval_monomial_eq c⟩
  have sU : multiplicative_submultiplicative m (A 7 b) (m.z (a.I 0) * m.J a.I * m.monomial_two_var c * u) :=
    r.mul (r.le (r.mul (r.mul (j := 0) (base_case_rho_t_in_relation (c := algebraMap algebraic_closure_Q_in_C T.R) B (a.I 0)) (s.2 a.I)) (r.le submatrix_2))) trace_zero_sl2_subalgebra
  have upper_sub : T.ev x (m.z (a.I 0) * m.J a.I * m.monomial_two_var c * u) ≠ 0 := by rw [map_mul, map_mul]; exact mul_ne_zero (mul_ne_zero h scalar_coefficient_map) coordinate_condition_implies_unit_variable
  obtain ⟨J, galois_sum_bound, s_unit_equation_bound⟩ := eval_option_to_var (j := 0) z0 (s.2 a.I) (predicate_holds_for_index a h)
  obtain ⟨y, one_le_y_x, y2⟩ := eval_option_to_var z0 submatrix_2 product_height
  obtain ⟨w, w_of_EE_identity, w_of_WEx_identity⟩ := eval_option_to_var z0 trace_zero_sl2_subalgebra is_unit_det_of_is_unit
  have beta_representation_prop : T.φ (J * y * w) * T.ι (m.z (a.I 0)) ^ (1 + (T.k * (T.n + 1) + 1) + m.e + E * (T.k * (T.n + 1) + 2)) =
      T.ι (m.z (a.I 0) * m.J a.I * m.monomial_two_var c * u) := by simp only [map_mul, ← galois_sum_bound, ← one_le_y_x, ← w_of_EE_identity]; ring
  have derivation_integrality : J * y * w ≠ 0 := fun z => nonvanishing_evaluation_implies_nonzero upper_sub (by rw [← beta_representation_prop, z, map_zero, zero_mul])
  obtain ⟨v, submonoid_of_integrality⟩ : ∃ v, v * (J * y * w) = 1 := ⟨_, inv_mul_cancel₀ derivation_integrality⟩
  have non_integer_endomorphism_implies_property : T.φ v * T.ι (m.z (a.I 0) * m.J a.I * m.monomial_two_var c * u) =
      T.ι (m.z (a.I 0) ^ (1 + (T.k * (T.n + 1) + 1) + m.e + E * (T.k * (T.n + 1) + 2))) := by
    rw [← beta_representation_prop, ← mul_assoc, ← map_mul, submonoid_of_integrality, map_one, one_mul, map_pow]
  let υ : Option m.κ → T.F := fun t => t.elim v (preimage_ratio_under_phi m (a.I 0))
  have n1 := (Fintype.card_le_of_injective _ Sum.inr_injective).trans cd
  have g := relation_holds_for_all_levels (c := coeff_ring_hom T) (ρ := υ) B n1
  have g_at_base := relation_holds_for_all_levels (c := coeff_ring_hom T) (ρ := preimage_ratio_under_phi m (a.I 0)) B s.1.2.1
  have up : ∀ j f, strong_transcendental_witness b (coeff_ring_hom T) (preimage_ratio_under_phi m (a.I 0)) j f → strong_transcendental_witness b (coeff_ring_hom T) υ j f := fun j f =>
    S_element_ring_hom_map (.id _) (Option.some_injective _) fun _ => rfl
  have e2_matrix_product : strong_transcendental_witness b (coeff_ring_hom T) υ 0 v := base_case_rho_t_in_relation B none
  have insert_erase_image := g.mul (g.le (g.mul e2_matrix_product (up _ _ y2))) (up _ _ w_of_WEx_identity)
  have matrix_compatibility_under_map : ∀ {f y' : T.F} {e}, T.φ f * T.φ J ^ e = T.φ y' → f = y' * (v * y * w) ^ e := fun {f y' e} t => by
    rw [← T.φ.injective ((map_mul _ _ _).trans ((congrArg _ (map_pow _ _ _)).trans t)), mul_assoc, ← mul_pow,
      show J * (v * y * w) = 1 by rw [← submonoid_of_integrality]; ring, one_pow, mul_one]
  have col_dot_symm := fun i => derivation_kills_algebraic_elements (coeff_ring_hom T) (a.d i)
  have d1 : ∀ i t, strong_transcendental_witness b (coeff_ring_hom T) υ 8 (a.d i (preimage_ratio_under_phi m (a.I 0) t)) := fun i t => by
    obtain ⟨p, p1, p2, two_pow_le_ack_three⟩ := du i t
    obtain ⟨y', pow_four_le_two_pow, ad_H_is_diagonalizable⟩ := eval_option_to_var (j := 0) z0 p2 p1
    rw [matrix_compatibility_under_map (f := a.d i (preimage_ratio_under_phi m (a.I 0) t)) (y' := y') (e := 1) (mul_right_cancel₀ (pow_ne_zero _ z0) (by rw [pow_one, mul_assoc, galois_sum_bound, two_pow_le_ack_three, pow_four_le_two_pow])), pow_one]
    exact g.mul (g.le (up _ _ ad_H_is_diagonalizable)) insert_erase_image
  have d2 : ∀ i t, strong_transcendental_witness b (coeff_ring_hom T) υ 12 (a.d i (υ t)) := by
    rintro i (_ | t)
    · rw [show a.d i (υ none) = -1 * (v * v) * a.d i (J * y * w) from (a.d i).leibniz_of_mul_eq_one submonoid_of_integrality |>.trans (by
        rw [smul_eq_mul]; ring)]
      exact g.mul (g.le (g.mul (g.cross_block_apply (.inr (.inr rfl))) (g.mul e2_matrix_product e2_matrix_product))) (derivation_increases_predicate_level B s.1.2.1 g up _ (col_dot_symm i) (d1 i)
        (g_at_base.le (g_at_base.mul (g_at_base.le (g_at_base.mul s_unit_equation_bound y2)) w_of_WEx_identity)))
    · exact g.le (d1 i t)
  have d3 : ∀ i t, strong_transcendental_witness b (coeff_ring_hom T) υ 12 (a.d i (Sum.elim (coeff_ring_hom T ∘ q) υ t)) := fun i => Sum.rec (fun t => g.cross_block_apply (.inl (col_dot_symm i _))) (d2 i)
  have h_cont_diff_4 := cd.trans ((gl_scaling_invariance.base_three_property_automorphism_valuation_transfer le_rfl).trans l)
  have el := fun f (p : strong_transcendental_witness b (coeff_ring_hom T) υ 30 f) => tuple_sub (fun i => Subring.subset_closure (Set.mem_range_self i)) (conv B' h_cont_diff_4 l matrix_map_subtype p)
  have cs : ((Finset.univ.image q : Finset algebraic_closure_Q_in_C) : Set algebraic_closure_Q_in_C) = Set.range q := by simp
  have cl : ∀ p, multiplicative_submultiplicative m (A 30 b) p → p ∈ Subring.closure (algebraMap algebraic_closure_Q_in_C T.R '' (Finset.univ.image q : Finset algebraic_closure_Q_in_C) ∪ Set.range m.z) := fun p t =>
    (tuple_sub (Sum.rec (fun i => Subring.subset_closure (.inl ⟨_, cs.ge ⟨i, rfl⟩, rfl⟩)) fun i => Subring.subset_closure (.inr ⟨i, rfl⟩))
      (conv (c := algebraMap algebraic_closure_Q_in_C T.R) (ρ := m.z) B' (le_trans (by simp) h_cont_diff_4) l matrix_map_subtype t)).1
  let a' : extended_chart_data m n := ⟨a, _, _, Finset.univ.image q, .closure (Set.range (Sum.elim (coeff_ring_hom T ∘ q) υ)),
    ⟨homogeneous_mul_frame_derivation_lift_3 (homogeneous_mul_frame_derivation_lift_3 (homogeneous_mul_frame_derivation_lift_3 (m.integer_matrix_one _) (predicate_holds_for_index a h)) product_height) is_unit_det_of_is_unit, c, k, u, rfl, Set.pair_subset (cl _ (r.le trace_zero_sl2_subalgebra))
      (cl _ (r.le (i := 0) (s.2 _)))⟩, by
      rw [RingHom.map_closure, cs, ← Set.range_comp, ← Set.range_comp, Sum.comp_elim, Set.Sum.elim_range, Option.range_eq, Set.union_insert]
      exact congrArg _ (congrArg₂ _ ((eq_div_iff (nonvanishing_evaluation_implies_nonzero upper_sub)).2 (non_integer_endomorphism_implies_property.trans (map_pow _ _ _))) (congrArg₂ _
        (congrArg _ (funext fun i => coeff_ring_hom_phi_image _)) (congrArg _ (funext (phi_of_preimage_ratio m _))))), fun i f p => by
      induction p using Subring.closure_induction with
      | mem f p => obtain ⟨t, rfl⟩ := p; exact (el _ (g.le (d3 i t))).1
      | zero => simp
      | one => simp
      | add f f' _ _ p p' => rw [map_add]; exact add_mem p p'
      | neg f _ p => rw [map_neg]; exact neg_mem p
      | mul f f' t t' p p' => rw [Derivation.leibniz]; exact add_mem (mul_mem t p') (mul_mem t' p)⟩
  refine ⟨a', fun i => ⟨_, Subring.subset_closure ⟨i, rfl⟩⟩, υ, rfl, upper_sub, sU, cs, ⟨gl_scaling_invariance.base_three_property_automorphism_valuation_transfer h_cont_diff_4, eq_top_iff.2 fun f _ =>
    (Subring.mem_map.1 (?_ : f.1 ∈ Subring.map a'.A.subtype _)).elim fun z t => (congrArg (· ∈ _) (Subtype.ext t.2)).mp t.1,
    smul_zero_is_zero pt s.1 a' upper_sub sU (gl_scaling_invariance.base_three_property_automorphism_valuation_transfer ((gl_scaling_invariance.A_monotone_lie_algebra_determinant_bounds (by decide)).trans l)) cd (fun i => denominator_monotone (sq i) (gl_scaling_invariance.base_three_property_automorphism_valuation_transfer le_rfl))
      (fun _ => coeff_ring_hom_phi_image _) (phi_of_preimage_ratio m _) non_integer_endomorphism_implies_property⟩, fun _ => coeff_ring_hom_phi_image _, phi_of_preimage_ratio m _, ?_⟩
  · rw [RingHom.map_closure, ← Set.range_comp]; exact f.2
  rintro _ rfl
  refine ⟨el, fun i => ⟨T.φ.injective ((a.ht i).1.trans (phi_of_preimage_ratio m _ _).symm) ▸ base_case_rho_t_in_relation B (some _), d3 i, fun j f t =>
    derivation_increases_predicate_level B n1 g (fun _ _ => id) _ (col_dot_symm i) fun p => g.le (d2 i p)⟩, fun f ⟨e, e1, p, _, p2, p1, two_pow_le_ack_three⟩ => ?_, fun f t => ?_⟩
  · obtain ⟨y', pow_four_le_two_pow, ad_H_is_diagonalizable⟩ := eval_option_to_var (j := 0) z0 p2 p1
    rw [matrix_compatibility_under_map (f := f) (y' := y') (e := e) (mul_right_cancel₀ (pow_ne_zero _ z0) (Eq.trans (by rw [← two_pow_le_ack_three, map_mul, ← galois_sum_bound]; ring) pow_four_le_two_pow.symm))]
    exact g.mul (g.le (up _ _ ad_H_is_diagonalizable)) (g.pow insert_erase_image (gl_scaling_invariance.base_three_property_automorphism_valuation_transfer e1))
  · have : f * w = J ^ E := T.φ.injective (mul_right_cancel₀ (pow_ne_zero (E * (T.k * (T.n + 1) + 2)) z0) (by
      rw [map_mul, mul_assoc, w_of_EE_identity, t, map_mul, ← galois_sum_bound, map_pow]; ring))
    rw [show f = J ^ E * (v * J * y) by linear_combination -f * submonoid_of_integrality + v * J * y * this]
    exact g.mul (g.pow (g.le (up _ _ s_unit_equation_bound)) A_succ2_E1) (g.mul (g.mul e2_matrix_product (up _ _ s_unit_equation_bound)) (g.le (up _ _ y2)))

end fast_growing_bounds_algebraic.C.jacobian_nonvanishing_height_bounds
