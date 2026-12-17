import Proofs.graded_poly_eigenvalue
import Proofs.ackermann_growth_bounds
import Proofs.valuation_conditions

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.M.field_extension_existence
open MvPolynomial fast_growing_bounds_algebraic.K tower_exp_and_integral_bounds almost_complex_lattice_automorphic almost_complex_lattice_automorphic.arithmetic_galois_representation_data almost_complex_lattice_automorphic.arithmetic_galois_representation_data.structure_equiv_lift.main_structure_graded_algebra_evaluation_complex almost_complex_lattice_automorphic.valuation_frobenius_approximation fast_growing_bounds_algebraic.gl_scaling_invariance
open almost_complex_lattice_automorphic.arithmetic_galois_representation_data.structure_equiv_lift hiding X ext
open almost_complex_lattice_automorphic.galois_analytic_division_framework.B (ev_homogeneous_scaling pr_maps_to_D_X)
variable {T T' : structure_equiv_lift} {m : T.main_structure_graded_algebra_evaluation_complex} {m' : T'.main_structure_graded_algebra_evaluation_complex} {R R' : ℕ} {F : ℕ → ℕ}
theorem rename_preserves_coeff_bound {σ τ K : Type} [CommRing K] (e : σ ≃ τ) {P : MvPolynomial σ K} (h : analytic_path_structure R P) : analytic_path_structure R (rename e P) :=
  ⟨(totalDegree_rename_le _ _).trans h.1, fun μ => by
    obtain ⟨d, rfl⟩ := Finsupp.mapDomain_surjective e.surjective μ
    rw [coeff_rename_mapDomain _ e.injective]; exact h.2 d⟩
theorem monotone_in_ring_extension (h : galois_analytic_division_framework m R) (l : R ≤ R') : galois_analytic_division_framework m R' :=
  ⟨h.1.trans l, h.2.1.trans l, h.2.2.1.trans l, h.2.2.2.1.trans l, h.2.2.2.2.1.trans l, P.approx_relation_monotone_approximation_and_algebraic_transfer h.2.2.2.2.2 l⟩
theorem property_monotone_in_R_weight_approximation_proportionality_4 {f} (h : bounded_moment_condition m R f) (l : R ≤ R') : bounded_moment_condition m R' f :=
  h.imp fun _ q => ⟨q.1, q.2.1.trans l, fun i => (q.2.2.1 i).imp fun _ => And.imp_left (mv_poly_height_bound_mono · l), q.2.2.2⟩
theorem ext_commutes_with_evaluation (e : Ext m m') (y i) : variable_radius_two m' y i = variable_radius_two m (e.x y) (e.κ i) := (congrArg _ (e.product_height.1 i)).trans ((e.act y).2.2 _)
theorem ext_preserves_property_valuation_subring_factorization (e : Ext m m') (h : bounded_integral_matrix m R) : bounded_integral_matrix m' R := by
  obtain ⟨⟨h1, h2, h3, h4, h5, reduction_coordinate_height_dichotomy⟩, h7⟩ := h
  obtain ⟨x, -⟩ := not_forall.1 (mt injective_eventually T'.nu_nonzero_parabolic.1)
  obtain ⟨c, k, -⟩ := ((m'.special_mu_set _).1 ⟨x, rfl⟩).1
  obtain ⟨I, n, -⟩ := m'.derivative_injectivity x
  have j := ev_homogeneous_scaling (derivations_valuations_frobenius.P.val_monomial_degree I) (.mk0 2 two_ne_zero) x
  rw [map_mul] at n
  nth_rw 1 [e.product_height.2.2.2] at j
  rw [(e.act _).2.2, (e.act x).1, ev_homogeneous_scaling (derivations_valuations_frobenius.P.val_monomial_degree _), ← (e.act x).2.2, ← e.product_height.2.2.2, mul_left_inj' (right_ne_zero_of_mul n), e.n] at j
  replace j := Nat.pow_right_injective (le_refl 2) (Nat.cast_injective (R := ℂ) ((Nat.cast_pow _ _).trans (j.trans (Nat.cast_pow 2 _).symm)))
  refine ⟨⟨h1, (Fintype.card_congr e.κ).trans_le h2, le_trans (ge_of_eq ((m.degree_eq_e.2 _ ((e.product_height.2.2.1 c).1 k)).symm.trans (Eq.trans
    (Finsupp.sum_mapDomain_index (h := fun _ n => n) (fun _ => rfl) fun _ _ _ => rfl) (m'.degree_eq_e.2 c k)))) h3, e.n.trans_le h4,
    (Nat.eq_of_mul_eq_mul_right T.n.succ_pos (Nat.succ_injective j)).ge.trans h5, ?_⟩, fun I => ?_⟩
  · rintro _ _ _ b q ⟨y, rfl⟩
    obtain ⟨y', z⟩ := reduction_coordinate_height_dichotomy () (variable_radius_two m' y ∘ e.κ.symm) () (b ∘ e.κ.symm) (fun P Q p p' => by
      have := q _ _ (rename_preserves_coeff_bound (e.κ.symm.prodCongr (.refl _)) p) (rename_preserves_coeff_bound (e.κ.symm.prodCongr (.refl _)) p')
      simp only [fast_growing_bounds_algebraic.ev, eval_rename] at this
      exact this)
      ⟨e.x y, _root_.funext fun i => by simp [ext_commutes_with_evaluation e]⟩
    exact ⟨e.x.symm y', _root_.funext fun i => by simp [ext_commutes_with_evaluation e, z]⟩
  · obtain ⟨P, p, q⟩ := h7 fun b => e.κ (I (b.cast (congrArg (· + 1) e.n.symm)))
    refine ⟨_, rename_preserves_coeff_bound e.κ.symm p, ?_⟩
    rw [e.product_height.2.2.2, q, comp_aeval_apply, aeval_rename]
    exact congrArg (aeval · P) (_root_.funext fun i => by simp [e.product_height.1])
theorem extract_pl_or_u {D : data_bundle_almost_complex_lattice_automorphic} {o : arithmetic_data_structure_arithmetic_galois_representation_data T D} {C : D.galois_descent_data_approximation_admissibility} {M} (h : Is o 1 C M m) (c : Fintype.card m.κ ≤ R) : C.r M ≤ R ∧ ∃ a ≤ R,
    ∃ f : m.κ → Fin a → Fin (C.r M), ∀ x, ∃ s ≠ 0, ∀ i, variable_radius_two m x i = s * ∏ k, C.θ M (o.pr x) (f i k) := by
  obtain ⟨a, e, v, -⟩ := h.deriv_coefficient_vanishing
  have k : Fintype.card m.κ = C.r M ^ (a + 1) := by simpa using Fintype.card_congr e
  refine ⟨(Nat.le_self_pow a.succ_ne_zero _).trans (k ▸ c), (le_or_gt (C.r M) 1).elim (fun l => ⟨0, R.zero_le, fun _ => Fin.elim0, fun x => ?_⟩)
    fun l => ⟨_, (Nat.lt_pow_self l).le.trans (k ▸ c), e, fun x => (v x).imp fun s q => ?_⟩⟩
  · obtain ⟨j, n⟩ := m.zeta_one_nonzero x
    exact ⟨_, n, fun i => by rw [Fintype.card_le_one_iff.1 (k.trans_le (pow_le_one' l _)) i j, Fin.prod_univ_zero, mul_one]; rfl⟩
  · rw [measurable_bounded_measurable_bounded_integrability.hom_identity_action] at q
    exact ⟨fun z => let ⟨i, n⟩ := m.zeta_one_nonzero x; n (by rw [q, z, zero_mul]), q⟩
set_option synthInstance.maxSize 9999 in
set_option synthInstance.maxHeartbeats 400000 in
theorem transfer_valuation_subring_factorization (B : growth_param_conditions R) (L : lifting_condition_integrality_embedding_bounded T T') {e : m.κ → ℕ} {Y : Type} {U : Set Y} {r r' a a' : ℕ} {θ : Y → Fin r → ℂ} {θ' : Y → Fin r' → ℂ}
    {f : m.κ → Fin a → Fin r} {f' : m'.κ → Fin a' → Fin r'} {π : T'.X → Y} (p : ∀ x, π x ∈ U) (trace_zero_sl2_subalgebra : ∀ y ∈ U, ∃ x, ∀ u : ℂˣ, π (u • x) = y)
    (v : ∀ x, ∃ s ≠ 0, ∀ i, variable_radius_two m (L.l x) i = s * ∏ k, θ (π x) (f i k)) (v' : ∀ x, ∃ s ≠ 0, ∀ i, variable_radius_two m' x i = s * ∏ k, θ' (π x) (f' i k))
    (g : complex_invariance R (pair_in_scaled_fiber_product U θ' θ)) (l : r ≤ R ∧ r' ≤ R ∧ a ≤ R ∧ a' ≤ R ∧ Fintype.card m.κ ≤ R ∧ Fintype.card m'.κ ≤ R ∧ ∀ i, e i ≤ R) :
    complex_invariance (A 1 R) fun u : Unit × _ => u.2 ∈ root_set_union m m' L e := by
  have k : ∀ x t (s : ℂ), s ≠ 0 → ((predicate_from_base_condition e (variable_radius_two m (L.l x))).eval t = 0 ↔ ∑ i, (∏ k, (s • θ (π x)) (f i k)) * t ^ e i = 0) := fun x t s n => by
    obtain ⟨c, c0, q⟩ := v x
    simp [predicate_from_base_condition, Polynomial.eval_finset_sum, q, Finset.prod_mul_distrib, mul_assoc, ← Finset.mul_sum, c0, n]
  rw [show (fun u : Unit × _ => u.2 ∈ root_set_union m m' L e) = fun u => ∃ p q s, pair_in_scaled_fiber_product U θ' θ (p, q) ∧ ¬ s = 0 ∧ (∀ i, u.2 (.inl i) = s * ∏ k, p (f' i k)) ∧
      ∑ i, (∏ k, q (f i k)) * u.2 (.inr ()) ^ e i = 0 from _root_.funext fun u => propext ⟨?_, ?_⟩]
  · generalize pair_in_scaled_fiber_product U θ' θ = G at g
    have : sc_reaches_class (iterated_ack_right_bound B) r 0 := ⟨l.1⟩
    have : sc_reaches_class (iterated_ack_right_bound B) r' 0 := ⟨l.2.1⟩
    have : sc_reaches_class (iterated_ack_right_bound B) a 0 := ⟨l.2.2.1⟩
    have : sc_reaches_class (iterated_ack_right_bound B) a' 0 := ⟨l.2.2.2.1⟩
    have : sc_reaches_class (iterated_ack_right_bound B) (Fintype.card m.κ) 0 := ⟨l.2.2.2.2.1⟩
    have : sc_reaches_class (iterated_ack_right_bound B) (Fintype.card m'.κ) 0 := ⟨l.2.2.2.2.2.1⟩
    have : ∀ i, sc_reaches_class (iterated_ack_right_bound B) (e i) 0 := fun i => ⟨l.2.2.2.2.2.2 i⟩
    have := (class_bounded_equivalence.of_exists_and_bound (s := iterated_ack_right_bound B) g).comp
    exact valuation_bound_implies_coverage B
  · rintro ⟨x, q, z⟩
    obtain ⟨s, n, w⟩ := v' x
    exact ⟨_, _, s, ⟨_, p x, 1, 1, one_ne_zero, one_ne_zero, rfl⟩, n, fun i => (congrFun q i).trans (by rw [w, one_smul]), (k x _ 1 one_ne_zero).1 z⟩
  · rintro ⟨_, _, s, ⟨y, b, t', t, n', n, ⟨⟩⟩, s0, q, z⟩
    obtain ⟨x, w⟩ := trace_zero_sl2_subalgebra y b
    obtain ⟨c, c0, w'⟩ := v' x
    refine ⟨Units.mk0 _ (div_ne_zero (mul_ne_zero s0 (pow_ne_zero a' n')) c0) • x, _root_.funext fun i => (q i).trans (Eq.trans ?_ (ev_smul_eq_mul_valuation_integral_closure_galois _ x i).symm),
      (k _ _ t n).2 (by rwa [w])⟩
    rw [show T'.ev x _ = _ from w' i, ← one_smul ℂˣ x, w, ← mul_assoc, Units.val_mk0, div_mul_cancel₀ _ c0]
    simp [Finset.prod_mul_distrib, mul_assoc]
theorem existence_bounded_morphism (witt_ideal : lie_ideal_nerette_bound) (g : fast_growing_structure F) (partial_in_weierstrass : h_prime_avoidance_finite_basis F) (matrix_eq_entrywise : main_conclusion_algebraic_characterization F) (L : lifting_condition_integrality_embedding_bounded T T') (h : galois_analytic_division_framework m' R) (c : Fintype.card m.κ ≤ R)
    (c' : Fintype.card (m'.κ ⊕ Unit) ≤ R) (d : complex_invariance R fun u : Unit × _ => u.2 ∈ root_set_union m m' L fun i => Fintype.equivFin m.κ i) :
    ∃ L' : lifting_condition_integrality_embedding_bounded T T', L'.l = L.l ∧ L'.b ≤ A 2 (A 9 R) ∧ AuxiliaryDataStructure m' (F (A 2 (A 1 (A 1 (A 9 R))))) m L' := by
  obtain ⟨ξ, H_satisfies_conditions⟩ := (partial_in_weierstrass T' m' R h).2.1
  have B := tower_one_lower_bound (j := 9) h.1
  have matrix_map_subtype := block_to_move_alt m m' L (Fin.val_injective.comp (Fintype.equivFin m.κ).injective) H_satisfies_conditions (fun i => (Fin.is_lt _).le) (base_three_property_automorphism_valuation_transfer c) (base_three_property_automorphism_valuation_transfer c') (D := A 1 (A 9 R))
    (by rw [← Function.iterate_add_apply, ← Function.iterate_add_apply]
        exact (strict_mono_iff.iterate 24 ((Nat.le_mul_self _).trans (sq_le_pow_three _))).trans (iterated_map_bound_bounded_k B (k := 25)))
    (((witt_ideal Unit _ R _ () h.1 (P.iterate_R_ge_two h.1 (k := 0)) c' d).2 _ (Set.mem_insert _ _)).2 (·.elim)).le
  have wt := fun z (q : eigenframe_def (A 1 (A 9 R)) (variable_radius_two m' ξ, z)) => (holds_free_lattice_evaluation.main_K_tensor_ranking_instance (m'.κ → ℂ) ℂ _ (tower_one_lower_bound (tower_one_lower_bound B)) (base_three_property_automorphism_valuation_transfer (base_three_property_automorphism_valuation_transfer (base_three_property_automorphism_valuation_transfer (by simpa [to_lex_ordering, derivation_basis_structure.ι] using h.2.1))))
    (P.iterate_R_ge_two (tower_one_lower_bound (tower_one_lower_bound B)) (k := 1)) _ (complex_invariance_under_sigma_fixes (tower_one_lower_bound B) (base_three_property_automorphism_valuation_transfer (base_three_property_automorphism_valuation_transfer h.2.1))) () _ _ q).2 (finite_vanishing_set_of_sigma _).countable
  haveI := (finite_vanishing_set_of_sigma (R := A 1 (A 9 R)) (variable_radius_two m' ξ)).to_subtype
  obtain ⟨N, W, e⟩ := (Set.Finite.of_injOn (f := fun (W : m.κ → T'.R) i => T'.ev ξ (W i))
    (t := {u | ∀ i, u i ∈ {c | eigenframe_def (A 1 (A 9 R)) (variable_radius_two m' ξ, c)}}) (s := {W | ∃ s, ∀ i, T'.cyclic_vector_property_cartan_subalgebra_spectral ((A 9 R + 1) * Fintype.card m.κ) (W i) ∧
    T'.ev ξ (W i) = s * variable_radius_two m (L.l ξ) i ∧ eigenframe_def (A 1 (A 9 R)) (variable_radius_two m' ξ, T'.ev ξ (W i))}) (fun _ ⟨_, q⟩ i => (q i).2.2)
    (fun _ _ _ _ q => _root_.funext fun i => H_satisfies_conditions (congrFun q i)) (Set.Finite.pi' fun _ => finite_vanishing_set_of_sigma _)).fin_embedding
  choose s w using fun a => e.le ⟨a, rfl⟩
  obtain ⟨_, ⟨i, -⟩, _, q⟩ := matrix_map_subtype ξ
  obtain ⟨L', l1, p_adic_prime_nonzero, choice_q_H_pi_bound, m_divisible_by_three⟩ := mk m L H_satisfies_conditions (Nat.mul_pos (Nat.succ_pos _) (Fintype.card_pos_iff.2 ⟨i⟩)) W (fun a => ⟨s a, fun i => ⟨(w a i).1, (w a i).2.1⟩⟩)
    fun y => let ⟨_, n, q⟩ := matrix_map_subtype y; let ⟨a, z⟩ := e.ge q; ⟨a, by rwa [z]⟩
  refine ⟨L', l1, p_adic_prime_nonzero.trans_le (filter_mul_step B (ad (j := 0) B le_rfl (P.iterate_R_ge_two B (k := 1))) (base_three_property_automorphism_valuation_transfer (base_three_property_automorphism_valuation_transfer c))), choice_q_H_pi_bound.trans_le (le_trans ?_ ((nat_poly_bound_growth_bound_predicates (j := 0) (tower_one_lower_bound (tower_one_lower_bound (tower_one_lower_bound B))) (wt _ (q i).2.2).2 (base_three_property_automorphism_valuation_transfer (base_three_property_automorphism_valuation_transfer (base_three_property_automorphism_valuation_transfer (base_three_property_automorphism_valuation_transfer (base_three_property_automorphism_valuation_transfer c)))))).trans
    ((A_monotone_lie_algebra_determinant_bounds (by omega)).trans (g.le _)))), fun a i => (m_divisible_by_three a i).elim fun b z => z ▸ (matrix_eq_entrywise T' m' _ (monotone_in_ring_extension h (base_three_property_automorphism_valuation_transfer (base_three_property_automorphism_valuation_transfer (base_three_property_automorphism_valuation_transfer (base_three_property_automorphism_valuation_transfer le_rfl))))) _).1 ξ H_satisfies_conditions
      (wt _ (w b i).2.2).1⟩
  have := Nat.card_le_card_of_injective (fun a i => (⟨_, (w a i).2.2⟩ : {c | eigenframe_def (A 1 (A 9 R)) (variable_radius_two m' ξ, c)}))
    fun a b z => W.injective (_root_.funext fun i => H_satisfies_conditions (congrArg Subtype.val (congrFun z i)))
  rw [Nat.card_fun, Nat.card_eq_fintype_card (α := m.κ), Nat.card_eq_fintype_card (α := Fin N), Fintype.card_fin] at this
  exact this
theorem from_conditions_valuation_subring_factorization (exists_witness_bounded_search_witness : valuation_frobenius_approximation.extension_property_2) (witt_ideal : lie_ideal_nerette_bound) (g : fast_growing_structure F) {S : zeta_measure_structure} (nm : uniform_filtration_lift_structure F S) (partial_in_weierstrass : h_prime_avoidance_finite_basis F) (matrix_eq_entrywise : main_conclusion_algebraic_characterization F) : extension_claim (iterate_99 F) S := by
  rintro D _ M T o m R ⟨I, rfl⟩ D₁ _ M₁ T₁ o₁ m₁ α z ⟨I₁, rfl⟩ s1 s2 p_lifts_to_ring
  obtain ⟨⟨B, -, ⟨p, t, l⟩, ms, -⟩, B₁, -, ⟨p₁, t₁, l₁⟩, ms₁, -⟩ := And.intro I.sz I₁.sz
  obtain ⟨T', m', e, L, can, pr, jet_implies⟩ := exists_witness_bounded_search_witness D _ M T o m p t I.is D₁ _ M₁ T₁ o₁ m₁ p₁ t₁ I₁.is α z p_lifts_to_ring
  have u : ∀ R, R ≤ F R := fun R => (base_three_property_automorphism_valuation_transfer le_rfl).trans (g.le R)
  have ms' := ext_preserves_property_valuation_subring_factorization e ms₁
  obtain ⟨⟨r1, a, a1, f, v⟩, r2, a', a2, f', v'⟩ := And.intro (extract_pl_or_u I.is (ms.1.2.1.trans (u R))) (extract_pl_or_u I₁.is (ms₁.1.2.1.trans (u R)))
  obtain ⟨L', l1, p_adic_prime_nonzero, choice_q_H_pi_bound, m_divisible_by_three⟩ := existence_bounded_morphism witt_ideal g partial_in_weierstrass matrix_eq_entrywise L (monotone_in_ring_extension ms'.1 (base_three_property_automorphism_valuation_transfer (u R))) (base_three_property_automorphism_valuation_transfer (ms.1.2.1.trans (u R))) (Fintype.card_sum.trans_le
    (ad (j := 0) (B.1.trans (u R)) (ms'.1.2.1.trans (u R)) (P.iterate_R_ge_two (B.1.trans (u R)) (k := 1)))) (transfer_valuation_subring_factorization (B.1.trans (u R)) L (π := fun x => o₁.pr (e.x x))
      (f' := fun i => f' (e.κ i)) (fun _ => pr_maps_to_D_X _) (fun y k => ⟨e.x.symm (o₁.sec y), fun u => by
        rw [(e.act _).1, e.x.apply_symm_apply]; exact ((o₁.im.2 _ _).2 ⟨u, rfl⟩).symm.trans (o₁.sc y k).1⟩) (fun x => by simpa only [pr] using v (L.l x))
      (fun x => (v' (e.x x)).imp fun _ => And.imp_right fun q i => (ext_commutes_with_evaluation e x i).trans (q _)) (nm.to_onnf_abbrev _ _ α z _ _ R B₁ B ⟨p₁, t₁, l₁⟩ ⟨p, t, l⟩ s1 s2 ⟨p_lifts_to_ring.lie, p_lifts_to_ring.exists_commute, p_lifts_to_ring.mem⟩)
      ⟨r1, r2, a1, a2, ms.1.2.1.trans (u R), ms'.1.2.1.trans (u R), fun i => (Fin.is_lt _).le.trans (ms.1.2.1.trans (u R))⟩)
  have k : F (A 2 (A 1 (A 1 (A 9 (A 1 (F R)))))) ≤ iterate_99 F R := by
    rw [A_composition_law_bounded_growth_height_transcendence, A_composition_law_bounded_growth_height_transcendence, A_composition_law_bounded_growth_height_transcendence, A_composition_law_bounded_growth_height_transcendence]
    exact (g.mono (infl_bound_via_A g (n := 2) (by omega) _)).trans (Function.monotone_iterate_of_id_le u (show 4 ≤ 99 by omega) R)
  exact ⟨T', m', e, L', can, ms', ⟨choice_q_H_pi_bound.trans k, fun a i => property_monotone_in_R_weight_approximation_proportionality_4 (m_divisible_by_three a i) k⟩, p_adic_prime_nonzero.trans (by rw [A_composition_law_bounded_growth_height_transcendence, A_composition_law_bounded_growth_height_transcendence]; exact A_compose_function_bound g (by omega)), l1 ▸ pr, jet_implies⟩
theorem from_valuation_subring_factorization {S : zeta_measure_structure} (h : extension_claim F S) : M.extension_property_2 F S := fun D M T o m R I D₁ M₁ T₁ o₁ m₁ α z I₁ s1 s2 p_lifts_to_ring _ =>
  let ⟨T', m', e, L, a, b, c, _, d⟩ := h D _ M T o m R ⟨I, rfl⟩ D₁ _ M₁ T₁ o₁ m₁ α z ⟨I₁, rfl⟩ s1 s2 p_lifts_to_ring; ⟨T', m', e, L, a, b, c, d⟩
end fast_growing_bounds_algebraic.M.field_extension_existence
