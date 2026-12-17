import Proofs.valuation_integrality_conditions
import Proofs.algebraic_closure_coeff_map
import Proofs.bounded_equivalence_classes
import Proofs.rank_bound_monotonicity
set_option autoImplicit false
set_option synthInstance.maxSize 150150
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace fast_growing_bounds_algebraic.M.algebraic_closure_coefficient_map
open MvPolynomial Finset fast_growing_bounds_algebraic.K almost_complex_lattice_automorphic almost_complex_lattice_automorphic.arithmetic_galois_representation_data

variable {κ ι μ : Type} [Fintype κ] [Fintype ι] [Fintype μ] {R : ℕ}
def E (e : μ → κ →₀ ℕ) (v : μ → ℂ) (w : κ → ℂ) : ℂ := ∑ m, v m * ∏ i, w i ^ e m i
theorem eval_monomial_sum_eq_E (e : μ → κ →₀ ℕ) (v : μ → ℂ) (w : κ → ℂ) : eval w (∑ m, monomial (e m) (v m)) = E e v w := by
  simp only [E, map_sum, eval_monomial, Finsupp.prod_pow]
variable {Y : (κ → ℂ) → Prop} {P : ι → ι → MvPolynomial (derivation_basis_structure.ι ℂ ((κ → ℂ) × ℂ)) ℂ}
variable (Y P) in
def submodule_extension_structure (e : μ → κ →₀ ℕ) (y : κ → ℂ) (l : ι) (v : ι → μ → ℂ) : Prop := (∀ w, Y w → (∃ i, ¬E e (v i) w = 0) ∧
  ∀ i (s : ℂ), s * E e (v l) w = E e (v i) w → E e (v l) w = 0 ∨ ev (w, s) (P i l) = 0) ∧ E e (v l) y = 1
section
variable (alternating_form : bounded_equivalence_instance_one) (b : growth_param_conditions R) (n : Fintype.card κ ≤ R) (d : complex_invariance R Y) (p : ∀ i l, analytic_path_structure R (P i l))
include alternating_form b n d p
theorem D1_lt_d : complex_invariance (A 9 R) fun a : Unit × (κ → ℂ) => Y a.2 ∧ ∀ i l, ∃ t : ℂ, ¬ev (a.2, t) (P i l) = 0 := by
  have := bounded_equivalence_extension.sc_from_ack_two alternating_form b
  have : sc_reaches_class (sc_from_ack_two b) (Fintype.card κ) 0 := ⟨n⟩
  have := (class_bounded_equivalence.of_exists_and_bound (s := sc_from_ack_two b) d).comp
  have := fun i l => (transcendental_witness.of_exists_and_bound (K := ℂ) (s := sc_from_ack_two b) (f := fun a : (κ → ℂ) × ℂ => ev a (P i l)) fun _ => ⟨_, p i l, fun _ => rfl⟩).comp
  exact bounded_equivalence_monotone (sc_from_ack_two b) 9
theorem two_pow_d_le_D (n' : Fintype.card ι ≤ R) (n'' : Fintype.card μ ≤ A 1 R) {e : μ → κ →₀ ℕ} (he : ∀ m i, e m i ≤ R) {y : κ → ℂ} (hy : coordinate_integrality ℂ (A 12 R) y)
    (l i : ι) : complex_invariance (A 40 R) fun a : (κ → ℂ) × ℂ => ∃ v, submodule_extension_structure Y P e y l v ∧ a.2 = E e (v i) a.1 := by
  have := bounded_equivalence_extension.sc_from_ack_two alternating_form b
  have : sc_reaches_class (sc_from_ack_two b) (Fintype.card κ) 0 := ⟨n⟩
  have : sc_reaches_class (sc_from_ack_two b) (Fintype.card ι) 0 := ⟨n'⟩
  have : sc_reaches_class (sc_from_ack_two b) (Fintype.card μ) 1 := ⟨n''⟩
  have : ∀ m i, sc_reaches_class (sc_from_ack_two b) (e m i) 0 := fun m i => ⟨he m i⟩
  have : algebraic_element ℂ (sc_from_ack_two b) y 12 := ⟨hy⟩
  have := (class_bounded_equivalence.of_exists_and_bound (s := sc_from_ack_two b) d).comp
  have := fun i l => (transcendental_witness.of_exists_and_bound (K := ℂ) (s := sc_from_ack_two b) (f := fun a : (κ → ℂ) × ℂ => ev a (P i l)) fun _ => ⟨_, p i l, fun _ => rfl⟩).comp
  have := transcendental_witness.comp₂ (g := E e) (inferInstance : transcendental_witness ℂ (sc_from_ack_two b) (fun a : (μ → ℂ) × (κ → ℂ) => ∑ m, a.1 m * ∏ i, a.2 i ^ e m i) _)
  unfold submodule_extension_structure
  exact bounded_equivalence_monotone (sc_from_ack_two b) 40
end
theorem bounded_element_in_Q {z : ℂ} (h : vanishing_ideal_cone_geometry R z) : z ∈ Q := mem_algebraicClosure_iff.2 (IsAlgebraic.extendScalars (R := ℤ) Int.cast_injective
  (h.imp fun _ h => ⟨h.1, h.2.2.2⟩))
theorem lift {P : MvPolynomial (derivation_basis_structure.ι ℂ ((κ → ℂ) × ℂ)) ℂ} (h : analytic_path_structure R P) :
    ∃ P₀ : MvPolynomial ((κ × Unit) ⊕ Unit) Q, ∀ w t, ev (w, t) P = aeval (scaled_y0 w t) P₀ :=
  (p_lifts_to_ring (κ := (κ × Unit) ⊕ Unit) (P := P) fun m => bounded_element_in_Q (h.2 m)).imp fun _ e w t => .trans (congrArg (eval · P) (funext fun i => by
    cases i <;> rfl)) (e (scaled_y0 w t))
theorem box_sum_over_finite_set {ξ y w : κ → ℂ} {χ : Finset (κ →₀ ℕ)} {e : μ → κ →₀ ℕ} {l : ι} (p : ∀ i l, analytic_path_structure R (P i l))
    (nonvanishing_specialization_derivation_wronskian_galois_invariance : ∀ w, Y w ↔ (∃ c ∈ χ, ∀ i ∈ c.support, w i ≠ 0) ∧ ∀ P : MvPolynomial κ Q, aeval ξ P = 0 → aeval w P = 0)
    (a : Y y) (ay : ∀ i, y i ∈ Q) (h : ∀ i, ∃ t : ℂ, ¬ev (y, t) (P i l) = 0) (c : Y w) (i : ι) :
    {t | ∃ v, submodule_extension_structure Y P e y l v ∧ t = E e (v i) w}.Countable := by
  obtain ⟨k, matrix_right_inverse, matrix_left_inverse, unit_shift_lemma⟩ := finsupp_of_tuple w
  choose P₀ hP using fun i => lift (p i l)
  choose t ht using h
  have D : ∀ x i, eval x (aeval (Sum.elim (X ·.1) fun _ => C (t i)) (map (algebraMap Q ℂ) (P₀ i))) = aeval (scaled_y0 x (t i)) (P₀ i) := fun x i =>
    (comp_aeval_apply _ (aeval x) _).trans ((aeval_map_algebraMap ℂ _ _).trans (congrArg (aeval · _) (funext fun i => by cases i <;> simp [scaled_y0])))
  refine unit_shift_lemma.mono ?_
  rintro s ⟨v, ⟨u, u1⟩, hs⟩ V eventually_relation_at_top
  rw [hs, ← eval_monomial_sum_eq_E]
  refine transformed_trace_formula nonvanishing_specialization_derivation_wronskian_galois_invariance (v := fun i => ∑ m, monomial (e m) (v i m)) (P := ∏ i, aeval (Sum.elim (X ·.1) fun _ => C (t i)) (map (algebraMap Q ℂ) (P₀ i)))
    (l := l) (fun w a => by simpa only [eval_monomial_sum_eq_E] using (u w a).1) (fun x a b z i => ?_) a ay ((eval_monomial_sum_eq_E ..).trans u1) (by
      rw [map_prod]; exact prod_ne_zero_iff.2 fun i _ => by rw [D, ← hP]; exact ht i) c matrix_right_inverse matrix_left_inverse V eventually_relation_at_top i
  rw [map_mul, map_prod, eval_monomial_sum_eq_E] at z
  rw [eval_monomial_sum_eq_E, eval_monomial_sum_eq_E]
  exact integrality_transfer_through_injective_map b ((hP i _ _).symm.trans (((u x a).2 i _ (div_mul_cancel₀ _ (right_ne_zero_of_mul z))).resolve_left (right_ne_zero_of_mul z)))
    (D x i ▸ prod_ne_zero_iff.1 (left_ne_zero_of_mul z) i (mem_univ i))

theorem main_growth_result_algebraic_closure_coefficient_map (alternating_form : bounded_equivalence_instance_one) (omega_matrix_def : tensor_ranking_instance_1) (scaling_factor_existence : bounded_field_operations) {F : ℕ → ℕ} (g : fast_growing_structure F) (en : main_conclusion_algebraic_characterization F) : scaling_integrality (iterate_99 F) := fun T m R m0 ι _ u ξ j right_mul_is_lie_hom n' char_coeff_range hu nz => by
  classical
  have up : ∀ {R'}, R ≤ R' → galois_analytic_division_framework m R' := fun l => ⟨m0.1.trans l, m0.2.1.trans l, m0.2.2.1.trans l, m0.2.2.2.1.trans l, m0.2.2.2.2.1.trans l,
    P.approx_relation_monotone_approximation_and_algebraic_transfer m0.2.2.2.2.2 l⟩
  obtain ⟨b, n, -, -, -, d⟩ := m0
  have A_j_is_valid_bound := fun k => b.trans (tower_exp_and_integral_bounds.bound_A_monotone k R)
  have c1 : ∀ k, to_lex_ordering ℂ (m.κ → ℂ) ≤ A k R := fun k => (Fintype.card_congr (Equiv.prodPUnit _)).trans_le (n.trans (tower_exp_and_integral_bounds.bound_A_monotone k R))
  have int_weight_to_lie : ∀ x (P : MvPolynomial m.κ algebraic_closure_Q_in_C), T.ev x (aeval m.z P) = aeval (variable_radius_two m x) P := fun x => comp_aeval_apply _ _
  have nonvanishing_specialization_derivation_wronskian_galois_invariance : ∀ w, w ∈ Set.range (variable_radius_two m) ↔ (∃ c ∈ m.χ, ∀ i ∈ c.support, w i ≠ 0) ∧
      ∀ P : MvPolynomial m.κ Q, aeval (variable_radius_two m ξ) P = 0 → aeval w P = 0 := fun w =>
    ((exists_congr fun _ => eq_comm).trans (m.special_mu_set w)).trans (and_congr_right' (forall_congr' fun P => by rw [← int_weight_to_lie, map_eq_zero_iff _ char_coeff_range]))
  choose P p1 p2 two_pow_le_ack_three using fun i l => (hu i).2.2 l ()
  choose U hU using fun i => (Algebra.adjoin_range_eq_range_aeval algebraic_closure_Q_in_C m.z).le ((m.full _).1 (hu i).1)
  replace hU : ∀ x i, T.ev x (u i) = aeval (variable_radius_two m x) (U i) := fun x i => (congrArg _ (hU i).symm).trans (int_weight_to_lie x _)
  obtain ⟨_, ⟨⟨x₀, rfl⟩, y2⟩, h_zero_set_cover⟩ := (omega_matrix_def Unit (m.κ → ℂ) _ (A_j_is_valid_bound 9) (Nat.zero_le _) (c1 9) _ (D1_lt_d alternating_form b n d p1) () () _ ⟨⟨ξ, rfl⟩, two_pow_le_ack_three⟩).1
  rw [tower_exp_and_integral_bounds.A_composition_law_bounded_growth_height_transcendence] at h_zero_set_cover
  have def_delta_weighted_term := scaling_factor_existence.1 Unit (m.κ → ℂ) _ (A_j_is_valid_bound _) (Nat.zero_le _) (c1 _) () _ (fun i => Empty.elim i) h_zero_set_cover
  rw [tower_exp_and_integral_bounds.A_composition_law_bounded_growth_height_transcendence] at def_delta_weighted_term
  have h_self_of_nhds_2 : ∀ i, variable_radius_two m x₀ i ∈ Q := fun i => bounded_element_in_Q (def_delta_weighted_term (i, ()))
  obtain ⟨l, p_adic_prime_nonzero⟩ := nz x₀
  obtain ⟨c, hc⟩ : ∃ c : algebraic_closure_Q_in_C, (c : ℂ) * T.ev x₀ (u l) = 1 := ⟨⟨_, inv_mem (by
    rw [hU]; exact (aeval_algebraMap_apply ℂ (fun i => (⟨_, h_self_of_nhds_2 i⟩ : Q)) (U l)).symm ▸ Subtype.property _)⟩, inv_mul_cancel₀ p_adic_prime_nonzero⟩
  have c0 := left_ne_zero_of_mul_eq_one hc
  have boolean_component_weight : ∀ x i, E Subtype.val (fun a : finsuppAntidiag univ j => c * (map (algebraMap algebraic_closure_Q_in_C ℂ) (U i)).coeff a) (variable_radius_two m x) = c * T.ev x (u i) := fun x i => by
    rw [hom (P := map (algebraMap algebraic_closure_Q_in_C ℂ) (U i)) (w := variable_radius_two m x) (c := T.ev x (u i)) (j := j) fun s s0 => by
      rw [eval_map, ← aeval_def, show (fun i => s * variable_radius_two m x i) = variable_radius_two m (Units.mk0 s s0 • x) from
        funext fun i => ((m.integer_matrix_one i _ x).trans (congrArg (· * _) (pow_one s))).symm, ← hU]
      exact (hu i).2.1 _ x, mul_sum]
    exact sum_congr rfl fun _ _ => mul_assoc _ _ _
  have un : submodule_extension_structure (· ∈ Set.range (variable_radius_two m)) P Subtype.val (variable_radius_two m x₀) l
      fun i (a : finsuppAntidiag univ j) => c * (map (algebraMap algebraic_closure_Q_in_C ℂ) (U i)).coeff a := by
    refine ⟨?_, (boolean_component_weight _ _).trans hc⟩
    rintro _ ⟨x, rfl⟩
    simp only [boolean_component_weight]
    refine ⟨(nz x).imp fun _ => mul_ne_zero c0, fun i s e => or_iff_not_imp_left.2 fun z => ?_⟩
    obtain ⟨P₀, hP⟩ := lift (p1 i l)
    obtain ⟨N, H, h⟩ := spec m.z (u i) (u l) P₀
    have z' := right_ne_zero_of_mul z
    have := h _ z'
    rw [(map_eq_zero_iff _ char_coeff_range).1 ((h _ ((map_ne_zero_iff _ char_coeff_range).2 fun e => z' (by rw [e, map_zero]))).trans
      (mul_eq_zero_of_right _ ((hP _ _).symm.trans (p2 i l)))), map_zero] at this
    rw [hP, eq_div_of_mul_eq z e, mul_div_mul_left _ _ c0]
    exact (mul_eq_zero.1 this.symm).resolve_left (pow_ne_zero _ z')
  refine ⟨c, fun e => c0 (congrArg Subtype.val e), fun i => ?_⟩
  have r := ((omega_matrix_def (m.κ → ℂ) ℂ _ (A_j_is_valid_bound 40) (c1 40) (K.P.iterate_R_ge_two (A_j_is_valid_bound 40) (k := 1)) _ (two_pow_d_le_D alternating_form b n d p1 n' ((box j).2.trans ((tower_exp_and_integral_bounds.two_pow_q_leq_C (by omega) (by omega)).trans
    (tower_exp_and_integral_bounds.iterated_map_bound_bounded_k (k := 1) b))) (fun a i => ((box j).1 a i).trans right_mul_is_lie_hom) def_delta_weighted_term l i) () _ _ ⟨_, un, (boolean_component_weight ξ i).symm⟩).2
      (box_sum_over_finite_set p1 nonvanishing_specialization_derivation_wronskian_galois_invariance ⟨x₀, rfl⟩ h_self_of_nhds_2 (y2 · l) ⟨ξ, rfl⟩ i)).1
  rw [tower_exp_and_integral_bounds.A_composition_law_bounded_growth_height_transcendence] at r
  have f : ∀ x, x ≤ F x := fun x => (tower_exp_and_integral_bounds.bound_A_monotone 9 x).trans (g.le x)
  have l1 := (tower_exp_and_integral_bounds.bound_A_monotone (2 + 40) R).trans (f _)
  obtain ⟨S, s1, s2⟩ := ((en T m _ (up l1) (c • u i)).2 ((en T m _ (up (tower_exp_and_integral_bounds.bound_A_monotone _ R)) _).1 ξ char_coeff_range (by rw [map_smul]; exact r))).2.2.1 j (right_mul_is_lie_hom.trans l1)
    (fun s x => by
      show T.ev _ _ = _ * T.ev _ _
      rw [map_smul, map_smul, mul_smul_comm]; exact congrArg _ ((hu i).2.1 s x)) fun γ a => by rw [map_smul, (hu i).1 γ a]
  refine ⟨S, tower_exp_and_integral_bounds.mv_poly_height_bound_mono s1 (((g.mono.iterate 2 (infl_bound_via_A g (n := 5) (by omega) R)).trans_eq (Function.iterate_add_apply F 2 5 R).symm).trans
    (Function.monotone_iterate_of_id_le f (by omega : 2 + 5 ≤ 99) R)), s2⟩
end fast_growing_bounds_algebraic.M.algebraic_closure_coefficient_map
