import Proofs.pullback_root_lifting
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace height_chain_conjectures.W
open MvPolynomial IntermediateField E291425 height_chain_conjectures.approximation_germ_main
open reduction_valuation_roth (ratio_in_field sqrt_eight_lambda_eta witt_ideal)
noncomputable section
variable {κ Ω : Type} [Field κ] [Field Ω] [Algebra κ Ω]
variable {x : Fin 3 → Ω} {f : homogeneous_injective_system κ 2} {q : hermitian_complex_structure Ω 2} {u : Ω} {φ : Ω →ₐ[κ] Ω}

theorem graded_map_preserves_homogeneous_components {M : Type} [Field M] (j : M →+* Ω) (n : ℕ) (P : hermitian_complex_structure M 2) :
    homogeneousComponent n (MvPolynomial.map j P) = MvPolynomial.map j (homogeneousComponent n P) :=
  MvPolynomial.ext _ _ fun α => by simp [coeff_homogeneousComponent, coeff_map, apply_ite j]
theorem eval_homogeneous_component_vanishes {s : Set Ω} {t : Ω} (ht : t ∉ epsilon_closure κ s) {y : Fin 3 → Ω} (hy : ∀ i, y i ∈ s) (P : hermitian_complex_structure (adjoin κ s) 2)
    (h : aeval (t • y) P = 0) (n : ℕ) : eval y (homogeneousComponent n (MvPolynomial.map (algebraMap _ Ω) P)) = 0 := by
  rw [graded_map_preserves_homogeneous_components]
  exact (map_eval (algebraMap (adjoin κ s) Ω) (fun i => ⟨y i, subset_adjoin _ _ (hy i)⟩) _).symm.trans
    ((congrArg _ (coprime_decomposition_bound_proved (mt mem_closure_iff_algebraic.2 ht) (fun i => ⟨y i, subset_adjoin _ _ (hy i)⟩) P h n)).trans (map_zero _))
theorem nonvanishing_on_nonzero_polys.is_unit_of_is_unit_submodule (h : nonvanishing_on_nonzero_polys κ x) {t : Ω} (ht : t ∉ epsilon_closure κ (Set.range x)) : AlgebraicIndependent κ (t • x) :=
  algebraicIndependent_iff.2 fun P e => P.sum_homogeneousComponent.symm.trans (Finset.sum_eq_zero fun n _ => by_contra fun c =>
    h _ (complex_structure_matrix.is_nonzero_homogeneous_intro (homogeneousComponent_isHomogeneous n P) c).1 (by
      have := eval_homogeneous_component_vanishes ht (fun i => ⟨i, rfl⟩) (MvPolynomial.map (algebraMap κ _) P) ((aeval_map_algebraMap _ _ _).trans e) n
      rwa [MvPolynomial.map_map, ← IsScalarTower.algebraMap_eq, graded_map_preserves_homogeneous_components, eval_map] at this))
variable [IsAlgClosed κ] [CharZero κ] [IsAlgClosed Ω]
theorem exists_from_algebraic_independence_closure (h : valuation_compatible_data f x φ u) : ∃ q, witness_structure_algebraic_independence_closure f x φ q u := by
  have poly_grade := nonvanishing_on_nonzero_polys.alg_indep_implies_nonvanishing h.lift.ind
  obtain ⟨A, a1, a2⟩ : ∃ A : hermitian_complex_structure κ⟮u⟯ 2, complex_structure_matrix A ∧ aeval x A = 0 := by
    by_contra! c
    have n := poly_grade.map_ne_zero_2 0
    have up : ∀ a b : Ω, a ∈ epsilon_closure κ {b, u} → a ∈ epsilon_closure κ⟮u⟯ {b} := fun a b e => by
      rw [mem_closure_iff_algebraic, Set.pair_comm, ← adjoin_simple_adjoin_simple] at e
      exact mem_closure_iff_algebraic.2 e
    have m := limit_height_le_a (normalized_family_in_closure n) (mem_closure_iff_algebraic.2 h.alg)
    by_cases k : x 1 / x 0 ∈ epsilon_closure κ {u}
    · exact nonvanishing_on_nonzero_polys.nonvanishing_not_in_single_chart c (x 2 / x 0) ((normalized_family_in_closure n).trans (limit_height_le_a (Set.pair_subset
        (up _ _ (limit_height_le_a (Set.singleton_subset_iff.2 (subset_alg_indep_closure _ (.inr rfl))) k)) (subset_alg_indep_closure _ rfl))))
    · exact nonvanishing_on_nonzero_polys.nonvanishing_not_in_single_chart c (x 1 / x 0) ((normalized_family_in_closure n).trans (limit_height_le_a (Set.pair_subset (subset_alg_indep_closure _ rfl) (up _ _ (computable_binary_composition_computable_function_closure_5 (mt alg_indep_closure_empty_iff_algebraic.1 h.commutator_set) k
        (Set.insert_subset (subset_alg_indep_closure _ (.inr rfl)) (Set.pair_subset (subset_alg_indep_closure _ (.inl rfl)) m)))))))
  have theta_composed_with_alpha := (alg_hom_congruence (algebraMap _ Ω) a1).1
  obtain ⟨q, field_extension_valuation_closure, existence_of_t_and_pi, ev_negation_identity⟩ := trdeg_quotient_chain_inequality x _ theta_composed_with_alpha.1 ((aeval_map_algebraMap Ω x A).trans a2)
  have scale_integer_matrix := theta_composed_with_alpha.val_aeval_dvd existence_of_t_and_pi
  have one : eval_tuple q ⊆ epsilon_closure κ {u} := (factorization_into_roots theta_composed_with_alpha.1 fun σ _ k => (_root_.map_dvd (map_subst_x σ) existence_of_t_and_pi).trans (dvd_of_eq (by
    rw [MvPolynomial.map_map]
    exact congrArg (MvPolynomial.map · A) (RingHom.ext fun a => k _ (adjoin_subset_integral_closure a.2))))).trans (limit_height_le_a subset_rfl)
  have partial_sum_mul_element := (alg_hom_congruence (φ : Ω →+* Ω) scale_integer_matrix).1
  have ap : φ ∘ x = f.primrec_fst_of_tuple x := funext h.lift.app
  exact ⟨q, h.lift.ind, ap, lift_implies_bijective h.lift, field_extension_valuation_closure, scale_integer_matrix, ev_negation_identity, one, fun c _ => mem_closure_iff_algebraic.2 (h.lift.alg c),
    prime_pull_divisibility field_extension_valuation_closure scale_integer_matrix ((span_2 Ω f).pull_preserves_irreducibility_and_degree partial_sum_mul_element).1 (eigenform_of_q_under_fixing_set scale_integer_matrix.1 one) ((eigenform_of_q_under_fixing_set partial_sum_mul_element.1 (by
      rintro _ ⟨α, β, rfl⟩
      exact automorphism_preserves_coeff_ratios φ q α β ▸ limit_height_le_a (Set.singleton_subset_iff.2 (mem_closure_iff_algebraic.2 h.keep)) (alg_hom_maps_zero_set φ (one ⟨α, β, rfl⟩)))).up f) ev_negation_identity
      ((up_eval_identity f x _).trans (by rw [← ap, eval_commutes_with_twisted_form, show eval x q = 0 from ev_negation_identity, map_zero])) fun k => poly_grade.nonvanishing_not_in_single_chart u (k.trans (limit_height_le_a subset_rfl))⟩

omit [IsAlgClosed κ] in
theorem base_iff_eval_eq_zero (w : witness_structure_algebraic_independence_closure f x φ q u) (hu : u ∈ epsilon_closure κ (ratio_in_field x)) (unit_type_decidable : Transcendental κ u) (y : Fin 3 → κ) :
    Base x u y ↔ eval (algebraMap κ Ω ∘ y) q = 0 := by
  have poly_grade := nonvanishing_on_nonzero_polys.alg_indep_implies_nonvanishing w.ind
  refine ⟨fun h => by_contra fun n => ?_, fun h P e => ?_⟩
  · obtain ⟨O, one_le_I1, one_le_two_pow_nat, one_le_Co_choice_cardinality_bounds_2⟩ := reduction_valuation_roth.D.shift_by_neg_mean (k := κ) (fun o : Option (Fin 3) => o.elim u x)
      (P := witt_ideal κ fun o : Option (Fin 3) => o.elim u fun i => algebraMap κ Ω (y i)) (RingHom.ker_isPrime _) h
    have ev : ∀ (z : Option (Fin 3) → Ω) (p : Polynomial κ), aeval z (Polynomial.aeval (X none) p) = Polynomial.aeval (z none) p :=
      fun z p => by rw [← Polynomial.aeval_algHom_apply, aeval_X]
    have m1 : ∀ a ∈ κ⟮u⟯, a ∈ O := fun a ha => by
      obtain ⟨r, s, rfl⟩ := (mem_adjoin_simple_iff κ a).1 ha
      have i : Polynomial.aeval u r ∈ O := by
        rw [Polynomial.aeval_eq_sum_range]
        exact sum_mem fun i _ => Algebra.smul_def (r.coeff i) (u ^ i) ▸ mul_mem (one_le_I1 _) (pow_mem (one_le_two_pow_nat none) i)
      by_cases z : Polynomial.aeval u s = 0
      · rw [z, div_zero]; exact zero_mem _
      have := not_lt.1 (mt (one_le_Co_choice_cardinality_bounds_2 (Polynomial.aeval (X none) s)).2 fun c => z ((ev _ s).symm.trans c))
      rw [ev] at this
      exact div_eq_mul_inv (Polynomial.aeval u r) _ ▸ mul_mem i ((O.valuation_le_one_iff _).1 (by
        rw [map_inv₀]; exact inv_le_one_of_one_le₀ this))
    have rho_inv_mul_eq_one : ∀ a, IsAlgebraic κ⟮u⟯ a → a ∈ O := fun a ha =>
      (reduction_valuation_roth.D.integral_iff_valuation_subring κ⟮u⟯.toSubalgebra a).1 ha.isIntegral O m1
    obtain ⟨β, hβ⟩ := MvPolynomial.ne_zero_iff.1 w.form.1
    have e : ∀ z, eval z q / q.coeff β = ∑ α ∈ q.support, q.coeff α / q.coeff β * ∏ i, z i ^ α i := fun z => by
      rw [eval_eq', Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ => mul_div_right_comm _ _ _
    have a1 : IsAlgebraic κ⟮u⟯ (eval (algebraMap κ Ω ∘ y) q / q.coeff β) := by
      rw [e]
      exact (algebraicClosure κ⟮u⟯ Ω).sum_mem (fun α _ => mul_mem (mem_closure_iff_algebraic.1 (w.one ⟨α, β, rfl⟩)).isIntegral (prod_mem fun i _ =>
        pow_mem (isIntegral_algebraMap (x := algebraMap κ κ⟮u⟯ (y i))) _)) |>.isAlgebraic
    have a2 : O.valuation (eval (algebraMap κ Ω ∘ y) q / q.coeff β - eval x q / q.coeff β) < 1 := by
      rw [e, e, ← Finset.sum_sub_distrib]
      refine O.valuation.map_sum_lt one_ne_zero fun α _ => ?_
      rw [← mul_sub, map_mul]
      refine (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (rho_inv_mul_eq_one _ (mem_closure_iff_algebraic.1 (w.one ⟨α, β, rfl⟩))))).trans_lt ?_
      have k := (one_le_Co_choice_cardinality_bounds_2 (C (∏ i, y i ^ α i) - ∏ i, X (some i) ^ α i)).1 (by simp [witt_ideal, RingHom.mem_ker])
      simp only [map_sub, map_prod, map_pow, aeval_C, aeval_X] at k
      exact k
    rw [w.on, zero_div, sub_zero] at a2
    have a3 := (O.valuation_le_one_iff _).2 (rho_inv_mul_eq_one _ a1.inv)
    rw [map_inv₀] at a3
    exact a2.not_ge ((inv_le_one₀ (zero_lt_iff.2 ((_root_.map_ne_zero _).2 (div_ne_zero n hβ)))).1 a3)
  obtain ⟨S, hS⟩ : ∃ S : ∀ (M : Type) [Field M] [Algebra κ M], M → hermitian_complex_structure M 2, ∀ (M : Type) [Field M] [Algebra κ M] (a : M),
    S M a = aeval (fun o : Option (Fin 3) => o.elim (C a) X) P := ⟨_, fun _ _ _ _ => rfl⟩
  have s1 : ∀ (M : Type) [Field M] [Algebra κ M] (j : M →ₐ[κ] Ω) a, MvPolynomial.map (j : M →+* Ω) (S M a) = S Ω (j a) :=
    fun M _ _ j a => by
      rw [hS, hS]
      exact (comp_aeval_apply _ (mapAlgHom j) P).trans (congrArg (aeval · P) (funext fun o => by cases o <;> simp))
  have s2 : ∀ z, eval z (S Ω u) = aeval (fun o : Option (Fin 3) => o.elim u z) P := fun z => by
    rw [hS]
    exact (comp_aeval_apply _ ((aeval z).restrictScalars κ) P).trans (congrArg (aeval · P) (funext fun o => by cases o <;> simp))
  have main_theorem_chain_2_main_implication_chains := s1 _ (adjoin κ (insert u (ratio_in_field x))).val ⟨u, subset_adjoin _ _ (.inl rfl)⟩
  have n := poly_grade.map_ne_zero_2 0
  have main_theorem_chain_3_main_implication_chains := eval_homogeneous_component_vanishes (s := insert u (ratio_in_field x)) (fun k => alg_indep_not_in_zero_set w.ind (limit_height_le_a (Set.insert_subset hu (subset_alg_indep_closure _)) k)) (y := (x 0)⁻¹ • x)
    (fun i => .inr ⟨i, 0, (div_eq_inv_mul _ _).symm⟩) (S _ ⟨u, subset_adjoin _ _ (.inl rfl)⟩) (by
      rw [smul_inv_smul₀ n, aeval_def, ← eval_map]; exact (congrArg _ main_theorem_chain_2_main_implication_chains).trans ((s2 x).trans e))
  refine (s2 _).symm.trans ?_
  rw [← (S Ω u).sum_homogeneousComponent, map_sum]
  refine Finset.sum_eq_zero fun m _ => by_contra fun c => c (term_zero_x (prime_pull_divisibility (s := epsilon_closure κ {u}) w.prime w.form (complex_structure_matrix.is_nonzero_homogeneous_intro
    (homogeneousComponent_isHomogeneous m _) fun z => c (by rw [z, map_zero])).1 (eigenform_of_q_under_fixing_set w.form.1 w.one)
    (fun σ k => ⟨1, one_ne_zero, by rw [← graded_map_preserves_homogeneous_components, s1, k u (subset_alg_indep_closure _ rfl), map_one, one_mul]⟩)
    ((aeval_smul_homogeneous_valuation_ring_hom_properties_8 w.form.2 _ _).trans (mul_eq_zero_of_right _ w.on)) ((congrArg (fun G => eval _ (homogeneousComponent m G)) main_theorem_chain_2_main_implication_chains).symm.trans (main_theorem_chain_3_main_implication_chains m))
    fun k => (poly_grade.smul (inv_ne_zero n)).nonvanishing_not_in_single_chart u (k.trans (limit_height_le_a subset_rfl))) h)

theorem main_conjecture_implies_base_exists : implication_a_f_to_g := fun pair_eliminate _ _ _ _ _ _ _ _ _ _ _ _ _ _ h y e => (exists_from_algebraic_independence_closure h).elim fun _ w =>
  (base_iff_eval_eq_zero w (mem_closure_iff_algebraic.2 h.alg) h.commutator_set y).2 (w.lift_2 pair_eliminate y ((base_iff_eval_eq_zero w (mem_closure_iff_algebraic.2 h.alg) h.commutator_set _).1 e))
theorem main_conjecture_implies_power_lift_good : implication_a_h_g_to_i := fun pair_eliminate den _ _ _ _ _ _ _ _ _ _ d _ _ _ _ l h => (exists_from_algebraic_independence_closure h).elim fun _ w => w.main_conclusion pair_eliminate den d l

theorem construction_of (pair_eliminate : main_conjecture_approximation_germ_main) (den : frame_data_structures.valuation_span_membership) (d2 : 2 ≤ f.d) {b : ℕ} (sigma_tendsto_at_top : ∀ s : Set Ω, s.Finite → ∃ t, t ∉ epsilon_closure κ s) (m : divisibility_condition_construction_data f b q)
    (c : ¬ eval_tuple q ⊆ epsilon_closure κ ∅) : n_fibering_set f := by
  obtain ⟨t, ht⟩ := sigma_tendsto_at_top _ (zero_set_degree2_finite q)
  obtain ⟨y, parameter_y_at_least_one, y2⟩ := span_single m.1 m.2.1 ht
  obtain ⟨s, hs⟩ := sigma_tendsto_at_top _ (Set.finite_range y)
  have ind := (nonconstant_zero_set_transcendental m.1 m.2.1 c parameter_y_at_least_one y2).is_unit_of_is_unit_submodule hs
  have e : eval (s • y) q = 0 := (aeval_smul_homogeneous_valuation_ring_hom_properties_8 m.2.1.2 _ _).trans (mul_eq_zero_of_right _ parameter_y_at_least_one)
  generalize s • y = x at ind e
  obtain ⟨σ, hσ⟩ := reduction_valuation_roth.D.equiv_of_same_kernel (k := κ) (y := x) (y' := f.primrec_fst_of_tuple x) (Ideal.ext fun P => by
    simp only [witt_ideal, RingHom.mem_ker, ← f.pull_aeval_commute, map_eq_zero_iff _ ind, map_eq_zero_iff _ f.pull_map_injective])
  obtain ⟨l, integral_operator_analytic, hl⟩ := exists_power_divisibility_for_bijective_endomorphism pair_eliminate d2 b ind (φ := σ.toAlgHom) hσ σ.bijective
  obtain ⟨u, -, -, hu⟩ := exists_singleton_generator_for_root d2 ind m e
  refine witness_structure_algebraic_independence_closure.main_conclusion pair_eliminate den d2 integral_operator_analytic ⟨ind, ?_, bijective_iterate_of_bijective σ.bijective l, m.1, m.2.1, e, hu, (zero_set_subset_alg_indep d2 (.alg_indep_implies_nonvanishing ind) m e).trans (limit_height_le_a ?_), hl q m e⟩
  · rw [homogeneous_injective_system.pow_eval_iterate]
    clear hl integral_operator_analytic
    induction l with
    | zero => rfl
    | succ l ih => rw [Function.iterate_succ_apply', ← ih, ← graded_component_homomorphism_compat, ← hσ, pow_succ]; rfl
  · rintro _ ⟨i, j, rfl⟩
    exact adjoin_subset_integral_closure (div_mem (subset_adjoin _ _ ⟨i, rfl⟩) (subset_adjoin _ _ ⟨j, rfl⟩))

omit [IsAlgClosed κ] [CharZero κ] in
theorem exists_alg_closed_field_with_hyperfilter : ∃ (Ω : Type) (_ : Field Ω) (_ : IsAlgClosed Ω) (_ : Algebra κ Ω) (j : (ℕ → κ) →ₐ[κ] Ω),
    (∀ a, j a = 0 → ∀ᶠ k in (Filter.hyperfilter ℕ : Filter ℕ), a k = 0) ∧ ∀ s : Set Ω, s.Finite → ∃ t, t ∉ epsilon_closure κ s := by
  let F := Filter.Germ (Filter.hyperfilter ℕ : Filter ℕ) κ
  let Ω := AlgebraicClosure (FractionRing (MvPolynomial ℕ F))
  let j := (algebraMap F Ω).comp (Filter.Germ.coeRingHom (Filter.hyperfilter ℕ : Filter ℕ))
  letI : Algebra κ Ω := (j.comp (algebraMap κ (ℕ → κ))).toAlgebra
  refine ⟨Ω, _, inferInstance, _, ⟨j, fun _ => rfl⟩, fun a h => Filter.Germ.coe_eq.1 ((map_eq_zero (algebraMap F Ω)).1 h),
    fun s hs => by_contra fun c => ?_⟩
  have inj : Function.Injective (algebraMap (MvPolynomial ℕ F) Ω) := by
    rw [IsScalarTower.algebraMap_eq (MvPolynomial ℕ F) (FractionRing (MvPolynomial ℕ F)) Ω]
    exact (algebraMap (FractionRing (MvPolynomial ℕ F)) Ω).injective.comp (IsFractionRing.injective (MvPolynomial ℕ F) _)
  have ind : AlgebraicIndependent κ fun n : ℕ => algebraMap (MvPolynomial ℕ F) Ω (X n) := algebraicIndependent_iff.2 fun P e =>
    MvPolynomial.map_injective ((Filter.Germ.coeRingHom (Filter.hyperfilter ℕ : Filter ℕ)).comp (algebraMap κ (ℕ → κ))) (RingHom.injective _)
      (inj (by
        rw [map_zero, map_zero, ← e]
        clear e
        induction P using MvPolynomial.induction_on with
        | C a => rw [map_C, aeval_C]; exact (IsScalarTower.algebraMap_apply F (MvPolynomial ℕ F) Ω _).symm
        | add p q hp hq => simp only [map_add, hp, hq]
        | mul_X p i hp => simp only [map_mul, hp, map_X, aeval_X]))
  exact Set.infinite_range_of_injective ind.injective (hs.finite_of_encard_le ((Matroid.Indep.encard_le_eRk_of_subset
    (M := AlgebraicIndependent.matroid κ Ω) ind.to_subtype_range fun t _ => not_not.1 (not_exists.1 c t)).trans
    ((Matroid.eRk_closure_eq _ _).trans_le (Matroid.eRk_le_encard _ _))))
omit [IsAlgClosed κ] [CharZero κ] in
theorem lift_homogeneous_polynomial_sequence {m : ℕ} (p : ℕ → hermitian_complex_structure κ 2) (h : ∀ k, (p k).IsHomogeneous m) :
    ∃ P : hermitian_complex_structure (ℕ → κ) 2, P.IsHomogeneous m ∧ ∀ α k, P.coeff α k = (p k).coeff α := by
  classical
  have d : ∀ α : Fin 3 →₀ ℕ, α ∈ Finset.finsuppAntidiag Finset.univ m ↔ α.degree = m := fun α => by simp [Finsupp.degree_eq_sum]
  refine ⟨∑ α ∈ Finset.finsuppAntidiag Finset.univ m, monomial α fun k => (p k).coeff α,
    .sum _ _ _ fun α a => isHomogeneous_monomial _ ((d α).1 a), fun α k => ?_⟩
  simp only [coeff_sum, coeff_monomial, Finset.sum_ite_eq', d]
  split_ifs with e
  exacts [rfl, ((h k).coeff_eq_zero e).symm]

theorem mem_2 (pair_eliminate : main_conjecture_approximation_germ_main) (den : frame_data_structures.valuation_span_membership) : good_at_edge_implies_good_or_trivial := by
  intro κ _ _ _ f d2 b E m
  obtain ⟨Ω, _, _, _, j, ring_int_embedding, sigma_tendsto_at_top⟩ := exists_alg_closed_field_with_hyperfilter (κ := κ)
  have us : ∀ (g : homogeneous_injective_system κ 2) r, up κ g r = g.pull r := fun g r => congrArg (bind₁ · r) (funext fun i => MvPolynomial.map_id _)
  choose P p1 p2 main_composite_result_height_bounds using fun n => (pair_eliminate.1 κ 2 (f.pow n)).1 E m.1
  have dg : ∀ n, (P n).totalDegree ≤ b := fun n => (m.2.2 n).elim fun r h =>
    (totalDegree_le_of_dvd_of_isDomain ((main_composite_result_height_bounds n r).1 (us _ r ▸ h.2.2)) h.1.1).trans h.2.1
  obtain ⟨e, he⟩ := Finite.exists_infinite_fiber fun n => (⟨_, Nat.lt_succ_of_le (dg n)⟩ : Fin (b + 1))
  obtain ⟨i, choice_I2_lower_bound, choice_alpha_exponential_bound⟩ : ∃ i : ℕ → ℕ, i.Injective ∧ ∀ k, (P (i k)).totalDegree = e := ⟨fun k => (@Infinite.natEmbedding _ he k).1,
    Subtype.val_injective.comp (@Infinite.natEmbedding _ he).injective, fun k => congrArg Fin.val (@Infinite.natEmbedding _ he k).2⟩
  have nz : ∀ {n : ℕ} {p : ℕ → hermitian_complex_structure κ 2} {Q : hermitian_complex_structure (ℕ → κ) 2}, (∀ k, p k ≠ 0) → Q.IsHomogeneous n → (∀ α k, Q.coeff α k = (p k).coeff α) →
      complex_structure_matrix (MvPolynomial.map (j : _ →+* Ω) Q) ∧ (MvPolynomial.map (j : _ →+* Ω) Q).totalDegree = n := fun {n p Q} a c d =>
    complex_structure_matrix.is_nonzero_homogeneous_intro (c.map _) fun z => by
      obtain ⟨k, hk⟩ := ((Filter.eventually_all_finset Q.support).2 fun α _ =>
        ring_int_embedding (Q.coeff α) ((coeff_map _ _ _).symm.trans (congrArg (·.coeff α) z))).exists
      exact a k (MvPolynomial.ext _ _ fun α => (d α k).symm.trans ((em _).elim (hk α) fun c => congrFun (notMem_support_iff.1 c) k))
  obtain ⟨Q, field_extension_valuation_closure, existence_of_t_and_pi⟩ := lift_homogeneous_polynomial_sequence (fun k => P (i k)) fun k => choice_alpha_exponential_bound k ▸ (p2 _ m.2.1).2
  have eval_mv_poly_times_discriminant_power := (nz (fun k => (p1 _).ne_zero) field_extension_valuation_closure existence_of_t_and_pi).1
  have adjugate_times_eval : ∀ s, ∃ r, complex_structure_matrix r ∧ r.totalDegree ≤ b ∧ MvPolynomial.map (j : _ →+* Ω) Q ∣ up Ω (f.pow s) r := fun s => by
    have h1 : ∀ k, (P (i k + s) * X 0 ^ (b - (P (i k + s)).totalDegree)).IsHomogeneous b := fun k => by
      simpa only [Nat.add_sub_cancel' (dg _)] using (p2 (i k + s) m.2.1).2.mul (isHomogeneous_X_pow 0 (b - (P (i k + s)).totalDegree))
    have h2 := fun k => mul_ne_zero (p1 (i k + s)).ne_zero (pow_ne_zero (b - (P (i k + s)).totalDegree) (X_ne_zero 0))
    choose c hc using fun k => (main_composite_result_height_bounds (i k) ((f.pow s).pull (P (i k + s) * X 0 ^ (b - (P (i k + s)).totalDegree)))).1 (by
      rw [← homogeneous_injective_system.compose_pull, ← homogeneous_injective_system.pow_add_morphism_pullback_composition]; exact (main_composite_result_height_bounds _ _).2 (dvd_mul_right _ _))
    obtain ⟨R, r1, r2⟩ := lift_homogeneous_polynomial_sequence _ h1
    obtain ⟨D, -, d1⟩ := lift_homogeneous_polynomial_sequence (m := (f.pow s).d * b - e) c fun k => by
      obtain ⟨a, a'⟩ := complex_structure_matrix.is_nonzero_homogeneous_intro (h1 k) (h2 k)
      obtain ⟨g, g'⟩ := (f.pow s).pull_preserves_irreducibility_and_degree a
      have g1 := g.val_aeval_dvd (Dvd.intro_left _ (hc k).symm)
      rw [hc, a', totalDegree_mul_of_isDomain (p1 _).ne_zero g1.1, choice_alpha_exponential_bound] at g'
      exact (Nat.eq_sub_of_add_eq' g') ▸ g1.2
    refine ⟨_, (nz h2 r1 r2).1, (nz h2 r1 r2).2.le, MvPolynomial.map (j : _ →+* Ω) D, ?_⟩
    have k : ∀ {p : ℕ → hermitian_complex_structure κ 2} {Q : hermitian_complex_structure (ℕ → κ) 2}, (∀ α k, Q.coeff α k = (p k).coeff α) → ∀ k,
        MvPolynomial.map (Pi.evalRingHom (fun _ => κ) k) Q = p k := fun h k => MvPolynomial.ext _ _ fun α => (coeff_map _ _ _).trans (h α k)
    rw [← map_mul, show Q * D = bind₁ (fun l => MvPolynomial.map (algebraMap κ _) ((f.pow s).F l)) R from
      MvPolynomial.ext _ _ fun α => funext fun n => (coeff_map (Pi.evalRingHom (fun _ => κ) n) _ α).symm.trans (.trans (by
        rw [map_mul, k existence_of_t_and_pi, k d1, ← hc, map_bind₁, k r2, ← us]
        simp only [MvPolynomial.map_map]; rfl) (coeff_map (Pi.evalRingHom (fun _ => κ) n) _ α)), map_bind₁]
    simp only [up, MvPolynomial.map_map, AlgHom.comp_algebraMap]
  refine or_iff_not_imp_right.2 fun nm => ?_
  have ind : ∀ G : hermitian_complex_structure Ω 2, G ∣ MvPolynomial.map (j : _ →+* Ω) Q → ∃ A : hermitian_complex_structure κ 2,
      Associated (MvPolynomial.map (algebraMap κ Ω) A) G := fun G => by
    induction G using UniqueFactorizationMonoid.induction_on_prime with
    | h₁ => exact fun _ => ⟨0, by rw [map_zero]⟩
    | h₂ G h => exact fun _ => ⟨1, map_one (MvPolynomial.map (algebraMap κ Ω)) ▸ (associated_one_iff_isUnit.2 h).symm⟩
    | h₃ G p _ hp ih =>
      intro d
      have d' := (dvd_mul_right p G).trans d
      obtain ⟨A, -, a⟩ := const (κ := κ) (eval_mv_poly_times_discriminant_power.val_aeval_dvd d') (not_not.1 (mt (construction_of pair_eliminate den d2 sigma_tendsto_at_top ⟨hp, eval_mv_poly_times_discriminant_power.val_aeval_dvd d', fun s =>
        (adjugate_times_eval s).imp fun _ h => ⟨h.1, h.2.1, d'.trans h.2.2⟩⟩) nm))
      obtain ⟨A', a'⟩ := ih ((dvd_mul_left G p).trans d)
      exact ⟨A * A', map_mul (MvPolynomial.map (algebraMap κ Ω)) A A' ▸ a.mul_mul a'⟩
  obtain ⟨A, v, ratio_le_sum_cross⟩ := ind _ dvd_rfl
  obtain ⟨c, -, hc⟩ := isUnit_iff_eq_C_of_isReduced.1 v.isUnit
  have e_two_arg_function : A ≠ 0 := fun z => eval_mv_poly_times_discriminant_power.1 (by rw [← ratio_le_sum_cross, z, map_zero, zero_mul])
  obtain ⟨β, hβ⟩ := MvPolynomial.ne_zero_iff.1 e_two_arg_function
  have co : ∀ α, j (Q.coeff α) = c * algebraMap κ Ω (A.coeff α) := fun α => by
    rw [← coeff_map, ← coeff_C_mul, ← hc, mul_comm, ratio_le_sum_cross, coeff_map]; rfl
  have ev : ∀ᶠ k in (Filter.hyperfilter ℕ : Filter ℕ), ∀ α, A.coeff β * Q.coeff α k = Q.coeff β k * A.coeff α := by
    classical
    refine ((Filter.eventually_all_finset (Q.support ∪ A.support)).2 fun α _ => ring_int_embedding (A.coeff β • Q.coeff α - A.coeff α • Q.coeff β)
      (by rw [map_sub, map_smul, map_smul, co, co, Algebra.smul_def, Algebra.smul_def]; ring)).mono fun k h α => ?_
    by_cases e : α ∈ Q.support ∪ A.support
    · exact (sub_eq_zero.1 (h α e)).trans (mul_comm _ _)
    · simp only [Finset.mem_union, not_or, notMem_support_iff] at e
      simp [e.1, e.2]
  refine eigenvalue_cardinality_bound pair_eliminate m.1 m.2.1 e_two_arg_function (Set.Infinite.image choice_I2_lower_bound.injOn fun c => Filter.notMem_hyperfilter_of_finite c ev) ?_
  rintro _ ⟨k, hk, rfl⟩
  have e1 : P (i k) * C (A.coeff β) = C ((P (i k)).coeff β) * A := MvPolynomial.ext _ _ fun α => by
    rw [mul_comm, coeff_C_mul, coeff_C_mul, ← existence_of_t_and_pi, ← existence_of_t_and_pi]; exact hk α
  exact (main_composite_result_height_bounds _ _).2 (((p1 _).dvd_or_dvd (Dvd.intro _ e1)).resolve_left fun d => (p1 _).not_unit (isUnit_of_dvd_unit d (IsUnit.map C
    (Ne.isUnit fun z => mul_ne_zero (p1 _).ne_zero (C_ne_zero.2 hβ) (by rw [e1, z, map_zero, zero_mul])))))

end
end height_chain_conjectures.W
