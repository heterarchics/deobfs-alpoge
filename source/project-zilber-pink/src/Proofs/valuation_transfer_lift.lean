import Proofs.approximation_homomorphism_valuation
import Proofs.valuation_galois

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.measurable_bounded_measurable_bounded_integrability
open almost_complex_lattice_automorphic.cell_lifting_data.T almost_complex_lattice_automorphic.arithmetic_galois_representation_data almost_complex_lattice_automorphic.arithmetic_galois_representation_data.structure_equiv_lift almost_complex_lattice_automorphic.arithmetic_galois_representation_data.structure_equiv_lift.main_structure_graded_algebra_evaluation_complex almost_complex_lattice_automorphic.derivations_valuations_frobenius MvPolynomial

theorem diag_weight_shift : axiom_set_for_main_theorem := fun T => ⟨fun _ => injective_eventually, exists_graded_algebra_equiv T, fun s g h => by
  have k : ∀ s : ℂˣ, s.1 ∈ algebraic_closure_Q_in_C → ∃ Φ : T.R →ₐ[algebraic_closure_Q_in_C] T.R, ∀ x f, T.ev x (Φ f) = T.ev (s • x) f := fun s h =>
    ⟨((Polynomial.aeval (algebraMap algebraic_closure_Q_in_C T.R ⟨s, h⟩)).restrictScalars algebraic_closure_Q_in_C).comp T.indicator_nnreal_module_map_teichmuller, fun x f => by
      simpa [graded_map_eval_spec] using (Polynomial.eval₂_at_apply (p := T.indicator_nnreal_module_map_teichmuller f) (T.ev x : T.R →+* ℂ) (algebraMap algebraic_closure_Q_in_C T.R ⟨s, h⟩)).symm⟩
  obtain ⟨Φ, a⟩ := k s h
  obtain ⟨Ψ, b⟩ := k s⁻¹ (by simpa using h)
  exact ⟨(AlgEquiv.ofAlgHom Φ Ψ (AlgHom.ext fun f => ev_eq_implies_f_eq_f fun x => by simp [a, b]) (AlgHom.ext fun f => ev_eq_implies_f_eq_f fun x => by
    simp [a, b])).trans (T.ρ g⁻¹), fun x f => (rho_ev_commute _ _ _).trans (by rw [inv_inv]; exact a _ _)⟩⟩
theorem approx_norm : cross_sum_definition := fun T m V p ⟨hp, K, π, s, _, h⟩ => ⟨h.exists_valuation, fun f => ⟨h.den hp f, h.approx_norm, fun i => by
  classical
  by_cases f_i_nonzero : f = 0
  · exact ⟨1, fun w _ _ => by simp [f_i_nonzero]⟩
  obtain ⟨P, a, b, c⟩ := m.exists_nonindep_polynomial f
  have combined_param := fun n => h.action_preserves_membership (c n).1 ((c n).2 (integralClosure (m.A V ⊤) T.R).toSubring fun g r => m.galois_action_preserves_integrality r i)
  have top : (⟨_, combined_param P.natDegree⟩ : m.A V ⊤) ∉ m.closure_transfer_across_spans V ⊤ := fun z => (Ideal.ne_top_iff_one _).1 h.p_prime_in_ring.ne_top
    ((Subtype.ext a.coeff_natDegree : (⟨_, combined_param P.natDegree⟩ : m.A V ⊤) = 1) ▸ z)
  have ex : ∃ n, (⟨_, combined_param n⟩ : m.A V ⊤) ∉ m.closure_transfer_across_spans V ⊤ := ⟨_, top⟩
  obtain ⟨j, delta_x_expansion_sum, delta_eq_difference⟩ : ∃ j, (⟨_, combined_param j⟩ : m.A V ⊤) ∉ m.closure_transfer_across_spans V ⊤ ∧ ∀ n < j, (⟨_, combined_param n⟩ : m.A V ⊤) ∈ m.closure_transfer_across_spans V ⊤ :=
    ⟨_, Nat.find_spec ex, fun _ l => not_not.1 (Nat.find_min ex l)⟩
  obtain ⟨k, e⟩ := Nat.exists_eq_add_of_le (not_lt.1 (mt (delta_eq_difference _) top))
  rw [Polynomial.eval_eq_sum_range, e, add_assoc, Finset.sum_range_add, add_eq_zero_iff_eq_neg] at b
  choose N hN using fun n : Fin j => show (⟨_, combined_param n⟩ : m.A V ⊤) ∈ (Ideal.span {(p : m.A V ⊤)}).radical by
    rw [Ideal.radical_eq_sInf]
    exact Ideal.mem_sInf.2 fun {q} ⟨l, _⟩ => h.span_le_of_mem hp q (l (Ideal.subset_span rfl)) (delta_eq_difference n n.2)
  refine ⟨j * ∑ n, N n, fun w u l => ?_⟩
  have z : 0 < w.valuation (T.ι f) := by simpa [zero_lt_iff] using f_i_nonzero
  have le := fun a => (w.valuation_le_one_iff _).2 (u a).1
  have u1 : w.valuation (T.ι (P.coeff (j + 0) * f ^ (j + 0))) = w.valuation (T.ι f) ^ j := by
    rw [add_zero, map_mul, map_mul, u.lift_mul_invariance delta_x_expansion_sum, one_mul, map_pow, map_pow]
  have e2 := congrArg (fun y => w.valuation (T.ι y)) b
  simp only [map_neg, Valuation.map_neg, map_sum] at e2
  rw [Valuation.map_sum_eq_of_lt _ (Finset.mem_range.2 k.succ_pos) fun n r => by
    rw [u1, map_mul, map_mul, map_pow, map_pow]
    exact (mul_le_of_le_one_left' (le ⟨_, combined_param _⟩)).trans_lt (pow_lt_pow_right_of_lt_one₀ z l (by simp at r; omega)), u1] at e2
  by_contra! q
  refine (Valuation.map_sum_lt _ (pow_pos z j).ne' fun n r => lt_of_pow_lt_pow_left₀ (∑ n, N n) zero_le ?_).ne e2
  obtain ⟨d, t⟩ := Ideal.mem_span_singleton.1 (hN ⟨n, Finset.mem_range.1 r⟩)
  replace t : P.coeff n ^ _ = p * d.1 := congrArg Subtype.val t
  rw [← pow_mul, map_mul, map_mul, map_pow, map_pow]
  refine ((pow_le_pow_left₀ zero_le (mul_le_of_le_one_right' (pow_le_one' l.le _)) _).trans ((pow_le_pow_of_le_one zero_le (le ⟨_, combined_param n⟩)
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ ⟨n, Finset.mem_range.1 r⟩))).trans ?_)).trans_lt q
  rw [← map_pow, ← map_pow, t, map_mul, map_mul, map_natCast]
  exact mul_le_of_le_one_right' (le d)⟩, fun w u => h.val u⟩
theorem of_card_le_r : h_injectivity_bound := fun _ _ _ _ ⟨hp, _, _, _, _, h⟩ _ => ⟨fun o l e _ a _ => h.of_card_le_r hp o l e a, fun l _ _ => h.exists_group_element_scaling l⟩
theorem to_witness : primitive_root_conjugation := fun _ _ _ _ ⟨hp, _, _, _, _, h⟩ _ => h.to_witness hp
theorem star : equivariance_valuation_approximation := fun _ _ _ _ ⟨hp, _, _, _, _, h⟩ _ _ _ _ l e a b c d i j k _ => h.star hp l e a b c d i j k
theorem group_element_valuation_transfer_property : group_element_valuation_transfer_power_series_valuation_galois := fun T m m' V p g ⟨hp, _, _, _, _, h⟩ k => ⟨fun x c => iff_max_valuation.2 (by
    simpa only [RingHom.coe_coe, rho_ev_commute, inv_inv] using h.exists_commute hp k (T.ev x : T.R →+* ℂ) V (fun c => by simp) c.1 c.2),
  fun w u => h.exists_commute hp k T.ι w u.ring_hom_agreement_on_vanishing_elements (fun i => (u ⟨_, m.z_in_A_V_K V i⟩).1) (h.exists_chi_unit_valuation u)⟩
theorem transfer_prop_a : equivalence_under_conjugation_subgroup_valuation_equivalence := fun T m m' V p g A A' can d d' le le' etale_and_subring et' c c' k => by
  have matrix_right_inverse : ∀ x, m.triplet_structure V x → ∃ s : ℂˣ, m'.triplet_structure V (s • g • x) := fun x a => (k x).1 ⟨1, by simpa using a⟩
  have matrix_left_inverse : ∀ x, m'.triplet_structure V x → ∃ s : ℂˣ, m.triplet_structure V (s • g⁻¹ • x) := fun x a => (k _).2 ⟨1, by simpa using a⟩
  have bound_iterated := (group_element_valuation_transfer_property T m m' V p g d fun x _ => matrix_right_inverse x).2
  have k_leq_R_bound := (group_element_valuation_transfer_property T m' m V p g⁻¹ d' fun x _ => matrix_left_inverse x).2
  obtain ⟨-, _, _, _, -, h⟩ := d
  obtain ⟨-, _, _, _, -, h'⟩ := d'
  have a := h.from_membership can h' le etale_and_subring c bound_iterated
  have b := h'.from_membership can h le' et' (by simpa using c') k_leq_R_bound
  exact equiv_bounded_iff a (by simpa using b) (fun x t => transfer_under_g a (by simpa using b) t (matrix_right_inverse x t).choose_spec)
    fun x t => transfer_under_g b a t (matrix_left_inverse x t).choose_spec
theorem image_set_under_morphism : equivariant_transfer_statement := fun T m m' V K π s π' s' p g can hp d d' h h' A _ le le' etale_and_subring et' =>
  transfer_prop_a T m m' V p g A _ can ⟨hp, K, π, s, d, h⟩ ⟨hp, K, π', s', d', h'⟩ le le' etale_and_subring et' (fun a r => le' ⟨a, r, rfl⟩) (by
    rintro _ ⟨a, r, rfl⟩; simpa [mul_assoc] using le r)

section
variable {P Q : ℕ → ValuationSubring ℂ → Prop}
theorem predicate_implication_power_series_valuation_galois (h : holds_for_all_large_primes_def P) (k : ∀ p V, p.Prime → V.valuation p < 1 → P p V → Q p V) : holds_for_all_large_primes_def Q :=
  h.imp fun _ a => ⟨a.1, fun p b c V d => k p V b d (a.2 p b c V d)⟩
theorem universal_implies_predicate (k : ∀ p V, P p V) : holds_for_all_large_primes_def P := ⟨1, one_pos, fun p _ _ V _ => k p V⟩
theorem predicate_conjunction_power_series_valuation_galois (h : holds_for_all_large_primes_def P) (k : holds_for_all_large_primes_def Q) : holds_for_all_large_primes_def fun p V => P p V ∧ Q p V :=
  let ⟨M, a, b⟩ := h; let ⟨N, c, d⟩ := k
  ⟨M * N, Nat.mul_pos a c, fun p i j V l => ⟨b p i (mt (·.mul_right N) j) V l, d p i (mt (·.mul_left M) j) V l⟩⟩
theorem finite_intersection_preserves_property {ι : Type} [Finite ι] {P : ι → ℕ → ValuationSubring ℂ → Prop} (h : ∀ i, holds_for_all_large_primes_def (P i)) : holds_for_all_large_primes_def fun p V => ∀ i, P i p V := by
  haveI := Fintype.ofFinite ι
  choose N a b using h
  exact ⟨∏ i, N i, Finset.prod_pos fun i _ => a i, fun p c d V l i =>
    b i p c (mt (·.trans (Finset.dvd_prod_of_mem N (Finset.mem_univ i))) d) V l⟩
theorem ab_membership_in_valuations {c : ℂ} (h : IsAlgebraic ℚ c) : holds_for_all_large_primes_def fun _ V => c ∈ V := by
  obtain ⟨d, d0, i⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 h).exists_integral_multiple
  refine ⟨d.natAbs, Int.natAbs_pos.2 d0, fun p a b V l => ?_⟩
  have := (V.valuation_le_one_iff _).2 (matrix_quadratic_form_bounds.valuation_gauss_sum_transcendence.integral_implies_mem_R V (i.smul d.sign))
  rwa [smul_smul, Int.sign_mul_self_eq_natAbs, zsmul_eq_mul, map_mul, Int.cast_natCast, valuation_of_coprime_natural_number_valuation_galois_descent V a l b, one_mul,
    V.valuation_le_one_iff] at this
variable {T : structure_equiv_lift} (m : T.main_structure_graded_algebra_evaluation_complex)
theorem element_in_adic_extension {f : T.R} (h : f ∈ T.span_implies m.Γ) : holds_for_all_large_primes_def fun _ V => f ∈ m.A V ⊤ := by
  replace h := (m.full f).1 h
  induction h using Algebra.adjoin_induction with
  | mem x a => exact universal_implies_predicate fun _ _ => Subring.subset_closure (.inr a)
  | algebraMap c => exact predicate_implication_power_series_valuation_galois (ab_membership_in_valuations (mem_algebraicClosure_iff.1 c.2)) fun _ _ _ _ => m.coeq_mem_span
  | add a b _ _ i j => exact predicate_implication_power_series_valuation_galois (predicate_conjunction_power_series_valuation_galois i j) fun _ _ _ _ k => add_mem k.1 k.2
  | mul a b _ _ i j => exact predicate_implication_power_series_valuation_galois (predicate_conjunction_power_series_valuation_galois i j) fun _ _ _ _ k => mul_mem k.1 k.2
theorem element_is_integral (f : T.R) : holds_for_all_large_primes_def fun _ V => IsIntegral (m.A V ⊤) f :=
  let ⟨P, a, b, c⟩ := m.exists_nonindep_polynomial f
  predicate_implication_power_series_valuation_galois (finite_intersection_preserves_property fun n : P.support => element_in_adic_extension m (c n).1) fun _ _ _ _ k => monic_root_in_subring_is_integral _ a (fun n => by
    by_cases q : n ∈ P.support
    exacts [k ⟨n, q⟩, Polynomial.notMem_support_iff.1 q ▸ zero_mem _]) b
theorem group_action_integral_and_stability (m' : T.main_structure_graded_algebra_evaluation_complex) (g : T.G) : holds_for_all_large_primes_def fun _ V => (∀ j, IsIntegral (m.A V ⊤) (T.ρ g⁻¹ (m'.z j))) ∧ ∀ x, m.triplet_structure V x → m'.triplet_structure V (g • x) := by
  obtain ⟨A, l, fx⟩ := m.congruence_subset fun c : m'.χ => T.ρ g⁻¹ (m'.monomial_two_var c)
  choose N hN using fun c : m.χ => m.max_distance l.op _ (Set.range_subset_iff.2 fx) (symplectic_structure A).one_mem (fun x q => by
    obtain ⟨c, k, n⟩ := ((m'.special_mu_set _).1 ⟨g • x, rfl⟩).1
    exact absurd (by simpa only [RingHom.coe_coe, rho_ev_commute, inv_inv] using q _ ⟨⟨c, k⟩, rfl⟩) ((m'.monomial_nonvanishing_analytic (T.ev (g • x) : T.R →+* ℂ)).2 n)) c.2
  choose a ha using fun c => Ideal.mem_span_range_iff_exists_fun.1 (hN c)
  refine predicate_implication_power_series_valuation_galois (predicate_conjunction_power_series_valuation_galois (finite_intersection_preserves_property fun j => element_is_integral m _) (finite_intersection_preserves_property fun c => finite_intersection_preserves_property fun c' => element_is_integral m (a c c'))) fun p V _ _ ⟨i, j⟩ =>
    ⟨i, fun x ⟨z, c, k, u⟩ => ?_⟩
  have v := fun f => m.valuation_ring_preserves_integrality_valuation_integral_closure_galois (f := f) (K := ⊤) (T.ev x : T.R →+* ℂ) V (m.ev_preserves_valuation_on_integral_closure z)
  have z' : ∀ j, T.ev (g • x) (m'.z j) ∈ V := fun j => by simpa only [RingHom.coe_coe, rho_ev_commute, inv_inv] using v _ (i j)
  refine ⟨z', by_contra fun n => ?_⟩
  have := congrArg (fun y => V.valuation (T.ev x y)) (ha ⟨c, k⟩)
  simp only [mul_one, map_pow, u, one_pow, map_sum, map_mul (T.ev x), rho_ev_commute, inv_inv] at this
  exact (Valuation.map_sum_lt _ one_ne_zero fun c' _ => (map_mul _ _ _).trans_lt (mul_lt_one_of_nonneg_of_lt_one_right
    ((V.valuation_le_one_iff _).2 (v _ (j _ c'))) zero_le (lt_of_le_of_ne ((V.valuation_le_one_iff _).2
      (m'.ev_preserves_valuation_on_integral_closure (K := ⊤) z' _ (m'.aeval_monomial_in_V V _))) fun e => n ⟨_, c'.2, e⟩))).ne this
theorem evaluation_span_membership_power_series_valuation_galois {S : Set T.R} {f : T.R} (h : (T.ev · f) ∈ Submodule.span ℂ ((fun f x => T.ev x f) '' S)) : f ∈ Submodule.span algebraic_closure_Q_in_C S := by
  obtain ⟨b, -, e, i⟩ := exists_linearIndependent algebraic_closure_Q_in_C S
  rw [← e]
  by_contra n
  refine (T.ind _ (LinearIndepOn.id_insert i n)).notMem_span_of_insert (mt (Submodule.subset_span ·) n) (Submodule.span_le.2 ?_ h)
  rintro _ ⟨a, r, rfl⟩
  exact (Submodule.span_le (p := ((Submodule.span ℂ ((fun f x => T.ev x f) '' b)).restrictScalars algebraic_closure_Q_in_C).comap (LinearMap.pi fun x => (T.ev x).toLinearMap))).2
    (fun y t => Submodule.subset_span ⟨y, t, rfl⟩) (e.ge (Submodule.subset_span r))
end
theorem transfer_prop_b : universal_equivalence_and_implication_subgroup_valuation_equivalence := fun T m m' => ⟨fun g => predicate_implication_power_series_valuation_galois (predicate_conjunction_power_series_valuation_galois (group_action_integral_and_stability m m' g) (group_action_integral_and_stability m' m g⁻¹)) fun _ _ _ _ ⟨a, b⟩ =>
  equiv_bounded_iff a.1 (by simpa using b.1) a.2 b.2, fun x r => by
  obtain ⟨c, k, n⟩ := ((m.special_mu_set _).1 ⟨x, rfl⟩).1
  exact predicate_implication_power_series_valuation_galois (finite_intersection_preserves_property fun i => predicate_conjunction_power_series_valuation_galois (ab_membership_in_valuations (ev_is_algebraic_dense_approximation_module_transfer r (m.z i))) (ab_membership_in_valuations (ev_is_algebraic_dense_approximation_module_transfer r (m.z i)).inv)) fun _ V _ _ h =>
    membership_char_equivalence.2 ⟨fun i => (h i).1, c, k, fun i q => (unit_mul_mem_iff V (h i).1).2 fun z => ((normed_field_ideal_divisibility V).1 z).elim (n i q) fun z => z (h i).2⟩⟩

theorem property_C_monotone (p1 : matrix_quadratic_form_bounds.F.poly_q) (g_at_base : matrix_quadratic_form_bounds.F.nullstellensatz_over_countable_field) (ib : integral_dependence_bounded_ratio) : twist_bound_statement := by
  intro T m ι _ _ j f u C ring_int_embedding f1 u1 hC
  classical
  let r : m.κ ⊕ Option ι → T.R := Sum.elim m.z fun o => o.elim f u
  obtain ⟨A, l, fx⟩ := m.congruence_subset r
  have idempotent_commutes_with_a : ∀ x P, eval (fun a => T.ev x (r a)) (map (algebraMap algebraic_closure_Q_in_C ℂ) P) = T.ev x (aeval r P) := fun x P => by
    rw [eval_map, ← aeval_def, comp_aeval_apply]
  haveI := RingHom.ker_isPrime (aeval (R := algebraic_closure_Q_in_C) r)
  obtain ⟨P₀, a0, index_three⟩ := (Ideal.comap_map_eq_self_iff_of_isPrime (f := map (algebraMap algebraic_closure_Q_in_C ℂ)) (RingHom.ker (aeval (R := algebraic_closure_Q_in_C) r))).1
    (le_antisymm (fun Q q => injective_eventually fun x => (idempotent_commutes_with_a x Q).symm.trans ((Ideal.map_le_iff_le_comap (K := RingHom.ker
      (eval fun a => T.ev x (r a)))).2 (fun R z => (idempotent_commutes_with_a x R).trans (by rw [show aeval r R = 0 from z, map_zero])) q)) Ideal.le_comap_map)
  obtain ⟨η, h_eta_ne_one, choose_property_2⟩ := g_at_base _ P₀ matrix_quadratic_form_bounds.F.algebraic_closure_Q_in_C a0 ((Algebraic.countable ℚ ℂ).mono fun x a => mem_algebraicClosure_iff.1 a)
  have pt : ∀ x, (fun a => T.ev x (r a)) ∈ zeroLocus ℂ (matrix_quadratic_form_bounds.F.coefficient_vanishing_ideal matrix_quadratic_form_bounds.F.algebraic_closure_Q_in_C η) := fun x =>
    (Ideal.span_le (I := RingHom.ker (eval _))).2 fun Q ⟨q, e⟩ => by
      obtain ⟨R, rfl⟩ := (mem_range_map_iff_coeffs_subset (f := algebraMap algebraic_closure_Q_in_C ℂ)).2 fun a k =>
        let ⟨d, _, k⟩ := mem_coeffs_iff.1 k; ⟨⟨_, q d⟩, k.symm⟩
      exact (idempotent_commutes_with_a x R).trans (by rw [show aeval r R = 0 from index_three.le (choose_property_2 _ q e), map_zero])
  obtain ⟨x₀⟩ : Nonempty T.X := by_contra fun n => one_ne_zero (injective_eventually (f := 1) fun x => (n ⟨x⟩).elim)
  obtain ⟨c, k, n⟩ := ((m.special_mu_set _).1 ⟨x₀, rfl⟩).1
  replace n := (m.monomial_nonvanishing_analytic (T.ev x₀ : T.R →+* ℂ)).2 n
  let b : MvPolynomial (m.κ ⊕ Option ι) ℂ := ∏ i ∈ c.support, X (.inl i) ^ c i
  have prime_bound : ∀ x, eval (fun a => T.ev x (r a)) b = T.ev x (m.monomial_two_var c) := fun x => by simp [b, r, main_structure_graded_algebra_evaluation_complex.monomial_two_var, Finsupp.prod]
  obtain ⟨Q, q_bracket_bound, pm_identity⟩ := ib _ (matrix_quadratic_form_bounds.F.coefficient_vanishing_ideal matrix_quadratic_form_bounds.F.algebraic_closure_Q_in_C η) (X (.inr none) * b) b (Set.range fun i => .inr (some i))
    ((p1 _ _ η).1 (inferInstanceAs (IsAlgClosed algebraic_closure_Q_in_C))) (fun z => n ((prime_bound x₀).symm.trans (pt x₀ b z))) fun B => ⟨|C| * |B|, fun y one_le_y_x y2 h_zero_set_cover => by
      obtain ⟨x, e⟩ := m.exists_shift_adjusting (aeval r) (aeval y) l.op (fun P => (Algebra.adjoin_le (S := symplectic_structure A) (Set.range_subset_iff.2 fx))
        ((Algebra.adjoin_range_eq_range_aeval _ _).ge ⟨P, rfl⟩)) (fun P z => (aeval_map_algebraMap ℂ y P).symm.trans (one_le_y_x _
          (Ideal.subset_span ⟨fun d => by rw [coeff_map]; exact Subtype.property _, h_eta_ne_one _ (index_three.ge z)⟩))) (fun i => X (.inl i))
        (fun i => aeval_X _ _) ⟨c, k, fun i q z => y2 (by
          rw [map_prod]
          exact Finset.prod_eq_zero q (by simp [show y (.inl i) = 0 by simpa using z, Finsupp.mem_support_iff.1 q]))⟩
      replace e : ∀ a, y a = T.ev x (r a) := fun a => by simpa using e (X a)
      rw [map_mul, mul_div_cancel_right₀ _ y2, eval_X, e]
      exact (hC x).trans (mul_le_mul (le_abs_self C) ((pi_norm_le_iff_of_nonneg (abs_nonneg B)).2 fun i =>
        ((congrArg _ (e _)).symm.trans_le (h_zero_set_cover _ ⟨i, rfl⟩)).trans (le_abs_self B)) (norm_nonneg _) (abs_nonneg C))⟩
  let S := {y | ∃ a ∈ Submonoid.closure (Set.range u), ∃ i < Q.natDegree, y = m.monomial_two_var c * (a * f ^ i)}
  have s1 : ∀ i < Q.natDegree, ∀ q : MvPolynomial (Set.range fun i => (.inr (some i) : m.κ ⊕ Option ι)) ℂ,
      ∀ a ∈ Submonoid.closure (Set.range u), (fun x => eval (fun j => T.ev x (r j.1)) q * T.ev x (m.monomial_two_var c * (a * f ^ i))) ∈
        Submodule.span ℂ ((fun f x => T.ev x f) '' S) := fun i l q => by
    induction q using MvPolynomial.induction_on with
    | C d =>
      intro a t
      simp only [eval_C]; exact Submodule.smul_mem _ d (Submodule.subset_span (Set.mem_image_of_mem _ ⟨a, t, i, l, rfl⟩))
    | add a b v w => exact fun a t => by simp only [map_add, add_mul]; exact add_mem (v a t) (w a t)
    | mul_X q e v =>
      obtain ⟨_, e, rfl⟩ := e
      intro a t
      convert v _ (mul_mem t (Submonoid.subset_closure ⟨e, rfl⟩)) using 2 with x
      simp [r]; ring
  have s2 : m.monomial_two_var c * f ^ Q.natDegree ∈ Submodule.span algebraic_closure_Q_in_C S := evaluation_span_membership_power_series_valuation_galois (by
    convert neg_mem (sum_mem fun i t => s1 i (Finset.mem_range.1 t) (Q.coeff i) 1 (one_mem _)) using 2 with x
    by_cases z : T.ev x (m.monomial_two_var c) = 0
    · simp [z]
    have := pm_identity _ (pt x) (prime_bound x ▸ z)
    rw [map_mul, mul_div_cancel_right₀ _ (prime_bound x ▸ z), eval_X, Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, q_bracket_bound.coeff_natDegree,
      map_one, one_mul, add_eq_zero_iff_eq_neg'] at this
    rw [map_mul, map_pow, show T.ev x f ^ _ = _ from this]
    simp [Finset.mul_sum, mul_left_comm, r])
  have cancellation_mod_three : ∀ y ∈ Submodule.span algebraic_closure_Q_in_C S, ∃ y', y = m.monomial_two_var c * y' ∧ holds_for_all_large_primes_def fun _ V => ∀ x, (∀ i, T.ev x (u i) ∈ V) → 1 < V.valuation (T.ev x f) →
      V.valuation (T.ev x y') < V.valuation (T.ev x f) ^ Q.natDegree := fun y t => by
    induction t using Submodule.span_induction with
    | mem y t =>
      obtain ⟨a, t, i, l, rfl⟩ := t
      refine ⟨_, rfl, universal_implies_predicate fun _ V x v w => ?_⟩
      rw [map_mul, map_mul, map_pow, map_pow]
      exact (mul_le_of_le_one_left' ((V.valuation_le_one_iff _).2 ((Submonoid.closure_le (S := V.toSubring.toSubmonoid.comap (T.ev x))).2
        (Set.range_subset_iff.2 v) t))).trans_lt (pow_lt_pow_right₀ w l)
    | zero => exact ⟨0, by simp, universal_implies_predicate fun _ V x _ w => by simpa using pow_pos (zero_lt_one.trans w) _⟩
    | add _ _ _ _ v w =>
      obtain ⟨a, rfl, v⟩ := v
      obtain ⟨b, rfl, w⟩ := w
      exact ⟨a + b, by ring, predicate_implication_power_series_valuation_galois (predicate_conjunction_power_series_valuation_galois v w) fun _ V _ _ k x s t => by
        rw [map_add]; exact Valuation.map_add_lt _ (k.1 x s t) (k.2 x s t)⟩
    | smul d _ _ v =>
      obtain ⟨a, rfl, v⟩ := v
      exact ⟨d • a, (mul_smul_comm _ _ _).symm, predicate_implication_power_series_valuation_galois (predicate_conjunction_power_series_valuation_galois v (ab_membership_in_valuations (mem_algebraicClosure_iff.1 d.2))) fun _ V _ _ k x s t => by
        rw [map_smul, Algebra.smul_def, map_mul]
        exact (mul_le_of_le_one_left' ((V.valuation_le_one_iff _).2 k.2)).trans_lt (k.1 x s t)⟩
  obtain ⟨y, e, existence_bound_nat_param⟩ := cancellation_mod_three _ s2
  obtain rfl := mul_left_cancel₀ (fun z => n (by simp [z])) e
  refine predicate_implication_power_series_valuation_galois existence_bound_nat_param fun _ V _ _ h x => ?_
  obtain ⟨i, -, max_bound_bounded_arithmetic_instances_3_2⟩ := Finset.exists_max_image Finset.univ (fun i => V.valuation (T.ev x (u i))) Finset.univ_nonempty
  refine ⟨i, ?_⟩
  by_cases z : T.ev x (u i) = 0
  · have : (fun i => T.ev x (u i)) = 0 := funext fun a => by simpa [z] using max_bound_bounded_arithmetic_instances_3_2 a (Finset.mem_univ a)
    simp [show T.ev x f = 0 by simpa [this] using hC x]
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq (T.ev x (u i))⁻¹ ring_int_embedding
  have t0 : t ≠ 0 := fun e => inv_ne_zero z (by rw [← ht, e, zero_pow ring_int_embedding.ne'])
  have sc : ∀ a, T.cyclic_vector_property_cartan_subalgebra_spectral j a → (V.valuation (T.ev (Units.mk0 t t0 • x) a) ≤ 1 ↔ V.valuation (T.ev x a) ≤ V.valuation (T.ev x (u i))) :=
    fun a d => by
      rw [show T.ev _ a = _ from d _ x, Units.val_mk0, ht, map_mul, map_inv₀, inv_mul_le_one₀ (by simpa [zero_lt_iff] using z)]
  exact (sc f f1).1 (not_lt.1 fun w => (h _ (fun a => (V.valuation_le_one_iff _).1 ((sc _ (u1 a)).2 (max_bound_bounded_arithmetic_instances_3_2 a (Finset.mem_univ a)))) w).ne
    (by rw [map_pow, map_pow]))

end almost_complex_lattice_automorphic.measurable_bounded_measurable_bounded_integrability
