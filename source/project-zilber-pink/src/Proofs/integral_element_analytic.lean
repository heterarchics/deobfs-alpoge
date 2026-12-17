import Proofs.analytic_deriv_evaluation_bound

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.Z.geometric_nullstellensatz_condition
open Matrix MvPolynomial Function Filter Topology
open matrix_quadratic_form_bounds.F (algebraic_closure_Q_in_C coefficient_vanishing_ideal)
variable {K : Type} [Field K] [CharZero K] {s : ℕ} {δ : Fin s → Derivation ℚ K K} {L L₀ : Set K} {w : Fin s → K} {n : ℕ}

lemma inst_mem_setOf {q : K} (h : AlgebraicIndependent ℚ w) (d : ¬ AlgebraicIndependent ℚ fun o : Option (Fin s) => o.elim q w) :
    ∃ Q : MvPolynomial (Option (Fin s)) ℚ, aeval (fun o : Option _ => o.elim q w) Q = 0 ∧
      aeval (fun o : Option _ => o.elim q w) (pderiv none Q) ≠ 0 := by
  have e : ∀ i : (Finset.univ.erase none : Finset (Option (Fin s))), ∃ a, i.1 = some a := fun i =>
    Option.ne_none_iff_exists'.1 (Finset.ne_of_mem_erase i.2)
  choose g hg using e
  obtain ⟨G, -, b⟩ := theta_series_lie_algebra.K.algebraic_dependence_witness_polynomial (k := ℚ) (x := fun o : Option (Fin s) => o.elim q w) (I := Finset.univ.erase none) (j := none)
    (by convert h.comp g fun a b c => Subtype.ext (by rw [hg, hg, c]) using 2 with i; rw [hg]; rfl) (by simp)
    fun c => d (c.comp (fun o => ⟨o, by simp⟩) fun a b c => congrArg Subtype.val c)
  exact ⟨G, b⟩
lemma integral_element_mon_poly {σ : Type} {a : σ → K} {z : K} (h : IsIntegral (Algebra.adjoin ℚ (Set.range a)) z) :
    ∃ Q : Polynomial (MvPolynomial σ ℚ), Q.Monic ∧ Q.eval₂ (aeval a : _ →ₐ[ℚ] K) z = 0 := by
  rw [Algebra.adjoin_range_eq_range_aeval] at h
  obtain ⟨P, m, e⟩ := h
  obtain ⟨Q, rfl, -, m'⟩ := Polynomial.lifts_and_natDegree_eq_and_monic (f := ((aeval a).rangeRestrict : _ →ₐ[ℚ] _).toRingHom)
    (Polynomial.map_surjective _ (aeval a).rangeRestrict_surjective P) m
  rw [Polynomial.eval₂_map] at e
  exact ⟨Q, m', e⟩
variable (δ L₀ n) in
structure base_change_data (R : Set K) (x x₁ : Fin s → K) : Prop where
  sg : ∀ q ∈ AuxiliaryDataStructure δ L₀ n, q ∉ R → q⁻¹ ∈ R
  m : ∀ a, x a ∈ AuxiliaryDataStructure δ L₀ n ∧ x₁ a ∈ L₀ ∧ x₁ a ∈ R
  max_bound_bounded_arithmetic_instances_3_2 : ∀ x' : Fin s → K, (∀ a, x' a ∈ AuxiliaryDataStructure δ L₀ n ∧ x' a ∈ R) → det_delta_matrix δ x' / det_delta_matrix δ x ∈ R
lemma exists_shift_adjusting (j : K →+* ℂ) {y : L → ℂ} (h : y ∈ local_index_type fun a : L => j a) : triplet_structure y := fun P e =>
  zariski_closure_rational_polynomial_vanishing h P ((theta_series_lie_algebra.height_bounds_and_theta_series_approximation.aeval_eigenvalue_map j.toRatAlgHom _ P).trans (by rw [e, map_zero]))
lemma evaluation_agrees_with_ring_hom_on_invariant_subring (j : K →+* ℂ) {a : K} (m : a ∈ PerfectoidData L) : ev (fun a : L => j a) a = j a :=
  (theta_series_lie_algebra.height_bounds_and_theta_series_approximation.aeval_eigenvalue_map j.toRatAlgHom _ _).trans (congrArg j (to_mvpolynomial_eval m))
lemma eval_map_eq_ev (y : L → ℂ) (a : K) : eval y (MvPolynomial.map (algebraMap ℚ ℂ) (to_mvpolynomial L a)) = ev y a := eval_map _ _ _

variable [Fintype L] {κ ι : Type} [Fintype κ] [Fintype ι] (j : K →+* ℂ) (π : κ → L) {I : Fin s → κ} {J : ι → κ}
lemma auxiliary_analytic_bound (sec : def_covering_existence) (S : good_tuple_structure_polynomial_representation_and_determinant_solvers δ L₀ fun a => π (I a)) {m i e k : ℕ} (hL : AuxiliaryDataStructure δ L₀ (k * i + 1) ⊆ L) (p0 : ∀ c, (π c).1 ∈ L₀)
    (bas : analytic_set_structure (fun a : L => j a) (π ∘ I)) {h : MvPolynomial κ ℂ} {Ξ : (algebraic_element s → κ → ℂ) → algebraic_element s → ℂ} {C : ℝ} {η : κ → ℂ}
    (hη : η = (fun a : L => j a) ∘ π) (h0 : eval η h ≠ 0)
    (H : ∀ β w, poly_degree_bound_structure η I β w → eval (β w) h ≠ 0 → (∀ β', β =ᶠ[𝓝 w] β' → Ξ β' w = Ξ β w) ∧ AnalyticAt ℂ (Ξ β) w ∧
      ∀ A (x : ℝ), AnalyticAt ℂ A w → 1 ≤ x → (∀ j, ‖β w j‖ ≤ 1 → iterated_derivative_norm_bound A i (fun w => β w j) w x) →
        ∀ c, ‖(of (A w)).det ^ m * Ξ β w * β w (J c)‖ ≤ C * x ^ e)
    (H0 : ∀ β, poly_degree_bound_structure η I β (η ∘ I) → β (η ∘ I) = η → Ξ β (η ∘ I) ≠ 0) :
    ∃ (g : MvPolynomial L ℂ) (f : (L → ℂ) → ℂ), eval (fun a : L => j a) g ≠ 0 ∧
      (∀ b ∉ coefficient_vanishing_ideal algebraic_closure_Q_in_C fun a : L => j a, ∃ y ∈ local_index_type fun a : L => j a, eval y b ≠ 0 ∧ f y ≠ 0) ∧
      ∀ y ∈ local_index_type fun a : L => j a, eval y g ≠ 0 → (∃ F, AnalyticAt ℂ F y ∧ ∀ᶠ y' in 𝓝 y, y' ∈ local_index_type (fun a : L => j a) → f y' = F y') ∧
        ∃ x, Top δ L₀ (abs_ev y) (k * i) x ∧ ∀ c (x₁ : Fin s → K) (B : ℝ), 1 ≤ B → (∀ a, x₁ a ∈ L₀ ∧ abs_ev y (x₁ a) ≤ B) →
          ‖f y‖ * abs_ev y (π (J c)) ^ k * abs_ev y (det_delta_matrix δ x₁) ^ (3 ^ i * e) ≤
            |C| ^ k * B ^ (2 * s * (3 ^ i * e)) * abs_ev y (det_delta_matrix δ x) ^ (m * k + 3 ^ i * e) := by
  subst hη
  obtain ⟨g, g_at_base, hg⟩ := sec s L _ _ bas
  choose! β bound_iterated k_leq_R_bound card_le_two_pow_T using hg
  have index_three : ∀ y ∈ local_index_type fun a : L => j a, eval y g ≠ 0 → β y (y ∘ π ∘ I) = y := fun y a b => ((k_leq_R_bound y a b).self_of_nhds a).symm
  have sp : ∀ q : L, ∃ Q : MvPolynomial (Option (Fin s)) ℚ, aeval (fun o : Option _ => o.elim q.1 fun a => (π (I a)).1) Q = 0 ∧
      aeval (fun o : Option _ => o.elim q.1 fun a => (π (I a)).1) (pderiv none Q) ≠ 0 := fun q =>
    inst_mem_setOf (bas.1.of_comp j.toRatAlgHom) fun c => (AlgebraicIndependent.option_iff.1 (by
      convert c.map' (f := j.toRatAlgHom) j.injective using 2 with o; cases o <;> rfl)).2 (bas.2 q)
  choose Q q_bracket_bound pm_identity using sp
  have ev_negation_identity := fun q : L => aeval_mem_integral_closure_polynomial_representation_and_determinant_solvers (L := L) (u := fun o : Option _ => o.elim q.1 fun a => (π (I a)).1)
    (Option.rec (mem_integral_closure q.2) fun a => mem_integral_closure (π (I a)).2) (pderiv none (Q q))
  have nat_seq_to_real_seq : ∀ y : L → ℂ, AnalyticAt ℂ (fun y : L → ℂ => y ∘ π ∘ I) y := fun y =>
    analyticAt_pi_iff.2 fun a => analyticAt_pi_iff.1 analyticAt_id _
  have ce : ∀ (P : MvPolynomial L ℂ) y, eval y P ≠ 0 → ∀ᶠ y' in 𝓝 y, eval y' P ≠ 0 := fun P y =>
    (continuous_eval P).continuousAt.eventually_ne
  have loc : ∀ y ∈ local_index_type fun a : L => j a, eval y g ≠ 0 → eval y (rename π h) ≠ 0 → ∀ᶠ y' in 𝓝 y, y' ∈ local_index_type (fun a : L => j a) →
      Ξ (fun z => β y' z ∘ π) (y' ∘ π ∘ I) = Ξ (fun z => β y z ∘ π) (y' ∘ π ∘ I) := fun y a b c => by
    filter_upwards [ce _ y b, ce _ y c, k_leq_R_bound y a b, (nat_seq_to_real_seq y).continuousAt.eventually (bound_iterated y a b).ev] with y' b' c' d1 d2 a'
    rw [eval_rename] at c'
    exact (H _ _ (d2.comp π) (by rwa [← d1 a'])).1 _ ((d2.is_lift_unique (by rw [← d1 a']; exact k_leq_R_bound y' a' b')).fun_comp (· ∘ π))
  refine ⟨g * rename π h * ∏ q, MvPolynomial.map (algebraMap ℚ ℂ) (to_mvpolynomial L (aeval (fun o : Option _ => o.elim q.1 fun a => (π (I a)).1)
    (pderiv none (Q q)))), fun y => Ξ (fun z => β y z ∘ π) (y ∘ π ∘ I) ^ k, ?_, fun b hb => ?_, fun y hy g1 => ?_⟩
  · simp only [map_mul, map_prod, eval_map_eq_ev, eval_rename, evaluation_agrees_with_ring_hom_on_invariant_subring j (ev_negation_identity _)]
    exact mul_ne_zero (mul_ne_zero g_at_base h0) (Finset.prod_ne_zero_iff.2 fun q _ => (map_ne_zero j).2 (pm_identity q))
  · have s1 := bound_iterated _ eta_in_zariski_closure g_at_base
    have e0 := index_three _ eta_in_zariski_closure g_at_base
    have t := s1.1.continuousAt.tendsto
    rw [e0] at t
    obtain ⟨z, integer_matrix_one, total_scale, power_p_minus_one_in_closure, four_vector_interleave⟩ := ((not_eventually.1 fun c => hb (card_le_two_pow_T _ eta_in_zariski_closure g_at_base b c)).and_eventually (s1.2.and
      ((t.eventually (loc _ eta_in_zariski_closure g_at_base (by rwa [eval_rename]))).and ((H _ _ (s1.comp π) (by rwa [e0])).2.1.continuousAt.eventually_ne
        (H0 _ (s1.comp π) (congrArg (· ∘ π) e0)))))).exists
    refine ⟨_, total_scale.1, integer_matrix_one, pow_ne_zero _ ?_⟩
    rwa [power_p_minus_one_in_closure total_scale.1, total_scale.2]
  simp only [map_mul, map_prod, eval_map_eq_ev, mul_ne_zero_iff, Finset.prod_ne_zero_iff] at g1
  obtain ⟨⟨g1, g2⟩, eta2_over_eta3_cubed⟩ := g1
  have s1 := bound_iterated y hy g1
  have e0 := index_three y hy g1
  obtain ⟨-, analytic, extract_witness_from_existential_bounded_field_degree_framework⟩ := H _ _ (s1.comp π) (by rwa [e0, ← eval_rename])
  refine ⟨⟨fun y' => Ξ (fun z => β y z ∘ π) (y' ∘ π ∘ I) ^ k, (analytic.comp_of_eq (nat_seq_to_real_seq y) rfl).pow k,
    (loc y hy g1 g2).mono fun y' a b => congrArg (· ^ k) (a b)⟩, ?_⟩
  have G : hypothesis_structure_nonzero_weights δ L₀ (β y) (y ∘ π ∘ I) (k * i) := by
    have analytic_zeta_polynomial_dependence_result : ∀ a, ev y a ≠ 0 → ∀ᶠ z in 𝓝 (y ∘ π ∘ I), ev (β y z) a ≠ 0 := fun a n =>
      (analytic_at_ev s1.1 a).continuousAt.eventually_ne (show ev (β y (y ∘ π ∘ I)) a ≠ 0 by rw [e0]; exact n)
    filter_upwards [s1.ev, eventually_all.2 fun q => analytic_zeta_polynomial_dependence_result _ (eta2_over_eta3_cubed q (Finset.mem_univ q))] with z a b
    exact ⟨a.1, exists_shift_adjusting j a.2.self_of_nhds.1, fun q hq => S.shift_deriv hL a.1 (a.2.mono fun z c => ⟨exists_shift_adjusting j c.1, fun a =>
      ((exists_shift_adjusting j c.1).val (π (I a))).trans (congrFun c.2 a)⟩) hq (q_bracket_bound ⟨q, hL (.inl hq)⟩) (b ⟨q, hL (.inl hq)⟩)⟩
  have V := (exists_shift_adjusting j hy).smul_linear_map (NormedField.toAbsoluteValue ℂ)
  obtain ⟨x, t⟩ := S.top V fun a c => mem_integral_closure (hL c)
  obtain ⟨x₀, t₀⟩ := S.top V (n := 0) fun a c => mem_integral_closure (hL (mono (by omega) c))
  refine ⟨x, t, fun c x₁ B germ_valuation_axioms hB => ?_⟩
  have b := S.bound hL G (T := ‖Ξ (fun z => β y z ∘ π) (y ∘ π ∘ I)‖ * abs_ev y (π (J c))) (m := m) (i := i) (e := e)
    (mul_nonneg (norm_nonneg _) (V.nn _)) (abs_nonneg C) (fun A x a x1 symplectic_block_from_XZ => by
      have := extract_witness_from_existential_bounded_field_degree_framework A x a x1 (fun c c1 => (symplectic_block_from_XZ _ (p0 c) ((congrArg norm (G.self_of_nhds.2.1.val (π c))).trans_le c1)).congr
        (G.mono fun z d => d.2.1.val _)) c
      rw [norm_mul, norm_mul, norm_pow, mul_assoc, e0, Function.comp_apply, ← (exists_shift_adjusting j hy).val] at this
      exact this.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))) (x₀ := x₀) (x' := x) (by rw [e0]; exact t₀)
    (by rw [e0]; exact t) k le_rfl x (by rw [e0]; exact t)
  rw [e0] at b
  have d := pow_le_pow_left₀ (V.nn _) ((t₀.2 x₁ fun a => (hB a).1).trans (mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀
    (g := fun _ => B ^ 2) (fun a _ => by positivity) fun a _ => pow_le_pow_left₀ (by positivity) (max_le germ_valuation_axioms (hB a).2) 2) (V.nn _))) (3 ^ i * e)
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow, ← pow_mul, ← pow_mul, ← mul_assoc] at d
  rw [norm_pow, ← mul_pow]
  refine (mul_le_mul_of_nonneg_left d (pow_nonneg (mul_nonneg (norm_nonneg _) (V.nn _)) k)).trans ?_
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_right b (by positivity)).trans_eq (by ring)

lemma valuation_implies (p1 : matrix_quadratic_form_bounds.F.poly_q) (submonoid_element_is_nonsingular : rational_function_representation_zariski_closure_and_analytic_foundations) (ib : integral_dependence_bounded_ratio) (combine_tori : subfield_integral_element) (S : good_tuple_structure_polynomial_representation_and_determinant_solvers δ L₀ w) (hL : AuxiliaryDataStructure δ L₀ (n + 1) ⊆ L) (u : ι → L) {c₀ : ι}
    (u0 : (u c₀).1 = 1) {g : MvPolynomial L ℂ} {f : (L → ℂ) → ℂ} {C : ℝ} {k e e' a : ℕ} (C0 : 0 ≤ C) (g_at_base : eval (fun a : L => j a) g ≠ 0)
    (nz : ∀ b ∉ coefficient_vanishing_ideal algebraic_closure_Q_in_C fun a : L => j a, ∃ y ∈ local_index_type fun a : L => j a, eval y b ≠ 0 ∧ f y ≠ 0)
    (H : ∀ y ∈ local_index_type fun a : L => j a, eval y g ≠ 0 → (∃ F, AnalyticAt ℂ F y ∧ ∀ᶠ y' in 𝓝 y, y' ∈ local_index_type (fun a : L => j a) → f y' = F y') ∧
      ∃ x, Top δ L₀ (abs_ev y) n x ∧ ∀ c (x₁ : Fin s → K) (B : ℝ), 1 ≤ B → (∀ a, x₁ a ∈ L₀ ∧ abs_ev y (x₁ a) ≤ B) →
        ‖f y‖ * abs_ev y (u c) ^ k * abs_ev y (det_delta_matrix δ x₁) ^ e ≤ C * B ^ e' * abs_ev y (det_delta_matrix δ x) ^ a) :
    ∃ (z : K) (r : ℕ), z ≠ 0 ∧ 0 < r ∧ ∀ (R : Set L) (x x₁ : Fin s → L) c, base_change_data δ L₀ n (Subtype.val '' R) (x ·) (x₁ ·) →
      ∃ Q : Polynomial (MvPolynomial R ℚ), Q.Monic ∧ Q.eval₂ (aeval fun r : R => r.1.1 : _ →ₐ[ℚ] K)
        (z * (u c ^ k * det_delta_matrix δ (x₁ ·) ^ e * (det_delta_matrix δ (x ·))⁻¹ ^ a) ^ r) = 0 := by
  classical
  have pr := (p1 L algebraic_closure_Q_in_C fun a => j a).1 (IsAlgClosure.isAlgClosed ℚ (K := algebraicClosure ℚ ℂ))
  have r1 : ∀ q ∈ AuxiliaryDataStructure δ L₀ (n + 1), q ∈ PerfectoidData L := fun q c => mem_integral_closure (hL c)
  have le : ∀ y ∈ local_index_type fun a : L => j a, ∀ q ∈ L, abs_ev y q ≤ 1 + ‖y‖ := fun y hy q hq =>
    (congrArg norm ((exists_shift_adjusting j hy).val ⟨q, hq⟩)).trans_le ((norm_le_pi_norm y _).trans (le_add_of_nonneg_left zero_le_one))
  obtain ⟨A, b, index_three, hb⟩ := submonoid_element_is_nonsingular L _ g f (e' + a) C pr (nonvanishing_excludes_ideal_membership eta_in_zariski_closure g_at_base) fun y hy g1 => ⟨by
    obtain ⟨x, t, extract_witness_from_existential_bounded_field_degree_framework⟩ := (H y hy g1).2
    have V := (exists_shift_adjusting j hy).smul_linear_map (NormedField.toAbsoluteValue ℂ)
    have := extract_witness_from_existential_bounded_field_degree_framework c₀ w _ (le_add_of_nonneg_right (norm_nonneg y)) fun a => ⟨S.mem a, le y hy _ (hL (S.mem' _ a))⟩
    rw [u0, S.one_2, show abs_ev y 1 = 1 from V.one, one_pow, one_pow, mul_one, mul_one] at this
    rw [pow_add, ← mul_assoc]
    exact this.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (V.nn _) (le y hy _ (hL (S.D_in fun a => (t.1 a).1))) a)
      (by positivity)), (H y hy g1).1⟩
  let τ := {t : Set L × (Fin s → L) × (Fin s → L) × ι // base_change_data δ L₀ n (Subtype.val '' t.1) (t.2.1 ·) (t.2.2.1 ·)}
  let G : τ → K := fun t => u t.1.2.2.2 ^ k * det_delta_matrix δ (t.1.2.2.1 ·) ^ e * (det_delta_matrix δ (t.1.2.1 ·))⁻¹ ^ a
  have m1 := fun t : τ => r1 _ (S.D_in fun a => mono n.zero_le (t.2.m a).2.1)
  have double_poly_map := fun t : τ => S.D_in fun a => (t.2.m a).1
  have ad_J_is_idempotent_cubed := fun t : τ => r1 _ (S.inv' _ _ (double_poly_map t))
  have galois_division_valuation := fun t : τ => mul_mem (pow_mem (mem_integral_closure (u t.1.2.2.2).2) k) (pow_mem (m1 t) e)
  obtain ⟨z, integer_matrix_one, z0, r, height_zero_real, hz⟩ := combine_tori L τ (fun a => j a) A b (fun t => to_mvpolynomial L (G t)) (fun t => t.1.1) (by
    obtain ⟨y, hy, bound_iterated, f1⟩ := nz b index_three
    exact nonvanishing_excludes_ideal_membership hy fun c => f1 (by rw [(hb y hy bound_iterated).2, c, zero_div])) index_three fun t => by
      obtain ⟨Q, q_bracket_bound, pm_identity⟩ := ib L _ (A * MvPolynomial.map (algebraMap ℚ ℂ) (to_mvpolynomial L (G t))) b t.1.1 pr index_three fun B =>
        ⟨C * max 1 B ^ e' * max 1 B ^ a, fun y hy bound_iterated hB => by
          obtain ⟨x, commutator_defect_with_ab, extract_witness_from_existential_bounded_field_degree_framework⟩ := (H y hy (hb y hy bound_iterated).1).2
          have V := (exists_shift_adjusting j hy).smul_linear_map (NormedField.toAbsoluteValue ℂ)
          have hB' : ∀ q ∈ Subtype.val '' t.1.1, abs_ev y q ≤ max 1 B := by
            rintro _ ⟨q, hq, rfl⟩
            exact (congrArg norm ((exists_shift_adjusting j hy).val q)).trans_le ((hB q hq).trans (le_max_right _ _))
          obtain ⟨f1, f2⟩ := S.inversion_preserves_lattice_and_valuation_formula V r1 (fun a => x a ∉ Subtype.val '' t.1.1) fun a => (commutator_defect_with_ab.1 a).1
          have l_fixes_vector_c := hB' _ (t.2.max_bound_bounded_arithmetic_instances_3_2 _ fun a => ⟨f1 a, by split_ifs with c; exacts [c, t.2.sg _ (commutator_defect_with_ab.1 a).1 c]⟩)
          rw [div_eq_mul_inv, show abs_ev y _ = _ from V.mul _ (r1 _ (S.D_in f1)) _ (ad_J_is_idempotent_cubed t)] at l_fixes_vector_c
          have bracket_mul_vec_commute_phi := (mul_le_mul_of_nonneg_right (f2.trans_le (mul_le_of_le_one_left (V.nn _) (Finset.prod_le_one₀
            (fun a _ => by split_ifs <;> positivity) fun a _ => by
              split_ifs; exacts [le_rfl, pow_le_one₀ (V.nn _) (commutator_defect_with_ab.1 a).2]))) (V.nn _)).trans l_fixes_vector_c
          rw [map_mul, eval_map_eq_ev, mul_div_right_comm, ← (hb y hy bound_iterated).2, norm_mul, show ‖ev y (G t)‖ = _ from
            V.mul _ (galois_division_valuation t) _ (pow_mem (ad_J_is_idempotent_cubed t) a), V.mul _ (pow_mem (mem_integral_closure (u _).2) k) _ (pow_mem (m1 t) e), V.pow (mem_integral_closure (u _).2),
            V.pow (m1 t), V.pow (ad_J_is_idempotent_cubed t), ← mul_assoc, ← mul_assoc]
          refine (mul_le_mul_of_nonneg_right (extract_witness_from_existential_bounded_field_degree_framework _ _ _ (le_max_left 1 B) fun a => ⟨(t.2.m a).2.1, hB' _ (t.2.m a).2.2⟩)
            (pow_nonneg (V.nn _) a)).trans ?_
          rw [mul_assoc, ← mul_pow]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg (V.nn _) (V.nn _)) bracket_mul_vec_commute_phi a) (by positivity)⟩
      exact ⟨Q, q_bracket_bound, fun y hy bound_iterated => by have := pm_identity y hy bound_iterated; rwa [map_mul, eval_map_eq_ev] at this⟩
  obtain ⟨z, rfl⟩ : z ∈ j.fieldRange := (Subfield.closure_le.2 (by rintro _ ⟨a, rfl⟩; exact ⟨_, rfl⟩)) integer_matrix_one
  refine ⟨z, r, fun c => z0 (by rw [c, map_zero]), height_zero_real, fun R x x₁ c o => ?_⟩
  have := hz ⟨(R, x, x₁, c), o⟩
  rw [Set.image_eq_range] at this
  obtain ⟨Q, q_bracket_bound, pm_identity⟩ := integral_element_mon_poly this
  refine ⟨Q, q_bracket_bound, j.injective ?_⟩
  rw [Polynomial.hom_eval₂, map_zero, map_mul, map_pow, ← pm_identity]
  congr 1
  exacts [RingHom.ext fun P => (theta_series_lie_algebra.height_bounds_and_theta_series_approximation.aeval_eigenvalue_map j.toRatAlgHom _ P).symm,
    congrArg (j z * · ^ r) (evaluation_agrees_with_ring_hom_on_invariant_subring j (mul_mem (galois_division_valuation ⟨(R, x, x₁, c), o⟩) (pow_mem (ad_J_is_idempotent_cubed ⟨(R, x, x₁, c), o⟩) a))).symm]

end almost_complex_lattice_automorphic.Z.geometric_nullstellensatz_condition
