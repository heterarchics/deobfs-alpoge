import Proofs.delta_composition_transfer

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.evaluation_subspace.P
open Matrix Finset Complex Filter Topology almost_complex_lattice_automorphic.L
open galois_descent_framework (matrix_inverse_data)
open matrix_degree_bounded (le_pow_base_bound CoefficientData)
open arithmetic_galois_representation_data (algebraic_closure_Q_in_C structure_equiv_lift arithmetic_data_structure_arithmetic_galois_representation_data)
variable {D : data_bundle_almost_complex_lattice_automorphic} {K : matrix_inverse_data D} {μ : main_structure_frame_derivation_lift K} {n N : ℕ} {c : derivation_basis_structure μ n} {T : structure_equiv_lift} {o : arithmetic_data_structure_arithmetic_galois_representation_data T D} {m : T.main_structure_graded_algebra_evaluation_complex} {ψ : T.F →+* μ.M} {x : T.X}

theorem proj_mem_domain (o : arithmetic_data_structure_arithmetic_galois_representation_data T D) (x : T.X) : o.pr x ∈ D.X := o.im.1.le ⟨x, rfl⟩
theorem nonvanishing_ev_implies_condition (a : extended_chart_data m n) (h : T.ev x a.u ≠ 0) : a.monotone_predicate_le x :=
  let ⟨_, _, _, e, _⟩ := a.hu.2
  left_ne_zero_of_mul (left_ne_zero_of_mul (by rwa [e, map_mul, map_mul] at h))
theorem u_in_specialization_set (a : extended_chart_data m n) : a.u ∈ T.span_implies m.Γ := by
  obtain ⟨k, -, u, e, s⟩ := a.hu.2
  have z := fun i => Algebra.subset_adjoin (R := algebraic_closure_Q_in_C) (Set.mem_range_self (f := m.z) i)
  have l := s.trans ((Subring.closure_le (t := (Algebra.adjoin algebraic_closure_Q_in_C (Set.range m.z)).toSubring)).2 (by
    rintro _ (⟨q, -, rfl⟩ | ⟨i, rfl⟩); exacts [Subalgebra.algebraMap_mem _ q, z i]))
  exact (m.full _).2 (e ▸ mul_mem (mul_mem (mul_mem (z _) (l (.inr rfl))) (prod_mem fun i _ => pow_mem (z i) _)) (l (.inl rfl)))
theorem eval_transfer_under_projection (span_of_algebra_map_image : frame_ring_homomorphism_structure μ o m ψ) {a : extended_chart_data m n} {ε} (h : a.shift_le_x x ε) (f : a.A) : set_indicator_representation μ (o.pr x) (ψ f) (ε f) :=
  (span_of_algebra_map_image.val _ _ _).1 (val_monotone_subgroup (h.2 f))
theorem continuous_on_section_eval (K : matrix_inverse_data D) (o : arithmetic_data_structure_arithmetic_galois_representation_data T D) {j : ℕ} {u : T.R} (h : T.cyclic_vector_property_cartan_subalgebra_spectral j u) : ContinuousOn (fun y => T.ev (o.sec y) u) D.X := by
  obtain ⟨A, a, f⟩ := T.cocycle_ray_open u
  obtain ⟨M, p, q⟩ := (o.op A).1 a
  exact matrix_entrywise_analytic_complex_structure_analytic_matrices.P.analytic_implies_continuous_galois_analytic_approximation K.tochart_data_structure ((o.theta_specialization M j _ p).2 ⟨1, fun _ => 1, fun _ => u, fun _ => ⟨h, fun g γ r e => f g (q g γ r e)⟩,
    fun y _ => by simp⟩).1.1
theorem differentiable_at_unit_ball (K : matrix_inverse_data D) {w : ℂ → vec_2 D.n ℝ} (h : D.is_good_embedding_p_adic_galois_framework w) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    DifferentiableAt ℂ (fun z => K.cd (w z)) z ∧ ∀ᶠ z' in 𝓝 z, w z' = K.pt (K.cd (w z')) :=
  have o := Metric.isOpen_ball.eventually_mem hz
  ⟨(K.A.mulVecLin.toContinuousLinearMap.differentiableAt.comp z (differentiableAt_pi.2 fun i => (h.1 i).differentiableAt o)
    ).congr_of_eventuallyEq (o.mono fun z p => ((congrArg (K.A *ᵥ ·) (K.bij.2 _ (h.2.1 z p)).2.2.symm).trans (by
      simp only [mulVec_mulVec, K.ad_orthogonality.1, one_mulVec])).symm), o.mono fun z p => (K.bij.2 _ (h.2.1 z p)).2.1.symm⟩
theorem has_deriv_at_composed_evaluation {w : ℂ → vec_2 D.n ℝ} (h : D.is_good_embedding_p_adic_galois_framework w) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) (r : c.structure_morphism (w z)) {a : μ.M}
    (p : a ∈ μ.O (w z)) : HasDerivAt (fun z => μ.val (w z) a)
      (∑ j, deriv (fun z => μ.val (w z) (c.t j)) z * μ.val (w z) (c.δ j a)) z := by
  obtain ⟨d, e⟩ := differentiable_at_unit_ball K h hz
  have k : ∀ a ∈ μ.O (w z), HasDerivAt (fun z => μ.val (w z) a) (μ.val (w z) (μ.ξ (K.B *ᵥ deriv (fun z => K.cd (w z)) z) a)) z :=
    fun a p => by
      obtain ⟨-, -, -, q, -, f⟩ := (μ.hom _ r.1).2.2.2 a p
      have := ((galois_descent_framework.Ab.analyticity_chart_equivalence K.tochart_data_structure r.1).1 q).differentiableAt.hasFDerivAt.comp_hasDerivAt z d.hasDerivAt
      exact (this.congr_of_eventuallyEq (e.mono fun z q => congrArg (μ.val · a) q)).congr_deriv (f _)
  simp only [fun j => (k _ (r.2 j).1).deriv]
  exact (k a p).congr_deriv ((congrArg _ (c.ch _ a)).trans
    (set_indicator_representation.height_sum_le_bounded_arithmetic_instances_3 r.1 (fun j => set_indicator_representation.mul r.1 ⟨eval_maps_into_neighborhood r.1 (r.2 j).1 _, rfl⟩ ⟨(r.2 j).2 a p, rfl⟩) univ).2)

variable (o ψ) in
structure quaternion_structure (a : extended_chart_data m n) (P : subspace_data_structure a.A N n) (c : derivation_basis_structure μ n) (𝓔 : Matrix (Fin N) (Fin D.n) μ.M) : Prop where
  ok : P.base_change_data
  over_preserves_membership : a.compatibility_condition_extension_data_boundedness P
  co : ∀ b, ψ (a.t b) = c.t b ∧ ∀ f, ψ (a.d b f) = c.δ b (ψ f)
  t_is_divisible_by_p : ∀ x, a.monotone_predicate_le x → c.structure_morphism (o.pr x)
  re : Real c P (ψ.comp a.A.subtype) 𝓔

theorem transition_matrix_existence (twisted_coeval_term : zilber_pink_proof) (va : main_axiom_system) (pt : hodge_locus_property) (hk : compatibility_transfer_condition_frame_derivation_lift) (span_of_algebra_map_image : frame_ring_homomorphism_structure μ o m ψ) {a a' : extended_chart_data m n} {P P' c' 𝓔 term_eqemvi} (h : quaternion_structure (N := N) o ψ a P c 𝓔)
    (h' : quaternion_structure (N := N) o ψ a' P' c' term_eqemvi) (g : T.G) (π) (p : rho_structure g π) : ∃ e, P.equivalence_conditions a.A.subtype P' (π.comp a'.A.subtype) a.d e ∧
      ∀ x, T.ev x a.u ≠ 0 → T.ev (g • x) a'.u ≠ 0 → ∃ e₀ : sq_matrix N ℂ, (∀ i j, Val ⊥ x (e i j) (e₀ i j)) ∧
        term_eqemvi.map (μ.val (o.pr (g • x))) * le_pow_base_bound (o.mat g) = e₀ * 𝓔.map (μ.val (o.pr x)) := by
  obtain ⟨π', p1, p2⟩ := span_of_algebra_map_image.pull g π p
  obtain ⟨e, e1, e2⟩ := hk T D o m K μ ψ N n a.tolocal_chart_structure_nonvanishing_interpolation a'.tolocal_chart_structure_nonvanishing_interpolation c c' _ _ P P' 𝓔 term_eqemvi g π π' span_of_algebra_map_image h.ok h'.ok h.over_preserves_membership h'.over_preserves_membership
    (fun b f => ⟨(h.co b).2 f, (h'.co b).2 f⟩) h.re h'.re p p1 p2
  refine ⟨e, e1, fun x u u' => ?_⟩
  have r := h.t_is_divisible_by_p x (nonvanishing_ev_implies_condition a u)
  have r' := h'.t_is_divisible_by_p _ (nonvanishing_ev_implies_condition a' u')
  obtain ⟨ε, t⟩ := (((pt T m n).1 a).2.1 x u).imp fun _ => eval_transfer_under_projection span_of_algebra_map_image
  obtain ⟨ε', t'⟩ := (((pt T m n).1 a').2.1 _ u').imp fun _ => eval_transfer_under_projection span_of_algebra_map_image
  rw [o.eqv] at r' t' ⊢
  have multiplicative_theta_operator_algebra := fun y {B : Subring T.F} {P : subspace_data_structure B N n} {c : derivation_basis_structure μ n} {𝓔} {ε : B →+* ℂ} ok re (r : c.structure_morphism y)
    (v : ∀ f : B, set_indicator_representation μ y (ψ f) (ε f)) =>
    basis_element_in_submonoid (φ := ψ.comp B.subtype) (𝓔 := 𝓔) (P := P) ok re ⟨⟨{r | ∀ k, r k ∈ μ.O y}, fun a b k => add_mem (a k) (b k)⟩,
      fun _ => zero_mem _⟩ (fun a _ b k => mul_mem (v a).1 (b k)) (row_entries_in_ideal r)
  have pl := fun a => (p1 a).2 _ r.1
  choose f hf using fun i => projection_is_surjective va p (a.t i)
  have j : ∀ i j, ψ (π (a'.d j (f i))) = (pull c' (group_element_matrix_unit_determinant g) p1).δ j (c.t i) := fun i j => by
    rw [p2, (h'.co j).2, ← (h.co i).1, ← hf, p2]; exact (conjugate_derivation_eval _ _).symm
  have s := (twisted_coeval_term N n _ _ _ P P' _ _ _ e (of fun i j => π (a'.d j (f i))) h.ok h'.ok e1 (map_injective ψ.injective (by
    beta_reduce
    rw [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _), ← cocycle_product_identity c (pull c' (group_element_matrix_unit_determinant g) p1)]
    exact congrArg₂ _ (Matrix.ext fun b i => ((h.co i).2 _).trans (congrArg _ ((p2 _).trans (congrArg π' (h'.re.co b).1))))
      (Matrix.ext j)))).2 ((μ.O (o.pr x)).toSubring.comap ψ) (by rintro _ ⟨f, rfl⟩; exact (t f).1)
    (by rintro _ ⟨f, rfl⟩; exact (congrArg (· ∈ μ.O _) (p2 f)).mpr ((pl _).1.2 (t' f).1))
    (fun i f q => (congrArg (· ∈ μ.O _) ((h.co i).2 f)).mpr ((r.2 i).2 _ q))
    fun i k => (congrArg (· ∈ μ.O _) (j i k)).mpr (((pull_preserves_evaluation_lift_propagation c' _ p1 r.1 r').2 k).2 _ (r.2 i).1)
  exact ⟨(e.map ψ).map (μ.val (o.pr x)), fun i j => (span_of_algebra_map_image.val _ _ _).2 ⟨(s i j).1, rfl⟩, Matrix.ext fun i k =>
    (matrix_entrywise_approximation.mul r.1 (S := term_eqemvi.map π') (fun i k => have q := (pl _).1.2 (multiplicative_theta_operator_algebra _ h'.ok h'.re r' t' i k); ⟨q, (pl _).2 q⟩)
      (.const r.1 _) i k).2.symm.trans ((congrArg (fun M => μ.val _ (M i k)) e2).trans (matrix_entrywise_approximation.mul r.1 (S := e.map ψ)
        (fun i j => ⟨(s i j).1, rfl⟩) (fun i k => ⟨multiplicative_theta_operator_algebra _ h.ok h.re r t i k, rfl⟩) i k).2)⟩

theorem commutant_commutation {s : CoefficientData} (determinant_nat_abs : (transpose_relation s.L ℚ).det ≠ 0) {A : Type} [CommRing A] {P : subspace_data_structure A s.N n} {ε : A →+* ℂ} {g : sq_matrix s.N ℂ}
    (gi : lie_subalgebra_carrier_condition P ε g) (al : ∀ a, IsAlgebraic ℚ (ε a)) {z : vec_2 s.N ℂ} {e : sq_matrix s.N ℂ} (ae : ∀ i j, IsAlgebraic ℚ (e i j))
    (Q : Polynomial ℚ) (h : P.ad ε z = Polynomial.aeval e Q) (i : Fin s.N) : IsAlgebraic ℚ (z i) := by
  obtain ⟨l, p_adic_prime_nonzero, l1⟩ := left_inverse_of_evaluation_map
  let e₁ : sq_matrix s.N algebraic_closure_Q_in_C := of fun i j => ⟨e i j, mem_algebraicClosure_iff.2 (ae i j)⟩
  have q : Polynomial.aeval e Q = algebraic_closure_Q_in_C.val.mapMatrix (Polynomial.aeval e₁ Q) := Polynomial.aeval_algHom_apply algebraic_closure_Q_in_C.val.mapMatrix e₁ Q
  have z0 : P.ad ε (l ∘ z) = 0 := Matrix.ext fun p r => Eq.trans (by
    simp only [subspace_data_structure.ad, ad_equivariance, Matrix.sum_apply, Matrix.smul_apply, map_apply, smul_eq_mul, map_sum, mul_comm (z _), l1 _ _ (al _),
      Function.comp_apply, mul_comm (l _)]) ((congrArg (fun M => l (M p r)) (h.trans q)).trans
        ((p_adic_prime_nonzero _).2 (mem_algebraicClosure_iff.1 (Subtype.property _))))
  have := gi.2.1 (l ∘ z)
  rw [z0, mul_zero, eq_comm, gi.1.mul_left_eq_zero, ← ad_zero_simultaneous_diagonalization_lie (L := s.L)] at this
  have k : ∀ (S : Type) [CommRing S], (transpose_relation s.L S).det = ((transpose_relation s.L ℤ).det : ℤ) := fun S _ => (Int.cast_det (transpose_relation s.L ℤ)).symm
  exact (p_adic_prime_nonzero _).1 (congrFun (eq_zero_of_mulVec_eq_zero ((isUnit_iff_isUnit_det _).1 gi.1).ne_zero
    (ad_is_injective (Ne.isUnit (k ℂ ▸ Int.cast_ne_zero.2 (Int.cast_ne_zero.1 (k ℚ ▸ determinant_nat_abs)))) this)) i)

theorem main_conjunction_lift_to_module : main_conjunction_of_hypotheses_frame_derivation_lift := fun c2 el twisted_coeval_term combine_tori fs va fin_n_vector pt spectral_sum_mul_e ln combined_gauge_map sp fr ta hk T D o C m is => by
  classical
  obtain ⟨K⟩ := c2 D
  obtain ⟨μ⟩ := spectral_sum_mul_e D K
  obtain ⟨ψ, span_of_algebra_map_image⟩ := ln T D o C m is K μ
  obtain ⟨s, l, H, ν, 𝒬, E₀, sh, alternating_form⟩ := sp D
  suffices ∀ x, ∃ a : main_hypothesis_bundle_derivation_property_equivalence o m H 𝒬 E₀, T.ev x a.u ≠ 0 ∧ ∃ c 𝓔, quaternion_structure o ψ a.toextended_chart_data a.P c 𝓔 ∧ a.E = fun y => 𝓔.map (μ.val y) by
    choose a a1 c 𝓔 a2 a3 using this
    obtain ⟨r, x, h⟩ := (pt T m s.m).2 (fun x => (a x).u) fun x => ⟨u_in_specialization_set _, a1 x⟩
    exact ⟨s, l, H, ν, 𝒬, E₀, r, fun i => a (x i), sh, span_of_algebra_map_image.cm, fun i j g π p => by
      simpa only [a3] using transition_matrix_existence twisted_coeval_term va pt hk span_of_algebra_map_image (a2 (x i)) (a2 (x j)) g π p, h⟩
  intro x
  obtain ⟨a₀, embed_single_coord⟩ := ((va T).2.2 m s.m).1 (alternating_form.1.trans o.can.2.symm) x
  obtain ⟨c, hc, t_is_divisible_by_p⟩ := span_of_algebra_map_image.co _ a₀
  obtain ⟨L, w_threshold, hL, -⟩ := (va T).1 m.Γ x
  replace hL : ∀ f, f ∈ L ↔ ∃ z, Val m.Γ x f z := fun f => ⟨fun h => ⟨_, (hL _ _).2 ⟨h, rfl⟩⟩, fun ⟨_, h⟩ => ((hL _ _).1 h).1⟩
  obtain ⟨P₀, 𝓔, h_val_ext_2, hs, h_norm_bound_39⟩ := combined_gauge_map T D o m K μ ψ _ a₀ c x L span_of_algebra_map_image hc t_is_divisible_by_p embed_single_coord hL s E₀ alternating_form
  obtain ⟨τ, h_ineq_6⟩ := ta D s l H ν 𝒬 E₀ sh alternating_form T o m K μ ψ a₀ c x L P₀ 𝓔 span_of_algebra_map_image t_is_divisible_by_p embed_single_coord hL h_val_ext_2 h_norm_bound_39
  obtain ⟨S, hS⟩ := combine_tori _ _ L { P₀ with τ := τ } 𝒬 ⟨h_val_ext_2.1, h_val_ext_2.2, h_val_ext_2.3, h_val_ext_2.4, h_val_ext_2.5, h_val_ext_2.6, h_val_ext_2.7⟩
  obtain ⟨a, rfl, exp_to_GL, truncated_a_prime⟩ := fin_n_vector T m _ a₀ x (S.image Subtype.val) embed_single_coord fun f p => by
    obtain ⟨f, -, rfl⟩ := mem_image.1 p; exact (hL _).1 f.2
  obtain ⟨amf_construction, ex, al⟩ := (pt T m s.m).1 a
  have le : a.A ≤ L := fun f p => (hL f).2 ⟨_, (ex x exp_to_GL).choose_spec.2 ⟨f, p⟩⟩
  obtain ⟨P, ok, up⟩ := hS a.A (Subring.inclusion le) (Subring.inclusion_injective le)
    (fun f p => ⟨⟨f, truncated_a_prime _ (mem_image_of_mem _ p)⟩, rfl⟩) fun i f => ⟨⟨_, a.st i _ f.2⟩, Subtype.ext ((hs i).2 (Subring.inclusion le f)).symm⟩
  have dt : quaternion_structure o ψ a P c 𝓔 := ⟨ok, fun b => ⟨(congrArg Subtype.val (up.2.2.2.2 b).1).symm.trans (hs b).1,
    fun f => (congrArg Subtype.val ((up.2.2.2.2 b).2.2 f)).symm.trans ((hs b).2 _)⟩, hc, t_is_divisible_by_p,
    (real_composition_transfer (φ := ψ.comp L.subtype) up ⟨h_norm_bound_39.1, h_norm_bound_39.2⟩ :)⟩
  have eval_zero_iff : eigenvalue_scaling_condition_p_adic_valuation_galois_2 P.τ (ψ.comp a.A.subtype) 𝓔 𝒬 E₀ := fun Q q => by
    rw [← h_ineq_6 Q q, show τ Q = _ from up.2.2.2.1 Q q, ← eval_matrix_map_simplify (ψ.comp L.subtype), MvPolynomial.map_map, eval_matrix_map_simplify]; rfl
  have f := fun x ε (h : a.shift_le_x x ε) => fr D s l H ν 𝒬 E₀ sh alternating_form K μ c a.A P _ 𝓔 _ ε ok dt.re (t_is_divisible_by_p x (nonvanishing_ev_implies_condition a h.1)) (eval_transfer_under_projection span_of_algebra_map_image h)
  have iso : ∀ x ε, a.shift_le_x x ε → ∃ g, matroid_isomorphism P 𝒬 ε g := fun x ε h =>
    let ⟨_, ⟨g, k, p, gi, e⟩, q⟩ := f x ε h; ⟨g, ((q g gi).2 eval_zero_iff).2 ⟨k, p, e⟩⟩
  have : CharZero μ.M := charZero_of_injective_algebraMap (algebraMap ℂ μ.M).injective
  have : CharZero a.A := (ψ.comp a.A.subtype).charZero
  refine ⟨⟨a, P, ⟨ok, dt.over_preserves_membership, fs s l H ν 𝒬 a.A P sh ok fun ε => ?_⟩, fun y => 𝓔.map (μ.val y), fun x ε h => ⟨iso x ε h,
    fun g gi => ((f x ε h).2.2 g gi).imp_right fun q => (q eval_zero_iff).1, fun γ p => ?_, fun component_x z hd => ?_⟩, fun x w u alpha_mul_w_zero w_is_grade_zero => ?_⟩,
    exp_to_GL, c, 𝓔, dt, rfl⟩
  · obtain ⟨σ, x, h⟩ := al (fun z => exp_to_GL (by rw [z, map_zero])) ε
    obtain ⟨g, g1, g2⟩ := iso x _ h
    have e : σ.symm.toRingHom.comp (σ.toRingHom.comp ε) = ε := RingHom.ext fun _ => σ.symm_apply_apply _
    exact ⟨_, e ▸ map_transfer_residue_etale_existence_2 g1 σ.symm.toRingHom, fun Q q => by
      rw [RingHom.ext_int (Int.castRingHom ℂ) (σ.symm.toRingHom.comp (Int.castRingHom ℂ)), ← eval_matrix_map_commute, g2 Q q,
        MvPolynomial.map_map, e]⟩
  · obtain ⟨π, q, -⟩ := (va T).2.1 γ
    obtain ⟨e, e1, e2⟩ := transition_matrix_existence twisted_coeval_term va pt hk span_of_algebra_map_image dt dt γ π q
    obtain ⟨e₀, v, t⟩ := e2 x h.1 (u_in_specialization_set a γ p ▸ (T.evaluation_invariant_under_group_action_kth_power_subalgebra_galois_action γ a.u x).trans_ne h.1)
    rw [show π.comp a.A.subtype = a.A.subtype from RingHom.ext fun f => fixes_f_under_conj q p (h.2 f)] at e1
    have j : ∀ i b, a.d i (a.A.subtype (P.t b)) = if i = b then 1 else 0 := fun i b =>
      (congrArg _ (dt.over_preserves_membership b).1).trans ((a.ht b).2 i)
    have j' : (of fun b i => a.d i (a.A.subtype (P.t b))) = 1 := Matrix.ext fun b i =>
      (j i b).trans (by rw [one_apply]; exact if_congr eq_comm rfl rfl)
    obtain rfl := (twisted_coeval_term _ _ _ _ _ P P _ _ _ e 1 ok ok e1 (by rw [j', mul_one])).1 1 ⟨e1.ext, ⟨isUnit_one, fun x => by simp⟩, by simp,
      fun i => by
        rw [show (1 : sq_matrix s.N T.F).map (a.d i) = 0 from Matrix.ext fun p q => by simp [one_apply, apply_ite (a.d i)], zero_add,
          one_mul, mul_one, subspace_data_structure.derivation_image]
        simp only [j, ite_smul, one_smul, zero_smul, sum_ite_eq, mem_univ, if_true],
      by rw [j', Matrix.mul_one, Matrix.one_mul]⟩
    rw [t, show e₀ = 1 from Matrix.ext fun i j => ((span_of_algebra_map_image.val _ _ _).1 (v i j)).2.symm.trans ((congrArg (fun M => μ.val _ (M i j))
      (Matrix.map_one ψ (map_zero _) (map_one _))).trans (matrix_entrywise_approximation.one_2 (proj_mem_domain o x) i j).2), Matrix.one_mul]
  · obtain ⟨α, Q, a1, a2, -, a3⟩ := el D _ (proj_mem_domain o x) z hd
    obtain ⟨γ, rfl⟩ := (o.inj.2 α).2 (p_power_coprime_condition a1)
    have e := (o.eqv γ x).trans a2
    obtain ⟨π, q, -⟩ := (va T).2.1 γ
    obtain ⟨r, hr⟩ := (o.im.2 _ _).1 e.symm
    obtain ⟨_, -, e2⟩ := transition_matrix_existence twisted_coeval_term va pt hk span_of_algebra_map_image dt dt γ π q
    obtain ⟨e₀, v, t⟩ := e2 x h.1 (hr ▸ (a.hu.1 r x).trans_ne (mul_ne_zero (pow_ne_zero _ r.ne_zero) h.1))
    obtain ⟨g, gi, -⟩ := iso x ε h
    obtain ⟨rk, lm, -⟩ := ((f x ε h).2.2 g gi).1
    obtain ⟨Y, hY⟩ := full_rank_right_inverse_exists rk
    rw [e] at t
    beta_reduce
    generalize 𝓔.map (μ.val (o.pr x)) = V at t lm hY
    have nat_poly_bound_growth_bound_predicates : ∀ Q : Polynomial ℚ, V * le_pow_base_bound (Polynomial.aeval (o.mat γ) Q) = Polynomial.aeval e₀ Q * V := fun Q => by
      rw [show le_pow_base_bound _ = _ from (Polynomial.aeval_algHom_apply (Algebra.ofId ℚ ℂ).mapMatrix (o.mat γ) Q).symm]
      induction Q using Polynomial.induction_on with
      | C r => simp [Algebra.algebraMap_eq_smul_one]
      | add p q a b => rw [map_add, map_add, Matrix.mul_add, Matrix.add_mul, a, b]
      | monomial k r a =>
        rw [pow_succ, ← mul_assoc, map_mul, map_mul _ (_ * _), Polynomial.aeval_X, Polynomial.aeval_X, ← Matrix.mul_assoc, a,
          Matrix.mul_assoc, Matrix.mul_assoc]
        exact congrArg _ t
    refine commutant_commutation (sh.constant_direction_field.1 ▸ sh.constant_direction_field.2.1.transpose_relation) gi (fun f => component_x _ _ (val_monotone_subgroup (h.2 f))) (fun i j => component_x _ _ (v i j)) Q
      (gi.1.mul_left_cancel (lift_factorization_existence (E := V) (X := Y * g) (gi.1.mul_left_cancel (by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hY, one_mul, mul_one])) ?_))
    rw [gi.2.1, mulVec_mulVec, Matrix.mul_assoc, ← lm, Matrix.mul_assoc, Matrix.mul_assoc, ← nat_poly_bound_growth_bound_predicates, ← a3]
    exact congrArg (fun M : sq_matrix D.n ℂ => g * (V * M)) (map_ad_map (Rat.castHom ℂ) z).symm
  · have iterated_power_tower_bounded_height_finiteness : Tendsto w (𝓝 0) (𝓝[D.X] o.pr x) := let ⟨d, e⟩ := differentiable_at_unit_ball K alpha_mul_w_zero (Metric.mem_ball_self one_pos)
      w_is_grade_zero ▸ ((galois_descent_framework.Ab.chart_tendsto_point K.tochart_data_structure (alpha_mul_w_zero.2.1 0 (Metric.mem_ball_self one_pos))).comp d.continuousAt).congr' (e.mono fun _ => Eq.symm)
    obtain ⟨r, hr⟩ := (o.im.2 _ _).1 (o.sc _ (proj_mem_domain o x)).1.symm
    have : Nonempty (a.A →+* ℂ) := (ex x u).nonempty
    choose! ε hε using ex
    have nb := (Metric.isOpen_ball.eventually_mem (Metric.mem_ball_self one_pos)).and (((continuous_on_section_eval K o a.hu.1 _
      (proj_mem_domain o x)).tendsto.comp iterated_power_tower_bounded_height_finiteness).eventually_ne (hr ▸ (a.hu.1 r x).trans_ne (mul_ne_zero (pow_ne_zero _ r.ne_zero) u)))
    refine ⟨fun z => ε (o.sec (w z)), nb.eventually_nhds.mono fun z p => ?_⟩
    obtain ⟨p1, p2⟩ := p.self_of_nhds
    have h := hε _ p2
    have e := (o.sc _ (alpha_mul_w_zero.2.1 z p1)).1
    have r := e ▸ t_is_divisible_by_p _ (nonvanishing_ev_implies_condition a p2)
    have v := e ▸ eval_transfer_under_projection span_of_algebra_map_image h
    have h_gamma_bound_9 := e ▸ (f _ _ h).1
    have q : ∀ b : a.A, (fun z => ε (o.sec (w z)) b) =ᶠ[𝓝 z] fun z => μ.val (w z) (ψ b) := fun b => p.mono fun z p =>
      (eval_transfer_under_projection span_of_algebra_map_image (hε _ p.2) b).2.symm.trans (congrArg (μ.val · _) (o.sc _ (alpha_mul_w_zero.2.1 z p.1)).1)
    have q' := fun j => (q (P.t j)).deriv_eq.trans (congrArg (fun t => deriv (fun z => μ.val (w z) t) z) (dt.re.co j).1)
    simp only [q']
    refine ⟨h, fun b => ((has_deriv_at_composed_evaluation alpha_mul_w_zero p1 r (v b).1).congr_of_eventuallyEq (q b)).congr_deriv (sum_congr rfl fun j _ => congrArg _
      ((congrArg _ ((dt.re.co j).2.1 b)).symm.trans (v _).2)), fun i k => (has_deriv_at_composed_evaluation alpha_mul_w_zero p1 r (h_gamma_bound_9 i k)).congr_deriv ?_⟩
    rw [Matrix.sum_mul, Matrix.sum_apply]
    refine sum_congr rfl fun j _ => ?_
    rw [Matrix.smul_mul]
    exact congrArg _ ((congrArg (fun M => μ.val _ (M i k)) (dt.re.co j).2.2.2).trans
      (matrix_entrywise_approximation.mul r.1 (fun _ _ => v _) (fun i k => ⟨h_gamma_bound_9 i k, rfl⟩) i k).2)

end almost_complex_lattice_automorphic.evaluation_subspace.P
