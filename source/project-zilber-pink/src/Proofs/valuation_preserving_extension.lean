import Proofs.derivations_valuations_lift
import Proofs.degree_valuation_transfer

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace almost_complex_lattice_automorphic.derivations_valuations_frobenius.P
open almost_complex_lattice_automorphic.arithmetic_galois_representation_data Matrix MvPowerSeries Finset
open almost_complex_lattice_automorphic.arithmetic_galois_representation_data.structure_equiv_lift hiding X ext

variable {T : structure_equiv_lift} {m : T.main_structure_graded_algebra_evaluation_complex} {V : ValuationSubring ℂ} {p N N' : ℕ} {κ : Type} [Field κ] {r : m.A V ⊤ →+* κ} {φ φ' : κ →+* κ}
  {x : T.X} {I : separating_model_data m} {τ : T.R →ₐ[algebraic_closure_Q_in_C] analytic_path_structure T ℂ}
theorem prod_ring_hom_power_divisibility (R : divisibility_structure r) (L : List (κ →+* κ)) (h : ∀ φ ∈ L, isomorphism_data_affine_map_intertwining r r φ p) : isomorphism_data_affine_map_intertwining r r L.prod (p ^ L.length) := by
  induction L with
  | nil => exact ⟨fun j => valuation_transfer_derivations_and_valuations (m.integer_matrix_one j), field_range_top_iff_surjective.2 Function.surjective_id, Set.image_id _⟩
  | cons φ L ih =>
    have a := h φ (.head _)
    have b := ih fun φ k => h φ (.tail _ k)
    rw [List.prod_cons, List.length_cons, pow_succ']
    exact ⟨fun j => val_ring_hom_map R a (b.1 j), degree_multiplicative_composition a.2.1 b.2.1, (Set.image_comp φ _ _).trans (by rw [b.2.2, a.2.2])⟩
theorem prod_in_range_of_commute (L : List (κ →+* κ)) (h : ∀ a ∈ L, Commute a φ) (k : φ ∈ L) (y : κ) : L.prod y ∈ φ.range := by
  induction L with
  | nil => cases k
  | cons a L ih =>
    obtain rfl | k := List.mem_cons.1 k
    · exact ⟨_, rfl⟩
    obtain ⟨t, e⟩ := ih (fun b q => h b (.tail _ q)) k
    exact ⟨a t, (RingHom.congr_fun (h a (.head _)) t).symm.trans (congrArg a e)⟩
theorem composition_mul {s s' g g'} {Φ Φ' : T.R ≃ₐ[algebraic_closure_Q_in_C] T.R} (b : rho_structure s g Φ) (b' : rho_structure s' g' Φ') : rho_structure (s' * s) (g' * g) (Φ'.trans Φ) :=
  fun x f => by rw [AlgEquiv.trans_apply, b, b', T.mapped_G_satisfies_condition, mul_smul, mul_smul]

theorem pair_shift (nat_log_eval : good_point_characterization_derivations_valuations_frobenius) (G : hypothesis_structure_nonzero_weights m V p) (R : divisibility_structure r) (k : bounded_spectrum_degree m V x I τ) : ∃ (L : Type) (_ : Field L) (η : analytic_path_structure T V →+* L) (e : κ →+* L),
    (∀ F, η F = 0 → V.valuation (constantCoeff F).1 < 1) ∧ (∀ Φ φ, ultraproduct_valuation_hierarchy Φ r r φ τ → ∃ σ : m.A V ⊤ →+* analytic_path_structure T V,
      ∀ a, MvPowerSeries.map V.subtype (σ a) = τ (Φ a.1) ∧ e (φ (r a)) = η (σ a)) ∧ ultraproduct_valuation_hierarchy .refl r r 1 τ ∧
    ∀ c D, V.valuation (T.ev x (h_lift_zmod m c I)) = 1 → jacobian_criterion_structure p r c I D → ∀ y F i, e y = η F → e (D i y) = η (pderiv i F) := by
  have i := (nat_log_eval T m V p G x).2 I τ k
  obtain ⟨L, _, η, h1, h2⟩ := inv_sq (Fin (T.n + 1)) V
  obtain ⟨σ, s⟩ := lift ((τ : T.R →+* analytic_path_structure T ℂ).comp (m.A V ⊤).subtype) fun a => (i a).1
  obtain ⟨e, he⟩ := pair_action_identity R (η.comp σ) fun a => (h1 _).trans (s a ▸ (i a).2)
  replace he : ∀ a, e (r a) = η (σ a) := he
  refine ⟨L, _, η, e, fun F z => (h1 F).1 z 0, fun Φ φ c => (lift (((τ : T.R →+* analytic_path_structure T ℂ).comp (Φ : T.R →+* T.R)).comp
    (m.A V ⊤).subtype) fun a => (c a).1).imp fun σ' s' a => ⟨s' a, ?_⟩, fun a => ⟨(i a).1, fun b b' q => (i (a * b' - b)).2.2
      ((R.1 _).1 (by rw [map_sub, map_mul, ← q]; exact sub_self _))⟩, fun c D u d y F j q => ?_⟩
  · obtain ⟨b, b', z, q⟩ := uniform_ratio_holds R (φ (r a))
    refine mul_right_cancel₀ ((map_ne_zero e).2 z) ?_
    rw [← map_mul, q, he, he, ← map_mul, eq_comm, ← sub_eq_zero, ← map_sub, h1, map_sub, map_mul, s, s, s']
    simpa using (c a).2 b b' q
  have derivation_of_cross_ratio_formula_derivation_elliptic_curve_identities : ∀ a, e (D j (r a)) = η (pderiv j (σ a)) := fun a => by
    obtain ⟨N, b, q, q'⟩ := d.reg j a ⟨_, monomial_element_in_adic_topology G c I⟩ rfl
    refine mul_left_cancel₀ (pow_ne_zero N ((map_ne_zero e).2 fun z => (valuation_lt_one_of_ev k.1.1 ((R.1 ⟨_, monomial_element_in_adic_topology G c I⟩).1 z)).ne u)) ?_
    rw [← map_pow, ← map_mul, q, map_pow, he, he, ← map_pow, ← map_mul]
    exact congrArg η (mv_power_series_map_injective V (by rw [map_mul, map_pow, ← det_pgpg_one_minus_p_ring_hom, s, s, s, ← pderiv_equals]; exact (q' x τ (kernel_nonzero u).1 k.2.2).symm))
  obtain ⟨a, b, z, t⟩ := uniform_ratio_holds R y
  have := h2 j (F * σ b - σ a) (by rw [map_sub, map_mul, ← q, ← he, ← he, ← map_mul, t, sub_self])
  simp only [map_sub, map_add, map_mul, Derivation.leibniz, smul_eq_mul, ← derivation_of_cross_ratio_formula_derivation_elliptic_curve_identities, ← he, ← q, ← t] at this
  exact mul_left_cancel₀ ((map_ne_zero e).2 z) (by linear_combination -this)

theorem good_point_to_commuting_product_pth_power (nat_log_eval : good_point_characterization_derivations_valuations_frobenius) (cm : composition_compatibility) (gamma_existence_2 : jacobian_existence_property) : commuting_product_pth_power_condition := by
  rintro T m - V p κ - _ - r - G - R - can x s δ Φ φ ⟨pf, ⟨pt, fx⟩, v, l, ⟨v1, v2⟩, tg⟩
  obtain ⟨I, τ, k⟩ := (nat_log_eval T m V p G x).1 pt
  obtain ⟨L, _, η, e, h1, h2, h3, h4⟩ := pair_shift nat_log_eval G R k
  have c : ∀ j, ultraproduct_valuation_hierarchy (Φ j) r r (φ j) τ := fun j => (pf j).reg 1 (one_mem _) 1 (one_mem _) _ x I τ (by simpa using (pf j).pb) k
    (by simpa [fx] using pt)
  have co : ∀ i j, Commute (φ i) (φ j) := fun i j => RingHom.ext fun y => by
    have a := fun i j => h2 _ _ (cm T m m V p κ κ r r G G R R m κ r _ _ _ _ x I τ _ _ I τ (pf i).pb k (c i) ((fx i).1.symm ▸ k) (c j))
    obtain ⟨⟨σ, a1⟩, σ', a2⟩ := a i j, a j i
    have : ∀ a, φ i (φ j (r a)) = φ j (φ i (r a)) := fun a => e.injective ((a1 a).2.trans (.trans (congrArg η (mv_power_series_map_injective V (by
      rw [(a1 a).1, (a2 a).1]
      exact congrArg τ (ev_eq_implies_f_eq_f fun x => by
        rw [composition_mul (pf i).pb (pf j).pb, composition_mul (pf j).pb (pf i).pb, mul_comm, ((fx j).2 i).eq])))) (a2 a).2.symm))
    obtain ⟨a, b, rfl⟩ := R.2 y
    simp only [RingHom.mul_def, RingHom.comp_apply, map_div₀, this]
  have gl_int_to_matrix_R := prod_ring_hom_power_divisibility R (.ofFn φ) (List.forall_mem_ofFn_iff.2 fun j => (pf j).gl_int_to_matrix_R)
  rw [List.length_ofFn] at gl_int_to_matrix_R
  refine ⟨co, gl_int_to_matrix_R, fun j₁ j₂ => ?_⟩
  have d0 : hat_map_def r 0 _ := val_ring_hom_map R gl_int_to_matrix_R (val_div_derivations_and_valuations (valuation_transfer_derivations_and_valuations (a := one_point_measure_def m V j₁) (m.integer_matrix_one _)) (valuation_transfer_derivations_and_valuations (a := one_point_measure_def m V j₂) (m.integer_matrix_one _)))
  have t_is_divisible_by_p := fun j => prod_in_range_of_commute (.ofFn φ) (List.forall_mem_ofFn_iff.2 fun i => co i j) (List.mem_ofFn.2 ⟨j, rfl⟩)
    (r (one_point_measure_def m V j₁) / r (one_point_measure_def m V j₂))
  generalize (List.ofFn φ).prod _ = y at d0 t_is_divisible_by_p
  obtain ⟨-, ⟨c₀, hc, u⟩, t⟩ := k
  obtain ⟨D, d⟩ := gamma_existence_2 T m m V p κ κ r r G G R R can c₀ hc I ⟨_, monomial_element_in_adic_topology G c₀ I⟩ rfl fun z => (valuation_lt_one_of_ev pt.1 ((R.1 _).1 z)).ne u
  have := char_p_of G R
  have := Fact.mk G.1
  choose σ s1 using fun j => h2 _ _ (c j)
  obtain ⟨σ₀, s0⟩ := h2 _ _ h3
  have mp : ∀ {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (M : Fin T.n → sq_matrix (T.n + 1) A) (w : Fin (T.n + 1) → A),
      f (∑ j, adjugate (M j) + vecMulVec (Pi.single 0 1) w).det = (∑ j, adjugate (of fun i b => f (M j i b)) +
        vecMulVec (Pi.single 0 1) fun i => f (w i)).det := fun f M w => by
    rw [f.map_det, map_add, map_sum]
    exact congrArg det (congrArg₂ _ (sum_congr rfl fun j _ => f.map_adjugate _) (Matrix.ext fun i b => by
      simp [vecMulVec_apply, Pi.single_apply, apply_ite f]))
  refine (d.ker y).1 (congrFun (eq_zero_of_mulVec_eq_zero (M := ∑ j, adjugate (of fun i b => D i (φ j (r (one_point_measure_def m V (I b))))) +
    vecMulVec (Pi.single 0 1) fun i => r (one_point_measure_def m V (I i))) (fun z => ?_) ?_))
  · have y0_in_domain_X := (hasDeriv_mul_eventuallyEq (pt.1 _) (m.ev_preserves_valuation_on_integral_closure pt.1 _ (ideal_j_in_adic_topology G I)) (hasDeriv_mul_eventuallyEq (m.ev_preserves_valuation_on_integral_closure pt.1 _ (m.aeval_monomial_in_V V (K := ⊤) c₀))
      (mul_mem (pt.1 (I 0)) (m.ev_preserves_valuation_on_integral_closure pt.1 _ (ideal_j_in_adic_topology G I))) (by rwa [← map_mul, ← map_mul])).2).1
    have prime_divisor_valuation_one : ∀ i f, v i f = ∑ b, v i (m.z (I b)) * constantCoeff (pderiv b (τ f)) := fun i => derivation_formula_via_partial_derivatives_derivations_and_valuations G hc (kernel_nonzero u).1 t (v i).toAddMonoidHom (v1 i) fun a => by
      rw [Algebra.algebraMap_eq_smul_one]
      exact (map_smul (v i) a 1).trans (smul_eq_zero_of_right _ (by simpa using v1 i 1 1))
    have exists_derivative_operator := fun f => exp_formula_for_cube_neg_self G hc (kernel_nonzero u).1 t (f := f)
    refine (h1 (∑ j, adjugate (of fun i b => pderiv i (σ j (one_point_measure_def m V (I b)))) + vecMulVec (Pi.single 0 1) fun i => σ₀ (one_point_measure_def m V (I i))).det
      (by rw [← map_zero e, ← z, mp, mp]; simp only [of_apply, h4 _ _ u d _ _ _ (s1 _ _).2, ← (s0 _).2]; rfl)).ne
      ((congrArg _ (mp (V.subtype.comp constantCoeff) _ _)).trans ?_)
    simp only [RingHom.comp_apply, ← constantCoeff_map, of_apply, ← det_pgpg_one_minus_p_ring_hom, (s1 _ _).1, (s0 _).1, t.1]
    refine of_entries (P := of (Fin.cons (fun b => T.ev x (m.z (I b))) fun i b => v i (m.z (I b)))) (l := fun j => Fin.cons 1 (l j))
      (fun z => ?_) y0_in_domain_X (fun j => Matrix.ext fun i b => ?_) (fun j i => i.cases (fun _ => map_one _) fun i n =>
        (tg j i).2.trans (if_neg fun q => n (congrArg _ q))) fun j => ((tg j j).2.trans (if_pos rfl)).trans_lt (e2_product_positive G)
    · obtain ⟨w, w_is_grade_zero, q⟩ := exists_vecMul_eq_zero_iff.2 z
      replace q : ∀ b, w 0 * T.ev x (m.z (I b)) + ∑ i : Fin T.n, w i.succ * v i (m.z (I b)) = 0 := fun b =>
        (Fin.sum_univ_succ _).symm.trans (congrFun q b)
      have := congrFun (v2 (w 0) (fun i => w i.succ) fun j => by
        rw [exists_derivative_operator _ (m.integer_matrix_one j), sum_congr rfl fun i _ => congrArg (w i.succ * ·) (prime_divisor_valuation_one i _)]
        simp only [Finset.mul_sum, ← mul_assoc]
        rw [sum_comm, ← sum_add_distrib]
        exact sum_eq_zero fun b _ => by rw [← sum_mul, ← add_mul]; exact mul_eq_zero_of_left (q b) _)
      exact w_is_grade_zero (funext (Fin.cases (by simpa [this, (unit_mul_mem_iff.1 y0_in_domain_X).1] using q 0) this))
    rw [diagonal_mul, mul_apply]
    refine i.cases ((exists_derivative_operator _ fun t x => ?_).symm.trans (((pf j).pb x _).trans (by rw [(fx j).1]; exact (one_mul _).symm)))
      fun i => (prime_divisor_valuation_one i _).symm.trans ((tg j i).1 _)
    simp only [(pf j).pb _, T.mapped_G_satisfies_condition, smul_comm (s j) t]
    exact m.integer_matrix_one _ t _
  rw [add_mulVec, sum_mulVec, vecMulVec_mulVec, dotProduct, d.euler_operator 0 y d0, sum_eq_zero fun j _ => ?_]
  · simp
  obtain ⟨w, rfl⟩ := t_is_divisible_by_p j
  obtain ⟨θ, theta_nonvanishing_teichmuller_lift_congruence⟩ := nonzero_derivation_exists (pf j).gl_int_to_matrix_R.2.1 (pf j).ins.1 (pf j).ins.2
  have sp := d.span κ (.id κ) θ.toLinearMap.toAddMonoidHom θ.leibniz
  rw [show (fun i => D i (φ j w)) = (of fun i b => D i (φ j (r (one_point_measure_def m V (I b))))) *ᵥ fun b => φ j (D b w) from funext fun i =>
    d.span κ (φ j) ((D i).toLinearMap.toAddMonoidHom.comp (φ j).toAddMonoidHom) (fun a b => (congrArg (D i) (map_mul (φ j) a b)).trans
      ((D i).leibniz _ _)) w, mulVec_mulVec, adjugate_mul, show (of fun i b => D i (φ j (r (one_point_measure_def m V (I b))))).det = 0 from
    exists_vecMul_eq_zero_iff.1 ⟨fun i => θ (r (one_point_measure_def m V (I i))), fun z =>
    theta_nonvanishing_teichmuller_lift_congruence (Derivation.ext fun y => (sp y).trans (sum_eq_zero fun i _ => mul_eq_zero_of_left (congrFun z i) _)),
    funext fun b => (sp _).symm.trans (θ.map_algebraMap ⟨_, _, rfl⟩)⟩, zero_smul, zero_mulVec]

theorem min_gap_nnreal (nat_log_eval : good_point_characterization_derivations_valuations_frobenius) (cm : composition_compatibility) (dp : commuting_product_pth_power_condition) (first_coord_increases : lift_decomposition_property) : extension_step_statement := by
  rintro T m - V p κ - _ - r - G - R - can cp x s δ Φ φ F d D S zero_pos_def hD it hS j l
  obtain ⟨-, g, H⟩ := dp T m m V p κ κ r r G G R R can x s δ Φ φ F
  obtain ⟨χ, c1, c2, abs_le_one_cases, -⟩ := first_coord_increases T m m V p κ κ r r G G R R can cp cp _ g H
  choose P poly_q lie_adjoint_and_bilinear_forms using fun j => hD _ (c1.1 j) (abs_le_one_cases j)
  by_cases z : r (one_point_measure_def m V l) = 0
  · simp [z, G.1.ne_zero]
  have q := c2 _ (val_div_derivations_and_valuations (valuation_transfer_derivations_and_valuations (a := one_point_measure_def m V j) (m.integer_matrix_one _)) (valuation_transfer_derivations_and_valuations (a := one_point_measure_def m V l) (m.integer_matrix_one _)))
  have z' := (map_ne_zero χ).2 z
  have := (R.1 _).2 (it (P j * one_point_measure_def m V l - P l * one_point_measure_def m V j) (fun t y => by
    simp only [AddSubgroupClass.coe_sub, Subring.coe_mul, map_sub, map_mul, poly_q _ t y, one_point_measure_def, ev_smul_eq_mul_derivations_and_valuations]; ring) fun y hy => by
      obtain ⟨pt, partial_sum_mul_element, commutator_x⟩ := hS y hy
      obtain ⟨I, τ, k⟩ := (nat_log_eval T m V p G y).1 pt
      obtain ⟨L, _, η, e, h1, h2, h3, -⟩ := pair_shift nat_log_eval G R k
      obtain ⟨Ξ, x1, c0_prime_bound⟩ : ∃ Ξ, ultraproduct_valuation_hierarchy Ξ r r (List.ofFn φ).prod τ ∧ ∀ f, T.ev y (Ξ f) = T.ev y f := by
        have : ∀ a ∈ List.ofFn φ, ∃ s g Ξ, rho_structure s g Ξ ∧ s • g • y = y ∧ ultraproduct_valuation_hierarchy Ξ r r a τ := List.forall_mem_ofFn_iff.2 fun j => by
          obtain ⟨γ, a, γ', a', b⟩ := commutator_x j
          have : rho_structure (s j) (γ' * δ j * γ) (((T.ρ γ'⁻¹).trans (Φ j)).trans (T.ρ γ⁻¹)) := fun x f => by
            rw [AlgEquiv.trans_apply, AlgEquiv.trans_apply, rho_ev_commute, (F.pf j).pb, rho_ev_commute, inv_inv, inv_inv, T.mapped_G_satisfies_condition, mul_smul, mul_smul]
          exact ⟨_, _, _, this, b, (F.pf j).reg γ a γ' a' _ y I τ this k (b.symm ▸ pt)⟩
        generalize List.ofFn φ = L at this
        induction L with
        | nil => exact ⟨.refl, h3, fun _ => rfl⟩
        | cons a L ih =>
          obtain ⟨⟨s, g, Ξ, bound_iterated, k_leq_R_bound, card_le_two_pow_T⟩, h_dense_subspace, block_matrix_assembly, le_two_pow_T⟩ := this a (.head _), ih fun a k => this a (.tail _ k)
          exact ⟨_, cm T m m V p κ κ r r G G R R m κ r _ _ _ _ y I τ _ _ I τ bound_iterated k card_le_two_pow_T (k_leq_R_bound.symm ▸ k) block_matrix_assembly, fun f => by
            rw [AlgEquiv.trans_apply, bound_iterated, k_leq_R_bound, le_two_pow_T]⟩
      obtain ⟨⟨σ, s1⟩, σ₀, s0⟩ := h2 _ _ x1, h2 _ _ h3
      let ε := (IsLocalRing.residue V).comp ((constantCoeff (σ := Fin (T.n + 1))).comp σ₀)
      have e0 : ∀ a, (constantCoeff (σ₀ a)).1 = T.ev y a.1 := fun a => (congrArg constantCoeff (s0 a).1).trans (k.2.2.1 _)
      have e1 : ∀ a, constantCoeff (σ a) = constantCoeff (σ₀ a) := fun a => Subtype.ext
        ((congrArg constantCoeff (s1 a).1).trans ((k.2.2.1 _).trans ((c0_prime_bound _).trans (e0 a).symm)))
      have e2 : ∀ a, ε a = 0 ↔ V.valuation (T.ev y a.1) < 1 := fun a => e0 a ▸ kernel_map_equality_iff _
      have g_inverse_lipschitz : ∀ i, ε (one_point_measure_def m V i) ^ p = ε (one_point_measure_def m V i) := fun i => by
        rw [← sub_eq_zero, ← map_pow, ← map_sub, e2]; simpa [one_point_measure_def] using partial_sum_mul_element i
      have a := (kernel_map_equality_iff _).2 (h1 (σ₀ (P j) ^ p * σ (one_point_measure_def m V l) - σ₀ (P l) ^ p * σ (one_point_measure_def m V j)) (by
        rw [map_div₀, map_div₀, div_pow, div_eq_div_iff (pow_ne_zero p z') ((map_ne_zero _).2 z)] at q
        simp only [map_sub, map_mul, map_pow, ← (s0 _).2, ← (s1 _).2, RingHom.one_def, RingHom.id_apply, ← lie_adjoint_and_bilinear_forms]
        linear_combination e (r D) ^ p * (by simpa only [map_mul, map_pow] using congrArg e q :
          e (χ (r (one_point_measure_def m V j))) ^ p * _ = _ * e (χ (r (one_point_measure_def m V l))) ^ p)))
      have := Fact.mk G.1
      have := residue_zero_iff_valuation_lt_one_etale_ring_hom G.1 (e2_product_positive G)
      rw [← e2, ← pow_eq_zero_iff G.1.ne_zero, map_sub, map_mul, map_mul, sub_pow_char, mul_pow, mul_pow, g_inverse_lipschitz, g_inverse_lipschitz]
      simp only [map_sub, map_mul, map_pow, e1] at a
      exact a)
  rw [map_sub, map_mul, map_mul, ← lie_adjoint_and_bilinear_forms, ← lie_adjoint_and_bilinear_forms, sub_eq_zero, mul_assoc, mul_assoc, mul_right_inj' zero_pos_def, mul_comm _ (r (one_point_measure_def m V j)),
    ← div_eq_div_iff z' z] at this
  rw [← q, map_div₀, this]

end almost_complex_lattice_automorphic.derivations_valuations_frobenius.P
