import Proofs.algebra_hom_transfer

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace almost_complex_lattice_automorphic.valuation_frobenius_approximation.P
open MvPowerSeries almost_complex_lattice_automorphic.arithmetic_galois_representation_data almost_complex_lattice_automorphic.arithmetic_galois_representation_data.structure_equiv_lift almost_complex_lattice_automorphic.arithmetic_galois_representation_data.structure_equiv_lift.main_structure_graded_algebra_evaluation_complex almost_complex_lattice_automorphic.derivations_valuations_frobenius almost_complex_lattice_automorphic.derivations_valuations_frobenius.P almost_complex_lattice_automorphic.cell_lifting_data.T
variable {T : structure_equiv_lift} {m : T.main_structure_graded_algebra_evaluation_complex} {V : ValuationSubring ℂ} {p : ℕ} {A : Subgroup T.G} {x : T.X} {I : separating_model_data m} {τ : root_system_parameters T}
variable {w : ValuationSubring T.Ω} {y : T.X}

theorem valuation_pth_power_difference {L : Type} [Field L] (O : ValuationSubring L) (hp : p.Prime) (lt : O.valuation p < 1) {a b : L} (ha : a ∈ O) (hb : b ∈ O)
    {e : ℕ} (h : O.valuation (a ^ p ^ e - b ^ p ^ e) < 1) : O.valuation (a - b) < 1 := by
  have k : ∀ a : O, IsLocalRing.residue O a = 0 ↔ O.valuation (a : L) < 1 := fun a =>
    (IsLocalRing.residue_eq_zero_iff _).trans (O.valuation_lt_one_iff _)
  haveI : CharP (IsLocalRing.ResidueField O) p :=
    (CharP.charP_iff_prime_eq_zero hp).2 (by rw [← map_natCast (IsLocalRing.residue O), k]; simpa using lt)
  haveI := Fact.mk hp
  have := (k ((⟨a, ha⟩ : O) ^ p ^ e - (⟨b, hb⟩ : O) ^ p ^ e)).2 h
  rw [map_sub, map_pow, map_pow, ← sub_pow_char_pow, ← map_sub] at this
  exact (k ((⟨a, ha⟩ : O) - ⟨b, hb⟩)).1 (pow_eq_zero_iff (pow_ne_zero e hp.ne_zero) |>.1 this)
theorem wt_one_eq_degree (W : p_adic_condition m V τ w) {f : T.R} (h : lifting_data_pade_approximation_main V (τ f)) (u : V.valuation (constantCoeff (τ f)) = 1) : w.valuation (T.ι f) = 1 :=
  (unit_mul_mem_iff w (W.2 f h).1).2 fun l => u.not_lt ((W.2 f h).2.1 l 0)
theorem sl2_weight_bound (W : p_adic_condition m V τ w) {f : T.R} (h : theta_function_properties_trace_identities_and_valuation_bounds V (τ f)) : w.valuation (T.ι f) < 1 := (W.2 f (pred_of_strong h)).2.2 h
theorem bound_sum_fintype {L : Type} [Field L] (O : ValuationSubring L) (a : T.R →+ L) (h : ∀ j, ∀ f ∈ m.B V A, T.cyclic_vector_property_cartan_subalgebra_spectral j f → O.valuation (a f) < 1) :
    ∀ f ∈ m.B V A, O.valuation (a f) < 1 := fun f r => by
  rw [eq_sum_co f, map_sum]; exact O.valuation.map_sum_lt one_ne_zero fun j _ => h j _ (coeff_in_bounded_ideal r j) (graded_map_coeff_is_graded f j)
theorem local_chart_and_good_point_imply_subgroup_intersection (cn : jacobian_criterion_2) (inj : good_point_characterization_derivations_valuations_frobenius) : subgroup_intersection_property := by
  intro T m V p G e s g Φ x I τ σ Ψ A B F S l etale_and_subring cp γ hγ
  obtain ⟨block_extract_lower_right, cg⟩ := injectivity_implies_property inj T m V p G e s g Φ x I τ σ Ψ A B F S l etale_and_subring
  obtain ⟨c, -⟩ := B.is_rat_of
  obtain ⟨w, W⟩ := main_injectivity_result inj T m V p G x I τ c
  obtain ⟨hp, K, π, s', relation_monotone_zero_level, h_mu_property⟩ := id G
  obtain ⟨A', le, l'⟩ := m.mem_filter_decreasing ((T.up A l.1).2.1 _ (conjugate_of_op_is_op l.1 g))
  obtain ⟨ι, _, a, a1, ⟨i₀, a2⟩, a3⟩ := torus_integral (m := m) l.2.1 l'.op
  have cm : ∀ d f, (w.comap (T.ext (T.ρ d).toRingEquiv).toRingHom).valuation (T.ι f) < 1 ↔ w.valuation (T.ι (T.ρ d f)) < 1 := fun d f =>
    (valuation_lt_one_iff_comap_valuation_lt_one _ _ _).trans (by rw [show (T.ext (T.ρ d).toRingEquiv).toRingHom (T.ι f) = T.ι (T.ρ d f) from ext_iota_commutes _ _])
  obtain ⟨Q, _, hQ⟩ := W.1.exists_commute A'
  choose R bad_reduction_condition galois_root_adjoin using fun i => (W.1.preimage_2 (mul_mem hγ (l.2.1 (a1 i)))).exists_commute A'
  obtain ⟨i, -, hi⟩ := (Ideal.subset_union_prime (s := Finset.univ) (f := R) i₀ i₀ (fun i _ _ _ => bad_reduction_condition i) (I := Q)).1 fun b hb => by
    have n := (hQ (∏ i, ⟨_, l'.lift_matrix_invariance V (l.2.1 (a1 i)) b.2⟩)).1 (Q.mem_of_dvd (Finset.dvd_prod_of_mem _ (Finset.mem_univ i₀))
      ((congrArg (· ∈ Q) (Subtype.ext ((m.mem_B_iff_mem_Galois_and_integral.1 b.2).1 _ a2) : ⟨_, l'.lift_matrix_invariance V (l.2.1 (a1 i₀)) b.2⟩ = b)).mpr hb))
    rw [SubmonoidClass.coe_finset_prod] at n
    have := (cm _ _).1 (cn T m V K π s' p hp relation_monotone_zero_level h_mu_property cp A l.1 l.2.1 etale_and_subring w _ W.1 (W.1.preimage_2 hγ) _ (m.mem_B_iff_mem_Galois_and_integral.2 ⟨(a3 _ (m.mem_B_iff_mem_Galois_and_integral.1 b.2).1).2.2,
      (m.mem_B_iff_mem_Galois_and_integral.1 (prod_mem fun i _ => l'.lift_matrix_invariance V (l.2.1 (a1 i)) b.2)).2⟩) n)
    by_contra z
    refine this.ne ?_
    rw [map_prod, map_prod, map_prod]
    exact Finset.prod_eq_one fun i t => (unit_mul_mem_iff w (W.1.int (m.mem_B_iff_mem_Galois_and_integral.1 (l'.lift_matrix_invariance V hγ (l'.lift_matrix_invariance V (l.2.1 (a1 i)) b.2))).2)).2 fun v =>
      z (Set.mem_biUnion t ((galois_root_adjoin i b).2 ((cm _ _).2 (rho_mul_graded_algebra_evaluation_complex γ (a i) b.1 ▸ v))))
  have d0 := mul_mem hγ (l.2.1 (a1 i))
  have st : ∀ n : ℕ, ∀ b ∈ m.B V A', w.valuation (T.ι b) < 1 → w.valuation (T.ι (T.ρ ((γ * a i) ^ n) b)) < 1 := fun n b r v => by
    induction n with
    | zero => simpa using v
    | succ n k => rw [pow_succ', rho_mul_graded_algebra_evaluation_complex]; exact (cm _ _).1 ((galois_root_adjoin i _).1 (hi ((hQ ⟨_, l'.lift_matrix_invariance V (pow_mem d0 n) r⟩).2 k)))
  have d1 := Subgroup.pow_mem_of_relIndex_ne_zero_of_dvd (m.op.2 _ (conjugate_of_op_is_op m.op.1 g)) d0 (n := (fintype_index m m g).factorial)
    fun _ => Nat.dvd_factorial
  have d2 : ((γ * a i) ^ (fintype_index m m g).factorial)⁻¹ * γ ^ (fintype_index m m g).factorial ∈ A := by
    haveI := l.2.2
    refine (QuotientGroup.eq (s := A.subgroupOf m.Γ) (a := (⟨_, d0⟩ : m.Γ) ^ (fintype_index m m g).factorial) (b := (⟨γ, hγ⟩ : m.Γ) ^ (fintype_index m m g).factorial)).1 ?_
    rw [QuotientGroup.mk_pow, QuotientGroup.mk_pow, QuotientGroup.eq.2 (show (⟨_, d0⟩ : m.Γ)⁻¹ * ⟨γ, hγ⟩ ∈ A.subgroupOf m.Γ by
      simpa [Subgroup.mem_subgroupOf] using a1 i)]
  have sf : ∀ f ∈ T.span_implies A', w.valuation (T.ι f) < 1 → w.valuation (T.ι (T.ρ ((γ * a i) ^ (fintype_index m m g).factorial) f)) < 1 := fun f r v => by
    obtain ⟨t, t1, u, u1, t2, sum_bounded_by_next_growth⟩ := h_mu_property.unit_avoidance_subset l'.le W.1 r (symplectic_structure _).one_mem one_ne_zero (by simpa using (w.valuation_le_one_iff _).1 v.le)
    obtain ⟨M, M0, -, hM⟩ := Subgroup.exists_pow_mem_of_relIndex_ne_zero (m.op.2 _ l'.op) d1.2
    obtain ⟨M, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero M0.ne'
    rw [mul_one] at sum_bounded_by_next_growth
    have := st (fintype_index m m g).factorial u u1 (by rwa [← sum_bounded_by_next_growth, map_mul, map_mul, t2, one_mul])
    rwa [← sum_bounded_by_next_growth, map_mul, map_mul, map_mul, (unit_mul_mem_iff w (W.1.int (m.mem_B_iff_mem_Galois_and_integral.1 (l'.lift_matrix_invariance V d1.2 t1)).2)).2 fun z => t2.not_lt (by
      have := st ((fintype_index m m g).factorial * M) _ (l'.lift_matrix_invariance V d1.2 t1) z
      rwa [← rho_mul_graded_algebra_evaluation_complex, pow_mul, ← pow_succ, (m.mem_B_iff_mem_Galois_and_integral.1 t1).1 _ hM.1] at this), one_mul] at this
  refine ⟨_, ⟨d1.2, d1.1⟩, d2, ?_⟩
  generalize (γ * a i) ^ (fintype_index m m g).factorial = d at d1 sf
  obtain ⟨γ', r, k⟩ := (agreement_and_evaluation_property_holds_valuation_bound_substitution T m A l.1).1 T.R ((T.ρ (g * d * g⁻¹) : T.R →+* T.R).comp Ψ.toRingHom) Ψ.toRingHom _ le_rfl fun f t =>
    m.integral_closure_K_mem_Galois (V := ⊤) (K := ⊤) (m.infl_bound_via_A (S := (m.A ⊤ ⊤).comap Ψ.toRingHom) (fun c _ => let ⟨_, _, e⟩ := algebra_map_image_under_ring_equiv S.1.1 c
      e.symm.subst (motive := (· ∈ m.A ⊤ ⊤)) (m.coeq_mem_span trivial)) (fun j => (S.2.1 j).symm.subst (motive := (· ∈ m.A ⊤ ⊤)) (m.z_in_A_V_K ⊤ j))
      (m.root_space_is_top t)) _ d1.1
  replace k : ∀ f ∈ T.span_implies A, T.ρ (g * d * g⁻¹) (Ψ f) = Ψ (T.ρ γ' f) := k
  have complement_wrt_subalgebra_sup : ∀ {d}, d ∈ m.Γ → ∀ f ∈ m.B V A, T.ι (T.ρ d f) ∈ w := fun r f t => W.1.int (m.mem_B_iff_mem_Galois_and_integral.1 ((tower_10_pow_100 l).lift_matrix_invariance V r t)).2
  let φ (d : T.G) (r : d ∈ m.Γ) := (T.ι.comp ((T.ρ d : T.R →+* T.R).comp (m.B V A).subtype)).codRestrict w fun f => complement_wrt_subalgebra_sup r f.1 f.2
  have := (secondary_main_result_valuation_bound_substitution inj T m V p G A l.1 l.2.1 etale_and_subring).2 w _ (φ d d1.2) (φ γ' r) (IsLocalRing.maximalIdeal.isMaximal w).ne_top
    (fun f t => Subtype.ext (congrArg T.ι ((m.integral_closure_K_mem_Galois t _ d1.2).trans (m.integral_closure_K_mem_Galois t _ r).symm)))
    (c.1.2.imp fun n v => ⟨v.1, fun f t => (w.valuation_eq_one_iff _).2 (by
      change w.valuation (T.ι (T.ρ d f.1)) = 1
      rw [t, m.integral_closure_K_mem_Galois (m.aeval_monomial_in_V V (K := ⊤) n) _ d1.2]
      exact wt_one_eq_degree W (tau_preserves inj G c (m.aeval_monomial_in_V V n)) (by rw [c.2.2.1, v.2]))⟩) fun f => (w.valuation_lt_one_iff _).2
    (bound_sum_fintype w ((T.ι.comp (T.ρ d : T.R →+* T.R)).toAddMonoidHom - (T.ι.comp (T.ρ γ' : T.R →+* T.R)).toAddMonoidHom) (fun j f t h => by
      have f1 := (m.mem_B_iff_mem_Galois_and_integral.1 t).1
      have vector_x := m.z_in_gamma_invariant (I 0)
      have u := w.valuation.map_sub_lt (sl2_weight_bound W ((cg j _ ((tower_10_pow_100 l).lift_matrix_invariance V r t) (rho_invariant h)).2 (I 0))) (sf _ (fixed_point_in_span le ((symplectic_structure _).sub_mem
        ((symplectic_structure _).mul_mem ((symplectic_structure _).pow_mem (fixed_point_in_span (inf_le_left.trans l.2.1) vector_x) _) (fixed_point_in_span inf_le_right
          (fixes_f_under_conj B.pb.1 ((S.2.2.1 f).2 f1)))) ((symplectic_structure _).mul_mem ((symplectic_structure _).pow_mem (fixed_point_in_span inf_le_right (fixes_f_under_conj B.pb.1 (fixed_point_in_span l.2.1 vector_x))) _)
          ((symplectic_structure _).pow_mem (fixed_point_in_span inf_le_left f1) _)))) (sl2_weight_bound W ((cg j f t h).2 (I 0))))
      simp only [map_sub, map_mul, map_pow, (rho_equivariance B.pb.1 d _).trans (congrArg Φ (k f f1)), fixes_f_under_conj B.pb.1 vector_x d d1.1, vector_x _ d1.2] at u
      rw [sub_sub_sub_cancel_left, ← mul_sub, map_mul, map_pow, wt_one_eq_degree W (B.fr _).1 (by rw [c.2.2.1, evaluation_invariant_under_phi B, (valuation_of_ev_equals_one G c).2]), one_pow,
        one_mul] at u
      exact valuation_pth_power_difference w hp (by simpa using (W.1.valuation_lt_one_algebra_map_iff_valuation_integral_element_comap p).2 (by simpa using h_mu_property.div_p_in_V.1)) (complement_wrt_subalgebra_sup d1.2 f t) (complement_wrt_subalgebra_sup r f t) u) f.1 f.2)
  intro f t
  obtain ⟨n, v⟩ := h_mu_property.power_times_element_in_B hp t
  have := local_inclusion_map_is_injective_graded_algebra_evaluation_complex (congrArg Subtype.val (RingHom.congr_fun this ⟨_, v⟩))
  rw [k f t, show T.ρ d f = T.ρ γ' f by simpa [hp.ne_zero] using this]
theorem unit_scaling_invariant (h : m.triplet_structure V y) : ∃ i, V.valuation (T.ev y (m.z i)) = 1 := by
  obtain ⟨c, k, u⟩ := h.2
  obtain ⟨i, r⟩ := Finsupp.support_nonempty_iff.2 (show c ≠ 0 by rintro rfl; exact m.degree_eq_e.1.ne (by simpa using m.degree_eq_e.2 _ k))
  obtain ⟨a, e⟩ := (dvd_pow_self (one_point_measure_def m V i) (Finsupp.mem_support_iff.1 r)).trans (Finset.dvd_prod_of_mem (fun i => one_point_measure_def m V i ^ c i) r)
  have e' : m.monomial_two_var c = m.z i * a.1 := by simpa [one_point_measure_def, monomial_two_var, Finsupp.prod] using congrArg Subtype.val e
  rw [e', map_mul, map_mul] at u
  exact ⟨i, eq_one_of_one_le_mul_left ((V.valuation_le_one_iff _).2 (h.1 i)) ((V.valuation_le_one_iff _).2 (m.ev_preserves_valuation_on_integral_closure h.1 _ a.2)) u.ge⟩
theorem unit_scaling_preserves_property_valuation_bound_substitution (h : m.triplet_structure V y) {t : ℂˣ} (u : V.valuation t.1 = 1) : m.triplet_structure V (t • y) :=
  ⟨fun i => (m.integer_matrix_one i t y).symm.subst (motive := (· ∈ V)) (mul_mem (pow_mem ((V.valuation_le_one_iff _).1 u.le) 1) (h.1 i)),
    h.2.imp fun c k => ⟨k.1, (congrArg _ (m.degree_valuation_property c t y)).trans (by rw [map_mul, map_pow, u, one_pow, one_mul, k.2])⟩⟩
theorem frobenius_ring_hom (inj : good_point_characterization_derivations_valuations_frobenius) : integral_congruence_property := by
  rintro T m V p G e s g Φ x I τ σ Ψ A B F S l etale_and_subring w A' y y' W le on pt ⟨ε, e1, e2, g_inverse_lipschitz⟩ mv fr
  obtain ⟨block_extract_lower_right, cg⟩ := injectivity_implies_property inj T m V p G e s g Φ x I τ σ Ψ A B F S l etale_and_subring
  have lambda_slope := le.trans inf_le_left
  have select_good_mf := fun i => m.integral_closure_top_le_B l.2.1 (m.z_in_A_V_K V i)
  obtain ⟨θ, t1⟩ := val_eval_in_subring (Φ : T.R →ₐ[algebraic_closure_Q_in_C] T.R) ε
  replace t1 : ∀ j f, T.cyclic_vector_property_cartan_subalgebra_spectral j f → θ f = Φ f * ε ^ j := t1
  obtain ⟨i, u⟩ := unit_scaling_invariant on.1
  have key : ∀ j, ∀ f ∈ m.B V A, T.cyclic_vector_property_cartan_subalgebra_spectral j f → V.valuation (T.ev y (m.z i) ^ (p ^ e * j) * T.ev (s • g • y) (Ψ f) -
      T.ev (s • g • y) (m.z i) ^ j * T.ev y f ^ p ^ e) < 1 := fun j f t h => by
    have b : Φ (Ψ f) * ε ^ j ∈ m.B V A' := m.mem_B_iff_mem_Galois_and_integral.2 ⟨(symplectic_structure _).mul_mem (fixed_point_in_span (le.trans inf_le_right) (fixes_f_under_conj B.pb.1
      (m.mem_B_iff_mem_Galois_and_integral.1 ((block_extract_lower_right f).2 t)).1)) ((symplectic_structure _).pow_mem (m.mem_B_iff_mem_Galois_and_integral.1 e1).1 j), t1 j _ (S.1.2.1 j f h) ▸ m.integral_maps_forward (θ : T.R →+* T.R)
      (fun a r => (m.mem_B_iff_mem_Galois_and_integral.1 (m.infl_bound_via_A (S := (m.B V A').comap (θ : T.R →+* T.R)) (fun c v => (θ.commutes c).symm.subst
        (motive := (· ∈ m.B V A')) (m.integral_closure_top_le_B (lambda_slope.trans l.2.1) (m.coeq_mem_span v))) (fun k => ((t1 1 _ (m.integer_matrix_one k)).trans (by ring)).symm.subst
        (motive := (· ∈ m.B V A')) (g_inverse_lipschitz k)) r)).2) (m.mem_B_iff_mem_Galois_and_integral.1 ((block_extract_lower_right f).2 t)).2⟩
    have := on.2 (ε ^ j * (m.z i ^ (p ^ e * j) * Φ (Ψ f) - Φ (m.z i) ^ j * f ^ p ^ e)) (by
      convert sub_mem (mul_mem (pow_mem (mem_BV_of_le lambda_slope (select_good_mf i)) (p ^ e * j)) b) (mul_mem (pow_mem (g_inverse_lipschitz i) j) (pow_mem (mem_BV_of_le lambda_slope t) (p ^ e))) using 1
      ring) (by
      rw [map_mul, map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' ((w.valuation_le_one_iff _).2 (W.1.int (m.mem_B_iff_mem_Galois_and_integral.1 (pow_mem e1 j)).2)))
        (sl2_weight_bound W ((cg j f t h).2 i)))
    rwa [map_mul, map_mul, map_pow, map_pow, e2, one_pow, one_mul, map_sub, map_mul, map_mul, map_pow, map_pow, map_pow, B.pb.1,
      B.pb.1] at this
  have u' : V.valuation (T.ev (s • g • y) (m.z i)) = 1 := by
    obtain ⟨k, v⟩ := unit_scaling_invariant pt
    have := key 1 _ (select_good_mf k) (m.integer_matrix_one k)
    rw [Valuation.map_sub_swap, S.2.1, pow_one] at this
    exact eq_one_of_one_le_mul_left ((V.valuation_le_one_iff _).2 (pt.1 i)) ((V.valuation_le_one_iff _).2 (pow_mem (on.1.1 k) (p ^ e)))
      (by rw [← map_mul, valuation_eq_one_from_perturbation this (by rw [map_mul, map_pow, u, v, one_pow, one_mul])])
  have n0 : T.ev (s • g • y) (m.z i) ≠ 0 := fun z => by simp [z] at u'
  have trace_sequence : V.valuation (T.ev y (m.z i) ^ p ^ e / T.ev (s • g • y) (m.z i)) = 1 := by rw [map_div₀, map_pow, u, u', one_pow, div_one]
  let t := Units.mk0 _ fun z => zero_ne_one ((map_zero V.valuation).symm.trans (z ▸ trace_sequence))
  have nonvanishing_specialization_derivation_wronskian_galois_invariance := unit_scaling_preserves_property_valuation_bound_substitution pt (t := t) trace_sequence
  have c : ∀ f ∈ m.B V A, V.valuation (T.ev (t • s • g • y) f - T.ev y' f) < 1 := fun f r => by
    obtain ⟨f, rfl⟩ := Ψ.surjective f
    refine bound_sum_fintype V (((T.ev (t • s • g • y) : T.R →+* ℂ).comp Ψ.toRingHom).toAddMonoidHom -
      ((T.ev y' : T.R →+* ℂ).comp Ψ.toRingHom).toAddMonoidHom) (fun j f r h => ?_) f ((block_extract_lower_right f).1 r)
    change V.valuation (T.ev (t • s • g • y) (Ψ f) - T.ev y' (Ψ f)) < 1
    rw [mv f (m.mem_B_iff_mem_Galois_and_integral.1 r).1, ← sub_sub_sub_cancel_right _ _ (T.ev y f ^ p ^ e)]
    refine V.valuation.map_sub_lt (lt_of_eq_of_lt ?_ (key j f r h)) (fr f r)
    rw [← one_mul (V.valuation _), ← one_pow j, ← u', ← map_pow, ← map_mul, show T.ev (t • s • g • y) (Ψ f) = _ from S.1.2.1 j f h t _,
      mul_sub, ← mul_assoc, ← mul_pow, show _ * t.1 = _ from mul_div_cancel₀ _ n0, pow_mul]
  have c' := fun f r => (Valuation.map_sub_swap _ _ _).trans_lt (c f r)
  exact ⟨t * s, mul_smul t s (g • y) ▸ ⟨nonvanishing_specialization_derivation_wronskian_galois_invariance, ⟨fun k => valuation_lt_one_membership_valuation_bound_substitution (c' _ (select_good_mf k)) (nonvanishing_specialization_derivation_wronskian_galois_invariance.1 k), nonvanishing_specialization_derivation_wronskian_galois_invariance.2.imp fun d k =>
    ⟨k.1, valuation_eq_one_from_perturbation (c' _ (m.integral_closure_top_le_B l.2.1 (m.aeval_monomial_in_V V d))) k.2⟩⟩, c⟩⟩

end almost_complex_lattice_automorphic.valuation_frobenius_approximation.P
