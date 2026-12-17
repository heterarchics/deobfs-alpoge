import Proofs.adic_density_averaging

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.is_axiomatic_p_adic_lfun.p_adic_density_averaging
open Filter Topology Finset
variable {p : ℕ} [Fact p.Prime] {S : full_setup_structure p} {ζ : ℕ → S.Λ} {A : Subalgebra ℚ_[p] S.Λ}
theorem dense_approximation_in_subalgebra (T : S.hypotheses_structure_linearization_hypotheses ζ A) (bounded_of_succ : valuation_divisibility_property_bounded_integer_matrix_constructions p) {B : Subalgebra ℚ_[p] S.Λ} (bound_iterated : A ≤ B) (k_leq_R_bound : ∀ j, ζ j ∈ B) (card_le_two_pow_T : ∀ g, ∀ y ∈ B, S.a g y ∈ B)
    {x : S.Λ} (f : S.symplectic_structure ⊤ x) {ε : ℝ} (e : 0 < ε) : ∃ y ∈ B, S.symplectic_structure ⊤ y ∧ ‖x - y‖ ≤ ε := by
  classical
  have hp : p.Prime := Fact.out
  have ex : ∃ j : ℕ, ∃ g, ‖S.z g‖ < 1 ∧ (p : ℝ) ^ (-j : ℤ) ≤ ‖S.z g‖ := by
    obtain ⟨N, n, -⟩ := T.Z_F_family 1 one_pos
    obtain ⟨δ, d0, s⟩ := (T.top_divides_y0 N n).2.2.2
    obtain ⟨j, hj⟩ := PadicInt.exists_pow_neg_lt p (lt_min d0 one_pos)
    have q : ‖(p : ℤ_[p]) ^ j‖ = (p : ℝ) ^ (-j : ℤ) := PadicInt.norm_p_pow j
    obtain ⟨g, -, c⟩ := s (Units.oneSub _ (q.trans_lt (hj.trans_le (min_le_right _ _)))) (by
      rw [Units.val_oneSub, sub_sub_cancel_left, norm_neg, q]; exact (hj.trans_le (min_le_left _ _)).le)
    have : ‖S.z g‖ = (p : ℝ) ^ (-j : ℤ) := by
      change ‖(S.χ g).1 - 1‖ = _
      rw [c, Units.val_oneSub, sub_sub_cancel_left, norm_neg, q]
    exact ⟨j, g, this.trans_lt (hj.trans_le (min_le_right _ _)), this.ge⟩
  obtain ⟨γ, integer_matrix_one, total_scale⟩ := Nat.find_spec ex
  have max_bound_bounded_arithmetic_instances_3_2 : ∀ g, ‖S.z g‖ < 1 → ‖S.z g‖ ≤ ‖S.z γ‖ := fun g h => le_trans ((Padic.norm_le_pow_iff_norm_lt_pow_add_one _ _).2 (by
    cases k : Nat.find ex with
    | zero => simpa using h.trans poly_q_is
    | succ j => simpa using not_le.1 fun w => Nat.find_min ex (k ▸ j.lt_succ_self) ⟨g, h, w⟩)) total_scale
  have z0 : S.χ γ ≠ 1 := fun h => (zpow_pos zeta_eval_pair _).not_ge (total_scale.trans_eq (by simp [full_setup_structure.z, h]))
  have q : (1 : ℝ) ≤ p * p ^ 2 := one_le_mul_of_one_le_of_one_le poly_q_is.le (one_le_pow₀ poly_q_is.le)
  obtain ⟨x', a, f', d⟩ := exp_ad_in_closure T (fun g _ => f g trivial) (div_pos e (one_pos.trans_le q))
  obtain ⟨y, b, c⟩ := Z_satisfies_relation T bounded_of_succ integer_matrix_one z0 a f' (le_of_eq_of_le (congrArg norm (by rw [map_sub, f γ trivial]; ring))
    (norm_sub_le_max d ((T.iso γ _).trans_le d)))
  rw [← mul_assoc, mul_div_cancel₀ _ (one_pos.trans_le q).ne'] at b
  have yb : x' - y ∈ B := sub_mem (bound_iterated a) ((AddSubgroup.closure_le B.toSubring.toAddSubgroup).2
    (by rintro _ ⟨c, a, j, i, -, -, rfl⟩; exact B.mul_mem (bound_iterated a) (pow_mem (k_leq_R_bound j) i)) b)
  let φ : S.G →* (ZMod p)ˣ := (Units.map (PadicInt.toZMod (p := p)).toMonoidHom).comp S.χ
  have k : S.symplectic_structure φ.ker (x' - y) := fun g u => span_implies T bounded_of_succ integer_matrix_one z0 (.inr rfl) trivial
    (fun h v => by rw [map_sub, f' h v.2, theta_function_properties_trace_identities_and_valuation_bounds.of_lb_and (curry_uncurry_identity T e.le b).1 h v.2]) c trivial (max_bound_bounded_arithmetic_instances_3_2 g (by
      change ‖(S.χ g).1 - 1‖ < 1
      rw [← PadicInt.mem_nonunits, ← IsLocalRing.mem_maximalIdeal, ← PadicInt.ker_toZMod, RingHom.mem_ker, map_sub, map_one, sub_eq_zero]
      exact congrArg Units.val (MonoidHom.mem_ker.1 u)))
  have d' : ‖x - (x' - y)‖ ≤ ε := le_of_eq_of_le (congrArg norm (by ring))
    (norm_sub_le_max (d.trans (div_le_self e.le q)) ((norm_neg y).trans_le (curry_uncurry_identity T e.le b).2.1))
  generalize x' - y = w at yb k d'
  letI := Fintype.ofFinite (S.G ⧸ φ.ker)
  have m : ‖(Fintype.card (S.G ⧸ φ.ker) : ℚ_[p])‖ = 1 := Padic.norm_natCast_eq_one_iff.2 (hp.coprime_iff_not_dvd.2 fun h =>
    (Nat.le_of_dvd Fintype.card_pos h).not_gt ((Fintype.card_le_of_injective _ (QuotientGroup.kerLift_injective φ)).trans_lt
      (by rw [ZMod.card_units]; exact Nat.sub_lt hp.pos one_pos)))
  refine ⟨(Fintype.card (S.G ⧸ φ.ker) : ℚ_[p])⁻¹ • ∑ c : S.G ⧸ φ.ker, S.a c.out w, B.smul_mem (sum_mem fun c _ => card_le_two_pow_T _ _ yb) _,
    fun g _ => ?_, ?_⟩
  · rw [map_smul, map_sum]
    refine congrArg _ (Fintype.sum_equiv (MulAction.toPerm g) _ _ fun c => ?_)
    obtain ⟨n, e⟩ := QuotientGroup.mk_out_eq_mul φ.ker (g • c.out)
    rw [MulAction.toPerm_apply, ← MulAction.Quotient.mk_smul_out, e, abs_bound, k _ n.2, smul_eq_mul, abs_bound]
  · rw [← inv_smul_smul₀ (norm_ne_zero_iff.1 (m ▸ one_ne_zero)) x, ← smul_sub, norm_smul, norm_inv, m, inv_one, one_mul,
      Nat.cast_smul_eq_nsmul, ← card_univ, ← sum_const, ← sum_sub_distrib]
    exact finite_sum_in_subring e.le fun c => by rw [← f c.out trivial, ← map_sub, T.iso]; exact d'

open p_adic_galois_framework in
theorem hausdorff_completeness_eta (u : p_adic_field_data p) {a : ℂ} (h : ∀ ε : ℝ, 0 < ε → ∃ b ∈ u.K, u.v.ν (a - b) ≤ ε) : a ∈ u.K := by
  have t := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2⁻¹ : ℝ)) (by norm_num) (by norm_num)
  choose b m d using fun n : ℕ => h (2⁻¹ ^ n) (by positivity)
  have t1 := squeeze_zero (fun n => u.v.ν.nonneg _) d t
  have t2 := ((tendsto_add_atTop_iff_nat 1).2 t1).add t1
  rw [add_zero] at t2
  obtain ⟨c, c1, c2⟩ := u.exists_compl_x b (squeeze_zero (fun _ => u.v.ν.nonneg _) (fun n => (u.v.ν.sub_le _ a _).trans_eq
    (by rw [u.v.ν.map_sub])) t2)
  have sum_bounded_by_next_growth := t1.add c1
  rw [add_zero] at sum_bounded_by_next_growth
  rw [sub_eq_zero.1 (u.v.ν.eq_zero.1 ((ge_of_tendsto' sum_bounded_by_next_growth fun n => u.v.ν.sub_le a (b n) c).antisymm
    (u.v.ν.nonneg _)))]
  exact c2 m
theorem group_action_fixes_z (K : Subfield ℂ) {a : ℂ} (h : IsAlgebraic K a) (f : ∀ σ : ℂ ≃+* ℂ, (∀ x ∈ K, σ x = x) → σ a = a) : a ∈ K := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis K ℂ
  let F := IntermediateField.adjoin K (Set.range ((↑) : s → ℂ))
  haveI : Algebra.IsAlgebraic F ℂ := hs.isAlgebraic_field
  haveI : IsAlgClosure F ℂ := ⟨inferInstance, inferInstance⟩
  obtain ⟨x, rfl⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := F) a).2 fun σ => f σ.toRingEquiv fun x u =>
    σ.commutes (algebraMap K F ⟨x, u⟩)
  have i : IsIntegral K (hs.1.aevalEquivField.symm x) :=
    ((isAlgebraic_algebraMap_iff (algebraMap F ℂ).injective).1 h).isIntegral.map hs.1.aevalEquivField.symm.toAlgHom
  obtain ⟨P, hP⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral (R := MvPolynomial s K) i.tower_top
  have j : IsAlgebraic K P := (isAlgebraic_algebraMap_iff (IsFractionRing.injective _ _)).1 (hP ▸ i.isAlgebraic)
  obtain ⟨c, rfl⟩ : P ∈ Set.range (algebraMap K (MvPolynomial s K)) := by
    rcases eq_or_ne P 0 with rfl | z
    · exact ⟨0, map_zero _⟩
    obtain ⟨c, -, e⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.1 (j.isIntegral.isUnit z)
    exact ⟨c, e.symm⟩
  rw [← IsScalarTower.algebraMap_apply, AlgEquiv.eq_symm_apply, AlgEquiv.commutes] at hP
  exact hP ▸ c.2

theorem stratified_image_dimension_bound (theta_log_map : p_adic_convergence_property) (shifted_finsupp_construction : torus_fourier_theta_series) (fl : bounded_set_finiteness) : p_adic_galois_framework.is_p_adic_int_cond := fun p _ u a h2 => by
  have hp : p.Prime := Fact.out
  refine ⟨fun f => hausdorff_completeness_eta u fun ε e => ?_, fun m f => ?_⟩
  · obtain ⟨S, ι, k, ζ, A, M, T, al⟩ := fl p u h2
    have bilinear_form_g_invariance : ∀ g, k g ∈ u.G ∅ := fun g => M.p_adic_main_theorem.2.1 ▸ ⟨g, rfl⟩
    let B : Subalgebra ℚ_[p] S.Λ := ⟨((integralClosure u.K ℂ).toSubring.map ι.toRingHom).toSubsemiring, fun c =>
      ⟨_, isIntegral_algebraMap (x := (⟨_, (u.hj c).1⟩ : u.K)), (M.cp.2.2 c).symm⟩⟩
    obtain ⟨_, ⟨y, i, rfl⟩, f', d⟩ := dense_approximation_in_subalgebra T (den theta_log_map h2) (B := B) (x := ι a)
      (fun x v => ⟨ι.symm x, (al _ (by simpa using v)).isIntegral, ι.apply_symm_apply x⟩)
      (fun j => ⟨ι.symm (ζ j), IsIntegral.of_pow (pow_pos hp.pos j) (by
        rw [← map_pow, show ζ j ^ p ^ j = 1 by simpa [T.scaling_factor_existence.1] using over_implies T j 0, map_one]; exact isIntegral_one), ι.apply_symm_apply _⟩)
      (fun g _ ⟨y, i, e⟩ => ⟨k g y, IsIntegral.map (R := u.K) (⟨(k g).toRingHom, fun c => (bilinear_form_g_invariance g).2.1 c c.2⟩ : ℂ →ₐ[u.K] ℂ) i,
        e ▸ ((M.p_adic_main_theorem.2.2 g).2 y).symm⟩) (fun g _ => by rw [(M.p_adic_main_theorem.2.2 g).2, f _ (bilinear_form_g_invariance g)]) e
    refine ⟨y, group_action_fixes_z _ (IsIntegral.isAlgebraic i) fun σ s => ?_, by rw [← M.cp.2.1, map_sub]; exact d⟩
    obtain ⟨τ, t1, t2⟩ := (shifted_finsupp_construction p u).1 σ s
    obtain ⟨g, rfl⟩ := M.p_adic_main_theorem.2.1.ge t1
    exact (t2 y (IsIntegral.isAlgebraic i)).symm.trans (ι.injective (((M.p_adic_main_theorem.2.2 g).2 y).symm.trans (f' g trivial)))
  · have p_is_nonunit : u.v.ν p = (p : ℝ)⁻¹ := u.v.hp.2
    have pc : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
    have st : ∀ b ∈ u.K, u.v.σ b = b → u.v.ν b ≤ 1 → ∃ n : ℕ, u.v.ν ((b - n) / p) ≤ 1 := fun b m f l => by
      obtain ⟨Q, e⟩ : (p : Polynomial ℤ) ∣ ∏ i : ZMod p, (Polynomial.X - Polynomial.C (i.val : ℤ)) - (Polynomial.X ^ p - Polynomial.X) := by
        rw [← map_natCast Polynomial.C, Polynomial.C_dvd_iff_dvd_coeff]
        refine fun n => (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 ((Polynomial.coeff_map (Int.castRingHom (ZMod p)) n).symm.trans
          ((congrArg (Polynomial.coeff · n) (?_ : _ = (0 : Polynomial (ZMod p)))).trans (Polynomial.coeff_zero n)))
        have := Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq (Polynomial.monic_X_pow_sub (n := p)
          (p := (Polynomial.X : Polynomial (ZMod p))) (by simpa using hp.one_lt)) (by
            rw [FiniteField.X_pow_card_sub_X_natDegree_eq _ hp.one_lt]
            simpa using congrArg Multiset.card (FiniteField.roots_X_pow_card_sub_X (ZMod p)))
        rw [show (Polynomial.X ^ p - Polynomial.X : Polynomial (ZMod p)).roots = univ.val by
          simpa using FiniteField.roots_X_pow_card_sub_X (ZMod p)] at this
        simp only [Polynomial.map_prod, sub_eq_zero, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, Polynomial.map_pow]
        exact (prod_congr rfl fun i _ => by rw [map_natCast (Int.castRingHom (ZMod p)), ZMod.natCast_zmod_val]).trans this
      have q : ∀ Q : Polynomial ℤ, u.v.ν (Polynomial.aeval b Q) ≤ 1 := fun Q => Q.induction_on'
        (fun _ _ a c => by rw [map_add]; exact (u.v.le_add_dup _ _).trans (max_le a c)) fun n z => by
          rw [Polynomial.aeval_monomial, map_mul, map_pow]
          exact mul_le_one₀ (IsNonarchimedean.apply_intCast_le_one (by simp) u.v.ν.map_one u.v.ν.map_neg u.v.le_add_dup) (by positivity) (pow_le_one₀ (u.v.ν.nonneg _) l)
      have e' := congrArg (Polynomial.aeval b) e
      simp only [map_sub, map_prod, map_mul, map_pow, map_natCast, Polynomial.aeval_X, sub_eq_iff_eq_add] at e'
      obtain ⟨i, hi⟩ : ∃ i : ZMod p, u.v.ν (b - i.val) < 1 := by
        by_contra! z
        refine (prod_induction (s := univ) (fun i : ZMod p => u.v.ν (b - i.val)) (1 ≤ ·)
          (fun _ _ => one_le_mul_of_one_le_of_one_le) le_rfl fun i _ => z i).not_gt ?_
        rw [← map_prod, e']
        refine (u.v.le_add_dup _ _).trans_lt (max_lt ?_ (by rw [u.v.ν.map_sub]; simpa only [f] using (u.v.fr b).2 l))
        rw [map_mul, p_is_nonunit]
        exact mul_lt_one_of_nonneg_of_lt_one_left (by positivity) (inv_lt_one_of_one_lt₀ poly_q_is) (q Q)
      exact ⟨_, by rw [map_div₀, p_is_nonunit, div_le_one (inv_pos.2 zeta_eval_pair)]; exact u.div_p_in_V.1 _ (sub_mem m (natCast_mem _ _)) hi⟩
    obtain ⟨s, hs⟩ := pow_unbounded_of_one_lt (u.v.ν a) (poly_q_is (p := p))
    have ap : ∀ n : ℕ, ∃ c : ℚ, u.v.ν ((a - c) * p ^ s / p ^ n) ≤ 1 := fun n => by
      induction n with
      | zero => exact ⟨0, by simpa [p_is_nonunit, ← div_eq_mul_inv, div_le_one (pow_pos (zeta_eval_pair (p := p)) s)] using hs.le⟩
      | succ n ih =>
        obtain ⟨c, l⟩ := ih
        obtain ⟨t, l'⟩ := st _ (div_mem (mul_mem (sub_mem m (SubfieldClass.ratCast_mem _ c)) (pow_mem (natCast_mem _ _) _))
          (pow_mem (natCast_mem _ _) _)) (by simp [f]) l
        exact ⟨c + t * p ^ n / p ^ s, le_of_eq_of_le (congrArg _ (by push_cast; field_simp; ring)) l'⟩
    choose c l using ap
    have l' : ∀ n, u.v.ν (a - u.j (c n)) ≤ p ^ s * (p : ℝ)⁻¹ ^ n := fun n => by
      have := l n
      rwa [map_div₀, map_mul, map_pow, map_pow, p_is_nonunit, div_le_one (pow_pos (inv_pos.2 zeta_eval_pair) _), inv_pow, mul_inv_le_iff₀' (pow_pos zeta_eval_pair _),
        ← map_ratCast u.j] at this
    have t1 := squeeze_zero (fun n => u.v.ν.nonneg _) l' (by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_pos.2 zeta_eval_pair).le (inv_lt_one_of_one_lt₀ (poly_q_is (p := p)))).const_mul ((p : ℝ) ^ s))
    obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric (f := fun n => (c n : ℚ_[p])) (p : ℝ)⁻¹ (p ^ s)
      (inv_lt_one_of_one_lt₀ poly_q_is) fun n => by
        rw [dist_eq_norm, ← (u.hj _).2, map_sub, ← sub_add_sub_cancel _ a]
        exact (u.v.le_add_dup _ _).trans (max_le ((u.v.ν.map_sub _ _).trans_le (l' n)) ((l' _).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one (inv_pos.2 zeta_eval_pair).le (inv_le_one_of_one_le₀ poly_q_is.le) n.le_succ) (by positivity)))))
    have sum_bounded_by_next_growth := t1.add (tendsto_iff_norm_sub_tendsto_zero.1 hx)
    rw [add_zero] at sum_bounded_by_next_growth
    exact ⟨x, (sub_eq_zero.1 (u.v.ν.eq_zero.1 ((ge_of_tendsto' sum_bounded_by_next_growth
      fun n => (u.v.ν.sub_le a (u.j (c n)) _).trans_eq (by rw [← map_sub, (u.hj _).2])).antisymm (u.v.ν.nonneg _)))).symm⟩

end almost_complex_lattice_automorphic.is_axiomatic_p_adic_lfun.p_adic_density_averaging
