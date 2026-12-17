import Mathlib
import Proofs.normalized_log_height_2
import Proofs.j_invariant_hecke_relation
import Proofs.analytic_foundation_beta
import Proofs.prime_ideal_transcendence
import Proofs.finite_special_pairs
import Proofs.ideal_transcendence_geometry
import Proofs.ideal_zero_locus_geometry
import Proofs.hilbert_irreducibility_height_bounds

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ideal_geometry_conjectures.height_diophantine_ideal_bounds.prime_ideal_factorization_finiteness

open MvPolynomial

noncomputable section

theorem krull_dim_bound_transcendence_degree {K : Type} [Field K] {σ : Type} [Finite σ] (p : Ideal (MvPolynomial σ K))
    (hp : p.IsPrime) (hdim : ringKrullDim (MvPolynomial σ K ⧸ p) ≤ 1) :
    Algebra.trdeg K (MvPolynomial σ K ⧸ p) ≤ 1 := by
  have := hp
  have : IsDomain (MvPolynomial σ K ⧸ p) := Ideal.Quotient.isDomain p
  have : Ring.KrullDimLE 1 (MvPolynomial σ K ⧸ p) :=
    Ring.krullDimLE_iff.mpr (by exact_mod_cast hdim)
  obtain ⟨s, g, hinj, hint⟩ := exists_integral_inj_algHom_of_fg K (MvPolynomial σ K ⧸ p)
  let _ : Algebra (MvPolynomial (Fin s) K) (MvPolynomial σ K ⧸ p) := g.toRingHom.toAlgebra
  letI : SMul (MvPolynomial (Fin s) K) (MvPolynomial σ K ⧸ p) := Algebra.toSMul
  have : IsScalarTower K (MvPolynomial (Fin s) K) (MvPolynomial σ K ⧸ p) :=
    IsScalarTower.of_algebraMap_eq (fun r => (g.commutes r).symm)
  have : Algebra.IsIntegral (MvPolynomial (Fin s) K) (MvPolynomial σ K ⧸ p) :=
    ⟨fun x => hint x⟩
  have : FaithfulSMul (MvPolynomial (Fin s) K) (MvPolynomial σ K ⧸ p) :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 hinj
  have hs : s ≤ 1 := by
    by_contra hs
    push Not at hs
    let i0 : Fin s := ⟨0, by omega⟩
    let choice_I2_lower_bound : Fin s := ⟨1, hs⟩
    have height_zero_one_bound : choice_I2_lower_bound ≠ i0 := by simp [i0, choice_I2_lower_bound, Fin.ext_iff]
    let eval_alg_hom : MvPolynomial (Fin s) K →ₐ[K] MvPolynomial (Fin s) K := aeval (Function.update X i0 0)
    let alg_hom_def : MvPolynomial (Fin s) K →ₐ[K] MvPolynomial (Fin s) K :=
      aeval (Function.update (Function.update X i0 0) choice_I2_lower_bound 0)
    have hcomp : alg_hom_def = alg_hom_def.comp eval_alg_hom := by
      apply MvPolynomial.algHom_ext
      intro j
      by_cases hj : j = i0
      · subst hj
        simp [eval_alg_hom, alg_hom_def, Function.update_apply]
      · simp [eval_alg_hom, alg_hom_def, Function.update_apply, hj]
    have hle : RingHom.ker eval_alg_hom ≤ RingHom.ker alg_hom_def := by
      intro f hf
      rw [RingHom.mem_ker] at hf ⊢
      rw [hcomp, AlgHom.comp_apply, hf, map_zero]
    have kernel_nonzero : RingHom.ker eval_alg_hom ≠ RingHom.ker alg_hom_def := by
      intro h
      have h2 : X choice_I2_lower_bound ∈ RingHom.ker alg_hom_def := by
        rw [RingHom.mem_ker]
        simp [alg_hom_def]
      rw [← h, RingHom.mem_ker] at h2
      simp [eval_alg_hom, height_zero_one_bound] at h2
    have hbot : RingHom.ker eval_alg_hom ≠ ⊥ := by
      intro h
      have h1 : X i0 ∈ RingHom.ker eval_alg_hom := by
        rw [RingHom.mem_ker]
        simp [eval_alg_hom]
      rw [h, Ideal.mem_bot] at h1
      exact X_ne_zero i0 h1
    have := RingHom.ker_isPrime eval_alg_hom
    have hc0 : (⊥ : Ideal (MvPolynomial σ K ⧸ p)).under (MvPolynomial (Fin s) K) = ⊥ := by
      rw [Ideal.under_def]; exact Ideal.comap_bot_of_injective _ hinj
    obtain ⟨Q, -, hQ, one_minus_eps_commutes_with_ad⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (RingHom.ker eval_alg_hom)
      (⊥ : Ideal (MvPolynomial σ K ⧸ p)) (by rw [hc0]; exact bot_le)
    have h_q_ne_bot : Q ≠ ⊥ := by
      intro h
      rw [h, hc0] at one_minus_eps_commutes_with_ad
      exact hbot one_minus_eps_commutes_with_ad.symm
    have := hQ.isMaximal_of_ne_bot h_q_ne_bot
    have hm := Ideal.isMaximal_under_of_isIntegral_of_isMaximal (R := MvPolynomial (Fin s) K) Q
    rw [one_minus_eps_commutes_with_ad] at hm
    exact kernel_nonzero (hm.eq_of_le (RingHom.ker_isPrime alg_hom_def).ne_top hle)
  have pred_trace := trdeg_add_eq K (MvPolynomial (Fin s) K) (A := MvPolynomial σ K ⧸ p)
  rw [MvPolynomial.trdeg_of_isDomain, trdeg_eq_zero, add_zero] at pred_trace
  rw [← pred_trace]
  simp only [Cardinal.mk_fin, Cardinal.lift_id]
  exact_mod_cast hs

theorem aeval_tower_eval2_commute {K R : Type} [Field K] [CommRing R] [Algebra K R] (a y : R)
    (H : Polynomial (Polynomial K)) :
    Polynomial.aevalTower (Polynomial.aeval (R := K) a) y H =
      H.eval₂ (Polynomial.eval₂RingHom (algebraMap K R) a) y := by
  have h : ((Polynomial.aeval (R := K) a : Polynomial K →ₐ[K] R) : Polynomial K →+* R) =
      Polynomial.eval₂RingHom (algebraMap K R) a := by
    apply Polynomial.ringHom_ext
    · intro b
      simp
    · simp
  show H.eval₂ ((Polynomial.aeval (R := K) a : Polynomial K →ₐ[K] R) : Polynomial K →+* R) y = _
  rw [h]

theorem exists_nonzero_poly_in_ideal {K : Type} [Field K] {σ : Type} (p : Ideal (MvPolynomial σ K))
    (pred_trace : Algebra.trdeg K (MvPolynomial σ K ⧸ p) ≤ 1) (v : σ) (F : MvPolynomial σ K) :
    ∃ H : Polynomial (Polynomial K), H ≠ 0 ∧
      H.eval₂ (Polynomial.eval₂RingHom (algebraMap K (MvPolynomial σ K)) (X v)) F ∈ p := by
  by_contra hcon
  push Not at hcon
  let ψ := (Ideal.Quotient.mkₐ K p).comp
    (Polynomial.aevalTower (Polynomial.aeval (R := K) (X v : MvPolynomial σ K)) F)
  have hinj : Function.Injective ψ := by
    rw [injective_iff_map_eq_zero]
    intro P hP
    by_contra kernel_nonzero
    apply hcon P kernel_nonzero
    have h : Ideal.Quotient.mk p (Polynomial.aevalTower
        (Polynomial.aeval (R := K) (X v : MvPolynomial σ K)) F P) = 0 := hP
    rw [← aeval_tower_eval2_commute]
    exact Ideal.Quotient.eq_zero_iff_mem.1 h
  have h2 := trdeg_le_of_injective ψ hinj
  rw [abc_analytic_foundation.E.prime_ideals_and_tower_evaluation.trdeg_polynomial_polynomial_eq_two] at h2
  have h3 := h2.trans pred_trace
  norm_num at h3

theorem prime_ideal_eval_factorization {K R : Type} [Field K] [CommRing R] (p : Ideal R) (hp : p.IsPrime)
    (φ : Polynomial K →+* R) (F : R) (hF : F ∉ p) :
    ∀ (d : ℕ) (H : Polynomial (Polynomial K)), H.natDegree = d → H ≠ 0 → H.eval₂ φ F ∈ p →
      ∃ (w : Polynomial K) (G : Polynomial (Polynomial K)), w ≠ 0 ∧ φ w + F * G.eval₂ φ F ∈ p := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro H hd hH hmem
    have hsplit : H.eval₂ φ F = F * H.divX.eval₂ φ F + φ (H.coeff 0) := by
      conv_lhs => rw [← Polynomial.X_mul_divX_add H]
      simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_X,
        Polynomial.eval₂_C]
    by_cases h0 : H.coeff 0 = 0
    · have log_height_division_bound : H.divX ≠ 0 := by
        intro h
        rw [Polynomial.divX_eq_zero_iff, h0, map_zero] at h
        exact hH h
      have tau_maps_into_o : H.divX.eval₂ φ F ∈ p := by
        rw [hsplit, h0, map_zero, add_zero] at hmem
        exact (hp.mem_or_mem hmem).resolve_left hF
      have total_coeff_degree : H.divX.natDegree < d := by
        rw [Polynomial.natDegree_divX_eq_natDegree_tsub_one, ← hd]
        have hpos : 0 < H.natDegree := by
          by_contra hz
          push Not at hz
          have hc := Polynomial.eq_C_of_natDegree_eq_zero (p := H) (by omega)
          rw [h0, map_zero] at hc
          exact hH hc
        omega
      exact ih _ total_coeff_degree H.divX rfl log_height_division_bound tau_maps_into_o
    · refine ⟨H.coeff 0, H.divX, h0, ?_⟩
      rw [hsplit] at hmem
      rwa [add_comm] at hmem

theorem mv_prime_ideal_trdeg_le_one_factorization {K : Type} [Field K] {σ : Type} (p : Ideal (MvPolynomial σ K)) (hp : p.IsPrime)
    (pred_trace : Algebra.trdeg K (MvPolynomial σ K ⧸ p) ≤ 1) (v : σ) (F : MvPolynomial σ K)
    (hF : F ∉ p) :
    ∃ (w : Polynomial K) (G : Polynomial (Polynomial K)), w ≠ 0 ∧
      Polynomial.aeval (X v : MvPolynomial σ K) w +
        F * G.eval₂ (Polynomial.eval₂RingHom (algebraMap K (MvPolynomial σ K)) (X v)) F ∈ p := by
  obtain ⟨H, hH, hmem⟩ := exists_nonzero_poly_in_ideal p pred_trace v F
  obtain ⟨w, G, hw, hG⟩ := prime_ideal_eval_factorization p hp _ F hF _ H rfl hH hmem
  refine ⟨w, G, hw, ?_⟩
  rw [Polynomial.aeval_def]
  exact hG

theorem eval_eval_map_commute_prime_ideal_factorization_finiteness {K S : Type} [Field K] [CommRing S] [Algebra K S]
    (P : Polynomial (Polynomial K)) (a y : S) :
    Polynomial.evalEval a y (P.map (Polynomial.mapRingHom (algebraMap K S))) =
      P.eval₂ (Polynomial.eval₂RingHom (algebraMap K S) a) y := by
  have hc : (Polynomial.evalRingHom a).comp (Polynomial.mapRingHom (algebraMap K S)) =
      Polynomial.eval₂RingHom (algebraMap K S) a := by
    apply Polynomial.ringHom_ext
    · intro b
      simp
    · simp
  unfold Polynomial.evalEval
  rw [Polynomial.eval_map]
  have h2 := Polynomial.hom_eval₂ P (Polynomial.mapRingHom (algebraMap K S))
    (Polynomial.evalRingHom a) (Polynomial.C y)
  rw [Polynomial.coe_evalRingHom] at h2
  rw [h2, hc]
  simp

theorem rank_preserving_extension_main_result : ideal_geometry_conjectures.height_diophantine_ideal_bounds.rank_preserving_extension := by
  intro n k p hp v _ F hF
  have pred_trace := krull_dim_bound_transcendence_degree p hp.1 hp.2.1.le
  obtain ⟨w, G, hw, hG⟩ := mv_prime_ideal_trdeg_le_one_factorization p hp.1 pred_trace v F hF
  refine ⟨w, -G, hw, ?_⟩
  rw [eval_eval_map_commute_prime_ideal_factorization_finiteness, Polynomial.eval₂_neg, mul_neg, sub_neg_eq_add]
  exact hG

theorem aeval_sub_mul_eval_factorization {K S : Type} [Field K] [CommRing S] [Algebra K S] {σ : Type}
    (P : σ → S) (v : σ) (w : Polynomial K) (F : MvPolynomial σ K) (G : Polynomial (Polynomial K)) :
    MvPolynomial.aeval P (Polynomial.aeval (X v : MvPolynomial σ K) w -
        F * Polynomial.evalEval (X v) F
          (G.map (Polynomial.mapRingHom (algebraMap K (MvPolynomial σ K))))) =
      Polynomial.aeval (P v) w - MvPolynomial.aeval P F *
        G.eval₂ (Polynomial.eval₂RingHom (algebraMap K S) (P v)) (MvPolynomial.aeval P F) := by
  rw [map_sub, map_mul, eval_eval_map_commute_prime_ideal_factorization_finiteness, ← Polynomial.aeval_algHom_apply, MvPolynomial.aeval_X]
  congr 2
  have h2 := Polynomial.hom_eval₂ G (Polynomial.eval₂RingHom (algebraMap K (MvPolynomial σ K)) (X v))
    ((MvPolynomial.aeval P : MvPolynomial σ K →ₐ[K] S) : MvPolynomial σ K →+* S) F
  simp only [RingHom.coe_coe] at h2
  rw [h2]
  congr 1
  apply Polynomial.ringHom_ext
  · intro b
    simp
  · simp

theorem exists_weighted_element (twisted_period_cond : rank_preserving_extension) {n k : ℕ} (p : Ideal (mv_polynomial_sum_type_ring n k)) (hp : is_admissible_prime p) (F : mv_polynomial_sum_type_ring n k)
    (hF : F ∉ p) (v : Fin n ⊕ Fin k) : ∃ w : Polynomial abc_analytic_foundation.algebraic_closure_Q_galois_stabilizer_arithmetic, w ≠ 0 ∧
      ∀ P ∈ ideal_zero_set_ideal_geometry_conjectures p, MvPolynomial.aeval P F = 0 → Polynomial.aeval (P v) w = 0 := by
  by_cases ratio_le_sum_cross : v ∈ height_difference p
  · obtain ⟨w, G, hw, hG⟩ := twisted_period_cond n k p hp v ratio_le_sum_cross F hF
    refine ⟨w, hw, fun P hP h_intro_var_70 => ?_⟩
    have hP' : ∀ F ∈ p, MvPolynomial.aeval P F = 0 := hP
    have h := hP' _ hG
    rw [aeval_sub_mul_eval_factorization, h_intro_var_70, zero_mul, sub_zero] at h
    exact h
  · have hv' : ∃ a : abc_analytic_foundation.algebraic_closure_Q_galois_stabilizer_arithmetic, (MvPolynomial.X v - MvPolynomial.C a : mv_polynomial_sum_type_ring n k) ∈ p := by
      by_contra hc
      push Not at hc
      exact ratio_le_sum_cross hc
    obtain ⟨a, ha⟩ := hv'
    refine ⟨Polynomial.X - Polynomial.C a, Polynomial.X_sub_C_ne_zero a, fun P hP _ => ?_⟩
    have hP' : ∀ F ∈ p, MvPolynomial.aeval P F = 0 := hP
    have h := hP' _ ha
    simp only [map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_C] at h
    simp only [map_sub, Polynomial.aeval_X, Polynomial.aeval_C]
    exact h

theorem nonzero_poly_roots_finite (w : Polynomial abc_analytic_foundation.algebraic_closure_Q_galois_stabilizer_arithmetic) (hw : w ≠ 0) :
    {z : ℂ | Polynomial.aeval z w = 0}.Finite := by
  have hm : w.map (algebraMap abc_analytic_foundation.algebraic_closure_Q_galois_stabilizer_arithmetic ℂ) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (algebraMap abc_analytic_foundation.algebraic_closure_Q_galois_stabilizer_arithmetic ℂ).injective).2 hw
  refine (Polynomial.finite_setOfPred_isRoot hm).subset ?_
  intro z hz
  have hz' : Polynomial.aeval z w = 0 := hz
  show Polynomial.IsRoot _ z
  rw [Polynomial.IsRoot.def, Polynomial.eval_map, ← Polynomial.aeval_def]
  exact hz'

theorem complex_root_is_algebraic (w : Polynomial abc_analytic_foundation.algebraic_closure_Q_galois_stabilizer_arithmetic) (hw : w ≠ 0) (z : ℂ)
    (hz : Polynomial.aeval z w = 0) : IsAlgebraic ℚ z := by
  rw [Polynomial.aeval_def] at hz
  obtain ⟨b, hb⟩ := abc_analytic_foundation.E.prime_ideals_and_tower_evaluation.alg_closed_root_lifts_to_base w hw z hz
  rw [← hb]
  exact mem_algebraicClosure_iff.1 b.2

theorem algebraic_zeros_property_main (twisted_period_cond : rank_preserving_extension) : algebraic_zeros_property := by
  intro n k p hp F hF
  choose w hw hwP using exists_weighted_element twisted_period_cond p hp F hF
  refine ⟨?_, fun P hP h_intro_var_70 v => complex_root_is_algebraic (w v) (hw v) _ (hwP v P hP h_intro_var_70)⟩
  refine (Set.Finite.pi (t := fun v => {z : ℂ | Polynomial.aeval z (w v) = 0})
    (fun v => nonzero_poly_roots_finite (w v) (hw v))).subset ?_
  intro P hP
  simp only [Set.mem_pi, Set.mem_univ, true_implies, Set.mem_ofPred_eq]
  exact fun v => hwP v P hP.1 hP.2

theorem algebraic_zeros_property_derived : ideal_geometry_conjectures.height_diophantine_ideal_bounds.algebraic_zeros_property := algebraic_zeros_property_main rank_preserving_extension_main_result

theorem fiber_finiteness_main (twisted_period_cond : rank_preserving_extension) : fiber_finiteness_height_diophantine_ideal_bounds := by
  intro n k p hp hex x
  obtain ⟨i, hi⟩ := hex
  have hi' : ∀ a : abc_analytic_foundation.algebraic_closure_Q_galois_stabilizer_arithmetic, (MvPolynomial.X (Sum.inl i) - MvPolynomial.C a : mv_polynomial_sum_type_ring n k) ∉ p := hi
  by_cases hc : ∃ a : abc_analytic_foundation.algebraic_closure_Q_galois_stabilizer_arithmetic, algebraMap abc_analytic_foundation.algebraic_closure_Q_galois_stabilizer_arithmetic ℂ a = x i
  · obtain ⟨a, ha⟩ := hc
    refine ((algebraic_zeros_property_main twisted_period_cond n k p hp _ (hi' a)).1).subset ?_
    intro P hP
    refine ⟨hP.1, ?_⟩
    have h2 : P (Sum.inl i) = x i := congrFun hP.2 i
    simp only [map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_C, h2, ha, sub_self]
  · push Not at hc
    have key : ∀ j : Fin k, ∃ q : Polynomial ℂ, q ≠ 0 ∧
        ∀ P ∈ ideal_zero_set_ideal_geometry_conjectures p, restrict_to_inl P = x → q.eval (P (Sum.inr j)) = 0 := by
      intro j
      obtain ⟨w, G, hw, hG⟩ := twisted_period_cond n k p hp _ hi _ (hp.2.2 j)
      let Hp : Polynomial (Polynomial abc_analytic_foundation.algebraic_closure_Q_galois_stabilizer_arithmetic) := Polynomial.C w - Polynomial.X * G
      have hHp : Hp ≠ 0 := by
        intro h
        have h0 := congrArg (fun q => q.coeff 0) h
        simp only [Hp, Polynomial.coeff_sub, Polynomial.coeff_C_zero, Polynomial.coeff_X_mul_zero,
          sub_zero, Polynomial.coeff_zero] at h0
        exact hw h0
      refine ⟨Hp.map (Polynomial.eval₂RingHom (algebraMap abc_analytic_foundation.algebraic_closure_Q_galois_stabilizer_arithmetic ℂ) (x i)),
        abc_analytic_foundation.E.prime_ideals_and_tower_evaluation.nonvanishing_map_at_transcendental Hp hHp (x i) hc, fun P hP hx => ?_⟩
      have hP' : ∀ F ∈ p, MvPolynomial.aeval P F = 0 := hP
      have h := hP' _ hG
      rw [aeval_sub_mul_eval_factorization, MvPolynomial.aeval_X] at h
      have h2 : P (Sum.inl i) = x i := congrFun hx i
      rw [h2] at h
      rw [Polynomial.eval_map]
      simp only [Hp, Polynomial.eval₂_sub, Polynomial.eval₂_C, Polynomial.eval₂_mul,
        Polynomial.eval₂_X, Polynomial.coe_eval₂RingHom]
      rw [← Polynomial.aeval_def]
      exact h
    choose q hq neg_j_tau_product using key
    let t : Fin n ⊕ Fin k → Set ℂ :=
      fun v => Sum.elim (fun j => ({x j} : Set ℂ)) (fun j => {z | (q j).eval z = 0}) v
    refine (Set.Finite.pi (t := t) ?_).subset ?_
    · intro v
      cases v with
      | inl j => exact Set.finite_singleton _
      | inr j =>
        refine (Polynomial.finite_setOfPred_isRoot (hq j)).subset ?_
        intro z hz
        exact hz
    · intro P hP
      simp only [Set.mem_pi, Set.mem_univ, true_implies]
      intro v
      cases v with
      | inl j =>
        show P (Sum.inl j) ∈ ({x j} : Set ℂ)
        exact congrFun hP.2 j
      | inr j => exact neg_j_tau_product j P hP.1 hP.2

theorem fiber_finiteness_derived : ideal_geometry_conjectures.height_diophantine_ideal_bounds.fiber_finiteness_height_diophantine_ideal_bounds := fiber_finiteness_main rank_preserving_extension_main_result

theorem prime_ideal_complex_specialization {n k : ℕ} (p : Ideal (mv_polynomial_sum_type_ring n k)) (P : Fin n ⊕ Fin k → ℂ) (hP : P ∈ ideal_zero_set_complex_points p) :
    ∃ x ∈ abc_analytic_foundation.affine_variety (ideal_comap_inl p), ∀ i : Fin n, algebraMap abc_analytic_foundation.algebraic_closure_Q_galois_stabilizer_arithmetic ℂ (x i) = P (Sum.inl i) := by
  obtain ⟨Q, hQ, -, rfl⟩ := hP
  refine ⟨fun i => Q (Sum.inl i), ?_, fun i => rfl⟩
  intro F hF
  have h := hQ _ (Ideal.mem_comap.mp hF)
  rw [MvPolynomial.eval_rename] at h
  exact h

theorem ideal_radical_property_main : ideal_geometry_conjectures.height_diophantine_ideal_bounds.ideal_radical_property := by
  intro n k p hp
  refine ⟨fun i c hc => ?_, fun i i' N hii' => ?_⟩
  · obtain ⟨P, hP, kernel_nonzero⟩ := hp.1 i c hc
    obtain ⟨x, hx, hxP⟩ := prime_ideal_complex_specialization p P hP
    exact ⟨x, hx, by rw [hxP]; exact kernel_nonzero⟩
  · obtain ⟨P, hP, kernel_nonzero⟩ := hp.2.1 i i' N hii'
    obtain ⟨x, hx, hxP⟩ := prime_ideal_complex_specialization p P hP
    exact ⟨x, hx, by rw [hxP, hxP]; exact kernel_nonzero⟩

theorem empty_set_no_variable_prime_ideal_factorization_finiteness : ideal_geometry_conjectures.height_diophantine_ideal_bounds.empty_set_no_variable_height_diophantine_ideal_bounds := by
  intro n k p hp hnc
  have hc : ∀ i : Fin n, ∃ a : abc_analytic_foundation.algebraic_closure_Q_galois_stabilizer_arithmetic,
      (MvPolynomial.X (Sum.inl i) - MvPolynomial.C a : mv_polynomial_sum_type_ring n k) ∈ p := by
    intro i
    by_contra h
    push Not at h
    exact hnc i h
  choose a ha using hc
  have hV : ∀ P ∈ ideal_zero_set_complex_points p, ∀ i, P (Sum.inl i) = algebraMap abc_analytic_foundation.algebraic_closure_Q_galois_stabilizer_arithmetic ℂ (a i) := by
    rintro P ⟨Q, hQ, -, rfl⟩ i
    have h := hQ _ (ha i)
    simp only [map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C, sub_eq_zero] at h
    show algebraMap abc_analytic_foundation.algebraic_closure_Q_galois_stabilizer_arithmetic ℂ (Q (Sum.inl i)) = _
    rw [h]
  have hG : ∀ P ∈ ideal_zero_set_ideal_geometry_conjectures p, ∀ i, P (Sum.inl i) = algebraMap abc_analytic_foundation.algebraic_closure_Q_galois_stabilizer_arithmetic ℂ (a i) := by
    intro P hP i
    have hP' : ∀ F ∈ p, MvPolynomial.aeval P F = 0 := hP
    have h := hP' _ (ha i)
    simp only [map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_C, sub_eq_zero] at h
    exact h
  ext P
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨hP, i, i', i₂, i₂', -, hc1, -⟩
  unfold abc_analytic_foundation.weight_partition at hc1
  split_ifs at hc1 with hii
  · rw [show restrict_to_inl P i = algebraMap abc_analytic_foundation.algebraic_closure_Q_galois_stabilizer_arithmetic ℂ (a i) from hG P hP i] at hc1
    obtain ⟨P', hP', kernel_nonzero⟩ := hp.1 i _ hc1
    exact kernel_nonzero (hV P' hP' i)
  · obtain ⟨N, hN⟩ := hc1
    rw [show restrict_to_inl P i = algebraMap abc_analytic_foundation.algebraic_closure_Q_galois_stabilizer_arithmetic ℂ (a i) from hG P hP i,
      show restrict_to_inl P i' = algebraMap abc_analytic_foundation.algebraic_closure_Q_galois_stabilizer_arithmetic ℂ (a i') from hG P hP i'] at hN
    obtain ⟨P', hP', kernel_nonzero⟩ := hp.2.1 i i' N hii
    apply kernel_nonzero
    rw [hV P' hP' i, hV P' hP' i']
    exact hN

theorem main_implication_case1_proved : ideal_geometry_conjectures.height_diophantine_ideal_bounds.main_implication_case1 := by
  intro h_bound_43 hcon hns h_zero_locus_prop last_component_3 hconst A B hA hU n k p hp term_qgsrqb
  by_cases hi : ∃ i : Fin n, Sum.inl i ∈ height_difference p
  · obtain ⟨hprime, hdim⟩ := hcon n k p hp hi
    have hfin := h_bound_43 A B hA hU abc_analytic_foundation.algebraic_closure_Q_galois_stabilizer_arithmetic n (ideal_comap_inl p) hprime hdim (hns n k p term_qgsrqb)
    refine (hfin.biUnion (t := fun x => {P | P ∈ ideal_zero_set_ideal_geometry_conjectures p ∧ restrict_to_inl P = x})
      (fun x _ => last_component_3 n k p hp hi x)).subset ?_
    intro P hP
    obtain ⟨prime_lift, choice_I2_lower_bound, h_alpha_bound, choice_alpha_exponential_bound, h_kernel_nonzero_10, kernel_nonzero, h1, h2⟩ := hP
    simp only [Set.mem_iUnion]
    exact ⟨restrict_to_inl P, ⟨h_zero_locus_prop n k p P prime_lift, choice_I2_lower_bound, h_alpha_bound, choice_alpha_exponential_bound, h_kernel_nonzero_10, kernel_nonzero, h1, h2⟩, prime_lift, rfl⟩
  · push Not at hi
    rw [hconst n k p term_qgsrqb hi]
    exact Set.finite_empty

theorem prime_ideal_with_linear_factors_is_maximal {σ : Type} (Q : Ideal (MvPolynomial σ abc_analytic_foundation.algebraic_closure_Q_galois_stabilizer_arithmetic)) (hQ : Q.IsPrime)
    (a : σ → abc_analytic_foundation.algebraic_closure_Q_galois_stabilizer_arithmetic) (ha : ∀ i, MvPolynomial.X i - MvPolynomial.C (a i) ∈ Q) : Q.IsMaximal := by
  have hsub : ∀ g : MvPolynomial σ abc_analytic_foundation.algebraic_closure_Q_galois_stabilizer_arithmetic, g - MvPolynomial.C (MvPolynomial.eval a g) ∈ Q := by
    intro g
    induction g using MvPolynomial.induction_on with
    | C c => simp
    | add g h hg hh =>
      convert Q.add_mem hg hh using 1
      simp only [map_add]
      ring
    | mul_X g i hg =>
      have e : g * MvPolynomial.X i - MvPolynomial.C (MvPolynomial.eval a (g * MvPolynomial.X i)) =
          (g - MvPolynomial.C (MvPolynomial.eval a g)) * MvPolynomial.X i +
            MvPolynomial.C (MvPolynomial.eval a g) * (MvPolynomial.X i - MvPolynomial.C (a i)) := by
        simp only [map_mul, MvPolynomial.eval_X]
        ring
      rw [e]
      exact Q.add_mem (Q.mul_mem_right _ hg) (Q.mul_mem_left _ (ha i))
  have heq : Q = RingHom.ker (MvPolynomial.eval a) := by
    ext g
    rw [RingHom.mem_ker]
    constructor
    · intro hg
      by_contra kernel_nonzero
      apply hQ.ne_top
      have hC : MvPolynomial.C (MvPolynomial.eval a g) ∈ Q := by
        have h := Q.sub_mem hg (hsub g)
        simpa using h
      exact Q.eq_top_of_isUnit_mem hC ((isUnit_iff_ne_zero.2 kernel_nonzero).map MvPolynomial.C)
    · intro hg
      have h := hsub g
      rwa [hg, map_zero, sub_zero] at h
  rw [heq]
  exact RingHom.ker_isMaximal_of_surjective _ (fun c => ⟨MvPolynomial.C c, by simp⟩)

theorem prime_ideal_maximality_from_polynomial_separation {n k : ℕ} (p : Ideal (mv_polynomial_sum_type_ring n k)) (hp : is_admissible_prime p)
    (Q : Ideal (MvPolynomial (Fin n) abc_analytic_foundation.algebraic_closure_Q_galois_stabilizer_arithmetic)) (hQ : Q.IsPrime) (hle : ideal_comap_inl p ≤ Q)
    (f : MvPolynomial (Fin n) abc_analytic_foundation.algebraic_closure_Q_galois_stabilizer_arithmetic) (lin_indep : f ∈ Q) (hfp : f ∉ ideal_comap_inl p) : Q.IsMaximal := by
  have krull_dim_bound := krull_dim_bound_transcendence_degree p hp.1 hp.2.1.le
  have hpX := quotient_ideal_is_prime p hp
  have h_trdeg_bound_2 : Algebra.trdeg abc_analytic_foundation.algebraic_closure_Q_galois_stabilizer_arithmetic (MvPolynomial (Fin n) abc_analytic_foundation.algebraic_closure_Q_galois_stabilizer_arithmetic ⧸ ideal_comap_inl p) ≤ 1 := by
    refine le_trans (trdeg_le_of_injective (Ideal.quotientMapₐ p
      (MvPolynomial.rename (R := abc_analytic_foundation.algebraic_closure_Q_galois_stabilizer_arithmetic) (Sum.inl : Fin n → Fin n ⊕ Fin k)) le_rfl) ?_) krull_dim_bound
    exact Ideal.quotientMap_injective' (H := le_rfl) le_rfl
  have hx : ∀ i : Fin n, ∃ a : abc_analytic_foundation.algebraic_closure_Q_galois_stabilizer_arithmetic, (MvPolynomial.X i - MvPolynomial.C a) ∈ Q := by
    intro i
    obtain ⟨w, G, hw, hG⟩ := mv_prime_ideal_trdeg_le_one_factorization (ideal_comap_inl p) hpX h_trdeg_bound_2 i f hfp
    have aeval_x_in_q : Polynomial.aeval (MvPolynomial.X i : MvPolynomial (Fin n) abc_analytic_foundation.algebraic_closure_Q_galois_stabilizer_arithmetic) w ∈ Q := by
      have h1 := hle hG
      have h2 := Q.mul_mem_right
        (G.eval₂ (Polynomial.eval₂RingHom (algebraMap abc_analytic_foundation.algebraic_closure_Q_galois_stabilizer_arithmetic (MvPolynomial (Fin n) abc_analytic_foundation.algebraic_closure_Q_galois_stabilizer_arithmetic))
          (MvPolynomial.X i)) f) lin_indep
      have h3 := Q.sub_mem h1 h2
      simpa using h3
    rw [(IsAlgClosed.splits w).eq_prod_roots, map_mul, map_multiset_prod, Multiset.map_map] at aeval_x_in_q
    rcases hQ.mem_or_mem aeval_x_in_q with h | h
    · exfalso
      apply hQ.ne_top
      refine Q.eq_top_of_isUnit_mem h ?_
      rw [Polynomial.aeval_C]
      exact (isUnit_iff_ne_zero.2 (Polynomial.leadingCoeff_ne_zero.2 hw)).map _
    · obtain ⟨q, hq, h_mem_3⟩ := (hQ.multiset_prod_mem_iff_exists_mem _).1 h
      obtain ⟨r, -, rfl⟩ := Multiset.mem_map.1 hq
      refine ⟨r, ?_⟩
      simpa using h_mem_3
  choose a ha using hx
  exact prime_ideal_with_linear_factors_is_maximal Q hQ a ha

theorem withbot_nat_infinity_eq_one {d : WithBot ℕ∞} (h1 : d ≤ 1) (h0 : ¬ d ≤ 0) : d = 1 := by
  induction d using WithBot.recBotCoe with
  | bot => exact absurd bot_le h0
  | coe e =>
    induction e using ENat.recTopCoe with
    | top =>
      exfalso
      have h_coeff_eq_13 : ((⊤ : ℕ∞) : WithBot ℕ∞) ≤ ((1 : ℕ∞) : WithBot ℕ∞) := h1
      rw [WithBot.coe_le_coe, top_le_iff] at h_coeff_eq_13
      exact ENat.top_ne_one h_coeff_eq_13.symm
    | coe m =>
      norm_cast at h1 h0 ⊢
      omega

theorem opaque_result_under_prime_ideal_dim_one : ideal_geometry_conjectures.height_diophantine_ideal_bounds.prime_ideal_dim_one := by
  intro n k p hp hex
  obtain ⟨i0, kernel_preservation_bounded_height_polynomials_and_eigenform_exi⟩ := hex
  have h_not_in_ideal : ∀ a : abc_analytic_foundation.algebraic_closure_Q_galois_stabilizer_arithmetic, (MvPolynomial.X (Sum.inl i0) - MvPolynomial.C a : mv_polynomial_sum_type_ring n k) ∉ p := kernel_preservation_bounded_height_polynomials_and_eigenform_exi
  have hpX := quotient_ideal_is_prime p hp
  refine ⟨hpX, ?_⟩
  have : IsDomain (MvPolynomial (Fin n) abc_analytic_foundation.algebraic_closure_Q_galois_stabilizer_arithmetic ⧸ ideal_comap_inl p) := Ideal.Quotient.isDomain _
  have padic_val_bound : Ring.KrullDimLE 1 (MvPolynomial (Fin n) abc_analytic_foundation.algebraic_closure_Q_galois_stabilizer_arithmetic ⧸ ideal_comap_inl p) := by
    rw [Ring.krullDimLE_one_iff_of_noZeroDivisors]
    intro I hI hIp
    let Q := I.comap (Ideal.Quotient.mk (ideal_comap_inl p))
    have hQp : Q.IsPrime := Ideal.comap_isPrime _ _
    obtain ⟨z, hzI, norm_nonneg_z⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective z
    have lin_indep : f ∈ Q := hzI
    have hfp : f ∉ ideal_comap_inl p := fun h => norm_nonneg_z (Ideal.Quotient.eq_zero_iff_mem.2 h)
    have h_comap_le_q : ideal_comap_inl p ≤ Q := fun g hg => by
      show Ideal.Quotient.mk _ g ∈ I
      rw [Ideal.Quotient.eq_zero_iff_mem.2 hg]
      exact I.zero_mem
    have h_witness_exists_2 := prime_ideal_maximality_from_polynomial_separation p hp Q hQp h_comap_le_q f lin_indep hfp
    have hk : RingHom.ker (Ideal.Quotient.mk (ideal_comap_inl p)) ≤ Q := by
      rw [Ideal.mk_ker]
      exact h_comap_le_q
    have map_commutes_homogeneous_component_linear_forms_and_integrality_conditions := Ideal.IsMaximal.map_of_surjective_of_ker_le
      (f := Ideal.Quotient.mk (ideal_comap_inl p)) Ideal.Quotient.mk_surjective hk
    rwa [Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective] at map_commutes_homogeneous_component_linear_forms_and_integrality_conditions
  have hnot : ¬ Ring.KrullDimLE 0 (MvPolynomial (Fin n) abc_analytic_foundation.algebraic_closure_Q_galois_stabilizer_arithmetic ⧸ ideal_comap_inl p) := by
    intro h0
    have subfield_membership_2 := Ring.KrullDimLE.isField_of_isDomain (R := MvPolynomial (Fin n) abc_analytic_foundation.algebraic_closure_Q_galois_stabilizer_arithmetic ⧸ ideal_comap_inl p)
    have hmax : (ideal_comap_inl p).IsMaximal := Ideal.Quotient.maximal_of_isField _ subfield_membership_2
    obtain ⟨x, hx⟩ := (MvPolynomial.isMaximal_iff_eq_vanishingIdeal_singleton (K := abc_analytic_foundation.algebraic_closure_Q_galois_stabilizer_arithmetic)).1 hmax
    have hm : MvPolynomial.X i0 - MvPolynomial.C (x i0) ∈ ideal_comap_inl p := by
      rw [hx, MvPolynomial.mem_vanishingIdeal_singleton_iff]
      simp
    have h := Ideal.mem_comap.1 hm
    exact h_not_in_ideal (x i0) (by simpa using h)
  have h1 : ringKrullDim (MvPolynomial (Fin n) abc_analytic_foundation.algebraic_closure_Q_galois_stabilizer_arithmetic ⧸ ideal_comap_inl p) ≤ 1 := by
    exact_mod_cast Ring.krullDimLE_iff.1 padic_val_bound
  have h0 : ¬ ringKrullDim (MvPolynomial (Fin n) abc_analytic_foundation.algebraic_closure_Q_galois_stabilizer_arithmetic ⧸ ideal_comap_inl p) ≤ 0 := fun h =>
    hnot (Ring.krullDimLE_iff.2 (by exact_mod_cast h))
  exact withbot_nat_infinity_eq_one h1 h0

theorem rank_preserving_extension_implies_prime_dim : ideal_geometry_conjectures.height_diophantine_ideal_bounds.rank_extension_implies_prime_dim_one := fun _ => opaque_result_under_prime_ideal_dim_one

theorem bad_pair_set_finiteness_under_growth : ideal_geometry_conjectures.universal_condition :=
  main_implication_case1_proved abc_analytic_foundation.Top.finite_special_pairs_on_curve_holds opaque_result_under_prime_ideal_dim_one ideal_radical_property_main ideal_geometry_conjectures.height_diophantine_ideal_bounds.polynomial_membership_holds
    fiber_finiteness_derived empty_set_no_variable_prime_ideal_factorization_finiteness

end

end ideal_geometry_conjectures.height_diophantine_ideal_bounds.prime_ideal_factorization_finiteness
