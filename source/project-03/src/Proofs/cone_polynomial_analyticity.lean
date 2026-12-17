import Proofs.cone_structure_definitions

namespace ring_automorphism_lifting.K

open MvPolynomial
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {ι : Type}
  [Fintype ι] {U : Set E} {f : E → ι → ℂ}
namespace symmetric_positive_definite_imaginary

open Filter Topology Asymptotics Metric

omit [Fintype ι] in
theorem eval_homogeneous_scaling_cone_polynomial_analyticity {Q : MvPolynomial ι ℂ} {l : ℕ} (h : Q.IsHomogeneous l) (c : ℂ) (v : ι → ℂ) :
    eval (c • v) Q = c ^ l * eval v Q := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, ← h.degree_eq_sum_deg_support hd]
  ring

theorem taylor_expansion {B : Type} [Fintype B] (G : B → E → ℂ) {a : E} (h : ∀ β, AnalyticAt ℂ (G β) a)
    (N : ℕ) : ∃ D : (Fin (Module.finrank ℂ E) → Fin N) → B → ℂ, ∀ c : B → ℂ,
      (∀ α, ∑ β, c β * D α β = 0) →
        (fun y => ∑ β, c β * G β (a + y)) =O[𝓝 0] fun y => ‖y‖ ^ N := by
  classical
  let b := Module.finBasis ℂ E
  let τ : (Σ j : Fin N, Fin j → Fin (Module.finrank ℂ E)) → Fin (Module.finrank ℂ E) → Fin N :=
    fun x i => ⟨Fintype.card {k // x.2 k = i},
      ((Fintype.card_subtype_le _).trans_eq (Fintype.card_fin _)).trans_lt x.1.2⟩
  let L : (Σ j : Fin N, Fin j → Fin (Module.finrank ℂ E)) → B → ℂ :=
    fun x β => iteratedFDeriv ℂ x.1 (G β) a fun k => b (x.2 k)
  have key : ∀ x x', τ x = τ x' → L x = L x' := by
    rintro ⟨j, v⟩ ⟨j', v'⟩ e
    let σ : Fin j ≃ Fin j' := Equiv.ofFiberEquiv (f := v) (g := v') fun i =>
      Fintype.equivOfCardEq (congrArg Fin.val (congrFun e i))
    have hσ (k) : v' (σ k) = v k := Equiv.ofFiberEquiv_map (f := v) (g := v') _ k
    obtain rfl : j = j' := Fin.ext (Fin.equiv_iff_eq.1 ⟨σ⟩)
    funext β
    have := (h β).contDiffAt.iteratedFDeriv_comp_perm (fun k => b (v' k)) σ
    simp only [Function.comp_def, hσ] at this
    exact this
  refine ⟨fun α => if e : ∃ x, τ x = α then L e.choose else 0, fun c hc => ?_⟩
  have h1 (x) : ∑ β, c β * L x β = 0 := by
    have e : ∃ x', τ x' = τ x := ⟨x, rfl⟩
    have := hc (τ x)
    beta_reduce at this
    rwa [dif_pos e, key _ _ e.choose_spec] at this
  have h2 (j) (hj : j < N) (y : E) : ∑ β, c β * iteratedFDeriv ℂ j (G β) a (fun _ => y) = 0 := by
    have := Module.Basis.ext_multilinear (f := ∑ β, c β • (iteratedFDeriv ℂ j (G β) a).toMultilinearMap)
      (g := 0) (fun _ => b) fun v => by simpa using h1 ⟨⟨j, hj⟩, v⟩
    simpa using DFunLike.congr_fun this fun _ => y
  choose p hp using h
  refine (IsBigO.sum (s := Finset.univ) fun β _ =>
    ((hp β).isBigO_sub_partialSum_pow N).const_mul_left (c β)).congr_left fun y => ?_
  simp only [Finset.sum_apply, mul_sub, Finset.sum_sub_distrib, FormalMultilinearSeries.partialSum, Finset.mul_sum,
    sub_eq_self]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j hj => ?_
  refine mul_left_cancel₀ (Nat.cast_ne_zero.2 j.factorial_ne_zero) ?_
  rw [mul_zero, ← h2 j (Finset.mem_range.1 hj) y, Finset.mul_sum]
  refine Finset.sum_congr rfl fun β _ => ?_
  obtain ⟨r, hr⟩ := hp β
  rw [← hr.factorial_smul y j, nsmul_eq_mul]
  ring

omit [FiniteDimensional ℂ E] in
theorem cone_eval_polynomial_analytic (h : Cone U f) (Q : MvPolynomial ι ℂ) {u : E} (hu : u ∈ U) :
    AnalyticAt ℂ (fun x => eval (f x) Q) u :=
  AnalyticAt.aeval_mvPolynomial (fun i => analyticAt_pi_iff.1 (h.cone_eval_polynomial_analytic u hu) i) Q

theorem pull_zero (h : Cone U f) : ∃ (A : Finset E) (L : ℕ), ↑A ⊆ U ∧ ∀ (l N : ℕ)
    (Q : MvPolynomial ι ℂ), Q.IsHomogeneous l → L * l ≤ N →
    (∀ a ∈ A, (fun y => eval (f (a + y)) Q) =O[𝓝 0] fun y => ‖y‖ ^ (N + 1)) →
      ∀ u ∈ U, eval (f u) Q = 0 := by
  have := FiniteDimensional.proper ℂ E
  obtain ⟨K, ceiling_quotient_formula, degree_formula_local_embedding_approximation, unit_shift_lemma⟩ := h.q_bounded_closed_is_compact
  rcases K.eq_empty_or_nonempty with rfl | ne
  · exact ⟨∅, 0, by simp, fun _ _ _ _ _ _ u hu => by simpa using unit_shift_lemma u hu⟩
  obtain ⟨δ, δ0, hδ⟩ := ceiling_quotient_formula.exists_cthickening_subset_open h.isOpen degree_formula_local_embedding_approximation
  obtain ⟨A, a1, a2, a3⟩ := ceiling_quotient_formula.finite_cover_balls (half_pos δ0)
  obtain ⟨M, hM⟩ := (ceiling_quotient_formula.cthickening (r := δ)).exists_bound_of_continuousOn
    (h.cone_eval_polynomial_analytic.continuousOn.mono hδ)
  obtain ⟨x₀, x1, C0prime_lower_bound⟩ := ceiling_quotient_formula.exists_isMinOn ne (h.cone_eval_polynomial_analytic.continuousOn.mono degree_formula_local_embedding_approximation).norm
  have m0 : 0 < ‖f x₀‖ := norm_pos_iff.2 (h.ne _ (degree_formula_local_embedding_approximation x1))
  obtain ⟨L, hL⟩ := pow_unbounded_of_one_lt (M / ‖f x₀‖) (one_lt_two (α := ℝ))
  refine ⟨a2.toFinset, L, by simpa using a1.trans degree_formula_local_embedding_approximation, fun l N Q hQ hN H => ?_⟩
  have mv_poly_add_coeff : ContinuousOn (fun x => eval (f x) Q) U := fun u hu =>
    (cone_eval_polynomial_analytic h Q hu).continuousAt.continuousWithinAt
  obtain ⟨z, derivation_pair_in_closure, total_scale⟩ := ceiling_quotient_formula.exists_isMaxOn ne (mv_poly_add_coeff.mono degree_formula_local_embedding_approximation).norm
  obtain ⟨a, ha, hz⟩ := Set.mem_iUnion₂.1 (a3 derivation_pair_in_closure)
  have sub : ball a δ ⊆ cthickening δ K :=
    ball_subset_closedBall.trans (closedBall_subset_cthickening (a1 ha) δ)
  have H' : (fun w => eval (f w) Q) =O[𝓝 a] fun w => ‖w - a‖ ^ (N + 1) := by
    have := (H a (a2.mem_toFinset.2 ha)).comp_tendsto
      (k := fun w => w - a) (l' := 𝓝 a) (tendsto_sub_nhds_zero_iff.2 tendsto_id)
    simpa [Function.comp_def] using this
  have g_at_base : eval (f a) Q = 0 := by
    obtain ⟨C, hC⟩ := H'.bound
    simpa using hC.self_of_nhds
  have S := Complex.dist_le_mul_div_pow_of_mapsTo_ball_of_isLittleO (f := fun w => eval (f w) Q)
    (R₂ := 2 ^ N * ‖eval (f z) Q‖) (n := N)
    (fun w hw => (cone_eval_polynomial_analytic h Q (hδ (sub hw))).differentiableAt.differentiableWithinAt)
    (fun w hw => by
      obtain ⟨k, hk, c, e⟩ := unit_shift_lemma w (hδ (sub hw))
      have c1 : ‖c‖ ≤ 2 ^ L := by
        refine le_trans ?_ hL.le
        rw [le_div_iff₀ m0]
        refine (mul_le_mul_of_nonneg_left (C0prime_lower_bound hk) (norm_nonneg c)).trans ?_
        rw [← norm_smul, ← e]
        exact hM w (sub hw)
      beta_reduce
      rw [g_at_base, mem_closedBall_zero_iff, e, eval_homogeneous_scaling_cone_polynomial_analyticity hQ, norm_mul, norm_pow]
      refine mul_le_mul ((pow_le_pow_left₀ (norm_nonneg c) c1 l).trans ?_) (total_scale hk) (norm_nonneg _)
        (by positivity)
      rw [← pow_mul]
      exact pow_le_pow_right₀ one_le_two hN)
    (by
      simp only [g_at_base, sub_zero]
      exact H'.trans_isLittleO ((isLittleO_pow_pow N.lt_succ_self).comp_tendsto
        (tendsto_norm_sub_self a)))
    (ball_subset_ball (half_le_self δ0.le) hz)
  have d : dist z a / δ ≤ 1 / 2 := by
    rw [div_le_iff₀ δ0]
    linarith [mem_ball.1 hz]
  rw [g_at_base, dist_zero_right] at S
  replace S := S.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) d _)
    (by positivity))
  rw [pow_succ, mul_right_comm, ← mul_assoc, ← mul_pow] at S
  norm_num at S
  intro u hu
  obtain ⟨k, hk, c, e⟩ := unit_shift_lemma u hu
  have : ‖eval (f k) Q‖ ≤ ‖eval (f z) Q‖ := total_scale hk
  rw [e, eval_homogeneous_scaling_cone_polynomial_analyticity hQ, norm_le_zero_iff.1 (by linarith : ‖eval (f k) Q‖ ≤ 0), mul_zero]

end symmetric_positive_definite_imaginary

open symmetric_positive_definite_imaginary in
theorem Cone.symm_implies (h : Cone U f) {κ : Type} [Fintype κ]
    (hκ : Module.finrank ℂ E + 1 < Fintype.card κ) (y : κ → MvPolynomial ι ℂ) :
    ∃ P : MvPolynomial κ ℂ, P ≠ 0 ∧
      ∀ u ∈ U, ∀ c : ℂ, eval (fun j => eval (c • f u) (y j)) P = 0 := by
  classical
  obtain ⟨A, L, hA, H⟩ := pull_zero h
  obtain ⟨d, hd⟩ : ∃ d, ∑ j, (y j).totalDegree = d := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k, A.card * ((d + 1) * (L * d + 1) ^ Module.finrank ℂ E) = k := ⟨_, rfl⟩
  let m : (κ → Fin (k + 1)) → MvPolynomial ι ℂ := fun β => ∏ j, y j ^ (β j).1
  choose D hD using fun (a : A) (l : Fin (k * d + 1)) =>
    taylor_expansion (fun β x => eval (f x) (homogeneousComponent l (m β))) (a := a)
      (fun β => symmetric_positive_definite_imaginary.cone_eval_polynomial_analytic h _ (hA a.2))
      (L * (k * d) + 1)
  let T : Matrix (A × Fin (k * d + 1) × (Fin (Module.finrank ℂ E) → Fin (L * (k * d) + 1)))
    (κ → Fin (k + 1)) ℂ := fun x β => D x.1 x.2.1 x.2.2 β
  obtain ⟨c, c1, c0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (T.mulVecLin.ker_ne_bot_of_finrank_lt (by
      simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_coe,
        Fintype.card_fin, Fintype.card_fun]
      calc _ ≤ A.card * ((d + 1) * (k + 1) * ((L * d + 1) * (k + 1)) ^ Module.finrank ℂ E) := by
            gcongr <;> nlinarith [Nat.zero_le (L * d), Nat.zero_le k, Nat.zero_le d]
        _ = k * (k + 1) ^ (Module.finrank ℂ E + 1) := by
            rw [mul_pow, pow_succ]
            linear_combination ((k + 1) ^ Module.finrank ℂ E * (k + 1)) * hk
        _ < (k + 1) ^ (Module.finrank ℂ E + 1 + 1) := by
            rw [pow_succ' _ (_ + 1)]
            exact Nat.mul_lt_mul_of_pos_right k.lt_succ_self (by positivity)
        _ ≤ _ := Nat.pow_le_pow_right k.succ_pos hκ))
  let e : (κ → Fin (k + 1)) → κ →₀ ℕ := fun β => Finsupp.equivFunOnFinite.symm fun j => (β j).1
  have block_index_injection : Function.Injective e := fun β β' z => funext fun j =>
    Fin.ext (congrFun (Finsupp.equivFunOnFinite.symm.injective z) j)
  refine ⟨∑ β, monomial (e β) (c β), fun z => c0 (funext fun β => ?_), fun u hu t => ?_⟩
  · simpa [coeff_sum, coeff_monomial, block_index_injection.eq_iff] using congrArg (fun q : MvPolynomial _ _ => q.coeff (e β)) z
  have e1 : eval (fun j => eval (t • f u) (y j)) (∑ β, monomial (e β) (c β)) =
      eval (t • f u) (∑ β, c β • m β) := by
    simp [eval_monomial, Finsupp.prod_fintype, e, m, smul_eval]
  have dg : (∑ β, c β • m β).totalDegree ≤ k * d := by
    refine totalDegree_finsetSum_le fun β _ => (totalDegree_smul_le _ _).trans
      ((totalDegree_finsetProd _ _).trans ?_)
    rw [← hd, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => (totalDegree_pow _ _).trans
      (Nat.mul_le_mul_right _ (Nat.lt_succ_iff.1 (β j).2))
  rw [e1, ← sum_homogeneousComponent (∑ β, c β • m β), map_sum]
  refine Finset.sum_eq_zero fun l hl => ?_
  have l1 : l ≤ k * d := (Nat.lt_succ_iff.1 (Finset.mem_range.1 hl)).trans dg
  rw [symmetric_positive_definite_imaginary.eval_homogeneous_scaling_cone_polynomial_analyticity (homogeneousComponent_isHomogeneous l _), H l (L * (k * d)) _
    (homogeneousComponent_isHomogeneous l _) (Nat.mul_le_mul_left _ l1) (fun a ha => ?_) u hu,
    mul_zero]
  refine (hD ⟨a, ha⟩ ⟨l, Nat.lt_succ_of_le l1⟩ c fun α => ?_).congr_left fun w => ?_
  · have := congrFun (LinearMap.mem_ker.1 c1) (⟨a, ha⟩, ⟨l, Nat.lt_succ_of_le l1⟩, α)
    exact (Finset.sum_congr rfl fun β _ => mul_comm _ _).trans this
  · simp [smul_eval]

end ring_automorphism_lifting.K
