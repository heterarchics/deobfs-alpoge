import Proofs.ideal_sheaf_implication_chain

noncomputable section

open MvPolynomial bounded_height_framework.V.extended_scheme_height_properties

namespace bounded_height_framework.main_multivariable_approximation.vanishing_ideal_projective

variable {F : Type} [Field F] {M : ℕ}

theorem homogeneous_eval_scaling_formally_smooth_jacobian {L : Type} [CommRing L] [Algebra F L]
    {φ : MvPolynomial (Fin (M + 1)) F} {d : ℕ} (hφ : φ.IsHomogeneous d) (c : L)
    (v : Fin (M + 1) → L) : aeval (c • v) φ = c ^ d * aeval v φ := by
  rw [aeval_def, aeval_def, eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have total_coeff_degree : ∑ i ∈ s.support, s i = d := by
    have := hφ (mem_support_iff.mp hs)
    simpa [Finsupp.weight_apply, Finsupp.sum] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, total_coeff_degree]
  ring

theorem aeval_vanishes_iff_homogeneous_components [Infinite F] (p : MvPolynomial (Fin (M + 1)) F)
    (v : Fin (M + 1) → F) :
    (∀ c : F, aeval (c • v) p = 0) ↔ ∀ d, aeval v (homogeneousComponent d p) = 0 := by
  have hsum : ∀ c : F, aeval (c • v) p = ∑ d ∈ Finset.range (p.totalDegree + 1),
      c ^ d * aeval v (homogeneousComponent d p) := by
    intro c
    conv_lhs => rw [← sum_homogeneousComponent p]
    rw [map_sum]
    exact Finset.sum_congr rfl fun d _ =>
      homogeneous_eval_scaling_formally_smooth_jacobian (homogeneousComponent_isHomogeneous d p) c v
  constructor
  · intro h d
    set q : Polynomial F := ∑ e ∈ Finset.range (p.totalDegree + 1),
      Polynomial.C (aeval v (homogeneousComponent e p)) * Polynomial.X ^ e with h_def_q
    have hq : q = 0 := by
      apply Polynomial.eq_zero_of_infinite_isRoot
      have : {x | q.IsRoot x} = Set.univ := by
        ext c
        simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, Polynomial.IsRoot, h_def_q,
          Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X]
        rw [← h c, hsum c]
        exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
      rw [this]
      exact Set.infinite_univ
    by_cases hd : d < p.totalDegree + 1
    · have := congrArg (fun q => Polynomial.coeff q d) hq
      simpa [h_def_q, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, hd] using this
    · rw [homogeneousComponent_eq_zero _ _ (by omega), map_zero]
  · intro h c
    rw [hsum c]
    exact Finset.sum_eq_zero fun d _ => by rw [h d, mul_zero]

def vanishing_ideal_vanishing_ideal_projective (Q : Set (Projectivization F (Fin (M + 1) → F))) :
    Ideal (MvPolynomial (Fin (M + 1)) F) :=
  ⨅ x ∈ Q, ⨅ c : F, RingHom.ker (aeval (c • x.rep) : MvPolynomial (Fin (M + 1)) F →ₐ[F] F)

theorem mem_vanishing_ideal_iff_vanishing_ideal_projective {Q : Set (Projectivization F (Fin (M + 1) → F))}
    {p : MvPolynomial (Fin (M + 1)) F} :
    p ∈ vanishing_ideal_vanishing_ideal_projective Q ↔ ∀ x ∈ Q, ∀ c : F, aeval (c • x.rep) p = 0 := by
  simp [vanishing_ideal_vanishing_ideal_projective, Submodule.mem_iInf, RingHom.mem_ker]

theorem mem_vanishing_ideal_homogeneous_iff {Q : Set (Projectivization F (Fin (M + 1) → F))}
    {g : MvPolynomial (Fin (M + 1)) F} {e : ℕ} (hg : g.IsHomogeneous e) :
    g ∈ vanishing_ideal_vanishing_ideal_projective Q ↔ ∀ x ∈ Q, aeval x.rep g = 0 := by
  rw [mem_vanishing_ideal_iff_vanishing_ideal_projective]
  refine ⟨fun h x hx => by simpa using h x hx 1, fun h x hx c => ?_⟩
  rw [homogeneous_eval_scaling_formally_smooth_jacobian hg, h x hx, mul_zero]

theorem homogeneous_component_in_vanishing_ideal [Infinite F]
    {Q : Set (Projectivization F (Fin (M + 1) → F))} {p : MvPolynomial (Fin (M + 1)) F}
    (hp : p ∈ vanishing_ideal_vanishing_ideal_projective Q) (d : ℕ) : homogeneousComponent d p ∈ vanishing_ideal_vanishing_ideal_projective Q := by
  rw [mem_vanishing_ideal_homogeneous_iff (homogeneousComponent_isHomogeneous d p)]
  exact fun x hx => (aeval_vanishes_iff_homogeneous_components p x.rep).1 (mem_vanishing_ideal_iff_vanishing_ideal_projective.1 hp x hx) d

theorem vanishing_ideal_anti_mono_vanishing_ideal_projective {Q Q' : Set (Projectivization F (Fin (M + 1) → F))} (h : Q' ⊆ Q) :
    vanishing_ideal_vanishing_ideal_projective Q ≤ vanishing_ideal_vanishing_ideal_projective Q' := fun _ hp =>
  mem_vanishing_ideal_iff_vanishing_ideal_projective.2 fun x hx c => mem_vanishing_ideal_iff_vanishing_ideal_projective.1 hp x (h hx) c

theorem infinite_projective_set_implies_infinite_field {P : Set (Projectivization F (Fin (M + 1) → F))}
    (hP : P.Infinite) : Infinite F := by
  by_contra hF
  rw [not_infinite_iff_finite] at hF
  have : Finite (Projectivization F (Fin (M + 1) → F)) :=
    Finite.of_injective (fun x => x.rep) fun x y h => by
      calc x = Projectivization.mk F x.rep x.rep_nonzero := (Projectivization.mk_rep x).symm
        _ = Projectivization.mk F y.rep y.rep_nonzero :=
          (Projectivization.mk_eq_mk_iff' F _ _ _ _).2 ⟨1, by rw [one_smul]; exact h.symm⟩
        _ = y := Projectivization.mk_rep y
  exact hP (Set.toFinite P)

theorem exists_maximal_no_positive_vertical (P : Set (Projectivization F (Fin (M + 1) → F))) (hP : P.Infinite) :
    ∃ Q ⊆ P, Q.Infinite ∧ ∀ Q' ⊆ Q, Q'.Infinite → vanishing_ideal_vanishing_ideal_projective Q' = vanishing_ideal_vanishing_ideal_projective Q := by
  have hN : IsNoetherianRing (MvPolynomial (Fin (M + 1)) F) := inferInstance
  obtain ⟨J, ⟨Q, hQP, hQ, rfl⟩, hmax⟩ := set_has_maximal_iff_noetherian.2 hN
    {J | ∃ Q ⊆ P, Q.Infinite ∧ J = vanishing_ideal_vanishing_ideal_projective Q} ⟨_, P, subset_rfl, hP, rfl⟩
  refine ⟨Q, hQP, hQ, fun Q' hQ' hinf => ?_⟩
  by_contra kernel_nonzero
  exact hmax _ ⟨Q', hQ'.trans hQP, hinf, rfl⟩ (lt_of_le_of_ne (vanishing_ideal_anti_mono_vanishing_ideal_projective hQ') (Ne.symm kernel_nonzero))

theorem infinite_vanishing_implies_all_vanishing {Q : Set (Projectivization F (Fin (M + 1) → F))}
    (hmax : ∀ Q' ⊆ Q, Q'.Infinite → vanishing_ideal_vanishing_ideal_projective Q' = vanishing_ideal_vanishing_ideal_projective Q)
    {g : MvPolynomial (Fin (M + 1)) F} {e : ℕ} (hg : g.IsHomogeneous e)
    (h : {x ∈ Q | aeval x.rep g = 0}.Infinite) : ∀ x ∈ Q, aeval x.rep g = 0 := by
  have hmem : g ∈ vanishing_ideal_vanishing_ideal_projective {x ∈ Q | aeval x.rep g = 0} :=
    (mem_vanishing_ideal_homogeneous_iff hg).2 fun _ hx => hx.2
  rw [hmax _ (Set.sep_subset _ _) h] at hmem
  exact (mem_vanishing_ideal_homogeneous_iff hg).1 hmem

attribute [local instance] MvPolynomial.gradedAlgebra in
theorem vanishing_ideal_is_prime_vanishing_ideal_projective [Infinite F] {Q : Set (Projectivization F (Fin (M + 1) → F))}
    (hQ : Q.Infinite) (hmax : ∀ Q' ⊆ Q, Q'.Infinite → vanishing_ideal_vanishing_ideal_projective Q' = vanishing_ideal_vanishing_ideal_projective Q) :
    (vanishing_ideal_vanishing_ideal_projective Q).IsPrime := by
  have hhom : (vanishing_ideal_vanishing_ideal_projective Q).IsHomogeneous (homogeneousSubmodule (Fin (M + 1)) F) := by
    intro i r hr
    rw [← DirectSum.Decomposition.decompose'_eq, decomposition.decompose'_apply]
    exact homogeneous_component_in_vanishing_ideal hr i
  refine hhom.isPrime_of_homogeneous_mem_or_mem ?_ ?_
  · intro htop
    obtain ⟨x, hx⟩ := hQ.nonempty
    have h1 : (1 : MvPolynomial (Fin (M + 1)) F) ∈ vanishing_ideal_vanishing_ideal_projective Q := htop ▸ Submodule.mem_top
    simpa using (mem_vanishing_ideal_homogeneous_iff (isHomogeneous_one _ _)).1 h1 x hx
  · rintro a b ⟨d₁, ha⟩ ⟨d₂, hb⟩ hab
    rw [mem_homogeneousSubmodule] at ha hb
    have fatou_component := (mem_vanishing_ideal_homogeneous_iff (ha.mul hb)).1 hab
    rw [mem_vanishing_ideal_homogeneous_iff ha, mem_vanishing_ideal_homogeneous_iff hb]
    by_cases hA : {x ∈ Q | aeval x.rep a = 0}.Infinite
    · exact Or.inl (infinite_vanishing_implies_all_vanishing hmax ha hA)
    · refine Or.inr (infinite_vanishing_implies_all_vanishing hmax hb ?_)
      have hcov : Q ⊆ {x ∈ Q | aeval x.rep a = 0} ∪ {x ∈ Q | aeval x.rep b = 0} := by
        intro x hx
        have h := fatou_component x hx
        rw [map_mul, mul_eq_zero] at h
        rcases h with h | h
        exacts [Or.inl ⟨hx, h⟩, Or.inr ⟨hx, h⟩]
      exact (Set.infinite_union.1 (hQ.mono hcov)).resolve_left hA

def of_level_set_bound (q : Polynomial F) (i b : Fin (M + 1)) : MvPolynomial (Fin (M + 1)) F :=
  ∑ k ∈ Finset.range (q.natDegree + 1), C (q.coeff k) * X i ^ k * X b ^ (q.natDegree - k)

theorem homogenize_two_vars_is_homogeneous (q : Polynomial F) (i b : Fin (M + 1)) :
    (of_level_set_bound q i b).IsHomogeneous q.natDegree := by
  refine IsHomogeneous.sum _ _ _ fun k hk => ?_
  have hk' : k + (q.natDegree - k) = q.natDegree := by
    rw [Finset.mem_range] at hk
    omega
  have := ((isHomogeneous_C _ (q.coeff k)).mul ((isHomogeneous_X F i).pow k)).mul
    ((isHomogeneous_X F b).pow (q.natDegree - k))
  convert this using 1
  simp only [zero_add, one_mul]
  omega

theorem homogenize_two_vars_eval {L : Type} [Field L] [Algebra F L] (q : Polynomial F) (i b : Fin (M + 1))
    (v : Fin (M + 1) → L) (hb : v b ≠ 0) :
    aeval v (of_level_set_bound q i b) = v b ^ q.natDegree * Polynomial.aeval (v i / v b) q := by
  rw [of_level_set_bound, map_sum, Polynomial.aeval_eq_sum_range, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ q.natDegree := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  obtain ⟨m, hm⟩ : ∃ m, q.natDegree = k + m := ⟨_, (Nat.add_sub_cancel' hk').symm⟩
  rw [hm, Nat.add_sub_cancel_left]
  simp only [map_mul, map_pow, aeval_X, aeval_C, Algebra.smul_def, div_pow]
  field_simp
  ring

theorem aeval_via_quotient (V : projective_scheme_data F) (p : MvPolynomial (Fin (V.M + 1)) F) :
    aeval V.coeff_in_W_of_sum_mem p = algebraMap _ V.homogeneous_fraction_ring (Ideal.Quotient.mk V.ideal p) := by
  have : (aeval V.coeff_in_W_of_sum_mem : MvPolynomial (Fin (V.M + 1)) F →ₐ[F] V.homogeneous_fraction_ring) =
      (IsScalarTower.toAlgHom F (MvPolynomial (Fin (V.M + 1)) F ⧸ V.ideal) V.homogeneous_fraction_ring).comp
        (Ideal.Quotient.mkₐ F V.ideal) := by
    ext i
    simp [projective_scheme_data.coeff_in_W_of_sum_mem]
  rw [this]
  rfl

theorem mem_ideal_iff_aeval_zero_vanishing_ideal_projective (V : projective_scheme_data F) (p : MvPolynomial (Fin (V.M + 1)) F) :
    p ∈ V.ideal ↔ aeval V.coeff_in_W_of_sum_mem p = 0 := by
  rw [aeval_via_quotient, IsFractionRing.to_map_eq_zero_iff, Ideal.Quotient.eq_zero_iff_mem]

abbrev mk_valuation_data_vanishing_ideal_projective (Q : Set (Projectivization F (Fin (M + 1) → F))) (hp : (vanishing_ideal_vanishing_ideal_projective Q).IsPrime)
    (hh : ∀ p ∈ vanishing_ideal_vanishing_ideal_projective Q, ∀ d, homogeneousComponent d p ∈ vanishing_ideal_vanishing_ideal_projective Q) (b : Fin (M + 1))
    (hb : X b ∉ vanishing_ideal_vanishing_ideal_projective Q) : projective_scheme_data F where
  M := M
  ideal := vanishing_ideal_vanishing_ideal_projective Q
  isPrime := hp
  homogeneous := hh
  relevant := ⟨b, hb⟩

theorem valuation_data_finitely_generated (V : projective_scheme_data F) : V.function_field_adjoin.FG := by
  have hfin : {y | ∃ i j, X j ∉ V.ideal ∧ y = V.coeff_in_W_of_sum_mem i / V.coeff_in_W_of_sum_mem j}.Finite :=
    (Set.finite_range fun nat_log_eval : Fin (V.M + 1) × Fin (V.M + 1) => V.coeff_in_W_of_sum_mem nat_log_eval.1 / V.coeff_in_W_of_sum_mem nat_log_eval.2).subset
      fun _ ⟨i, j, _, hy⟩ => ⟨(i, j), hy.symm⟩
  exact ⟨hfin.toFinset, by rw [Set.Finite.coe_toFinset]; rfl⟩

theorem adjoin_is_finite_degree (V : projective_scheme_data F) : ∃ n, has_transcendence_basis F V.function_field_adjoin n ∧
    (n = 0 → Algebra.IsAlgebraic F V.function_field_adjoin) := by
  have : Algebra.EssFiniteType F V.function_field_adjoin :=
    IntermediateField.essFiniteType_iff.2 (valuation_data_finitely_generated V)
  obtain ⟨s, hs⟩ := exists_finset_isTranscendenceBasis F V.function_field_adjoin
  refine ⟨s.card, ⟨_, hs.comp_equiv s.equivFin.symm⟩, fun h0 => ?_⟩
  have : IsEmpty s := Finset.isEmpty_coe_sort.2 (Finset.card_eq_zero.1 h0)
  exact hs.isEmpty_iff_isAlgebraic.1 this

theorem projective_set_finite_from_algebraic_condition {Q : Set (Projectivization F (Fin (M + 1) → F))}
    (hp : (vanishing_ideal_vanishing_ideal_projective Q).IsPrime) (hh : ∀ p ∈ vanishing_ideal_vanishing_ideal_projective Q, ∀ d, homogeneousComponent d p ∈ vanishing_ideal_vanishing_ideal_projective Q)
    (b : Fin (M + 1)) (hb : X b ∉ vanishing_ideal_vanishing_ideal_projective Q) (h_log_bound_30 : {x ∈ Q | x.rep b = 0}.Finite)
    (halg : Algebra.IsAlgebraic F (mk_valuation_data_vanishing_ideal_projective Q hp hh b hb).function_field_adjoin) : Q.Finite := by
  classical
  have hcb : (mk_valuation_data_vanishing_ideal_projective Q hp hh b hb).coeff_in_W_of_sum_mem b ≠ 0 := by
    simpa using (mem_ideal_iff_aeval_zero_vanishing_ideal_projective (mk_valuation_data_vanishing_ideal_projective Q hp hh b hb) (X b)).not.1 hb
  let r : Fin (M + 1) → (mk_valuation_data_vanishing_ideal_projective Q hp hh b hb).function_field_adjoin := fun i =>
    ⟨(mk_valuation_data_vanishing_ideal_projective Q hp hh b hb).coeff_in_W_of_sum_mem i / (mk_valuation_data_vanishing_ideal_projective Q hp hh b hb).coeff_in_W_of_sum_mem b,
      IntermediateField.subset_adjoin _ _ ⟨i, b, hb, rfl⟩⟩
  choose q zero_character_bounded_denominator hqr using fun i => halg.isAlgebraic (r i)
  have hG : ∀ i, of_level_set_bound (q i) i b ∈ vanishing_ideal_vanishing_ideal_projective Q := by
    intro i
    have h := congrArg (IntermediateField.val (mk_valuation_data_vanishing_ideal_projective Q hp hh b hb).function_field_adjoin) (hqr i)
    rw [← Polynomial.aeval_algHom_apply, map_zero] at h
    refine (mem_ideal_iff_aeval_zero_vanishing_ideal_projective (mk_valuation_data_vanishing_ideal_projective Q hp hh b hb) (of_level_set_bound (q i) i b)).2 ?_
    rw [homogenize_two_vars_eval _ _ _ _ hcb]
    exact mul_eq_zero_of_right _ h
  have bounded_integral_power_and_root : ∀ x ∈ Q, x.rep b ≠ 0 → ∀ i, x.rep i / x.rep b ∈ (q i).roots.toFinset := by
    intro x hx hxb i
    have h := (mem_vanishing_ideal_homogeneous_iff (homogenize_two_vars_is_homogeneous _ _ _)).1 (hG i) x hx
    rw [homogenize_two_vars_eval _ _ _ _ hxb, mul_eq_zero] at h
    rw [Multiset.mem_toFinset, Polynomial.mem_roots (zero_character_bounded_denominator i), Polynomial.IsRoot,
      ← Polynomial.coe_aeval_eq_eval]
    exact h.resolve_left (pow_ne_zero _ hxb)
  have hsub : {x ∈ Q | x.rep b ≠ 0}.Finite := by
    refine Set.Finite.of_finite_image (f := fun x i => x.rep i / x.rep b) ?_ ?_
    · refine (Set.Finite.pi (t := fun i => ((q i).roots.toFinset : Set F))
        fun i => Finset.finite_toSet _).subset ?_
      rintro _ ⟨x, ⟨hx, hxb⟩, rfl⟩ i _
      exact bounded_integral_power_and_root x hx hxb i
    · rintro x ⟨_, hxb⟩ y ⟨_, hyb⟩ hxy
      calc x = Projectivization.mk F x.rep x.rep_nonzero := (Projectivization.mk_rep x).symm
        _ = Projectivization.mk F y.rep y.rep_nonzero := by
          refine (Projectivization.mk_eq_mk_iff' F _ _ _ _).2
            ⟨x.rep b / y.rep b, funext fun i => ?_⟩
          have h := congrFun hxy i
          simp only at h
          rw [div_eq_div_iff hxb hyb] at h
          rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, div_eq_iff hyb]
          linear_combination -h
        _ = y := Projectivization.mk_rep y
  refine (h_log_bound_30.union hsub).subset fun x hx => ?_
  by_cases h : x.rep b = 0
  exacts [Or.inl ⟨hx, h⟩, Or.inr ⟨hx, h⟩]

end bounded_height_framework.main_multivariable_approximation.vanishing_ideal_projective

namespace bounded_height_framework.main_multivariable_approximation

open vanishing_ideal_projective

theorem infinite_set_ideal_approximation_main_multivariable_approximation_3 : infinite_set_ideal_approximation_main_multivariable_approximation_2 := by
  intro F _ M P hP
  have := infinite_projective_set_implies_infinite_field hP
  obtain ⟨Q, hQP, hQ, hmax⟩ := exists_maximal_no_positive_vertical P hP
  obtain ⟨x₀, hx₀⟩ := hQ.nonempty
  obtain ⟨b, hb⟩ : ∃ b, x₀.rep b ≠ 0 := by
    simpa using Function.ne_iff.1 x₀.rep_nonzero
  have h_witness_72 : X b ∉ vanishing_ideal_vanishing_ideal_projective Q := fun h => hb (by
    simpa using (mem_vanishing_ideal_homogeneous_iff (isHomogeneous_X F b)).1 h x₀ hx₀)
  have hp := vanishing_ideal_is_prime_vanishing_ideal_projective hQ hmax
  have hh : ∀ p ∈ vanishing_ideal_vanishing_ideal_projective Q, ∀ d, homogeneousComponent d p ∈ vanishing_ideal_vanishing_ideal_projective Q :=
    fun _ hp d => homogeneous_component_in_vanishing_ideal hp d
  have h_log_bound_30 : {x ∈ Q | x.rep b = 0}.Finite := by
    by_contra hinf
    refine h_witness_72 ((mem_vanishing_ideal_homogeneous_iff (isHomogeneous_X F b)).2 ?_)
    exact infinite_vanishing_implies_all_vanishing hmax (isHomogeneous_X F b) (by simpa using hinf)
  obtain ⟨n, pred_trace, h0⟩ := adjoin_is_finite_degree (mk_valuation_data_vanishing_ideal_projective Q hp hh b h_witness_72)
  refine ⟨mk_valuation_data_vanishing_ideal_projective Q hp hh b h_witness_72, rfl, n, Q,
    Nat.pos_of_ne_zero fun hn => hQ (projective_set_finite_from_algebraic_condition hp hh b h_witness_72 h_log_bound_30 (h0 hn)), pred_trace, hQP,
    fun g e hg => ⟨?_, infinite_vanishing_implies_all_vanishing hmax hg, hQ⟩⟩
  change _ ↔ rename (fun i : Fin (M + 1) => i) g ∈ vanishing_ideal_vanishing_ideal_projective Q
  rw [show (fun i : Fin (M + 1) => i) = id from rfl, rename_id, AlgHom.id_apply]
  exact (mem_vanishing_ideal_homogeneous_iff hg).symm

end bounded_height_framework.main_multivariable_approximation
