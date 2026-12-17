module

public import Proofs.bivariate_poly_bijection

@[expose] public section

noncomputable section
namespace bounded_height_framework.valid_construction.bivariate_transcendence_valuation
open Polynomial

namespace cubic_substitution_nonvanishing

def box_set (c : ℚ) : ℚ[X] →+* ℚ[X] := (aeval (C c * X ^ 3)).toRingHom

theorem map_cubic_sub_eval (c : ℚ) (q : ℚ[X]) (R : lie_adjoint_and_bilinear_forms) :
    (R.map (box_set c)).eval q = aevalAeval (C c * X ^ 3) q R := by
  induction R using Polynomial.induction_on with
  | C r => rw [Polynomial.map_C, eval_C, aevalAeval_C]; rfl
  | add p r hp hr => simp only [Polynomial.map_add, eval_add, map_add, hp, hr]
  | monomial n r hr =>
    rw [Polynomial.map_mul, Polynomial.map_pow, map_X, eval_mul, eval_pow, eval_X, map_mul, map_pow,
      aevalAeval_Y, Polynomial.map_C, eval_C, aevalAeval_C]
    rfl

theorem cubic_sub_eval_pointwise (c s : ℚ) (r : ℚ[X]) : (box_set c r).eval s = r.eval (c * s ^ 3) := by
  change eval s (aeval (C c * X ^ 3) r) = _
  rw [← comp_eq_aeval]
  simp

theorem cubic_sub_eval_two_vars (c s θ : ℚ) (R : lie_adjoint_and_bilinear_forms) :
    (R.map (box_set c)).evalEval s θ = R.evalEval (c * s ^ 3) θ := by
  induction R using Polynomial.induction_on with
  | C r => rw [Polynomial.map_C, evalEval_C, evalEval_C, cubic_sub_eval_pointwise]
  | add p r hp hr => simp only [Polynomial.map_add, evalEval_add, hp, hr]
  | monomial n r hr =>
    rw [Polynomial.map_mul, Polynomial.map_pow, map_X, evalEval_mul, evalEval_mul, evalEval_pow,
      evalEval_pow, evalEval_X, evalEval_X, Polynomial.map_C, evalEval_C, evalEval_C, cubic_sub_eval_pointwise]

theorem eval_two_vars_decomposition (x y : ℚ) (G : lie_adjoint_and_bilinear_forms) : G.evalEval x y = (G.map (evalRingHom x)).eval y := by
  induction G using Polynomial.induction_on with
  | C r => simp [evalEval_C]
  | add p r hp hr => simp [Polynomial.map_add, hp, hr]
  | monomial n r _ => simp [evalEval_C]

theorem nonzero_poly_nonvanishing_infinite {G : lie_adjoint_and_bilinear_forms} (hG : G ≠ 0) : {z : ℚ × ℚ | ev G z ≠ 0}.Infinite := by
  obtain ⟨x, hx⟩ : ∃ x : ℚ, G.leadingCoeff.eval x ≠ 0 := by
    by_contra! h
    exact leadingCoeff_ne_zero.mpr hG (Polynomial.funext fun x => by simpa using h x)
  have hP : G.map (evalRingHom x) ≠ 0 := by
    intro h0
    apply hx
    simpa [coeff_map] using congrArg (coeff · G.natDegree) h0
  refine ((finite_setOfPred_isRoot hP).infinite_compl.image
    (f := Prod.mk x) fun y _ y' _ h => (Prod.mk.inj h).2).mono ?_
  rintro _ ⟨y, hy, rfl⟩
  simpa [ev, eval_two_vars_decomposition] using hy

theorem no_injective_ev_with_finite_complement_zeros {f G : lie_adjoint_and_bilinear_forms} (hG : G ≠ 0) (hf : Function.Injective (ev f))
    (h : (ev f '' {z | ev G z = 0})ᶜ.Finite) : False := by
  refine ((nonzero_poly_nonvanishing_infinite hG).image hf.injOn).mono ?_ h
  rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, hwz⟩
  exact hz (hf hwz ▸ hw)

theorem evaluation_of_sl2_at_point {H : lie_adjoint_and_bilinear_forms} (hH : H ≠ 0) {z : ℚ × ℚ} (hz : ev H z = 0) :
    ∃ G ∈ (UniqueFactorizationMonoid.factors H).toFinset, ev G z = 0 := by
  obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.factors_prod hH
  rw [← hu, ev, evalEval_mul, evalEval_multiset_prod, mul_eq_zero, Multiset.prod_eq_zero_iff] at hz
  rcases hz with hz | hz
  · obtain ⟨G, hG, h_last_component_4⟩ := Multiset.mem_map.mp hz
    exact ⟨G, Multiset.mem_toFinset.mpr hG, h_last_component_4⟩
  · exact absurd hz (u.isUnit.map (evalEvalRingHom z.1 z.2)).ne_zero

theorem prime_eq_prime_times_cube_implies_equal {p p' : ℕ} (hp : p.Prime) (hp' : p'.Prime) {r : ℚ}
    (h : (p : ℚ) = p' * r ^ 3) : p = p' := by
  by_contra kernel_nonzero
  have : Fact p.Prime := ⟨hp⟩
  have : Fact p'.Prime := ⟨hp'⟩
  have hr : r ≠ 0 := by
    rintro rfl
    simp [hp.ne_zero] at h
  have h' := congrArg (padicValRat p) h
  rw [padicValRat.self hp.one_lt,
    padicValRat.mul (by exact_mod_cast hp'.ne_zero) (pow_ne_zero 3 hr), padicValRat.pow,
    padicValRat.of_nat, padicValNat_primes kernel_nonzero] at h'
  omega

end cubic_substitution_nonvanishing

open cubic_substitution_nonvanishing in
theorem main_result_129 : cubic_substitution_nonvanishing := by
  intro h_poly_identity h_denom_clearing h_f f H a b hab hH h_bij hbij
  classical
  set S := (UniqueFactorizationMonoid.factors H).toFinset
  have hirr : ∀ G ∈ S, Irreducible G := fun G hG =>
    UniqueFactorizationMonoid.irreducible_of_factor G (Multiset.mem_toFinset.mp hG)
  set T := S.filter fun G => ¬ (ev f '' {z | ev G z = 0}).Finite with ht_def
  have hT : ∀ G ∈ T, ∃ R : lie_adjoint_and_bilinear_forms, R.Monic ∧ Irreducible R ∧ 2 ≤ R.natDegree ∧
      {z | ev G z = 0 ∧ ∀ θ, R.evalEval ((ev f z - a) / (ev f z - b)) θ ≠ 0}.Finite := by
    intro G hG
    rw [Finset.mem_filter] at hG
    rcases h_denom_clearing f G a b (hirr G hG.1) hab with h | h | h
    · exact absurd h hG.2
    · exact (no_injective_ev_with_finite_complement_zeros (hirr G hG.1).ne_zero hbij.1 h).elim
    · exact h
  choose! R quadratic_fourier_bound h_ev_eq h_has_fderiv h_mem_span_7 using hT
  obtain ⟨p, hp, h_has_fderiv_2⟩ : ∃ p : ℕ, p.Prime ∧
      ∀ G ∈ T, ∀ q : ℚ[X], aevalAeval (C (p : ℚ) * X ^ 3) q (R G) ≠ 0 := by
    have hfin : {p : ℕ | p.Prime ∧
        ∃ G ∈ T, ∃ q : ℚ[X], aevalAeval (C (p : ℚ) * X ^ 3) q (R G) = 0}.Finite := by
      refine (T.finite_toSet.biUnion fun G hG => (Set.Subsingleton.finite ?_ :
        {p : ℕ | p.Prime ∧ ∃ q : ℚ[X], aevalAeval (C (p : ℚ) * X ^ 3) q (R G) = 0}.Finite)).subset
        ?_
      · rintro p ⟨hp, q, hq⟩ p' ⟨hp', q', hq'⟩
        obtain ⟨r, hr⟩ := h_f (R G) p p' q q' (quadratic_fourier_bound G hG) (h_ev_eq G hG) (h_has_fderiv G hG)
          (by exact_mod_cast hp.ne_zero) (by exact_mod_cast hp'.ne_zero) hq hq'
        exact prime_eq_prime_times_cube_implies_equal hp hp' hr
      · rintro p ⟨hp, G, hG, q, hq⟩
        exact Set.mem_biUnion (Finset.mem_coe.mpr hG) ⟨hp, q, hq⟩
    obtain ⟨p, hp, hpn⟩ := (Nat.infinite_setOfPred_prime.sdiff hfin).nonempty
    exact ⟨p, hp, fun G hG q hq => hpn ⟨hp, G, hG, q, hq⟩⟩
  set c : ℚ := (p : ℚ)
  have hc : c ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  set R' := ∏ G ∈ T, (R G).map (box_set c) with r'_def
  have monic_prod : R'.Monic := monic_prod_of_monic _ _ fun G hG => (quadratic_fourier_bound G hG).map _
  have r_eval_ne_zero : ∀ q : ℚ[X], R'.eval q ≠ 0 := by
    intro q
    rw [r'_def, eval_prod, Finset.prod_ne_zero_iff]
    intro G hG
    rw [map_cubic_sub_eval]
    exact h_has_fderiv_2 G hG q
  have house_one_le_one_house_function_and_theta_polynomials : {s : ℚ | c * s ^ 3 = 1}.Finite := by
    refine Set.Subsingleton.finite fun s hs s' hs' => (Odd.pow_injective ⟨1, rfl⟩ ?_ : s = s')
    exact mul_left_cancel₀ hc (hs.trans hs'.symm)
  set A := {s : ℚ | ∀ θ, R'.evalEval s θ ≠ 0} \ {s | c * s ^ 3 = 1}
  have hA : A.Infinite := (h_poly_identity R' monic_prod r_eval_ne_zero).sdiff house_one_le_one_house_function_and_theta_polynomials
  let e := Equiv.ofBijective _ hbij
  let t : ℚ → ℚ := fun s => (a - b * (c * s ^ 3)) / (1 - c * s ^ 3)
  let Φ : ℚ → ℚ × ℚ := fun s => e.symm (t s)
  have hΦ : ∀ s, ev f (Φ s) = t s := fun s => e.apply_symm_apply _
  have hden : ∀ s ∈ A, 1 - c * s ^ 3 ≠ 0 := fun s hs => sub_ne_zero.mpr (Ne.symm hs.2)
  have ht : Set.InjOn t A := by
    intro s hs s' hs' h
    simp only [t] at h
    rw [div_eq_div_iff (hden s hs) (hden s' hs')] at h
    have h3 : (a - b) * (c * s ^ 3 - c * s' ^ 3) = 0 := by linear_combination h
    rcases mul_eq_zero.mp h3 with h3 | h3
    · exact absurd (sub_eq_zero.mp h3) hab
    · exact Odd.pow_injective ⟨1, rfl⟩ (mul_left_cancel₀ hc (sub_eq_zero.mp h3))
  have phi_injective_2 : Set.InjOn Φ A := fun s hs s' hs' h => ht hs hs' (by rw [← hΦ, ← hΦ, h])
  have hrel : ∀ s ∈ A, c * s ^ 3 * (ev f (Φ s) - b) = ev f (Φ s) - a := by
    intro s hs
    have := hden s hs
    rw [hΦ]
    simp only [t]
    field_simp
    ring
  have h_ratio_in_oval : ∀ s ∈ A, (ev f (Φ s) - a) / (ev f (Φ s) - b) = c * s ^ 3 := by
    intro s hs
    have hb : ev f (Φ s) - b ≠ 0 := by
      intro h0
      have := hrel s hs
      rw [h0, mul_zero] at this
      exact hab (by linarith [sub_eq_zero.mp h0])
    rw [div_eq_iff hb, hrel s hs]
  set F := {z : ℚ × ℚ | ev H z ≠ 0 ∧ ∃ s : ℚ, c * s ^ 3 * (ev f z - b) = ev f z - a}
  have hF : (A ∩ Φ ⁻¹' F).Finite :=
    Set.Finite.of_finite_image ((h_bij c hc).subset (Set.image_subset_iff.mpr fun _ h => h.2))
      (phi_injective_2.mono Set.inter_subset_left)
  obtain ⟨G, h_log_height_7, hG⟩ : ∃ G ∈ S, {s | s ∈ A \ Φ ⁻¹' F ∧ ev G (Φ s) = 0}.Infinite := by
    by_contra hcon
    simp only [not_exists, not_and, Set.not_infinite] at hcon
    refine hA ((hF.union (S.finite_toSet.biUnion hcon)).subset ?_)
    intro s hs
    by_cases hsF : Φ s ∈ F
    · exact Or.inl ⟨hs, hsF⟩
    · have h_alg_indep_apply : ev H (Φ s) = 0 := by
        by_contra h0
        exact hsF ⟨h0, s, hrel s hs⟩
      obtain ⟨G, hG, h_last_component_4⟩ := evaluation_of_sl2_at_point hH h_alg_indep_apply
      exact Or.inr (Set.mem_biUnion (Finset.mem_coe.mpr hG) ⟨⟨hs, hsF⟩, h_last_component_4⟩)
  have hsub : {s | s ∈ A \ Φ ⁻¹' F ∧ ev G (Φ s) = 0} ⊆ A := fun s hs => hs.1.1
  by_cases subordinate_pair_2 : G ∈ T
  ·
    refine hG (Set.Finite.of_finite_image ((h_mem_span_7 G subordinate_pair_2).subset ?_) (phi_injective_2.mono hsub))
    rintro _ ⟨s, hs, rfl⟩
    refine ⟨hs.2, fun θ => ?_⟩
    rw [h_ratio_in_oval s hs.1.1, ← cubic_sub_eval_two_vars]
    have := hs.1.1.1 θ
    rw [r'_def, evalEval_prod, Finset.prod_ne_zero_iff] at this
    exact this G subordinate_pair_2
  ·
    rw [ht_def, Finset.mem_filter, not_and, not_not] at subordinate_pair_2
    refine hG (Set.Finite.of_finite_image ((subordinate_pair_2 h_log_height_7).subset ?_) (ht.mono hsub))
    rintro _ ⟨s, hs, rfl⟩
    exact ⟨Φ s, hs.2, hΦ s⟩

end bounded_height_framework.valid_construction.bivariate_transcendence_valuation
