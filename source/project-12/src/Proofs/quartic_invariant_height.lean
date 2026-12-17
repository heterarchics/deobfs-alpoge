import Proofs.field_parametrization
import Proofs.transcendence_conjectures

noncomputable section

namespace bounded_height_framework.quartic_invariant_dependence_conjectures

open NumberField IsDedekindDomain Height Module bounded_height_framework.valuation_dichotomy_main bounded_height_framework.valuation_dichotomy_main.Field bounded_height_framework.valuation_derivation_framework bounded_height_framework.valuation_derivation_core

namespace height_bounds_and_valuations

theorem ring_hom_preserves_quartic_invariant {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (u : Fin 4 → R) :
    f (quartic_invariant u) = quartic_invariant (f ∘ u) := by
  simp only [quartic_invariant, discriminant_like_poly_quartic_invariant_dependence_conjectures, Function.comp_apply, map_sub, map_mul, map_add, map_pow, map_ofNat]

theorem invariant_scaling_degree8 {R : Type} [CommRing R] (c : R) (u : Fin 4 → R) :
    quartic_invariant (c • u) = c ^ 8 * quartic_invariant u := by
  simp only [quartic_invariant, discriminant_like_poly_quartic_invariant_dependence_conjectures, Pi.smul_apply, smul_eq_mul]
  ring

theorem finite_exceptional_set_height_bounds_and_valuations_3 {F : Type} [Field F] [CharZero F] (j : Fin 3) :
    {r : F | quartic_invariant ((![2, -1, r, -1 - r] : Fin 4 → F) ∘ swap_properties j) = 0}.Finite := by
  let V : Fin 4 → Polynomial F := ![Polynomial.C 2, -1, Polynomial.X, -1 - Polynomial.X]
  let p : Polynomial F := quartic_invariant (V ∘ swap_properties j)
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ r : F, p.eval r = quartic_invariant ((![2, -1, r, -1 - r] : Fin 4 → F) ∘ swap_properties j) := by
    intro r
    have h := ring_hom_preserves_quartic_invariant (Polynomial.evalRingHom r) (V ∘ swap_properties j)
    rw [Polynomial.coe_evalRingHom] at h
    rw [h]
    congr 1
    funext i
    simp only [Function.comp_apply]
    generalize swap_properties j i = k
    fin_cases k <;> simp [V]
  have hp : p ≠ 0 := by
    intro h0
    have h1 := homogeneous_form_eval_diophantine_approximation_main_2 1
    rw [h0, Polynomial.eval_zero] at h1
    fin_cases j <;> norm_num [quartic_invariant, discriminant_like_poly_quartic_invariant_dependence_conjectures, swap_properties, Equiv.swap_apply_def] at h1
  refine (Polynomial.finite_setOfPred_isRoot hp).subset fun r hr => ?_
  simp only [Set.mem_ofPred_eq, Polynomial.IsRoot, homogeneous_form_eval_diophantine_approximation_main_2] at hr ⊢
  exact hr

theorem inverse_bounded {α : Type} (s : Set α) (hs : s.Finite) (f : α → ℝ) :
    ∃ M : ℝ, ∀ x ∈ s, f x ≤ M := by
  obtain ⟨M, hM⟩ := (hs.image f).bddAbove
  exact ⟨M, fun x hx => hM ⟨x, hx, rfl⟩⟩

theorem scaled_gamma_error_bound {F : Type} [Field F] [NumberField F] (a : Fin 4 → F) (i j : Fin 4) :
    logHeight₁ (a i / a j) ≤ logHeight a := by
  rw [logHeight₁_div_eq_logHeight]
  have h : ![a i, a j] = a ∘ ![i, j] := by
    funext k
    fin_cases k <;> rfl
  rw [h]
  exact logHeight_comp_le _ _

theorem finiteness_from_height_bound {F : Type} [Field F] [NumberField F]
    (T : Set (Projectivization F (Fin 4 → F))) (B : ℝ)
    (h : ∀ P ∈ T, ∀ i j, logHeight₁ ((P.rep i / P.rep j) ^ 8) ≤ B) : T.Finite := by
  have hR := NumberField.finite_setOfPred_logHeight₁_le F (B / 8)
  have hI : Set.InjOn (fun P : Projectivization F (Fin 4 → F) => fun i j => P.rep i / P.rep j)
      T := by
    intro P _ Q _ hPQ
    obtain ⟨k, hk⟩ : ∃ k, P.rep k ≠ 0 := by
      by_contra hc
      push Not at hc
      exact P.rep_nonzero (funext hc)
    have e : ∀ i, P.rep i / P.rep k = Q.rep i / Q.rep k := fun i => congrFun (congrFun hPQ i) k
    have hk' : Q.rep k ≠ 0 := by
      intro h0
      have h1 := e k
      rw [div_self hk, h0, div_zero] at h1
      exact one_ne_zero h1
    rw [← P.mk_rep, ← Q.mk_rep, Projectivization.mk_eq_mk_iff']
    refine ⟨P.rep k / Q.rep k, funext fun i => ?_⟩
    have h1 := e i
    rw [div_eq_div_iff hk hk'] at h1
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [div_mul_eq_mul_div, div_eq_iff hk']
    linear_combination -h1
  have hfin : (Set.pi Set.univ fun _ : Fin 4 => Set.pi Set.univ fun _ : Fin 4 =>
      {x : F | logHeight₁ x ≤ B / 8}).Finite :=
    Set.Finite.pi fun _ => Set.Finite.pi fun _ => hR
  refine Set.Finite.of_finite_image (hfin.subset ?_) hI
  rintro _ ⟨P, hP, rfl⟩
  simp only [Set.mem_pi, Set.mem_univ, Set.mem_ofPred_eq, forall_const]
  intro i j
  have h1 := h P hP i j
  rw [logHeight₁_pow] at h1
  push_cast at h1
  linarith


def valuation_is_eighth_power {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) (w : F) : Prop :=
  ∃ n : ℤ, v.valuation F w = WithZero.exp (8 * n)

def unit_at_all_valuations_outside_S {F : Type} [Field F] [NumberField F] (S : Set (HeightOneSpectrum (𝓞 F))) (w : F) :
    Prop :=
  ∀ v ∉ S, w = 0 ∨ valuation_is_eighth_power v w

theorem eighth_power_is_unit {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) {x : F}
    (hx : x ≠ 0) : valuation_is_eighth_power v (x ^ 8) := by
  obtain ⟨k, hk⟩ := bounded_height_framework.valuation_dichotomy_main.Field.field_lemma_trivial.valuation_is_integer_power v hx
  refine ⟨k, ?_⟩
  rw [map_pow, hk, ← WithZero.exp_nsmul, nsmul_eq_mul]
  norm_cast

theorem unit_neg_height_bounds_and_valuations_3 {F : Type} [Field F] [NumberField F] {v : HeightOneSpectrum (𝓞 F)} {w : F}
    (h : valuation_is_eighth_power v w) : valuation_is_eighth_power v (-w) := by
  obtain ⟨n, hn⟩ := h
  exact ⟨n, by rw [Valuation.map_neg, hn]⟩

theorem unit_div_x {F : Type} [Field F] [NumberField F] {v : HeightOneSpectrum (𝓞 F)} {w w' : F}
    (h : valuation_is_eighth_power v w) (h' : valuation_is_eighth_power v w') : valuation_is_eighth_power v (w / w') := by
  obtain ⟨n, hn⟩ := h
  obtain ⟨m, hm⟩ := h'
  refine ⟨n - m, ?_⟩
  rw [map_div₀, hn, hm, ← WithZero.exp_sub]
  congr 1
  ring

theorem eighth_power_satisfies_predicate {F : Type} [Field F] [NumberField F] (S : Set (HeightOneSpectrum (𝓞 F)))
    (x : F) :
    unit_at_all_valuations_outside_S S (x ^ 8) := by
  intro v _
  by_cases hx : x = 0
  · left
    rw [hx]
    ring
  · exact Or.inr (eighth_power_is_unit v hx)

theorem predicate_neg_height_bounds_and_valuations_3 {F : Type} [Field F] [NumberField F] {S : Set (HeightOneSpectrum (𝓞 F))} {w : F}
    (h : unit_at_all_valuations_outside_S S w) : unit_at_all_valuations_outside_S S (-w) := by
  intro v boolean_component_weight
  rcases h v boolean_component_weight with h0 | h0
  · left
    rw [h0, neg_zero]
  · exact Or.inr (unit_neg_height_bounds_and_valuations_3 h0)

theorem predicate_mul_two {F : Type} [Field F] [NumberField F] {S : Set (HeightOneSpectrum (𝓞 F))}
    (h2 : ∀ v ∉ S, v.valuation F 2 = 1) {w : F} (h : unit_at_all_valuations_outside_S S w) : unit_at_all_valuations_outside_S S (2 * w) := by
  intro v boolean_component_weight
  rcases h v boolean_component_weight with h0 | ⟨n, hn⟩
  · left
    rw [h0, mul_zero]
  · exact Or.inr ⟨n, by rw [map_mul, h2 v boolean_component_weight, one_mul, hn]⟩

theorem predicate_implies_height_bounds_and_valuations_3 {F : Type} [Field F] [NumberField F] (S : Set (HeightOneSpectrum (𝓞 F)))
    (a : Fin 4 → F) (h : ∀ i, unit_at_all_valuations_outside_S S (a i)) : normalization_structure S a := by
  intro v boolean_component_weight k hk i
  rw [map_div₀]
  rcases h i v boolean_component_weight with h0 | ⟨n, hn⟩
  · right
    rw [h0, map_zero, zero_div]
    exact zero_le
  rcases h k v boolean_component_weight with h0 | ⟨m, hm⟩
  · right
    rw [h0, map_zero, div_zero]
    exact zero_le
  have hle := hk i
  rw [hn, hm, WithZero.exp_le_exp] at hle
  rw [hn, hm, ← WithZero.exp_sub]
  rcases eq_or_lt_of_le hle with he | hlt
  · left
    rw [he, sub_self, WithZero.exp_zero]
  · right
    rw [WithZero.exp_le_exp]
    omega

theorem no_solution_g_sq_eq_neg32q {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
    (boolean_component_weight : v.valuation F 2 = WithZero.exp (-1 : ℤ)) (g q : F) (hg : g ≠ 0) (hq : valuation_is_eighth_power v q)
    (h : g ^ 2 = -32 * q) : False := by
  obtain ⟨m, hm⟩ := bounded_height_framework.valuation_dichotomy_main.Field.field_lemma_trivial.valuation_is_integer_power v hg
  obtain ⟨n, hn⟩ := hq
  have h32 : (-32 : F) = -(2 ^ 5) := by norm_num
  have h1 := congrArg (fun w => v.valuation F w) h
  rw [map_pow, map_mul, h32, Valuation.map_neg, map_pow, boolean_component_weight, hm, hn, ← WithZero.exp_nsmul,
    ← WithZero.exp_nsmul, ← WithZero.exp_add, WithZero.exp_inj] at h1
  simp only [nsmul_eq_mul] at h1
  push_cast at h1
  omega

theorem logHeight_ratio_bound_height_bounds_and_valuations_3 {F : Type} [Field F] [NumberField F] (b c d : F) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (B : ℝ) (hB : 0 ≤ B) (h1 : logHeight₁ (c / b) ≤ B) (h2 : logHeight₁ (d / b) ≤ B) (x y : F)
    (hx : x = b ∨ x = c ∨ x = d) (hy : y = b ∨ y = c ∨ y = d) : logHeight₁ (x / y) ≤ 2 * B := by
  have hinv : ∀ s t : F, logHeight₁ (s / t) = logHeight₁ (t / s) := fun s t => by
    rw [← inv_div, logHeight₁_inv]
  have hcd : logHeight₁ (c / d) ≤ 2 * B := by
    have e : c / d = (c / b) * (d / b)⁻¹ := by field_simp
    rw [e]
    have := logHeight₁_mul_le (c / b) (d / b)⁻¹
    rw [logHeight₁_inv] at this
    linarith
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
  all_goals first
    | (rw [div_self (by assumption), logHeight₁_one]; linarith)
    | linarith
    | (rw [hinv]; linarith)


theorem logHeight_ratio_bound_triple {F : Type} [Field F] [NumberField F] (S : Set (HeightOneSpectrum (𝓞 F)))
    (h2 : ∀ v ∉ S, v.valuation F 2 = 1) (B : ℝ)
    (hA : ∀ a : Fin 4 → F, good_four_tuple a → normalization_structure S a → exists_vanishing_invariant a ∨ logHeight a ≤ B)
    (hR : ∀ r : F, (r = 1 ∨ r = -2 ∨
      ∃ j, quartic_invariant ((![2, -1, r, -1 - r] : Fin 4 → F) ∘ swap_properties j) = 0) →
      logHeight₁ r ≤ B ∧ logHeight₁ (-1 - r) ≤ B)
    (b c d : F) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) (hs : b + c + d = 0) (h_b_add_c_ne_zero : b + c ≠ 0)
    (h_t_2 : b + d ≠ 0) (bound_n_H : unit_at_all_valuations_outside_S S b) (omega_matrix_def : unit_at_all_valuations_outside_S S c) (wd : unit_at_all_valuations_outside_S S d) :
    logHeight₁ (c / b) ≤ B ∧ logHeight₁ (d / b) ≤ B := by
  have hdb : d / b = -1 - c / b := by
    field_simp
    linear_combination hs
  rw [hdb]
  by_cases hq : c = -2 * b ∨ c = b ∨ d = -2 * b ∨ d = b
  · apply hR
    rcases hq with h | h | h | h
    · right; left
      rw [h]
      field_simp
    · left
      rw [h, div_self hb]
    · left
      have e : c = b := by linear_combination hs - h
      rw [e, div_self hb]
    · right; left
      have e : c = -2 * b := by linear_combination hs - h
      rw [e]
      field_simp
  push Not at hq
  obtain ⟨q_bracket_bound, pm_identity, ev_negation_identity, four_arg_typed_product⟩ := hq
  let a : Fin 4 → F := ![2 * b, -b, c, d]
  have hP : good_four_tuple a := by
    refine ⟨?_, ?_, ?_⟩
    · rw [Fin.sum_univ_four]
      show 2 * b + -b + c + d = 0
      linear_combination hs
    · intro i
      fin_cases i
      exacts [mul_ne_zero two_ne_zero hb, neg_ne_zero.2 hb, hc, hd]
    · intro i j hij
      fin_cases i <;> fin_cases j
      all_goals first
        | exact absurd rfl hij
        | (intro h
           simp [a] at h
           first
             | exact hb (by linear_combination h)
             | exact q_bracket_bound (by linear_combination h)
             | exact pm_identity (by linear_combination h)
             | exact ev_negation_identity (by linear_combination h)
             | exact four_arg_typed_product (by linear_combination h)
             | exact hb (by linear_combination -h)
             | exact q_bracket_bound (by linear_combination -h)
             | exact pm_identity (by linear_combination -h)
             | exact ev_negation_identity (by linear_combination -h)
             | exact four_arg_typed_product (by linear_combination -h)
             | exact hb (by linear_combination hs - h)
)
  have hF : normalization_structure S a := by
    refine predicate_implies_height_bounds_and_valuations_3 S a fun i => ?_
    fin_cases i
    exacts [predicate_mul_two h2 bound_n_H, predicate_neg_height_bounds_and_valuations_3 bound_n_H, omega_matrix_def, wd]
  rcases hA a hP hF with ⟨j, hj⟩ | hh
  · apply hR
    right; right
    refine ⟨j, ?_⟩
    let V : Fin 4 → F := ![2, -1, c / b, -1 - c / b]
    have hav : a = b • V := by
      funext i
      fin_cases i
      · show 2 * b = b * 2
        ring
      · show -b = b * -1
        ring
      · show c = b * (c / b)
        field_simp
      · show d = b * (-1 - c / b)
        field_simp
        linear_combination hs
    rw [hav] at hj
    have e : quartic_invariant ((b • V) ∘ swap_properties j) = b ^ 8 * quartic_invariant (V ∘ swap_properties j) :=
      invariant_scaling_degree8 b (V ∘ swap_properties j)
    rw [e] at hj
    exact (mul_eq_zero.1 hj).resolve_left (pow_ne_zero 8 hb)
  · rw [← hdb]
    have e1 : logHeight₁ (c / b) = logHeight₁ (a 2 / a 1) := by
      show _ = logHeight₁ (c / -b)
      rw [div_neg, logHeight₁_neg]
    have e2 : logHeight₁ (d / b) = logHeight₁ (a 3 / a 1) := by
      show _ = logHeight₁ (d / -b)
      rw [div_neg, logHeight₁_neg]
    rw [e1, e2]
    exact ⟨(scaled_gamma_error_bound a 2 1).trans hh, (scaled_gamma_error_bound a 3 1).trans hh⟩

theorem logHeight_ratio_bound_quadruple {F : Type} [Field F] [NumberField F] (S : Set (HeightOneSpectrum (𝓞 F)))
    (h2 : ∀ v ∉ S, v.valuation F 2 = 1) (B : ℝ) (hB : 0 ≤ B)
    (hA : ∀ a : Fin 4 → F, good_four_tuple a → normalization_structure S a → exists_vanishing_invariant a ∨ logHeight a ≤ B)
    (hR : ∀ r : F, (r = 1 ∨ r = -2 ∨
      ∃ j, quartic_invariant ((![2, -1, r, -1 - r] : Fin 4 → F) ∘ swap_properties j) = 0) →
      logHeight₁ r ≤ B ∧ logHeight₁ (-1 - r) ≤ B)
    (a : Fin 4 → F) (z : Fin 4) (hz : a z = 0) (hs : ∑ i, a i = 0)
    (hp : ∀ i j, i ≠ j → a i + a j ≠ 0) (hw : ∀ i, unit_at_all_valuations_outside_S S (a i)) :
    ∀ i j, logHeight₁ (a i / a j) ≤ 2 * B := by
  have kernel_nonzero_3 : ∀ k, k ≠ z → a k ≠ 0 := fun k hk h => hp z k (Ne.symm hk) (by rw [hz, h, add_zero])
  rw [Fin.sum_univ_four] at hs
  have key : ∀ b c d : Fin 4, b ≠ z → c ≠ z → d ≠ z → a b + a c + a d = 0 → b ≠ c → b ≠ d →
      ∀ i j, (i = z ∨ i = b ∨ i = c ∨ i = d) → (j = z ∨ j = b ∨ j = c ∨ j = d) →
      logHeight₁ (a i / a j) ≤ 2 * B := by
    intro b c d hb hc hd h_unit_valuation hbc homogeneous_poly_eval_bound_galois_valuation_analytic_structure i j hi hj
    obtain ⟨h1, h_coeff_eq_9⟩ := logHeight_ratio_bound_triple S h2 B hA hR (a b) (a c) (a d) (kernel_nonzero_3 b hb) (kernel_nonzero_3 c hc) (kernel_nonzero_3 d hd) h_unit_valuation
      (hp b c hbc) (hp b d homogeneous_poly_eval_bound_galois_valuation_analytic_structure) (hw b) (hw c) (hw d)
    rcases hi with rfl | hi
    · rw [hz, zero_div, logHeight₁_zero]
      linarith
    rcases hj with rfl | hj
    · rw [hz, div_zero, logHeight₁_zero]
      linarith
    exact logHeight_ratio_bound_height_bounds_and_valuations_3 (a b) (a c) (a d) (kernel_nonzero_3 b hb) (kernel_nonzero_3 c hc) (kernel_nonzero_3 d hd) B hB h1 h_coeff_eq_9 (a i) (a j)
      (by rcases hi with rfl | rfl | rfl <;> simp) (by rcases hj with rfl | rfl | rfl <;> simp)
  have h4 : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
  intro i j
  obtain rfl | rfl | rfl | rfl := h4 z
  · exact key 1 2 3 (by decide) (by decide) (by decide) (by linear_combination hs - hz)
      (by decide) (by decide) i j (by revert i; decide) (by revert j; decide)
  · exact key 0 2 3 (by decide) (by decide) (by decide) (by linear_combination hs - hz)
      (by decide) (by decide) i j (by revert i; decide) (by revert j; decide)
  · exact key 0 1 3 (by decide) (by decide) (by decide) (by linear_combination hs - hz)
      (by decide) (by decide) i j (by revert i; decide) (by revert j; decide)
  · exact key 0 1 2 (by decide) (by decide) (by decide) (by linear_combination hs - hz)
      (by decide) (by decide) i j (by revert i; decide) (by revert j; decide)

theorem exists_transformed_tuple {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
    (boolean_component_weight : v.valuation F 2 = WithZero.exp (-1 : ℤ)) (a : Fin 4 → F) (ha : ∀ i, a i ≠ 0)
    (hE : ∀ i, valuation_is_eighth_power v (a i)) (hs : ∑ i, a i = 0) (j : Fin 3) (hj : quartic_invariant (a ∘ swap_properties j) = 0) :
    ∃ u : Fin 4 → F, (u 3 = -32 ∧ ∑ i, u i = 0 ∧ quartic_invariant u = 0 ∧ u ∉ curve_point_to_tuple '' elliptic_curve_set F) ∧
      ∀ i k, a i / a k = u (swap_properties j i) / u (swap_properties j k) := by
  have hσ : ∀ i, swap_properties j (swap_properties j i) = i := fun i => Equiv.swap_apply_self _ _ _
  set σ := swap_properties j
  set c : F := -32 / a (σ 3) with h_c_def_4
  have hc : c ≠ 0 := div_ne_zero (by norm_num) (ha _)
  have hu : ∀ i, (c • (a ∘ σ)) i = c * a (σ i) := fun i => rfl
  refine ⟨c • (a ∘ σ), ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [hu, h_c_def_4]
    field_simp [ha (σ 3)]
  · simp only [hu, ← Finset.mul_sum]
    rw [Equiv.sum_comp σ a, hs, mul_zero]
  · rw [invariant_scaling_degree8, hj, mul_zero]
  · rintro ⟨P, -, hP⟩
    have h0 := congrFun hP 0
    have h3 := congrFun hP 3
    rw [hu] at h0 h3
    simp [curve_point_to_tuple] at h0 h3
    have hg : (P.1 ^ 2 + 3 - 2 * P.2) ^ 2 = -32 * (a (σ 0) / a (σ 3)) := by
      rw [h0, h_c_def_4]
      ring
    refine no_solution_g_sq_eq_neg32q v boolean_component_weight (P.1 ^ 2 + 3 - 2 * P.2) (a (σ 0) / a (σ 3)) ?_ (unit_div_x (hE _) (hE _)) hg
    intro h
    apply mul_ne_zero hc (ha (σ 0))
    rw [← h0, h]
    ring
  · intro i k
    rw [hu, hu, hσ, hσ, mul_div_mul_left _ _ hc]


theorem logHeight_eighth_power_ratio_identity {F : Type} [Field F] [NumberField F] (x : Fin 4 → F) (i j : Fin 4) :
    logHeight₁ ((x i / x j) ^ 8) =
      logHeight₁ ((![x 0 ^ 8, x 1 ^ 8, -x 2 ^ 8, -x 3 ^ 8] : Fin 4 → F) i /
        (![x 0 ^ 8, x 1 ^ 8, -x 2 ^ 8, -x 3 ^ 8] : Fin 4 → F) j) := by
  rw [div_pow]
  fin_cases i <;> fin_cases j <;> simp [neg_div, div_neg, logHeight₁_neg]

theorem main_result_special_solution : hypothesis_implies := by
  intro h_coeff_zero_5 h_weight_le_submodule F _ _ boolean_component_weight
  obtain ⟨v0, cons_le_sum_pairs⟩ := boolean_component_weight
  set S : Set (HeightOneSpectrum (𝓞 F)) := {v | v.valuation F 2 ≠ 1} with h_s_def_3
  have hS : S.Finite := bounded_height_framework.valuation_dichotomy_main.Field.field_lemma_trivial.nonunit_valuations_finite_field_parametrization_and_valuation (2 : F) two_ne_zero
  have h2 : ∀ v ∉ S, v.valuation F 2 = 1 := fun v boolean_component_weight => by simpa [h_s_def_3] using boolean_component_weight
  obtain ⟨sl2_triple_module_conversion, hA⟩ : ∃ sl2_triple_module_conversion : ℝ, ∀ a : Fin 4 → F, good_four_tuple a → normalization_structure S a →
      exists_vanishing_invariant a ∨ logHeight a ≤ sl2_triple_module_conversion :=
    ⟨_, fun a hp hf => h_coeff_zero_5 F S hS a hp hf⟩
  have log_height_bound : ∀ (u : Fin 4 → F) (i k : Fin 4),
      logHeight₁ (u i / u k) ≤ ∑ i', ∑ k', logHeight₁ (u i' / u k') := by
    intro u i k
    calc logHeight₁ (u i / u k) ≤ ∑ k', logHeight₁ (u i / u k') :=
          Finset.single_le_sum (f := fun k' => logHeight₁ (u i / u k'))
            (fun _ _ => zero_le_logHeight₁ _) (Finset.mem_univ k)
      _ ≤ _ := Finset.single_le_sum (f := fun i' => ∑ k', logHeight₁ (u i' / u k'))
            (fun _ _ => Finset.sum_nonneg fun _ _ => zero_le_logHeight₁ _) (Finset.mem_univ i)
  obtain ⟨etale_lifting, etale_lifting_3⟩ := inverse_bounded _ (h_weight_le_submodule F) fun u => ∑ i', ∑ k', logHeight₁ (u i' / u k')
  have h_top_val_bound : {r : F | r = 1 ∨ r = -2 ∨
      ∃ j, quartic_invariant ((![2, -1, r, -1 - r] : Fin 4 → F) ∘ swap_properties j) = 0}.Finite := by
    refine ((Set.finite_singleton (1 : F)).union ((Set.finite_singleton (-2 : F)).union
      (Set.finite_iUnion fun j => finite_exceptional_set_height_bounds_and_valuations_3 (F := F) j))).subset ?_
    rintro r (h | h | ⟨j, hj⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Set.mem_iUnion.2 ⟨j, hj⟩))
  obtain ⟨complex_p_adic_instances, p_adic_instances⟩ := inverse_bounded _ h_top_val_bound fun r => logHeight₁ r + logHeight₁ (-1 - r)
  set B := |sl2_triple_module_conversion| + |etale_lifting| + |complex_p_adic_instances| with b_def
  have hB0 : 0 ≤ B := by positivity
  have hA' : ∀ a : Fin 4 → F, good_four_tuple a → normalization_structure S a → exists_vanishing_invariant a ∨ logHeight a ≤ B := by
    intro a hp hf
    rcases hA a hp hf with h | h
    · exact Or.inl h
    · right
      have := le_abs_self sl2_triple_module_conversion
      have := abs_nonneg etale_lifting
      have := abs_nonneg complex_p_adic_instances
      linarith
  have hR' : ∀ r : F, (r = 1 ∨ r = -2 ∨
      ∃ j, quartic_invariant ((![2, -1, r, -1 - r] : Fin 4 → F) ∘ swap_properties j) = 0) →
      logHeight₁ r ≤ B ∧ logHeight₁ (-1 - r) ≤ B := by
    intro r hr
    have h := p_adic_instances r hr
    have := zero_le_logHeight₁ r
    have := zero_le_logHeight₁ (-1 - r)
    have := le_abs_self complex_p_adic_instances
    have := abs_nonneg sl2_triple_module_conversion
    have := abs_nonneg etale_lifting
    constructor <;> linarith
  apply finiteness_from_height_bound _ (2 * B)
  rintro P ⟨heq, kernel_nonzero_3, h_height_bound_7, sum_ne_zero⟩ i j
  rw [logHeight_eighth_power_ratio_identity]
  set x := P.rep
  set a : Fin 4 → F := ![x 0 ^ 8, x 1 ^ 8, -x 2 ^ 8, -x 3 ^ 8] with ha_def
  have hsum : ∑ i, a i = 0 := by
    rw [Fin.sum_univ_four]
    show x 0 ^ 8 + x 1 ^ 8 + -x 2 ^ 8 + -x 3 ^ 8 = 0
    linear_combination heq
  have h_lift_preserves_pair : ∀ i j, i ≠ j → a i + a j ≠ 0 := by
    intro i j hij
    fin_cases i <;> fin_cases j
    all_goals first
      | exact absurd rfl hij
      | (intro h
         simp [a] at h
         first
           | exact kernel_nonzero_3 (by linear_combination h)
           | exact kernel_nonzero_3 (by linear_combination -h)
           | exact h_height_bound_7 (by linear_combination h)
           | exact h_height_bound_7 (by linear_combination -h)
           | exact sum_ne_zero (by linear_combination h)
           | exact sum_ne_zero (by linear_combination -h)
           | exact kernel_nonzero_3 (by linear_combination h + heq)
           | exact kernel_nonzero_3 (by linear_combination -h + heq)
           | exact kernel_nonzero_3 (by linear_combination h - heq)
           | exact kernel_nonzero_3 (by linear_combination -h - heq)
           | exact h_height_bound_7 (by linear_combination h + heq)
           | exact h_height_bound_7 (by linear_combination -h + heq)
           | exact h_height_bound_7 (by linear_combination h - heq)
           | exact h_height_bound_7 (by linear_combination -h - heq)
           | exact sum_ne_zero (by linear_combination h + heq)
           | exact sum_ne_zero (by linear_combination -h + heq)
)
  have house_pow_le_pow_house : ∀ i, unit_at_all_valuations_outside_S S (a i) := by
    intro i
    fin_cases i
    exacts [eighth_power_satisfies_predicate S _, eighth_power_satisfies_predicate S _, predicate_neg_height_bounds_and_valuations_3 (eighth_power_satisfies_predicate S _),
      predicate_neg_height_bounds_and_valuations_3 (eighth_power_satisfies_predicate S _)]
  revert i j
  by_cases hz : ∃ z, a z = 0
  · obtain ⟨z, hz⟩ := hz
    exact logHeight_ratio_bound_quadruple S h2 B hB0 hA' hR' a z hz hsum h_lift_preserves_pair house_pow_le_pow_house
  push Not at hz
  have e0 : ∀ i, a i = 0 ↔ x i = 0 := by
    intro i
    fin_cases i <;> simp [a]
  have hx : ∀ i, x i ≠ 0 := fun i h => hz i ((e0 i).2 h)
  have hE : ∀ i, valuation_is_eighth_power v0 (a i) := by
    intro i
    fin_cases i
    exacts [eighth_power_is_unit v0 (hx 0), eighth_power_is_unit v0 (hx 1), unit_neg_height_bounds_and_valuations_3 (eighth_power_is_unit v0 (hx 2)),
      unit_neg_height_bounds_and_valuations_3 (eighth_power_is_unit v0 (hx 3))]
  intro i j
  rcases hA' a ⟨hsum, hz, h_lift_preserves_pair⟩ (predicate_implies_height_bounds_and_valuations_3 S a house_pow_le_pow_house) with ⟨delta_symbol_half, j_eq_j_prime⟩ | hh
  · obtain ⟨u, hu, log_height_rational_bound⟩ := exists_transformed_tuple v0 cons_le_sum_pairs a hz hE hsum delta_symbol_half j_eq_j_prime
    rw [log_height_rational_bound]
    have h1 := (log_height_bound u (swap_properties delta_symbol_half i) (swap_properties delta_symbol_half j)).trans (etale_lifting_3 u hu)
    have := le_abs_self etale_lifting
    have := abs_nonneg sl2_triple_module_conversion
    have := abs_nonneg complex_p_adic_instances
    linarith
  · have := scaled_gamma_error_bound a i j
    linarith

end height_bounds_and_valuations

theorem height_bounds_and_valuations : hypothesis_implies := by
  exact height_bounds_and_valuations.main_result_special_solution

end bounded_height_framework.quartic_invariant_dependence_conjectures
