import Proofs.valuation_order_transfer

noncomputable section

namespace bounded_height_framework.height_bound_conjectures_2.mordell_heights_and_laurent_derivatives

open NumberField Module Polynomial MeasureTheory Height IntermediateField Filter
open scoped LaurentSeries ENNReal Real
open bounded_height_framework.height_bound_conjectures_2.Field bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting


namespace valuation_ring_and_derivations
section set_indicator_representation
variable {k K : Type} [Field k] [Field K] [Algebra k K] (j : K →ₐ[k] k⸨X⸩)

def lift_adjoin_element (c : K) (hc : field_membership_via_valuation_subring j c) : valuation_adjoin_subalgebra j := ⟨j c, Algebra.subset_adjoin ⟨c, hc, rfl⟩⟩

lemma valuation_ring_add_closed {a b : K} (ha : field_membership_via_valuation_subring j a) (hb : field_membership_via_valuation_subring j b) : field_membership_via_valuation_subring j (a + b) :=
  fun P h1 h2 => add_mem (ha P h1 h2) (hb P h1 h2)

lemma valuation_ring_mul_closed {a b : K} (ha : field_membership_via_valuation_subring j a) (hb : field_membership_via_valuation_subring j b) : field_membership_via_valuation_subring j (a * b) :=
  fun P h1 h2 => mul_mem (ha P h1 h2) (hb P h1 h2)

lemma valuation_ring_contains_base_field (a : k) : field_membership_via_valuation_subring j (algebraMap k K a) := fun _ h1 _ => h1 a

lemma valuation_ring_contains_one : field_membership_via_valuation_subring j 1 := by simpa using valuation_ring_contains_base_field j (1 : k)

lemma valuation_ring_neg_closed {a : K} (ha : field_membership_via_valuation_subring j a) : field_membership_via_valuation_subring j (-a) := fun P h1 h2 => neg_mem (ha P h1 h2)

lemma lift_mul_homomorphism {a b : K} (ha : field_membership_via_valuation_subring j a) (hb : field_membership_via_valuation_subring j b) :
    lift_adjoin_element j (a * b) (valuation_ring_mul_closed j ha hb) = lift_adjoin_element j a ha * lift_adjoin_element j b hb := Subtype.ext (map_mul j a b)

lemma lift_add_homomorphism {a b : K} (ha : field_membership_via_valuation_subring j a) (hb : field_membership_via_valuation_subring j b) :
    lift_adjoin_element j (a + b) (valuation_ring_add_closed j ha hb) = lift_adjoin_element j a ha + lift_adjoin_element j b hb := Subtype.ext (map_add j a b)

lemma lift_base_field_compat (a : k) : lift_adjoin_element j (algebraMap k K a) (valuation_ring_contains_base_field j a) = algebraMap k (valuation_adjoin_subalgebra j)
    a :=
  Subtype.ext (j.commutes a)

lemma lift_well_defined {a b : K} (h : a = b) (ha : field_membership_via_valuation_subring j a) (hb : field_membership_via_valuation_subring j b) : lift_adjoin_element j a ha = lift_adjoin_element j b hb
    := by
  subst h; rfl

def Val (χ : valuation_adjoin_subalgebra j →+* ℂ) (f : K) (w : ℂ) : Prop :=
  ∃ (c : K) (hc : field_membership_via_valuation_subring j c) (hcf : field_membership_via_valuation_subring j (c * f)), χ (lift_adjoin_element j c hc) ≠ 0 ∧
    χ (lift_adjoin_element j (c * f) hcf) = w * χ (lift_adjoin_element j c hc)

variable {j} {χ : valuation_adjoin_subalgebra j →+* ℂ} {σ : k →+* ℂ}

lemma Val.unique_2 {f : K} {w w' : ℂ} (h : Val j χ f w) (h' : Val j χ f w') : w = w' := by
  obtain ⟨c, hc, hcf, hc0, hw⟩ := h
  obtain ⟨c', hc', h_witness_138, h_c0_ne_zero, hw'⟩ := h'
  have e1 := lift_mul_homomorphism j hcf hc'
  have e2 := lift_mul_homomorphism j h_witness_138 hc
  have eval_one_neg_three_sum_twelve : lift_adjoin_element j (c * f * c') (valuation_ring_mul_closed j hcf hc') = lift_adjoin_element j (c' * f * c) (valuation_ring_mul_closed j h_witness_138 hc) :=
    lift_well_defined j (by ring) _ _
  rw [e1, e2] at eval_one_neg_three_sum_twelve
  have eval_one_plus_three_sum_twelve := congrArg χ eval_one_neg_three_sum_twelve
  rw [map_mul, map_mul, hw, hw'] at eval_one_plus_three_sum_twelve
  have : (w - w') * (χ (lift_adjoin_element j c hc) * χ (lift_adjoin_element j c' hc')) = 0 := by linear_combination eval_one_plus_three_sum_twelve
  rcases mul_eq_zero.1 this with h | h
  · exact sub_eq_zero.1 h
  · exact absurd h (mul_ne_zero hc0 h_c0_ne_zero)

lemma Val.val_of_integral_element {f : K} (hf : field_membership_via_valuation_subring j f) : Val j χ f (χ (lift_adjoin_element j f hf)) := by
  refine ⟨1, valuation_ring_contains_one j, by simpa using hf, ?_, ?_⟩
  · rw [lift_well_defined j (map_one (algebraMap k K)).symm (valuation_ring_contains_one j) (valuation_ring_contains_base_field j 1), lift_base_field_compat];
      simp
  · rw [lift_well_defined j (map_one (algebraMap k K)).symm (valuation_ring_contains_one j) (valuation_ring_contains_base_field j 1), lift_base_field_compat]
    simp only [map_one, mul_one]; exact congrArg χ (lift_well_defined j (one_mul f) _ _)

lemma Val.add {f g : K} {w v : ℂ} (hf : Val j χ f w) (hg : Val j χ g v) : Val j χ (f + g) (w + v)
    := by
  obtain ⟨c, hc, hcf, hc0, hw⟩ := hf
  obtain ⟨c', hc', hcg, h_c0_ne_zero, frame_derivative_formula⟩ := hg
  have h1 : field_membership_via_valuation_subring j (c * c' * (f + g)) := by
    convert valuation_ring_add_closed j (valuation_ring_mul_closed j hcf hc') (valuation_ring_mul_closed j hcg hc) using 1; ring
  refine ⟨c * c', valuation_ring_mul_closed j hc hc', h1,
    by rw [lift_mul_homomorphism j hc hc', map_mul]; exact mul_ne_zero hc0 h_c0_ne_zero, ?_⟩
  rw [lift_well_defined j (show c * c' * (f + g) = c * f * c' + c' * g * c by ring) h1
    (valuation_ring_add_closed j (valuation_ring_mul_closed j hcf hc') (valuation_ring_mul_closed j hcg hc)), lift_add_homomorphism j (valuation_ring_mul_closed j hcf hc')
        (valuation_ring_mul_closed j hcg hc),
    lift_mul_homomorphism j hcf hc', lift_mul_homomorphism j hcg hc, lift_mul_homomorphism j hc hc']
  simp only [map_add, map_mul, hw, frame_derivative_formula]; ring

lemma Val.mul {f g : K} {w v : ℂ} (hf : Val j χ f w) (hg : Val j χ g v) : Val j χ (f * g) (w * v)
    := by
  obtain ⟨c, hc, hcf, hc0, hw⟩ := hf
  obtain ⟨c', hc', hcg, h_c0_ne_zero, frame_derivative_formula⟩ := hg
  have h1 : field_membership_via_valuation_subring j (c * c' * (f * g)) := by
    convert valuation_ring_mul_closed j hcf hcg using 1; ring
  refine ⟨c * c', valuation_ring_mul_closed j hc hc', h1,
    by rw [lift_mul_homomorphism j hc hc', map_mul]; exact mul_ne_zero hc0 h_c0_ne_zero, ?_⟩
  rw [lift_well_defined j (show c * c' * (f * g) = c * f * (c' * g) by ring) h1 (valuation_ring_mul_closed j hcf hcg),
      lift_mul_homomorphism j hcf hcg,
    lift_mul_homomorphism j hc hc']
  simp only [map_mul, hw, frame_derivative_formula]; ring

lemma Val.const (hχ : χ.comp (algebraMap k (valuation_adjoin_subalgebra j)) = σ) (a : k) :
    Val j χ (algebraMap k K a) (σ a) := by
  have := Val.val_of_integral_element (χ := χ) (valuation_ring_contains_base_field j a)
  rwa [lift_base_field_compat, ← RingHom.comp_apply, hχ] at this

end set_indicator_representation
end valuation_ring_and_derivations

namespace valuation_ring_and_derivations
section section_name_18
variable {k K : Type} [Field k] [Field K] [Algebra k K] {j : K →ₐ[k] k⸨X⸩}
  {χ : valuation_adjoin_subalgebra j →+* ℂ} {σ : k →+* ℂ}

lemma Val.multiset_nil (hχ : χ.comp (algebraMap k (valuation_adjoin_subalgebra j)) = σ) : Val j χ 1 1 := by
  simpa using Val.const hχ 1

lemma Val.zero_2 (hχ : χ.comp (algebraMap k (valuation_adjoin_subalgebra j)) = σ) : Val j χ 0 0 := by
  simpa using Val.const hχ 0

lemma Val.neg_mem_2 (hχ : χ.comp (algebraMap k (valuation_adjoin_subalgebra j)) = σ) {f : K} {w : ℂ} (h : Val j χ f w) :
    Val j χ (-f) (-w) := by
  simpa using (Val.const hχ (-1)).mul h

lemma Val.pow {f : K} {w : ℂ} (hχ : χ.comp (algebraMap k (valuation_adjoin_subalgebra j)) = σ) (h : Val j χ f w) (n
    : ℕ) :
    Val j χ (f ^ n) (w ^ n) := by
  induction n with
  | zero => simpa using Val.multiset_nil hχ
  | succ n ih => simpa [pow_succ] using ih.mul h

lemma Val.one_inv_x {f : K} {w : ℂ} (hf : f ≠ 0) (h : Val j χ f w) (hw : w ≠ 0) : Val j χ f⁻¹ w⁻¹ := by
  obtain ⟨c, hc, hcf, hc0, hw'⟩ := h
  have hb : field_membership_via_valuation_subring j (c * f * f⁻¹) := by rwa [mul_assoc, mul_inv_cancel₀ hf, mul_one]
  refine ⟨c * f, hcf, hb, by rw [hw']; exact mul_ne_zero hw hc0, ?_⟩
  rw [lift_well_defined j (show c * f * f⁻¹ = c by rw [mul_assoc, mul_inv_cancel₀ hf, mul_one]) hb hc, hw']
  field_simp

lemma Val.val_inv_nonzero_valuation_ring_and_derivations (hχ : χ.comp (algebraMap k (valuation_adjoin_subalgebra j)) = σ) {f : K} {w v : ℂ} (hf : f
    ≠ 0)
    (h : Val j χ f w) (h' : Val j χ f⁻¹ v) : w ≠ 0 := by
  have := h.mul h'
  rw [mul_inv_cancel₀ hf] at this
  have e := this.unique_2 (Val.multiset_nil hχ)
  intro hw; rw [hw, zero_mul] at e; exact zero_ne_one e

lemma Val.product_ball (hχ : χ.comp (algebraMap k (valuation_adjoin_subalgebra j)) = σ) {x : K} {z : ℂ} (hx : Val j χ x z)
    (P : k[X]) : Val j χ (aeval x P) ((P.map σ).eval z) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simpa using hp.add hq
  | monomial n a =>
    simpa [← C_mul_X_pow_eq_monomial] using (Val.const hχ a).mul (hx.pow hχ n)

lemma Val.val_eval2_bivariate (hχ : χ.comp (algebraMap k (valuation_adjoin_subalgebra j)) = σ) {x φ : K} {z T : ℂ} (hx : Val j χ
    x z)
    (hφ : Val j χ φ T) (Q : k[X][X]) :
    Val j χ (Q.eval₂ (aeval x).toRingHom φ) ((Q.map (mapRingHom σ)).evalEval z T) := by
  induction Q using Polynomial.induction_on' with
  | add p q hp hq => simpa [evalEval_add] using hp.add hq
  | monomial n a =>
    have := (Val.product_ball hχ hx a).mul (hφ.pow hχ n)
    simpa [← C_mul_X_pow_eq_monomial, evalEval] using this

end section_name_18
end valuation_ring_and_derivations

namespace valuation_ring_and_derivations
section Int
variable {k K : Type} [Field k] [Field K] [Algebra k K] {j : K →ₐ[k] k⸨X⸩} {φ : K}

lemma integral_element_in_valuation_ring_mv (P : ValuationSubring K) (h1 : ∀ a, algebraMap k K a ∈ P) (hφ : φ ∈ P) {f : K}
    (hf : IsIntegral (Algebra.adjoin k {φ}) f) : f ∈ P := by
  let S : Subalgebra k K := { P.toSubring with algebraMap_mem' := h1 }
  have hle : Algebra.adjoin k {φ} ≤ S := Algebra.adjoin_le (Set.singleton_subset_iff.2 hφ)
  obtain ⟨p, hm, hp⟩ := hf
  let ι : Algebra.adjoin k {φ} →+* P :=
    { toFun := fun r => ⟨r.1, hle r.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' :=
        rfl,
      map_add' := fun _ _ => rfl }
  have : IsIntegral P f := ⟨p.map ι, hm.map ι, by rw [eval₂_map]; exact hp⟩
  obtain ⟨y, hy⟩ := (IsIntegrallyClosed.isIntegral_iff (R := P) (K := K)).1 this
  rw [← hy]; exact y.2

lemma integral_implies_val (hφ : field_membership_via_valuation_subring j φ) {f : K} (hf : IsIntegral (Algebra.adjoin k {φ}) f) :
    field_membership_via_valuation_subring j f :=
  fun P h1 h2 => integral_element_in_valuation_ring_mv P h1 (hφ P h1 h2) hf

lemma negative_order_integral (add_order_eq_n : (j φ).order < 0) {f : K} (hf : field_membership_via_valuation_subring j f) :
    IsIntegral (Algebra.adjoin k {φ}) f := by
  by_contra h
  have hR : f ∉ (integralClosure (Algebra.adjoin k {φ}) K).toSubring := h
  obtain ⟨V, h_vars_subset, h_f_property⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn hR
  refine h_f_property (hf V (fun a => h_vars_subset ?_) ⟨φ, h_vars_subset ?_, add_order_eq_n⟩)
  · rw [IsScalarTower.algebraMap_apply k (Algebra.adjoin k {φ}) K a]
    exact Subalgebra.algebraMap_mem _ _
  · exact (isIntegral_algebraMap (x := (⟨φ, Algebra.subset_adjoin rfl⟩ : Algebra.adjoin k {φ})))

lemma clearing_denominator_integral (hφ : field_membership_via_valuation_subring j φ)
    (nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat : ∀ f : K, ∃ c ∈ Algebra.adjoin k {φ}, c ≠ 0 ∧ IsIntegral (Algebra.adjoin k {φ}) (c * f))
    {c : K} (hc0 : c ≠ 0) : ∃ P : k[X], P ≠ 0 ∧ ∃ c', field_membership_via_valuation_subring j c' ∧ c * c' = aeval φ P := by
  obtain ⟨d, hd, moller_character_formula, hint⟩ := nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat c⁻¹
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hd
  obtain ⟨P, rfl⟩ := hd
  refine ⟨P, fun h => moller_character_formula (by simp [h]), _, integral_implies_val hφ hint, ?_⟩
  field_simp
  rfl

lemma valuation_existence_outside_finite_set {σ : k →+* ℂ} (hφ : field_membership_via_valuation_subring j φ)
    (sieve_nonzero_cond : ∀ f : K, ∃ c, c ≠ 0 ∧ field_membership_via_valuation_subring j c ∧ field_membership_via_valuation_subring j (c * f))
    (gauss_valuation_on_polynomials : ∀ c : K, c ≠ 0 → ∃ P : k[X], P ≠ 0 ∧ ∃ c', field_membership_via_valuation_subring j c' ∧ c * c' = aeval φ P) (f : K) :
    ∃ E : Finset ℂ, ∀ χ : valuation_adjoin_subalgebra j →+* ℂ, χ.comp (algebraMap k (valuation_adjoin_subalgebra j)) = σ →
      χ (lift_adjoin_element j φ hφ) ∉ E → ∃ w, Val j χ f w := by
  obtain ⟨c, hc0, hc, hcf⟩ := sieve_nonzero_cond f
  obtain ⟨P, hP, c', hc', hcc⟩ := gauss_valuation_on_polynomials c hc0
  classical
  refine ⟨(P.map σ).roots.toFinset, fun χ hχ hT => ?_⟩
  have h_field_membership : field_membership_via_valuation_subring j (aeval φ P) := hcc ▸ valuation_ring_mul_closed j hc hc'
  have e1 := (Val.val_of_integral_element (χ := χ) h_field_membership).unique_2 (Val.product_ball hχ (Val.val_of_integral_element hφ) P)
  have e2 : χ (lift_adjoin_element j c hc) * χ (lift_adjoin_element j c' hc') = χ (lift_adjoin_element j (aeval φ P) h_field_membership) := by
    rw [← map_mul, ← lift_mul_homomorphism]; exact congrArg χ (lift_well_defined j hcc _ _)
  have kernel_nonzero : χ (lift_adjoin_element j (aeval φ P) h_field_membership) ≠ 0 := by
    rw [e1]; intro h0
    apply hT
    rw [Multiset.mem_toFinset, mem_roots (Polynomial.map_ne_zero_iff σ.injective |>.2 hP)]
    exact h0
  refine ⟨χ (lift_adjoin_element j (c * f) hcf) / χ (lift_adjoin_element j c hc), c, hc, hcf, ?_, ?_⟩
  · intro h0; rw [h0, zero_mul] at e2; exact kernel_nonzero e2.symm
  · have : χ (lift_adjoin_element j c hc) ≠ 0 := by intro h0; rw [h0, zero_mul] at e2; exact kernel_nonzero e2.symm
    field_simp

end Int
end valuation_ring_and_derivations


namespace valuation_ring_and_derivations
section Chain
variable {k : Type} [Field k]

def formal_derivative_of_bivariate_poly (Q : k[X][X]) : k[X][X] := ∑ i ∈ Q.support, monomial i (derivative (Q.coeff i))

lemma formal_derivative_coeff_valuation_ring_and_derivations (Q : k[X][X]) (i : ℕ) : (formal_derivative_of_bivariate_poly Q).coeff i = derivative (Q.coeff i) := by
  classical
  simp only [formal_derivative_of_bivariate_poly, finsetSum_coeff, coeff_monomial]
  by_cases h : i ∈ Q.support
  · rw [Finset.sum_eq_single i (fun b _ hb => if_neg hb) (fun h' => absurd h h'), if_pos rfl]
  · rw [Finset.sum_eq_zero (fun b hb => if_neg (fun (e : b = i) => h (e ▸ hb))),
      notMem_support_iff.1 h,
      derivative_zero]

lemma formal_derivative_additive_valuation_ring_and_derivations (p q : k[X][X]) : formal_derivative_of_bivariate_poly (p + q) = formal_derivative_of_bivariate_poly p + formal_derivative_of_bivariate_poly q := by ext1 i; simp [formal_derivative_coeff_valuation_ring_and_derivations]

lemma formal_derivative_monomial_valuation_ring_and_derivations (n : ℕ) (a : k[X]) : formal_derivative_of_bivariate_poly (monomial n a) = monomial n (derivative a) := by
  ext1 i; simp only [formal_derivative_coeff_valuation_ring_and_derivations, coeff_monomial]; split_ifs <;> simp

lemma chain_property (D : Derivation k k⸨X⸩ k⸨X⸩) (u v : k⸨X⸩) (Q : k[X][X]) :
    D (Q.eval₂ (aeval u).toRingHom v) = (formal_derivative_of_bivariate_poly Q).eval₂ (aeval u).toRingHom v * D u +
      (derivative Q).eval₂ (aeval u).toRingHom v * D v := by
  induction Q using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [eval₂_add, map_add, hp, hq, formal_derivative_additive_valuation_ring_and_derivations, derivative_add, eval₂_add, eval₂_add]; ring
  | monomial n a =>
    rw [eval₂_monomial, formal_derivative_monomial_valuation_ring_and_derivations, eval₂_monomial, derivative_monomial, eval₂_monomial,
      Derivation.leibniz, Derivation.leibniz_pow]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Derivation.map_aeval, smul_eq_mul, map_mul,
      map_natCast, nsmul_eq_mul]
    ring

lemma map_eval₂ {L : Type} [CommRing L] [Algebra k L] {K : Type} [Field K] [Algebra k K] (j : K
    →ₐ[k] L) (x φ : K) (Q : k[X][X]) :
    j (Q.eval₂ (aeval x).toRingHom φ) = Q.eval₂ (aeval (j x)).toRingHom (j φ) := by
  have h : (j : K →+* L).comp (aeval x).toRingHom = (aeval (j x)).toRingHom :=
    RingHom.ext fun p : k[X] => by
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      exact (aeval_algHom_apply j x p).symm
  calc j (Q.eval₂ (aeval x).toRingHom φ) = (j : K →+* L) (Q.eval₂ (aeval x).toRingHom φ) := rfl
    _ = Q.eval₂ ((j : K →+* L).comp (aeval x).toRingHom) (j φ) := hom_eval₂ _ _ _ _
    _ = _ := by rw [h]

end Chain

section Rel
variable {k K : Type} [Field k] [Field K] [Algebra k K]

abbrev eval_bivariate_bivariate_polynomial_evaluation (x ψ : K) (Q : k[X][X]) : K := Q.eval₂ (aeval x).toRingHom ψ

lemma exists_nonzero_poly_vanishing_at_pair_valuation_ring_and_derivations (x ψ : K) [FiniteDimensional k⟮x⟯ K] :
    ∃ Q : k[X][X], Q ≠ 0 ∧ Q.natDegree ≤ finrank k⟮x⟯ K ∧ eval_bivariate_bivariate_polynomial_evaluation x ψ Q = 0 := by
  set d := finrank k⟮x⟯ K
  have hli : ¬ LinearIndependent k⟮x⟯ (fun i : Fin (d + 1) => ψ ^ (i : ℕ)) := by
    intro h; have := h.fintype_card_le_finrank; simp [d] at this
  obtain ⟨g, hg, i0, kernel_preservation_bounded_height_polynomials_and_eigenform_exi⟩ := Fintype.not_linearIndependent_iff.1 hli
  have hrep : ∀ i, ∃ r s : k[X], aeval x s ≠ 0 ∧ (g i : K) = aeval x r / aeval x s := by
    intro i
    obtain ⟨r, s, hrs⟩ := (IntermediateField.mem_adjoin_simple_iff k (g i : K)).1 (g i).2
    by_cases hs : aeval x s = 0
    · refine ⟨0, 1, by simp, ?_⟩; rw [hrs, hs, div_zero]; simp
    · exact ⟨r, s, hs, hrs⟩
  choose r s hs hrs using hrep
  classical
  let c : Fin (d + 1) → k[X] := fun i => r i * ∏ l ∈ Finset.univ.erase i, s l
  let Q : k[X][X] := ∑ i : Fin (d + 1), monomial (i : ℕ) (c i)
  have hS : ∏ l, aeval x (s l) ≠ 0 := Finset.prod_ne_zero_iff.2 fun l _ => hs l
  have hc : ∀ i, aeval x (c i) = (g i : K) * ∏ l, aeval x (s l) := by
    intro i
    simp only [c, map_mul, map_prod, hrs i, ← Finset.mul_prod_erase Finset.univ (fun l => aeval x
        (s l))
      (Finset.mem_univ i)]
    field_simp [hs i]
  have hcoeff : Q.coeff i0 = c i0 := by
    simp only [Q, finsetSum_coeff, coeff_monomial]
    rw [Finset.sum_eq_single i0 (fun b _ hb => if_neg (fun e => hb (Fin.ext e))) (by simp), if_pos
        rfl]
  refine ⟨Q, fun h0 => ?_, ?_, ?_⟩
  · have : aeval x (c i0) = 0 := by rw [← hcoeff, h0, coeff_zero, map_zero]
    rw [hc] at this
    rcases mul_eq_zero.1 this with h | h
    · exact kernel_preservation_bounded_height_polynomials_and_eigenform_exi (by exact_mod_cast h)
    · exact hS h
  · exact natDegree_sum_le_of_forall_le _ _ fun i _ =>
      (natDegree_monomial_le _).trans (Nat.lt_succ_iff.1 i.2)
  · simp only [eval_bivariate_bivariate_polynomial_evaluation, Q, eval₂_finsetSum, eval₂_monomial, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      hc]
    have h2 : ∑ i, (g i : K) * ψ ^ (i : ℕ) = 0 := by
      simp only [Algebra.smul_def, IntermediateField.algebraMap_apply] at hg; exact hg
    calc ∑ i, ((g i : K) * ∏ l, aeval x (s l)) * ψ ^ (i : ℕ)
        = (∑ i, (g i : K) * ψ ^ (i : ℕ)) * ∏ l, aeval x (s l) := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring
      _ = 0 := by rw [h2, zero_mul]

lemma exists_vanishing_poly_with_nonvanishing_derivative [CharZero k] (x ψ : K) (hx : Transcendental k x) [FiniteDimensional k⟮x⟯ K] :
    ∃ Q : k[X][X], Q ≠ 0 ∧ Q.natDegree ≤ finrank k⟮x⟯ K ∧ eval_bivariate_bivariate_polynomial_evaluation x ψ Q = 0 ∧
      eval_bivariate_bivariate_polynomial_evaluation x ψ (derivative Q) ≠ 0 := by
  classical
  have hex : ∃ m, ∃ Q : k[X][X], Q ≠ 0 ∧ Q.natDegree = m ∧ eval_bivariate_bivariate_polynomial_evaluation x ψ Q = 0 := by
    obtain ⟨Q, hQ, -, he⟩ := exists_nonzero_poly_vanishing_at_pair_valuation_ring_and_derivations (k := k) x ψ
    exact ⟨_, Q, hQ, rfl, he⟩
  obtain ⟨Q, hQ, total_coeff_degree, he⟩ := Nat.find_spec hex
  obtain ⟨Q', hQ', h_deriv_degree_le, coroot_commutes_with_other_e⟩ := exists_nonzero_poly_vanishing_at_pair_valuation_ring_and_derivations (k := k) x ψ
  refine ⟨Q, hQ, ?_, he, fun hd => ?_⟩
  · rw [total_coeff_degree]; exact (Nat.find_min' hex ⟨Q', hQ', rfl, coroot_commutes_with_other_e⟩).trans h_deriv_degree_le
  · have hn : Q.natDegree ≠ 0 := by
      intro h0
      rw [eq_C_of_natDegree_eq_zero h0] at he hQ
      simp only [eval_bivariate_bivariate_polynomial_evaluation, eval₂_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at he
      have := (transcendental_iff_injective.1 hx) (he.trans (map_zero (aeval x)).symm)
      exact hQ (by rw [this, C_0])
    have hD : derivative Q ≠ 0 := fun h => hn (derivative_eq_zero.1 h)
    have := natDegree_derivative_lt hn
    rw [total_coeff_degree] at this
    exact absurd (Nat.find_min hex this) (not_not.2 ⟨_, hD, rfl, hd⟩)

end Rel
end valuation_ring_and_derivations

namespace valuation_ring_and_derivations
section Deriv
variable {k : Type} [Field k]

lemma laurent_derivative_of_linear_plus_X : LaurentSeries.derivative k (HahnSeries.single (1 : ℤ) (1 : k)) = 1 := by
  rw [LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_single]
  simp

lemma nonvanishing_derivative_under_seminormative_condition [CharZero k] (f : k⸨X⸩) (h : f.order < 0) : LaurentSeries.derivative k f
    ≠ 0 := by
  intro h0
  have hf : f ≠ 0 := by intro e; rw [e, HahnSeries.order_zero] at h; exact lt_irrefl _ h
  have hc : f.coeff f.order ≠ 0 := fun e => hf (HahnSeries.coeff_order_eq_zero.1 e)
  have := congrArg (fun g : k⸨X⸩ => g.coeff (f.order - 1)) h0
  simp only [LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff, HahnSeries.coeff_zero,
    Nat.cast_one, sub_add_cancel, Ring.choose_one_right, zsmul_eq_mul] at this
  rcases mul_eq_zero.1 this with h1 | h1
  · exact absurd (Int.cast_eq_zero.1 h1) (ne_of_lt h)
  · exact hc h1

variable {K : Type} [Field K] [Algebra k K]

lemma derivation_evaluation_key_identity [CharZero k] (D : Derivation k k⸨X⸩ k⸨X⸩) (hD : ∀ f, D f = LaurentSeries.derivative
    k f)
    (j : K →ₐ[k] k⸨X⸩) (x φ : K) (a : k) (j_eq_x : j x = algebraMap k _ a + HahnSeries.single 1 1)
    (hφ : (j φ).order < 0) (Φ : k[X][X]) (h0 : eval_bivariate_bivariate_polynomial_evaluation x φ Φ = 0) (hT : eval_bivariate_bivariate_polynomial_evaluation x φ (derivative Φ) ≠ 0) :
    eval_bivariate_bivariate_polynomial_evaluation x φ (formal_derivative_of_bivariate_poly Φ) ≠ 0 ∧ j (-(eval_bivariate_bivariate_polynomial_evaluation x φ (derivative Φ)) / eval_bivariate_bivariate_polynomial_evaluation x φ (formal_derivative_of_bivariate_poly Φ)) * D (j φ) = 1 := by
  have hc := chain_property D (j x) (j φ) Φ
  rw [← map_eval₂, ← map_eval₂, ← map_eval₂] at hc
  simp only [eval_bivariate_bivariate_polynomial_evaluation] at h0 hT
  rw [h0, map_zero, map_zero, j_eq_x, map_add, D.map_algebraMap, zero_add, hD, laurent_derivative_of_linear_plus_X,
      mul_one] at hc
  have h_d : D (j φ) ≠ 0 := by rw [hD]; exact nonvanishing_derivative_under_seminormative_condition _ hφ
  have h_j_not_mem_t : j (eval_bivariate_bivariate_polynomial_evaluation x φ (derivative Φ)) ≠ 0 := by
    intro e; exact hT ((map_eq_zero_iff j (RingHom.injective (j : K →+* k⸨X⸩))).1 e)
  have hdx : eval_bivariate_bivariate_polynomial_evaluation x φ (formal_derivative_of_bivariate_poly Φ) ≠ 0 := by
    intro e
    simp only [eval_bivariate_bivariate_polynomial_evaluation] at e
    rw [e, map_zero, zero_add] at hc
    exact mul_ne_zero h_j_not_mem_t h_d hc.symm
  refine ⟨hdx, ?_⟩
  have eval_nonzero_5 : j (eval_bivariate_bivariate_polynomial_evaluation x φ (formal_derivative_of_bivariate_poly Φ)) ≠ 0 := by
    intro e; exact hdx ((map_eq_zero_iff j (RingHom.injective (j : K →+* k⸨X⸩))).1 e)
  rw [map_div₀, map_neg]
  simp only [eval_bivariate_bivariate_polynomial_evaluation] at eval_nonzero_5 h_j_not_mem_t ⊢
  field_simp
  linear_combination hc

end Deriv
end valuation_ring_and_derivations

namespace valuation_ring_and_derivations
section Count
open scoped ENNReal

lemma fiber_card {ι S : Type} (F : ι → ℝ≥0∞) (h : S → ℝ≥0∞) (pr : ι → S) (ρ : ι → ℂ) (q : S → ℂ[X]) (d
    : ℕ)
    (hq : ∀ s, q s ≠ 0 ∧ (q s).natDegree ≤ d) (bounded_integral_power_and_root : ∀ i, (q (pr i)).IsRoot (ρ i))
    (hinj : ∀ i i', pr i = pr i' → ρ i = ρ i' → i = i') (hF : ∀ i, F i ≤ h (pr i)) :
    ∑' i, F i ≤ d * ∑' s, h s := by
  classical
  let e : ι → Σ s : S, (q s).roots.toFinset := fun i =>
    ⟨pr i, ρ i, by rw [Multiset.mem_toFinset, mem_roots (hq _).1]; exact bounded_integral_power_and_root i⟩
  have he : Function.Injective e := by
    intro i i' hii'
    exact hinj i i' (congrArg Sigma.fst hii')
      (congrArg (fun p : Σ s : S, (q s).roots.toFinset => (p.2 : ℂ)) hii')
  calc ∑' i, F i ≤ ∑' i, h (pr i) := ENNReal.tsum_le_tsum hF
    _ = ∑' i, (fun p : Σ s : S, (q s).roots.toFinset => h p.1) (e i) := rfl
    _ ≤ ∑' p : Σ s : S, (q s).roots.toFinset, h p.1 :=
      ENNReal.tsum_comp_le_tsum_of_injective he (fun p => h p.1)
    _ = ∑' s, ∑' _ : (q s).roots.toFinset, h s := ENNReal.tsum_sigma' _
    _ ≤ ∑' s, (d : ℝ≥0∞) * h s := by
      refine ENNReal.tsum_le_tsum fun s => ?_
      rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      gcongr
      rw [Fintype.card_coe]
      exact_mod_cast (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (hq s).2)
    _ = d * ∑' s, h s := ENNReal.tsum_mul_left

lemma norm_ratio_identity_valuation_ring_and_derivations (P w G A B : ℂ) (hw : w ^ 2 = G) (hw0 : w ≠ 0) :
    ‖P / w * (-A / B)‖ₑ ^ (2 : ℝ) = ‖P‖ₑ ^ 2 / ‖G‖ₑ * ‖A / B‖ₑ ^ 2 := by
  rw [ENNReal.rpow_two, ← hw, enorm_pow, neg_div, mul_neg, enorm_neg, enorm_mul, div_eq_mul_inv P,
    enorm_mul, enorm_inv hw0, mul_pow, mul_pow, ← ENNReal.inv_pow, div_eq_mul_inv (‖P‖ₑ ^ 2)]

end Count
end valuation_ring_and_derivations

namespace valuation_ring_and_derivations
section Rep
variable {k K : Type} [Field k] [Field K] [Algebra k K]

lemma rep (x α : K) [FiniteDimensional k⟮x⟯ K] (hα : k⟮x⟯⟮α⟯ = ⊤) (g : K) :
    ∃ (Q : k[X][X]) (B : k[X]), aeval x B ≠ 0 ∧ g * aeval x B = eval_bivariate_bivariate_polynomial_evaluation x α Q := by
  have hint : IsIntegral k⟮x⟯ α := .of_finite _ _
  have hg : g ∈ Algebra.adjoin k⟮x⟯ {α} := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hint.isAlgebraic, hα]; trivial
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hg
  obtain ⟨P, rfl⟩ := hg
  have hrep : ∀ i, ∃ r s : k[X], aeval x s ≠ 0 ∧ (P.coeff i : K) = aeval x r / aeval x s := by
    intro i
    obtain ⟨r, s, hrs⟩ := (IntermediateField.mem_adjoin_simple_iff k (P.coeff i : K)).1 (P.coeff
        i).2
    by_cases hs : aeval x s = 0
    · refine ⟨0, 1, by simp, ?_⟩; rw [hrs, hs, div_zero]; simp
    · exact ⟨r, s, hs, hrs⟩
  choose r s hs hrs using hrep
  classical
  set N := P.natDegree + 1
  refine ⟨∑ i ∈ Finset.range N, monomial i (r i * ∏ l ∈ (Finset.range N).erase i, s l),
    ∏ l ∈ Finset.range N, s l, by rw [map_prod]; exact Finset.prod_ne_zero_iff.2 fun l _ => hs l,
        ?_⟩
  have h1 : (aeval α P : K) = ∑ i ∈ Finset.range N, (P.coeff i : K) * α ^ i := by
    rw [aeval_eq_sum_range]
    simp only [Algebra.smul_def, IntermediateField.algebraMap_apply, N]
  simp only [AlgHom.toRingHom_eq_coe, eval_bivariate_bivariate_polynomial_evaluation, eval₂_finsetSum, eval₂_monomial, RingHom.coe_coe,
    map_mul, map_prod, h1, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [hrs i, ← Finset.mul_prod_erase (Finset.range N) (fun l => aeval x (s l)) hi]
  field_simp [hs i]

end Rep
end valuation_ring_and_derivations

namespace valuation_ring_and_derivations
section delta_function_structure
variable {k K : Type} [Field k] [Field K] [Algebra k K] {j : K →ₐ[k] k⸨X⸩}
  {σ : k →+* ℂ} {φ : K}

lemma Val.growth_bound_finset_sum {χ : valuation_adjoin_subalgebra j →+* ℂ} (hχ : χ.comp (algebraMap k (valuation_adjoin_subalgebra j)) = σ) {ι : Type}
    (s : Finset ι) (f : ι → K) (w : ι → ℂ) (h : ∀ i ∈ s, Val j χ (f i) (w i)) :
    Val j χ (∑ i ∈ s, f i) (∑ i ∈ s, w i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Val.zero_2 hχ
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma eval_term (hφ : field_membership_via_valuation_subring j φ) (add_order_eq_n : (j φ).order < 0)
    (hfin : Module.Finite (Algebra.adjoin k {φ}) (integralClosure (Algebra.adjoin k {φ}) K)) :
    ∃ (n : ℕ) (gen : Fin n → K), (∀ l, field_membership_via_valuation_subring j (gen l)) ∧
      ∀ f, field_membership_via_valuation_subring j f → ∃ P : Fin n → k[X], f = ∑ l, aeval φ (P l) * gen l := by
  obtain ⟨n, s, hs⟩ := Module.Finite.exists_fin (R := Algebra.adjoin k {φ})
    (M := integralClosure (Algebra.adjoin k {φ}) K)
  refine ⟨n, fun l => (s l : K), fun l => integral_implies_val hφ (s l).2, fun f hf => ?_⟩
  have hm : (⟨f, negative_order_integral add_order_eq_n hf⟩ : integralClosure (Algebra.adjoin k {φ}) K) ∈
      Submodule.span (Algebra.adjoin k {φ}) (Set.range s) := by rw [hs]; trivial
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hm
  have hc' : ∀ l, ∃ P : k[X], ((c l : Algebra.adjoin k {φ}) : K) = aeval φ P := by
    intro l
    have : ((c l : Algebra.adjoin k {φ}) : K) ∈ (aeval (R := k) φ).range := by
      rw [← Algebra.adjoin_singleton_eq_range_aeval]; exact (c l).2
    obtain ⟨P, hP⟩ := this
    exact ⟨P, hP.symm⟩
  choose P hP using hc'
  refine ⟨P, ?_⟩
  have := congrArg Subtype.val hc
  simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] at this
  rw [← this]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← hP l, Algebra.smul_def]
  rfl

lemma finite_type_ring_hom_separated (hφ : field_membership_via_valuation_subring j φ) {n : ℕ} (gen : Fin n → K)
    (hgen : ∀ f, field_membership_via_valuation_subring j f → ∃ P : Fin n → k[X], f = ∑ l, aeval φ (P l) * gen l)
    (hPL : ∀ y, y ∈ valuation_adjoin_subalgebra j ↔ ∃ f, field_membership_via_valuation_subring j f ∧ j f = y)
    {χ₁ χ₂ : valuation_adjoin_subalgebra j →+* ℂ} (h₁ : χ₁.comp (algebraMap k (valuation_adjoin_subalgebra j)) = σ)
    (h₂ : χ₂.comp (algebraMap k (valuation_adjoin_subalgebra j)) = σ) (hT : χ₁ (lift_adjoin_element j φ hφ) = χ₂ (lift_adjoin_element j φ hφ))
    (v : Fin n → ℂ) (hv₁ : ∀ l, Val j χ₁ (gen l) (v l)) (hv₂ : ∀ l, Val j χ₂ (gen l) (v l)) : χ₁ =
        χ₂ := by
  ext ⟨y, hy⟩
  obtain ⟨f, hf, rfl⟩ := (hPL y).1 hy
  obtain ⟨P, hPf⟩ := hgen f hf
  have key : ∀ χ : valuation_adjoin_subalgebra j →+* ℂ, χ.comp (algebraMap k (valuation_adjoin_subalgebra j)) = σ →
      (∀ l, Val j χ (gen l) (v l)) →
      χ (lift_adjoin_element j f hf) = ∑ l, ((P l).map σ).eval (χ (lift_adjoin_element j φ hφ)) * v l := by
    intro χ hχ frame_derivative_formula
    have h := Val.growth_bound_finset_sum hχ Finset.univ (fun l => aeval φ (P l) * gen l) _
      (fun l _ => (Val.product_ball hχ (Val.val_of_integral_element hφ) (P l)).mul (frame_derivative_formula l))
    rw [← hPf] at h
    exact (Val.val_of_integral_element hf).unique_2 h
  show χ₁ (lift_adjoin_element j f hf) = χ₂ (lift_adjoin_element j f hf)
  rw [key χ₁ h₁ hv₁, key χ₂ h₂ hv₂, hT]

end delta_function_structure
end valuation_ring_and_derivations

namespace valuation_ring_and_derivations
section Point
open scoped ENNReal
variable {k K : Type} [Field k] [Field K] [Algebra k K] {j : K →ₐ[k] k⸨X⸩} {σ : k →+* ℂ}

lemma evalEval_map_eval (z r : ℂ) (P : ℂ[X][X]) : P.evalEval z r = (P.map (evalRingHom z)).eval
    r := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp [evalEval_add, hp, hq]
  | monomial n a => simp [evalEval]

variable (j σ) in
def good_function_structure_probabilistic_independence_bounds (φ : K) (hφ : field_membership_via_valuation_subring j φ) (T : ℂ) (g : K) : Prop :=
  ∀ χ : valuation_adjoin_subalgebra j →+* ℂ, χ.comp (algebraMap k (valuation_adjoin_subalgebra j)) = σ → χ (lift_adjoin_element j φ hφ) = T → ∃ w,
      Val j χ g w

lemma eval_ratio_bound (x y φ c f α : K) (hφ : field_membership_via_valuation_subring j φ) (hc : field_membership_via_valuation_subring j c) (hcf : field_membership_via_valuation_subring j (c * f))
    (G p : k[X]) (Φ h_phi_8 : k[X][X]) (i0 norm_quotient_bound : ℕ) {n : ℕ} (gen : Fin n → K) (h_generators : Fin n → k[X][X])
    (derivation_wronskian_galois_invariance : Fin n → k[X]) (h_y_property_3 : y ^ 2 = aeval x G) (hy0 : y ≠ 0) (valuation_subring_integral_2 : eval_bivariate_bivariate_polynomial_evaluation x φ (derivative Φ) ≠ 0)
    (h_eval_ne_zero_16 : eval_bivariate_bivariate_polynomial_evaluation x φ (formal_derivative_of_bivariate_poly Φ) ≠ 0) (hc0 : c ≠ 0)
    (hf : f = aeval x p / y * (-(eval_bivariate_bivariate_polynomial_evaluation x φ (derivative Φ)) / eval_bivariate_bivariate_polynomial_evaluation x φ (formal_derivative_of_bivariate_poly Φ)))
    (hΦ : eval_bivariate_bivariate_polynomial_evaluation x φ Φ = 0) (coeff_eq_one : eval_bivariate_bivariate_polynomial_evaluation x α h_phi_8 = 0) (hq_exists : h_phi_8.natDegree ≤ norm_quotient_bound)
    (kernel_preservation_bounded_height_polynomials_and_eigenform_exi : aeval x (h_phi_8.coeff i0) ≠ 0) (hB0 : ∀ l, aeval x (derivation_wronskian_galois_invariance l) ≠ 0)
    (hrep : ∀ l, gen l * aeval x (derivation_wronskian_galois_invariance l) = eval_bivariate_bivariate_polynomial_evaluation x α (h_generators l))
    (hgen : ∀ f, field_membership_via_valuation_subring j f → ∃ P : Fin n → k[X], f = ∑ l, aeval φ (P l) * gen l) (h_gen_bound : ∀ l, field_membership_via_valuation_subring
        j (gen l))
    (hPL : ∀ y, y ∈ valuation_adjoin_subalgebra j ↔ ∃ f, field_membership_via_valuation_subring j f ∧ j f = y) (T : ℂ)
    (nested_aeval_evaluation_map : good_function_structure_probabilistic_independence_bounds j σ φ hφ T x) (gy : good_function_structure_probabilistic_independence_bounds j σ φ hφ T y) (inv_good_bounds : good_function_structure_probabilistic_independence_bounds j σ φ hφ T y⁻¹)
    (seq_q_param_toM : good_function_structure_probabilistic_independence_bounds j σ φ hφ T (eval_bivariate_bivariate_polynomial_evaluation x φ (derivative Φ))⁻¹) (wronskian_criterion : good_function_structure_probabilistic_independence_bounds j σ φ hφ T (eval_bivariate_bivariate_polynomial_evaluation x φ (formal_derivative_of_bivariate_poly Φ))⁻¹)
    (gc : good_function_structure_probabilistic_independence_bounds j σ φ hφ T c⁻¹) (h_decomp_17 : good_function_structure_probabilistic_independence_bounds j σ φ hφ T α) (quadratic_char_poly : good_function_structure_probabilistic_independence_bounds j σ φ hφ T (aeval x (h_phi_8.coeff
        i0))⁻¹)
    (block_count_with_ceil : ∀ l, good_function_structure_probabilistic_independence_bounds j σ φ hφ T (aeval x (derivation_wronskian_galois_invariance l))⁻¹) :
    ∑' χ : {χ : valuation_adjoin_subalgebra j →+* ℂ // χ.comp (algebraMap k (valuation_adjoin_subalgebra j)) = σ ∧ χ (lift_adjoin_element j φ hφ) =
        T},
      ‖χ.1 (lift_adjoin_element j (c * f) hcf) / χ.1 (lift_adjoin_element j c hc)‖ₑ ^ (2 : ℝ) ≤
    norm_quotient_bound * ∑' z : {z | (Φ.map (mapRingHom σ)).evalEval z T = 0 ∧
        (derivative (Φ.map (mapRingHom σ))).evalEval z T ≠ 0 ∧ ((formal_derivative_of_bivariate_poly Φ).map (mapRingHom
            σ)).evalEval z T ≠ 0},
      ‖(p.map σ).eval z.1‖ₑ ^ 2 / ‖(G.map σ).eval z.1‖ₑ *
        ‖(derivative (Φ.map (mapRingHom σ))).evalEval z.1 T /
          ((formal_derivative_of_bivariate_poly Φ).map (mapRingHom σ)).evalEval z.1 T‖ₑ ^ 2 := by
  classical
  let ι := {χ : valuation_adjoin_subalgebra j →+* ℂ // χ.comp (algebraMap k (valuation_adjoin_subalgebra j)) = σ ∧ χ (lift_adjoin_element j φ hφ) = T}
  choose generator_map_basis_enumeration_generator_decomposition hz using fun χ : ι => nested_aeval_evaluation_map χ.1 χ.2.1 χ.2.2
  choose weight_value_nonzero_at hwy using fun χ : ι => gy χ.1 χ.2.1 χ.2.2
  choose h_chi_choice chi_witness using fun χ : ι => inv_good_bounds χ.1 χ.2.1 χ.2.2
  choose formal_deriv_coeff h_w_mem_t using fun χ : ι => seq_q_param_toM χ.1 χ.2.1 χ.2.2
  choose h_prop_7 h_chi using fun χ : ι => wronskian_criterion χ.1 χ.2.1 χ.2.2
  choose omega_matrix_def hwc using fun χ : ι => gc χ.1 χ.2.1 χ.2.2
  choose rα h_case_eq using fun χ : ι => h_decomp_17 χ.1 χ.2.1 χ.2.2
  choose theta_power_homogeneous_poly hwq using fun χ : ι => quadratic_char_poly χ.1 χ.2.1 χ.2.2
  choose h_spec_map_eq_2 hwB using fun (χ : ι) l => block_count_with_ceil l χ.1 χ.2.1 χ.2.2
  have h_phi_zero_2 : ∀ χ : ι, Val j χ.1 φ T := fun χ => by
    have := Val.val_of_integral_element (χ := χ.1) hφ; rwa [χ.2.2] at this
  have h_cong_fun_eval : ∀ χ : ι, (Φ.map (mapRingHom σ)).evalEval (generator_map_basis_enumeration_generator_decomposition χ) T = 0 := fun χ => by
    have h := Val.val_eval2_bivariate χ.2.1 (hz χ) (h_phi_zero_2 χ) Φ
    rw [show Φ.eval₂ (aeval x).toRingHom φ = 0 from hΦ] at h
    exact h.unique_2 (Val.zero_2 χ.2.1)
  have w_matrix_bound : ∀ χ : ι, (derivative (Φ.map (mapRingHom σ))).evalEval (generator_map_basis_enumeration_generator_decomposition χ) T ≠ 0 := fun χ => by
    rw [derivative_map]
    exact Val.val_inv_nonzero_valuation_ring_and_derivations χ.2.1 valuation_subring_integral_2 (Val.val_eval2_bivariate χ.2.1 (hz χ) (h_phi_zero_2 χ) _) (h_w_mem_t χ)
  have relation_val_eq : ∀ χ : ι, ((formal_derivative_of_bivariate_poly Φ).map (mapRingHom σ)).evalEval (generator_map_basis_enumeration_generator_decomposition χ) T ≠ 0 := fun χ =>
    Val.val_inv_nonzero_valuation_ring_and_derivations χ.2.1 h_eval_ne_zero_16 (Val.val_eval2_bivariate χ.2.1 (hz χ) (h_phi_zero_2 χ) _) (h_chi χ)
  have hw0 : ∀ χ : ι, weight_value_nonzero_at χ ≠ 0 := fun χ => Val.val_inv_nonzero_valuation_ring_and_derivations χ.2.1 hy0 (hwy χ) (chi_witness χ)
  have hwG : ∀ χ : ι, weight_value_nonzero_at χ ^ 2 = (G.map σ).eval (generator_map_basis_enumeration_generator_decomposition χ) := fun χ => by
    have h := (hwy χ).pow χ.2.1 2
    rw [h_y_property_3] at h
    exact h.unique_2 (Val.product_ball χ.2.1 (hz χ) G)
  have hvf : ∀ χ : ι, Val j χ.1 f ((p.map σ).eval (generator_map_basis_enumeration_generator_decomposition χ) / weight_value_nonzero_at χ *
      (-((derivative (Φ.map (mapRingHom σ))).evalEval (generator_map_basis_enumeration_generator_decomposition χ) T) /
        ((formal_derivative_of_bivariate_poly Φ).map (mapRingHom σ)).evalEval (generator_map_basis_enumeration_generator_decomposition χ) T)) := fun χ => by
    have h1 := Val.val_eval2_bivariate χ.2.1 (hz χ) (h_phi_zero_2 χ) (derivative Φ)
    have h2 := Val.val_eval2_bivariate χ.2.1 (hz χ) (h_phi_zero_2 χ) (formal_derivative_of_bivariate_poly Φ)
    have h3 := (Val.product_ball χ.2.1 (hz χ) p).mul ((hwy χ).one_inv_x hy0 (hw0 χ))
    have h4 := (h1.neg_mem_2 χ.2.1).mul (h2.one_inv_x h_eval_ne_zero_16 (relation_val_eq χ))
    rw [hf, derivative_map, div_eq_mul_inv, div_eq_mul_inv _ (eval_bivariate_bivariate_polynomial_evaluation x φ (formal_derivative_of_bivariate_poly Φ)), div_eq_mul_inv,
      div_eq_mul_inv (-_)]
    exact h3.mul h4
  have h_ratio_in_oval : ∀ χ : ι, χ.1 (lift_adjoin_element j (c * f) hcf) / χ.1 (lift_adjoin_element j c hc) = (p.map σ).eval (generator_map_basis_enumeration_generator_decomposition χ) / weight_value_nonzero_at χ *
      (-((derivative (Φ.map (mapRingHom σ))).evalEval (generator_map_basis_enumeration_generator_decomposition χ) T) /
        ((formal_derivative_of_bivariate_poly Φ).map (mapRingHom σ)).evalEval (generator_map_basis_enumeration_generator_decomposition χ) T) := fun χ => by
    have hc1 := Val.val_inv_nonzero_valuation_ring_and_derivations χ.2.1 hc0 (Val.val_of_integral_element hc) (hwc χ)
    have e := (Val.val_of_integral_element (χ := χ.1) hcf).unique_2 ((Val.val_of_integral_element hc).mul (hvf χ))
    rw [e]; field_simp
  let S := {z | (Φ.map (mapRingHom σ)).evalEval z T = 0 ∧
    (derivative (Φ.map (mapRingHom σ))).evalEval z T ≠ 0 ∧ ((formal_derivative_of_bivariate_poly Φ).map (mapRingHom σ)).evalEval z
        T ≠ 0}
  let transcendence_degree_inequalities : ℂ → ℂ[X] := fun z => (h_phi_8.map (mapRingHom σ)).map (evalRingHom z)
  have hPz : ∀ χ : ι, transcendence_degree_inequalities (generator_map_basis_enumeration_generator_decomposition χ) ≠ 0 := fun χ => by
    intro h0
    have h := congrArg (fun P : ℂ[X] => P.coeff i0) h0
    simp only [transcendence_degree_inequalities, coeff_map, coeff_zero, coe_evalRingHom, coe_mapRingHom] at h
    exact Val.val_inv_nonzero_valuation_ring_and_derivations χ.2.1 kernel_preservation_bounded_height_polynomials_and_eigenform_exi (Val.product_ball χ.2.1 (hz χ) _) (hwq χ) h
  refine fiber_card (ι := ι) (S := S) _ _ (fun χ => ⟨generator_map_basis_enumeration_generator_decomposition χ, h_cong_fun_eval χ, w_matrix_bound χ, relation_val_eq χ⟩) rα
    (fun z => if transcendence_degree_inequalities z.1 ≠ 0 then transcendence_degree_inequalities z.1 else 1) norm_quotient_bound (fun z => ?_) (fun χ => ?_) (fun χ χ' h1 h2 =>
        ?_)
    (fun χ => ?_)
  · split_ifs with h
    · exact ⟨h, (natDegree_map_le).trans ((natDegree_map_le).trans hq_exists)⟩
    · exact ⟨one_ne_zero, by simp⟩
  · simp only [if_pos (hPz χ)]
    have h := Val.val_eval2_bivariate χ.2.1 (hz χ) (h_case_eq χ) h_phi_8
    rw [show h_phi_8.eval₂ (aeval x).toRingHom α = 0 from coeff_eq_one] at h
    have := h.unique_2 (Val.zero_2 χ.2.1)
    show ((h_phi_8.map (mapRingHom σ)).map (evalRingHom (generator_map_basis_enumeration_generator_decomposition χ))).eval (rα χ) = 0
    rw [← evalEval_map_eval]
    exact this
  · have hz' : generator_map_basis_enumeration_generator_decomposition χ = generator_map_basis_enumeration_generator_decomposition χ' := congrArg Subtype.val h1
    have frame_derivative_formula : ∀ (ξ : ι), generator_map_basis_enumeration_generator_decomposition ξ = generator_map_basis_enumeration_generator_decomposition χ → rα ξ = rα χ → ∀ l, Val j ξ.1 (gen l)
        (((h_generators l).map (mapRingHom σ)).evalEval (generator_map_basis_enumeration_generator_decomposition χ) (rα χ) / ((derivation_wronskian_galois_invariance l).map σ).eval (generator_map_basis_enumeration_generator_decomposition χ)) := by
      intro ξ e1 e2 l
      have hb := Val.val_inv_nonzero_valuation_ring_and_derivations ξ.2.1 (hB0 l) (Val.product_ball ξ.2.1 (hz ξ) (derivation_wronskian_galois_invariance l)) (hwB ξ l)
      have h := (Val.val_of_integral_element (χ := ξ.1) (h_gen_bound l)).mul (Val.product_ball ξ.2.1 (hz ξ) (derivation_wronskian_galois_invariance l))
      rw [hrep l] at h
      have e := h.unique_2 (Val.val_eval2_bivariate ξ.2.1 (hz ξ) (h_case_eq ξ) (h_generators l))
      rw [← e1, ← e2, ← e]
      field_simp
      exact Val.val_of_integral_element (h_gen_bound l)
    exact Subtype.ext (finite_type_ring_hom_separated hφ gen hgen hPL χ.2.1 χ'.2.1 (χ.2.2.trans χ'.2.2.symm) _
      (frame_derivative_formula χ rfl rfl) (frame_derivative_formula χ' hz'.symm h2.symm))
  · rw [h_ratio_in_oval χ, norm_ratio_identity_valuation_ring_and_derivations _ _ _ _ _ (hwG χ) (hw0 χ)]

end Point
end valuation_ring_and_derivations

theorem valuation_ring_and_derivations : master_with_implies_mordell_heights_and_laurent_derivatives_2 := by
  intro valuation_ext_2 mv_poly_add_coeff k K _ _ _ g G p x y a b j σ hgen hat hy top_val_eq
  have : CharZero k := RingHom.charZero σ
  have j_eq_x := hat.1
  have h_ring_hom_inj : Function.Injective j := (j : K →+* k⸨X⸩).injective
  have x_not_in_range : x ∉ (algebraMap k K).range := by
    rintro ⟨e, rfl⟩
    have h1 := congrArg (fun s : k⸨X⸩ => s.coeff 1) j_eq_x
    simp [LaurentSeries.algebraMap_apply, HahnSeries.C_apply] at h1
  obtain ⟨h_gen_decomp, h_approx_witness, -⟩ := hgen.2 x x_not_in_range
  have := h_approx_witness
  have ht : ∃ t, (j t).order = 1 := ⟨x - algebraMap k K a, by
    rw [map_sub, j_eq_x, AlgHom.commutes, add_sub_cancel_left, HahnSeries.order_single one_ne_zero]⟩
  by_cases hη : aeval x p / y = 0
  · refine ⟨0, 0, 1, one_ne_zero, by simp [hη], ?_⟩
    simp
  have hy0 : y ≠ 0 := fun h => hη (by simp [h])
  obtain ⟨φ, hφ, add_order_eq_n⟩ := valuation_ext_2.has_neg_order_element k K g j hgen ht
  obtain ⟨D, hD⟩ := valuation_ext_2.leibniz k
  obtain ⟨Φ, -, h_nat_degree_le, hΦ, h_entry_le_one⟩ := valuation_ring_and_derivations.exists_vanishing_poly_with_nonvanishing_derivative x φ h_gen_decomp
  obtain ⟨h_diff_at_2, group_convolution_form⟩ := valuation_ring_and_derivations.derivation_evaluation_key_identity D hD j x φ a j_eq_x add_order_eq_n Φ hΦ h_entry_le_one
  obtain ⟨-, -, sieve_nonzero_cond⟩ := valuation_ext_2.cardinality_delta_norm_bounds k K g j hgen ht
  have h_min_gap : ∀ f : K, ∃ c, c ≠ 0 ∧ field_membership_via_valuation_subring j c ∧ field_membership_via_valuation_subring j (c * f) := fun f => by
    obtain ⟨c, h1, h2, h3⟩ := sieve_nonzero_cond f; exact ⟨c, h1, h2, h3⟩
  set f := aeval x p / y * (-(valuation_ring_and_derivations.eval_bivariate_bivariate_polynomial_evaluation x φ (derivative Φ)) /
    valuation_ring_and_derivations.eval_bivariate_bivariate_polynomial_evaluation x φ (valuation_ring_and_derivations.formal_derivative_of_bivariate_poly Φ)) with hf
  obtain ⟨c, hc0, hc, hcf⟩ := h_min_gap f
  have h_not_in_range_2 : φ ∉ (algebraMap k K).range := by
    rintro ⟨e, rfl⟩
    rw [AlgHom.commutes, LaurentSeries.algebraMap_apply, HahnSeries.order_C] at add_order_eq_n
    exact lt_irrefl 0 add_order_eq_n
  obtain ⟨h_gen_witness_2, h_gen_witness, -⟩ := hgen.2 φ h_not_in_range_2
  obtain ⟨closure_nonvanishing, -, nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat, -, -⟩ := valuation_ext_2.closure k K φ h_gen_witness_2 h_gen_witness
  have gauss_valuation_on_polynomials : ∀ c' : K, c' ≠ 0 → ∃ P : k[X], P ≠ 0 ∧ ∃ c'', field_membership_via_valuation_subring j c'' ∧ c' * c'' = aeval φ P :=
    fun c' h => valuation_ring_and_derivations.clearing_denominator_integral hφ nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat h
  obtain ⟨n, gen, h_gen_bound, h_ratio_well_def⟩ := valuation_ring_and_derivations.eval_term hφ add_order_eq_n closure_nonvanishing
  obtain ⟨α, hα⟩ := Field.exists_primitive_element k⟮x⟯ K
  choose h_generators derivation_wronskian_galois_invariance hB0 hrep using fun l => valuation_ring_and_derivations.rep x α hα (gen l)
  obtain ⟨h_phi_8, dim_one_tower, h_tower_relation, coeff_eq_one⟩ := valuation_ring_and_derivations.exists_nonzero_poly_vanishing_at_pair_valuation_ring_and_derivations (k := k) x α
  obtain ⟨i0, kernel_preservation_bounded_height_polynomials_and_eigenform_exi⟩ : ∃ i, h_phi_8.coeff i ≠ 0 := by
    by_contra h; push Not at h; exact dim_one_tower (Polynomial.ext fun i => by simp [h i])
  have h_not_in_ideal : aeval x (h_phi_8.coeff i0) ≠ 0 := fun h =>
    kernel_preservation_bounded_height_polynomials_and_eigenform_exi ((transcendental_iff_injective.1 h_gen_decomp) (h.trans (map_zero (aeval x)).symm))
  have hPL := (valuation_ext_2.main_hypotheses_bundle k K g j hgen ht).1
  choose E hE using fun g' : K => valuation_ring_and_derivations.valuation_existence_outside_finite_set (σ := σ) hφ h_min_gap gauss_valuation_on_polynomials g'
  have good : ∀ g' T, T ∉ E g' → valuation_ring_and_derivations.good_function_structure_probabilistic_independence_bounds j σ φ hφ T g' :=
    fun g' T hT χ hχ h_rewrite_5 => hE g' χ hχ (h_rewrite_5 ▸ hT)
  classical
  let exceptional_set : Finset ℂ := E x ∪ E y ∪ E y⁻¹ ∪ E (valuation_ring_and_derivations.eval_bivariate_bivariate_polynomial_evaluation x φ (derivative Φ))⁻¹ ∪
    E (valuation_ring_and_derivations.eval_bivariate_bivariate_polynomial_evaluation x φ (valuation_ring_and_derivations.formal_derivative_of_bivariate_poly Φ))⁻¹ ∪ E c⁻¹ ∪ E α ∪ E (aeval x (h_phi_8.coeff i0))⁻¹ ∪
    Finset.univ.biUnion (fun l => E (aeval x (derivation_wronskian_galois_invariance l))⁻¹)
  refine ⟨valuation_ring_and_derivations.lift_adjoin_element j φ hφ, valuation_ring_and_derivations.lift_adjoin_element j (c * f) hcf, valuation_ring_and_derivations.lift_adjoin_element j c hc, ?_,
      ?_, ?_⟩
  · intro h; apply hc0; apply h_ring_hom_inj; rw [map_zero]; exact congrArg Subtype.val h
  · show j c * j (aeval x p / y) = j (c * f) * LaurentSeries.derivative k (j φ) ^ 1
    rw [pow_one, ← hD, map_mul, hf, map_mul, mul_assoc, mul_assoc, group_convolution_form, mul_one]
  · simp only [Nat.cast_one, div_one]
    set d := finrank k⟮x⟯ K
    have hΨ : ∀ i, ((valuation_ring_and_derivations.formal_derivative_of_bivariate_poly Φ).map (mapRingHom σ)).coeff i =
        derivative ((Φ.map (mapRingHom σ)).coeff i) := fun i => by
      simp [coeff_map, valuation_ring_and_derivations.formal_derivative_coeff_valuation_ring_and_derivations, derivative_map]
    have hmeas : Measurable fun z : ℂ => ‖(p.map σ).eval z‖ₑ ^ 2 / ‖(G.map σ).eval z‖ₑ := by
        fun_prop
    have hCA := mv_poly_add_coeff (Φ.map (mapRingHom σ)) ((valuation_ring_and_derivations.formal_derivative_of_bivariate_poly Φ).map (mapRingHom σ)) _ hΨ hmeas
    have h_ideal_membership_5 : MeasureTheory.volume (exceptional_set : Set ℂ) = 0 := exceptional_set.finite_toSet.measure_zero _
    calc _ ≤ ∫⁻ T, (d : ℝ≥0∞) * ∑' z : {z | (Φ.map (mapRingHom σ)).evalEval z T = 0 ∧
            (derivative (Φ.map (mapRingHom σ))).evalEval z T ≠ 0 ∧
            ((valuation_ring_and_derivations.formal_derivative_of_bivariate_poly Φ).map (mapRingHom σ)).evalEval z T ≠ 0},
          ‖(p.map σ).eval z.1‖ₑ ^ 2 / ‖(G.map σ).eval z.1‖ₑ *
            ‖(derivative (Φ.map (mapRingHom σ))).evalEval z.1 T /
              ((valuation_ring_and_derivations.formal_derivative_of_bivariate_poly Φ).map (mapRingHom σ)).evalEval z.1 T‖ₑ ^ 2 := by
          refine MeasureTheory.lintegral_mono_ae ?_
          filter_upwards [MeasureTheory.measure_eq_zero_iff_ae_notMem.1 h_ideal_membership_5] with T hT
          simp only [exceptional_set, Finset.coe_union, Finset.coe_biUnion, Set.mem_union, Set.mem_iUnion,
            Finset.coe_univ, Set.mem_univ, Finset.mem_coe, not_or, not_exists] at hT
          obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, reduction_coordinate_height_dichotomy⟩, h7⟩, z_sub_x_ne_zero⟩, h_sub_ne_zero⟩ := hT
          exact valuation_ring_and_derivations.eval_ratio_bound x y φ c f α hφ hc hcf G p Φ h_phi_8 i0 d gen h_generators derivation_wronskian_galois_invariance hy hy0 h_entry_le_one
              h_diff_at_2 hc0
            hf hΦ coeff_eq_one h_tower_relation h_not_in_ideal hB0 hrep h_ratio_well_def h_gen_bound hPL T (good _ _ h1) (good _ _ h2) (good _ _ h3)
            (good _ _ h4) (good _ _ h5) (good _ _ reduction_coordinate_height_dichotomy) (good _ _ h7) (good _ _ z_sub_x_ne_zero)
            (fun l => good _ _ (h_sub_ne_zero l trivial))
      _ = d * ∫⁻ T, ∑' z : {z | (Φ.map (mapRingHom σ)).evalEval z T = 0 ∧
            (derivative (Φ.map (mapRingHom σ))).evalEval z T ≠ 0 ∧
            ((valuation_ring_and_derivations.formal_derivative_of_bivariate_poly Φ).map (mapRingHom σ)).evalEval z T ≠ 0},
          ‖(p.map σ).eval z.1‖ₑ ^ 2 / ‖(G.map σ).eval z.1‖ₑ *
            ‖(derivative (Φ.map (mapRingHom σ))).evalEval z.1 T /
              ((valuation_ring_and_derivations.formal_derivative_of_bivariate_poly Φ).map (mapRingHom σ)).evalEval z.1 T‖ₑ ^ 2 :=
          MeasureTheory.lintegral_const_mul' _ _ (by simp)
      _ ≤ d * ((Φ.map (mapRingHom σ)).natDegree * top_val (p.map σ) (G.map σ)) := by
          gcongr; exact hCA
      _ ≤ d * (d * top_val (p.map σ) (G.map σ)) := by
          gcongr; exact_mod_cast (natDegree_map_le).trans h_nat_degree_le
      _ = (d : ℝ≥0∞) ^ 2 * top_val (p.map σ) (G.map σ) := by ring
      _ ≤ 1 := top_val_eq

end bounded_height_framework.height_bound_conjectures_2.mordell_heights_and_laurent_derivatives
