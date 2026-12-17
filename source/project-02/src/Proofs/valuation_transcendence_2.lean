import Proofs.valuation_axiom_hierarchy

noncomputable section
namespace bounded_height_framework.filter_structure_shift_lift_convexity.valuation_filtration_transcendence
open valuation_derivation_degree.V Polynomial IntermediateField

variable {K L : Type} [Field K] [Field L] [Algebra K L]

theorem valuation_aeval_degree_valuation_filtration_transcendence (Q : place_type_measure_minkowski_constructions K L) {f : L} (hf : 1 < Q.1 f) {p : K[X]} (hp : p ≠ 0) :
    Q.1 (aeval f p) = Q.1 f ^ p.natDegree := by
  have hc : ∀ a : K, a ≠ 0 → Q.1 (algebraMap K L a) = 1 := fun a ha => Q.2.2 a ha
  rw [aeval_eq_sum_range, Finset.sum_range_succ]
  have hlead : Q.1 (p.coeff p.natDegree • f ^ p.natDegree) = Q.1 f ^ p.natDegree := by
    rw [Algebra.smul_def, map_mul, map_pow, hc _ (by simpa using hp), one_mul]
  rw [Valuation.map_add_eq_of_lt_right _ ?_, hlead]
  rw [hlead]
  by_cases h0 : p.natDegree = 0
  · simp [h0]
  refine Valuation.map_sum_lt _ (pow_ne_zero _ (ne_of_gt (lt_trans zero_lt_one hf))) fun i hi => ?_
  have hi' : i < p.natDegree := Finset.mem_range.1 hi
  rw [Algebra.smul_def, map_mul, map_pow]
  by_cases hci : p.coeff i = 0
  · simp only [hci, map_zero, zero_mul]; exact pow_pos (lt_trans zero_lt_one hf) _
  · rw [hc _ hci, one_mul]; exact pow_lt_pow_right₀ hf hi'

theorem trace_congr_of_eq {E E' : IntermediateField K L} (h : E = E') (y : L) :
    (Algebra.trace E L y : L) = (Algebra.trace E' L y : L) := by subst h; rfl

theorem adjunction_of_inverse_eq_adjunction (f : L) : K⟮f⁻¹⟯ = K⟮f⟯ := le_antisymm
  (adjoin_simple_le_iff.2 (inv_mem (mem_adjoin_simple_self K f)))
  (adjoin_simple_le_iff.2 (by simpa using inv_mem (mem_adjoin_simple_self K f⁻¹)))

theorem divisor_degree_bound_valuation_filtration_transcendence {X : Type} {D : X →₀ ℤ} (h : 0 ≤ D) (P : X) : D P ≤ D.degree := by
  classical
  by_cases hP : P ∈ D.support
  · rw [Finsupp.degree]; exact Finset.single_le_sum (fun i _ => h i) hP
  · rw [Finsupp.notMem_support_iff.1 hP]; exact valuation_derivation_degree.V.transcendental_valuation_approximation.derivation_nonneg h

variable [IsAlgClosed K] [transcendence_cone_data K L]

theorem valuation_exp_eq_max {f : L} (hf : f ≠ 0) (Q : place_type_measure_minkowski_constructions K L) : WithZero.exp ((monomial_weight K f)⁻ Q) = max 1 (Q.1 f) :=
  valuation_nonzero_inverse hf Q

theorem integral_dependence_from_valuation_bound {f : L} (hf : f ≠ 0) {x : L} (hx : ∀ Q : place_type_measure_minkowski_constructions K L, Q.1 f ≤ 1 → Q.1 x ≤ 1) :
    ∃ n : ℕ, x ∈ bounded_element_submodule (n • (monomial_weight K f)⁻) := by
  by_cases x0 : x = 0
  · exact ⟨0, x0 ▸ Submodule.zero_mem _⟩
  refine ⟨((monomial_weight K x)⁻).degree.toNat, mem_bounded_iff_valuation_bound.2 fun P => ?_⟩
  have quadratic_form_real_part_nonnegativity : 0 ≤ (monomial_weight K f)⁻ := (valuation_nonzero_inverse hf).nonneg_order_subring
  have hx0 : 0 ≤ (monomial_weight K x)⁻ := (valuation_nonzero_inverse x0).nonneg_order_subring
  rw [Finsupp.smul_apply, nsmul_eq_mul]
  have hP0 : 0 ≤ (monomial_weight K f)⁻ P := quadratic_form_real_part_nonnegativity P
  rcases hP0.lt_or_eq with hP | hP
  · calc P.1 x ≤ max 1 (P.1 x) := le_max_right _ _
      _ = WithZero.exp ((monomial_weight K x)⁻ P) := (valuation_exp_eq_max x0 P).symm
      _ ≤ WithZero.exp (((monomial_weight K x)⁻).degree.toNat * (monomial_weight K f)⁻ P) := by
        refine WithZero.exp_le_exp.2 ((divisor_degree_bound_valuation_filtration_transcendence hx0 P).trans ?_)
        have h1 := valuation_derivation_degree.V.transcendental_valuation_approximation.derivation_nonneg hx0
        have h2 : (1 : ℤ) ≤ (monomial_weight K f)⁻ P := hP
        have h3 := Int.self_le_toNat ((monomial_weight K x)⁻).degree
        have h4 : (((monomial_weight K x)⁻).degree.toNat : ℤ) * 1 ≤ ((monomial_weight K x)⁻).degree.toNat * (monomial_weight K f)⁻ P :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
        linarith
  · rw [← hP, mul_zero]
    refine hx P ?_
    have := valuation_exp_eq_max hf P
    rw [← hP, WithZero.exp_zero] at this
    exact (le_max_right _ _).trans this.ge

theorem transcendental_degree_bound_valuation_filtration_transcendence {f : L} (hf : Transcendental K f)
    (nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat : ∀ x, x ∈ integral_closure_gen_valuation_ring_axioms (⊤ : Subring K) f⁻¹ ↔ ∀ Q : place_type_measure_minkowski_constructions K L, Q.1 f⁻¹ ≤ 1 → Q.1 x ≤ 1)
    (pred_trace : ∀ x ∈ integral_closure_gen_valuation_ring_axioms (⊤ : Subring K) f⁻¹, ∃ q : K[X], trace_represented_by_polynomial f⁻¹ x q)
    {m : ℕ} {x : L} (hx : x ∈ bounded_element_submodule (m • (monomial_weight K f)⁻)) {p : K[X]} (hp : trace_represented_by_polynomial f x p) : p.natDegree ≤ m := by
  by_contra hlt'
  have hlt := not_le.1 hlt'
  have p0 : p ≠ 0 := by rintro rfl; simp at hlt
  have pair_zero_eq_encode_decode_state : f ≠ 0 := fun e => hf (e ▸ isAlgebraic_zero)
  obtain ⟨Q, hQ⟩ := (valuation_derivation_degree.V.transcendental_valuation_approximation.transcendental_extension_transcendental_valuation_approximation_2.mk hf).one_inv_x.exists_place_over_prime 0
  rw [map_zero, sub_zero] at hQ
  have hQf : 1 < Q.1 f := by rwa [map_inv₀, inv_lt_one₀ ((Valuation.pos_iff _).2 pair_zero_eq_encode_decode_state)] at hQ
  set y := (f ^ m)⁻¹ * x with hy
  have hyc : y ∈ integral_closure_gen_valuation_ring_axioms (⊤ : Subring K) f⁻¹ := by
    refine (nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat y).2 fun Q' hQ' => ?_
    have h1 : 1 ≤ Q'.1 f := by
      rw [map_inv₀] at hQ'
      exact (inv_le_one₀ ((Valuation.pos_iff _).2 pair_zero_eq_encode_decode_state)).1 hQ'
    have h2 : Q'.1 x ≤ Q'.1 f ^ m := by
      have := (mem_bounded_iff_valuation_bound.1 hx) Q'
      rwa [Finsupp.smul_apply, WithZero.exp_nsmul, valuation_exp_eq_max pair_zero_eq_encode_decode_state, max_eq_right h1] at this
    rw [hy, map_mul, map_inv₀, map_pow]
    exact inv_mul_le_one_of_le₀ h2 zero_le'
  obtain ⟨q, hq⟩ := pred_trace y hyc
  have e1 : (Algebra.trace K⟮f⟯ L y : L) = (f ^ m)⁻¹ * aeval f p := by
    have : y = ((AdjoinSimple.gen K f) ^ m)⁻¹ • x := by
      rw [hy, Algebra.smul_def]; simp
    rw [this, LinearMap.map_smul, smul_eq_mul, IntermediateField.coe_mul, hp]
    simp
  rw [trace_represented_by_polynomial, trace_congr_of_eq (adjunction_of_inverse_eq_adjunction f), e1] at hq
  have frame_derivative_formula := congrArg Q.1 hq
  rw [map_mul, map_inv₀, map_pow, valuation_aeval_degree_valuation_filtration_transcendence Q hQf p0] at frame_derivative_formula
  have hle : Q.1 (aeval f⁻¹ q) ≤ 1 := valuation_derivation_degree.V.transcendental_valuation_approximation.valuation_aeval_le_one_transcendental_valuation_approximation_2 Q hQ.le q
  rw [← frame_derivative_formula] at hle
  have : Q.1 f ^ m < Q.1 f ^ p.natDegree := pow_lt_pow_right₀ hQf hlt
  rw [inv_mul_le_one₀ (pow_pos (lt_trans zero_lt_one hQf) _)] at hle
  exact absurd this (not_lt.2 hle)

end bounded_height_framework.filter_structure_shift_lift_convexity.valuation_filtration_transcendence
