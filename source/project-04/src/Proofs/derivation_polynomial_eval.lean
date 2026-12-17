import Mathlib
import Proofs.matrix_derivation_solution

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace elliptic_torsion_conjecture.M.derivation_aeval_transfer

open MvPolynomial

noncomputable section

section NullstellensatzCertificate

variable {cyclotomic_field_class : Type*} [Field cyclotomic_field_class] [CharZero cyclotomic_field_class] {R : Type*} [CommRing R] [IsDomain R] [CharZero R]

omit [IsDomain R] [CharZero R] in
theorem derivation_chain_rule_eval2 (φ : R →+* cyclotomic_field_class) (η : Fin 10 → cyclotomic_field_class) (δ : Derivation ℚ cyclotomic_field_class cyclotomic_field_class)
    (hφ : ∀ r, δ (φ r) = 0) (G : MvPolynomial (Fin 10) R) :
    δ (eval₂ φ η G) = ∑ m, eval₂ φ η (pderiv m G) * δ (η m) := by
  induction G using MvPolynomial.induction_on with
  | C a => simp [hφ]
  | add p q hp hq => simp [hp, hq, Finset.sum_add_distrib, add_mul]
  | mul_X p k hp =>
    rw [Finset.sum_congr rfl (fun m _ => by rw [pderiv_mul, eval₂_add, eval₂_mul, eval₂_mul, eval₂_X, add_mul])]
    rw [Finset.sum_add_distrib]
    have h2 : ∑ m, eval₂ φ η p * eval₂ φ η (pderiv m (X k)) * δ (η m) = eval₂ φ η p * δ (η k) := by
      rw [Finset.sum_eq_single k (fun b _ hb => by rw [pderiv_X_of_ne hb.symm]; simp) (by simp)]
      simp
    rw [h2]
    rw [eval₂_mul, eval₂_X, Derivation.leibniz, hp, smul_eq_mul, smul_eq_mul, Finset.mul_sum]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl (fun m _ => by ring)

omit [IsDomain R] [CharZero R] in
theorem partial_deriv_of_unsupported_var_is_zero (S : Finset (Fin 10)) (G : MvPolynomial (Fin 10) R)
    (hS : ∀ α, G.coeff α ≠ 0 → ∀ m ∉ S, α m = 0) (m : Fin 10) (hm : m ∉ S) : pderiv m G = 0 := by
  ext α
  rw [coeff_pderiv, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  by_cases h : G.coeff (α + Finsupp.single m 1) = 0
  · rw [h, zero_mul]
  · have := hS _ h m hm
    simp at this

theorem nonzero_eval_implies_nonzero_coeff (φ : R →+* cyclotomic_field_class) (η : Fin 10 → cyclotomic_field_class) (S : Finset (Fin 10)) (δ : Fin 10 → Derivation ℚ cyclotomic_field_class cyclotomic_field_class)
    (hφ : ∀ j ∈ S, ∀ r, δ j (φ r) = 0)
    (hη : ∀ j ∈ S, ∀ m ∈ S, δ j (η m) = if m = j then 1 else 0) :
    ∀ (n : ℕ) (G : MvPolynomial (Fin 10) R), G.totalDegree < n → G ≠ 0 →
      (∀ α, G.coeff α ≠ 0 → ∀ m ∉ S, α m = 0) → eval₂ φ η G = 0 →
        ∃ α, G.coeff α ≠ 0 ∧ φ (G.coeff α) = 0 := by
  intro n
  induction n with
  | zero => intro G h; omega
  | succ n ih =>
    intro G total_coeff_degree hG hS aeval_height_bound_height_valuation_bounds
    by_cases hj : ∃ j ∈ S, pderiv j G ≠ 0
    · obtain ⟨j, h_mem_filter_10, hj0⟩ := hj
      have hsupp : ∀ α, (pderiv j G).coeff α ≠ 0 → G.coeff (α + Finsupp.single j 1) ≠ 0 := by
        intro α h h'
        rw [coeff_pderiv, h', zero_mul] at h
        exact h rfl
      have h_deriv_degree_le : (pderiv j G).totalDegree < n := by
        obtain ⟨α0, hα0⟩ : ∃ α, (pderiv j G).coeff α ≠ 0 := by
          by_contra hc
          push Not at hc
          exact hj0 (MvPolynomial.ext _ _ (fun α => by rw [hc α, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]))
        have key : ∀ α, (pderiv j G).coeff α ≠ 0 → (α.sum fun _ e => e) < n := by
          intro α hα
          have h1 := le_totalDegree (mem_support_iff.mpr (hsupp α hα))
          rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl] at h1
          omega
        have hn : 0 < n := lt_of_le_of_lt (Nat.zero_le _) (key α0 hα0)
        unfold totalDegree
        rw [Finset.sup_lt_iff (by simpa using hn)]
        intro α hα
        exact key α (mem_support_iff.mp hα)
      have hS' : ∀ α, (pderiv j G).coeff α ≠ 0 → ∀ m ∉ S, α m = 0 := by
        intro α hα m hm
        have := hS _ (hsupp α hα) m hm
        simp only [Finsupp.add_apply] at this
        omega
      have eval_diophantine_fn : eval₂ φ η (pderiv j G) = 0 := by
        have h1 := derivation_chain_rule_eval2 φ η (δ j) (hφ j h_mem_filter_10) G
        rw [aeval_height_bound_height_valuation_bounds, Derivation.map_zero, Finset.sum_eq_single j] at h1
        · rw [hη j h_mem_filter_10 j h_mem_filter_10, if_pos rfl, mul_one] at h1
          exact h1.symm
        · intro b _ hb
          by_cases h_lin_indep_3 : b ∈ S
          · rw [hη j h_mem_filter_10 b h_lin_indep_3, if_neg hb, mul_zero]
          · rw [partial_deriv_of_unsupported_var_is_zero S G hS b h_lin_indep_3, eval₂_zero, zero_mul]
        · simp
      obtain ⟨α, hα, h_alpha_exists⟩ := ih _ h_deriv_degree_le hj0 hS' eval_diophantine_fn
      refine ⟨α + Finsupp.single j 1, hsupp α hα, ?_⟩
      rw [coeff_pderiv, map_mul] at h_alpha_exists
      rcases mul_eq_zero.mp h_alpha_exists with h | h
      · exact h
      · exfalso
        rw [map_add, map_natCast, map_one] at h
        exact (Nat.cast_add_one_ne_zero (α j)) h
    · push Not at hj
      have house_zero_eq_zero_house_function_and_theta_polynomials : ∀ α, G.coeff α ≠ 0 → α = 0 := by
        intro α hα
        ext m
        by_cases hm : m ∈ S
        · by_contra kernel_nonzero
          simp only [Finsupp.coe_zero, Pi.zero_apply] at kernel_nonzero
          have h1 : (pderiv m G).coeff (α - Finsupp.single m 1) ≠ 0 := by
            rw [coeff_pderiv]
            have hle : Finsupp.single m 1 ≤ α :=
              Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr kernel_nonzero)
            rw [tsub_add_cancel_of_le hle]
            refine mul_ne_zero hα ?_
            have hm1 : (α - Finsupp.single m 1 : Fin 10 →₀ ℕ) m + 1 = α m := by
              rw [Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
            rw [show (((α - Finsupp.single m 1 : Fin 10 →₀ ℕ) m : ℕ) : R) + 1 =
                (((α - Finsupp.single m 1 : Fin 10 →₀ ℕ) m + 1 : ℕ) : R) by push_cast; ring, hm1]
            exact_mod_cast kernel_nonzero
          rw [hj m hm, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at h1
          exact h1 rfl
        · simpa using hS α hα m hm
      have h0 : G.coeff 0 ≠ 0 := by
        by_contra hc
        apply hG
        ext α
        by_cases hα : G.coeff α = 0
        · rw [hα, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
        · rw [house_zero_eq_zero_house_function_and_theta_polynomials α hα] at hα; exact absurd hc hα
      refine ⟨0, h0, ?_⟩
      rw [eval₂_eq, Finset.sum_eq_single 0] at aeval_height_bound_height_valuation_bounds
      · simpa using aeval_height_bound_height_valuation_bounds
      · intro b hb corollary_Q
        exact absurd (house_zero_eq_zero_house_function_and_theta_polynomials b (mem_support_iff.mp hb)) corollary_Q
      · intro h; exact absurd (mem_support_iff.mpr h0) h

end NullstellensatzCertificate

end

end elliptic_torsion_conjecture.M.derivation_aeval_transfer

namespace elliptic_torsion_conjecture.M.derivation_aeval_transfer

open MvPolynomial

noncomputable section

section Chain

variable {cyclotomic_field_class : Type*} [Field cyclotomic_field_class] [CharZero cyclotomic_field_class]

theorem derivation_commutes_with_algebra_map_D (d : Derivation ℚ cyclotomic_field_class cyclotomic_field_class) (coordinate_map_span_integrality_transcendence : Fin 5 → cyclotomic_field_class)
    (hd : ∀ k, d (coordinate_map_span_integrality_transcendence k) = d (coordinate_map_span_integrality_transcendence 0) * aeval coordinate_map_span_integrality_transcendence (D ℚ (X k))) (B : mv_poly_fin5 ℚ) :
    d (aeval coordinate_map_span_integrality_transcendence B) = d (coordinate_map_span_integrality_transcendence 0) * aeval coordinate_map_span_integrality_transcendence (D ℚ B) := by
  induction B using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C, Derivation.map_algebraMap, ← MvPolynomial.algebraMap_eq, Derivation.map_algebraMap,
      map_zero, mul_zero]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, map_add, mul_add]
  | mul_X p k hp =>
    rw [map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, smul_eq_mul, hp, hd k, Derivation.leibniz,
      smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, aeval_X]
    ring

theorem aeval_D_X0_eq_one (coordinate_map_span_integrality_transcendence : Fin 5 → cyclotomic_field_class) : aeval coordinate_map_span_integrality_transcendence (D ℚ (X 0)) = 1 := by
  simp [D, e, d_dx2, discriminant_coeff, x0_2, x1_2, x2, x3, x4, pderiv_X]

theorem aeval_D_X1_formula (coordinate_map_span_integrality_transcendence : Fin 5 → cyclotomic_field_class) : aeval coordinate_map_span_integrality_transcendence (D ℚ (X 1)) = -(2 * coordinate_map_span_integrality_transcendence 1 ^ 2 * (2 * coordinate_map_span_integrality_transcendence 0 - 1)) := by
  simp [D, e, d_dx2, discriminant_coeff, x0_2, x1_2, x2, x3, x4, pderiv_X]

theorem aeval_D_X_rational_integer_agree (coordinate_map_span_integrality_transcendence : Fin 5 → cyclotomic_field_class) (k : Fin 5) : aeval coordinate_map_span_integrality_transcendence (D ℚ (X k)) = aeval coordinate_map_span_integrality_transcendence (D ℤ (X k)) := by
  fin_cases k <;> simp [D, e, d_dx2, discriminant_coeff, x0_2, x1_2, x2, x3, x4, pderiv_X]

theorem derivation_x1_under_relation (d : Derivation ℚ cyclotomic_field_class cyclotomic_field_class) (coordinate_map_span_integrality_transcendence : Fin 5 → cyclotomic_field_class) (h : aeval coordinate_map_span_integrality_transcendence (poly_f ℤ) = 0) :
    d (coordinate_map_span_integrality_transcendence 1) = d (coordinate_map_span_integrality_transcendence 0) * (-(2 * coordinate_map_span_integrality_transcendence 1 ^ 2 * (2 * coordinate_map_span_integrality_transcendence 0 - 1))) := by
  have h1 : 2 * coordinate_map_span_integrality_transcendence 0 * (coordinate_map_span_integrality_transcendence 0 - 1) * coordinate_map_span_integrality_transcendence 1 - 1 = 0 := by simpa [poly_f, x0_2, x1_2] using h
  have d2 : d (2 : cyclotomic_field_class) = 0 := by
    have := d.map_natCast 2
    simpa using this
  have h2 := congrArg d h1
  simp only [map_sub, Derivation.leibniz, smul_eq_mul, Derivation.map_one_eq_zero, map_zero, d2] at h2
  linear_combination coordinate_map_span_integrality_transcendence 1 * h2 - d (coordinate_map_span_integrality_transcendence 1) * h1

theorem derivation_all_vars_under_relation (d : Derivation ℚ cyclotomic_field_class cyclotomic_field_class) (coordinate_map_span_integrality_transcendence : Fin 5 → cyclotomic_field_class) (hr : aeval coordinate_map_span_integrality_transcendence (poly_f ℤ) = 0)
    (hn : derivation_evaluation_identity_matrix_derivation_solution d coordinate_map_span_integrality_transcendence 0) : ∀ k, d (coordinate_map_span_integrality_transcendence k) = d (coordinate_map_span_integrality_transcendence 0) * aeval coordinate_map_span_integrality_transcendence (D ℚ (X k)) := by
  intro k
  fin_cases k
  · simp [aeval_D_X0_eq_one]
  · simp only [Fin.mk_one, Fin.isValue]
    rw [derivation_x1_under_relation d coordinate_map_span_integrality_transcendence hr, aeval_D_X1_formula]
  · have := hn 0
    rw [aeval_D_X_rational_integer_agree]
    simpa [variable_index_map_matrix_derivation_solution] using this
  · have := hn 1
    rw [aeval_D_X_rational_integer_agree]
    simpa [variable_index_map_matrix_derivation_solution] using this
  · have := hn 2
    rw [aeval_D_X_rational_integer_agree]
    simpa [variable_index_map_matrix_derivation_solution] using this

theorem iterated_derivative_vanishing_derivation_aeval_transfer (d : Derivation ℚ cyclotomic_field_class cyclotomic_field_class) (coordinate_map_span_integrality_transcendence : Fin 5 → cyclotomic_field_class)
    (hd : ∀ k, d (coordinate_map_span_integrality_transcendence k) = d (coordinate_map_span_integrality_transcendence 0) * aeval coordinate_map_span_integrality_transcendence (D ℚ (X k))) (moller_character_formula : d (coordinate_map_span_integrality_transcendence 0) ≠ 0) (B : mv_poly_fin5 ℚ)
    (hB : aeval coordinate_map_span_integrality_transcendence B = 0) : ∀ j, aeval coordinate_map_span_integrality_transcendence ((D ℚ)^[j] B) = 0 := by
  intro j
  induction j with
  | zero => simpa using hB
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    have := derivation_commutes_with_algebra_map_D d coordinate_map_span_integrality_transcendence hd ((D ℚ)^[j] B)
    rw [ih, map_zero] at this
    exact (mul_eq_zero.mp this.symm).resolve_left moller_character_formula

theorem derivation_annihilates_polynomial (d : Derivation ℚ cyclotomic_field_class cyclotomic_field_class) (u : Fin 2 → cyclotomic_field_class) (hu : ∀ b, d (u b) = 0)
    (r : MvPolynomial (Fin 2) ℚ) : d (aeval u r) = 0 := by
  induction r using MvPolynomial.induction_on with
  | C a => rw [aeval_C, Derivation.map_algebraMap]
  | add p q hp hq => rw [map_add, map_add, hp, hq, add_zero]
  | mul_X p k hp =>
    rw [map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, smul_eq_mul, hp, hu k, mul_zero, mul_zero,
      add_zero]

theorem transfer {F : Type*} [Field F] [CharZero F] (y q : Fin 5 → F) (ξ : Fin 10 → F)
    (lam : Fin 10 → MvPolynomial (Fin 10) ℤ) (η : Fin 10 → cyclotomic_field_class)
    (hx : ∀ i, aeval ξ (lam i) = elliptic_torsion_conjecture.E.append_five y q i)
    (hG : ∀ G : MvPolynomial (Fin 10) ℚ, aeval η G = 0 → aeval ξ G = 0) (B : mv_poly_fin5 ℚ)
    (hB : aeval (elliptic_torsion_conjecture.E.evaluate_lam_first_half lam η) B = 0) : aeval y B = 0 := by
  set L : Fin 5 → MvPolynomial (Fin 10) ℚ := fun k => map (algebraMap ℤ ℚ) (lam (Fin.castAdd 5 k))
  have e1 : aeval (elliptic_torsion_conjecture.E.evaluate_lam_first_half lam η) B = aeval η (bind₁ L B) := by
    rw [aeval_bind₁]
    have : (fun k => aeval η (L k)) = elliptic_torsion_conjecture.E.evaluate_lam_first_half lam η := by
      funext k
      simp only [L, elliptic_torsion_conjecture.E.evaluate_lam_first_half, aeval_map_algebraMap]
    rw [this]
  have e2 : aeval y B = aeval ξ (bind₁ L B) := by
    rw [aeval_bind₁]
    have : (fun k => aeval ξ (L k)) = y := by
      funext k
      simp only [L, aeval_map_algebraMap, hx, elliptic_torsion_conjecture.E.append_five, Fin.append_left]
    rw [this]
  rw [e2]
  exact hG _ (e1 ▸ hB)

end Chain

end

end elliptic_torsion_conjecture.M.derivation_aeval_transfer

namespace elliptic_torsion_conjecture.M.derivation_aeval_transfer

open MvPolynomial elliptic_torsion_conjecture.E elliptic_torsion_conjecture.G

noncomputable section

section Rel

theorem pred_preserved_under_int_to_rat_map {j : Fin 10} {p : MvPolynomial (Fin 10) ℤ} (h : is_leading_term_filtered_submodule_leading_term_transcendence j p) :
    is_leading_term_filtered_submodule_leading_term_transcendence j (map (algebraMap ℤ ℚ) p) := by
  have hinj : Function.Injective (algebraMap ℤ ℚ) := (algebraMap ℤ ℚ).injective_int
  have hsupp : (map (algebraMap ℤ ℚ) p).support = p.support := support_map_of_injective p hinj
  have total_coeff_degree : (map (algebraMap ℤ ℚ) p).totalDegree = p.totalDegree := by
    unfold totalDegree; rw [hsupp]
  obtain ⟨⟨fatou_component, hc⟩, hpos⟩ := h
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [vars_map_of_injective _ hinj]; exact fatou_component
  · rw [total_coeff_degree, coeff_map]
    intro h0
    apply hc
    exact hinj (by rw [h0, map_zero])
  · rw [total_coeff_degree]; exact hpos

theorem totalDegree_map_le (p : MvPolynomial (Fin 10) ℤ) :
    (map (algebraMap ℤ ℚ) p).totalDegree ≤ p.totalDegree := by
  unfold totalDegree
  rw [support_map_of_injective p (algebraMap ℤ ℚ).injective_int]

def tail_exponent_finsupp (z' ceil_t_pow : ℕ) (hz : z' ≤ 9) (ι : Fin 2 ⊕ Fin z' → Fin (ceil_t_pow + 1)) : Fin 10 →₀ ℕ :=
  ∑ k : Fin z', Finsupp.single (⟨k.val, by omega⟩ : Fin 10) (ι (Sum.inr k)).val

def head_exponent_finsupp {z' ceil_t_pow : ℕ} (ι : Fin 2 ⊕ Fin z' → Fin (ceil_t_pow + 1)) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 (ι (Sum.inl 0)).val + Finsupp.single 1 (ι (Sum.inl 1)).val

theorem tail_exponent_at_index (z' ceil_t_pow : ℕ) (hz : z' ≤ 9) (ι : Fin 2 ⊕ Fin z' → Fin (ceil_t_pow + 1)) (k : Fin z') :
    tail_exponent_finsupp z' ceil_t_pow hz ι ⟨k.val, by omega⟩ = (ι (Sum.inr k)).val := by
  unfold tail_exponent_finsupp
  rw [Finsupp.finsetSum_apply, Finset.sum_eq_single k]
  · simp
  · intro b _ hb
    rw [Finsupp.single_apply, if_neg]
    intro h
    apply hb
    exact Fin.ext (by simpa using congrArg Fin.val h)
  · simp

theorem tail_exponent_beyond_range (z' ceil_t_pow : ℕ) (hz : z' ≤ 9) (ι : Fin 2 ⊕ Fin z' → Fin (ceil_t_pow + 1)) (m : Fin 10)
    (hm : z' ≤ m.val) : tail_exponent_finsupp z' ceil_t_pow hz ι m = 0 := by
  unfold tail_exponent_finsupp
  rw [Finsupp.finsetSum_apply]
  refine Finset.sum_eq_zero (fun k _ => ?_)
  rw [Finsupp.single_apply, if_neg]
  intro h
  have := congrArg Fin.val h
  simp at this
  omega

theorem tail_exponent_sum_bound (z' ceil_t_pow : ℕ) (hz : z' ≤ 9) (ι : Fin 2 ⊕ Fin z' → Fin (ceil_t_pow + 1)) :
    ((tail_exponent_finsupp z' ceil_t_pow hz ι).sum fun _ e => e) ≤ z' * ceil_t_pow := by
  unfold tail_exponent_finsupp
  rw [← Finsupp.sum_finsetSum_index (fun _ => rfl) (fun _ _ _ => rfl)]
  simp only [Finsupp.sum_single_index]
  calc ∑ k : Fin z', (ι (Sum.inr k)).val ≤ ∑ _k : Fin z', ceil_t_pow :=
        Finset.sum_le_sum (fun k _ => Nat.lt_succ_iff.mp (ι (Sum.inr k)).isLt)
    _ = z' * ceil_t_pow := by simp

theorem exponent_injective {z' ceil_t_pow : ℕ} (hz : z' ≤ 9) (ι ι' : Fin 2 ⊕ Fin z' → Fin (ceil_t_pow + 1))
    (h1 : tail_exponent_finsupp z' ceil_t_pow hz ι = tail_exponent_finsupp z' ceil_t_pow hz ι') (h2 : head_exponent_finsupp ι = head_exponent_finsupp ι') : ι = ι' := by
  funext c
  rcases c with b | k
  · have := congrArg (fun f : Fin 2 →₀ ℕ => f b) h2
    fin_cases b <;> simp [head_exponent_finsupp] at this <;> exact Fin.ext this
  · have := congrArg (fun f : Fin 10 →₀ ℕ => f ⟨k.val, by omega⟩) h1
    simp only [tail_exponent_at_index] at this
    exact Fin.ext this

theorem degree_growth_inequality (z' δ P : ℕ) (hz : z' ≤ 9) (hδ : 1 ≤ δ) (hP : P ≤ δ ^ 10) :
    1 * P * ((z' + 2) * height_bound_definition δ + 0 * 1 + 1) ^ (z' + 1) < (height_bound_definition δ + 1) ^ (2 + z') := by
  set ceil_t_pow := height_bound_definition δ with degree_le_x
  have hk : ceil_t_pow = 11 ^ 10 * δ ^ 10 := by rw [degree_le_x]; unfold height_bound_definition sq_2; rfl
  have h1 : (z' + 2) * ceil_t_pow + 0 * 1 + 1 ≤ (z' + 2) * (ceil_t_pow + 1) := by nlinarith
  have h2 : (z' + 2) ^ (z' + 1) ≤ 11 ^ 10 :=
    le_trans (Nat.pow_le_pow_left (by omega) _) (Nat.pow_le_pow_right (by norm_num) (by omega))
  calc 1 * P * ((z' + 2) * ceil_t_pow + 0 * 1 + 1) ^ (z' + 1)
      ≤ δ ^ 10 * ((z' + 2) * (ceil_t_pow + 1)) ^ (z' + 1) := by
        rw [one_mul]; exact Nat.mul_le_mul hP (Nat.pow_le_pow_left h1 _)
    _ = δ ^ 10 * (z' + 2) ^ (z' + 1) * (ceil_t_pow + 1) ^ (z' + 1) := by rw [mul_pow, mul_assoc]
    _ ≤ δ ^ 10 * 11 ^ 10 * (ceil_t_pow + 1) ^ (z' + 1) := by gcongr
    _ = ceil_t_pow * (ceil_t_pow + 1) ^ (z' + 1) := by rw [hk]; ring
    _ < (ceil_t_pow + 1) * (ceil_t_pow + 1) ^ (z' + 1) := by
        apply Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (by positivity)
    _ = (ceil_t_pow + 1) ^ (2 + z') := by ring

variable {cyclotomic_field_class : Type*} [Field cyclotomic_field_class] [CharZero cyclotomic_field_class]

theorem auxiliary_polynomial_existence_derivation_aeval_transfer (weight_decomp_proximity : rational_linear_dependence_field_extension_existence_3) (z' δ : ℕ) (hz : z' ≤ 9) (delta_lower_bound : 1024 ≤ δ)
    (m : Fin 10 → MvPolynomial (Fin 10) ℤ) (distance_triangle_ineq : derivation_on_polynomial_ring (z' + 1) δ m)
    (lam : Fin 10 → MvPolynomial (Fin 10) ℤ) (is_homogeneous_4 : ∀ i, (lam i).IsHomogeneous 1)
    (η : Fin 10 → cyclotomic_field_class) (hm0 : ∀ j : Fin 10, z' + 1 ≤ j.val → aeval η (m j) = 0) (i : Fin 5) :
    ∃ G : MvPolynomial (Fin 10) (MvPolynomial (Fin 2) ℚ), G ≠ 0 ∧
      (∀ α, G.coeff α ≠ 0 → ∀ m' : Fin 10, z' ≤ m'.val → α m' = 0) ∧
      (∀ α, (G.coeff α).totalDegree ≤ 2 * height_bound_definition δ) ∧
      eval₂ (aeval (![evaluate_lam_first_half lam η 0, evaluate_lam_first_half lam η i] : Fin 2 → cyclotomic_field_class)).toRingHom η G = 0 := by
  set ceil_t_pow := height_bound_definition δ
  set I := Fin 2 ⊕ Fin z' → Fin (ceil_t_pow + 1)
  set h_zero_smul : MvPolynomial (Fin 10) ℚ := map (algebraMap ℤ ℚ) (lam (Fin.castAdd 5 0))
  set substitution_bezout_degree : MvPolynomial (Fin 10) ℚ := map (algebraMap ℤ ℚ) (lam (Fin.castAdd 5 i))
  let Ψ : I → MvPolynomial (Fin 10) ℚ := fun ι =>
    h_zero_smul ^ (ι (Sum.inl 0)).val * substitution_bezout_degree ^ (ι (Sum.inl 1)).val * monomial (tail_exponent_finsupp z' ceil_t_pow hz ι) 1
  let Rel : Fin 10 → Polynomial (MvPolynomial (Fin 10) ℚ) := fun j =>
    Polynomial.C (map (algebraMap ℤ ℚ) (m j))
  have hL : ∀ i', (map (algebraMap ℤ ℚ) (lam i')).totalDegree ≤ 1 := fun i' =>
    le_trans (totalDegree_map_le _) (is_homogeneous_4 i').totalDegree_le
  have total_degree_bound_6 : ∀ ι, (Ψ ι).totalDegree ≤ (z' + 2) * ceil_t_pow := by
    intro ι
    have a1 := Nat.lt_succ_iff.mp (ι (Sum.inl 0)).isLt
    have a2 := Nat.lt_succ_iff.mp (ι (Sum.inl 1)).isLt
    have a3 := tail_exponent_sum_bound z' ceil_t_pow hz ι
    calc (Ψ ι).totalDegree
        ≤ (h_zero_smul ^ (ι (Sum.inl 0)).val).totalDegree + (substitution_bezout_degree ^ (ι (Sum.inl 1)).val).totalDegree +
            (monomial (tail_exponent_finsupp z' ceil_t_pow hz ι) (1 : ℚ)).totalDegree :=
          le_trans (totalDegree_mul _ _) (Nat.add_le_add_right (totalDegree_mul _ _) _)
      _ ≤ (ι (Sum.inl 0)).val * 1 + (ι (Sum.inl 1)).val * 1 + ((tail_exponent_finsupp z' ceil_t_pow hz ι).sum fun _ e => e) := by
          gcongr
          · exact le_trans (totalDegree_pow _ _) (Nat.mul_le_mul_left _ (hL _))
          · exact le_trans (totalDegree_pow _ _) (Nat.mul_le_mul_left _ (hL _))
          · exact totalDegree_monomial_le _ _
      _ ≤ (z' + 2) * ceil_t_pow := by nlinarith
  have hP : (∏ j ∈ fin_ge_suffix (n := 10) (z' + 1), ((Rel j).coeff 0).totalDegree) ≤ δ ^ 10 := by
    calc (∏ j ∈ fin_ge_suffix (n := 10) (z' + 1), ((Rel j).coeff 0).totalDegree)
        ≤ δ ^ (fin_ge_suffix (n := 10) (z' + 1)).card := by
          apply Finset.prod_le_pow_card
          intro j hj
          have hj' : z' + 1 ≤ j.val := by simpa [fin_ge_suffix] using hj
          simp only [Rel, Polynomial.coeff_C_zero]
          exact le_trans (totalDegree_map_le _) (distance_triangle_ineq j hj').2.1
      _ ≤ δ ^ 10 := by
          apply Nat.pow_le_pow_right (by omega)
          exact le_trans (Finset.card_le_univ _) (by simp)
  have hcard : Fintype.card I = (ceil_t_pow + 1) ^ (2 + z') := by
    simp [I, Fintype.card_sum]
  obtain ⟨v, fatou_component, A, -, hA⟩ := weight_decomp_proximity 10 (z' + 1) 1 0 ((z' + 2) * ceil_t_pow) Rel I Ψ
    (fun j hj => by simpa [Rel] using pred_preserved_under_int_to_rat_map (distance_triangle_ineq j hj).1)
    (fun j _ i' hi' => by
      simp only [Rel, Polynomial.coeff_C, if_neg (show i' ≠ 0 by omega), totalDegree_zero]
      exact Nat.zero_le _)
    total_degree_bound_6
    (by rw [hcard]; exact degree_growth_inequality z' δ _ hz (by omega) hP)
  have h_poly_coeff_nonneg := hA 0 Nat.one_pos
  simp only [Polynomial.coeff_sub, Polynomial.coeff_C_zero, Polynomial.finsetSum_coeff, Rel,
    Polynomial.coeff_mul_C, sub_eq_zero] at h_poly_coeff_nonneg
  have house_zero_eq_zero_house_function_and_theta_polynomials : aeval η (∑ ι, v ι • Ψ ι) = 0 := by
    rw [h_poly_coeff_nonneg, map_sum]
    refine Finset.sum_eq_zero (fun j hj => ?_)
    have hj' : z' + 1 ≤ j.val := by simpa [fin_ge_suffix] using hj
    rw [map_mul, aeval_map_algebraMap, hm0 j hj', mul_zero]
  let mv_poly_def : MvPolynomial (Fin 10) (MvPolynomial (Fin 2) ℚ) :=
    ∑ ι, monomial (tail_exponent_finsupp z' ceil_t_pow hz ι) (monomial (head_exponent_finsupp ι) (v ι))
  have hcoeff : ∀ α, mv_poly_def.coeff α =
      ∑ ι, if tail_exponent_finsupp z' ceil_t_pow hz ι = α then monomial (head_exponent_finsupp ι) (v ι) else 0 := by
    intro α
    simp only [mv_poly_def, coeff_sum, coeff_monomial]
  refine ⟨mv_poly_def, ?_, ?_, ?_, ?_⟩
  · obtain ⟨h_coeff_8, dual_alg_hom⟩ := Function.ne_iff.mp fatou_component
    intro hG
    have h := congrArg (fun G => (G.coeff (tail_exponent_finsupp z' ceil_t_pow hz h_coeff_8)).coeff (head_exponent_finsupp h_coeff_8)) hG
    simp only [AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at h
    rw [hcoeff, coeff_sum, Finset.sum_eq_single h_coeff_8] at h
    · simp at h; exact dual_alg_hom h
    · intro b _ hb
      by_cases h1 : tail_exponent_finsupp z' ceil_t_pow hz b = tail_exponent_finsupp z' ceil_t_pow hz h_coeff_8
      · rw [if_pos h1, coeff_monomial, if_neg]
        exact fun h2 => hb (exponent_injective hz b h_coeff_8 h1 h2)
      · rw [if_neg h1, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    · simp
  · intro α hα m' hm'
    rw [hcoeff] at hα
    obtain ⟨ι, -, hι⟩ := Finset.exists_ne_zero_of_sum_ne_zero hα
    by_cases h1 : tail_exponent_finsupp z' ceil_t_pow hz ι = α
    · rw [← h1]; exact tail_exponent_beyond_range z' ceil_t_pow hz ι m' hm'
    · rw [if_neg h1] at hι; exact absurd rfl hι
  · intro α
    rw [hcoeff]
    unfold totalDegree
    apply Finset.sup_le
    intro s hs
    obtain ⟨ι, -, hι⟩ := Finset.mem_biUnion.mp (support_sum hs)
    by_cases h1 : tail_exponent_finsupp z' ceil_t_pow hz ι = α
    · rw [if_pos h1] at hι
      have := support_monomial_subset hι
      rw [Finset.mem_singleton] at this
      subst this
      have a1 := Nat.lt_succ_iff.mp (ι (Sum.inl 0)).isLt
      have a2 := Nat.lt_succ_iff.mp (ι (Sum.inl 1)).isLt
      simp only [head_exponent_finsupp]
      rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl,
        Finsupp.sum_single_index rfl]
      omega
    · rw [if_neg h1] at hι; simp at hι
  · rw [← coe_eval₂Hom, map_sum]
    rw [map_sum] at house_zero_eq_zero_house_function_and_theta_polynomials
    rw [← house_zero_eq_zero_house_function_and_theta_polynomials]
    refine Finset.sum_congr rfl (fun ι _ => ?_)
    rw [coe_eval₂Hom, eval₂_monomial]
    change aeval (![evaluate_lam_first_half lam η 0, evaluate_lam_first_half lam η i] : Fin 2 → cyclotomic_field_class) (monomial (head_exponent_finsupp ι) (v ι)) * _ = _
    rw [aeval_monomial]
    simp only [head_exponent_finsupp]
    rw [Finsupp.prod_add_index' (fun _ => by simp) (fun _ _ _ => pow_add _ _ _),
      Finsupp.prod_single_index (by simp), Finsupp.prod_single_index (by simp)]
    simp only [Ψ, h_zero_smul, substitution_bezout_degree, map_mul, map_pow, aeval_map_algebraMap, aeval_monomial, map_one,
      one_mul, Matrix.cons_val_zero, Matrix.cons_val_one, evaluate_lam_first_half, Algebra.smul_def, AlgHom.commutes]
    ring

end Rel

end

end elliptic_torsion_conjecture.M.derivation_aeval_transfer

namespace elliptic_torsion_conjecture.M.derivation_aeval_transfer

theorem auxiliary_function_bound_by_delta_pow_15 (δ : ℕ) (hδ : 1024 ≤ δ) : 2 * elliptic_torsion_conjecture.E.height_bound_definition δ ≤ δ ^ 14 := by
  unfold elliptic_torsion_conjecture.E.height_bound_definition elliptic_torsion_conjecture.E.sq_2
  have h4 : 1024 ^ 4 ≤ δ ^ 4 := Nat.pow_le_pow_left hδ 4
  calc 2 * (11 ^ 10 * δ ^ 10) = (2 * 11 ^ 10) * δ ^ 10 := by ring
    _ ≤ δ ^ 4 * δ ^ 10 := Nat.mul_le_mul_right _ (by norm_num at h4 ⊢; omega)
    _ = δ ^ 14 := by ring

end elliptic_torsion_conjecture.M.derivation_aeval_transfer

namespace elliptic_torsion_conjecture.M

open MvPolynomial elliptic_torsion_conjecture.E elliptic_torsion_conjecture.G

theorem main_result_matrix_derivation_solution (weight_decomp_proximity : elliptic_torsion_conjecture.E.rational_linear_dependence_field_extension_existence_3) : elliptic_torsion_conjecture.M.valuation_integral_closure_convergence := by
  intro F _ _ y q hy hq ht z δ ξ lam mu m hδ hz hst cyclotomic_field_class _ _ η d hgen hr0 h_matrix_identity_2 w hw diagonal_neg_x hN
  obtain ⟨h_z_le_10, h_linear_map_3, hx, distance_triangle_ineq, -⟩ := hst
  obtain ⟨z', rfl⟩ : ∃ z', z = z' + 1 := ⟨z - 1, by omega⟩
  set coordinate_map_span_integrality_transcendence := evaluate_lam_first_half lam η with h_eval_pair
  have hd : ∀ j : Fin 10, j.val < z' + 1 → ∀ k, d j (coordinate_map_span_integrality_transcendence k) = d j (coordinate_map_span_integrality_transcendence 0) * aeval coordinate_map_span_integrality_transcendence (D ℚ (X k)) :=
    fun j hj => derivation_aeval_transfer.derivation_all_vars_under_relation (d j) coordinate_map_span_integrality_transcendence hr0 (hN j hj)
  have hwz : w.val < z' + 1 := by omega
  intro i hi
  obtain ⟨mv_poly_def, h_min_spec, hS, poly_existence, aeval_height_bound_height_valuation_bounds⟩ := derivation_aeval_transfer.auxiliary_polynomial_existence_derivation_aeval_transfer weight_decomp_proximity z' δ (by omega) hδ m distance_triangle_ineq lam
    (fun i => (h_linear_map_3.1 i).1) η hgen.2.2.2.1 i
  let S : Finset (Fin 10) := Finset.univ.filter (fun k => k.val < z')
  let δ' : Fin 10 → Derivation ℚ cyclotomic_field_class cyclotomic_field_class := fun j => d j - (d j (coordinate_map_span_integrality_transcendence 0) / d w (coordinate_map_span_integrality_transcendence 0)) • d w
  have h_delta_vanishes : ∀ j : Fin 10, j.val < z' + 1 → ∀ k, δ' j (coordinate_map_span_integrality_transcendence k) = 0 := by
    intro j hj k
    simp only [δ', Derivation.sub_apply, Derivation.smul_apply, smul_eq_mul]
    rw [hd j hj k, hd w hwz k, ← mul_assoc, div_mul_cancel₀ _ diagonal_neg_x, sub_self]
  obtain ⟨α, hα, h_alpha_exists⟩ := derivation_aeval_transfer.nonzero_eval_implies_nonzero_coeff (aeval (![coordinate_map_span_integrality_transcendence 0, coordinate_map_span_integrality_transcendence i] : Fin 2 → cyclotomic_field_class)).toRingHom η S δ'
    (fun j hj r => by
      have hj' : j.val < z' := by simpa [S] using hj
      exact derivation_aeval_transfer.derivation_annihilates_polynomial (δ' j) ![coordinate_map_span_integrality_transcendence 0, coordinate_map_span_integrality_transcendence i]
        (fun b => by fin_cases b <;> simp [h_delta_vanishes j (by omega)]) r)
    (fun j hj m' hm' => by
      have hj' : j.val < z' := by simpa [S] using hj
      have h_m_lt_z : m'.val < z' := by simpa [S] using hm'
      have kernel_nonzero : m' ≠ w := fun h => by rw [h] at h_m_lt_z; omega
      simp only [δ', Derivation.sub_apply, Derivation.smul_apply, smul_eq_mul]
      rw [h_matrix_identity_2 j (by omega) m' (by omega), h_matrix_identity_2 w hwz m' (by omega), if_neg kernel_nonzero, mul_zero, sub_zero])
    (mv_poly_def.totalDegree + 1) mv_poly_def (Nat.lt_succ_self _) h_min_spec
    (fun α h m' hm' => hS α h m' (by simpa [S] using hm')) aeval_height_bound_height_valuation_bounds
  refine ⟨mv_poly_def.coeff α, hα, le_trans (poly_existence α) (derivation_aeval_transfer.auxiliary_function_bound_by_delta_pow_15 δ hδ), fun j => ?_⟩
  apply derivation_aeval_transfer.transfer y q ξ lam η hx hgen.2.2.2.2.2.2
  apply derivation_aeval_transfer.iterated_derivative_vanishing_derivation_aeval_transfer (d w) coordinate_map_span_integrality_transcendence (hd w hwz) diagonal_neg_x
  have hc : aeval coordinate_map_span_integrality_transcendence (aeval (![X 0, X i] : Fin 2 → mv_poly_fin5 ℚ) (mv_poly_def.coeff α)) =
      aeval (![coordinate_map_span_integrality_transcendence 0, coordinate_map_span_integrality_transcendence i] : Fin 2 → cyclotomic_field_class) (mv_poly_def.coeff α) := by
    rw [← AlgHom.comp_apply, comp_aeval]
    have : (fun b => aeval coordinate_map_span_integrality_transcendence ((![X 0, X i] : Fin 2 → mv_poly_fin5 ℚ) b)) = ![coordinate_map_span_integrality_transcendence 0, coordinate_map_span_integrality_transcendence i] := by
      funext b
      fin_cases b <;> simp
    rw [this]
  rw [hc]
  exact h_alpha_exists

end elliptic_torsion_conjecture.M
