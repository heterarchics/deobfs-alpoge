import Proofs.field_parametrization
import Proofs.transcendence_conjectures

noncomputable section

namespace bounded_height_framework.quartic_invariant_dependence_conjectures

open NumberField IsDedekindDomain Height Module bounded_height_framework.valuation_dichotomy_main bounded_height_framework.valuation_dichotomy_main.Field bounded_height_framework.valuation_derivation_framework bounded_height_framework.valuation_derivation_core

section section_scope_7

variable {k L : Type} [Field k] [Field L] [Algebra k L]

theorem root_of_quartic_is_algebraic {x : L} (four_element_fin_vector matrix_divisibility_implies_subspace_preservation c2 c1 c0 : L) (a_le_t_minus_invR_times_J_with_Q : IsAlgebraic k four_element_fin_vector)
    (a3 : IsAlgebraic k matrix_divisibility_implies_subspace_preservation) (a2 : IsAlgebraic k c2) (a1 : IsAlgebraic k c1)
    (a0 : IsAlgebraic k c0) (kernel_nonzero_3 : four_element_fin_vector ≠ 0 ∨ matrix_divisibility_implies_subspace_preservation ≠ 0)
    (h : four_element_fin_vector * x ^ 4 + matrix_divisibility_implies_subspace_preservation * x ^ 3 + c2 * x ^ 2 + c1 * x + c0 = 0) : IsAlgebraic k x := by
  by_contra hx
  have ht : Transcendental (algebraicClosure k L) x := Transcendental.algebraicClosure hx
  let e : ∀ c : L, IsAlgebraic k c → algebraicClosure k L :=
    fun c hc => ⟨c, mem_algebraicClosure_iff.mpr hc⟩
  let p : Polynomial (algebraicClosure k L) :=
    Polynomial.C (e four_element_fin_vector a_le_t_minus_invR_times_J_with_Q) * Polynomial.X ^ 4 + Polynomial.C (e matrix_divisibility_implies_subspace_preservation a3) * Polynomial.X ^ 3 +
      Polynomial.C (e c2 a2) * Polynomial.X ^ 2 + Polynomial.C (e c1 a1) * Polynomial.X +
        Polynomial.C (e c0 a0)
  have hp : Polynomial.aeval x p = 0 := by simpa [p, e] using h
  have h0 := (transcendental_iff.mp ht) p hp
  have h4 : p.coeff 4 = e four_element_fin_vector a_le_t_minus_invR_times_J_with_Q := by simp [p]
  have h3 : p.coeff 3 = e matrix_divisibility_implies_subspace_preservation a3 := by simp [p]
  rw [h0, Polynomial.coeff_zero] at h4 h3
  rcases kernel_nonzero_3 with kernel_nonzero_3 | kernel_nonzero_3
  · exact kernel_nonzero_3 (congrArg Subtype.val h4).symm
  · exact kernel_nonzero_3 (congrArg Subtype.val h3).symm

theorem all_zero_coefficients_not_independent {a : Fin 4 → L} (h : ∀ i, a i = 0) : ¬ squarefree_value_density k a := by
  rintro ⟨i, j, hij⟩
  exact hij (by rw [h i, zero_div]; exact isAlgebraic_zero)

theorem nilpotent_coefficients_not_independent {N : ℕ} (hN : 0 < N) {a : Fin 4 → L}
    (σ : Equiv.Perm (Fin 4)) (h : ∀ i, a (σ i) ^ N = 0) : ¬ squarefree_value_density k a :=
  all_zero_coefficients_not_independent fun i => by
    have := h (σ.symm i)
    rw [σ.apply_symm_apply] at this
    exact (pow_eq_zero_iff hN.ne').mp this

theorem algebraic_ratio_coefficients_not_independent {N : ℕ} (hN : 0 < N) {a : Fin 4 → L}
    (σ : Equiv.Perm (Fin 4)) (m : Fin 4) (hm : a (σ m) ≠ 0)
    (h : ∀ i, IsAlgebraic k (a (σ i) ^ N / a (σ m) ^ N)) : ¬ squarefree_value_density k a := by
  have h' : ∀ i, IsAlgebraic k (a i / a (σ m)) := fun i => by
    have := h (σ.symm i)
    rw [σ.apply_symm_apply, ← div_pow] at this
    exact this.of_pow hN
  rintro ⟨i, j, hij⟩
  apply hij
  by_cases hj : a j = 0
  · rw [hj, div_zero]; exact isAlgebraic_zero
  have e : a i / a j = (a i / a (σ m)) * (a j / a (σ m))⁻¹ := by field_simp
  rw [e]
  exact (h' i).mul (h' j).inv

theorem ring_hom_commutes_with_quartic_invariant_dependence_conjectures_2 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (u : Fin 4 → R) : quartic_invariant (fun i => f (u i)) = f (quartic_invariant u) := by
  simp [quartic_invariant, discriminant_like_poly_quartic_invariant_dependence_conjectures, map_ofNat f]

theorem ring_hom_commutes_with_quartic_invariant_dependence_conjectures_3 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (P : R × R) (i : Fin 4) : curve_point_to_tuple (f P.1, f P.2) i = f (curve_point_to_tuple P i) := by
  fin_cases i <;> simp [curve_point_to_tuple, map_ofNat f]

theorem natural_number_is_algebraic {E : Type} [Field E] [Algebra k E] (n : ℕ) :
    IsAlgebraic k (n : E) := by
  simpa using isAlgebraic_algebraMap (R := k) (A := E) (n : k)

theorem of_algebraic_pair_is_algebraic {E : Type} [Field E] [Algebra k E] {P : E × E}
    (h1 : IsAlgebraic k P.1) (h2 : IsAlgebraic k P.2) (i : Fin 4) :
    IsAlgebraic k (curve_point_to_tuple P i) := by
  have c2 : IsAlgebraic k (2 : E) := by simpa using natural_number_is_algebraic (k := k) (E := E) 2
  have matrix_divisibility_implies_subspace_preservation : IsAlgebraic k (3 : E) := by simpa using natural_number_is_algebraic (k := k) (E := E) 3
  have h_is_coprime : IsAlgebraic k (32 : E) := by
    simpa using natural_number_is_algebraic (k := k) (E := E) 32
  fin_cases i
  · exact (((h1.pow 2).add matrix_divisibility_implies_subspace_preservation).sub (c2.mul h2)).pow 2
  · exact (((h1.pow 2).add matrix_divisibility_implies_subspace_preservation).add (c2.mul h2)).pow 2
  · exact c2.neg.mul ((h1.add isAlgebraic_one).pow 4)
  · exact h_is_coprime.neg


theorem of_nat_is_algebraic (n : ℕ) [n.AtLeastTwo] :
    IsAlgebraic k (OfNat.ofNat n : L) := by
  convert natural_number_is_algebraic (k := k) (E := L) n using 1

variable [CharZero L]

theorem elliptic_curve_x_algebraic_via_w {x y w : L} (hxy : y ^ 2 = x ^ 3 + x + 2)
    (hw : IsAlgebraic k w) (hrel : (x ^ 2 + 3 - w) ^ 2 = 4 * y ^ 2) : IsAlgebraic k x := by
  refine root_of_quartic_is_algebraic 1 (-4) (6 - 2 * w) (-4) ((3 - w) ^ 2 - 8)
    ?_ ?_ ?_ ?_ ?_ (Or.inl one_ne_zero) (by linear_combination hrel + 4 * hxy)
  all_goals
    repeat'
      first
      | exact isAlgebraic_one
      | assumption
      | apply of_nat_is_algebraic
      | apply IsAlgebraic.neg
      | apply IsAlgebraic.add
      | apply IsAlgebraic.sub
      | apply IsAlgebraic.mul
      | apply IsAlgebraic.pow

theorem elliptic_curve_x_algebraic_via_r {x y r : L} (hxy : y ^ 2 = x ^ 3 + x + 2)
    (hr : IsAlgebraic k r) (hrel : (1 - r) * (x ^ 2 + 3) = 2 * (1 + r) * y) :
    IsAlgebraic k x := by
  refine root_of_quartic_is_algebraic ((1 - r) ^ 2) (-4 * (1 + r) ^ 2) (6 * (1 - r) ^ 2)
    (-4 * (1 + r) ^ 2) (9 * (1 - r) ^ 2 - 8 * (1 + r) ^ 2) ?_ ?_ ?_ ?_ ?_ ?_
    (by linear_combination ((1 - r) * (x ^ 2 + 3) + 2 * (1 + r) * y) * hrel +
      4 * (1 + r) ^ 2 * hxy)
  rotate_left 5
  · by_contra hc
    push Not at hc
    obtain ⟨h1, h2⟩ := hc
    have : r = 1 := by
      have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h1
      linear_combination -this
    rw [this] at h2
    norm_num at h2
  all_goals
    repeat'
      first
      | exact isAlgebraic_one
      | assumption
      | apply of_nat_is_algebraic
      | apply IsAlgebraic.neg
      | apply IsAlgebraic.add
      | apply IsAlgebraic.sub
      | apply IsAlgebraic.mul
      | apply IsAlgebraic.pow

theorem elliptic_curve_x_algebraic_via_s {x y s : L} (hxy : y ^ 2 = x ^ 3 + x + 2)
    (hs : IsAlgebraic k s) (hrel : ((1 - s) * x ^ 2 - 2 * s * x + (3 - s)) ^ 2 = 4 * y ^ 2) :
    IsAlgebraic k x := by
  refine root_of_quartic_is_algebraic ((1 - s) ^ 2) (-4 * s * (1 - s) - 4)
    (4 * s ^ 2 + 2 * (1 - s) * (3 - s)) (-4 * s * (3 - s) - 4) ((3 - s) ^ 2 - 8)
    ?_ ?_ ?_ ?_ ?_ ?_ (by linear_combination hrel + 4 * hxy)
  rotate_left 5
  · by_contra hc
    push Not at hc
    obtain ⟨h1, h2⟩ := hc
    have : s = 1 := by
      have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h1
      linear_combination -this
    rw [this] at h2
    norm_num at h2
  all_goals
    repeat'
      first
      | exact isAlgebraic_one
      | assumption
      | apply of_nat_is_algebraic
      | apply IsAlgebraic.neg
      | apply IsAlgebraic.add
      | apply IsAlgebraic.sub
      | apply IsAlgebraic.mul
      | apply IsAlgebraic.pow

theorem elliptic_curve_ratio_transcendental {x y : L} (hxy : y ^ 2 = x ^ 3 + x + 2)
    (hxt : Transcendental k x) (i j : Fin 4) (hij : i ≠ j) :
    Transcendental k (curve_point_to_tuple (x, y) i / curve_point_to_tuple (x, y) j) := by
  have hX : x + 1 ≠ 0 := fun h => hxt (by
    have : x = -1 := by linear_combination h
    rw [this]; exact isAlgebraic_one.neg)
  have swap_flag : ∀ p q : L, IsAlgebraic k (p / q) → IsAlgebraic k (q / p) := fun p q h => by
    rw [← inv_div]; exact h.inv
  have c2 : IsAlgebraic k (2 : L) := by simpa using natural_number_is_algebraic (k := k) (E := L) 2
  have h_level7 : IsAlgebraic k (16 : L) := by
    simpa using natural_number_is_algebraic (k := k) (E := L) 16
  have h_is_coprime : IsAlgebraic k (32 : L) := by
    simpa using natural_number_is_algebraic (k := k) (E := L) 32
  have p0 : curve_point_to_tuple (x, y) 0 = (x ^ 2 + 3 - 2 * y) ^ 2 := rfl
  have p1 : curve_point_to_tuple (x, y) 1 = (x ^ 2 + 3 + 2 * y) ^ 2 := rfl
  have p2 : curve_point_to_tuple (x, y) 2 = -2 * (x + 1) ^ 4 := rfl
  have two_pow_le_ack_three : curve_point_to_tuple (x, y) 3 = -32 := rfl
  have h_triangle_ineq_2 : IsAlgebraic k (curve_point_to_tuple (x, y) 2 / curve_point_to_tuple (x, y) 3) → IsAlgebraic k x := fun h => by
    rw [p2, two_pow_le_ack_three] at h
    have h1 : IsAlgebraic k ((x + 1) ^ 4) := by
      have e : (x + 1) ^ 4 = 16 * (-2 * (x + 1) ^ 4 / -32) := by ring
      rw [e]; exact h_level7.mul h
    have e : x = (x + 1) - 1 := by ring
    rw [e]; exact (h1.of_pow (by norm_num)).sub isAlgebraic_one
  have degree_zero_fn : IsAlgebraic k (curve_point_to_tuple (x, y) 0 / curve_point_to_tuple (x, y) 3) → IsAlgebraic k x := fun h => by
    rw [p0, two_pow_le_ack_three] at h
    have hw : IsAlgebraic k (x ^ 2 + 3 - 2 * y) := by
      have e : (x ^ 2 + 3 - 2 * y) ^ 2 = -32 * ((x ^ 2 + 3 - 2 * y) ^ 2 / -32) := by ring
      exact IsAlgebraic.of_pow two_pos (by rw [e]; exact h_is_coprime.neg.mul h)
    exact elliptic_curve_x_algebraic_via_w hxy hw (by ring)
  have h_growth_bound_3 : IsAlgebraic k (curve_point_to_tuple (x, y) 1 / curve_point_to_tuple (x, y) 3) → IsAlgebraic k x := fun h => by
    rw [p1, two_pow_le_ack_three] at h
    have hw : IsAlgebraic k (x ^ 2 + 3 + 2 * y) := by
      have e : (x ^ 2 + 3 + 2 * y) ^ 2 = -32 * ((x ^ 2 + 3 + 2 * y) ^ 2 / -32) := by ring
      exact IsAlgebraic.of_pow two_pos (by rw [e]; exact h_is_coprime.neg.mul h)
    exact elliptic_curve_x_algebraic_via_w hxy hw (by ring)
  have h_triple_restrict : IsAlgebraic k (curve_point_to_tuple (x, y) 0 / curve_point_to_tuple (x, y) 1) → IsAlgebraic k x := fun h => by
    rw [p0, p1, ← div_pow] at h
    by_cases hw1 : x ^ 2 + 3 + 2 * y = 0
    · exact elliptic_curve_x_algebraic_via_w (w := 0) hxy isAlgebraic_zero
        (by linear_combination (x ^ 2 + 3 - 2 * y) * hw1)
    · have hr := div_mul_cancel₀ (x ^ 2 + 3 - 2 * y) hw1
      exact elliptic_curve_x_algebraic_via_r hxy (h.of_pow two_pos) (by linear_combination -hr)
  have triangle_ineq_cyclic : IsAlgebraic k (curve_point_to_tuple (x, y) 0 / curve_point_to_tuple (x, y) 2) → IsAlgebraic k x := fun h => by
    rw [p0, p2] at h
    set s := (x ^ 2 + 3 - 2 * y) / (x + 1) ^ 2 with h_s_def
    have pfaffian_as_determinant_of_submatrix : s ^ 2 = -2 * ((x ^ 2 + 3 - 2 * y) ^ 2 / (-2 * (x + 1) ^ 4)) := by
      rw [h_s_def]; field_simp
    have hs : s * (x + 1) ^ 2 = x ^ 2 + 3 - 2 * y := div_mul_cancel₀ _ (pow_ne_zero 2 hX)
    refine elliptic_curve_x_algebraic_via_s hxy (s := s)
      (IsAlgebraic.of_pow two_pos (by rw [pfaffian_as_determinant_of_submatrix]; exact c2.neg.mul h)) ?_
    linear_combination -((1 - s) * x ^ 2 - 2 * s * x + (3 - s) + 2 * y) * hs
  have h_quotient_mul_zero : IsAlgebraic k (curve_point_to_tuple (x, y) 1 / curve_point_to_tuple (x, y) 2) → IsAlgebraic k x := fun h => by
    rw [p1, p2] at h
    set s := (x ^ 2 + 3 + 2 * y) / (x + 1) ^ 2 with h_s_def
    have pfaffian_as_determinant_of_submatrix : s ^ 2 = -2 * ((x ^ 2 + 3 + 2 * y) ^ 2 / (-2 * (x + 1) ^ 4)) := by
      rw [h_s_def]; field_simp
    have hs : s * (x + 1) ^ 2 = x ^ 2 + 3 + 2 * y := div_mul_cancel₀ _ (pow_ne_zero 2 hX)
    refine elliptic_curve_x_algebraic_via_s hxy (s := s)
      (IsAlgebraic.of_pow two_pos (by rw [pfaffian_as_determinant_of_submatrix]; exact c2.neg.mul h)) ?_
    linear_combination -((1 - s) * x ^ 2 - 2 * s * x + (3 - s) - 2 * y) * hs
  intro h
  apply hxt
  fin_cases i <;> fin_cases j
  all_goals first
    | exact absurd rfl hij
    | exact h_triple_restrict h | exact triangle_ineq_cyclic h | exact degree_zero_fn h | exact h_quotient_mul_zero h | exact h_growth_bound_3 h | exact h_triangle_ineq_2 h
    | exact h_triple_restrict (swap_flag _ _ h) | exact triangle_ineq_cyclic (swap_flag _ _ h) | exact degree_zero_fn (swap_flag _ _ h)
    | exact h_quotient_mul_zero (swap_flag _ _ h) | exact h_growth_bound_3 (swap_flag _ _ h) | exact h_triangle_ineq_2 (swap_flag _ _ h)

end section_scope_7

theorem hypothesis_chain_implication_quartic_invariant_dependence_conjectures : hypothesis_chain_i := by
  intro h_field_implication h_hahn_valuation h_extra_18 k L _ _ _ _ N a hN hC hg h_intro_31 hsum h_result_4
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
  obtain ⟨j, hj⟩ := h_result_4
  set σ := swap_properties j with hσ
  have valuation_bound_submodule_2 : 0 < N := by omega
  let b : Fin 4 → L := fun i => a (σ i) ^ N
  have h_sum_monomial_eq : ∑ i, b i = 0 := (Equiv.sum_comp σ (fun i => a i ^ N)).trans hsum
  have hbo : quartic_invariant b = 0 := hj
  let f := algebraMap L (AlgebraicClosure L)
  have : CharZero (AlgebraicClosure L) := charZero_of_injective_algebraMap f.injective
  obtain ⟨c, hc⟩ := (h_field_implication (AlgebraicClosure L) (fun i => f (b i))).mp
    ⟨by rw [← map_sum, h_sum_monomial_eq, map_zero], by rw [ring_hom_commutes_with_quartic_invariant_dependence_conjectures_2, hbo, map_zero]⟩
  have house_zero_eq_zero_house_function_and_theta_polynomials : (∀ i, b i = 0) → False := fun h =>
    nilpotent_coefficients_not_independent valuation_bound_submodule_2 σ h h_intro_31
  have c2 : IsAlgebraic k (2 : L) := by simpa using natural_number_is_algebraic (k := k) (E := L) 2
  have h_is_coprime : IsAlgebraic k (32 : L) := by
    simpa using natural_number_is_algebraic (k := k) (E := L) 32
  rcases hc with hc | ⟨P, hP, hc⟩
  · exfalso
    have e0 : f (b 0) = c * 1 := congrFun hc 0
    have e1 : f (b 1) = c * 1 := congrFun hc 1
    have e2 : f (b 2) = c * -2 := congrFun hc 2
    have ratio_bilinear_derivation_difference : f (b 3) = c * 0 := congrFun hc 3
    have card_le_two_pow_threshold : b 3 = 0 := f.injective (by rw [ratio_bilinear_derivation_difference, mul_zero, map_zero])
    have g23_has_valuation_one : b 1 = b 0 := f.injective (by rw [e1, e0])
    have product_le_exponential : b 2 = -2 * b 0 := f.injective (by rw [e2, map_mul, e0, map_neg, map_ofNat]; ring)
    by_cases h0 : b 0 = 0
    · apply house_zero_eq_zero_house_function_and_theta_polynomials
      intro i
      fin_cases i
      · exact h0
      · exact g23_has_valuation_one.trans h0
      · exact product_le_exponential.trans (by rw [h0, mul_zero])
      · exact card_le_two_pow_threshold
    · have hm : a (σ 0) ≠ 0 := fun h => h0 (by show a (σ 0) ^ N = 0; rw [h, zero_pow valuation_bound_submodule_2.ne'])
      refine algebraic_ratio_coefficients_not_independent valuation_bound_submodule_2 σ 0 hm (fun i => ?_) h_intro_31
      fin_cases i
      · show IsAlgebraic k (b 0 / b 0); rw [div_self h0]; exact isAlgebraic_one
      · show IsAlgebraic k (b 1 / b 0); rw [g23_has_valuation_one, div_self h0]; exact isAlgebraic_one
      · show IsAlgebraic k (b 2 / b 0); rw [product_le_exponential, mul_div_assoc, div_self h0, mul_one]
        exact c2.neg
      · show IsAlgebraic k (b 3 / b 0); rw [card_le_two_pow_threshold, zero_div]; exact isAlgebraic_zero
  · have e : ∀ i, f (b i) = c * curve_point_to_tuple P i := fun i => congrFun hc i
    have h32 : curve_point_to_tuple P 3 = -32 := rfl
    have hc0 : c ≠ 0 := by
      rintro rfl
      exact house_zero_eq_zero_house_function_and_theta_polynomials fun i => f.injective (by rw [e i, zero_mul, map_zero])
    have h_growth_bound_5 : b 3 ≠ 0 := by
      intro h
      have := e 3
      rw [h, map_zero, h32] at this
      exact hc0 (by linear_combination this / 32)
    have m_ge_three : a (σ 3) ≠ 0 := fun h => h_growth_bound_5 (by show a (σ 3) ^ N = 0; rw [h, zero_pow valuation_bound_submodule_2.ne'])
    let v : Fin 4 → L := fun i => -32 * b i / b 3
    have boolean_component_weight : ∀ i, curve_point_to_tuple P i = f (v i) := by
      intro i
      show curve_point_to_tuple P i = f (-32 * b i / b 3)
      simp only [map_div₀, map_mul, map_neg, map_ofNat]
      rw [e i, e 3, h32, eq_div_iff (mul_ne_zero hc0 (by norm_num))]
      ring
    have log_height_rational_bound : ∀ i, IsAlgebraic k (v i) → IsAlgebraic k (a (σ i) ^ N / a (σ 3) ^ N) := by
      intro i h
      have e' : a (σ i) ^ N / a (σ 3) ^ N = (-32 : L)⁻¹ * v i := by
        show b i / b 3 = (-32 : L)⁻¹ * (-32 * b i / b 3)
        rw [mul_div_assoc, ← mul_assoc, inv_mul_cancel₀ (by norm_num), one_mul]
      rw [e']
      exact h_is_coprime.neg.inv.mul h
    obtain ⟨d, moller_character_formula, hd⟩ := h_hahn_valuation
    by_cases hdP : Polynomial.aeval P.1 d = 0
    · exfalso
      have norm_one_minus_er : IsAlgebraic ℚ P.1 := ⟨d, moller_character_formula, hdP⟩
      have h1 : IsAlgebraic k P.1 := norm_one_minus_er.tower_top k
      have h_alg_closure_2 : IsAlgebraic k (2 : AlgebraicClosure L) := by
        simpa using natural_number_is_algebraic (k := k) (E := AlgebraicClosure L) 2
      have h2 : IsAlgebraic k P.2 := IsAlgebraic.of_pow two_pos (by
        rw [show P.2 ^ 2 = P.1 ^ 3 + P.1 + 2 from hP]
        exact ((h1.pow 3).add h1).add h_alg_closure_2)
      have tendsto_v : ∀ i, IsAlgebraic k (v i) := fun i => (isAlgebraic_algebraMap_iff f.injective).mp
        (by rw [← boolean_component_weight i]; exact of_algebraic_pair_is_algebraic h1 h2 i)
      exact algebraic_ratio_coefficients_not_independent valuation_bound_submodule_2 σ 3 m_ge_three (fun i => log_height_rational_bound i (tendsto_v i)) h_intro_31
    obtain ⟨hx, hy⟩ := hd (AlgebraicClosure L) f.fieldRange P hP hdP
      (fun i => RingHom.mem_fieldRange.mpr ⟨v i, (boolean_component_weight i).symm⟩)
    obtain ⟨x, hx⟩ := RingHom.mem_fieldRange.mp hx
    obtain ⟨y, hy⟩ := RingHom.mem_fieldRange.mp hy
    have hxy : y ^ 2 = x ^ 3 + x + 2 := f.injective (by
      simp only [map_pow, map_add, map_ofNat]
      rw [hx, hy]
      exact hP)
    have h_selector_def : ∀ i, curve_point_to_tuple (x, y) i = v i := fun i => f.injective (by
      rw [← ring_hom_commutes_with_quartic_invariant_dependence_conjectures_3, ← boolean_component_weight]
      congr 1
      exact Prod.ext hx hy)
    have hxt : Transcendental k x := fun hxa => by
      have hya : IsAlgebraic k y := IsAlgebraic.of_pow two_pos (by
        rw [hxy]; exact ((hxa.pow 3).add hxa).add c2)
      exact algebraic_ratio_coefficients_not_independent valuation_bound_submodule_2 σ 3 m_ge_three
        (fun i => log_height_rational_bound i (h_selector_def i ▸ of_algebraic_pair_is_algebraic (P := (x, y)) hxa hya i)) h_intro_31
    have hX : x + 1 ≠ 0 := fun h => hxt (by
      have : x = -1 := by linear_combination h
      rw [this]; exact isAlgebraic_one.neg)
    have hz : (a (σ 2) / a (σ 3)) ^ N = (x + 1) ^ 4 / 16 := by
      rw [div_pow]
      have h2 : -2 * (x + 1) ^ 4 = -32 * b 2 / b 3 := h_selector_def 2
      change b 2 / b 3 = _
      rw [eq_div_iff h_growth_bound_5] at h2
      rw [div_eq_div_iff h_growth_bound_5 (by norm_num)]
      linear_combination h2 / 2
    rcases (show N = 7 ∨ N = 8 ∨ 9 ≤ N by omega) with h7 | z_sub_x_ne_zero | h_sub_ne_zero
    · exfalso
      have := h_extra_18 k L (x, y) ((a (σ 2) / a (σ 3)) ^ 2 / (x + 1)) (1 / 256) 1 7 hC hxy hxt
        (by norm_num) (by norm_num) (by norm_num) (by
          rw [h7] at hz
          rw [Algebra.smul_def, div_pow, ← pow_mul, show 2 * 7 = 7 * 2 by norm_num, pow_mul, hz]
          dsimp only
          simp only [map_div₀, map_one, map_ofNat, pow_one]
          field_simp
          ring)
      omega
    · refine ⟨z_sub_x_ne_zero, ?_⟩
      subst z_sub_x_ne_zero
      intro i j hij
      have key : ∀ i' j', i' ≠ j' → Transcendental k (a (σ i') / a (σ j')) := by
        intro i' j' hij' halg
        have h_m_bound : IsAlgebraic k (b i' / b j') := by
          have := halg.pow 8
          rwa [div_pow] at this
        have e' : b i' / b j' = curve_point_to_tuple (x, y) i' / curve_point_to_tuple (x, y) j' := by
          rw [h_selector_def, h_selector_def]
          show b i' / b j' = (-32 * b i' / b 3) / (-32 * b j' / b 3)
          rw [div_div_div_cancel_right₀ h_growth_bound_5, mul_div_mul_left _ _ (by norm_num : (-32 : L) ≠ 0)]
        exact elliptic_curve_ratio_transcendental hxy hxt i' j' hij' (e' ▸ h_m_bound)
      have := key (σ.symm i) (σ.symm j) (fun h => hij (σ.symm.injective h))
      simpa using this
    · exfalso
      have := h_extra_18 k L (x, y) (a (σ 2) / a (σ 3)) (1 / 16) 4 N hC hxy hxt
        (by norm_num) (by norm_num) (by omega) (by
          rw [hz, Algebra.smul_def]
          dsimp only
          simp only [map_div₀, map_one, map_ofNat]
          ring)
      omega

end bounded_height_framework.quartic_invariant_dependence_conjectures
