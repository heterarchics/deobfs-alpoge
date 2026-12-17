module
public import Proofs.growth_function_iterates
public import Proofs.integrality_log_derivative
public import Proofs.poly_coefficient_norms

@[expose] public section

noncomputable section
namespace bounded_height_framework.transcendence_degree_height_bounds
open diophantine_approximation_height_bounds MvPolynomial bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.height_bound_counting_lift.error_bound_with_log_factor bounded_height_framework.derivation_valuation_main.integral_log_derivative
open Fintype (card)

namespace aeval_injectivity_and_height_bounds

variable {M γ : Type} [Field M] [CharZero M]

theorem aeval_option_elim_decompose_aeval_injectivity_and_height_bounds (x : M) (y : γ → M) (H : MvPolynomial (Option γ) ℤ) :
    aeval (fun o : Option γ => o.elim x y) H = ((optionEquivLeft ℤ γ H).map (aeval y).toRingHom).eval x := by
  induction H using MvPolynomial.induction_on with
  | C r => simp [optionEquivLeft_C]
  | add p q hp hq => simp [hp, hq]
  | mul_X p o hp => cases o <;> simp [hp, optionEquivLeft_X_none, optionEquivLeft_X_some]

theorem aeval_injective {y : γ → M} (hy : AlgebraicIndependent ℚ y) :
    Function.Injective (aeval y : MvPolynomial γ ℤ →ₐ[ℤ] M) :=
  hy.restrictScalars (K := ℚ) (algebraMap ℤ ℚ).injective_int

theorem smul_finite_set_domain_bound_algebraic_properties {σ : Type} {g h c : ℕ} {F : MvPolynomial σ ℤ} (hF : main_estimates_and_descent g F) (hc : c ≤ 2 ^ h) :
    main_estimates_and_descent (h + g) (c • F) := by
  have hC : main_estimates_and_descent h (C (c : ℤ) : MvPolynomial σ ℤ) :=
    (bounded_poly_closure_properties_holds σ σ h h 0 0).2.2.2.1 c (by simpa using hc)
  have e : c • F = C (c : ℤ) * F := by rw [map_natCast, nsmul_eq_mul]
  rw [e]
  exact (bounded_poly_closure_properties_holds σ σ h g (C (c : ℤ)) F).2.2.2.2.2.2.1 hC hF

theorem derivative_coeff_finite_set_domain_bound_algebraic_properties {g : ℕ} {Q : Polynomial (MvPolynomial γ ℤ)} (hQ : bounded_univariate_poly_of_mv g Q)
    (j n : ℕ) : main_estimates_and_descent (g * g + g) ((Polynomial.derivative^[j] Q).coeff n) := by
  rw [Polynomial.coeff_iterate_derivative]
  by_cases h0 : Q.coeff (n + j) = 0
  · rw [h0, smul_zero]
    exact (bounded_poly_closure_properties_holds γ γ _ 0 0 0).2.1
  have hle : n + j ≤ g := (Polynomial.le_natDegree_of_ne_zero h0).trans hQ.1
  refine smul_finite_set_domain_bound_algebraic_properties (hQ.2 _) ?_
  calc (n + j).descFactorial j ≤ (n + j) ^ j := Nat.descFactorial_le_pow _ _
    _ ≤ (2 ^ g) ^ j := Nat.pow_le_pow_left (hle.trans Nat.lt_two_pow_self.le) j
    _ ≤ (2 ^ g) ^ g := Nat.pow_le_pow_right (Nat.two_pow_pos g) (by omega)
    _ = 2 ^ (g * g) := by rw [← pow_mul]

theorem existence_bounded_polynomial_vanishing {y : γ → M} (hy : AlgebraicIndependent ℚ y) {g : ℕ} {x : M} (hx : bounded_dependence_with_constant g y x) :
    ∃ P : Polynomial (MvPolynomial γ ℤ), P.natDegree ≤ g ∧
      (∀ j n, main_estimates_and_descent (g * g + g) ((Polynomial.derivative^[j] P).coeff n)) ∧ aeval y P.leadingCoeff ≠ 0 ∧
        (P.map (aeval y).toRingHom).eval x = 0 ∧ (P.map (aeval y).toRingHom).derivative.eval x ≠ 0 := by
  classical
  obtain ⟨H, h_alg_indep_apply, h_second_component_11, h_remaining_11⟩ := hx
  set Q := optionEquivLeft ℤ γ H with def_q
  have hQ : bounded_univariate_poly_of_mv g Q := (bounded_poly_closure_properties_holds γ γ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 H h_second_component_11
  set f : MvPolynomial γ ℤ →+* M := (aeval y).toRingHom with h_def_f
  have hf : Function.Injective f := aeval_injective hy
  have h_log_height_nonneg_2 : Q ≠ 0 := fun h => h_alg_indep_apply ((optionEquivLeft ℤ γ).injective (h.trans (map_zero _).symm))
  set eval_linear_map := Q.map f with mapped_q
  have poly_map_ne_zero : eval_linear_map ≠ 0 := by rw [Ne, mapped_q, Polynomial.map_eq_zero_iff hf]; exact h_log_height_nonneg_2
  have eval_x_is_zero : eval_linear_map.eval x = 0 := by rw [mapped_q, h_def_f, ← aeval_option_elim_decompose_aeval_injectivity_and_height_bounds]; exact h_remaining_11
  have ex : ∃ j, (Polynomial.derivative^[j] eval_linear_map).eval x ≠ 0 := by
    refine ⟨eval_linear_map.natDegree, ?_⟩
    have total_coeff_degree : (Polynomial.derivative^[eval_linear_map.natDegree] eval_linear_map).natDegree ≤ 0 :=
      (Polynomial.natDegree_iterate_derivative eval_linear_map eval_linear_map.natDegree).trans (by omega)
    rw [Polynomial.eq_C_of_natDegree_le_zero total_coeff_degree, Polynomial.eval_C, Polynomial.coeff_iterate_derivative,
      zero_add, Nat.descFactorial_self]
    exact smul_ne_zero (Nat.factorial_ne_zero _) (Polynomial.leadingCoeff_ne_zero.2 poly_map_ne_zero)
  have hm0 : Nat.find ex ≠ 0 := fun h => (h ▸ Nat.find_spec ex) eval_x_is_zero
  set k := Nat.find ex - 1
  have hk : (Polynomial.derivative^[k] eval_linear_map).eval x = 0 := not_not.1 (Nat.find_min ex (by omega))
  have from_membership : (Polynomial.derivative (Polynomial.derivative^[k] eval_linear_map)).eval x ≠ 0 := by
    rw [← Function.iterate_succ_apply' Polynomial.derivative k eval_linear_map]
    have hk' : k.succ = Nat.find ex := by omega
    rw [hk']
    exact Nat.find_spec ex
  have p_eq_maximal_ideal : (Polynomial.derivative^[k] Q).map f = Polynomial.derivative^[k] eval_linear_map :=
    (Polynomial.iterate_derivative_map Q f k).symm
  have hP0 : Polynomial.derivative^[k] Q ≠ 0 := by
    rintro h
    rw [h, Polynomial.map_zero] at p_eq_maximal_ideal
    rw [← p_eq_maximal_ideal, Polynomial.derivative_zero, Polynomial.eval_zero] at from_membership
    exact from_membership rfl
  refine ⟨Polynomial.derivative^[k] Q, (Polynomial.natDegree_iterate_derivative Q k).trans (by have := hQ.1; omega),
    fun j n => ?_, ?_, by rw [p_eq_maximal_ideal]; exact hk, by rw [p_eq_maximal_ideal]; exact from_membership⟩
  · rw [← Function.iterate_add_apply]
    exact derivative_coeff_finite_set_domain_bound_algebraic_properties hQ _ n
  · have := hf.ne (Polynomial.leadingCoeff_ne_zero.2 hP0)
    rwa [map_zero] at this

theorem monic_after_leading_coeff_division {y : γ → M} {P : Polynomial (MvPolynomial γ ℤ)} (hl : aeval y P.leadingCoeff ≠ 0) :
    (P.map (aeval y).toRingHom * Polynomial.C (aeval y P.leadingCoeff)⁻¹).Monic := by
  have e : (P.map (aeval y).toRingHom).leadingCoeff = aeval y P.leadingCoeff :=
    Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero _ hl
  rw [← e]
  exact Polynomial.monic_mul_leadingCoeff_inv fun h => hl (by rw [← e, h, Polynomial.leadingCoeff_zero])

theorem monic_coeff_height_bound {y : γ → M} {s : ℕ} {P : Polynomial (MvPolynomial γ ℤ)} (hb : ∀ n, main_estimates_and_descent s (P.coeff n))
    (hl : aeval y P.leadingCoeff ≠ 0) (n : ℕ) :
    bounded_rational_expression s y ((P.map (aeval y).toRingHom * Polynomial.C (aeval y P.leadingCoeff)⁻¹).coeff n) := by
  refine ⟨P.coeff n, P.leadingCoeff, hb n, hb _, hl, ?_⟩
  rw [Polynomial.coeff_mul_C, Polynomial.coeff_map, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  field_simp

theorem algebraic_over_adjoin_range {y : γ → M} (hy : AlgebraicIndependent ℚ y) {g : ℕ} {x : M} (hx : bounded_dependence_with_constant g y x) :
    IsAlgebraic (Algebra.adjoin ℚ (Set.range y)) x := by
  obtain ⟨H, h_alg_indep_apply, -, h_remaining_11⟩ := hx
  by_contra h
  have hind := (hy.option_iff_transcendental x).2 h
  have is_unit_preserved_under_ring_map : MvPolynomial.map (algebraMap ℤ ℚ) H = 0 :=
    hind (by rw [MvPolynomial.aeval_map_algebraMap, map_zero]; exact h_remaining_11)
  exact h_alg_indep_apply (MvPolynomial.map_injective _ (algebraMap ℤ ℚ).injective_int (is_unit_preserved_under_ring_map.trans (map_zero _).symm))

theorem algebraic_preserved_under_option_eval {y : γ → M} {x : M} (hx : IsAlgebraic (Algebra.adjoin ℚ (Set.range y)) x)
    (F : MvPolynomial (Option γ) ℤ) :
    IsAlgebraic (Algebra.adjoin ℚ (Set.range y)) (aeval (fun o : Option γ => o.elim x y) F) := by
  induction F using MvPolynomial.induction_on with
  | C r =>
    simpa using isAlgebraic_algebraMap (A := M) (r : Algebra.adjoin ℚ (Set.range y))
  | add p q hp hq =>
    rw [map_add]
    exact hp.add hq
  | mul_X p o hp =>
    rw [map_mul]
    refine hp.mul ?_
    cases o with
    | none => simpa using hx
    | some i =>
      simpa using isAlgebraic_algebraMap (A := M)
        (⟨y i, Algebra.subset_adjoin ⟨i, rfl⟩⟩ : Algebra.adjoin ℚ (Set.range y))

theorem lift_double_iterate_lower_bound {a : ℕ} {G : ℕ → ℕ} (hT : admissible_growth a G) (g : ℕ) : 2 * (g * g + g) + 2 ≤ G g := by
  refine le_trans ?_ ((Nat.pow_le_pow_left (by omega : g + 2 ≤ a + g + 2) 4).trans (hT.grow_function g))
  have h : (g + 2) ^ 4 = (g + 2) ^ 2 * (g + 2) ^ 2 := by ring
  have h2 : 2 ≤ (g + 2) ^ 2 := le_trans (by omega : 2 ≤ g + 2) (Nat.le_self_pow (by norm_num) _)
  have h3 : 2 * (g * g + g) + 2 ≤ (g + 2) ^ 2 * 2 := by
    rw [show (g + 2) ^ 2 = (g + 2) * (g + 2) by ring]
    nlinarith
  rw [h]
  exact h3.trans (Nat.mul_le_mul_left _ h2)

end aeval_injectivity_and_height_bounds

open aeval_injectivity_and_height_bounds in
theorem module_section_galois_kahler_implication : aeval_injectivity_and_height_bounds := by
  intro degree_bound_eq_2 main_result_height_bound_roth_theorem_6 a G G' reduce_polynomial_identity_to_S M γ ι _ _ _ O n g t e ξ R hO ht hn he hR
  have hT := reduce_polynomial_identity_to_S.1
  set y : γ → M := t ∘ e with h_y_def_5
  have hy : AlgebraicIndependent ℚ y := ht.1.comp e he
  have f_is_additive := hT.field M n t ht hn
  have hγ : card γ ≤ a := (Fintype.card_le_of_injective e he).trans (by rw [Fintype.card_fin]; exact hn)
  have coef : ∀ D : Derivation ℚ M M, (∀ j, ∃ q : ℚ, D (ξ j) = q • ξ j) → ∀ {s : ℕ} {c : M}, s ≤ G' g → c ≠ 0 →
      bounded_rational_expression s y c → (c ∈ R ∨ c⁻¹ ∈ R) ∧ IsIntegral R (D c / c) := by
    rintro D hD s c hs hc ⟨u, v, hu, boolean_component_weight, cons_le_sum_pairs, huv⟩
    have hu0 : aeval y u ≠ 0 := fun h => hc ((mul_eq_zero.1 (huv.trans h)).resolve_left cons_le_sum_pairs)
    have hq : bounded_rational_expression (G' g) y c := ⟨u, v, integrality_degree_monotone_polynomial_homogenization_lift hs hu, integrality_degree_monotone_polynomial_homogenization_lift hs boolean_component_weight, cons_le_sum_pairs, huv⟩
    have h_inv_ge_one : bounded_rational_expression (G' g) y c⁻¹ :=
      ⟨v, u, integrality_degree_monotone_polynomial_homogenization_lift hs boolean_component_weight, integrality_degree_monotone_polynomial_homogenization_lift hs hu, hu0, by rw [← huv, mul_assoc, mul_inv_cancel₀ hc, mul_one]⟩
    refine ⟨?_, (hR.2.2.2 D hD).2 c hq⟩
    rcases O.mem_or_inv_mem c with h | h
    · exact Or.inl (hR.2.2.1 c hq h)
    · exact Or.inr (hR.2.2.1 c⁻¹ h_inv_ge_one h)
  have nonvanishing_log_representation : ∀ D : Derivation ℚ M M, (∀ j, ∃ q : ℚ, D (ξ j) = q • ξ j) → ∀ x : M, bounded_dependence_with_constant g y x →
      IsIntegral R (D x / x) := by
    intro D hD x hx
    by_cases hx0 : x = 0
    · rw [hx0, div_zero]
      exact isIntegral_zero
    obtain ⟨P, hPdeg, hPb, hPl, hPx, h_divides⟩ := existence_bounded_polynomial_vanishing hy hx
    set p := P.map (aeval y).toRingHom * Polynomial.C (aeval y P.leadingCoeff)⁻¹ with min_fac_def
    have pm_intertwining : p.Monic := monic_after_leading_coeff_division hPl
    have hpx : p.eval x = 0 := by rw [min_fac_def, Polynomial.eval_mul, hPx, zero_mul]
    have hpd : p.derivative.eval x = (P.map (aeval y).toRingHom).derivative.eval x * (aeval y P.leadingCoeff)⁻¹ := by
      rw [min_fac_def, Polynomial.derivative_mul, Polynomial.derivative_C, mul_zero, add_zero, Polynomial.eval_mul,
        Polynomial.eval_C]
    have hd : p.derivative.eval x ≠ 0 := by
      rw [hpd]
      exact mul_ne_zero h_divides (inv_ne_zero hPl)
    set A : MvPolynomial (Option γ) ℤ := rename some P.leadingCoeff with set_a_def
    set B : MvPolynomial (Option γ) ℤ := X none * (optionEquivLeft ℤ γ).symm (Polynomial.derivative P) with filter_set
    have h_submodule_le : aeval (fun o : Option γ => o.elim x y) A = aeval y P.leadingCoeff := by
      rw [set_a_def, aeval_rename]
      rfl
    have bdd_above_witness : aeval (fun o : Option γ => o.elim x y) B = x * (P.map (aeval y).toRingHom).derivative.eval x := by
      rw [filter_set, map_mul, aeval_X, aeval_option_elim_decompose_aeval_injectivity_and_height_bounds, AlgEquiv.apply_symm_apply, ← Polynomial.derivative_map]
      rfl
    have hB0 : aeval (fun o : Option γ => o.elim x y) B ≠ 0 := by
      rw [bdd_above_witness]
      exact mul_ne_zero hx0 h_divides
    have hBA : aeval (fun o : Option γ => o.elim x y) B * (x * p.derivative.eval x)⁻¹ =
        aeval (fun o : Option γ => o.elim x y) A := by
      rw [bdd_above_witness, h_submodule_le, hpd]
      field_simp
    have hsA : main_estimates_and_descent (g * g + g) A :=
      (bounded_poly_closure_properties_holds γ (Option γ) (g * g + g) 0 P.leadingCoeff 0).2.2.2.2.2.2.2.2.2.1 (hPb 0 P.natDegree) some
    have hsB : main_estimates_and_descent (2 * (g * g + g) + 2) B := by
      have hB' : main_estimates_and_descent (2 * (g * g + g) + 1) ((optionEquivLeft ℤ γ).symm (Polynomial.derivative P)) := by
        refine (bounded_poly_closure_properties_holds γ γ (g * g + g) 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 _ ?_
        rw [AlgEquiv.apply_symm_apply]
        exact ⟨(Polynomial.natDegree_derivative_le P).trans ((Nat.sub_le _ _).trans (hPdeg.trans (Nat.le_add_left _ _))),
          fun k => hPb 1 k⟩
      have hX1 : main_estimates_and_descent 1 (X none : MvPolynomial (Option γ) ℤ) := (bounded_poly_closure_properties_holds (Option γ) (Option γ) 1 1 0 0).2.2.1 none
      have := (bounded_poly_closure_properties_holds (Option γ) (Option γ) 1 (2 * (g * g + g) + 1) (X none) _).2.2.2.2.2.2.1 hX1 hB'
      rwa [show 1 + (2 * (g * g + g) + 1) = 2 * (g * g + g) + 2 by ring] at this
    have log_height_upper_bound_height_bounds_and_monotonicity := lift_double_iterate_lower_bound hT g
    have hquot : bounded_rational_expression (G g) (fun o : Option γ => o.elim x y) (x * p.derivative.eval x)⁻¹ :=
      ⟨A, B, integrality_degree_monotone_polynomial_homogenization_lift (by linarith) hsA, integrality_degree_monotone_polynomial_homogenization_lift log_height_upper_bound_height_bounds_and_monotonicity hsB, hB0, hBA⟩
    have hxt : bounded_dependence_with_constant g t x := by
      obtain ⟨H, h_alg_indep_apply, h_second_component_11, h_remaining_11⟩ := hx
      refine ⟨rename (Option.map e) H, fun h => h_alg_indep_apply (rename_injective _ (Option.map_injective he)
        (h.trans (map_zero _).symm)), (bounded_poly_closure_properties_holds (Option γ) (Option (Fin n)) g 0 H 0).2.2.2.2.2.2.2.2.2.1 h_second_component_11 _, ?_⟩
      have hcomp : (fun o : Option (Fin n) => o.elim x t) ∘ Option.map e = fun o : Option γ => o.elim x y := by
        funext o
        cases o <;> rfl
      rw [aeval_rename, hcomp]
      exact h_remaining_11
    have am := hT.height_closed_under_ring_ops ⟨M, Fin n, t, ht.1⟩ g x x hxt hxt
    have hwt : ∀ l, bounded_dependence_with_constant (G g) t ((fun o : Option γ => o.elim x y) l) := by
      rintro (_ | i)
      · exact property_monotone_degree_transcendence_basis_existence_3_3 (hT.iterate_growth_lower_bound_field_lifting_and_implicit_function 1 g) hxt
      · exact am.2.2.2.2.1 (e i)
    have hcard : card (Option γ) ≤ (a + 2) ^ 2 := by
      rw [Fintype.card_option]
      nlinarith
    have h_bound_g2_j := f_is_additive.quot (G g) (Option γ) _ _ hcard hwt hquot
    have halg : IsAlgebraic (Algebra.adjoin ℚ (Set.range y)) (x * p.derivative.eval x)⁻¹ := by
      have hxa := algebraic_over_adjoin_range hy hx
      have beta_eq_sum : (x * p.derivative.eval x)⁻¹ =
          aeval (fun o : Option γ => o.elim x y) A / aeval (fun o : Option γ => o.elim x y) B :=
        eq_div_of_mul_eq hB0 (by rw [mul_comm]; exact hBA)
      rw [beta_eq_sum, div_eq_mul_inv]
      exact (algebraic_preserved_under_option_eval hxa A).mul (IsAlgebraic.inv_iff.2 (algebraic_preserved_under_option_eval hxa B))
    have h_beta_y_coord_eq := f_is_additive.base (G (G g)) γ y _ hy (fun l => property_monotone_degree_transcendence_basis_existence_3_3 (hT.iterate_growth_lower_bound_field_lifting_and_implicit_function 1 _) (hwt (some l))) h_bound_g2_j halg
    obtain ⟨Q, -, hQb, hQl, hQx, -⟩ := existence_bounded_polynomial_vanishing hy h_beta_y_coord_eq
    set q := Q.map (aeval y).toRingHom * Polynomial.C (aeval y Q.leadingCoeff)⁻¹ with h_def_q
    have hqm : q.Monic := monic_after_leading_coeff_division hQl
    have q_pair : q.eval (x * p.derivative.eval x)⁻¹ = 0 := by rw [h_def_q, Polynomial.eval_mul, hQx, zero_mul]
    have hs1 : g * g + g ≤ G' g := by
      have h1 : G g ≤ G' g := reduce_polynomial_identity_to_S.le (i := 1) (b := g) (b' := g) (by norm_num) le_rfl
      linarith
    have pfaffian_as_determinant_of_submatrix : G (G (G g)) * G (G (G g)) + G (G (G g)) ≤ G' g := by
      have h4 : G (G (G (G g))) ≤ G' g := reduce_polynomial_identity_to_S.le (i := 4) (b := g) (b' := g) (by norm_num) le_rfl
      have := lift_double_iterate_lower_bound hT (G (G (G g)))
      linarith
    refine integral_derivative_quotient D degree_bound_eq_2 hR.1 (hR.2.2.2 D hD).1 pm_intertwining hqm ?_ hx0 hpx hd q_pair
    rintro c (hc | hc) <;> obtain ⟨k, hk, rfl⟩ := Polynomial.mem_coeffs_iff.1 hc
    · exact coef D hD hs1 (Polynomial.mem_support_iff.1 hk) (monic_coeff_height_bound (fun n => hPb 0 n) hPl k)
    · exact coef D hD pfaffian_as_determinant_of_submatrix (Polynomial.mem_support_iff.1 hk) (monic_coeff_height_bound (fun n => hQb 0 n) hQl k)
  have hfin : {x | bounded_dependence_with_constant g y x ∧ x ∈ O}.Finite := (main_result_height_bound_roth_theorem_6 M γ g y hy).1.subset fun x hx => hx.1
  set T := hfin.toFinset
  have h_primes_iff : ∀ x, x ∈ (T : Set M) ↔ bounded_dependence_with_constant g y x ∧ x ∈ O := fun x => by simp [T]
  let O' : Subalgebra ℚ M := { O.toSubring with algebraMap_mem' := hO }
  have hsup : R ⊔ Algebra.adjoin ℚ (T : Set M) = Algebra.adjoin ℚ ((R : Set M) ∪ T) := by
    rw [Algebra.adjoin_union, Algebra.adjoin_eq]
  refine ⟨R ⊔ Algebra.adjoin ℚ (T : Set M), hR.1.sup (Subalgebra.fg_adjoin_finset T), fun r hr => ?_,
    fun s hs h_remainder_6 => le_sup_right (a := R) (Algebra.subset_adjoin ((h_primes_iff s).2 ⟨hs, h_remainder_6⟩)),
    fun D hD => ⟨fun r hr => ?_, fun s hs => is_integral_of_le le_sup_left (nonvanishing_log_representation D hD s hs)⟩⟩
  · exact (sup_le (fun r hr => hR.2.1 r hr) (Algebra.adjoin_le fun z hz => ((h_primes_iff z).1 hz).2) :
      R ⊔ Algebra.adjoin ℚ (T : Set M) ≤ O') hr
  · rw [hsup] at hr
    induction hr using Algebra.adjoin_induction with
    | mem r hr =>
      rcases hr with hr | hr
      · exact is_integral_of_le le_sup_left ((hR.2.2.2 D hD).1 r hr)
      · obtain ⟨hrs, -⟩ := (h_primes_iff r).1 hr
        by_cases h0 : r = 0
        · rw [h0, map_zero]
          exact isIntegral_zero
        rw [show D r = r * (D r / r) by field_simp]
        exact (element_in_subalgebra_is_integral (le_sup_right (a := R) (Algebra.subset_adjoin hr))).mul
          (is_integral_of_le le_sup_left (nonvanishing_log_representation D hD r hrs))
    | algebraMap q =>
      rw [Derivation.map_algebraMap]
      exact isIntegral_zero
    | add u v _ _ hu boolean_component_weight =>
      rw [map_add]
      exact hu.add boolean_component_weight
    | mul u v hu' hv' hu boolean_component_weight =>
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      rw [← hsup] at hu' hv'
      exact ((element_in_subalgebra_is_integral hu').mul boolean_component_weight).add ((element_in_subalgebra_is_integral hv').mul hu)

end bounded_height_framework.transcendence_degree_height_bounds
