import Proofs.fast_growing_iterate_bounds
import Proofs.poly_coefficient_norms
import Proofs.monomial_adjoin_degree
import Proofs.trace_valuation_adjoin
import Proofs.algebraic_independence_inversion
import Proofs.transcendence_valuation_subring

noncomputable section

namespace bounded_height_framework.height_bound_conjectures_2.reduction_axioms

open MvPolynomial Module bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding
open MvPolynomial Module bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding

namespace main_result_251

variable {K : Type} [Field K] [CharZero K]

theorem aeval_fin_bot_in_adjoin {σ : Type} (A : Subalgebra ℚ K) (w : σ → K) (hw : ∀ i, w i ∈ A)
    (q : MvPolynomial σ ℤ) : aeval w q ∈ A := by
  induction q using MvPolynomial.induction_on with
  | C a => rw [aeval_C, eq_intCast]; exact intCast_mem A a
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp => rw [map_mul, aeval_X]; exact mul_mem hp (hw i)

def valuation_subring_to_subalgebra_valuation_subalgebra_integral (O : ValuationSubring K) (hq : ∀ q : ℚ, (q : K) ∈ O) : Subalgebra ℚ K :=
  { O.toSubring with algebraMap_mem' := fun q => by rw [eq_ratCast]; exact hq q }

def derivation_stabilizer_subalgebra (O : ValuationSubring K) (hq : ∀ q : ℚ, (q : K) ∈ O) (D : Derivation ℚ K K) :
    Subalgebra ℚ K where
  carrier := {a | a ∈ O ∧ D a ∈ O}
  mul_mem' {a b} ha hb := ⟨mul_mem ha.1 hb.1, by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (mul_mem ha.1 hb.2) (mul_mem hb.1 ha.2)⟩
  one_mem' := ⟨one_mem O, by rw [Derivation.map_one_eq_zero]; exact zero_mem O⟩
  add_mem' {a b} ha hb := ⟨add_mem ha.1 hb.1, by rw [map_add]; exact add_mem ha.2 hb.2⟩
  zero_mem' := ⟨zero_mem O, by rw [map_zero]; exact zero_mem O⟩
  algebraMap_mem' q := ⟨by rw [eq_ratCast]; exact hq q,
    by rw [Derivation.map_algebraMap]; exact zero_mem O⟩

theorem derivation_stabilizer_mem_iff {O : ValuationSubring K} {hq : ∀ q : ℚ, (q : K) ∈ O} {D : Derivation ℚ K K}
    {x : K} : x ∈ derivation_stabilizer_subalgebra O hq D ↔ x ∈ O ∧ D x ∈ O := Iff.rfl

theorem valuation_one_implies_unit_valuation_subalgebra_integral {O : ValuationSubring K} {x : K} (h : O.valuation x = 1) :
    x ∈ O ∧ x⁻¹ ∈ O := by
  refine ⟨(O.valuation_le_one_iff x).1 h.le, (O.valuation_le_one_iff _).1 ?_⟩
  rw [map_inv₀, h, inv_one]

theorem unit_implies_valuation_one_valuation_subalgebra_integral {O : ValuationSubring K} {x : K} (hx : x ≠ 0) (h1 : x ∈ O)
    (h2 : x⁻¹ ∈ O) : O.valuation x = 1 := by
  apply le_antisymm ((O.valuation_le_one_iff x).2 h1)
  have := (O.valuation_le_one_iff _).2 h2
  rwa [map_inv₀, inv_le_one₀ ((Valuation.pos_iff _).2 hx)] at this

theorem unit_smul_left_equiv {O : ValuationSubring K} {a b : K} (ha : a ∈ O) (hb : b ∈ O)
    (h : O.valuation (a * b) = 1) : O.valuation a = 1 := by
  obtain ⟨-, hi⟩ := valuation_one_implies_unit_valuation_subalgebra_integral h
  have hab : a * b ≠ 0 := by intro h0; rw [h0, map_zero] at h; exact zero_ne_one h
  have ha0 : a ≠ 0 := left_ne_zero_of_mul hab
  have corollary_Q : b ≠ 0 := right_ne_zero_of_mul hab
  refine unit_implies_valuation_one_valuation_subalgebra_integral ha0 ha ?_
  have : a⁻¹ = b * (a * b)⁻¹ := by field_simp
  rw [this]; exact mul_mem hb hi

theorem valuation_finite_prod_one_implies_factor_one {O : ValuationSubring K} {ι : Type} [Fintype ι] [DecidableEq ι] (f : ι → K)
    (hf : ∀ i, f i ∈ O) (h : O.valuation (∏ i, f i) = 1) (i : ι) : O.valuation (f i) = 1 := by
  rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ i)] at h
  exact unit_smul_left_equiv (hf i) (prod_mem fun j _ => hf j) h

theorem integral_element_in_valuation_ring_valuation_subalgebra_integral {O : ValuationSubring K} (p : Polynomial K) (hc : ∀ k, p.coeff k ∈ O)
    (hl : O.valuation p.leadingCoeff = 1) {x : K} (hx : p.eval x = 0) : x ∈ O := by
  by_contra h_x_ne_zero
  have frame_derivative_formula : 1 < O.valuation x := by
    rw [← not_le, O.valuation_le_one_iff]; exact h_x_ne_zero
  have htop : O.valuation (p.coeff p.natDegree * x ^ p.natDegree) =
      O.valuation x ^ p.natDegree := by
    rw [map_mul, map_pow, Polynomial.coeff_natDegree, hl, one_mul]
  have kernel_nonzero : O.valuation x ^ p.natDegree ≠ 0 :=
    pow_ne_zero _ (ne_of_gt (lt_trans zero_lt_one frame_derivative_formula))
  have ideal_restriction_norm_bound : O.valuation (∑ i ∈ Finset.range p.natDegree, p.coeff i * x ^ i) <
      O.valuation x ^ p.natDegree := by
    apply Valuation.map_sum_lt _ kernel_nonzero
    intro i hi
    rw [map_mul, map_pow]
    calc O.valuation (p.coeff i) * O.valuation x ^ i ≤ 1 * O.valuation x ^ i :=
          mul_le_mul_left ((O.valuation_le_one_iff _).2 (hc i)) _
      _ = O.valuation x ^ i := one_mul _
      _ < O.valuation x ^ p.natDegree := pow_lt_pow_right₀ frame_derivative_formula (Finset.mem_range.1 hi)
  rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ] at hx
  have := Valuation.map_add_eq_of_lt_right O.valuation (ideal_restriction_norm_bound.trans_eq htop.symm)
  rw [hx, htop, map_zero] at this
  exact kernel_nonzero this.symm

theorem multivar_integral_in_valuation_ring {n : ℕ} {O : ValuationSubring K} {τ : Fin n → K} (hO : rationals_and_elements_in_valuation_subring O τ)
    (Q : Polynomial (MvPolynomial (Fin n) ℤ)) {x : K}
    (hx : Q.eval₂ (aeval τ).toRingHom x = 0)
    (hl : O.valuation (aeval τ Q.leadingCoeff) = 1) : x ∈ O := by
  have hA : ∀ q : MvPolynomial (Fin n) ℤ, aeval τ q ∈ O :=
    fun q => aeval_fin_bot_in_adjoin (valuation_subring_to_subalgebra_valuation_subalgebra_integral O hO.1) τ (fun i => hO.2 i) q
  have h_last_bound : (aeval τ).toRingHom Q.leadingCoeff ≠ 0 := by
    intro h0; change aeval τ Q.leadingCoeff = 0 at h0
    rw [h0, map_zero] at hl; exact zero_ne_one hl
  refine integral_element_in_valuation_ring_valuation_subalgebra_integral (Q.map (aeval τ).toRingHom) (fun k => ?_) ?_ (by rwa [Polynomial.eval_map])
  · rw [Polynomial.coeff_map]; exact hA _
  · rw [Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero _ h_last_bound]; exact hl

theorem inverse_root_in_valuation_ring {n : ℕ} {O : ValuationSubring K} {τ : Fin n → K} (hO : rationals_and_elements_in_valuation_subring O τ)
    (Q : Polynomial (MvPolynomial (Fin n) ℤ)) {x : K} (hx0 : x ≠ 0)
    (hx : Q.eval₂ (aeval τ).toRingHom x = 0)
    (ht : O.valuation (aeval τ Q.trailingCoeff) = 1) : x⁻¹ ∈ O := by
  letI := invertibleOfNonzero hx0
  refine multivar_integral_in_valuation_ring hO Q.reverse ?_ (by rwa [Polynomial.reverse_leadingCoeff])
  rw [← invOf_eq_inv]; exact (Polynomial.eval₂_reverse_eq_zero_iff _ _ _).2 hx

theorem integral_element_in_valuation_ring_mv {n : ℕ} {O : ValuationSubring K} {τ : Fin n → K} (hO : rationals_and_elements_in_valuation_subring O τ)
    {x : K} (hx : IsIntegral (ring τ) x) : x ∈ O := by
  obtain ⟨p, hm, hp⟩ := hx
  have hle : ring τ ≤ valuation_subring_to_subalgebra_valuation_subalgebra_integral O hO.1 :=
    Algebra.adjoin_le (Set.range_subset_iff.2 fun i => hO.2 i)
  refine integral_element_in_valuation_ring_valuation_subalgebra_integral (p.map (algebraMap (ring τ) K)) (fun k => ?_) ?_
    (by rwa [Polynomial.eval_map])
  · rw [Polynomial.coeff_map]; exact hle (p.coeff k).2
  · rw [(hm.map _).leadingCoeff, map_one]

theorem aeval_option_decomposition_approximation_height_integral {n : ℕ} (τ : Fin n → K) (x : K) (R : MvPolynomial (Option (Fin n)) ℤ) :
    aeval (fun o : Option (Fin n) => o.elim x τ) R =
      (optionEquivLeft ℤ (Fin n) R).eval₂ (aeval τ).toRingHom x := by
  induction R using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C, optionEquivLeft_C, Polynomial.eval₂_C]
    simp
  | add p q hp hq => simp [hp, hq, Polynomial.eval₂_add]
  | mul_X p i hp =>
    cases i <;> simp [hp, optionEquivLeft_X_none, optionEquivLeft_X_some, Polynomial.eval₂_mul]

theorem derivative_of_poly_eval {n : ℕ} {O : ValuationSubring K} (D : Derivation ℚ K K) {τ : Fin n → K}
    (hA : ∀ q : MvPolynomial (Fin n) ℤ, D (aeval τ q) ∈ O) {θ : K} (hθ : θ ∈ O)
    (p : Polynomial (MvPolynomial (Fin n) ℤ)) :
    D (p.eval₂ (aeval τ).toRingHom θ) -
      (Polynomial.derivative p).eval₂ (aeval τ).toRingHom θ * D θ ∈ O := by
  refine Polynomial.induction_on' p (fun p q hp hq => ?_) (fun k a => ?_)
  · rw [Polynomial.eval₂_add, map_add, Polynomial.derivative_add, Polynomial.eval₂_add]
    convert add_mem hp hq using 1; ring
  · rw [Polynomial.eval₂_monomial, Polynomial.derivative_monomial, Polynomial.eval₂_monomial,
      Derivation.leibniz, Derivation.leibniz_pow]
    convert mul_mem (pow_mem hθ k) (hA a) using 1
    simp only [smul_eq_mul, nsmul_eq_mul, map_mul, map_natCast, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe]
    ring

theorem evaluation_divisibility_monotone {σ : Type} {g g' : ℕ} (h : g ≤ g') {y : σ → K} {x : K}
    (hx : bounded_dependence_with_constant g y x) : bounded_dependence_with_constant g' y x := by
  obtain ⟨H, h0, hb, hz⟩ := hx
  exact ⟨H, h0, (bounded_poly_closure_properties_holds (Option σ) (Option σ) g g' H H).1 h hb, hz⟩

theorem rel {n g : ℕ} {τ : Fin n → K} {x : K} (hx : bounded_dependence_with_constant g τ x) :
    ∃ Q : Polynomial (MvPolynomial (Fin n) ℤ), Q ≠ 0 ∧ Q.eval₂ (aeval τ).toRingHom x = 0 ∧
      bounded_height_number_field_structure g Q.leadingCoeff ∧ bounded_height_number_field_structure g Q.trailingCoeff := by
  obtain ⟨P, hP0, hPb, hPz⟩ := hx
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h_alg_independent_2, -⟩ :=
    bounded_poly_closure_properties_holds (Fin n) (Fin n) g g (0 : MvPolynomial (Fin n) ℤ) 0
  have hQ := h_alg_independent_2 P hPb
  refine ⟨optionEquivLeft ℤ (Fin n) P, ?_, ?_, hQ.2 _, hQ.2 _⟩
  · intro h; exact hP0 ((optionEquivLeft ℤ (Fin n)).injective (h.trans (map_zero _).symm))
  · rw [← aeval_option_decomposition_approximation_height_integral]; exact hPz

theorem derivative_coefficient_divisibility {n b : ℕ} {W : Polynomial (MvPolynomial (Fin n) ℤ)}
    (hW : bounded_univariate_poly_of_mv b W) :
    bounded_height_number_field_structure (2 * (2 * b) + 1) ((optionEquivLeft ℤ (Fin n)).symm (Polynomial.derivative W)) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, uniform_height_bound_for_large_k⟩ :=
    bounded_poly_closure_properties_holds (Fin n) (Fin n) (2 * b) (2 * b) (0 : MvPolynomial (Fin n) ℤ) 0
  apply uniform_height_bound_for_large_k
  rw [AlgEquiv.apply_symm_apply]
  refine ⟨(Polynomial.natDegree_derivative_le W).trans (le_trans (Nat.sub_le _ _) hW.1 |>.trans
    (by omega)), fun k => ?_⟩
  rw [Polynomial.coeff_derivative]
  by_cases hk : W.coeff (k + 1) = 0
  · rw [hk, zero_mul]; exact (bounded_poly_closure_properties_holds (Fin n) (Fin n) (2 * b) b 0 0).2.1
  have factorial_divisibility_preservation : k + 1 ≤ b := (Polynomial.le_natDegree_of_ne_zero hk).trans hW.1
  have hc : ((k : MvPolynomial (Fin n) ℤ) + 1) = C ((k : ℤ) + 1) := by simp
  obtain ⟨-, -, -, hC, -, -, hmul, -⟩ :=
    bounded_poly_closure_properties_holds (Fin n) (Fin n) b b (W.coeff (k + 1)) (C ((k : ℤ) + 1))
  rw [hc, two_mul]
  refine hmul (hW.2 _) (hC _ ?_)
  have : (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) := by push_cast; ring
  rw [this, Int.natAbs_natCast]
  exact factorial_divisibility_preservation.trans Nat.lt_two_pow_self.le

end main_result_251

theorem main_result_251 : lift_invariance := by
  classical
  intro hC G G' hL hS symplectic_faithful g d X hy
  obtain ⟨h_extra_48, h_intro_var_49, -⟩ := hS
  have hG := hL.1
  have hind : AlgebraicIndependent ℚ X.τ := X.basis.1
  have hn : X.n ≤ d + 2 := by
    have := Fintype.card_le_of_injective X.T (Function.Injective.of_comp (f := X.y) hind.injective)
    simpa using this
  have h_deformation : has_rational_expansion g X.τ := ⟨hind, hn.trans hy.1, d + 2, hy.1, X.y, hy.2, X.top⟩
  obtain ⟨θ, W, hgen, h_bound_99, hθ⟩ := symplectic_faithful g X.K X.n X.τ h_deformation
  let E : alg_indep_data_algebraic_independence_bounding := { K := X.K, τ := Fin X.n, y := X.τ, indep := hind }
  have hδ : ∀ a b, bounded_dependence_with_constant (G^[5] g) X.τ (X.y a - X.y b) := by
    intro a b
    have h1 := h_extra_48 E g (X.y b) (X.y a) (hy.2 b) (hy.2 a)
    have h2 := h_extra_48 E (G g) (X.y a) (-X.y b) (main_result_251.evaluation_divisibility_monotone
      (hG.le_iterate_self 1 g) (hy.2 a)) h1.2.2.1
    rw [sub_eq_add_neg]
    exact main_result_251.evaluation_divisibility_monotone (hG.lift_iterate_monotone (i := 2) (by norm_num) le_rfl) h2.1
  set c := eval_poly_at_point_lift_preservation_main_theorems X.τ θ W.derivative with h_c_def_4
  set P : MvPolynomial (Option (Fin X.n)) ℤ :=
    (optionEquivLeft ℤ (Fin X.n)).symm (Polynomial.derivative W) with h_p_def_4
  have hPc : aeval (fun o : Option (Fin X.n) => o.elim θ X.τ) P = c := by
    rw [main_result_251.aeval_option_decomposition_approximation_height_integral, h_p_def_4, AlgEquiv.apply_symm_apply]; rfl
  have comm_ge_two : 2 ≤ G^[1] g := le_trans (by omega) (hG.grows_at_least_b_plus_two g)
  have h4 : 2 * (2 * G g) + 1 ≤ G^[4] g := by
    have a1 : 2 * G g ≤ G^[2] g := hG.entropy_subadditive comm_ge_two le_rfl
    have a2 : 2 * (2 * G g) ≤ G^[3] g := hG.entropy_subadditive (hG.up comm_ge_two (by norm_num)) a1
    exact hG.c_plus_8_le_C a2 (hG.up (le_trans (by norm_num) comm_ge_two) (by norm_num))
  have hPb : bounded_height_number_field_structure (G^[4] g) P :=
    (bounded_poly_closure_properties_holds (Option (Fin X.n)) (Option (Fin X.n)) _ _ P P).1 h4
      (main_result_251.derivative_coefficient_divisibility h_bound_99)
  have hw : ∀ l, bounded_dependence_with_constant (G^[4] g) E.y ((fun o : Option (Fin X.n) => o.elim θ X.τ) l) := by
    intro l
    cases l with
    | none =>
      exact main_result_251.evaluation_divisibility_monotone (hG.lift_iterate_monotone (i := 1) (by norm_num) le_rfl) hθ
    | some i =>
      exact main_result_251.evaluation_divisibility_monotone (hG.lift_iterate_monotone (i := 2) (by norm_num) le_rfl)
        ((h_extra_48 E (G g) θ θ hθ hθ).2.2.2.2.1 i)
  have hcs : bounded_dependence_with_constant (G^[5] g) X.τ c := by
    have h1 : bounded_height_number_field_structure (G^[4] g) (1 : MvPolynomial (Option (Fin X.n)) ℤ) := by
      have := (bounded_poly_closure_properties_holds (Option (Fin X.n)) (Option (Fin X.n)) (G^[4] g) 0 P P).2.2.2.1 1
        (by simpa using Nat.one_le_two_pow)
      simpa using this
    have := (h_intro_var_49 E (G^[4] g) (Option (Fin X.n))).1 _ c hw
      ⟨P, 1, hPb, h1, by simp, by rw [map_one, one_mul, hPc]⟩
    exact main_result_251.evaluation_divisibility_monotone (le_of_eq (Function.iterate_succ_apply' G 4 g).symm) this
  let e : Option (Fin (d + 2) × Fin (d + 2)) → X.K :=
    fun o => o.elim c fun index_map_fin2_to_fin7 => X.y index_map_fin2_to_fin7.1 - X.y index_map_fin2_to_fin7.2
  have he : ∀ o, bounded_dependence_with_constant (G^[5] g) X.τ (e o) := by
    rintro (_ | ⟨a, b⟩)
    exacts [hcs, hδ a b]
  choose Q h_log_height_nonneg_2 hQe hQl h_matrix_eq_3 using fun o => main_result_251.rel (he o)
  refine ⟨∏ o, ((Q o).leadingCoeff * (Q o).trailingCoeff), ?_, ?_, ?_⟩
  · exact Finset.prod_ne_zero_iff.2 fun o _ => mul_ne_zero
      (Polynomial.leadingCoeff_ne_zero.2 (h_log_height_nonneg_2 o))
      (Polynomial.trailingCoeff_nonzero_iff_nonzero.2 (h_log_height_nonneg_2 o))
  · have hf : ∀ o ∈ (Finset.univ : Finset (Option (Fin (d + 2) × Fin (d + 2)))),
        bounded_height_number_field_structure (G^[5] g + G^[5] g) ((Q o).leadingCoeff * (Q o).trailingCoeff) := fun o _ =>
      (bounded_poly_closure_properties_holds (Fin X.n) (Fin X.n) (G^[5] g) (G^[5] g) _ _).2.2.2.2.2.2.1 (hQl o) (h_matrix_eq_3 o)
    have hp := ((bounded_poly_closure_properties_holds (Fin X.n) (Option (Fin (d + 2) × Fin (d + 2))) (G^[5] g + G^[5] g) 0
      (0 : MvPolynomial (Fin X.n) ℤ) 0).2.2.2.2.2.2.2.2.2.2.2.2.1 Finset.univ
      (fun o => (Q o).leadingCoeff * (Q o).trailingCoeff) hf).2
    refine (bounded_poly_closure_properties_holds (Fin X.n) (Fin X.n) _ _ _ (0 : MvPolynomial (Fin X.n) ℤ)).1 ?_ hp
    simp only [Finset.card_univ, Fintype.card_option, Fintype.card_prod, Fintype.card_fin]
    have bound_le_two_pow_threshold : d + 2 ≤ G^[5] g := hy.1.trans (hG.le_iterate_self 5 g)
    have poly_struct_invariance : (d + 2) * (d + 2) ≤ G^[6] g := hG.entropy_subadditive bound_le_two_pow_threshold bound_le_two_pow_threshold
    have p_adic_quotient_comp : (d + 2) * (d + 2) + 1 ≤ G^[7] g :=
      hG.c_plus_8_le_C poly_struct_invariance (hG.up (le_trans (by norm_num) comm_ge_two) (by norm_num))
    have main_classification_result : G^[5] g + G^[5] g ≤ G^[7] g := hG.up (hG.c_plus_8_le_C le_rfl le_rfl) (by norm_num)
    exact hL.le (hG.entropy_subadditive p_adic_quotient_comp main_classification_result) (by norm_num)
  intro O hO hH
  have hA : ∀ q : MvPolynomial (Fin X.n) ℤ, aeval X.τ q ∈ O :=
    fun q => main_result_251.aeval_fin_bot_in_adjoin (main_result_251.valuation_subring_to_subalgebra_valuation_subalgebra_integral O hO.1) X.τ (fun i => hO.2 i) q
  rw [map_prod] at hH
  have hu := main_result_251.valuation_finite_prod_one_implies_factor_one _ (fun o => hA _) hH
  have hunit : ∀ o, O.valuation (aeval X.τ (Q o).leadingCoeff) = 1 ∧
      O.valuation (aeval X.τ (Q o).trailingCoeff) = 1 := by
    intro o
    have h := hu o
    rw [map_mul] at h
    exact ⟨main_result_251.unit_smul_left_equiv (hA _) (hA _) h,
      main_result_251.unit_smul_left_equiv (hA _) (hA _) (by rwa [mul_comm] at h)⟩
  have hmem : ∀ o, e o ∈ O := fun o =>
    main_result_251.multivar_integral_in_valuation_ring hO (Q o) (hQe o) (hunit o).1
  have hinv : ∀ o, e o ≠ 0 → (e o)⁻¹ ∈ O := fun o h0 =>
    main_result_251.inverse_root_in_valuation_ring hO (Q o) h0 (hQe o) (hunit o).2
  have h_key_input : ∀ a, X.y a ∈ O := by
    intro a
    have := hmem (some (a, 0))
    simpa [e, X.zero] using this
  refine ⟨⟨⟨hO.1, h_key_input⟩, fun a b hab => ?_⟩, ?_⟩
  · have h0 : X.y a - X.y b ≠ 0 := sub_ne_zero.2 (X.injective.ne hab)
    exact main_result_251.unit_implies_valuation_one_valuation_subalgebra_integral h0 (hmem (some (a, b))) (hinv (some (a, b)) h0)
  have hc0 : c ≠ 0 := hgen.2.2.1
  have c_choice_2 : c ∈ O := hmem none
  have hci : c⁻¹ ∈ O := hinv none hc0
  intro x hx j
  let A := main_result_251.derivation_stabilizer_subalgebra O hO.1 (X.D j)
  have h_result_8 : ∀ i, X.τ i ∈ A := by
    intro i
    refine main_result_251.derivation_stabilizer_mem_iff.2 ⟨hO.2 i, ?_⟩
    have h := X.dual j i
    split_ifs at h
    · erw [h]; exact one_mem O
    · erw [h]; exact zero_mem O
  have h_a_le_bound : ∀ q : MvPolynomial (Fin X.n) ℤ, aeval X.τ q ∈ A :=
    fun q => main_result_251.aeval_fin_bot_in_adjoin A X.τ h_result_8 q
  have h_theta_in_o : θ ∈ O := main_result_251.multivar_integral_in_valuation_ring hO W hgen.2.1 (by
    rw [hgen.1.leadingCoeff, map_one, map_one])
  have homogeneous_poly_deriv_at_zero := main_result_251.derivative_of_poly_eval (X.D j) (fun q => (h_a_le_bound q).2) h_theta_in_o W
  have h_w_nonneg : W.eval₂ (aeval X.τ).toRingHom θ = 0 := hgen.2.1
  rw [h_w_nonneg, map_zero, zero_sub, neg_mem_iff] at homogeneous_poly_deriv_at_zero
  have theta_le_ssup : θ ∈ A := by
    refine main_result_251.derivation_stabilizer_mem_iff.2 ⟨h_theta_in_o, ?_⟩
    have h_aeval_eq_14 : c * X.D j θ ∈ O := homogeneous_poly_deriv_at_zero
    have := mul_mem hci h_aeval_eq_14
    rwa [← mul_assoc, inv_mul_cancel₀ hc0, one_mul] at this
  have hadj : Algebra.adjoin ℚ (insert θ (Set.range X.τ)) ≤ A :=
    Algebra.adjoin_le (Set.insert_subset theta_le_ssup (Set.range_subset_iff.2 h_result_8))
  have hcx := main_result_251.derivation_stabilizer_mem_iff.1 (hadj (hC X.K X.n X.τ θ W hind hgen x hx))
  have hermitian_matrix_eq : c ∈ A := by
    rw [← hPc]
    refine main_result_251.aeval_fin_bot_in_adjoin A _ ?_ P
    rintro (_ | i)
    exacts [theta_le_ssup, h_result_8 i]
  have h_x_ne_zero : x ∈ O := main_result_251.integral_element_in_valuation_ring_mv hO hx
  have h2 := hcx.2
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at h2
  have h3 : c * X.D j x ∈ O := by
    have := sub_mem h2 (mul_mem h_x_ne_zero (main_result_251.derivation_stabilizer_mem_iff.1 hermitian_matrix_eq).2)
    rwa [add_sub_cancel_right] at this
  have := mul_mem hci h3
  rwa [← mul_assoc, inv_mul_cancel₀ hc0, one_mul] at this

end bounded_height_framework.height_bound_conjectures_2.reduction_axioms
