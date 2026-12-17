import Mathlib
import Proofs.hecke_zero_set_factorization

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace abc_analytic_foundation.C.valuation_group_identities

open Polynomial

noncomputable section

variable {r : ℕ}

theorem scaled_polynomial_representation (t : Fin r → ℂ) (S : Finset (nonzero_divisor_bounded_evaluation t)) :
    ∃ hq : MvPolynomial (Fin r) ℚ, MvPolynomial.aeval t hq ≠ 0 ∧
      ∀ c ∈ S, ∃ p : MvPolynomial (Fin r) ℚ,
        (c : ℂ) * MvPolynomial.aeval t hq = MvPolynomial.aeval t p := by
  have key : ∀ c : nonzero_divisor_bounded_evaluation t, ∃ project_to_tail : MvPolynomial (Fin r) ℚ × MvPolynomial (Fin r) ℚ,
      MvPolynomial.aeval t project_to_tail.2 ≠ 0 ∧
        (c : ℂ) * MvPolynomial.aeval t project_to_tail.2 = MvPolynomial.aeval t project_to_tail.1 := by
    intro c
    have hc := c.2
    change (c : ℂ) ∈ IntermediateField.adjoin ℚ (Set.range t) at hc
    rw [IntermediateField.mem_adjoin_iff_div] at hc
    obtain ⟨u, hu, v, ratio_le_sum_cross, huv⟩ := hc
    rw [Algebra.adjoin_range_eq_range_aeval] at hu ratio_le_sum_cross
    obtain ⟨p, rfl⟩ := (AlgHom.mem_range _).1 hu
    obtain ⟨q, rfl⟩ := (AlgHom.mem_range _).1 ratio_le_sum_cross
    by_cases zero_character_bounded_denominator : MvPolynomial.aeval t q = 0
    · exact ⟨(0, 1), by simp, by simp [huv, zero_character_bounded_denominator]⟩
    · exact ⟨(p, q), zero_character_bounded_denominator, by rw [huv]; exact div_mul_cancel₀ _ zero_character_bounded_denominator⟩
  choose project_to_tail hpq using key
  refine ⟨∏ c ∈ S, (project_to_tail c).2, ?_, ?_⟩
  · rw [map_prod]
    exact Finset.prod_ne_zero_iff.2 fun c _ => (hpq c).1
  · intro c hc
    obtain ⟨e, he⟩ : (project_to_tail c).2 ∣ ∏ c ∈ S, (project_to_tail c).2 := Finset.dvd_prod_of_mem _ hc
    refine ⟨(project_to_tail c).1 * e, ?_⟩
    rw [he, map_mul, map_mul, ← mul_assoc, (hpq c).2]

theorem bounded_point_existence (t : Fin r → ℂ) (hq : MvPolynomial (Fin r) ℚ)
    (h0 : MvPolynomial.aeval t hq ≠ 0) : ∃ a : Fin r → ℚ, MvPolynomial.eval a hq ≠ 0 := by
  by_contra kernel_nonzero
  push Not at kernel_nonzero
  have h1 : hq = 0 := MvPolynomial.funext fun a => by simp [kernel_nonzero a]
  exact h0 (by simp [h1])

theorem ev_rational_map (a : Fin r → ℚ) (p : MvPolynomial (Fin r) ℚ) :
    MvPolynomial.aeval (fun i => ((a i : ℚ) : algebraic_closure_Q_galois_stabilizer_arithmetic)) p = algebraMap ℚ algebraic_closure_Q_galois_stabilizer_arithmetic (MvPolynomial.eval a p) := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval, MvPolynomial.coe_eval₂Hom,
    MvPolynomial.eval₂_comp_left]
  congr 1

instance complex_is_algebraic_over_rat : Algebra.IsAlgebraic ℚ algebraic_closure_Q_galois_stabilizer_arithmetic := algebraicClosure.isAlgebraic ℚ ℂ

theorem algebraic_independent_transfer_rational_specialization_and_algebraic_independence (t : Fin r → ℂ) (ht : AlgebraicIndependent ℚ t) : AlgebraicIndependent algebraic_closure_Q_galois_stabilizer_arithmetic t :=
  ht.extendScalars algebraic_closure_Q_galois_stabilizer_arithmetic

theorem index_type_constructor (t : Fin r → ℂ) (product_valuation_bound_relation_valuation_construction : AlgebraicIndependent algebraic_closure_Q_galois_stabilizer_arithmetic t) (hq : MvPolynomial (Fin r) ℚ)
    (a : Fin r → ℚ) (height_of_finite_family_nonneg : MvPolynomial.aeval t hq ≠ 0) (ha0 : MvPolynomial.eval a hq ≠ 0)
    {n : ℕ} (z : Fin n → ℂ) (f : Fin n → (nonzero_divisor_bounded_evaluation t)[X]) (h_nat_degree_bound_3 : ∀ j, (f j).Monic)
    (bounded_integral_power_and_root : ∀ j, aeval (z j) (f j) = 0)
    (h_deg : ∀ j k, ∃ p : MvPolynomial (Fin r) ℚ,
      ((f j).coeff k : ℂ) * MvPolynomial.aeval t hq = MvPolynomial.aeval t p) :
    ∃ z' : Fin n → algebraic_closure_Q_galois_stabilizer_arithmetic, (∀ j, ∃ g : ℚ[X], g.Monic ∧ g.natDegree = (f j).natDegree ∧
        aeval (z' j : ℂ) g = 0) ∧
      ∀ P : MvPolynomial (Fin r ⊕ Fin n) algebraic_closure_Q_galois_stabilizer_arithmetic, MvPolynomial.aeval (Sum.elim t z) P = 0 →
        MvPolynomial.aeval (Sum.elim (fun i => ((a i : ℚ) : ℂ)) (fun j => (z' j : ℂ))) P = 0 := by
  classical
  set h : MvPolynomial (Fin r) algebraic_closure_Q_galois_stabilizer_arithmetic := MvPolynomial.map (algebraMap ℚ algebraic_closure_Q_galois_stabilizer_arithmetic) hq with h_def
  let M : Submonoid (MvPolynomial (Fin r) algebraic_closure_Q_galois_stabilizer_arithmetic) := Submonoid.powers h
  let L := Localization M
  let seq_q_param_toM : MvPolynomial (Fin r) algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ :=
    (MvPolynomial.aeval t : MvPolynomial (Fin r) algebraic_closure_Q_galois_stabilizer_arithmetic →ₐ[algebraic_closure_Q_galois_stabilizer_arithmetic] ℂ).toRingHom
  let bound_q_P : MvPolynomial (Fin r) algebraic_closure_Q_galois_stabilizer_arithmetic →+* algebraic_closure_Q_galois_stabilizer_arithmetic :=
    (MvPolynomial.aeval (fun i => ((a i : ℚ) : algebraic_closure_Q_galois_stabilizer_arithmetic)) : MvPolynomial (Fin r) algebraic_closure_Q_galois_stabilizer_arithmetic →ₐ[algebraic_closure_Q_galois_stabilizer_arithmetic] algebraic_closure_Q_galois_stabilizer_arithmetic).toRingHom
  have aeval_map_eq : seq_q_param_toM h = MvPolynomial.aeval t hq := MvPolynomial.aeval_map_algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic t hq
  have h_mv_poly_prop_3 : ∀ p : MvPolynomial (Fin r) ℚ,
      seq_q_param_toM (MvPolynomial.map (algebraMap ℚ algebraic_closure_Q_galois_stabilizer_arithmetic) p) = MvPolynomial.aeval t p :=
    fun p => MvPolynomial.aeval_map_algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic t p
  have h_poly_property : ∀ p : MvPolynomial (Fin r) ℚ,
      bound_q_P (MvPolynomial.map (algebraMap ℚ algebraic_closure_Q_galois_stabilizer_arithmetic) p) = algebraMap ℚ algebraic_closure_Q_galois_stabilizer_arithmetic (MvPolynomial.eval a p) := by
    intro p
    change MvPolynomial.aeval _ (MvPolynomial.map (algebraMap ℚ algebraic_closure_Q_galois_stabilizer_arithmetic) p) = _
    rw [MvPolynomial.aeval_map_algebraMap, ev_rational_map]
  have bound_q_nonzero : bound_q_P h ≠ 0 := by
    rw [h_def, h_poly_property]
    exact (_root_.map_ne_zero _).2 ha0
  have h_injective_2 : Function.Injective seq_q_param_toM := product_valuation_bound_relation_valuation_construction
  have hu_basis : ∀ y : M, IsUnit (seq_q_param_toM y) := by
    rintro ⟨y, k, rfl⟩
    simp only [map_pow]
    exact (isUnit_iff_ne_zero.2 (aeval_map_eq ▸ height_of_finite_family_nonneg)).pow k
  have h_u_leq_abs_a : ∀ y : M, IsUnit (bound_q_P y) := by
    rintro ⟨y, k, rfl⟩
    simp only [map_pow]
    exact (isUnit_iff_ne_zero.2 bound_q_nonzero).pow k
  let ι : L →+* ℂ := IsLocalization.lift hu_basis
  let φ : L →+* algebraic_closure_Q_galois_stabilizer_arithmetic := IsLocalization.lift h_u_leq_abs_a
  have hι : ∀ p, ι (algebraMap (MvPolynomial (Fin r) algebraic_closure_Q_galois_stabilizer_arithmetic) L p) = seq_q_param_toM p := IsLocalization.lift_eq hu_basis
  have hφ : ∀ p, φ (algebraMap (MvPolynomial (Fin r) algebraic_closure_Q_galois_stabilizer_arithmetic) L p) = bound_q_P p := IsLocalization.lift_eq h_u_leq_abs_a
  have iota_injective : Function.Injective ι := by
    refine (IsLocalization.lift_injective_iff hu_basis).2 fun p q => ⟨fun e => ?_, fun e => ?_⟩
    · have e2 := congrArg ι e
      rwa [hι, hι] at e2
    · rw [h_injective_2 e]
  letI : Algebra L ℂ := ι.toAlgebra
  have hlift : ∀ j, ∃ q : L[X], q.Monic ∧ q.natDegree = (f j).natDegree ∧
      q.map ι = (f j).map (algebraMap (nonzero_divisor_bounded_evaluation t) ℂ) ∧
      ∀ k, ∃ p : MvPolynomial (Fin r) ℚ,
        q.coeff k * algebraMap (MvPolynomial (Fin r) algebraic_closure_Q_galois_stabilizer_arithmetic) L h = algebraMap (MvPolynomial (Fin r) algebraic_closure_Q_galois_stabilizer_arithmetic) L (MvPolynomial.map (algebraMap ℚ algebraic_closure_Q_galois_stabilizer_arithmetic) p) := by
    intro j
    have hl : (f j).map (algebraMap (nonzero_divisor_bounded_evaluation t) ℂ) ∈ Polynomial.lifts ι := by
      rw [Polynomial.lifts_iff_coeff_lifts]
      intro k
      obtain ⟨p, hp⟩ := h_deg j k
      refine ⟨IsLocalization.mk' L (MvPolynomial.map (algebraMap ℚ algebraic_closure_Q_galois_stabilizer_arithmetic) p) (⟨h, Submonoid.mem_powers h⟩ : M), ?_⟩
      have e1 := congrArg ι (IsLocalization.mk'_spec L (MvPolynomial.map (algebraMap ℚ algebraic_closure_Q_galois_stabilizer_arithmetic) p)
        (⟨h, Submonoid.mem_powers h⟩ : M))
      simp only [map_mul, hι, h_mv_poly_prop_3, aeval_map_eq] at e1
      rw [← hp] at e1
      rw [coeff_map]
      exact mul_right_cancel₀ height_of_finite_family_nonneg e1
    obtain ⟨q, hqm, h_fourth_component_4, q_exists_2⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hl ((h_nat_degree_bound_3 j).map _)
    refine ⟨q, q_exists_2, by rw [h_fourth_component_4, (h_nat_degree_bound_3 j).natDegree_map], hqm, fun k => ?_⟩
    obtain ⟨p, hp⟩ := h_deg j k
    refine ⟨p, iota_injective ?_⟩
    simp only [map_mul, hι, h_mv_poly_prop_3, aeval_map_eq]
    rw [← hp, ← coeff_map, hqm, coeff_map]
    rfl
  choose qs q_exists_2 hq_bound h_lifts_degree h_q_bound_9 using hlift
  have hint : ∀ j, IsIntegral L (z j) := by
    intro j
    refine ⟨qs j, q_exists_2 j, ?_⟩
    change eval₂ ι (z j) (qs j) = 0
    rw [← eval_map, h_lifts_degree j, eval_map, ← aeval_def]
    exact bounded_integral_power_and_root j
  let A : Subalgebra L ℂ := Algebra.adjoin L (Set.range z)
  haveI : Algebra.IsIntegral L A := Algebra.IsIntegral.adjoin (by rintro _ ⟨j, rfl⟩; exact hint j)
  have algebra_map_injective_4 : Function.Injective (algebraMap L A) := fun l l' e =>
    iota_injective (congrArg Subtype.val e)
  have phi_comp_i_eq_s : Function.Surjective φ := fun q => ⟨algebraMap (MvPolynomial (Fin r) algebraic_closure_Q_galois_stabilizer_arithmetic) L (MvPolynomial.C q), by
    rw [hφ]; simp [bound_q_P]⟩
  haveI hmax : (RingHom.ker φ).IsMaximal := RingHom.ker_isMaximal_of_surjective φ phi_comp_i_eq_s
  obtain ⟨Q, h_q_maximal_2, hQ⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := A) (RingHom.ker φ)
    (by rw [(RingHom.injective_iff_ker_eq_bot _).1 algebra_map_injective_4]; exact bot_le)
  haveI := h_q_maximal_2
  let box_theta_transform : algebraic_closure_Q_galois_stabilizer_arithmetic →+* L := (algebraMap (MvPolynomial (Fin r) algebraic_closure_Q_galois_stabilizer_arithmetic) L).comp MvPolynomial.C
  have hφc : ∀ q, φ (box_theta_transform q) = q := fun q => by
    change φ (algebraMap (MvPolynomial (Fin r) algebraic_closure_Q_galois_stabilizer_arithmetic) L (MvPolynomial.C q)) = q
    rw [hφ]; simp [bound_q_P]
  let ψ : algebraic_closure_Q_galois_stabilizer_arithmetic →+* A ⧸ Q := (Ideal.Quotient.mk Q).comp ((algebraMap L A).comp box_theta_transform)
  have h_quotient_lift : ∀ l : L, Ideal.Quotient.mk Q (algebraMap L A l) = ψ (φ l) := by
    intro l
    change _ = Ideal.Quotient.mk Q (algebraMap L A (box_theta_transform (φ l)))
    rw [Ideal.Quotient.eq, ← map_sub, ← Ideal.mem_comap, ← Ideal.under_def, hQ, RingHom.mem_ker, map_sub, hφc, sub_self]
  letI : Algebra algebraic_closure_Q_galois_stabilizer_arithmetic (A ⧸ Q) := ψ.toAlgebra
  haveI : Algebra.IsIntegral algebraic_closure_Q_galois_stabilizer_arithmetic (A ⧸ Q) := ⟨fun u => by
    obtain ⟨v, rfl⟩ := Ideal.Quotient.mk_surjective u
    obtain ⟨p, hp, h_selector_def⟩ := Algebra.IsIntegral.isIntegral (R := L) v
    refine ⟨p.map φ, hp.map φ, ?_⟩
    have hc : (algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic (A ⧸ Q)).comp φ = (Ideal.Quotient.mk Q).comp (algebraMap L A) :=
      RingHom.ext fun l => (h_quotient_lift l).symm
    rw [eval₂_map, hc, ← hom_eval₂, h_selector_def, map_zero]⟩
  have hbij : Function.Bijective ψ := IsAlgClosed.algebraMap_bijective_of_isIntegral (k := algebraic_closure_Q_galois_stabilizer_arithmetic)
  let e := RingEquiv.ofBijective ψ hbij
  let s : A →+* algebraic_closure_Q_galois_stabilizer_arithmetic := e.symm.toRingHom.comp (Ideal.Quotient.mk Q)
  have hs : ∀ u, ψ (s u) = Ideal.Quotient.mk Q u := fun u => e.apply_symm_apply _
  have hsL : ∀ l, s (algebraMap L A l) = φ l := fun l => hbij.1 (by rw [hs, h_quotient_lift])
  let restricted_product_properties_main : Fin n → A := fun j => ⟨z j, Algebra.subset_adjoin ⟨j, rfl⟩⟩
  refine ⟨fun j => s (restricted_product_properties_main j), fun j => ?_, fun P hP => ?_⟩
  ·
    have norm_nonneg_z : aeval (restricted_product_properties_main j) (qs j) = 0 := by
      apply Subtype.val_injective
      change A.val (aeval (restricted_product_properties_main j) (qs j)) = 0
      rw [← aeval_algHom_apply]
      change eval₂ ι (z j) (qs j) = 0
      rw [← eval_map, h_lifts_degree j, eval_map, ← aeval_def]
      exact bounded_integral_power_and_root j
    have coordinate_satisfies_H : ((qs j).map φ).eval (s (restricted_product_properties_main j)) = 0 := by
      have phi_preserves_sum_condition := congrArg s norm_nonneg_z
      rw [map_zero, aeval_def, hom_eval₂, show s.comp (algebraMap L A) = φ from RingHom.ext hsL] at phi_preserves_sum_condition
      rw [eval_map]
      exact phi_preserves_sum_condition
    have hl : (qs j).map φ ∈ Polynomial.lifts (algebraMap ℚ algebraic_closure_Q_galois_stabilizer_arithmetic) := by
      rw [Polynomial.lifts_iff_coeff_lifts]
      intro k
      obtain ⟨p, hp⟩ := h_q_bound_9 j k
      have e1 := congrArg φ hp
      simp only [map_mul, hφ, h_def, h_poly_property] at e1
      refine ⟨MvPolynomial.eval a p / MvPolynomial.eval a hq, ?_⟩
      rw [coeff_map, map_div₀, ← e1, mul_div_cancel_right₀ _ ((_root_.map_ne_zero _).2 ha0)]
    obtain ⟨g, hgm, hgd, h_degree_2⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hl ((q_exists_2 j).map φ)
    refine ⟨g, h_degree_2, by rw [hgd, (q_exists_2 j).natDegree_map, hq_bound j], ?_⟩
    rw [show ((s (restricted_product_properties_main j) : algebraic_closure_Q_galois_stabilizer_arithmetic) : ℂ) = algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic ℂ (s (restricted_product_properties_main j)) from rfl, aeval_algebraMap_apply,
      aeval_def, ← eval_map, hgm, coordinate_satisfies_H, map_zero]
  ·
    let combined_param : algebraic_closure_Q_galois_stabilizer_arithmetic →+* A := (algebraMap L A).comp box_theta_transform
    let v : Fin r ⊕ Fin n → A :=
      Sum.elim (fun i => algebraMap L A (algebraMap (MvPolynomial (Fin r) algebraic_closure_Q_galois_stabilizer_arithmetic) L (MvPolynomial.X i))) restricted_product_properties_main
    have e0 : MvPolynomial.eval₂ combined_param v P = 0 := by
      apply Subtype.val_injective
      change A.val.toRingHom (MvPolynomial.eval₂ combined_param v P) = 0
      rw [MvPolynomial.eval₂_comp_left, ← hP, MvPolynomial.aeval_def]
      congr 1
      · ext q
        change ι (algebraMap (MvPolynomial (Fin r) algebraic_closure_Q_galois_stabilizer_arithmetic) L (MvPolynomial.C q)) = _
        rw [hι]
        simp [seq_q_param_toM]
      · funext i
        cases i with
        | inl i =>
          change ι (algebraMap (MvPolynomial (Fin r) algebraic_closure_Q_galois_stabilizer_arithmetic) L (MvPolynomial.X i)) = _
          rw [hι]
          simp [seq_q_param_toM]
        | inr j => rfl
    have e1 := congrArg s e0
    rw [MvPolynomial.eval₂_comp_left, map_zero] at e1
    have aeval_homogeneous_scalar_mul_polynomial_kernel_quotient : s.comp combined_param = RingHom.id algebraic_closure_Q_galois_stabilizer_arithmetic := RingHom.ext fun q => by
      change s (algebraMap L A (box_theta_transform q)) = q
      rw [hsL, hφc]
    rw [aeval_homogeneous_scalar_mul_polynomial_kernel_quotient] at e1
    have e2 := congrArg (algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic ℂ) e1
    rw [MvPolynomial.eval₂_comp_left, map_zero] at e2
    rw [← e2, MvPolynomial.aeval_def]
    congr 1
    funext i
    cases i with
    | inl i =>
      change ((a i : ℚ) : ℂ) = algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic ℂ (s (algebraMap L A (algebraMap (MvPolynomial (Fin r) algebraic_closure_Q_galois_stabilizer_arithmetic) L (MvPolynomial.X i))))
      rw [hsL, hφ]
      simp [bound_q_P]
    | inr j => rfl

def invertibility_polynomial (r : ℕ) (b : ℚ[X]) : MvPolynomial (Fin r ⊕ Fin 3) algebraic_closure_Q_galois_stabilizer_arithmetic :=
  Polynomial.aeval (MvPolynomial.X (Sum.inr 0)) (b.map (algebraMap ℚ algebraic_closure_Q_galois_stabilizer_arithmetic)) *
    MvPolynomial.X (Sum.inr 2) - 1

theorem invertibility_polynomial_eval (b : ℚ[X]) (v : Fin r ⊕ Fin 3 → ℂ) :
    MvPolynomial.aeval v (invertibility_polynomial r b) = aeval (v (Sum.inr 0)) b * v (Sum.inr 2) - 1 := by
  rw [invertibility_polynomial, map_sub, map_mul, map_one, MvPolynomial.aeval_X, ← Polynomial.aeval_algHom_apply,
    MvPolynomial.aeval_X, Polynomial.aeval_map_algebraMap]

end

end abc_analytic_foundation.C.valuation_group_identities

namespace abc_analytic_foundation.C

open Polynomial

theorem small_height_null_vector_main : small_height_null_vector := by
  intro r t ht m x y hx hy hdx hdy b hb
  classical
  have product_valuation_bound_relation_valuation_construction := valuation_group_identities.algebraic_independent_transfer_rational_specialization_and_algebraic_independence t ht
  set w : ℂ := (aeval x b)⁻¹ with h_w_def
  have hxi : IsIntegral (nonzero_divisor_bounded_evaluation t) x := hx.isIntegral
  have hβ : IsAlgebraic (nonzero_divisor_bounded_evaluation t) (aeval x b) := by
    rw [← Polynomial.aeval_map_algebraMap (nonzero_divisor_bounded_evaluation t)]
    exact (adjoin_le_integralClosure hxi (Polynomial.aeval_mem_adjoin_singleton _ x)).isAlgebraic
  have hw : IsAlgebraic (nonzero_divisor_bounded_evaluation t) w := hβ.inv
  let z : Fin 3 → ℂ := ![x, y, w]
  have hz : ∀ j, IsIntegral (nonzero_divisor_bounded_evaluation t) (z j) := by
    intro j
    fin_cases j
    · exact hxi
    · exact hy.isIntegral
    · exact hw.isIntegral
  let f : Fin 3 → (nonzero_divisor_bounded_evaluation t)[X] := fun j => minpoly (nonzero_divisor_bounded_evaluation t) (z j)
  obtain ⟨hq, height_of_finite_family_nonneg, hS⟩ := valuation_group_identities.scaled_polynomial_representation t
    (Finset.univ.biUnion fun j => (Finset.range ((f j).natDegree + 1)).image (f j).coeff)
  obtain ⟨a, ha0⟩ := valuation_group_identities.bounded_point_existence t hq height_of_finite_family_nonneg
  have h_deg : ∀ j k, ∃ p : MvPolynomial (Fin r) ℚ,
      ((f j).coeff k : ℂ) * MvPolynomial.aeval t hq = MvPolynomial.aeval t p := by
    intro j k
    by_cases hk : k ≤ (f j).natDegree
    · exact hS _ (Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _,
        Finset.mem_image.2 ⟨k, Finset.mem_range.2 (Nat.lt_succ_of_le hk), rfl⟩⟩)
    · refine ⟨0, ?_⟩
      rw [coeff_eq_zero_of_natDegree_lt (not_le.1 hk)]
      simp
  obtain ⟨z', total_coeff_degree, hP⟩ := valuation_group_identities.index_type_constructor t product_valuation_bound_relation_valuation_construction hq a height_of_finite_family_nonneg ha0 z f
    (fun j => minpoly.monic (hz j)) (fun j => minpoly.aeval _ _) h_deg
  have h_deriv_degree_le : ∀ j, (minpoly ℚ (z' j : ℂ)).natDegree ≤ (f j).natDegree := by
    intro j
    obtain ⟨g, h_degree_2, hgd, hg0⟩ := total_coeff_degree j
    rw [← hgd]
    exact natDegree_le_natDegree (minpoly.min ℚ _ h_degree_2 hg0)
  refine ⟨a, z' 0, z' 1, ?_, (h_deriv_degree_le 0).trans hdx, (h_deriv_degree_le 1).trans hdy, fun P hP0 => ?_⟩
  · intro corollary_Q
    have e := hP (valuation_group_identities.invertibility_polynomial r b) (by
      rw [valuation_group_identities.invertibility_polynomial_eval]
      simp [z, w, hb])
    rw [valuation_group_identities.invertibility_polynomial_eval] at e
    simp [corollary_Q] at e
  · have ratio_le_sum_cross : Sum.elim t z ∘ Sum.map id Fin.castSucc = Sum.elim t ![x, y] := by
      funext i
      rcases i with i | i
      · rfl
      · fin_cases i <;> rfl
    have hv' : (Sum.elim (fun i => ((a i : ℚ) : ℂ)) fun j => (z' j : ℂ)) ∘ Sum.map id Fin.castSucc =
        Sum.elim (fun i => ((a i : ℚ) : ℂ)) ![(z' 0 : ℂ), (z' 1 : ℂ)] := by
      funext i
      rcases i with i | i
      · rfl
      · fin_cases i <;> rfl
    have e := hP (MvPolynomial.rename (Sum.map id Fin.castSucc) P)
      (by rw [MvPolynomial.aeval_rename, ratio_le_sum_cross]; exact hP0)
    rwa [MvPolynomial.aeval_rename, hv'] at e

theorem namespace_C_degree_bound_result : degree_bound_over_adjoin := gamma_extension_implies_degree_bound small_height_null_vector_main

end abc_analytic_foundation.C
