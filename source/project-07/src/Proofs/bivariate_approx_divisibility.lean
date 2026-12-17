module
public import Proofs.diophantine_height_bounds

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.diophantine_counting_height_bounds
open Polynomial IntermediateField valuation_height_bounds_4.heights_valuations_kahler

namespace approximation_and_divisibility

theorem aeval_aeval_eval2_eq {K : Type} [Field K] [Algebra ℚ K] (x y : K) (p : ℚ[X][X]) :
    aevalAeval x y p = eval₂ (aeval x).toRingHom y p := by
  have h : ((aevalAeval x y : ℚ[X][X] →ₐ[ℚ] K) : ℚ[X][X] →+* K) = eval₂RingHom (aeval x).toRingHom y :=
    Polynomial.ringHom_ext (fun a => by simp) (by simp)
  exact DFunLike.congr_fun h p

theorem monic_divisibility_from_root {K : Type} [Field K] [Algebra ℚ K] {P Q : ℚ[X][X]} {x y : K}
    (hP : P.Monic) (hm : entropy_axioms_full P x y) (hQ : aevalAeval x y Q = 0) : Q %ₘ P = 0 := by
  have bounded_integral_power_and_root : aevalAeval x y P = 0 := by rw [aeval_aeval_eval2_eq]; exact hm.root
  have hR : aevalAeval x y (Q %ₘ P) = 0 := by
    have h := congrArg (aevalAeval x y) (modByMonic_add_div Q P)
    rw [map_add, map_mul, bounded_integral_power_and_root, zero_mul, add_zero, hQ] at h
    exact h
  have hP1 : P ≠ 1 := fun h => by simpa [h] using hm.natDegree_pos
  have hlt := natDegree_modByMonic_lt Q hP hP1
  by_contra kernel_nonzero
  let φ : ℚ[X] →+* ℚ⟮x⟯ := eval₂RingHom (algebraMap ℚ ℚ⟮x⟯) (AdjoinSimple.gen ℚ x)
  have h_phi_eval_eq : ∀ p, algebraMap ℚ⟮x⟯ K (φ p) = aeval x p := fun p => by
    rw [coe_eval₂RingHom, hom_eval₂, AdjoinSimple.algebraMap_gen, aeval_def,
      RingHom.ext_rat ((algebraMap ℚ⟮x⟯ K).comp (algebraMap ℚ ℚ⟮x⟯)) (algebraMap ℚ K)]
  have hφ : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    by_contra h0
    exact hm.transcendental ⟨p, h0, by rw [← h_phi_eval_eq, hp, map_zero]⟩
  have hfin : FiniteDimensional ℚ⟮x⟯ K :=
    Module.finite_of_finrank_pos (hm.natDegree_eq ▸ hm.natDegree_pos)
  have hy : aeval y ((Q %ₘ P).map φ) = 0 := by
    rw [aeval_def, eval₂_map, show (algebraMap ℚ⟮x⟯ K).comp φ = (aeval x).toRingHom from RingHom.ext h_phi_eval_eq,
      ← aeval_aeval_eval2_eq, hR]
  have hne' : (Q %ₘ P).map φ ≠ 0 := (Polynomial.map_ne_zero_iff hφ).2 kernel_nonzero
  have total_coeff_degree := natDegree_le_natDegree (minpoly.degree_le_of_ne_zero ℚ⟮x⟯ y hne' hy)
  have htop : ℚ⟮x⟯⟮y⟯ = ⊤ := by
    have hq : ∀ q : ℚ, algebraMap ℚ K q ∈ (ℚ⟮x⟯⟮y⟯).toSubfield := fun q =>
      IntermediateField.algebraMap_mem ℚ⟮x⟯⟮y⟯ (⟨algebraMap ℚ K q, IntermediateField.algebraMap_mem ℚ⟮x⟯ q⟩ : ℚ⟮x⟯)
    have hle : ℚ⟮x, y⟯ ≤ (ℚ⟮x⟯⟮y⟯).toSubfield.toIntermediateField hq := by
      have hx : x ∈ ℚ⟮x⟯⟮y⟯ := by
        rw [← AdjoinSimple.algebraMap_gen ℚ x]
        exact IntermediateField.algebraMap_mem ℚ⟮x⟯⟮y⟯ _
      have hy' : y ∈ ℚ⟮x⟯⟮y⟯ := mem_adjoin_simple_self _ _
      exact adjoin_le_iff.2 (Set.insert_subset_iff.2 ⟨hx, Set.singleton_subset_iff.2 hy'⟩)
    rw [hm.adjoin_eq] at hle
    exact eq_top_iff.2 fun z _ => hle (mem_top (x := z))
  have hfr : Module.finrank ℚ⟮x⟯ K = (minpoly ℚ⟮x⟯ y).natDegree := by
    rw [← adjoin.finrank (IsIntegral.of_finite ℚ⟮x⟯ y), htop, finrank_top']
  have h2 : ((Q %ₘ P).map φ).natDegree ≤ (Q %ₘ P).natDegree := natDegree_map_le
  have h3 := hm.natDegree_eq
  omega

theorem vf_level_m_submodule_bound {K : Type} [Field K] [Algebra ℚ K] {ι : K →ₐ[ℚ] LaurentSeries ℚ} {x y f : K} {x₀ y₀ : ℚ}
    (hb : hensel_lift_condition_diophantine_counting_height_bounds ι x y x₀ y₀) (hf : valuation_ring_order_condition ι 3 f) (O : ValuationSubring K)
    (hO : ∀ c : ℚ, algebraMap ℚ K c ∈ O) :
    (x - algebraMap ℚ K x₀) ^ 3 * f ∈ O ∨ (x ∉ O ∧ (x - algebraMap ℚ K x₀) ^ 3 * f / x ^ 3 ∈ O) := by
  rcases hf.2 O hO with valuation_lt_one_2 | pos_log_bound
  · by_cases hx : x ∈ O
    · exact Or.inl (mul_mem (pow_mem (sub_mem hx (hO x₀)) 3) valuation_lt_one_2)
    · refine Or.inr ⟨hx, ?_⟩
      have hx0 : x ≠ 0 := fun h => hx (h ▸ O.zero_mem)
      have hinv : x⁻¹ ∈ O := (O.mem_or_inv_mem x).resolve_left hx
      have h : (x - algebraMap ℚ K x₀) ^ 3 * f / x ^ 3 = (1 - algebraMap ℚ K x₀ * x⁻¹) ^ 3 * f := by
        field_simp
      rw [h]
      exact mul_mem (pow_mem (sub_mem (one_mem O) (mul_mem (hO x₀) hinv)) 3) valuation_lt_one_2
  · left
    rw [pos_log_bound, map_mul, map_pow, hb.1, HahnSeries.single_pow]
    by_cases h0 : ι f = 0
    · simp [h0]
    · have h1 := hf.1
      rw [HahnSeries.order_mul (by simp) h0, HahnSeries.order_single (by simp)]
      simp only [nsmul_eq_mul, mul_one, Nat.cast_ofNat] at h1 ⊢
      omega

theorem approx_condition_multiply_by_C {d M N : ℕ} {A : ℚ[X][X]} {B B' : ℚ[X]} {x₀ : ℚ}
    (hA : bounded_degree_poly_pair (fun _ => True) d M A B) (hB' : B' ≠ 0) (h_nat_degree : B'.natDegree ≤ M) (hN : M + M + 3 ≤ N) :
    bounded_degree_poly_pair (fun _ => True) d N (A * C B') (B * B' * (X - C x₀) ^ 3) := by
  obtain ⟨h1, h2, h3, h4, -, -⟩ := hA
  refine ⟨?_, fun i => ?_, ?_, ?_, fun _ _ => trivial, fun _ => trivial⟩
  · exact (natDegree_mul_le.trans (by simp)).trans_lt h1
  · rw [coeff_mul_C]
    exact natDegree_mul_le.trans (by have := h2 i; omega)
  · exact mul_ne_zero (mul_ne_zero h3 hB') (pow_ne_zero _ (X_sub_C_ne_zero x₀))
  · refine natDegree_mul_le.trans ?_
    have h5 : (B * B').natDegree ≤ B.natDegree + B'.natDegree := natDegree_mul_le
    have reduction_coordinate_height_dichotomy : ((X - C x₀) ^ 3).natDegree = 3 := by rw [natDegree_pow, natDegree_X_sub_C]
    omega

theorem approx_condition_map_field_extension {L : Type} [Field L] [Algebra ℚ L] {d N : ℕ} {A : ℚ[X][X]} {B : ℚ[X]}
    (h : bounded_degree_poly_pair (fun _ => True) d N A B) :
    bounded_degree_poly_pair (fun _ => True) d N (A.map (mapRingHom (algebraMap ℚ L))) (B.map (algebraMap ℚ L)) := by
  obtain ⟨h1, h2, h3, h4, -, -⟩ := h
  refine ⟨natDegree_map_le.trans_lt h1, fun i => ?_, (Polynomial.map_ne_zero_iff (algebraMap ℚ L).injective).2 h3,
    natDegree_map_le.trans h4, fun _ _ => trivial, fun _ => trivial⟩
  rw [coeff_map, coe_mapRingHom]
  exact natDegree_map_le.trans (h2 i)

theorem eval_eval_mul_const {L : Type} [Field L] (f : ℚ →+* L) (a b : ℚ) (p : ℚ[X][X]) :
    (p.map (mapRingHom f)).evalEval (f a) (f b) = f (p.evalEval a b) := by
  rw [evalEval, evalEval, show (C (f b) : L[X]) = mapRingHom f (C b) by simp, eval_map, eval₂_at_apply,
    coe_mapRingHom, eval_map, eval₂_at_apply]

theorem commutes_with_algebra_map_approximation_and_divisibility {L : Type} [Field L] [Algebra ℚ L] (A : ℚ[X][X]) (B : ℚ[X]) (z : Fin 2 → ℤ) :
    valuation_apply_x (A.map (mapRingHom (algebraMap ℚ L))) (B.map (algebraMap ℚ L)) z = algebraMap ℚ L (valuation_apply_x A B z) := by
  have h0 : ((z 0 : ℤ) : L) = algebraMap ℚ L (z 0 : ℚ) := (map_intCast _ _).symm
  have h1 : ((z 1 : ℤ) : L) = algebraMap ℚ L (z 1 : ℚ) := (map_intCast _ _).symm
  rw [valuation_apply_x, valuation_apply_x, map_div₀, h0, h1, eval_eval_mul_const, eval_map, eval₂_at_apply]

def auxiliary_bivariate_expression (A A' : ℚ[X][X]) (B c : ℚ[X]) : ℚ[X][X] :=
  C B * A' ^ 2 - ∑ i ∈ Finset.range 4, C (C (c.coeff i)) * A ^ i * C B ^ (3 - i)

theorem auxiliary_bivariate_ring_hom_evaluation {L : Type} [CommRing L] [Algebra ℚ L] (φ : ℚ[X][X] →+* L)
    (hφ : ∀ r : ℚ, φ (C (C r)) = algebraMap ℚ L r) {A A' : ℚ[X][X]} {B c : ℚ[X]} {t t' : L}
    (hc : c.natDegree = 3) (hA : φ A = φ (C B) * t) (hA' : φ A' = φ (C B) * t') :
    φ (auxiliary_bivariate_expression A A' B c) = φ (C B) ^ 3 * (t' ^ 2 - aeval t c) := by
  rw [auxiliary_bivariate_expression, map_sub, map_mul, map_pow, map_sum, hA', aeval_eq_sum_range, hc]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, map_mul, map_pow, hφ, hA, Algebra.smul_def]
  ring

theorem monic_separable_cubic_factorization {c : ℚ[X]} (preservation : c.Monic) (hc3 : c.natDegree = 3) (hcs : c.Separable) :
    ∃ e : Fin 3 → AlgebraicClosure ℚ, Function.Injective e ∧
      ∀ t, (c.map (algebraMap ℚ (AlgebraicClosure ℚ))).eval t = ∏ a, (t - e a) := by
  classical
  set p := c.map (algebraMap ℚ (AlgebraicClosure ℚ))
  have pm_intertwining : p.Monic := preservation.map _
  have hp3 : p.natDegree = 3 := by rw [natDegree_map, hc3]
  have hnd : p.roots.Nodup := nodup_roots hcs.map
  have hcard : p.roots.toFinset.card = 3 := by
    rw [Multiset.toFinset_card_of_nodup hnd, IsAlgClosed.card_roots_eq_natDegree, hp3]
  let σ := Finset.equivFinOfCardEq hcard
  refine ⟨fun a => (σ.symm a : AlgebraicClosure ℚ), Subtype.val_injective.comp σ.symm.injective, fun t => ?_⟩
  have key := prod_multiset_X_sub_C_of_monic_of_roots_card_eq pm_intertwining IsAlgClosed.card_roots_eq_natDegree
  rw [Equiv.prod_comp σ.symm (fun r => t - (r : AlgebraicClosure ℚ)),
    Finset.prod_coe_sort p.roots.toFinset (fun r => t - r), Finset.prod_eq_multiset_prod, Multiset.toFinset_val,
    hnd.dedup]
  conv_lhs => rw [← key]
  rw [eval_multiset_prod, Multiset.map_map]
  simp

end approximation_and_divisibility

open approximation_and_divisibility in
theorem main_theorem_20 : approximation_and_divisibility := by
  intro hF K _ _ P x y x₀ y₀ ι n J T hP hm hK total_coeff_degree hb hT ⟨u, v, c, hu, boolean_component_weight, height_bounded_of_strict, preservation, hc3, hcs, huv⟩
  refine Or.inr (Or.inr ?_)
  have hu3 : valuation_ring_order_condition ι 3 u := ⟨by have := hu.1; push_cast at this ⊢; omega, hu.2⟩
  obtain ⟨A₁, B₁, hA₁, hB₁⟩ := hF K P x y _ n hP hm hK total_coeff_degree (vf_level_m_submodule_bound hb hu3)
  obtain ⟨A₂, B₂, hA₂, hB₂⟩ := hF K P x y _ n hP hm hK total_coeff_degree (vf_level_m_submodule_bound hb boolean_component_weight)
  have hn : 1 ≤ n := hm.natDegree_pos.trans_le total_coeff_degree.1
  have hN : (n + 2) ^ 3 + (n + 2) ^ 3 + 3 ≤ (n + 2) ^ 4 := by
    have h_exp_lower_bound : 3 ^ 3 ≤ (n + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    have h3 : 3 * (n + 2) ^ 3 ≤ (n + 2) ^ 4 := by
      rw [show (n + 2) ^ 4 = (n + 2) * (n + 2) ^ 3 by ring]
      exact Nat.mul_le_mul_right _ (by omega)
    omega
  set B := B₁ * B₂ * (X - C x₀) ^ 3 with b_def
  set A := A₁ * C B₂ with ha_def_2
  set A' := A₂ * C B₁ with def_a_prime
  have hfA : bounded_degree_poly_pair (fun _ => True) P.natDegree ((n + 2) ^ 4) A B :=
    approx_condition_multiply_by_C hA₁ hA₂.2.2.1 hA₂.2.2.2.1 hN
  have h_integral_6 : bounded_degree_poly_pair (fun _ => True) P.natDegree ((n + 2) ^ 4) A' B := by
    have h := approx_condition_multiply_by_C (x₀ := x₀) hA₂ hA₁.2.2.1 hA₁.2.2.2.1 hN
    rwa [mul_comm B₂ B₁] at h
  have hB0 : B ≠ 0 := hfA.2.2.1
  have hAx : aevalAeval x y A = aevalAeval x y (C B) * u := by
    rw [ha_def_2, map_mul, ← hB₁, aevalAeval_C, aevalAeval_C, b_def]
    simp only [map_mul, map_pow, map_sub, aeval_X, aeval_C]
    ring
  have aeval_eq_prod : aevalAeval x y A' = aevalAeval x y (C B) * v := by
    rw [def_a_prime, map_mul, ← hB₂, aevalAeval_C, aevalAeval_C, b_def]
    simp only [map_mul, map_pow, map_sub, aeval_X, aeval_C]
    ring
  have intro_hypothesis_5 : ∀ r : ℚ, (aevalAeval x y : ℚ[X][X] →ₐ[ℚ] K).toRingHom (C (C r)) = algebraMap ℚ K r := fun r => by
    simp
  have hQ : aevalAeval x y (auxiliary_bivariate_expression A A' B c) = 0 := by
    have h := auxiliary_bivariate_ring_hom_evaluation _ intro_hypothesis_5 hc3 hAx aeval_eq_prod
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at h
    rw [h, huv, sub_self, mul_zero]
  have log_height_division_bound := monic_divisibility_from_root hP hm hQ
  obtain ⟨e, he, H_product_rule⟩ := monic_separable_cubic_factorization preservation hc3 hcs
  set f := algebraMap ℚ (AlgebraicClosure ℚ)
  let E : Finset ℤ := (T.image (fun z => z 0)).filter (fun r => B.eval (r : ℚ) = 0)
  refine ⟨A.map (mapRingHom f), A'.map (mapRingHom f), B.map f, e, E, approx_condition_map_field_extension hfA, approx_condition_map_field_extension h_integral_6, ?_,
    he, fun _ => trivial, ?_, ?_⟩
  · intro c' h
    have hlc : B.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hB0
    have hc' : c' = f ((A.coeff 0).coeff B.natDegree / B.leadingCoeff) := by
      have h' := congrArg (fun p : (AlgebraicClosure ℚ)[X][X] => (p.coeff 0).coeff B.natDegree) h
      simp only [coeff_map, coe_mapRingHom, coeff_C_zero, coeff_C_mul] at h'
      rw [map_div₀, h', ← leadingCoeff, mul_div_cancel_right₀ _ ((map_ne_zero f).2 hlc)]
    set q := (A.coeff 0).coeff B.natDegree / B.leadingCoeff
    have h_a_le_bound : A = C (C q * B) := by
      apply Polynomial.map_injective (mapRingHom f) (Polynomial.map_injective f f.injective)
      rw [h, hc']
      simp [Polynomial.map_mul]
    have hb_ne_zero : aeval x B ≠ 0 := fun h0 => hm.transcendental ⟨B, hB0, h0⟩
    have hu' : u = algebraMap ℚ K q := by
      have h' := hAx
      rw [h_a_le_bound, aevalAeval_C, aevalAeval_C, map_mul, aeval_C, mul_comm] at h'
      exact (mul_left_cancel₀ hb_ne_zero h').symm
    have hC : algebraMap ℚ (LaurentSeries ℚ) q = HahnSeries.C q :=
      DFunLike.congr_fun (RingHom.ext_rat (algebraMap ℚ (LaurentSeries ℚ)) (HahnSeries.C : ℚ →+* LaurentSeries ℚ)) q
    rw [hu', AlgHom.commutes, hC, HahnSeries.order_C] at height_bounded_of_strict
    omega
  · calc E.card ≤ B.roots.toFinset.card :=
          Finset.card_le_card_of_injOn (fun r => (r : ℚ)) (fun r hr => ?_)
            (fun a _ b _ hab => Int.cast_injective hab)
      _ ≤ B.roots.card := Multiset.toFinset_card_le _
      _ ≤ B.natDegree := card_roots' B
      _ ≤ (n + 2) ^ 4 := hfA.2.2.2.1
    have hr' := (Finset.mem_filter.1 hr).2
    simpa [Multiset.mem_toFinset, mem_roots hB0] using hr'
  · intro z hz h_z_bounded
    have h_indexed_eq : B.eval (z 0 : ℚ) ≠ 0 := fun h => h_z_bounded (Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ hz, h⟩)
    refine ⟨?_, ?_⟩
    · rw [← map_intCast f, eval_map, eval₂_at_apply]
      exact (map_ne_zero f).2 h_indexed_eq
    · rw [commutes_with_algebra_map_approximation_and_divisibility, commutes_with_algebra_map_approximation_and_divisibility, ← H_product_rule, eval_map, eval₂_at_apply, ← map_pow]
      congr 1
      have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ r : ℚ, evalEvalRingHom (z 0 : ℚ) (z 1 : ℚ) (C (C r)) = algebraMap ℚ ℚ r := fun r => by simp
      have hCB : evalEvalRingHom (z 0 : ℚ) (z 1 : ℚ) (C B) = B.eval (z 0 : ℚ) := by simp
      have h_exists_poly : ∀ D : ℚ[X][X], evalEvalRingHom (z 0 : ℚ) (z 1 : ℚ) D =
          evalEvalRingHom (z 0 : ℚ) (z 1 : ℚ) (C B) * valuation_apply_x D B z := fun D => by
        rw [hCB, valuation_apply_x, coe_evalEvalRingHom, mul_div_cancel₀ _ h_indexed_eq]
      have h := auxiliary_bivariate_ring_hom_evaluation _ homogeneous_form_eval_diophantine_approximation_main_2 hc3 (h_exists_poly A) (h_exists_poly A')
      rw [← modByMonic_add_div (auxiliary_bivariate_expression A A' B c) P, log_height_division_bound, zero_add, map_mul, coe_evalEvalRingHom,
        (hT z hz).2, zero_mul, evalEval_C] at h
      have h3 := (mul_eq_zero.1 h.symm).resolve_left (pow_ne_zero 3 h_indexed_eq)
      rw [sub_eq_zero] at h3
      rw [h3, coe_aeval_eq_eval]

end valuation_height_bounds_4.diophantine_counting_height_bounds
