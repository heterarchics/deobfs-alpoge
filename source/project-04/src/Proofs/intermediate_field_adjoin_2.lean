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

namespace integral_power_final_consequence

variable {K : Type} [Field K] [CharZero K]

def bot_intermediate_field_ring_equiv : ℚ ≃+* (⊥ : IntermediateField ℚ K) :=
  (IntermediateField.botEquiv ℚ K).symm.toRingEquiv

theorem aeval_map_equiv_bot_eq_aeval {σ : Type} (T : σ → K) (c : MvPolynomial σ ℚ) :
    aeval T (MvPolynomial.mapEquiv σ (bot_intermediate_field_ring_equiv (K := K)) c) = aeval T c := by
  rw [MvPolynomial.mapEquiv_apply]
  change eval₂ (algebraMap _ K) T (map _ c) = eval₂ (algebraMap ℚ K) T c
  rw [eval₂_map]
  congr 1

theorem mv_poly_bot_surjective {σ : Type} (c : MvPolynomial σ (⊥ : IntermediateField ℚ K)) :
    ∃ c' : MvPolynomial σ ℚ, MvPolynomial.mapEquiv σ (bot_intermediate_field_ring_equiv (K := K)) c' = c :=
  ⟨_, RingEquiv.apply_symm_apply _ c⟩

theorem adjoin_bot_subset_adjoin_rat {S : Set K} {x : K}
    (hx : x ∈ Algebra.adjoin (⊥ : IntermediateField ℚ K) S) : x ∈ Algebra.adjoin ℚ S := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact Algebra.subset_adjoin hx
  | algebraMap r =>
    obtain ⟨a, ha⟩ := IntermediateField.mem_bot.1 r.2
    have h : algebraMap (⊥ : IntermediateField ℚ K) K r = algebraMap ℚ K a := ha.symm
    rw [h]
    exact Subalgebra.algebraMap_mem _ a
  | add x y _ _ hx hy => exact add_mem hx hy
  | mul x y _ _ hx hy => exact mul_mem hx hy

theorem adjoin_rat_subset_adjoin_bot {S : Set K} {x : K} (hx : x ∈ Algebra.adjoin ℚ S) :
    x ∈ Algebra.adjoin (⊥ : IntermediateField ℚ K) S := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact Algebra.subset_adjoin hx
  | algebraMap r =>
    rw [IsScalarTower.algebraMap_apply ℚ (⊥ : IntermediateField ℚ K) K]
    exact Subalgebra.algebraMap_mem _ _
  | add x y _ _ hx hy => exact add_mem hx hy
  | mul x y _ _ hx hy => exact mul_mem hx hy

theorem aeval_t_in_adjoin_t {n : ℕ} (T : Fin n → K)
    (c : MvPolynomial (Fin n) (⊥ : IntermediateField ℚ K)) :
    aeval T c ∈ Algebra.adjoin ℚ (Set.range T) := by
  apply adjoin_bot_subset_adjoin_rat
  rw [Algebra.adjoin_range_eq_range_aeval]
  exact ⟨c, rfl⟩

theorem subalgebra_elem_is_integral {R : Type} [CommRing R] [Algebra R K] (A : Subalgebra R K) {x : K}
    (hx : x ∈ A) : IsIntegral A x :=
  isIntegral_algebraMap (x := (⟨x, hx⟩ : A))

def subalgebra_inclusion_ring_hom_intermediate_field_integral_subalgebra {R₁ R₂ : Type} [CommRing R₁] [CommRing R₂] [Algebra R₁ K] [Algebra R₂ K]
    (A₁ : Subalgebra R₁ K) (A₂ : Subalgebra R₂ K) (h : ∀ x ∈ A₁, x ∈ A₂) : A₁ →+* A₂ where
  toFun a := ⟨a, h a a.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

theorem integral_preserved_under_subalgebra_containment_intermediate_field_integral_subalgebra {R₁ R₂ : Type} [CommRing R₁] [CommRing R₂] [Algebra R₁ K] [Algebra R₂ K]
    (A₁ : Subalgebra R₁ K) (A₂ : Subalgebra R₂ K) (h : ∀ x ∈ A₁, x ∈ A₂) {x : K}
    (hx : IsIntegral A₁ x) : IsIntegral A₂ x := by
  obtain ⟨p, hp, hpx⟩ := hx
  refine ⟨p.map (subalgebra_inclusion_ring_hom_intermediate_field_integral_subalgebra A₁ A₂ h), hp.map _, ?_⟩
  rw [Polynomial.eval₂_map]
  exact hpx

theorem algebraic_preserved_under_subalgebra_containment {R₁ R₂ : Type} [CommRing R₁] [CommRing R₂] [Algebra R₁ K]
    [Algebra R₂ K] (A₁ : Subalgebra R₁ K) (A₂ : Subalgebra R₂ K) (h : ∀ x ∈ A₁, x ∈ A₂) {x : K}
    (hx : IsAlgebraic A₁ x) : IsAlgebraic A₂ x := by
  obtain ⟨p, hp0, hpx⟩ := hx
  have hf : Function.Injective (subalgebra_inclusion_ring_hom_intermediate_field_integral_subalgebra A₁ A₂ h) := fun a b hab => by
    have h' := congrArg Subtype.val hab
    exact Subtype.ext h'
  refine ⟨p.map (subalgebra_inclusion_ring_hom_intermediate_field_integral_subalgebra A₁ A₂ h), (Polynomial.map_ne_zero_iff hf).2 hp0, ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_map]
  rw [Polynomial.aeval_def] at hpx
  exact hpx

theorem transcendence_basis_bot_intermediate_field {n : ℕ} {T : Fin n → K} (hT : IsTranscendenceBasis ℚ T) :
    IsTranscendenceBasis (⊥ : IntermediateField ℚ K) T := by
  obtain ⟨hind, halg⟩ := isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic.1 hT
  refine isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic.2 ⟨?_, ?_⟩
  · refine algebraicIndependent_iff.2 fun p hp => ?_
    obtain ⟨c, rfl⟩ := mv_poly_bot_surjective p
    rw [aeval_map_equiv_bot_eq_aeval] at hp
    rw [algebraicIndependent_iff.1 hind c hp, map_zero]
  · exact ⟨fun x => algebraic_preserved_under_subalgebra_containment _ _ (fun y hy => adjoin_rat_subset_adjoin_bot hy)
      (halg.isAlgebraic x)⟩

theorem top_fg_over_bot_if_adjoin_top {ι : Type} [Fintype ι] (y : ι → K)
    (hy : IntermediateField.adjoin ℚ (Set.range y) = ⊤) :
    (⊤ : IntermediateField (⊥ : IntermediateField ℚ K) K).FG := by
  classical
  refine ⟨Finset.univ.image y, ?_⟩
  rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
  apply IntermediateField.restrictScalars_injective ℚ
  rw [IntermediateField.restrictScalars_adjoin, IntermediateField.restrictScalars_top,
    eq_top_iff, ← hy]
  exact IntermediateField.adjoin.mono _ _ _ Set.subset_union_right

theorem valuation_unit_if_both_le_one {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ) {x : K}
    (h1 : v x ≤ 1) (h2 : v x⁻¹ ≤ 1) (hx : x ≠ 0) : v x = 1 := by
  refine le_antisymm h1 (not_lt.1 fun hlt => ?_)
  have h : v (x * x⁻¹) < 1 := by
    rw [map_mul]
    calc v x * v x⁻¹ ≤ v x * 1 := mul_le_mul_right h2 _
      _ < 1 := by rwa [mul_one]
  rw [mul_inv_cancel₀ hx, map_one] at h
  exact lt_irrefl _ h

theorem det_mem_valuation_subring_intermediate_field_integral_subalgebra {n : ℕ} (O : ValuationSubring K) (M : Matrix (Fin n) (Fin n) K)
    (h : ∀ i j, M i j ∈ O) : M.det ∈ O := by
  rw [Matrix.det_apply]
  refine sum_mem fun σ _ => ?_
  rw [Units.smul_def]
  exact zsmul_mem (prod_mem fun i _ => h _ _) _

theorem clear {n : ℕ} (T : Fin n → K) (q : MvPolynomial (Fin n) (⊥ : IntermediateField ℚ K))
    (hq : Prime q) (R : Subalgebra ℚ K)
    (hR : ∀ x, x ∈ R ↔ ∃ a b : MvPolynomial (Fin n) (⊥ : IntermediateField ℚ K),
      ¬ q ∣ b ∧ x * aeval T b = aeval T a)
    (x : K) (hx : IsIntegral R x) :
    ∃ c : MvPolynomial (Fin n) (⊥ : IntermediateField ℚ K), ¬ q ∣ c ∧
      IsIntegral (Algebra.adjoin ℚ (Set.range T)) (aeval T c * x) := by
  classical
  obtain ⟨p, hp, hpx⟩ := hx
  choose A bounded_by_m h_l1_norm_height hAB using fun k => (hR (p.coeff k : K)).1 (p.coeff k).2
  obtain ⟨N, hN⟩ : ∃ N, p.natDegree = N := ⟨_, rfl⟩
  refine ⟨∏ k ∈ Finset.range (N + 1), bounded_by_m k, ?_, ?_⟩
  · rw [hq.dvd_finsetProd_iff]
    rintro ⟨k, -, hk⟩
    exact h_l1_norm_height k hk
  set c := ∏ k ∈ Finset.range (N + 1), bounded_by_m k with h_c_def_4
  have hcR : aeval T c ∈ R := (hR _).2 ⟨c, 1, hq.not_dvd_one, by simp⟩
  set s : R := ⟨aeval T c, hcR⟩
  have bounded_integral_power_and_root := Polynomial.scaleRoots_eval₂_eq_zero (algebraMap R K) (s := s) hpx
  have h_nat_degree_bound_2 : ((p.scaleRoots s).map (algebraMap R K)).Monic :=
    ((Polynomial.monic_scaleRoots_iff s).2 hp).map _
  have hlift : (p.scaleRoots s).map (algebraMap R K) ∈
      Polynomial.lifts (algebraMap (Algebra.adjoin ℚ (Set.range T)) K) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro k
    rw [Polynomial.coeff_map, Polynomial.coeff_scaleRoots, map_mul, map_pow, hN]
    suffices h : (p.coeff k : K) * aeval T c ^ (N - k) ∈ Algebra.adjoin ℚ (Set.range T) from
      ⟨⟨_, h⟩, rfl⟩
    rcases lt_trichotomy k N with hk | hk | hk
    · have hsplit : (p.coeff k : K) * aeval T c =
          aeval T (A k * ∏ j ∈ (Finset.range (N + 1)).erase k, bounded_by_m j) := by
        have hc : c = bounded_by_m k * ∏ j ∈ (Finset.range (N + 1)).erase k, bounded_by_m j :=
          (Finset.mul_prod_erase _ _ (Finset.mem_range.2 (by omega))).symm
        rw [hc, map_mul, ← mul_assoc, hAB k, map_mul]
      obtain ⟨e, he⟩ : ∃ e, N - k = e + 1 := ⟨N - k - 1, by omega⟩
      rw [he, pow_succ', ← mul_assoc, hsplit]
      exact mul_mem (aeval_t_in_adjoin_t T _) (pow_mem (aeval_t_in_adjoin_t T c) e)
    · rw [hk, Nat.sub_self, pow_zero, mul_one, ← hN, hp.coeff_natDegree]
      simp
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
      simp
  obtain ⟨Q, hQ, -, h_witness_exists⟩ := Polynomial.lifts_and_degree_eq_and_monic hlift h_nat_degree_bound_2
  refine ⟨Q, h_witness_exists, ?_⟩
  rw [← Polynomial.eval_map, hQ, Polynomial.eval_map]
  exact bounded_integral_power_and_root

end integral_power_final_consequence

theorem integral_power_final_consequence : height_house_integral := by
  intro h_divisor_2 hPL G h_intro_83 g d X bounded_submodule_family
  obtain ⟨H, h_alg_indep_apply, h_second_component_18, h_sub_map_le_sub⟩ := h_intro_83 g d X bounded_submodule_family
  refine ⟨H, h_alg_indep_apply, h_second_component_18, fun m f hf => ?_⟩
  by_contra hρ
  have h_equivariant_perm := _root_.bounded_height_framework.height_bound_conjectures_2.reduction_axioms.integral_power_final_consequence.transcendence_basis_bot_intermediate_field X.basis
  obtain ⟨q, v, R, B, e, hq, h_weight_cond, h_val_pos, hR, hB, -, h_special_eigvec, hunit⟩ :=
    h_divisor_2 X.K ⊥ (_root_.bounded_height_framework.height_bound_conjectures_2.reduction_axioms.integral_power_final_consequence.top_fg_over_bot_if_adjoin_top X.y X.top) X.n X.τ h_equivariant_perm _
      (fun h => hρ (_root_.bounded_height_framework.height_bound_conjectures_2.reduction_axioms.integral_power_final_consequence.integral_preserved_under_subalgebra_containment_intermediate_field_integral_subalgebra _ _
        (fun x hx =>
          _root_.bounded_height_framework.height_bound_conjectures_2.reduction_axioms.integral_power_final_consequence.adjoin_bot_subset_adjoin_rat hx) h))
  obtain ⟨q', rfl⟩ := _root_.bounded_height_framework.height_bound_conjectures_2.reduction_axioms.integral_power_final_consequence.mv_poly_bot_surjective q
  have hq' : Prime q' := (MulEquiv.prime_iff (MvPolynomial.mapEquiv (Fin X.n)
    (_root_.bounded_height_framework.height_bound_conjectures_2.reduction_axioms.integral_power_final_consequence.bot_intermediate_field_ring_equiv (K := X.K)))).1 hq
  set O := v.valuationSubring with h_def_open_set
  have hE := v.isEquiv_valuation_valuationSubring
  have hmem : ∀ x, x ∈ O ↔ v x ≤ 1 := fun x => v.mem_valuationSubring_iff x
  have mul_inv_cancel_3 : ∀ x ∈ R, v x ≤ 1 := fun x hx =>
    h_special_eigvec x ((hB x).2 (_root_.bounded_height_framework.height_bound_conjectures_2.reduction_axioms.integral_power_final_consequence.subalgebra_elem_is_integral R hx))
  have h_mv_poly_prop_2 : ∀ c : MvPolynomial (Fin X.n) (⊥ : IntermediateField ℚ X.K), aeval X.τ c ∈ R :=
    fun c => (hR _).2 ⟨c, 1, hq.not_dvd_one, by simp⟩
  have aeval_val_bound : ∀ c : MvPolynomial (Fin X.n) ℚ, v (aeval X.τ c) ≤ 1 := fun c => by
    rw [← _root_.bounded_height_framework.height_bound_conjectures_2.reduction_axioms.integral_power_final_consequence.aeval_map_equiv_bot_eq_aeval]
    exact mul_inv_cancel_3 _ (h_mv_poly_prop_2 _)
  have h_mv_poly_prop : ∀ c : MvPolynomial (Fin X.n) (⊥ : IntermediateField ℚ X.K),
      ¬ MvPolynomial.mapEquiv (Fin X.n)
        (_root_.bounded_height_framework.height_bound_conjectures_2.reduction_axioms.integral_power_final_consequence.bot_intermediate_field_ring_equiv (K := X.K)) q' ∣ c →
      v (aeval X.τ c) = 1 := by
    intro c hc
    have kernel_nonzero : aeval X.τ c ≠ 0 := by
      intro h0
      apply hc
      rw [algebraicIndependent_iff.1 h_equivariant_perm.1 c h0]
      exact dvd_zero _
    have hinv : (aeval X.τ c)⁻¹ ∈ R := (hR _).2 ⟨1, c, hc, by rw [map_one, inv_mul_cancel₀ kernel_nonzero]⟩
    exact _root_.bounded_height_framework.height_bound_conjectures_2.reduction_axioms.integral_power_final_consequence.valuation_unit_if_both_le_one v
      (mul_inv_cancel_3 _ (h_mv_poly_prop_2 c)) (mul_inv_cancel_3 _ hinv) kernel_nonzero
  have h_aeval_val_one : ∀ c : MvPolynomial (Fin X.n) ℚ, ¬ q' ∣ c → v (aeval X.τ c) = 1 := by
    intro c hc
    rw [← _root_.bounded_height_framework.height_bound_conjectures_2.reduction_axioms.integral_power_final_consequence.aeval_map_equiv_bot_eq_aeval]
    exact h_mv_poly_prop _ (by rwa [map_dvd_iff])
  have hcont : rationals_and_elements_in_valuation_subring O X.τ := by
    refine ⟨fun r => (hmem _).2 ?_, fun j => (hmem _).2 ?_⟩
    · have h : (r : X.K) = aeval X.τ (MvPolynomial.C r) := by
        rw [aeval_C]
        exact (eq_ratCast (algebraMap ℚ X.K) r).symm
      rw [h]
      exact aeval_val_bound _
    · have h : X.τ j = aeval X.τ (MvPolynomial.X j : MvPolynomial (Fin X.n) ℚ) :=
        (aeval_X _ _).symm
      rw [h]
      exact aeval_val_bound _
  have h_val_lt_one_15 : O.valuation (aeval X.τ q') < 1 := by
    rw [_root_.bounded_height_framework.height_bound_conjectures_2.reduction_axioms.integral_power_final_consequence.aeval_map_equiv_bot_eq_aeval] at h_val_pos
    exact hE.lt_one_iff_lt_one.1 h_val_pos
  obtain ⟨log_height_division_bound, nonvanishing_log_representation⟩ := (hPL d X O).1 q' hq' hcont h_val_lt_one_15
    (fun c hc => hE.eq_one_iff_eq_one.1 (h_aeval_val_one c hc))
  obtain ⟨u, hu, h_measure_bound_3⟩ := hf O log_height_division_bound
  have hfv : v f ≤ v (multiplicity_limsup X.D u) ^ m := by
    rw [← map_pow]
    refine hE.le_iff_le.2 ?_
    rw [map_pow]
    exact h_measure_bound_3
  have h_quotient_eq : aeval X.τ H = aeval X.τ (MvPolynomial.map (algebraMap ℤ ℚ) H) :=
    (MvPolynomial.aeval_map_algebraMap ℚ _ _).symm
  refine absurd h_weight_cond (not_lt.2 ?_)
  by_cases h_remainder_bound : q' ∣ MvPolynomial.map (algebraMap ℤ ℚ) H
  · obtain ⟨r, hr⟩ := h_remainder_bound
    have h_bounded_scaling_eq : v (aeval X.τ H) ≤ v (aeval X.τ q') := by
      rw [h_quotient_eq, hr, map_mul, map_mul]
      exact mul_le_of_le_one_right' (aeval_val_bound r)
    have hL : v (aeval X.τ q' * multiplicity_limsup X.D u) ≤ 1 := (hmem _).1 (nonvanishing_log_representation u)
    calc v (aeval X.τ H ^ m * f) = v (aeval X.τ H) ^ m * v f := by rw [map_mul, map_pow]
      _ ≤ v (aeval X.τ q') ^ m * v (multiplicity_limsup X.D u) ^ m :=
          mul_le_mul' (pow_le_pow_left' h_bounded_scaling_eq m) hfv
      _ = v (aeval X.τ q' * multiplicity_limsup X.D u) ^ m := by rw [map_mul,   mul_pow]
      _ ≤ 1 := pow_le_one' hL m
  · have one_le_h : v (aeval X.τ H) = 1 := by
      rw [h_quotient_eq]
      exact h_aeval_val_one _ h_remainder_bound
    obtain ⟨cone_satisfaction, homogeneous_poly_deriv_at_zero⟩ := h_sub_map_le_sub O hcont (hE.eq_one_iff_eq_one.1 one_le_h)
    have h_div_closed : ∀ x y, x ∈ O → v y = 1 → x / y ∈ O := fun x y hx hy => by
      rw [hmem, map_div₀, hy, div_one]
      exact (hmem _).1 hx
    have v_le_bound_expr : ∀ z ∈ B, v z = 1 → ∀ j, X.D j z / z ∈ O := by
      intro z hz coordinate_satisfies_H j
      obtain ⟨c, hc, hint⟩ :=
        _root_.bounded_height_framework.height_bound_conjectures_2.reduction_axioms.integral_power_final_consequence.clear X.τ _ hq R hR z ((hB z).1 hz)
      have hc1 := h_mv_poly_prop c hc
      have v_aeval_eq_one : v (aeval X.τ c * z) = 1 := by rw [map_mul, hc1, coordinate_satisfies_H, one_mul]
      have h1 : X.D j (aeval X.τ c * z) ∈ O := homogeneous_poly_deriv_at_zero _ hint j
      have h2 : X.D j (aeval X.τ c) ∈ O :=
        homogeneous_poly_deriv_at_zero _ (_root_.bounded_height_framework.height_bound_conjectures_2.reduction_axioms.integral_power_final_consequence.subalgebra_elem_is_integral _
          (_root_.bounded_height_framework.height_bound_conjectures_2.reduction_axioms.integral_power_final_consequence.aeval_t_in_adjoin_t X.τ c)) j
      have h_tensor_nonzero : aeval X.τ c ≠ 0 := fun h => by simp [h] at hc1
      have h_bound_22 : z ≠ 0 := fun h => by simp [h] at coordinate_satisfies_H
      have fiber_product_construction : X.D j z / z =
          X.D j (aeval X.τ c * z) / (aeval X.τ c * z) - X.D j (aeval X.τ c) / aeval X.τ c := by
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
        field_simp
        ring
      rw [fiber_product_construction]
      exact sub_mem (h_div_closed _ _ h1 v_aeval_eq_one) (h_div_closed _ _ h2 hc1)
    have hentry : ∀ j i, X.D j (u i) / u i ∈ O := by
      intro j i
      have hu1 : v (u i) = 1 := hE.eq_one_iff_eq_one.2 (hu cone_satisfaction i)
      obtain ⟨a, ha, b, hb, hvb, hab⟩ := hunit (u i) hu1
      have b_ne_zero_x : b ≠ 0 := fun h => by simp [h] at hvb
      have hva : v a = 1 := by rw [← hab, map_mul, hu1, hvb, one_mul]
      have hane : a ≠ 0 := fun h => by simp [h] at hva
      have hy : u i = a / b := (eq_div_iff b_ne_zero_x).2 hab
      have fiber_product_construction : X.D j (u i) / u i = X.D j a / a - X.D j b / b := by
        rw [hy, Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
        field_simp
      rw [fiber_product_construction]
      exact sub_mem (v_le_bound_expr a ha hva j) (v_le_bound_expr b hb hvb j)
    have h_fderiv_dot : v (multiplicity_limsup X.D u) ≤ 1 :=
      (hmem _).1 (_root_.bounded_height_framework.height_bound_conjectures_2.reduction_axioms.integral_power_final_consequence.det_mem_valuation_subring_intermediate_field_integral_subalgebra O _
        fun j i => hentry j i)
    calc v (aeval X.τ H ^ m * f) = v f := by rw [map_mul, map_pow, one_le_h, one_pow, one_mul]
      _ ≤ v (multiplicity_limsup X.D u) ^ m := hfv
      _ ≤ 1 := pow_le_one' h_fderiv_dot m

end bounded_height_framework.height_bound_conjectures_2.reduction_axioms
