import Proofs.fast_growing_iterate_bounds
import Proofs.poly_coefficient_norms
import Proofs.monomial_adjoin_degree
import Proofs.trace_valuation_adjoin
import Proofs.algebraic_independence_inversion
import Proofs.cone_valuation_height_bounds

noncomputable section

namespace bounded_height_framework.height_bound_conjectures_2.Cone

open MvPolynomial Module bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding reduction_axioms
open MvPolynomial Module bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding reduction_axioms

namespace main_result_69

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


theorem fg_top_preservation_integrality_adjoin_valuation (h : (⊤ : IntermediateField ℚ K).FG) :
    (⊤ : IntermediateField (⊥ : IntermediateField ℚ K) K).FG := by
  obtain ⟨S, hS⟩ := h
  refine ⟨S, ?_⟩
  apply IntermediateField.restrictScalars_injective ℚ
  rw [IntermediateField.restrictScalars_adjoin, IntermediateField.restrictScalars_top,
    eq_top_iff, ← hS]
  exact IntermediateField.adjoin.mono _ _ _ Set.subset_union_right

theorem ring_hom_commutes_aeval_integrality_adjoin_valuation {L R σ : Type} [Field L] [CommRing R] [Algebra R K] [Algebra R L]
    [Subsingleton (R →+* L)] (ι : K →+* L) (τ : σ → K) (H : MvPolynomial σ R) :
    ι (aeval τ H) = aeval (ι ∘ τ) H := by
  rw [MvPolynomial.map_aeval, MvPolynomial.aeval_eq_eval₂Hom]
  exact MvPolynomial.eval₂Hom_congr (Subsingleton.elim _ _) rfl rfl

theorem integrality_descends_along_injection {L : Type} [Field L] [CharZero L] {n : ℕ} (ι : K →+* L)
    (τ : Fin n → K) (x : K) (hx : IsIntegral (ring (ι ∘ τ)) (ι x)) :
    IsIntegral (ring τ) x := by
  obtain ⟨p, hp, hpx⟩ := hx
  let f : ring τ →+* L := ι.comp (algebraMap (ring τ) K)
  have hlift : p.map (algebraMap (ring (ι ∘ τ)) L) ∈ Polynomial.lifts f := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro k
    rw [Polynomial.coeff_map]
    have hc : ((p.coeff k : L)) ∈ (ring τ).map ι.toRatAlgHom := by
      have h1 : (p.coeff k : L) ∈ Algebra.adjoin ℚ (Set.range (ι ∘ τ)) := (p.coeff k).2
      have h2 : Set.range (ι ∘ τ) = ι.toRatAlgHom '' Set.range τ := by
        rw [Set.range_comp]; rfl
      rwa [h2, Algebra.adjoin_image] at h1
    obtain ⟨y, hy, hyx⟩ := hc
    exact ⟨⟨y, hy⟩, by simpa [f] using hyx⟩
  obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_degree_eq_and_monic hlift (hp.map _)
  refine ⟨q, hqm, ι.injective ?_⟩
  rw [map_zero, Polynomial.hom_eval₂]
  change Polynomial.eval₂ f (ι x) q = 0
  rw [← Polynomial.eval_map, hq, Polynomial.eval_map]
  exact hpx

theorem aeval_mem_ring_hom {σ : Type} (O : ValuationSubring K) (τ : σ → K) (hτ : ∀ i, τ i ∈ O)
    (H : MvPolynomial σ ℤ) : aeval τ H ∈ O := by
  rw [aeval_def]
  exact MvPolynomial.eval₂_mem (fun i _ => by simpa using intCast_mem O (H.coeff i)) hτ

theorem valuation_eq_one_iff_units_integrality_adjoin_valuation (O : ValuationSubring K) (x : K) :
    O.valuation x = 1 ↔ x ≠ 0 ∧ x ∈ O ∧ x⁻¹ ∈ O := by
  constructor
  · intro h
    have hx : x ≠ 0 := by rintro rfl; simp at h
    refine ⟨hx, (O.valuation_le_one_iff _).1 h.le, (O.valuation_le_one_iff _).1 ?_⟩
    rw [map_inv₀, h, inv_one]
  · rintro ⟨hx, h1, h2⟩
    exact valuation_unit_if_both_le_one O.valuation ((O.valuation_le_one_iff _).2 h1) ((O.valuation_le_one_iff _).2 h2) hx

theorem transfer {L : Type} [Field L] [CharZero L] (ι : K →+* L) (O : ValuationSubring K)
    (O' : ValuationSubring L) (h : ∀ x, ι x ∈ O' ↔ x ∈ O) (x : K) :
    (O'.valuation (ι x) ≤ 1 ↔ O.valuation x ≤ 1) ∧ (O'.valuation (ι x) = 1 ↔ O.valuation x = 1) ∧
    (O'.valuation (ι x) < 1 ↔ O.valuation x < 1) := by
  have h1 : O'.valuation (ι x) ≤ 1 ↔ O.valuation x ≤ 1 := by
    rw [O'.valuation_le_one_iff, O.valuation_le_one_iff, h]
  have h2 : O'.valuation (ι x) = 1 ↔ O.valuation x = 1 := by
    rw [valuation_eq_one_iff_units_integrality_adjoin_valuation, valuation_eq_one_iff_units_integrality_adjoin_valuation, ← map_inv₀, h, h, map_ne_zero]
  refine ⟨h1, h2, ?_⟩
  simp only [lt_iff_le_and_ne, ne_eq, h1, h2]

theorem product_le_one_eq_one_integrality_adjoin_valuation {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {a b : Γ} (ha : a ≤ 1)
    (hb : b ≤ 1) (h : a * b = 1) : a = 1 :=
  le_antisymm ha (h ▸ mul_le_of_le_one_right' hb)

theorem evaluation_divisibility_monotone {σ K : Type} [CommRing K] {y : σ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : bounded_dependence_with_constant g y x) : bounded_dependence_with_constant g' y x := by
  obtain ⟨P, hP, hb, h0⟩ := hx
  exact ⟨P, hP, (bounded_poly_closure_properties_holds _ Empty g g' P P).1 h hb, h0⟩

theorem genericity_monotone_in_degree_field {n : ℕ} {z : Fin n → K} {g g' : ℕ} (h : g ≤ g') (hz : has_rational_expansion g z) :
    has_rational_expansion g' z := by
  obtain ⟨h1, h2, k, hk, w, hw, hg⟩ := hz
  exact ⟨h1, h2.trans h, k, hk.trans h, w, fun l => evaluation_divisibility_monotone h (hw l), hg⟩

theorem valuation_aeval_bound_integrality_adjoin_valuation {K : Type} [Field K] (O : ValuationSubring K) {n : ℕ} (τ : Fin n → K)
    (l : Fin n) (hτ : ∀ k, k ≠ l → τ k ∈ O) (hl : 1 ≤ O.valuation (τ l))
    (P : MvPolynomial (Fin n) ℤ) :
    O.valuation (aeval τ P) ≤ O.valuation (τ l) ^ P.totalDegree := by
  rw [aeval_def, eval₂_eq]
  apply Valuation.map_sum_le
  intro d hd
  rw [map_mul, map_prod]
  have h1 : O.valuation (algebraMap ℤ K (P.coeff d)) ≤ 1 := by
    rw [ValuationSubring.valuation_le_one_iff]
    simp
  have h2 : ∏ i ∈ d.support, O.valuation (τ i ^ d i) ≤
      O.valuation (τ l) ^ P.totalDegree := by
    calc ∏ i ∈ d.support, O.valuation (τ i ^ d i)
        ≤ ∏ i ∈ d.support, O.valuation (τ l) ^ d i := by
          apply Finset.prod_le_prod
          intro i _
          rw [map_pow]
          apply pow_le_pow_left'
          by_cases hi : i = l
          · rw [hi]
          · exact ((O.valuation_le_one_iff _).2 (hτ i hi)).trans hl
      _ = O.valuation (τ l) ^ ∑ i ∈ d.support, d i := Finset.prod_pow_eq_pow_sum _ _ _
      _ ≤ _ := pow_le_pow_right₀ hl (le_totalDegree hd)
  calc _ ≤ 1 * O.valuation (τ l) ^ P.totalDegree := mul_le_mul' h1 h2
    _ = _ := one_mul _

end main_result_69

theorem main_result_69 : cone_lift_transfer_4 := by
  intro h_divisor_2 hML hDL G G' h_inj_result intro_hypothesis_2 h_alg_indep_basis h_span_ideal s n P hP
  obtain ⟨hBs, primitive_recursive_primitive_recursive_approximation_3, hms, hCs⟩ := hP
  have hG : good_function_structure_probabilistic_independence_bounds G := h_inj_result.1
  obtain ⟨C0, valuation_compat_4⟩ := P.nonempty
  have c0_in_log : C0 ∈ P.log := P.sub valuation_compat_4
  obtain ⟨jet_data_structure_analytic_stratification_jets, h_jet_property, h_jet_bound, h_result_6⟩ := (h_alg_indep_basis s n C0.Y (hCs C0 c0_in_log).1).1
  have hns : n ≤ G s := hBs.2.1.trans (hG.lower_tail_sup s).le
  obtain ⟨Hc, h_hc_nonneg, h_c_property, -, h_last_component_10⟩ := h_span_ideal (G s) n hns
  have h_extra_32 : size_bound_class.inverse_and_integer_relation_preservation G := intro_hypothesis_2.1
  have hypotheses_imply_all_satisfying : ∀ C ∈ P.log, (∀ i, bounded_dependence_with_constant (G s) C.Y.τ (C.t i)) ∧
      bounded_dependence_with_constant (G s) C.Y.τ (C.a)⁻¹ := by
    intro C hC
    obtain ⟨h_im_symm, htF, haS⟩ := hCs C hC
    let E : alg_indep_data_algebraic_independence_bounding := alg_indep_data_algebraic_independence_bounding.mk (K := C.Y.K) (τ := Fin n) C.Y.τ h_im_symm.1
    exact ⟨fun i => _root_.bounded_height_framework.height_bound_conjectures_2.Cone.main_result_69.evaluation_divisibility_monotone
      (hG.lower_tail_sup s).le (htF.2 i), (h_extra_32 E s C.a C.a haS haS).2.2.2.1⟩
  have h_closed_range : ∀ C ∈ P.log, ∀ O : ValuationSubring C.Y.K, (∀ l, C.Y.τ l ∈ O) →
      ∀ x, bounded_dependence_with_constant (G s) C.Y.τ x → O.valuation (aeval C.Y.τ Hc * x) ≤ 1 := by
    intro C _ O hO x hx
    have := h_last_component_10 C.Y O x hx 1 le_rfl (fun l => (O.valuation_le_one_iff _).2 (hO l))
    rwa [one_pow] at this
  have h_c0_ne_zero_3 : C0.a ≠ 0 := P.ne C0 c0_in_log
  have h_rewrite_3 : ∀ C : noether_normalization_data P.B, ∀ {R : Type} [CommRing R] [Algebra R P.B.K] [Algebra R C.Y.K]
      [Subsingleton (R →+* C.Y.K)] (c : MvPolynomial (Fin n) R),
      C.ι (aeval P.B.τ c) = aeval C.Y.τ c := by
    intro C R _ _ _ _ c
    rw [_root_.bounded_height_framework.height_bound_conjectures_2.Cone.main_result_69.ring_hom_commutes_aeval_integrality_adjoin_valuation, C.map]
  have hint : ∀ f, P.valid_transition 1 f →
      IsIntegral (ring P.B.τ) (aeval P.B.τ (Hc * jet_data_structure_analytic_stratification_jets) ^ (P.m + 1) * f) := by
    intro f hf
    simp only [cone_cover_data.valid_transition, mul_one, pow_one] at hf
    by_contra hρ
    have h_one_le_rho : ¬ IsIntegral (ring C0.Y.τ) (C0.ι (aeval P.B.τ (Hc * jet_data_structure_analytic_stratification_jets) ^ (P.m + 1) * f)) := by
      intro h
      apply hρ
      refine _root_.bounded_height_framework.height_bound_conjectures_2.Cone.main_result_69.integrality_descends_along_injection C0.ι P.B.τ _ ?_
      rwa [C0.map]
    have h_equivariant_perm := _root_.bounded_height_framework.height_bound_conjectures_2.Cone.main_result_69.transcendence_basis_bot_intermediate_field
      C0.Y.basis
    obtain ⟨q, v, R, B, e, hq, h_weight_cond, h_val_pos, hR, hB, -, h_special_eigvec, hunit⟩ :=
      h_divisor_2 C0.Y.K ⊥ (_root_.bounded_height_framework.height_bound_conjectures_2.Cone.main_result_69.fg_top_preservation_integrality_adjoin_valuation C0.Y.fg) n
        C0.Y.τ h_equivariant_perm _ (fun h => h_one_le_rho (_root_.bounded_height_framework.height_bound_conjectures_2.Cone.main_result_69.integral_preserved_under_subalgebra_containment_intermediate_field_integral_subalgebra
          _ _ (fun x hx =>
            _root_.bounded_height_framework.height_bound_conjectures_2.Cone.main_result_69.adjoin_bot_subset_adjoin_rat hx) h))
    obtain ⟨q', rfl⟩ := _root_.bounded_height_framework.height_bound_conjectures_2.Cone.main_result_69.mv_poly_bot_surjective q
    have hq' : Prime q' := (MulEquiv.prime_iff (MvPolynomial.mapEquiv (Fin n)
      (_root_.bounded_height_framework.height_bound_conjectures_2.Cone.main_result_69.bot_intermediate_field_ring_equiv (K := C0.Y.K)))).1 hq
    set O := v.valuationSubring with h_def_open_set
    have hE := v.isEquiv_valuation_valuationSubring
    have hmem : ∀ x, x ∈ O ↔ v x ≤ 1 := fun x => v.mem_valuationSubring_iff x
    have mul_inv_cancel_3 : ∀ x ∈ R, v x ≤ 1 := fun x hx =>
      h_special_eigvec x ((hB x).2 (_root_.bounded_height_framework.height_bound_conjectures_2.Cone.main_result_69.subalgebra_elem_is_integral R hx))
    have h_mv_poly_prop_2 : ∀ c : MvPolynomial (Fin n) (⊥ : IntermediateField ℚ C0.Y.K),
        aeval C0.Y.τ c ∈ R :=
      fun c => (hR _).2 ⟨c, 1, hq.not_dvd_one, by simp⟩
    have aeval_val_bound : ∀ c : MvPolynomial (Fin n) ℚ, v (aeval C0.Y.τ c) ≤ 1 := fun c => by
      rw [← _root_.bounded_height_framework.height_bound_conjectures_2.Cone.main_result_69.aeval_map_equiv_bot_eq_aeval]
      exact mul_inv_cancel_3 _ (h_mv_poly_prop_2 _)
    have h_mv_poly_prop : ∀ c : MvPolynomial (Fin n) (⊥ : IntermediateField ℚ C0.Y.K),
        ¬ MvPolynomial.mapEquiv (Fin n)
          (_root_.bounded_height_framework.height_bound_conjectures_2.Cone.main_result_69.bot_intermediate_field_ring_equiv (K := C0.Y.K)) q' ∣ c →
        v (aeval C0.Y.τ c) = 1 := by
      intro c hc
      have kernel_nonzero : aeval C0.Y.τ c ≠ 0 := by
        intro h0
        apply hc
        rw [algebraicIndependent_iff.1 h_equivariant_perm.1 c h0]
        exact dvd_zero _
      have hinv : (aeval C0.Y.τ c)⁻¹ ∈ R :=
        (hR _).2 ⟨1, c, hc, by rw [map_one, inv_mul_cancel₀ kernel_nonzero]⟩
      exact _root_.bounded_height_framework.height_bound_conjectures_2.Cone.main_result_69.valuation_unit_if_both_le_one v
        (mul_inv_cancel_3 _ (h_mv_poly_prop_2 c)) (mul_inv_cancel_3 _ hinv) kernel_nonzero
    have h_aeval_val_one : ∀ c : MvPolynomial (Fin n) ℚ, ¬ q' ∣ c → v (aeval C0.Y.τ c) = 1 := by
      intro c hc
      rw [← _root_.bounded_height_framework.height_bound_conjectures_2.Cone.main_result_69.aeval_map_equiv_bot_eq_aeval]
      exact h_mv_poly_prop _ (by rwa [map_dvd_iff])
    have hcont : rationals_and_elements_in_valuation_subring O C0.Y.τ := by
      refine ⟨fun r => (hmem _).2 ?_, fun j => (hmem _).2 ?_⟩
      · have h : (r : C0.Y.K) = aeval C0.Y.τ (MvPolynomial.C r) := by
          rw [aeval_C]
          exact (eq_ratCast (algebraMap ℚ C0.Y.K) r).symm
        rw [h]
        exact aeval_val_bound _
      · have h : C0.Y.τ j = aeval C0.Y.τ (MvPolynomial.X j : MvPolynomial (Fin n) ℚ) :=
          (aeval_X _ _).symm
        rw [h]
        exact aeval_val_bound _
    have h_val_lt_one_15 : O.valuation (aeval C0.Y.τ q') < 1 := by
      rw [_root_.bounded_height_framework.height_bound_conjectures_2.Cone.main_result_69.aeval_map_equiv_bot_eq_aeval] at h_val_pos
      exact hE.lt_one_iff_lt_one.1 h_val_pos
    have h_residue_nonzero : ∀ c : MvPolynomial (Fin n) ℚ, ¬ q' ∣ c → O.valuation (aeval C0.Y.τ c) = 1 :=
      fun c hc => hE.eq_one_iff_eq_one.1 (h_aeval_val_one c hc)
    have h_valuation_7 : C0.ι (aeval P.B.τ (Hc * jet_data_structure_analytic_stratification_jets) ^ (P.m + 1) * f) ∉ O := by
      rw [hmem]
      exact not_le.2 h_weight_cond
    apply h_valuation_7
    have h_quotient_eq : ∀ Y : transcendence_cone_data n, ∀ H : MvPolynomial (Fin n) ℤ,
        aeval Y.τ H = aeval Y.τ (MvPolynomial.map (algebraMap ℤ ℚ) H) :=
      fun Y H => (MvPolynomial.aeval_map_algebraMap ℚ _ _).symm
    have padic_val_bound : ∀ H : MvPolynomial (Fin n) ℤ, O.valuation (aeval C0.Y.τ H) ≤ 1 := fun H =>
      (O.valuation_le_one_iff _).2
        (_root_.bounded_height_framework.height_bound_conjectures_2.Cone.main_result_69.aeval_mem_ring_hom O _ hcont.2 H)
    by_cases h_remainder_bound : q' ∣ MvPolynomial.map (algebraMap ℤ ℚ) (Hc * jet_data_structure_analytic_stratification_jets)
    ·
      set adjoint_action_eigenvalue_bounds := O.comap C0.ι with zero_in_ideal
      have hm0 : ∀ x, C0.ι x ∈ O ↔ x ∈ adjoint_action_eigenvalue_bounds := fun x => ValuationSubring.mem_comap.symm
      have h_log_height_nonneg_2 : ∀ r : ℚ, (r : P.B.K) ∈ adjoint_action_eigenvalue_bounds := fun r => by
        rw [← hm0, map_ratCast]; exact hcont.1 r
      obtain ⟨C, hC, linear_map_algebraic_identities, h_cover_8, hcomap⟩ := P.cover adjoint_action_eigenvalue_bounds h_log_height_nonneg_2
      have exponential_inverse_for_level_two : ∀ x, C.ι x ∈ linear_map_algebraic_identities ↔ x ∈ adjoint_action_eigenvalue_bounds := fun x => by
        rw [← hcomap, ValuationSubring.mem_comap]
      have trace_in_valuation_subring := _root_.bounded_height_framework.height_bound_conjectures_2.Cone.main_result_69.transfer C0.ι adjoint_action_eigenvalue_bounds O hm0
      have membership_transfer_between_jets := _root_.bounded_height_framework.height_bound_conjectures_2.Cone.main_result_69.transfer C.ι adjoint_action_eigenvalue_bounds linear_map_algebraic_identities exponential_inverse_for_level_two
      have in_valuation_subring_2 : rationals_and_elements_in_valuation_subring linear_map_algebraic_identities C.Y.τ := by
        refine ⟨h_cover_8.1, fun j => ?_⟩
        rw [← congrFun C.map j, Function.comp_apply, exponential_inverse_for_level_two, ← hm0]
        rw [← Function.comp_apply (f := C0.ι), C0.map]
        exact hcont.2 j
      have valuation_lt_one_3 : linear_map_algebraic_identities.valuation (aeval C.Y.τ q') < 1 := by
        rw [← h_rewrite_3 C q']
        refine (membership_transfer_between_jets _).2.2.2 ((trace_in_valuation_subring _).2.2.1 ?_)
        rw [h_rewrite_3 C0 q']
        exact h_val_lt_one_15
      have h_not_dvd : ∀ c : MvPolynomial (Fin n) ℚ, ¬ q' ∣ c →
          linear_map_algebraic_identities.valuation (aeval C.Y.τ c) = 1 := by
        intro c hc
        rw [← h_rewrite_3 C c]
        refine (membership_transfer_between_jets _).2.1.2 ((trace_in_valuation_subring _).2.1.1 ?_)
        rw [h_rewrite_3 C0 c]
        exact h_residue_nonzero c hc
      obtain ⟨h_exists_11, h_log_two_nonneg⟩ := (hDL n C.Y linear_map_algebraic_identities).1 q' hq' in_valuation_subring_2 valuation_lt_one_3 h_not_dvd
      obtain ⟨u, hu⟩ := hf.1 C hC linear_map_algebraic_identities h_exists_11 h_cover_8
      have norm_inv_two_complex_le_one := h_closed_range C hC linear_map_algebraic_identities in_valuation_subring_2.2 _ (hypotheses_imply_all_satisfying C hC).2
      have h_valuation_prod : linear_map_algebraic_identities.valuation (aeval C.Y.τ q') * linear_map_algebraic_identities.valuation (multiplicity_limsup C.Y.D u) ≤ 1 := by
        rw [← map_mul]; exact (linear_map_algebraic_identities.valuation_le_one_iff _).2 (h_log_two_nonneg u)
      obtain ⟨r, hr⟩ := h_remainder_bound
      have hr1 : linear_map_algebraic_identities.valuation (aeval C.Y.τ r) ≤ 1 := by
        rw [linear_map_algebraic_identities.valuation_le_one_iff, aeval_def]
        exact MvPolynomial.eval₂_mem (fun i _ => by simpa using in_valuation_subring_2.1 (r.coeff i)) in_valuation_subring_2.2
      have hu2 : linear_map_algebraic_identities.valuation (aeval C.Y.τ jet_data_structure_analytic_stratification_jets) ≤ 1 := (linear_map_algebraic_identities.valuation_le_one_iff _).2
        (_root_.bounded_height_framework.height_bound_conjectures_2.Cone.main_result_69.aeval_mem_ring_hom linear_map_algebraic_identities _ in_valuation_subring_2.2 jet_data_structure_analytic_stratification_jets)
      have h_bounded_scaling_eq : linear_map_algebraic_identities.valuation (aeval C.Y.τ (Hc * jet_data_structure_analytic_stratification_jets)) ≤ linear_map_algebraic_identities.valuation (aeval C.Y.τ q') := by
        rw [h_quotient_eq C.Y, hr, map_mul, map_mul]
        exact mul_le_of_le_one_right' hr1
      have degree_upper_bound : C.a ≠ 0 := P.ne C hC
      have hmid : linear_map_algebraic_identities.valuation (aeval C.Y.τ (Hc * jet_data_structure_analytic_stratification_jets)) * linear_map_algebraic_identities.valuation (C.ι f) ≤
          linear_map_algebraic_identities.valuation (aeval C.Y.τ Hc * (C.a)⁻¹) * linear_map_algebraic_identities.valuation (C.a * C.ι f) := by
        rw [← map_mul, ← map_mul]
        have he : aeval C.Y.τ Hc * (C.a)⁻¹ * (C.a * C.ι f) = aeval C.Y.τ Hc * C.ι f := by
          field_simp
        rw [he, map_mul, map_mul, map_mul]
        exact mul_le_mul' (mul_le_of_le_one_right' hu2) le_rfl
      rw [hm0, ← exponential_inverse_for_level_two, ← linear_map_algebraic_identities.valuation_le_one_iff, map_mul C.ι, map_pow C.ι, h_rewrite_3 C (Hc * jet_data_structure_analytic_stratification_jets),
        map_mul linear_map_algebraic_identities.valuation, map_pow linear_map_algebraic_identities.valuation]
      calc linear_map_algebraic_identities.valuation (aeval C.Y.τ (Hc * jet_data_structure_analytic_stratification_jets)) ^ (P.m + 1) * linear_map_algebraic_identities.valuation (C.ι f)
          = linear_map_algebraic_identities.valuation (aeval C.Y.τ (Hc * jet_data_structure_analytic_stratification_jets)) ^ P.m *
            (linear_map_algebraic_identities.valuation (aeval C.Y.τ (Hc * jet_data_structure_analytic_stratification_jets)) * linear_map_algebraic_identities.valuation (C.ι f)) := by
            rw [pow_succ, mul_assoc]
        _ ≤ linear_map_algebraic_identities.valuation (aeval C.Y.τ q') ^ P.m *
            (1 * linear_map_algebraic_identities.valuation (multiplicity_limsup C.Y.D u) ^ P.m) :=
            mul_le_mul' (pow_le_pow_left' h_bounded_scaling_eq _) (hmid.trans (mul_le_mul' norm_inv_two_complex_le_one hu))
        _ = (linear_map_algebraic_identities.valuation (aeval C.Y.τ q') * linear_map_algebraic_identities.valuation (multiplicity_limsup C.Y.D u)) ^ P.m := by
            rw [one_mul, mul_pow]
        _ ≤ 1 := pow_le_one' h_valuation_prod _
    ·
      have one_le_h : O.valuation (aeval C0.Y.τ (Hc * jet_data_structure_analytic_stratification_jets)) = 1 := by
        rw [h_quotient_eq]; exact h_residue_nonzero _ h_remainder_bound
      rw [map_mul, map_mul] at one_le_h
      have h_valuation_eq_one : O.valuation (aeval C0.Y.τ Hc) = 1 :=
        _root_.bounded_height_framework.height_bound_conjectures_2.Cone.main_result_69.product_le_one_eq_one_integrality_adjoin_valuation (padic_val_bound Hc) (padic_val_bound jet_data_structure_analytic_stratification_jets) one_le_h
      have h_valuation_eq_3 : O.valuation (aeval C0.Y.τ jet_data_structure_analytic_stratification_jets) = 1 :=
        _root_.bounded_height_framework.height_bound_conjectures_2.Cone.main_result_69.product_le_one_eq_one_integrality_adjoin_valuation (padic_val_bound jet_data_structure_analytic_stratification_jets) (padic_val_bound Hc)
          (by rw [mul_comm]; exact one_le_h)
      obtain ⟨log_height_division_bound, -⟩ := (hDL n C0.Y O).1 q' hq' hcont h_val_lt_one_15 h_residue_nonzero
      have height_of_finite_family_nonneg : ∀ i, C0.t i ∈ O := by
        intro i
        have := h_closed_range C0 c0_in_log O hcont.2 _ ((hypotheses_imply_all_satisfying C0 c0_in_log).1 i)
        rwa [map_mul, h_valuation_eq_one, one_mul, O.valuation_le_one_iff] at this
      have h_val_inv_bound : O.valuation (C0.a)⁻¹ ≤ 1 := by
        have := h_closed_range C0 c0_in_log O hcont.2 _ (hypotheses_imply_all_satisfying C0 c0_in_log).2
        rwa [map_mul, h_valuation_eq_one, one_mul] at this
      obtain ⟨u, hu1, h_measure_bound_3⟩ := hf.2 C0 valuation_compat_4 O log_height_division_bound ⟨hcont.1, height_of_finite_family_nonneg⟩
      have homogeneous_poly_deriv_at_zero := h_result_6 O hcont h_valuation_eq_3
      have h_div_closed : ∀ x y, x ∈ O → v y = 1 → x / y ∈ O := fun x y hx hy => by
        rw [hmem, map_div₀, hy, div_one]
        exact (hmem _).1 hx
      have v_le_bound_expr : ∀ z ∈ B, v z = 1 → ∀ j, C0.Y.D j z / z ∈ O := by
        intro z hz coordinate_satisfies_H j
        obtain ⟨c, hc, hint⟩ := _root_.bounded_height_framework.height_bound_conjectures_2.Cone.main_result_69.clear C0.Y.τ _ hq
          R hR z ((hB z).1 hz)
        have hc1 := h_mv_poly_prop c hc
        have v_aeval_eq_one : v (aeval C0.Y.τ c * z) = 1 := by rw [map_mul, hc1, coordinate_satisfies_H, one_mul]
        have h1 : C0.Y.D j (aeval C0.Y.τ c * z) ∈ O := homogeneous_poly_deriv_at_zero _ hint j
        have h2 : C0.Y.D j (aeval C0.Y.τ c) ∈ O :=
          homogeneous_poly_deriv_at_zero _ (_root_.bounded_height_framework.height_bound_conjectures_2.Cone.main_result_69.subalgebra_elem_is_integral _
            (_root_.bounded_height_framework.height_bound_conjectures_2.Cone.main_result_69.aeval_t_in_adjoin_t C0.Y.τ c)) j
        have h_tensor_nonzero : aeval C0.Y.τ c ≠ 0 := fun h => by simp [h] at hc1
        have h_bound_22 : z ≠ 0 := fun h => by simp [h] at coordinate_satisfies_H
        have fiber_product_construction : C0.Y.D j z / z = C0.Y.D j (aeval C0.Y.τ c * z) / (aeval C0.Y.τ c * z) -
            C0.Y.D j (aeval C0.Y.τ c) / aeval C0.Y.τ c := by
          rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
          field_simp
          ring
        rw [fiber_product_construction]
        exact sub_mem (h_div_closed _ _ h1 v_aeval_eq_one) (h_div_closed _ _ h2 hc1)
      have hentry : ∀ j i, C0.Y.D j (u i) / u i ∈ O := by
        intro j i
        have unit_factorization_cond : v (u i) = 1 := hE.eq_one_iff_eq_one.2 (hu1 i)
        obtain ⟨a, ha, b, hb, hvb, hab⟩ := hunit (u i) unit_factorization_cond
        have b_ne_zero_x : b ≠ 0 := fun h => by simp [h] at hvb
        have hva : v a = 1 := by rw [← hab, map_mul, unit_factorization_cond, hvb, one_mul]
        have hy : u i = a / b := (eq_div_iff b_ne_zero_x).2 hab
        have fiber_product_construction : C0.Y.D j (u i) / u i = C0.Y.D j a / a - C0.Y.D j b / b := by
          have hane : a ≠ 0 := fun h => by simp [h] at hva
          rw [hy, Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
          field_simp
        rw [fiber_product_construction]
        exact sub_mem (v_le_bound_expr a ha hva j) (v_le_bound_expr b hb hvb j)
      have h_fderiv_dot : O.valuation (multiplicity_limsup C0.Y.D u) ≤ 1 :=
        (O.valuation_le_one_iff _).2 (_root_.bounded_height_framework.height_bound_conjectures_2.Cone.main_result_69.det_mem_valuation_subring_intermediate_field_integral_subalgebra O _
          fun j i => hentry j i)
      rw [← O.valuation_le_one_iff, map_mul C0.ι, map_pow C0.ι, h_rewrite_3 C0 (Hc * jet_data_structure_analytic_stratification_jets),
        map_mul O.valuation, map_pow O.valuation, map_mul (aeval C0.Y.τ), map_mul O.valuation,
        h_valuation_eq_one, h_valuation_eq_3, one_mul, one_pow, one_mul]
      have he : C0.ι f = (C0.a)⁻¹ * (C0.a * C0.ι f) := by field_simp
      rw [he, map_mul]
      calc O.valuation (C0.a)⁻¹ * O.valuation (C0.a * C0.ι f)
          ≤ 1 * O.valuation (multiplicity_limsup C0.Y.D u) ^ P.m := mul_le_mul' h_val_inv_bound h_measure_bound_3
        _ ≤ 1 := by rw [one_mul]; exact pow_le_one' h_fderiv_dot _
  have h_tau_fixed : ∀ C : noether_normalization_data P.B, ∀ k, C.Y.τ k = C.ι (P.B.τ k) := fun C k => (congrFun C.map k).symm
  set E := P.m * (Hc * jet_data_structure_analytic_stratification_jets).totalDegree + jet_data_structure_analytic_stratification_jets.totalDegree + G (G s) with h_e_def_2
  have hdc : Hc.totalDegree ≤ G^[2] s := h_c_property.1
  have hdu : jet_data_structure_analytic_stratification_jets.totalDegree ≤ G^[1] s := h_jet_bound.1
  have d_le_h : (Hc * jet_data_structure_analytic_stratification_jets).totalDegree ≤ G^[3] s :=
    (totalDegree_mul _ _).trans (hG.c_plus_8_le_C hdc (hG.up hdu (by norm_num)))
  have m_ge_three : P.m ≤ G^[3] s := hms.trans (hG.le_iterate_self 3 s)
  have lie_adj_intertwining : E ≤ G^[6] s :=
    hG.c_plus_8_le_C (hG.c_plus_8_le_C (hG.entropy_subadditive m_ge_three d_le_h) (hG.up hdu (by norm_num)))
      (hG.up (show G (G s) ≤ G^[2] s from le_rfl) (by norm_num))
  set s' := G^[6] s with hs'
  have hinf : ∀ f, P.valid_transition 1 f → ∀ l O, inverse_update_valuation_condition P.B.τ l O →
      aeval P.B.τ (Hc * jet_data_structure_analytic_stratification_jets) ^ (P.m + 1) * f / P.B.τ l ^ s' ∈ O := by
    intro f hf l O hO
    simp only [cone_cover_data.valid_transition, mul_one, pow_one] at hf
    have hQ : ∀ r : ℚ, (r : P.B.K) ∈ O := (hO 0).1.1
    obtain ⟨C, hC, linear_map_algebraic_identities, h_cover_8, hcomap⟩ := P.cover O hQ
    have exponential_inverse_for_level_two : ∀ x, C.ι x ∈ linear_map_algebraic_identities ↔ x ∈ O := fun x => by
      rw [← hcomap, ValuationSubring.mem_comap]
    have tr := _root_.bounded_height_framework.height_bound_conjectures_2.Cone.main_result_69.transfer C.ι O linear_map_algebraic_identities exponential_inverse_for_level_two
    have hz2 : C.ι ∘ Function.update P.B.τ l (P.B.τ l)⁻¹ =
        Function.update C.Y.τ l (C.Y.τ l)⁻¹ := by
      funext k
      by_cases hk : k = l
      · subst hk; simp [h_tau_fixed C]
      · simp [Function.update_of_ne hk, h_tau_fixed C]
    have hAI : inverse_update_valuation_condition C.Y.τ l linear_map_algebraic_identities := by
      show ∀ h, uniformly_small_element h linear_map_algebraic_identities (Function.update C.Y.τ l (C.Y.τ l)⁻¹) l
      rw [← hz2]
      intro h
      obtain ⟨⟨-, norm_inv_two_complex_le_one⟩, hlt, h_product_bound_4⟩ := hO h
      refine ⟨⟨h_cover_8.1, fun j => (exponential_inverse_for_level_two _).2 (norm_inv_two_complex_le_one j)⟩, (tr _).2.2.2 hlt, fun c hcb hcd => ?_⟩
      rw [← _root_.bounded_height_framework.height_bound_conjectures_2.Cone.main_result_69.ring_hom_commutes_aeval_integrality_adjoin_valuation]
      exact (tr _).2.1.2 (h_product_bound_4 c hcb hcd)
    obtain ⟨h_exists_11, h_log_two_nonneg⟩ := (hDL n C.Y linear_map_algebraic_identities).2.1 l hAI
    obtain ⟨u, hu⟩ := hf.1 C hC linear_map_algebraic_identities h_exists_11 h_cover_8
    have complexification_tensor_lift : linear_map_algebraic_identities.valuation (multiplicity_limsup C.Y.D u) ≤ 1 := (linear_map_algebraic_identities.valuation_le_one_iff _).2 (h_log_two_nonneg u)
    obtain ⟨⟨-, norm_nonneg_z⟩, h_finite_family, -⟩ := hAI 0
    have tau_in_identities : ∀ k, k ≠ l → C.Y.τ k ∈ linear_map_algebraic_identities := fun k hk => by
      simpa [Function.update_of_ne hk] using norm_nonneg_z k
    have g_nonzero_tau : C.Y.τ l ≠ 0 := C.Y.basis.1.ne_zero l
    have hlt' : linear_map_algebraic_identities.valuation (C.Y.τ l)⁻¹ < 1 := by simpa using h_finite_family
    set T := linear_map_algebraic_identities.valuation (C.Y.τ l) with hT
    have analytic_approx : 1 ≤ T := le_of_lt ((Valuation.one_lt_val_iff _ g_nonzero_tau).2 hlt')
    have homogeneous_poly_eval_bound_galois_valuation_analytic_structure : ∀ k, linear_map_algebraic_identities.valuation (C.Y.τ k) ≤ T := by
      intro k
      by_cases hk : k = l
      · rw [hk]
      · exact ((linear_map_algebraic_identities.valuation_le_one_iff _).2 (tau_in_identities k hk)).trans analytic_approx
    have norm_inv_two_complex_le_one := h_last_component_10 C.Y linear_map_algebraic_identities _ (hypotheses_imply_all_satisfying C hC).2 T analytic_approx homogeneous_poly_eval_bound_galois_valuation_analytic_structure
    have hH := _root_.bounded_height_framework.height_bound_conjectures_2.Cone.main_result_69.valuation_aeval_bound_integrality_adjoin_valuation linear_map_algebraic_identities C.Y.τ l tau_in_identities analytic_approx
      (Hc * jet_data_structure_analytic_stratification_jets)
    have h_valuation_bound_9 := _root_.bounded_height_framework.height_bound_conjectures_2.Cone.main_result_69.valuation_aeval_bound_integrality_adjoin_valuation linear_map_algebraic_identities C.Y.τ l tau_in_identities analytic_approx
      jet_data_structure_analytic_stratification_jets
    have degree_upper_bound : C.a ≠ 0 := P.ne C hC
    have fiber_product_construction : C.ι (aeval P.B.τ (Hc * jet_data_structure_analytic_stratification_jets) ^ (P.m + 1) * f) =
        aeval C.Y.τ (Hc * jet_data_structure_analytic_stratification_jets) ^ P.m * aeval C.Y.τ jet_data_structure_analytic_stratification_jets * (aeval C.Y.τ Hc * (C.a)⁻¹) *
          (C.a * C.ι f) := by
      rw [map_mul C.ι, map_pow C.ι, h_rewrite_3 C (Hc * jet_data_structure_analytic_stratification_jets), map_mul (aeval C.Y.τ)]
      field_simp
      ring
    have complex_sign_to_zmod2 : linear_map_algebraic_identities.valuation (C.ι (aeval P.B.τ (Hc * jet_data_structure_analytic_stratification_jets) ^ (P.m + 1) * f)) ≤ T ^ E := by
      rw [fiber_product_construction, map_mul, map_mul, map_mul, map_pow]
      calc _ ≤ (T ^ (Hc * jet_data_structure_analytic_stratification_jets).totalDegree) ^ P.m * T ^ jet_data_structure_analytic_stratification_jets.totalDegree * T ^ G (G s) * 1 :=
            mul_le_mul' (mul_le_mul' (mul_le_mul' (pow_le_pow_left' hH _) h_valuation_bound_9) norm_inv_two_complex_le_one)
              (hu.trans (pow_le_one' complexification_tensor_lift _))
        _ = T ^ E := by
            rw [mul_one, ← pow_mul, ← pow_add, ← pow_add, h_e_def_2, Nat.mul_comm P.m]
    rw [← exponential_inverse_for_level_two, map_div₀, map_pow, ← h_tau_fixed C l, ← linear_map_algebraic_identities.valuation_le_one_iff, map_div₀, map_pow]
    have hpos : 0 < T ^ s' := lt_of_lt_of_le zero_lt_one (one_le_pow₀ analytic_approx)
    exact (div_le_one₀ hpos).2 (complex_sign_to_zmod2.trans (pow_le_pow_right₀ analytic_approx lie_adj_intertwining))
  have h_rat_expansion : has_rational_expansion s' P.B.τ :=
    _root_.bounded_height_framework.height_bound_conjectures_2.Cone.main_result_69.genericity_monotone_in_degree_field (hG.le_iterate_self 6 s) hBs
  obtain ⟨N, e, he, h_deformation⟩ := (h_alg_indep_basis s' n P.B h_rat_expansion).2.1
  have g_iterate_bound : G s' = G^[7] s := (Function.iterate_succ_apply' G 6 s).symm
  have hc0 : aeval P.B.τ (Hc * jet_data_structure_analytic_stratification_jets) ≠ 0 := by
    rw [← MvPolynomial.aeval_map_algebraMap ℚ]
    intro h0
    apply mul_ne_zero h_hc_nonneg h_jet_property
    have := (injective_iff_map_eq_zero _).1 P.B.basis.1 _ h0
    exact MvPolynomial.map_injective _ (algebraMap ℤ ℚ).injective_int (by simpa using this)
  have h_second_component_18 : main_estimates_and_descent (G (G s) + G s) (Hc * jet_data_structure_analytic_stratification_jets) :=
    (bounded_poly_closure_properties_holds (Fin n) Empty _ _ Hc jet_data_structure_analytic_stratification_jets).2.2.2.2.2.2.1 h_c_property h_jet_bound
  have hHp := (bounded_poly_closure_properties_holds (Fin n) Empty (G (G s) + G s) 0 (Hc * jet_data_structure_analytic_stratification_jets) (Hc * jet_data_structure_analytic_stratification_jets)).2.2.2.2.2.2.2.1
    h_second_component_18 (P.m + 1)
  have log_height_upper_bound_height_bounds_and_monotonicity : (P.m + 1) * (G (G s) + G s) ≤ G s' := by
    rw [g_iterate_bound]
    have h1 : P.m + 1 ≤ G^[1] s := by
      have := hG.lower_tail_sup s; simp only [Function.iterate_one]; omega
    refine hG.up (i := 4) (hG.entropy_subadditive (hG.up (i := 1) h1 (by norm_num))
      (hG.c_plus_8_le_C (show G (G s) ≤ G^[2] s from le_rfl)
        (hG.up (i := 1) (show G s ≤ G^[1] s from le_rfl) (by norm_num)))) (by norm_num)
  have b_le_approximation : main_estimates_and_descent (G s') ((Hc * jet_data_structure_analytic_stratification_jets) ^ (P.m + 1)) :=
    (bounded_poly_closure_properties_holds (Fin n) Empty _ _ ((Hc * jet_data_structure_analytic_stratification_jets) ^ (P.m + 1)) ((Hc * jet_data_structure_analytic_stratification_jets) ^ (P.m + 1))).1 log_height_upper_bound_height_bounds_and_monotonicity hHp
  obtain ⟨choice_I2_lower_bound, -⟩ := P.one
  let schwarz_lemma_monotonicity : alg_indep_data_algebraic_independence_bounding := alg_indep_data_algebraic_independence_bounding.mk (K := P.B.K) (τ := Fin n) P.B.τ hBs.1
  have h_tendsto_10 : ∀ k, bounded_dependence_with_constant (G s') P.B.τ (P.B.τ k) := fun k =>
    _root_.bounded_height_framework.height_bound_conjectures_2.Cone.main_result_69.evaluation_divisibility_monotone
      (hG.1 (hG.le_iterate_self 6 s))
      ((h_extra_32 schwarz_lemma_monotonicity s (P.y choice_I2_lower_bound) (P.y choice_I2_lower_bound) (primitive_recursive_primitive_recursive_approximation_3.2 choice_I2_lower_bound) (primitive_recursive_primitive_recursive_approximation_3.2 choice_I2_lower_bound)).2.2.2.2.1 k)
  have h_intro_var_46 : size_bound_class.number_field_p_adic_transfer G := intro_hypothesis_2.2.1
  set c := aeval P.B.τ (Hc * jet_data_structure_analytic_stratification_jets) ^ (P.m + 1) with h_c_def_4
  have hc' : c ≠ 0 := pow_ne_zero _ hc0
  refine ⟨N, fun i => e i * c⁻¹, ⟨he.1.trans ?_, fun i => ?_⟩, ?_⟩
  · rw [g_iterate_bound]; exact h_inj_result.le (i := 7) le_rfl (by norm_num)
  · let w : Option (Fin n) → P.B.K := fun o => o.elim (e i) P.B.τ
    have hw : ∀ o, bounded_dependence_with_constant (G s') schwarz_lemma_monotonicity.y (w o) := by
      intro o; cases o with
      | none => exact he.2 i
      | some k => exact h_tendsto_10 k
    have hq : bounded_rational_expression (G s') w (e i * c⁻¹) := by
      refine ⟨MvPolynomial.X none, rename some ((Hc * jet_data_structure_analytic_stratification_jets) ^ (P.m + 1)), ?_,
        (bounded_poly_closure_properties_holds (Fin n) (Option (Fin n)) (G s') 0 ((Hc * jet_data_structure_analytic_stratification_jets) ^ (P.m + 1))
          ((Hc * jet_data_structure_analytic_stratification_jets) ^ (P.m + 1))).2.2.2.2.2.2.2.2.2.1 b_le_approximation some, ?_, ?_⟩
      · have h1 := (bounded_poly_closure_properties_holds (Option (Fin n)) Empty 0 0 0 0).2.2.1 none
        exact (bounded_poly_closure_properties_holds _ Empty 1 _ (MvPolynomial.X none) (MvPolynomial.X none)).1
          (by have := hG.lower_tail_sup s'; omega) h1
      · rw [aeval_rename]; simpa [w, Function.comp_def, h_c_def_4] using hc'
      · rw [aeval_rename, MvPolynomial.aeval_X]
        have : aeval (w ∘ some) ((Hc * jet_data_structure_analytic_stratification_jets) ^ (P.m + 1)) = c := by
          simp [w, Function.comp_def, h_c_def_4]
        rw [this]; simp [w]; field_simp
    have := (h_intro_var_46 schwarz_lemma_monotonicity (G s') (Option (Fin n))).1 w (e i * c⁻¹) hw hq
    refine _root_.bounded_height_framework.height_bound_conjectures_2.Cone.main_result_69.evaluation_divisibility_monotone ?_ this
    rw [g_iterate_bound]
    exact h_inj_result.le (i := 8) (show G (G^[7] s) ≤ G^[8] s from
      (Function.iterate_succ_apply' G 7 s).symm.le) (by norm_num)
  · intro f hf
    have hx := h_deformation (c * f) (hint f hf) (hinf f hf)
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 hx
    refine (Submodule.mem_span_range_iff_exists_fun ℚ).2 ⟨a, ?_⟩
    have : f = (c * f) * c⁻¹ := by field_simp
    rw [this, ← ha, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_mul_assoc]

end bounded_height_framework.height_bound_conjectures_2.Cone
