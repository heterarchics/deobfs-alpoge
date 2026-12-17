import Proofs.nonarch_valuation_classes
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Minpoly.Field

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.binary_tree

namespace integrality_valuation_characterization

open Polynomial
open scoped NNReal

variable {K : Type} [Field K]

theorem monic_poly_root_valuation_le_one (v : Valuation K ℝ≥0) {f : K[X]} (hf : f.Monic) (hc : ∀ i, v (f.coeff i) ≤ 1)
    {x : K} (hx : f.eval x = 0) : v x ≤ 1 := by
  by_contra h
  push Not at h
  set n := f.natDegree with hn
  have hsum : f.eval x = ∑ i ∈ Finset.range n, f.coeff i * x ^ i + x ^ n := by
    rw [eval_eq_sum_range, Finset.sum_range_succ, hf.coeff_natDegree, one_mul]
  have hxn : x ^ n = -∑ i ∈ Finset.range n, f.coeff i * x ^ i := by
    rw [hsum] at hx
    linear_combination hx
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · rw [h0] at hxn
    simp at hxn
  have hle : v (x ^ n) ≤ v x ^ (n - 1) := by
    rw [hxn, Valuation.map_neg]
    refine v.map_sum_le fun i hi => ?_
    rw [v.map_mul, v.map_pow]
    calc v (f.coeff i) * v x ^ i ≤ 1 * v x ^ (n - 1) :=
          mul_le_mul' (hc i) (pow_le_pow_right₀ h.le (by simp at hi; omega))
      _ = v x ^ (n - 1) := one_mul _
  rw [v.map_pow] at hle
  exact absurd hle (not_le.2 (pow_lt_pow_right₀ h (by omega)))

theorem product_coeff_valuation_le_one_integrality_valuation_characterization (v : Valuation K ℝ≥0) {p q : K[X]} (hp : ∀ i, v (p.coeff i) ≤ 1)
    (hq : ∀ i, v (q.coeff i) ≤ 1) (i : ℕ) : v ((p * q).coeff i) ≤ 1 := by
  rw [coeff_mul]
  exact v.map_sum_le fun x _ => by rw [v.map_mul]; exact mul_le_one' (hp _) (hq _)

theorem prod_linear_factors_coeff_valuation_le_one (v : Valuation K ℝ≥0) (m : Multiset K) (hm : ∀ r ∈ m, v r ≤ 1) :
    ∀ i, v ((m.map fun a => X - C a).prod.coeff i) ≤ 1 := by
  induction m using Multiset.induction_on with
  | empty => intro i; simp only [Multiset.map_zero, Multiset.prod_zero, coeff_one]; split_ifs <;> simp
  | cons a m ih =>
    rw [Multiset.map_cons, Multiset.prod_cons]
    refine product_coeff_valuation_le_one_integrality_valuation_characterization v (fun j => ?_) (ih fun r hr => hm r (Multiset.mem_cons_of_mem hr))
    have ha := hm a (Multiset.mem_cons_self a m)
    rw [coeff_sub, coeff_X, coeff_C]
    refine (Valuation.map_sub v _ _).trans (max_le ?_ ?_) <;> split_ifs <;> simp [ha]

theorem rational_valuation_bounded_implies_integral [CharZero K] (v : Valuation K ℝ≥0) (frame_derivative_formula : ∀ q : ℚ, v (q : K) ≤ 1) : valuation_trivial_on_base_valuation_implication_chain_2 v := by
  intro n hn
  have h1 := frame_derivative_formula n
  have h2 := frame_derivative_formula (n : ℚ)⁻¹
  have hmul : v (n : K) * v (((n : ℚ)⁻¹ : ℚ) : K) = 1 := by
    rw [← v.map_mul, Rat.cast_inv, Rat.cast_natCast, mul_inv_cancel₀ (by exact_mod_cast hn), v.map_one]
  rw [Rat.cast_natCast] at h1
  refine le_antisymm h1 ?_
  calc 1 = v n * v (((n : ℚ)⁻¹ : ℚ) : K) := hmul.symm
    _ ≤ v n * 1 := by gcongr
    _ = v n := mul_one _


theorem finish [CharZero K] (s : Finset K) {d : ℕ}
    (g : MvPolynomial (Fin d) ℚ →ₐ[ℚ] Algebra.adjoin ℚ (s : Set K)) (hg : g.IsIntegral)
    (β : Valuation K ℝ≥0) (hβ : ∀ p, β ((Algebra.adjoin ℚ (s : Set K)).val (g p)) ≤ 1) :
    valuation_trivial_on_base_valuation_implication_chain_2 β ∧ ∀ a ∈ s, β a ≤ 1 := by
  refine ⟨rational_valuation_bounded_implies_integral β fun q => ?_, fun a ha => ?_⟩
  · have h := hβ (algebraMap ℚ _ q)
    rwa [g.commutes, AlgHom.commutes, eq_ratCast] at h
  · obtain ⟨f, h_nat_degree_bound_3, homogeneous_form_eval_diophantine_approximation_main_2⟩ := hg ⟨a, Algebra.subset_adjoin ha⟩
    let φ : MvPolynomial (Fin d) ℚ →+* K := (Algebra.adjoin ℚ (s : Set K)).val.toRingHom.comp g.toRingHom
    refine monic_poly_root_valuation_le_one β (f := f.map φ) (h_nat_degree_bound_3.map φ) (fun i => ?_) ?_
    · rw [coeff_map]
      exact hβ _
    · rw [eval_map]
      have h := congrArg (Algebra.adjoin ℚ (s : Set K)).val.toRingHom homogeneous_form_eval_diophantine_approximation_main_2
      rw [Polynomial.hom_eval₂, map_zero] at h
      exact h

theorem sup_det_log_bound (hE : valuation_extension_property_valuation_norm_height_bounds) (hD : fraction_ring_valuation_separation_valuation_norm_height_bounds_2) [IsAlgClosed K] {P : Type} [CommRing P] [IsDomain P]
    [UniqueFactorizationMonoid P] (φ : P →+* K) (hφ : Function.Injective φ) (y : K)
    (hy : ¬ ∃ f : P[X], f.Monic ∧ f.eval₂ φ y = 0) :
    ∃ β : Valuation K ℝ≥0, (∀ p, β (φ p) ≤ 1) ∧ 1 < β y := by
  let ι : FractionRing P →+* K := IsFractionRing.lift hφ
  have hι : ∀ p, ι (algebraMap P (FractionRing P) p) = φ p := IsFractionRing.lift_algebraMap hφ
  let _ : Algebra (FractionRing P) K := ι.toAlgebra
  by_cases halg : IsAlgebraic (FractionRing P) y
  · have hint : IsIntegral (FractionRing P) y := halg.isIntegral
    set q := minpoly (FractionRing P) y with hq
    have hqm : q.Monic := minpoly.monic hint
    have hq_mem : q.eval₂ ι y = 0 := minpoly.aeval (FractionRing P) y
    obtain ⟨i, hc⟩ : ∃ i, q.coeff i ∉ (algebraMap P (FractionRing P)).range := by
      by_contra cubic_diophantine_bound_for_helper_fn
      push Not at cubic_diophantine_bound_for_helper_fn
      obtain ⟨f, hf, -, hfm⟩ := lifts_and_degree_eq_and_monic
        ((lifts_iff_coeff_lifts q).2 fun n => RingHom.mem_range.1 (cubic_diophantine_bound_for_helper_fn n)) hqm
      refine hy ⟨f, hfm, ?_⟩
      have hcomp : φ = ι.comp (algebraMap P (FractionRing P)) := RingHom.ext fun p => (hι p).symm
      rw [hcomp, ← eval₂_map, hf, hq_mem]
    obtain ⟨β, h_prime_factor, h_beta_bound_2⟩ := hD P (FractionRing P) (q.coeff i) hc
    obtain ⟨w, hw⟩ := hE (FractionRing P) K β
    have hw' : ∀ a, w (ι a) = β a := hw
    obtain ⟨r, hr, hwr⟩ : ∃ r, q.eval₂ ι r = 0 ∧ 1 < w r := by
      by_contra hno
      push Not at hno
      have hsplit : ((q.map ι).roots.map fun a => X - C a).prod = q.map ι :=
        prod_multiset_X_sub_C_of_monic_of_roots_card_eq (hqm.map ι) IsAlgClosed.card_roots_eq_natDegree
      have h := prod_linear_factors_coeff_valuation_le_one w (q.map ι).roots (fun r hr => hno r ?_) i
      · rw [hsplit, coeff_map, hw'] at h
        exact absurd h (not_le.2 h_beta_bound_2)
      · rw [mem_roots (hqm.map ι).ne_zero, IsRoot.def, eval_map] at hr
        exact hr
    have : Fact (Irreducible q) := ⟨minpoly.irreducible hint⟩
    let e1 : AdjoinRoot q →+* K := AdjoinRoot.lift ι y hq_mem
    let e2 : AdjoinRoot q →+* K := AdjoinRoot.lift ι r hr
    let _ : Algebra (AdjoinRoot q) K := e1.toAlgebra
    obtain ⟨weight_vector_root_height_bounds_3_3, h_decomp_7⟩ := hE (AdjoinRoot q) K (w.comap e2)
    have h_weight_vector_eq : ∀ a, weight_vector_root_height_bounds_3_3 (e1 a) = w (e2 a) := h_decomp_7
    refine ⟨weight_vector_root_height_bounds_3_3, fun p => ?_, ?_⟩
    · have h1 : φ p = e1 (AdjoinRoot.of q (algebraMap P (FractionRing P) p)) := by
        simp [e1, hι]
      have h2 : e2 (AdjoinRoot.of q (algebraMap P (FractionRing P) p)) = ι (algebraMap P (FractionRing P) p) := by
        simp [e2]
      rw [h1, h_weight_vector_eq, h2, hw']
      exact h_prime_factor p
    · have h1 : y = e1 (AdjoinRoot.root q) := (AdjoinRoot.lift_root (h := hq_mem)).symm
      have h2 : e2 (AdjoinRoot.root q) = r := AdjoinRoot.lift_root (h := hr)
      rw [h1, h_weight_vector_eq, h2]
      exact hwr
  · have hy0 : y ≠ 0 := by
      rintro rfl
      exact halg isAlgebraic_zero
    have pred_trace : Transcendental (FractionRing P) y⁻¹ := fun h => halg (by simpa using h.inv)
    let j : (FractionRing P)[X] →+* K := (aeval y⁻¹ : (FractionRing P)[X] →ₐ[FractionRing P] K).toRingHom
    have hj : Function.Injective j := transcendental_iff_injective.1 pred_trace
    let ι2 : FractionRing (FractionRing P)[X] →+* K := IsFractionRing.lift hj
    have h_card_bound_11 : ∀ p, ι2 (algebraMap _ (FractionRing (FractionRing P)[X]) p) = j p :=
      IsFractionRing.lift_algebraMap hj
    let _ : Algebra (FractionRing (FractionRing P)[X]) K := ι2.toAlgebra
    have hX : algebraMap (FractionRing P)[X] (FractionRing (FractionRing P)[X]) X ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 X_ne_zero
    have hc : (algebraMap (FractionRing P)[X] (FractionRing (FractionRing P)[X]) X)⁻¹ ∉
        (algebraMap (FractionRing P)[X] (FractionRing (FractionRing P)[X])).range := by
      rintro ⟨p, hp⟩
      have h1 : algebraMap (FractionRing P)[X] (FractionRing (FractionRing P)[X]) (X * p) =
          algebraMap (FractionRing P)[X] (FractionRing (FractionRing P)[X]) 1 := by
        rw [map_mul, hp, mul_inv_cancel₀ hX, map_one]
      exact not_isUnit_X (IsUnit.of_mul_eq_one _ (IsFractionRing.injective _ _ h1))
    obtain ⟨β, h_prime_factor, h_beta_bound_2⟩ := hD (FractionRing P)[X] (FractionRing (FractionRing P)[X]) _ hc
    obtain ⟨w, hw⟩ := hE (FractionRing (FractionRing P)[X]) K β
    have hw' : ∀ a, w (ι2 a) = β a := hw
    refine ⟨w, fun p => ?_, ?_⟩
    · have h : φ p = ι2 (algebraMap _ _ (C (algebraMap P (FractionRing P) p))) := by
        rw [h_card_bound_11]
        simp only [j, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C]
        exact (hι p).symm
      rw [h, hw']
      exact h_prime_factor _
    · have h : y = ι2 (algebraMap (FractionRing P)[X] (FractionRing (FractionRing P)[X]) X)⁻¹ := by
        rw [map_inv₀, h_card_bound_11]
        simp [j]
      rw [h, hw']
      exact h_beta_bound_2

theorem torsion_point_exponential (hE : valuation_extension_property_valuation_norm_height_bounds) (hD : fraction_ring_valuation_separation_valuation_norm_height_bounds_2) [CharZero K] [IsAlgClosed K] (s : Finset K) (y : K)
    (hy : ¬ IsIntegral (Algebra.adjoin ℚ (s : Set K)) y) :
    ∃ β : Valuation K ℝ≥0, valuation_trivial_on_base_valuation_implication_chain_2 β ∧ (∀ a ∈ s, β a ≤ 1) ∧ 1 < β y := by
  have : Algebra.FiniteType ℚ (Algebra.adjoin ℚ (s : Set K)) :=
    Algebra.FiniteType.adjoin_of_finite s.finite_toSet
  obtain ⟨d, g, hinj, hint⟩ := exists_integral_inj_algHom_of_fg ℚ (Algebra.adjoin ℚ (s : Set K))
  let φ : MvPolynomial (Fin d) ℚ →+* K := (Algebra.adjoin ℚ (s : Set K)).val.toRingHom.comp g.toRingHom
  have hφ : Function.Injective φ := Subtype.val_injective.comp hinj
  obtain ⟨β, hβ, h_beta_y_coord_eq⟩ := sup_det_log_bound hE hD φ hφ y (by
    rintro ⟨f, hfm, hf⟩
    refine hy ⟨f.map g.toRingHom, hfm.map _, ?_⟩
    rw [eval₂_map]
    exact hf)
  obtain ⟨h1, h2⟩ := finish s g hint β hβ
  exact ⟨β, h1, h2, h_beta_y_coord_eq⟩

end integrality_valuation_characterization

open integrality_valuation_characterization in
theorem lift_preserves_integral_consequence : statement_triple_implies_integral := fun hE hD K _ _ _ s y h => by
  by_contra hy
  obtain ⟨β, hβ, hs, hy'⟩ := torsion_point_exponential hE hD s y hy
  exact absurd (h β hβ hs) (not_le.2 hy')

end bounded_height_framework.scheme_height_bounds.binary_tree
