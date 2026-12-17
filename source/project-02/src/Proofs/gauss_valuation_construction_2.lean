import Proofs.empty_module_5
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.RingTheory.Valuation.ExtendToLocalization

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.Val

open reduced_basis_valuation IntermediateField Polynomial
open scoped NNReal

namespace gauss_valuation_construction

variable {k : Type} [Field k]

theorem gauss_val_nonneg (hP : gauss_norm_exists) (β : Valuation k ℝ≥0) (c : k) {ρ : ℝ} (hρ : 0 < ρ)
    (p : k[X]) : 0 ≤ val_ev_dominated_by_const (weight_function_sieve_bilinear_intersection_axioms β) p c ρ := by
  obtain ⟨j, hj⟩ := (hP k β c ρ hρ).is_match_at p
  rw [hj]
  exact mul_nonneg (NNReal.coe_nonneg _) (pow_nonneg hρ.le _)

def gauss_valuation_on_polynomial_ring (hP : gauss_norm_exists) (β : Valuation k ℝ≥0) (c : k) (ρ : ℝ) (hρ : 0 < ρ) :
    Valuation k[X] ℝ≥0 where
  toFun p := (val_ev_dominated_by_const (weight_function_sieve_bilinear_intersection_axioms β) p c ρ).toNNReal
  map_zero' := by
    show (val_ev_dominated_by_const (weight_function_sieve_bilinear_intersection_axioms β) 0 c ρ).toNNReal = 0
    rw [((hP k β c ρ hρ).zero 0).2 rfl, Real.toNNReal_zero]
  map_one' := by
    show (val_ev_dominated_by_const (weight_function_sieve_bilinear_intersection_axioms β) 1 c ρ).toNNReal = 1
    have h := (hP k β c ρ hρ).const 1
    rw [map_one, map_one, NNReal.coe_one] at h
    rw [h, Real.toNNReal_one]
  map_mul' p q := by
    show (val_ev_dominated_by_const (weight_function_sieve_bilinear_intersection_axioms β) (p * q) c ρ).toNNReal =
      (val_ev_dominated_by_const (weight_function_sieve_bilinear_intersection_axioms β) p c ρ).toNNReal * (val_ev_dominated_by_const (weight_function_sieve_bilinear_intersection_axioms β) q c ρ).toNNReal
    rw [(hP k β c ρ hρ).mul p q, Real.toNNReal_mul (gauss_val_nonneg hP β c hρ p)]
  map_add_le_max' p q := by
    show (val_ev_dominated_by_const (weight_function_sieve_bilinear_intersection_axioms β) (p + q) c ρ).toNNReal ≤
      max (val_ev_dominated_by_const (weight_function_sieve_bilinear_intersection_axioms β) p c ρ).toNNReal (val_ev_dominated_by_const (weight_function_sieve_bilinear_intersection_axioms β) q c ρ).toNNReal
    exact (Real.toNNReal_le_toNNReal ((hP k β c ρ hρ).add p q)).trans
      (Monotone.map_max (fun _ _ h => Real.toNNReal_le_toNNReal h)).le

theorem gauss_valuation_coe_real (hP : gauss_norm_exists) (β : Valuation k ℝ≥0) (c : k) (ρ : ℝ) (hρ : 0 < ρ)
    (p : k[X]) : (gauss_valuation_on_polynomial_ring hP β c ρ hρ p : ℝ) = val_ev_dominated_by_const (weight_function_sieve_bilinear_intersection_axioms β) p c ρ :=
  Real.coe_toNNReal _ (gauss_val_nonneg hP β c hρ p)

theorem gauss_valuation_support_contains_nonzero_divisors (hP : gauss_norm_exists) (β : Valuation k ℝ≥0) (c : k) (ρ : ℝ) (hρ : 0 < ρ) :
    nonZeroDivisors k[X] ≤ (gauss_valuation_on_polynomial_ring hP β c ρ hρ).supp.primeCompl := by
  intro p hp
  rw [mem_nonZeroDivisors_iff_ne_zero] at hp
  change p ∉ (gauss_valuation_on_polynomial_ring hP β c ρ hρ).supp
  rw [Valuation.mem_supp_iff]
  intro h0
  apply hp
  apply ((hP k β c ρ hρ).zero p).1
  rw [← gauss_valuation_coe_real hP β c ρ hρ, h0, NNReal.coe_zero]

def gauss_valuation_on_rational_functions (hP : gauss_norm_exists) (β : Valuation k ℝ≥0) (c : k) (ρ : ℝ) (hρ : 0 < ρ) :
    Valuation (RatFunc k) ℝ≥0 :=
  (gauss_valuation_on_polynomial_ring hP β c ρ hρ).extendToLocalization (gauss_valuation_support_contains_nonzero_divisors hP β c ρ hρ) (RatFunc k)

theorem system_covers_pair (hE : counting_bound_axioms.algebraic_valuation_extension) (hP : gauss_norm_exists) {K : Type} [Field K] [Algebra k K]
    (β : Valuation k ℝ≥0) (x : K) (c : k) (ρ : ℝ) (hρ : 0 < ρ) (hx : Transcendental k x)
    (halg : Algebra.IsAlgebraic k⟮x⟯ K) : ∃ w, local_data_structure_discriminant_height_main β x c ρ w := by
  let e := RatFunc.algEquivOfTranscendental x hx
  let v : Valuation k⟮x⟯ ℝ≥0 := (gauss_valuation_on_rational_functions hP β c ρ hρ).comap e.symm.toRingEquiv.toRingHom
  obtain ⟨w, hw⟩ := hE k⟮x⟯ K v
  refine ⟨w, fun p => ?_⟩
  have h1 : aeval x p = algebraMap k⟮x⟯ K (aeval (AdjoinSimple.gen k x) p) := by
    rw [← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen]
  rw [h1, hw, ← gauss_valuation_coe_real hP β c ρ hρ]
  congr 1
  simp [v, e, gauss_valuation_on_rational_functions, Valuation.comap_apply]

theorem valuation_s_positive (β : Valuation k ℝ≥0) {e : k} (he : e ≠ 0) : (0 : ℝ) < β e := by
  have h : β e ≠ 0 := (Valuation.ne_zero_iff β).2 he
  exact_mod_cast pos_iff_ne_zero.2 h

theorem valuation_approximation_forward (hP : gauss_norm_exists) {K : Type} [Field K] [Algebra k K]
    (β : Valuation k ℝ≥0) (x : K) (c e : k) (he : e ≠ 0) (w : Valuation K ℝ≥0)
    (hD : local_data_structure_discriminant_height_main β x c (β e) w) :
    valuation_subring_condition_Frame β w ((x - algebraMap k K c) / algebraMap k K e) := by
  have L := hP k β c (β e) (valuation_s_positive β he)
  have h_final_4 : β e ≠ 0 := (Valuation.ne_zero_iff β).2 he
  have hc : ∀ a, w (algebraMap k K a) = β a := by
    intro a
    have h := hD (C a)
    rw [aeval_C, L.const] at h
    exact_mod_cast h
  intro c'
  refine ⟨hc c', ?_⟩
  have hK : algebraMap k K e ≠ 0 := (_root_.map_ne_zero _).2 he
  have h2 : (x - algebraMap k K c) / algebraMap k K e - algebraMap k K c' =
      aeval x (X - C (c + e * c')) / algebraMap k K e := by
    rw [map_sub, aeval_X, aeval_C, map_add, map_mul]
    field_simp
    ring
  rw [h2, map_div₀, hc e]
  have h3 := hD (X - C (c + e * c'))
  rw [L.lin, show c - (c + e * c') = -(e * c') by ring, Valuation.map_neg, map_mul] at h3
  have h5 : w (aeval x (X - C (c + e * c'))) = β e * max 1 (β c') := by
    apply NNReal.coe_injective
    rw [h3]
    push_cast
    rw [mul_max_of_nonneg _ _ (NNReal.coe_nonneg _), mul_one]
  rw [h5, mul_div_cancel_left₀ _ h_final_4]

theorem valuation_approximation_backward (hP : gauss_norm_exists) {K : Type} [Field K] [Algebra k K] [IsAlgClosed k]
    (β : Valuation k ℝ≥0) (x : K) (c e : k) (he : e ≠ 0) (w : Valuation K ℝ≥0)
    (hG : valuation_subring_condition_Frame β w ((x - algebraMap k K c) / algebraMap k K e)) : local_data_structure_discriminant_height_main β x c (β e) w := by
  have L := hP k β c (β e) (valuation_s_positive β he)
  have h_final_4 : β e ≠ 0 := (Valuation.ne_zero_iff β).2 he
  have hK : algebraMap k K e ≠ 0 := (_root_.map_ne_zero _).2 he
  have hc : ∀ a, w (algebraMap k K a) = β a := fun a => (hG a).1
  have hC : ∀ a, (w (aeval x (C a)) : ℝ) = val_ev_dominated_by_const (weight_function_sieve_bilinear_intersection_axioms β) (C a) c (β e) := by
    intro a
    rw [aeval_C, hc, L.const]
  have hM : ∀ p q, (w (aeval x p) : ℝ) = val_ev_dominated_by_const (weight_function_sieve_bilinear_intersection_axioms β) p c (β e) →
      (w (aeval x q) : ℝ) = val_ev_dominated_by_const (weight_function_sieve_bilinear_intersection_axioms β) q c (β e) →
      (w (aeval x (p * q)) : ℝ) = val_ev_dominated_by_const (weight_function_sieve_bilinear_intersection_axioms β) (p * q) c (β e) := by
    intro p q hp hq
    rw [map_mul, map_mul, NNReal.coe_mul, hp, hq, L.mul]
  have hL : ∀ r, (w (aeval x (X - C r)) : ℝ) = val_ev_dominated_by_const (weight_function_sieve_bilinear_intersection_axioms β) (X - C r) c (β e) := by
    intro r
    have h2 : aeval x (X - C r) = algebraMap k K e *
        ((x - algebraMap k K c) / algebraMap k K e - algebraMap k K ((r - c) / e)) := by
      rw [map_sub, aeval_X, aeval_C, map_div₀, map_sub]
      field_simp
      ring
    rw [h2, map_mul, (hG _).2, hc, L.lin, map_div₀, Valuation.map_sub_swap β c r,
      NNReal.coe_mul, NNReal.coe_max, NNReal.coe_one, NNReal.coe_div,
      mul_max_of_nonneg _ _ (NNReal.coe_nonneg _), mul_one,
      mul_div_cancel₀ _ (NNReal.coe_ne_zero.2 h_final_4)]
  intro p
  have H_product_rule : ∀ s : Multiset k, (w (aeval x (s.map fun a => X - C a).prod) : ℝ) =
      val_ev_dominated_by_const (weight_function_sieve_bilinear_intersection_axioms β) (s.map fun a => X - C a).prod c (β e) := by
    intro s
    induction s using Multiset.induction_on with
    | empty =>
      rw [Multiset.map_zero, Multiset.prod_zero, ← C_1]
      exact hC 1
    | cons a s ih =>
      rw [Multiset.map_cons, Multiset.prod_cons]
      exact hM _ _ (hL a) ih
  rw [← C_leadingCoeff_mul_prod_multiset_X_sub_C (IsAlgClosed.card_roots_eq_natDegree (p := p))]
  exact hM _ _ (hC _) (H_product_rule _)

end gauss_valuation_construction

open gauss_valuation_construction in
theorem valuation_implication_chain_main_valuation_main_theorems_3 : valuation_implication_chain_valuation_main_theorems := by
  intro hE hP k K _ _ _ β x c
  refine ⟨fun ρ hρ hx halg => system_covers_pair hE hP β x c ρ hρ hx halg, fun _ e he w => ?_⟩
  exact ⟨valuation_approximation_forward hP β x c e he w, valuation_approximation_backward hP β x c e he w⟩

end bounded_height_framework.scheme_height_bounds.Val
