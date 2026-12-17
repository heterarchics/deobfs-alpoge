module

public import Proofs.valuation_subring_reduction_2
public import Mathlib.Algebra.Polynomial.Derivative

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.gaussian_theta_transformations.field_jacobian_criterion_main.valuation_subring_reduction
open Polynomial
open scoped NNReal

variable {E N : Type*} [Field E] [Field N] [Algebra E N] [FiniteDimensional E N]
  {w : Valuation N ℝ≥0}

private theorem reduce_coeq (x : w.valuationSubring) :
    reduce w (x : N) = IsLocalRing.residue _ x := by
  unfold reduce
  split_ifs with h
  · rfl
  · exact absurd ((w.mem_valuationSubring_iff _).1 x.2) h

private theorem residue_zero_implies_valuation_lt_one {x : w.valuationSubring}
    (hx : IsLocalRing.residue _ x = 0) : w (x : N) < 1 := by
  rw [← reduce_coeq] at hx
  exact (reduce_eq_zero_iff_lt_one ((w.mem_valuationSubring_iff _).1 x.2)).1 hx

private theorem valuation_sub_le_one_of_sub {x z : N} (hx : w x ≤ 1) (hz : w z ≤ 1) : w (x - z) ≤ 1 :=
  (w.map_sub x z).trans (max_le hx hz)

private theorem ring_hom_commutes_with_coeff_of_linear_product {ι F : Type*} [FunLike F N N] [RingHomClass F N N] (φ : F)
    (S : Finset ι) (a : ι → N) (n : ℕ) :
    φ ((∏ q ∈ S, (X - C (a q))).coeff n) = (∏ q ∈ S, (X - C (φ (a q)))).coeff n := by
  change (φ : N →+* N) _ = _
  rw [← coeff_map, Polynomial.map_prod]
  simp

private theorem linear_product_lifts_to_valuation_subring {ι : Type*} (S : Finset ι) (a : ι → N) (ha : ∀ q, w (a q) ≤ 1) :
    ∏ q ∈ S, (X - C (a q)) = (∏ q ∈ S, (X - C (⟨a q, (w.mem_valuationSubring_iff _).2 (ha q)⟩ :
      w.valuationSubring))).map w.valuationSubring.subtype := by
  simp [Polynomial.map_prod]

private theorem coeff_of_linear_product_has_val_le_one {ι : Type*} (S : Finset ι) (a : ι → N)
    (ha : ∀ q, w (a q) ≤ 1) (n : ℕ) : w ((∏ q ∈ S, (X - C (a q))).coeff n) ≤ 1 := by
  rw [linear_product_lifts_to_valuation_subring S a ha, coeff_map]
  exact (w.mem_valuationSubring_iff _).1 (Subtype.property _)

private theorem coeff_diff_of_congruent_linear_products_lt_one {ι : Type*} (S : Finset ι) (a b : ι → N)
    (ha : ∀ q, w (a q) ≤ 1) (hb : ∀ q, w (b q) ≤ 1)
    (hab : ∀ q ∈ S, reduce w (a q) = reduce w (b q)) (n : ℕ) :
    w ((∏ q ∈ S, (X - C (a q))).coeff n - (∏ q ∈ S, (X - C (b q))).coeff n) < 1 := by
  rw [linear_product_lifts_to_valuation_subring S a ha, linear_product_lifts_to_valuation_subring S b hb, coeff_map, coeff_map, ← map_sub,
    ValuationSubring.coe_subtype]
  apply residue_zero_implies_valuation_lt_one
  rw [map_sub, sub_eq_zero, ← coeff_map, ← coeff_map, Polynomial.map_prod, Polynomial.map_prod]
  refine congrArg (fun P : (short_element_data w)[X] => P.coeff n) (Finset.prod_congr rfl fun q hq => ?_)
  simp only [Polynomial.map_sub, map_X, map_C]
  rw [← reduce_coeq, ← reduce_coeq]
  exact congrArg (fun c => X - C c) (hab q hq)

private theorem eval_of_linear_product_lt_one {ι : Type*} {S : Finset ι} {a : ι → N} {y : N}
    (ha : ∀ q, w (a q) ≤ 1) (hy1 : w y ≤ 1) {q0 : ι} (zero_character_bounded_denominator : q0 ∈ S) (h0 : w (y - a q0) < 1) :
    w ((∏ q ∈ S, (X - C (a q))).eval y) < 1 := by
  classical
  simp only [eval_prod, eval_sub, eval_X, eval_C]
  rw [← Finset.mul_prod_erase S (fun q => y - a q) zero_character_bounded_denominator, map_mul, map_prod]
  exact (mul_le_of_le_one_right zero_le
    (Finset.prod_le_one fun q _ => valuation_sub_le_one_of_sub hy1 (ha q))).trans_lt h0

private theorem derivative_eval_of_linear_product_eq_one {ι : Type*} {S : Finset ι} {a : ι → N} {y : N}
    (ha : ∀ q, w (a q) ≤ 1) (hy1 : w y ≤ 1) {q0 : ι} (zero_character_bounded_denominator : q0 ∈ S) (h0 : w (y - a q0) < 1)
    (kernel_nonzero : ∀ q ∈ S, q ≠ q0 → ¬ w (y - a q) < 1) :
    w ((∏ q ∈ S, (X - C (a q))).derivative.eval y) = 1 := by
  classical
  rw [derivative_prod_finset, eval_finsetSum, ← Finset.add_sum_erase S _ zero_character_bounded_denominator]
  simp only [derivative_sub, derivative_X, derivative_C, sub_zero, mul_one, eval_prod, eval_sub,
    eval_X, eval_C]
  have main : w (∏ q ∈ S.erase q0, (y - a q)) = 1 := by
    rw [map_prod]
    refine Finset.prod_eq_one fun q hq => ?_
    exact le_antisymm (valuation_sub_le_one_of_sub hy1 (ha q))
      (not_lt.1 (kernel_nonzero q (Finset.mem_of_mem_erase hq) (Finset.ne_of_mem_erase hq)))
  have epsilon_index : w (∑ q ∈ S.erase q0, ∏ b ∈ S.erase q, (y - a b)) < 1 := by
    refine w.map_sum_lt one_ne_zero fun q hq => ?_
    rw [← Finset.mul_prod_erase (S.erase q) (fun b => y - a b)
      (Finset.mem_erase.2 ⟨(Finset.ne_of_mem_erase hq).symm, zero_character_bounded_denominator⟩), map_mul, map_prod]
    exact (mul_le_of_le_one_right zero_le
      (Finset.prod_le_one fun b _ => valuation_sub_le_one_of_sub hy1 (ha b))).trans_lt h0
  rw [w.map_add_eq_of_lt_left (main ▸ epsilon_index), main]
theorem exists_factor_nonvanishing_derivative {y : N} (hy1 : w y ≤ 1) (hy : ∀ ι ∈ valuation_trivial_on_small_subgroup E w, ι y = y) :
    ∃ P : N[X], (∀ i, w (P.coeff i) ≤ 1 ∧ (∀ ι ∈ valuation_trivial_on_small_subgroup E w, ι (P.coeff i) = P.coeff i) ∧
      ∀ ρ ∈ graded_decompose_map E w, w (ρ (P.coeff i) - P.coeff i) < 1) ∧
      w (P.eval y) < 1 ∧ w (P.derivative.eval y) = 1 := by
  classical
  let F : quotient_automorphism_group E w → N := fun q => representative_of_quotient_class E w q y
  have spectrum_map_composition : ∀ q, w (F q) ≤ 1 := fun q => ((representative_in_preserving_subgroup q) y).trans_le hy1
  have hFI : ∀ q, ∀ ι ∈ valuation_trivial_on_small_subgroup E w, ι (F q) = F q := fun q => fixed_point_preserved_by_valuation_automorphism hy (representative_in_preserving_subgroup q)
  let one : quotient_automorphism_group E w := QuotientGroup.mk (⟨1, (graded_decompose_map E w).one_mem⟩ : graded_decompose_map E w)
  have house_one_le_one_house_function_and_theta_polynomials : F one = y := (representative_agrees_on_fixed_points (graded_decompose_map E w).one_mem hy).trans (AlgEquiv.one_apply y)
  have : Nonempty (quotient_automorphism_group E w) := ⟨one⟩
  let r : quotient_automorphism_group E w → short_element_data w := fun q => reduce w (F q)
  have box_extension_bound : ∀ p q, r p = r q ↔ w (F p - F q) < 1 := fun p q =>
    reduce_eq_iff_lt_one (spectrum_map_composition p) (spectrum_map_composition q)
  let if_then_pick : quotient_automorphism_group E w → quotient_automorphism_group E w := fun q => Function.invFun r (r q)
  have generic_point_eq : ∀ q, r (if_then_pick q) = r q := fun q => Function.invFun_eq ⟨q, rfl⟩
  let S : Finset (quotient_automorphism_group E w) := Finset.univ.image if_then_pick
  have h_single_in_set : ∀ q, if_then_pick q ∈ S := fun q => Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have hS : ∀ q ∈ S, if_then_pick q = q := by
    intro q hq
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hq
    change Function.invFun r (r (if_then_pick p)) = Function.invFun r (r p)
    rw [generic_point_eq]
  have hinj : ∀ p ∈ S, ∀ q ∈ S, r p = r q → p = q := by
    intro p hp q hq h
    rw [← hS p hp, ← hS q hq]
    change Function.invFun r (r p) = Function.invFun r (r q)
    rw [h]
  have zero_character_bounded_denominator : if_then_pick one ∈ S := h_single_in_set one
  have h0 : w (y - F (if_then_pick one)) < 1 := by
    have h := (box_extension_bound _ _).1 (generic_point_eq one)
    rwa [house_one_le_one_house_function_and_theta_polynomials, ← neg_sub, Valuation.map_neg] at h
  have kernel_nonzero : ∀ q ∈ S, q ≠ if_then_pick one → ¬ w (y - F q) < 1 := by
    intro q hq h_q_ne_zero_2 h
    refine h_q_ne_zero_2 (hinj q hq _ zero_character_bounded_denominator ?_)
    rw [generic_point_eq, box_extension_bound, house_one_le_one_house_function_and_theta_polynomials, ← neg_sub, Valuation.map_neg]
    exact h
  refine ⟨∏ q ∈ S, (X - C (F q)), fun i => ⟨coeff_of_linear_product_has_val_le_one S F spectrum_map_composition i, fun ι hι => ?_,
    fun ρ hρ => ?_⟩, eval_of_linear_product_lt_one spectrum_map_composition hy1 zero_character_bounded_denominator h0, derivative_eval_of_linear_product_eq_one spectrum_map_composition hy1 zero_character_bounded_denominator h0 kernel_nonzero⟩
  · rw [ring_hom_commutes_with_coeff_of_linear_product]
    simp only [fun q => hFI q ι hι]
  · let ρ' : graded_decompose_map E w := ⟨ρ, hρ⟩
    have equivariant_rho : ∀ q, ρ (F q) = F (ρ' • q) := fun q => equivariant_map_commutes_with_galois_action hρ q hy
    let t : quotient_automorphism_group E w → quotient_automorphism_group E w := fun q => if_then_pick (ρ' • q)
    have ht : Set.InjOn t S := by
      intro p hp q hq h
      have h1 := congrArg r h
      change r (if_then_pick (ρ' • p)) = r (if_then_pick (ρ' • q)) at h1
      rw [generic_point_eq, generic_point_eq, box_extension_bound, ← equivariant_rho, ← equivariant_rho, ← map_sub, hρ] at h1
      exact hinj p hp q hq ((box_extension_bound p q).2 h1)
    have himage : S.image t = S :=
      Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.2 fun q _ => h_single_in_set _)
        (Finset.card_image_of_injOn ht).ge
    have dg_deg_bot_eq : ∏ q ∈ S, (X - C (F (t q))) = ∏ q ∈ S, (X - C (F q)) := by
      rw [← Finset.prod_image (f := fun q => X - C (F q)) ht, himage]
    rw [ring_hom_commutes_with_coeff_of_linear_product, ← dg_deg_bot_eq]
    simp only [equivariant_rho]
    exact coeff_diff_of_congruent_linear_products_lt_one S _ _ (fun q => spectrum_map_composition _) (fun q => spectrum_map_composition _)
      (fun q _ => (generic_point_eq (ρ' • q)).symm) i

end bounded_height_framework_2.gaussian_theta_transformations.field_jacobian_criterion_main.valuation_subring_reduction
