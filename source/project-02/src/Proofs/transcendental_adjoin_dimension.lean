import Proofs.hahn_series_valuation_5
import Proofs.transcendental_independence_bound
import Proofs.valuation_ring_integral_order

noncomputable section

open Module Filter IntermediateField
open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.Field.herbrand_dimension_formula_2
open integral_covering_and_lifting integral_covering_and_lifting.coefficient_bundle
open differential_operator_structure (order_gap_property)

variable {k K : Type} [Field k] [Field K] [Algebra k K] {g : ℕ} {A : Subalgebra k k⸨X⸩}
  {j : K →ₐ[k] k⸨X⸩} {ι : A →ₐ[k] K}

theorem transcendental_from_nonrange (j : K →ₐ[k] k⸨X⸩) {φ : K} (hφ : φ ∉ (algebraMap k K).range) :
    Transcendental k φ := by
  have key {f : K} (hf : IsAlgebraic k f) : 0 ≤ (j f).order := by
    obtain ⟨P, hP⟩ := exists_valuation_subring j
    exact (hP f).1 ((integral_iff_valuation_subring_membership_valuation_order_and_truncation 0 f).1 hf.isIntegral.tower_top P
      (fun a => (hP _).2 (order_of_algebra_map_is_zero j a).ge) P.zero_mem)
  intro h
  obtain ⟨a, ha | ha⟩ := exists_element_with_small_valuation_difference j (key h)
  · exact hφ ⟨a, ha.symm⟩
  · have := key (h.isIntegral.sub (isIntegral_algebraMap (x := a))).isAlgebraic.inv
    rw [order_neg_of_inverse_valuation_ring_integral_closure] at this
    omega

theorem finite_dim_transfer_via_transcendental (c : pair_with_step_bound) (h : order_gap_property g A) (hι : ∀ a, j (ι a) = a)
    (hK : ∀ f, ∃ a b : A, b ≠ 0 ∧ f * ι b = ι a) {φ : K} (hφ : Transcendental k φ) : FiniteDimensional k⟮φ⟯ K := by
  have h0 {a : A} (a0 : a ≠ 0) : ι a ≠ 0 := fun e => a0 (Subtype.ext (by rw [← hι, e, map_zero]; rfl))
  have ev (f : A) : ∀ᶠ d in atTop, f ∈ step_three A d :=
    eventually_atTop.2 ⟨(-f.1.order).toNat, fun d hd => mem_val_order_iff.2 (by omega)⟩
  have mul {x y : A} {d e : ℕ} (hx : x ∈ step_three A d) (hy : y ∈ step_three A e) : x * y ∈ step_three A (d + e) := by
    by_cases h : x * y = 0
    · exact h ▸ zero_mem _
    rw [mem_val_order_iff] at *
    rw [MulMemClass.coe_mul, HahnSeries.order_mul (by simpa using left_ne_zero_of_mul h)
      (by simpa using right_ne_zero_of_mul h)]
    omega
  have pow {x : A} {d : ℕ} (hx : x ∈ step_three A d) (i : ℕ) : x ^ i ∈ step_three A (i * d) := by
    rw [mem_val_order_iff] at *
    rw [SubmonoidClass.coe_pow, HahnSeries.order_pow, nsmul_eq_mul]
    push_cast
    nlinarith
  choose p q q0 hq using hK
  obtain ⟨D, ha, hb⟩ := ((ev (p φ)).and (ev (q φ))).exists
  refine Module.rank_lt_aleph0_iff.1 ((rank_le (n := D) fun s hs => ?_).trans_lt (Cardinal.natCast_lt_aleph0))
  have hd : ∏ y ∈ s, q y ≠ 0 := Finset.prod_ne_zero_iff.2 fun y _ => q0 y
  have (y : s) : ∃ z, ι z = y * ι (∏ y ∈ s, q y) := by
    obtain ⟨e, he⟩ := Finset.dvd_prod_of_mem q y.2
    exact ⟨p y * e, by rw [he, map_mul, map_mul, ← hq, mul_assoc]⟩
  choose z hz using this
  obtain ⟨E, hE⟩ := (eventually_all.2 fun y => ev (z y)).exists
  obtain ⟨_, hle, -⟩ := val_submodule_finite_dimensional c h ((E + 1) * D + E)
  let v (x : Fin (E + 2) × s) : step_three A ((E + 1) * D + E) := ⟨p φ ^ x.1.1 * q φ ^ (E + 1 - x.1.1) * z x.2, by
    convert mul (mul (pow ha x.1) (pow hb (E + 1 - x.1))) (hE x.2) using 3
    rw [← add_mul, Nat.add_sub_cancel' (Nat.le_of_lt_succ x.1.2)]⟩
  have frame_derivative_formula : LinearIndependent k v := by
    refine .of_comp (LinearMap.mulLeft k (ι (q φ) ^ (E + 1) * ι (∏ y ∈ s, q y))⁻¹ ∘ₗ ι.toLinearMap ∘ₗ
      (step_three A _).subtype) ?_
    convert (transcendental_linear_independence_product hφ hs).comp (fun x : Fin (E + 2) × s => (x.1.1, x.2))
      fun x y e => Prod.ext (Fin.ext (Prod.ext_iff.1 e).1) (Prod.ext_iff.1 e).2 using 1
    funext x
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt_succ x.1.2)
    have := h0 (q0 φ)
    have := h0 hd
    simp only [v, Function.comp, LinearMap.comp_apply, LinearMap.mulLeft_apply, Submodule.subtype_apply,
      AlgHom.toLinearMap_apply, map_mul, map_pow, hz, ← hq, hm, Nat.add_sub_cancel_left, pow_add, mul_pow]
    field_simp
  have := frame_derivative_formula.fintype_card_le_finrank.trans hle
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe] at this
  nlinarith

end bounded_height_framework.height_bound_conjectures_2.Field.herbrand_dimension_formula_2
