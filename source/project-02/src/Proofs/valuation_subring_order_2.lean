import Proofs.valuation_order_transfer
import Proofs.valuation_coefficient_vanishing
import Proofs.integral_closure_division
import Proofs.field_product_formula

noncomputable section
open Module Filter IntermediateField
open scoped LaurentSeries
namespace bounded_height_framework.height_bound_conjectures_2.mordell_heights_and_laurent_derivatives
open bounded_height_framework.height_bound_conjectures_2.Field

namespace existence_of_special_generator

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem transcendental_symmetry {φ y : K} (hy : Transcendental k y)
    (h : IsAlgebraic (Algebra.adjoin k {φ}) y) : IsAlgebraic (Algebra.adjoin k {y}) φ := by
  by_contra hφ
  have h1 : AlgebraicIndependent k (fun o : Option Unit => o.elim φ fun _ => y) := by
    refine AlgebraicIndependent.option_iff.2 ⟨algebraicIndependent_unique_type_iff.2 hy, ?_⟩
    rwa [Set.range_const]
  have h2 := (algebraicIndependent_equiv (Equiv.swap none (some ()))).2 h1
  have h3 := (AlgebraicIndependent.option_iff (x := fun _ : Unit => φ) (a := y)).1 (by
    convert h2 using 1
    funext o
    rcases o with _ | _ <;> simp [Equiv.swap_apply_left, Equiv.swap_apply_right])
  exact h3.2 (by rwa [Set.range_const])

theorem finite_dim_transfer_via_transcendental {φ y : K} [FiniteDimensional k⟮φ⟯ K] (hy : Transcendental k y) :
    FiniteDimensional k⟮y⟯ K := by
  have h : IsAlgebraic (Algebra.adjoin k {φ}) y := isAlgebraic_adjoin_iff.1 (Algebra.IsAlgebraic.isAlgebraic y)
  have h' : IsIntegral k⟮y⟯ φ := (isAlgebraic_adjoin_iff.2 (transcendental_symmetry hy h)).isIntegral
  have hle : k⟮φ⟯ ≤ (IntermediateField.adjoin k⟮y⟯ {φ}).restrictScalars k :=
    adjoin_simple_le_iff.2 (mem_adjoin_simple_self _ φ)
  have := adjoin.finiteDimensional h'
  let _ := (inclusion hle).toRingHom.toAlgebra
  have : IsScalarTower k⟮φ⟯ ((IntermediateField.adjoin k⟮y⟯ {φ}).restrictScalars k) K :=
    .of_algebraMap_eq fun _ => rfl
  have : Module.Finite ((IntermediateField.adjoin k⟮y⟯ {φ}).restrictScalars k) K :=
    .of_restrictScalars_finite k⟮φ⟯ _ K
  have : Module.Finite (IntermediateField.adjoin k⟮y⟯ {φ}) K := this
  exact Module.Finite.trans (IntermediateField.adjoin k⟮y⟯ {φ}) K

theorem complement_of_add_submonoid_finite (S : AddSubmonoid ℕ) {a : ℕ} (ha : a ∈ S) (ha' : a + 1 ∈ S) : {i | i ∉ S}.Finite := by
  refine (Set.finite_Iio (a * a)).subset fun i hi => ?_
  by_contra hlt
  simp only [Set.mem_Iio, not_lt] at hlt
  have key : (i / a - i % a) • a + (i % a) • (a + 1) = i := by
    rcases a.eq_zero_or_pos with rfl | h0
    · simp
    obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le ((Nat.mod_lt i h0).le.trans ((Nat.le_div_iff_mul_le h0).2 hlt))
    have := Nat.div_add_mod i a
    rw [hc] at this ⊢
    simp only [smul_eq_mul, Nat.add_sub_cancel_left]
    linarith
  exact hi (key ▸ add_mem (nsmul_mem ha _) (nsmul_mem ha' _))

variable (j : K →ₐ[k] k⸨X⸩)

include j in
theorem integral_element_order_nonneg {x : K} (hx : IsIntegral k x) : 0 ≤ (j x).order := by
  obtain ⟨Q, hQ⟩ := exists_valuation_subring j
  have h0 : IsIntegral (Algebra.adjoin k {(0 : K)}) x := hx.tower_top
  exact (hQ x).1 ((integral_iff_valuation_subring_membership_valuation_order_and_truncation (k := k) 0 x).1 h0 Q (fun a => (hQ _).2 (order_of_algebra_map_is_zero j a).ge)
    ((hQ 0).2 (by simp)))

include j in
theorem integral_element_in_range_valuation_subring_order_characterization {x : K} (hx : IsIntegral k x) : x ∈ (algebraMap k K).range := by
  obtain ⟨a, rfl | h⟩ := exists_element_with_small_valuation_difference j (integral_element_order_nonneg j hx)
  · exact ⟨a, rfl⟩
  have hi : IsIntegral k (x - algebraMap k K a) := hx.sub isIntegral_algebraMap
  have := integral_element_order_nonneg j hi.isAlgebraic.inv.isIntegral
  rw [order_neg_of_inverse_valuation_ring_integral_closure] at this
  omega

theorem transcendental_from_order_one {y : K} (hy : (j y).order ≠ 0) : Transcendental k y := fun ha =>
  hy (by obtain ⟨a, rfl⟩ := integral_element_in_range_valuation_subring_order_characterization j ha.isIntegral; exact order_of_algebra_map_is_zero j a)

include j in
theorem mem_range_of_valuation_subring_membership {f : K} (hf : ∀ P : ValuationSubring K, (∀ a, algebraMap k K a ∈ P) → f ∈ P) :
    f ∈ (algebraMap k K).range := by
  have : Algebra.IsIntegral k (Algebra.adjoin k {(0 : K)}) :=
    Algebra.IsIntegral.adjoin fun x hx => hx ▸ isIntegral_zero
  exact integral_element_in_range_valuation_subring_order_characterization j (isIntegral_trans f ((integral_iff_valuation_subring_membership_valuation_order_and_truncation 0 f).2 fun P hP _ => hf P hP))

theorem valuation_subring_order_characterization : (∀ y, y ∈ valuation_adjoin_subalgebra j ↔ ∃ f, field_membership_via_valuation_subring j f ∧ j f = y) ∧
    ∀ P : ValuationSubring K, (∀ a, algebraMap k K a ∈ P) → (∀ y ∈ P, 0 ≤ (j y).order) →
      ∀ y, 0 ≤ (j y).order → y ∈ P := by
  refine ⟨fun y => ⟨fun hy => ?_, fun ⟨f, hf, e⟩ => Algebra.subset_adjoin ⟨f, hf, e⟩⟩,
    fun P hk hP y hy => ?_⟩
  · induction hy using Algebra.adjoin_induction with
    | mem x hx => exact hx
    | algebraMap a => exact ⟨algebraMap k K a, fun P h _ => h a, j.commutes a⟩
    | add x y _ _ hx hy =>
      obtain ⟨⟨f, hf, rfl⟩, h, hh, rfl⟩ := And.intro hx hy
      exact ⟨f + h, fun P a b => P.add_mem _ _ (hf P a b) (hh P a b), map_add j f h⟩
    | mul x y _ _ hx hy =>
      obtain ⟨⟨f, hf, rfl⟩, h, hh, rfl⟩ := And.intro hx hy
      exact ⟨f * h, fun P a b => P.mul_mem _ _ (hf P a b) (hh P a b), map_mul j f h⟩
  · obtain ⟨a, rfl | ha⟩ := exists_element_with_small_valuation_difference j hy
    · exact hk a
    obtain h | h := P.mem_or_inv_mem (y - algebraMap k K a)
    · simpa using P.add_mem _ _ h (hk a)
    · have := hP _ h
      rw [order_neg_of_inverse_valuation_ring_integral_closure] at this
      omega

theorem order_nonpositive_for_special_element {f : K} (hf : field_membership_via_valuation_subring j f) : (j f).order ≤ 0 := by
  by_contra h
  obtain ⟨a, rfl⟩ := mem_range_of_valuation_subring_membership j (f := f) fun P hP => by
    by_cases hz : ∃ z ∈ P, (j z).order < 0
    · exact hf P hP hz
    · exact (valuation_subring_order_characterization j).2 P hP (fun z element_in_b => not_lt.1 fun h => hz ⟨z, element_in_b, h⟩) _ (not_le.1 h).le
  exact h (order_of_algebra_map_is_zero j a).le

theorem exists_element_negative_order [PerfectField k] (cl : frame_element_transcendence) (sl : herbrand_dimension_formula_2.power_condition) {φ t : K}
    [FiniteDimensional k⟮φ⟯ K] (ht : (j t).order = 1) : ∃ y, field_membership_via_valuation_subring j y ∧ (j y).order < 0 := by
  by_contra! hno
  have h1 := transcendental_from_order_one j (y := t) (by omega)
  have h0 := transcendental_from_order_one j (y := t⁻¹) (by rw [order_neg_of_inverse_valuation_ring_integral_closure]; omega)
  have := finite_dim_transfer_via_transcendental (φ := φ) h1
  have : FiniteDimensional k⟮t⁻¹⟯ K := finite_dim_transfer_via_transcendental (φ := φ) h0
  obtain ⟨c, hc⟩ := sl k K t⁻¹ h0 ‹_›
  rw [show k⟮t⁻¹⟯ = k⟮t⟯ from le_antisymm (adjoin_simple_le_iff.2 (inv_mem (mem_adjoin_simple_self k t)))
    (adjoin_simple_le_iff.2 (inv_mem_iff.1 (mem_adjoin_simple_self k t⁻¹)))] at hc
  obtain ⟨m, hm⟩ : ∃ m : ℕ, c + 1 < m := ⟨c.toNat + 2, by omega⟩
  have key : ((m * finrank k⟮t⟯ K : ℕ) : ℤ) ≤ finrank k (integral_submodule_height_bound_conjectures_3 k t⁻¹ m) + c := by
    push_cast
    linarith [(abs_le.1 (hc m)).1]
  obtain ⟨z, hz, hzt, element_in_b⟩ := perfect_field_pole_construction cl j h1 ht
  obtain ⟨W, _, hW, noetherian_implies_local_constancy⟩ := perfect_field_integral_approximation h1 m
  obtain ⟨Q, hQ⟩ := exists_valuation_subring j
  have hL := (cl k K t⁻¹ h0 ‹_›).2.2.2.1 m
  rw [inv_inv] at hL
  simp only [inv_pow, div_inv_eq_mul] at hL
  have hn : m ≤ m * finrank k⟮t⟯ K := Nat.le_mul_of_pos_right _ finrank_pos
  have : FiniteDimensional k (integral_submodule_height_bound_conjectures_3 k t⁻¹ m) := .of_finrank_pos (by omega)
  have it : IsIntegral (Algebra.adjoin k {t}) t :=
    isIntegral_algebraMap (x := (⟨t, Algebra.self_mem_adjoin_singleton k t⟩ : Algebra.adjoin k {t}))
  let R := (integralClosure (Algebra.adjoin k {t}) K).toSubmodule.restrictScalars k
  let T := R.mkQ ∘ₗ (integral_submodule_height_bound_conjectures_3 k t⁻¹ m).subtype.coprod
    (Fintype.linearCombination k fun i : Fin m => z ^ (i.1 + 1))
  have hr : LinearMap.range T ≤ W.map R.mkQ := by
    rintro _ ⟨⟨f, c⟩, rfl⟩
    obtain ⟨w, hw, h⟩ := noetherian_implies_local_constancy (f.1 + ∑ i, c i • z ^ (i.1 + 1)) (by
      rw [add_mul, Finset.sum_mul]
      refine ((hL _).1 f.2).2.add (IsIntegral.sum _ fun i _ => ?_)
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt i.2
      rw [smul_mul_assoc, show z ^ (i.1 + 1) * t ^ m = (z * t) ^ (i.1 + 1) * t ^ d by
        rw [congrArg (t ^ ·) hd]; ring]
      exact R.smul_mem _ ((hzt.pow _).mul (it.pow _)))
    exact ⟨w, hw, ((Submodule.Quotient.eq _).2 h).symm⟩
  have hk : LinearMap.ker T ≤ k ∙ (⟨1, (hL 1).2 ⟨isIntegral_one, isIntegral_one.mul (it.pow m)⟩⟩, 0) := by
    rintro ⟨f, c⟩ h
    have h := (integral_iff_valuation_subring_membership_valuation_order_and_truncation t (f.1 + ∑ i, c i • z ^ (i.1 + 1))).1 ((Submodule.Quotient.mk_eq_zero R).1 h)
    have hf : field_membership_via_valuation_subring j f.1 := fun P hP hy => (P.mem_or_inv_mem t).elim (fun htP => (add_mem_cancel_right
      (sum_mem fun i _ => (Algebra.smul_def (c i) (z ^ (i.1 + 1))).symm ▸ mul_mem (hP _)
        (pow_mem (element_in_b P hP htP hy) _))).1 (h P hP htP)) ((integral_iff_valuation_subring_membership_valuation_order_and_truncation _ _).1 ((hL _).1 f.2).1 P hP)
    obtain ⟨a, ha⟩ := mem_range_of_valuation_subring_membership j (f := f.1) fun P hP => by
      by_cases! hy : ∃ y ∈ P, (j y).order < 0
      exacts [hf P hP hy, (valuation_subring_order_characterization j).2 P hP hy _ (hno _ hf)]
    have hk (a : k) : algebraMap k K a ∈ Q := (hQ _).2 (order_of_algebra_map_is_zero j a).ge
    obtain rfl := coefficients_vanish_outside_valuation_subring hk (z := z) (by rw [hQ]; omega) c
      (by simpa using sub_mem (h Q hk ((hQ _).2 (by omega))) ((hQ _).2 (hno _ hf)))
    exact Submodule.mem_span_singleton.2 ⟨a, Prod.ext (Subtype.ext (by simp [← ha, Algebra.smul_def])) (by simp)⟩
  have e := T.finrank_range_add_finrank_ker
  have h4 := (Submodule.finrank_mono hr).trans (Submodule.finrank_map_le _ _)
  have h5 := (Submodule.finrank_mono hk).trans (finrank_span_le_card _)
  simp only [finrank_prod, finrank_fintype_fun_eq_card, Fintype.card_fin, Set.toFinset_singleton,
    Finset.card_singleton] at e h5
  omega

end existence_of_special_generator

open existence_of_special_generator in
theorem master_implies_mordell_heights_and_laurent_derivatives_9 : master_implies_mordell_heights_and_laurent_derivatives_2 := by
  intro b k K _ _ _ _ φ j _ ⟨t, ht⟩
  obtain ⟨hr, -⟩ := valuation_subring_order_characterization j
  obtain ⟨y, hy, h⟩ := exists_element_negative_order j b.closure b.slope (φ := φ) ht
  have pred_trace := transcendental_from_order_one j (y := y) h.ne
  have hfd := finite_dim_transfer_via_transcendental (φ := φ) pred_trace
  obtain ⟨-, hD, hF, -, -⟩ := b.closure k K y pred_trace hfd
  have off := integral_iff_adjoin_integral hy h
  have fraction_ring_representation : ∀ f, ∃ c ≠ 0, field_membership_via_valuation_subring j c ∧ field_membership_via_valuation_subring j (c * f) := fun f => (hF f).imp fun c ⟨hc, h0, hi⟩ =>
    ⟨h0, (off _).2 (isIntegral_algebraMap (x := (⟨c, hc⟩ : Algebra.adjoin k {y}))), (off _).2 hi⟩
  have neg : ∀ f, field_membership_via_valuation_subring j f → ∃ i : ℕ, (j f).order = -i := fun f hf =>
    ⟨(-(j f).order).toNat, by have := order_nonpositive_for_special_element j hf; omega⟩
  let S : AddSubmonoid ℕ :=
    { carrier := {i | ∃ f, field_membership_via_valuation_subring j f ∧ f ≠ 0 ∧ (j f).order = -i}
      zero_mem' := ⟨1, (off _).2 isIntegral_one, one_ne_zero, by simp⟩
      add_mem' := fun ⟨f, hf, pair_zero_eq_encode_decode_state, e⟩ ⟨f', hf', h_f_zero_outside, e'⟩ => ⟨_, (off _).2 (((off _).1 hf).mul ((off _).1 hf')),
        mul_ne_zero pair_zero_eq_encode_decode_state h_f_zero_outside, by rw [order_multiplicative_valuation_ring_integral_closure j pair_zero_eq_encode_decode_state h_f_zero_outside, e, e']; omega⟩ }
  obtain ⟨c, c0, hc, hct⟩ := fraction_ring_representation t
  have t0 : t ≠ 0 := by rintro rfl; simp at ht
  obtain ⟨a, ha⟩ := neg _ hct
  have ha' := order_multiplicative_valuation_ring_integral_closure j c0 t0
  have hfin := complement_of_add_submonoid_finite S (a := a) ⟨_, hct, mul_ne_zero c0 t0, ha⟩ ⟨c, hc, c0, by omega⟩
  have sieve_nonzero_cond : {i : ℕ | ∀ z ∈ valuation_adjoin_subalgebra j, z.order ≠ -(i : ℤ)} = {i | i ∉ S} := by
    refine Set.ext fun i => ⟨fun hi ⟨f, hf, _, e⟩ => hi _ ((hr _).2 ⟨f, hf, rfl⟩) e, fun hi z hz e => hi ?_⟩
    obtain ⟨f, hf, rfl⟩ := (hr z).1 hz
    rcases eq_or_ne f 0 with rfl | pair_zero_eq_encode_decode_state
    · exact (show i = 0 by simpa using e) ▸ S.zero_mem
    · exact ⟨f, hf, pair_zero_eq_encode_decode_state, e⟩
  refine ⟨{i | i ∉ S}.ncard, (b.degree_plus_one_le_val_plus_bound k K _ j (valuation_adjoin_subalgebra j) ⟨fun z hz => ?_, ?_⟩
    (integrally_closed_of_order_neg hr hy h inferInstance) ⟨fun z hz => ?_, fun f => ?_⟩).1⟩
  · obtain ⟨f, hf, rfl⟩ := (hr z).1 hz
    exact order_nonpositive_for_special_element j hf
  · rw [sieve_nonzero_cond, hfin.cast_ncard_eq]
  · obtain ⟨f, -, rfl⟩ := (hr z).1 hz
    exact ⟨f, rfl⟩
  · obtain ⟨c, c0, hc, hcf⟩ := fraction_ring_representation f
    refine ⟨j c, (hr _).2 ⟨c, hc, rfl⟩, (map_ne_zero j).2 c0, ?_⟩
    rw [← map_mul]
    exact (hr _).2 ⟨_, hcf, rfl⟩

end bounded_height_framework.height_bound_conjectures_2.mordell_heights_and_laurent_derivatives
