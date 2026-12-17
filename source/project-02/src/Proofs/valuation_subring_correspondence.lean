import Proofs.valuation_integral_closure_3
import Proofs.integral_closure_valuation_5

namespace bounded_height_framework.filter_structure_shift_lift_convexity.integral_closure_valuation_correspondence
open IsLocalRing Polynomial Module IntermediateField
variable {K L : Type} [Field K] [Field L] [Algebra K L] {W : ValuationSubring K} {f : L}

theorem valuation_subring_set_nonempty (hz : valuation_ring_extension_and_finite_cover) (W : ValuationSubring K) (hf : Transcendental K f) : (relevant_valuations_set W f).Nonempty := by
  let φ : W[X] →+* L := (aeval (R := K) f).toRingHom.comp (mapRingHom W.subtype)
  have inj : Function.Injective φ :=
    (transcendental_iff_injective.1 hf).comp (map_injective W.subtype Subtype.val_injective)
  let e : W[X] ≃+* φ.range := .ofBijective φ.rangeRestrict
    ⟨fun a b h => inj (congrArg Subtype.val h), φ.rangeRestrict_surjective⟩
  let Ω := AlgebraicClosure (FractionRing (ResidueField W)[X])
  let ψ : W[X] →+* Ω := ((algebraMap (FractionRing (ResidueField W)[X]) Ω).comp
    (algebraMap (ResidueField W)[X] (FractionRing (ResidueField W)[X]))).comp (mapRingHom (residue W))
  have hψ : ∀ p, ψ p = 0 ↔ p.map (residue W) = 0 := fun p => by
    simp only [ψ, RingHom.comp_apply, map_eq_zero, coe_mapRingHom, IsFractionRing.to_map_eq_zero_iff]
  obtain ⟨V, h, ψ', h1, h2⟩ := (hz L).1 φ.range Ω (ψ.comp e.symm.toRingHom)
  have mem : ∀ p, φ p ∈ V := fun p => h ⟨p, rfl⟩
  have key : ∀ p, V.valuation (φ p) < 1 ↔ p.map (residue W) = 0 := fun p => by
    rw [← hψ, ← h2 ⟨φ p, mem p⟩]
    have := h1 (e p)
    rw [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, e.symm_apply_apply] at this
    rw [← this]
    rfl
  have hC : ∀ a : W, φ (C a) = algebraMap K L a := fun a => by simp [φ]
  have hX : φ X = f := by simp [φ]
  have index_map_fin2_to_fin7 : weighted_homogeneous_support_condition W V := domination_from_valuation_preservation (fun a ha => hC ⟨a, ha⟩ ▸ mem _) fun a ha => by
    have ha' := (W.valuation_le_one_iff a).1 ha.le
    rw [← hC ⟨a, ha'⟩, key, map_C, (residue_eq_zero_iff _).2 ((W.valuation_lt_one_iff ⟨a, ha'⟩).2 ha), C_0]
  have mv : row_op_closed_property K V f := ⟨hX ▸ mem _, fun a => not_lt.1 fun c => by
    have ha : a ∈ W := (index_map_fin2_to_fin7 a).1 (by
      have := sub_mem (hX ▸ mem X) ((V.valuation_le_one_iff _).1 c.le)
      rwa [sub_sub_cancel] at this)
    rw [← hC ⟨a, ha⟩, ← hX, ← map_sub, key, Polynomial.map_sub, map_X, map_C] at c
    exact X_sub_C_ne_zero _ c⟩
  exact ⟨⟨V, index_map_fin2_to_fin7, f, mv⟩, mv⟩

variable (W f) in
def good_valuation_subring_property : Prop := ∀ V ∈ relevant_valuations_set W f, (∀ x, ∃ a : K, V.V.valuation x = V.V.valuation (algebraMap K L a)) ∧
  ∀ p : K[X], aeval f p ∈ V.V ↔ ∀ n, p.coeff n ∈ W

theorem unit_coefficient_valuation_one (hf : Transcendental K f) (g : good_valuation_subring_property W f) {p : K[X]} (h : ∀ i, p.coeff i ∈ W) {i : ℕ}
    (hi : p.coeff i = 1) {V : lifted_valuation L W} (hV : V ∈ relevant_valuations_set W f) : V.V.valuation (aeval f p) = 1 := by
  obtain ⟨a, ha⟩ := (g V hV).1 (aeval f p)
  have p0 : aeval f p ≠ 0 := fun e => by
    rw [transcendental_iff.1 hf p e] at hi
    simp at hi
  have v0 : V.V.valuation (aeval f p) ≠ 0 := by simpa using p0
  refine le_antisymm ((V.V.valuation_le_one_iff _).2 (((g V hV).2 p).2 h)) ?_
  have h1 : aeval f (C a⁻¹ * p) ∈ V.V := by
    rw [← V.V.valuation_le_one_iff, map_mul, aeval_C, map_mul, map_inv₀, map_inv₀, ← ha, inv_mul_cancel₀ v0]
  have h2 := ((g V hV).2 _).1 h1 i
  rw [coeff_C_mul, hi, mul_one, ← V.above, ← V.V.valuation_le_one_iff, map_inv₀, map_inv₀, ← ha] at h2
  exact (inv_le_one₀ (zero_lt_iff.2 v0)).1 h2

theorem unique_threshold_index (hf : Transcendental K f) (g : good_valuation_subring_property W f) {p : K[X]} (hp : p ≠ 0) :
    ∃ c : K, ∀ V ∈ relevant_valuations_set W f, V.V.valuation (aeval f (C c * p)) = 1 := by
  obtain ⟨c, h, i, hi⟩ := exists_scaling_coefficients_in_subring W hp
  exact ⟨c, fun V hV => unit_coefficient_valuation_one hf g h hi hV⟩

theorem unit_element_mul_membership {U : ValuationSubring L} {s x : L} (h : U.valuation s = 1) : s * x ∈ U ↔ x ∈ U := by
  rw [← U.valuation_le_one_iff, ← U.valuation_le_one_iff, map_mul, h, one_mul]

theorem valuation_agrees_on_f_field (hf : Transcendental K f) (g : good_valuation_subring_property W f) {V V' : lifted_valuation L W} (hV : V ∈ relevant_valuations_set W f)
    (hV' : V' ∈ relevant_valuations_set W f) {x : L} (hx : x ∈ K⟮f⟯) : x ∈ V.V ↔ x ∈ V'.V := by
  obtain ⟨p, q, rfl⟩ := (mem_adjoin_simple_iff _ _).1 hx
  obtain rfl | q0 := eq_or_ne q 0
  · simp
  obtain ⟨c, hc⟩ := unique_threshold_index hf g q0
  have q_bracket_bound : aeval f q ≠ 0 := fun e => q0 (transcendental_iff.1 hf q e)
  have e : aeval f (C c * q) * (aeval f p / aeval f q) = aeval f (C c * p) := by
    rw [map_mul, map_mul, mul_assoc, mul_div_cancel₀ _ q_bracket_bound]
  rw [← unit_element_mul_membership (hc V hV), ← unit_element_mul_membership (hc V' hV'), e, (g V hV).2, (g V' hV').2]

theorem exists_valuation_matching_gauss_norm (hf : Transcendental K f) (g : good_valuation_subring_property W f) (ne : (relevant_valuations_set W f).Nonempty) :
    ∃ R : ValuationSubring K⟮f⟯, ∀ U : ValuationSubring L, weighted_homogeneous_support_condition R U ↔ ∃ V ∈ relevant_valuations_set W f, V.V = U := by
  obtain ⟨V, hV⟩ := ne
  have h0 : weighted_homogeneous_support_condition (V.V.comap (algebraMap K⟮f⟯ L)) V.V := fun _ => Iff.rfl
  refine ⟨V.V.comap (algebraMap K⟮f⟯ L), fun U => ⟨fun h => ?_, ?_⟩⟩
  · have index_map_fin2_to_fin7 : weighted_homogeneous_support_condition W U := fun a => ((h (algebraMap K _ a)).trans (h0 _).symm).trans (V.above a)
    have mv : row_op_closed_property K U f := ⟨(h (AdjoinSimple.gen K f)).2 ((h0 _).1 hV.1), fun a => not_lt.1 fun c =>
      (hV.2 a).not_gt ((valuation_algebraMap_lt_one_iff h0 (AdjoinSimple.gen K f - algebraMap K _ a)).2
        ((valuation_algebraMap_lt_one_iff h (AdjoinSimple.gen K f - algebraMap K _ a)).1 c))⟩
    exact ⟨⟨U, index_map_fin2_to_fin7, f, mv⟩, mv, rfl⟩
  · rintro ⟨V', hV', rfl⟩ a
    exact valuation_agrees_on_f_field hf g hV' hV a.2

section
variable {F : Type} [Field F] [Algebra F L] [FiniteDimensional F L] {R : ValuationSubring F} {S : Set (lifted_valuation L W)}
  (hR : ∀ U : ValuationSubring L, weighted_homogeneous_support_condition R U ↔ ∃ V ∈ S, V.V = U)
include hR

theorem set_S_is_finite : S.Finite :=
  ((finite_valuation_subrings_extending (L := L) R).preimage (f := lifted_valuation.V) fun _ _ _ _ e => lifted_valuation.ext e).subset fun V hV =>
    (hR _).2 ⟨V, hV, rfl⟩

omit [FiniteDimensional F L] in
theorem integral_iff_in_all_valuations {x : L} : IsIntegral R x ↔ ∀ V ∈ S, x ∈ V.V :=
  integral_iff.trans ⟨fun h V hV => h _ ((hR _).2 ⟨V, hV, rfl⟩), fun h U hU => by
    obtain ⟨V, hV, rfl⟩ := (hR _).1 hU
    exact h V hV⟩

theorem tensor_product_residue_map (y : ∀ V : lifted_valuation L W, V.residue_field_of_lift) : ∃ x, ∀ V ∈ S, x ∈ V.V ∧ V.subgroup_map x = y V := by
  have := (set_S_is_finite hR).to_subtype
  choose z hz hz' using fun V : lifted_valuation L W => V.residue_map_fin_fun_surjective (y V)
  obtain ⟨x, hx, h⟩ := approx (R := R) (fun V : S => V.1.V) (fun _ _ e => Subtype.ext (lifted_valuation.ext e))
    (fun V => (hR _).2 ⟨V.1, V.2, rfl⟩) (fun V => z V.1) fun V => hz V.1
  refine ⟨x, fun V hV => ?_⟩
  have hx' := (integral_iff_in_all_valuations hR).1 hx V hV
  refine ⟨hx', ?_⟩
  rw [← hz', ← sub_eq_zero, ← V.red_sub hx' (hz V), V.residue_hahn_series_zero_iff (sub_mem hx' (hz V))]
  exact h ⟨V, hV⟩

theorem exists_unit_times_element_in_all_valuations {V : lifted_valuation L W} (hV : V ∈ S) {x : L} (hx : x ∈ V.V) :
    ∃ s, V.V.valuation s = 1 ∧ (∀ V ∈ S, s ∈ V.V) ∧ ∀ V ∈ S, s * x ∈ V.V := by
  obtain ⟨s, h1, h2, h3⟩ := exists_unit_integral_scaling_for_element ((hR _).2 ⟨V, hV, rfl⟩) hx
  exact ⟨s, h1, (integral_iff_in_all_valuations hR).1 h2, (integral_iff_in_all_valuations hR).1 h3⟩

end

theorem aeval_coefficients_in_subring {p : K[X]} (h : ∀ n, p.coeff n ∈ W) : aeval f p ∈ integral_closure_gen_valuation_ring_axioms W.toSubring f := by
  have : aeval f p ∈ gen W.toSubring {f} := aeval_in_gen_of_coeffs_in (R := W.toSubring) h
  exact mem_adjoin_iff_isIntegral_valuation_ring_axioms.2 (isIntegral_algebraMap (x := (⟨_, this⟩ : gen W.toSubring {f})))

theorem exists_subring_element_with_valuation_one (g : good_valuation_subring_property W f) (h : ∀ x, (∀ V ∈ relevant_valuations_set W f, x ∈ V.V) → ∃ p : K[X],
    (∀ V ∈ relevant_valuations_set W f, V.V.valuation (aeval f p) = 1) ∧ aeval f p * x ∈ integral_closure_gen_valuation_ring_axioms W.toSubring f) {V : lifted_valuation L W}
    (hV : V ∈ relevant_valuations_set W f) {x s : L} (h1 : V.V.valuation s = 1) (h2 : ∀ V ∈ relevant_valuations_set W f, s ∈ V.V)
    (h3 : ∀ V ∈ relevant_valuations_set W f, s * x ∈ V.V) :
    ∃ s ∈ integral_closure_gen_valuation_ring_axioms W.toSubring f, V.V.valuation s = 1 ∧ s * x ∈ integral_closure_gen_valuation_ring_axioms W.toSubring f := by
  obtain ⟨p, hp, hp'⟩ := h _ h2
  obtain ⟨q, hq, hq'⟩ := h _ h3
  have m : ∀ r : K[X], V.V.valuation (aeval f r) = 1 → aeval f r ∈ integral_closure_gen_valuation_ring_axioms W.toSubring f := fun r hr =>
    aeval_coefficients_in_subring (((g V hV).2 r).1 ((V.V.valuation_le_one_iff _).1 hr.le))
  refine ⟨aeval f q * (aeval f p * s), mul_mem (m q (hq V hV)) hp', ?_, ?_⟩
  · rw [map_mul, map_mul, hp V hV, hq V hV, h1, one_mul, one_mul]
  · rw [show aeval f q * (aeval f p * s) * x = aeval f p * (aeval f q * (s * x)) by ring]
    exact mul_mem (m p (hp V hV)) hq'

end bounded_height_framework.filter_structure_shift_lift_convexity.integral_closure_valuation_correspondence
