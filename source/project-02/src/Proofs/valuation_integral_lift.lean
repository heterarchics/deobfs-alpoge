import Proofs.valuation_subring_residue

noncomputable section
namespace bounded_height_framework.filter_structure_shift_lift_convexity.valuation_ring_lifting_residue
open IsLocalRing Polynomial

variable {K L : Type} [Field K] [Field L] [Algebra K L] {W : ValuationSubring K} (V : lifted_valuation L W)

theorem red_commutes_with_aeval {x : L} (hx : x ∈ V.V) (p : W[X]) :
    aeval x (p.map W.subtype) ∈ V.V ∧
      V.subgroup_map (aeval x (p.map W.subtype)) = aeval (V.subgroup_map x) (p.map (residue W)) := by
  have e : aeval x (p.map W.subtype) = ((p.eval₂ V.hahn_series_algebra_map_eventual_arithmetic_properties ⟨x, hx⟩ : V.V) : L) := by
    rw [aeval_def, eval₂_map]; exact (hom_eval₂ p V.hahn_series_algebra_map_eventual_arithmetic_properties V.V.subtype ⟨x, hx⟩).symm
  rw [e]
  refine ⟨SetLike.coe_mem _, ?_⟩
  rw [V.extend_valuation_coe, hom_eval₂, aeval_def, eval₂_map, V.extend_valuation_mem hx]
  congr 1

theorem polynomial_content_factorization_quadratic_adjoin_valuation {ι : Type} (s : Finset ι) (q : ι → K[X]) (h : ∃ i ∈ s, q i ≠ 0) :
    ∃ c : K, c ≠ 0 ∧ ∃ p : ι → W[X], (∀ i ∈ s, (p i).map W.subtype = C c⁻¹ * q i) ∧
      ∃ i ∈ s, ∃ n, (p i).coeff n = 1 := by
  classical
  obtain ⟨i0, kernel_preservation_bounded_height_polynomials_and_eigenform_exi, zero_character_bounded_denominator⟩ := h
  obtain ⟨n0, quadratic_form_real_part_nonnegativity⟩ : ∃ n, (q i0).coeff n ≠ 0 := by
    by_contra! H; exact zero_character_bounded_denominator (Polynomial.ext fun n => by simp [H n])
  let T := s ×ˢ (s.biUnion fun i => (q i).support)
  have hT : (i0, n0) ∈ T :=
    Finset.mem_product.2 ⟨kernel_preservation_bounded_height_polynomials_and_eigenform_exi, Finset.mem_biUnion.2 ⟨i0, kernel_preservation_bounded_height_polynomials_and_eigenform_exi, mem_support_iff.2 quadratic_form_real_part_nonnegativity⟩⟩
  obtain ⟨⟨choice_I2_lower_bound, n1⟩, h1, hmax⟩ := T.exists_max_image (fun a => W.valuation ((q a.1).coeff a.2)) ⟨_, hT⟩
  have hb : ∀ i ∈ s, ∀ n, W.valuation ((q i).coeff n) ≤ W.valuation ((q choice_I2_lower_bound).coeff n1) := by
    intro i hi n
    by_cases hn : (q i).coeff n = 0
    · rw [hn, map_zero]; exact zero_le
    · exact hmax (i, n) (Finset.mem_product.2 ⟨hi, Finset.mem_biUnion.2 ⟨i, hi, mem_support_iff.2 hn⟩⟩)
  have c0 : (q choice_I2_lower_bound).coeff n1 ≠ 0 := fun e =>
    quadratic_form_real_part_nonnegativity ((Valuation.zero_iff _).1 (le_antisymm ((hmax _ hT).trans (by rw [e, map_zero])) zero_le))
  have v0 : W.valuation ((q choice_I2_lower_bound).coeff n1) ≠ 0 := (Valuation.ne_zero_iff _).2 c0
  have hl : ∀ i ∈ s, C ((q choice_I2_lower_bound).coeff n1)⁻¹ * q i ∈ lifts W.subtype := fun i hi =>
    (lifts_iff_coeff_lifts _).2 fun n => ⟨⟨((q choice_I2_lower_bound).coeff n1)⁻¹ * (q i).coeff n, (W.valuation_le_one_iff _).1 (by
      rw [map_mul, map_inv₀, inv_mul_le_iff₀ (zero_lt_iff.2 v0), mul_one]; exact hb i hi n)⟩,
      by rw [coeff_C_mul]; rfl⟩
  refine ⟨(q choice_I2_lower_bound).coeff n1, c0, fun i => if hi : i ∈ s then ((mem_lifts _).1 (hl i hi)).choose else 0,
    fun i hi => ?_, choice_I2_lower_bound, (Finset.mem_product.1 h1).1, n1, ?_⟩
  · simp only [dif_pos hi]; exact ((mem_lifts _).1 (hl i hi)).choose_spec
  · have hi1 := (Finset.mem_product.1 h1).1
    have := congrArg (fun r => r.coeff n1) ((mem_lifts _).1 (hl choice_I2_lower_bound hi1)).choose_spec
    simp only [coeff_map, coeff_C_mul] at this
    simp only [dif_pos hi1]
    exact Subtype.ext (this.trans (inv_mul_cancel₀ c0))

theorem single_polynomial_lifting_with_unit_coefficient (q : K[X]) (hq : q ≠ 0) :
    ∃ c : K, c ≠ 0 ∧ ∃ p : W[X], p.map W.subtype = C c⁻¹ * q ∧ ∃ n, p.coeff n = 1 := by
  obtain ⟨c, c0, p, hp, ⟨⟩, -, n, hn⟩ :=
    polynomial_content_factorization_quadratic_adjoin_valuation (W := W) {()} (fun _ => q) ⟨(), Finset.mem_singleton_self _, hq⟩
  exact ⟨c, c0, p (), hp () (Finset.mem_singleton_self _), n, hn⟩

theorem transcendental_residue_implies_in_valuation_ring {x : L} (hx : Transcendental (ResidueField W) (V.subgroup_map x)) : x ∈ V.V := by
  by_contra h; rw [V.extend_valuation_not_mem h] at hx; exact hx isAlgebraic_zero

theorem ring_hom_preserves_one_discriminant_height_main {x : L} (hx : Transcendental (ResidueField W) (V.subgroup_map x)) (p : W[X]) {n : ℕ}
    (hn : p.coeff n = 1) : V.V.valuation (aeval x (p.map W.subtype)) = 1 := by
  rw [← V.valuation_eq_one_iff_unit_map_nonzero, (red_commutes_with_aeval V (transcendental_residue_implies_in_valuation_ring V hx) p).2]
  refine fun e => hx ⟨p.map (residue W), fun h0 => ?_, e⟩
  have := congrArg (fun r => r.coeff n) h0
  simp [coeff_map, hn] at this

theorem integral_iff_transcendental_residue [IsAlgClosed (ResidueField W)] (x : L) :
    row_op_closed_property K V.V x ↔ Transcendental (ResidueField W) (V.subgroup_map x) := by
  constructor
  · rintro ⟨hx, h⟩
    refine valuation_derivation_degree.V.algebraically_closed_transcendental fun c e => ?_
    obtain ⟨a, rfl⟩ := residue_surjective c
    have hm : x - algebraMap K L a ∈ V.V := sub_mem hx ((V.above a).2 a.2)
    have : V.subgroup_map (x - algebraMap K L a) = 0 := by
      rw [V.red_sub hx ((V.above a).2 a.2), V.extend_valuation_algebra_map, e, sub_self]
    rw [V.residue_hahn_series_zero_iff hm] at this
    exact absurd (h a) (not_le.2 this)
  · intro h
    have hxV := transcendental_residue_implies_in_valuation_ring V h
    refine ⟨hxV, fun a => ?_⟩
    by_cases ha : a ∈ W
    · lift a to W using ha
      have kernel_nonzero : V.subgroup_map (x - algebraMap K L a) ≠ 0 := by
        rw [V.red_sub hxV ((V.above a).2 a.2), V.extend_valuation_algebra_map, sub_ne_zero]
        exact fun e => h (e ▸ isAlgebraic_algebraMap _)
      exact (V.valuation_eq_one_iff_unit_map_nonzero.1 kernel_nonzero).ge
    · have frame_derivative_formula : 1 < V.V.valuation (algebraMap K L a) := by
        rw [← not_le, V.V.valuation_le_one_iff]; exact fun c => ha ((V.above a).1 c)
      have hxv : V.V.valuation x ≤ 1 := (V.V.valuation_le_one_iff _).2 hxV
      rw [Valuation.map_sub_swap, sub_eq_add_neg,
        Valuation.map_add_eq_of_lt_left _ (by rw [Valuation.map_neg]; exact hxv.trans_lt frame_derivative_formula)]
      exact frame_derivative_formula.le

theorem integral_poly_valuation_bound [IsAlgClosed (ResidueField W)] {x : L} (hx : row_op_closed_property K V.V x) (q : K[X]) (hq : q ≠ 0) :
    ∃ c : K, c ≠ 0 ∧ V.V.valuation (aeval x q) = V.V.valuation (algebraMap K L c) ∧
      ∀ n, W.valuation (q.coeff n) ≤ W.valuation c := by
  obtain ⟨c, c0, p, hp, n, hn⟩ := single_polynomial_lifting_with_unit_coefficient (W := W) q hq
  have hq' : q = C c * p.map W.subtype := by
    rw [hp, ← mul_assoc, ← C_mul, mul_inv_cancel₀ c0, C_1, one_mul]
  refine ⟨c, c0, ?_, fun m => ?_⟩
  · rw [hq', map_mul, aeval_C, map_mul, ring_hom_preserves_one_discriminant_height_main V ((integral_iff_transcendental_residue V x).1 hx) p hn, mul_one]
  · have e : ((p.coeff m : W) : K) = c⁻¹ * q.coeff m := by
      have := congrArg (fun r => r.coeff m) hp
      simpa [coeff_map, coeff_C_mul] using this
    have h1 : W.valuation (c⁻¹ * q.coeff m) ≤ 1 :=
      (W.valuation_le_one_iff _).2 (by rw [← e]; exact (p.coeff m).2)
    rwa [map_mul, map_inv₀, inv_mul_le_iff₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 c0)), mul_one] at h1

theorem integral_implies_transcendental_over_K [IsAlgClosed (ResidueField W)] {x : L} (hx : row_op_closed_property K V.V x) : Transcendental K x := by
  rintro ⟨q, hq, e⟩
  obtain ⟨c, c0, h, -⟩ := integral_poly_valuation_bound V hx q hq
  rw [e, map_zero, eq_comm, Valuation.zero_iff, map_eq_zero] at h
  exact c0 h

theorem val_ev_dominated_by_const [IsAlgClosed (ResidueField W)] {x : L} (hx : row_op_closed_property K V.V x) (q : K[X]) :
    aeval x q ∈ V.V ↔ ∀ n, q.coeff n ∈ W := by
  constructor
  · intro h n
    by_contra hn
    have hq : q ≠ 0 := by rintro rfl; exact hn (by simp)
    obtain ⟨c, -, frame_derivative_formula, hb⟩ := integral_poly_valuation_bound V hx q hq
    have hc : c ∉ W := fun hc =>
      hn ((W.valuation_le_one_iff _).1 ((hb n).trans ((W.valuation_le_one_iff _).2 hc)))
    exact hc ((V.above c).1 ((V.V.valuation_le_one_iff _).1 (by rw [← frame_derivative_formula]; exact (V.V.valuation_le_one_iff _).2 h)))
  · intro h
    obtain ⟨p, rfl⟩ := (mem_lifts (f := W.subtype) q).1
      ((lifts_iff_coeff_lifts (f := W.subtype) q).2 fun n => Set.mem_range.2 ⟨⟨_, h n⟩, rfl⟩)
    exact (red_commutes_with_aeval V hx.1 p).1

end bounded_height_framework.filter_structure_shift_lift_convexity.valuation_ring_lifting_residue
