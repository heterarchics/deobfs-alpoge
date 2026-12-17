module
public import Proofs.residue_valuation_independence
import Proofs.dual_valuation_derivations

noncomputable section
namespace bounded_height_framework.gaussian_theta_transformations.valuation_independence_main_theorems.residue_map_valuation_subring
open Dual IsLocalRing Polynomial
open scoped NNReal

namespace residue_lift_subfield_preimage

variable {Φ : Type} [Field Φ] (w : Valuation Φ ℝ≥0)

theorem residue_eq_lift (y : w.valuationSubring) : residue_map_dual_number_valuation w (y : Φ) = residue w.valuationSubring y := by
  unfold residue_map_dual_number_valuation
  rw [dif_pos ((Valuation.mem_valuationSubring_iff w _).1 y.2)]

theorem isUnit_iff_isUnit_coeff0 (y : w.valuationSubring) : IsUnit y ↔ w y = 1 := by
  constructor
  · rintro ⟨u, rfl⟩
    have h : w ((u : w.valuationSubring) : Φ) * w (((u⁻¹ : (w.valuationSubring)ˣ) : w.valuationSubring) : Φ) = 1 := by
      rw [← map_mul, ← MulMemClass.coe_mul, u.mul_inv, OneMemClass.coe_one, map_one]
    refine le_antisymm ((Valuation.mem_valuationSubring_iff w _).1 (u : w.valuationSubring).2) ?_
    calc (1 : ℝ≥0) = _ := h.symm
      _ ≤ _ := mul_le_of_le_one_right' ((Valuation.mem_valuationSubring_iff w _).1 (↑u⁻¹ : w.valuationSubring).2)
  · intro h
    have hy0 : (y : Φ) ≠ 0 := by
      intro h0
      rw [h0, map_zero] at h
      exact zero_ne_one h
    exact isUnit_iff_exists_inv.2 ⟨⟨(y : Φ)⁻¹, (Valuation.mem_valuationSubring_iff w _).2 (by rw [map_inv₀, h, inv_one])⟩,
      Subtype.ext (mul_inv_cancel₀ hy0)⟩

theorem residue_eq_zero_iff_val_lt_one_residue_lift_subfield_preimage (y : w.valuationSubring) : residue w.valuationSubring y = 0 ↔ w y < 1 := by
  rw [IsLocalRing.residue_eq_zero_iff, mem_maximalIdeal, mem_nonunits_iff, isUnit_iff_isUnit_coeff0]
  exact ⟨fun h => lt_of_le_of_ne ((Valuation.mem_valuationSubring_iff w _).1 y.2) h, ne_of_lt⟩

def subfield_preimage_subring (k : Subfield (ResidueField w.valuationSubring)) : Subring Φ :=
  (k.toSubring.comap (residue w.valuationSubring)).map w.valuationSubring.subtype

variable {w}

theorem mem_subfield_preimage_iff {k : Subfield (ResidueField w.valuationSubring)} {x : Φ} :
    x ∈ subfield_preimage_subring w k ↔ ∃ _ : w x ≤ 1, residue_map_dual_number_valuation w x ∈ k := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨(Valuation.mem_valuationSubring_iff w _).1 y.2, ?_⟩
    show residue_map_dual_number_valuation w (y : Φ) ∈ k
    rw [residue_eq_lift]
    exact hy
  · rintro ⟨h, hk⟩
    refine ⟨⟨x, (Valuation.mem_valuationSubring_iff w _).2 h⟩, ?_, rfl⟩
    show residue w.valuationSubring ⟨x, _⟩ ∈ k
    rw [← residue_eq_lift]
    exact hk

theorem inverse_in_ring {k : Subfield (ResidueField w.valuationSubring)} {x : Φ} (hx : x ∈ subfield_preimage_subring w k)
    (h : w x = 1) : x⁻¹ ∈ subfield_preimage_subring w k := by
  obtain ⟨y, hy, rfl⟩ := hx
  change w (y : Φ) = 1 at h
  have hy0 : (y : Φ) ≠ 0 := by
    intro h0
    rw [h0, map_zero] at h
    exact zero_ne_one h
  have h1 : (y : Φ)⁻¹ ∈ w.valuationSubring := (Valuation.mem_valuationSubring_iff w _).2 (by rw [map_inv₀, h, inv_one])
  refine ⟨⟨_, h1⟩, ?_, rfl⟩
  have e : residue w.valuationSubring ⟨_, h1⟩ = (residue w.valuationSubring y)⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← map_mul, ← map_one (residue w.valuationSubring)]
    congr 1
    exact Subtype.ext (inv_mul_cancel₀ hy0)
  show residue w.valuationSubring ⟨_, h1⟩ ∈ k
  rw [e]
  exact k.inv_mem hy

end residue_lift_subfield_preimage

open residue_lift_subfield_preimage in
public theorem algebraic_dependence_under_valuation_proof : residue_lift_subfield_preimage := by
  intro F Φ _ _ _ _ c s w g T hT f hf
  haveI : CharZero Φ := charZero_of_injective_algebraMap (algebraMap dual_algebraic_closure_Q Φ).injective
  set k := Subfield.closure (Set.range (residue_map_dual_number_valuation w ∘ c ∘ T))
  have boolean_component_weight : ∀ x : dual_algebraic_closure_Q, w (algebraMap dual_algebraic_closure_Q Φ x) = s.v x := fun x => by
    rw [← c.commutes]; exact hT.place.const x
  have hint : ∀ n : ℤ, w (n : Φ) = s.v (n : dual_algebraic_closure_Q) := fun n => by rw [← boolean_component_weight, map_intCast (algebraMap dual_algebraic_closure_Q Φ) n]
  have logHeight_nat_bound : ∀ n : ℕ, w (n : Φ) = s.v (n : dual_algebraic_closure_Q) := fun n => by rw [← boolean_component_weight, map_natCast (algebraMap dual_algebraic_closure_Q Φ) n]
  have gauss_norm : ∀ Y : MvPolynomial (Fin g) ℤ,
      w (c (MvPolynomial.aeval T Y)) = Y.support.sup fun d => s.v (Y.coeff d : dual_algebraic_closure_Q) := by
    intro Y
    have h := hT.gauss_norm (Y.map (algebraMap ℤ dual_algebraic_closure_Q))
    rw [MvPolynomial.aeval_map_algebraMap, MvPolynomial.support_map_of_injective _ (algebraMap ℤ dual_algebraic_closure_Q).injective_int] at h
    refine h.trans ?_
    congr 1
  have factorial_degree_bound : ∀ i, c (T i) ∈ subfield_preimage_subring w k := fun i =>
    mem_subfield_preimage_iff.2 ⟨hT.frame.mem i, Subfield.subset_closure ⟨i, rfl⟩⟩
  have hq : ∀ m n : ℤ, n ≠ 0 → s.v (m : dual_algebraic_closure_Q) ≤ s.v (n : dual_algebraic_closure_Q) → (m : Φ) * (n : Φ)⁻¹ ∈ subfield_preimage_subring w k := by
    intro m n hn hmn
    set r : ℚ := m / n with hr
    have v_none_eq_x : s.v (n : dual_algebraic_closure_Q) ≠ 0 := (Valuation.ne_zero_iff _).2 (Int.cast_ne_zero.2 hn)
    have hr1 : s.v (r : dual_algebraic_closure_Q) ≤ 1 := by
      rw [hr, Rat.cast_div, Rat.cast_intCast, Rat.cast_intCast, map_div₀]
      exact (div_le_one (pos_iff_ne_zero.2 v_none_eq_x)).2 hmn
    have hden : s.v ((r.den : ℕ) : dual_algebraic_closure_Q) = 1 := by
      by_cases hp : s.p ∣ r.den
      · exfalso
        have hnum : ¬ s.p ∣ r.num.natAbs := fun h => Nat.not_coprime_of_dvd_of_dvd s.prime.one_lt h hp r.reduced
        have v1 : s.v (r.num : dual_algebraic_closure_Q) = 1 := by
          rcases Int.natAbs_eq r.num with h | h
          · conv_lhs => rw [h]
            rw [Int.cast_natCast]
            exact dual_derivations_frobenius.valuation_eq_one_when_coprime s hnum
          · conv_lhs => rw [h]
            rw [Int.cast_neg, Int.cast_natCast, Valuation.map_neg]
            exact dual_derivations_frobenius.valuation_eq_one_when_coprime s hnum
        have v2 : s.v ((r.den : ℕ) : dual_algebraic_closure_Q) < 1 := by
          obtain ⟨k', hk'⟩ := hp
          rw [hk', Nat.cast_mul, map_mul]
          exact (mul_le_of_le_one_right' (dual_derivations_frobenius.valuation_nat_bounded_by_one s k')).trans_lt s.lt
        have v3 : s.v ((r.den : ℕ) : dual_algebraic_closure_Q) ≠ 0 :=
          (Valuation.ne_zero_iff _).2 (Nat.cast_ne_zero.2 r.den_nz)
        rw [Rat.cast_def, map_div₀, v1] at hr1
        exact not_lt.2 ((div_le_one (pos_iff_ne_zero.2 v3)).1 hr1) v2
      · exact dual_derivations_frobenius.valuation_eq_one_when_coprime s hp
    have e : (m : Φ) * (n : Φ)⁻¹ = (r.num : Φ) * ((r.den : ℕ) : Φ)⁻¹ := by
      rw [← div_eq_mul_inv, ← div_eq_mul_inv, ← Rat.cast_def, hr, Rat.cast_div, Rat.cast_intCast, Rat.cast_intCast]
    rw [e]
    exact mul_mem (intCast_mem _ _) (inverse_in_ring (natCast_mem _ _) (by rw [logHeight_nat_bound, hden]))
  have hM : ∀ (Y : MvPolynomial (Fin g) ℤ) (n₀ : ℤ), n₀ ≠ 0 → (∀ d, s.v (Y.coeff d : dual_algebraic_closure_Q) ≤ s.v (n₀ : dual_algebraic_closure_Q)) →
      c (MvPolynomial.aeval T Y) * (n₀ : Φ)⁻¹ ∈ subfield_preimage_subring w k := by
    intro Y n₀ hn hY
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', map_sum, Finset.sum_mul]
    refine Subring.sum_mem _ fun d _ => ?_
    have e : c (algebraMap ℤ F (Y.coeff d) * ∏ i, T i ^ d i) * (n₀ : Φ)⁻¹ =
        ((Y.coeff d : Φ) * (n₀ : Φ)⁻¹) * ∏ i, c (T i) ^ d i := by
      simp only [map_mul, map_prod, map_pow, eq_intCast, map_intCast]
      ring
    rw [e]
    exact mul_mem (hq _ _ hn (hY d)) (prod_mem fun i _ => pow_mem (factorial_degree_bound i) _)
  have coefficients_realizable_as_mvpolynomials : ∀ y ∈ Subring.closure (Set.range T), ∃ Y : MvPolynomial (Fin g) ℤ, MvPolynomial.aeval T Y = y := by
    intro y hy
    have h : y ∈ Algebra.adjoin ℤ (Set.range T) := by
      rw [Algebra.adjoin_int]; exact hy
    rw [Algebra.adjoin_range_eq_range_aeval] at h
    exact (AlgHom.mem_range _).1 h
  have hK : ∀ κ ∈ Subfield.closure (Set.range T), w (c κ) ≤ 1 → c κ ∈ subfield_preimage_subring w k := by
    intro κ hκ h_kappa_ge_one
    obtain ⟨y, hy, z, hz, rfl⟩ := Subfield.mem_closure_iff.1 hκ
    rcases eq_or_ne z 0 with rfl | norm_nonneg_z
    · rw [div_zero, map_zero]; exact zero_mem _
    obtain ⟨Y, rfl⟩ := coefficients_realizable_as_mvpolynomials y hy
    obtain ⟨Z, rfl⟩ := coefficients_realizable_as_mvpolynomials z hz
    have h_z_nonneg : Z ≠ 0 := by rintro rfl; exact norm_nonneg_z (map_zero _)
    obtain ⟨d₀, hd₀, hmax⟩ := Finset.exists_max_image Z.support (fun d => s.v (Z.coeff d : dual_algebraic_closure_Q))
      (MvPolynomial.support_nonempty.2 h_z_nonneg)
    have quadratic_form_real_part_nonnegativity : Z.coeff d₀ ≠ 0 := MvPolynomial.mem_support_iff.1 hd₀
    have v_none_eq_x : s.v (Z.coeff d₀ : dual_algebraic_closure_Q) ≠ 0 := (Valuation.ne_zero_iff _).2 (Int.cast_ne_zero.2 quadratic_form_real_part_nonnegativity)
    have wz : w (c (MvPolynomial.aeval T Z)) = s.v (Z.coeff d₀ : dual_algebraic_closure_Q) := by
      rw [gauss_norm]
      exact le_antisymm (Finset.sup_le hmax) (Finset.le_sup (f := fun d => s.v (Z.coeff d : dual_algebraic_closure_Q)) hd₀)
    have weight_value_nonzero_at : w (c (MvPolynomial.aeval T Y)) ≤ s.v (Z.coeff d₀ : dual_algebraic_closure_Q) := by
      rw [map_div₀, map_div₀, wz] at h_kappa_ge_one
      exact (div_le_one (pos_iff_ne_zero.2 v_none_eq_x)).1 h_kappa_ge_one
    have h_diff_at_5 : ∀ d, s.v (Y.coeff d : dual_algebraic_closure_Q) ≤ s.v (Z.coeff d₀ : dual_algebraic_closure_Q) := by
      intro d
      by_cases hd : d ∈ Y.support
      · exact (Finset.le_sup (f := fun d => s.v (Y.coeff d : dual_algebraic_closure_Q)) hd).trans ((gauss_norm Y).symm.le.trans weight_value_nonzero_at)
      · rw [MvPolynomial.notMem_support_iff.1 hd, Int.cast_zero, map_zero]; exact zero_le
    have h_diff_on_ball_3 : ∀ d, s.v (Z.coeff d : dual_algebraic_closure_Q) ≤ s.v (Z.coeff d₀ : dual_algebraic_closure_Q) := by
      intro d
      by_cases hd : d ∈ Z.support
      · exact hmax d hd
      · rw [MvPolynomial.notMem_support_iff.1 hd, Int.cast_zero, map_zero]; exact zero_le
    have h_nonneg_cast : (Z.coeff d₀ : Φ) ≠ 0 := fun h => v_none_eq_x (by rw [← hint, h, map_zero])
    have hcz : c (MvPolynomial.aeval T Z) ≠ 0 := by
      intro h; rw [h, map_zero] at wz; exact v_none_eq_x wz.symm
    have hu : w (c (MvPolynomial.aeval T Z) * (Z.coeff d₀ : Φ)⁻¹) = 1 := by
      rw [map_mul, map_inv₀, wz, hint, mul_inv_cancel₀ v_none_eq_x]
    have e : c (MvPolynomial.aeval T Y / MvPolynomial.aeval T Z) = (c (MvPolynomial.aeval T Y) * (Z.coeff d₀ : Φ)⁻¹) *
        (c (MvPolynomial.aeval T Z) * (Z.coeff d₀ : Φ)⁻¹)⁻¹ := by
      rw [map_div₀]
      field_simp
    rw [e]
    exact mul_mem (hM Y _ quadratic_form_real_part_nonnegativity h_diff_at_5) (inverse_in_ring (hM Z _ quadratic_form_real_part_nonnegativity h_diff_on_ball_3) hu)
  obtain ⟨q, hqc, zero_character_bounded_denominator, integral_valued_implies_bounded_denominator⟩ := hT.coordinate_field_transcendental_separable f hf
  have hcf : c f ∈ w.valuationSubring := (Valuation.mem_valuationSubring_iff w _).2 hf
  set t : w.valuationSubring := ⟨c f, hcf⟩
  obtain ⟨q_maps_into_valuation_subring, h_ratio_in_o⟩ : q.map (c : F →+* Φ) ∈ Polynomial.lifts w.valuationSubring.subtype := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro i
    rw [coeff_map]
    exact ⟨⟨c (q.coeff i), (Valuation.mem_valuationSubring_iff w _).2 (hqc i).2⟩, rfl⟩
  have h_q_map_eq : q_maps_into_valuation_subring.map w.valuationSubring.subtype = q.map (c : F →+* Φ) := h_ratio_in_o
  have e0 : ((q_maps_into_valuation_subring.eval t : w.valuationSubring) : Φ) = c (q.eval f) := by
    show w.valuationSubring.subtype (q_maps_into_valuation_subring.eval t) = _
    rw [← Polynomial.eval₂_hom, ← Polynomial.eval_map, h_q_map_eq]
    change Polynomial.eval ((c : F →+* Φ) f) (q.map (c : F →+* Φ)) = (c : F →+* Φ) (q.eval f)
    rw [Polynomial.eval_map, Polynomial.eval₂_hom]
  have e1 : (((derivative q_maps_into_valuation_subring).eval t : w.valuationSubring) : Φ) = c (q.derivative.eval f) := by
    show w.valuationSubring.subtype ((derivative q_maps_into_valuation_subring).eval t) = _
    rw [← Polynomial.eval₂_hom, ← Polynomial.eval_map, ← Polynomial.derivative_map, h_q_map_eq]
    change Polynomial.eval ((c : F →+* Φ) f) (derivative (q.map (c : F →+* Φ))) = (c : F →+* Φ) (q.derivative.eval f)
    rw [Polynomial.derivative_map, Polynomial.eval_map, Polynomial.eval₂_hom]
  set mod_p_ring_hom := q_maps_into_valuation_subring.map (residue w.valuationSubring)
  have transition_matrix_existence : mod_p_ring_hom.eval (residue w.valuationSubring t) = 0 := by
    rw [Polynomial.eval_map, Polynomial.eval₂_hom, residue_eq_zero_iff_val_lt_one_residue_lift_subfield_preimage, e0]
    exact zero_character_bounded_denominator
  have q_in_weight_submodule : mod_p_ring_hom ≠ 0 := by
    intro h
    have h' : (derivative mod_p_ring_hom).eval (residue w.valuationSubring t) = 0 := by rw [h]; simp
    rw [Polynomial.derivative_map, Polynomial.eval_map, Polynomial.eval₂_hom, residue_eq_zero_iff_val_lt_one_residue_lift_subfield_preimage, e1] at h'
    exact (lt_irrefl (1 : ℝ≥0)) (integral_valued_implies_bounded_denominator ▸ h')
  obtain ⟨p', hp'⟩ : mod_p_ring_hom ∈ Polynomial.lifts (algebraMap k (ResidueField w.valuationSubring)) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro i
    have hc : ((q_maps_into_valuation_subring.coeff i : w.valuationSubring) : Φ) = c (q.coeff i) := by
      have := congrArg (fun p => Polynomial.coeff p i) h_q_map_eq
      simpa [coeff_map] using this
    have hm := mem_subfield_preimage_iff.1 (hK _ (hqc i).1 (hqc i).2)
    rw [← hc, residue_eq_lift] at hm
    obtain ⟨-, hm⟩ := hm
    exact ⟨⟨_, hm⟩, by rw [coeff_map]; rfl⟩
  have hp'' : p'.map (algebraMap k (ResidueField w.valuationSubring)) = mod_p_ring_hom := hp'
  refine ⟨p', fun h => q_in_weight_submodule (by rw [← hp'', h, Polynomial.map_zero]), ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, hp'', show residue_map_dual_number_valuation w (c f) = residue w.valuationSubring t from
    residue_eq_lift w t]
  exact transition_matrix_existence

end bounded_height_framework.gaussian_theta_transformations.valuation_independence_main_theorems.residue_map_valuation_subring
