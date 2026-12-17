import Proofs.valuation_finitary_sum_properties
import Proofs.integral_point_characterization
import Proofs.frame_derivative_root

namespace bounded_height_framework.reduced_basis_valuation.counting_bound_axioms

open Module Polynomial IntermediateField
open scoped NNReal Classical

theorem product_valuation_implication_valuation_residue_field_approximation_3 : product_valuation_implication_valuation_residue_field_approximation_2 := by
  intro hC hK hS hB L Ω F _ _ _ _ _ _ b S V hb hV β hβ C t g g' ht
  have k := hK L Ω F b S V hb hV
  let R := loc_is_subring V hC β C
  obtain ⟨s, s0, hs⟩ := hB L Ω F b S V hb hV β hβ C t g g' ht
  have lift : ∀ γ ∈ S.count_in_N, V.Germ b γ C → ∃ a ∈ V.Loc γ C, γ.2.to_fin_conversion (V.red γ.1 a) = 1 ∧ V.v (S.H_dominates_image γ).1 a < 1 := by
    intro γ hγ h
    obtain ⟨z, hz⟩ := hC.h_val_surjective _ _ γ.2
    have h0 : γ.2.upper_tail_sup 0 z := Or.inr (by omega)
    obtain ⟨a, ha, h1, h2⟩ := h.lift z h0
    refine ⟨a, ha, h1 ▸ hz, (hV.extend_valuation_zero _ _ ha.2.2).1 ?_⟩
    rw [h2 hγ, (γ.2.val_eq_zero_iff_nonunit hC h0).2 (Or.inr hz.ge), map_zero]
  obtain ⟨a, ha, one_le_I1, s2⟩ := lift β hβ g
  obtain ⟨a', ha', three_le_two_pow_I1, s1⟩ := lift _ (S.action_membership_equiv.2 hβ) g'
  rw [loc_invariance_under_shift] at ha'
  rw [S.involution_is_identity] at s1
  have smul_2 : ∀ (i) (y z : F), V.v i y < 1 → V.v i z ≤ 1 → V.v i (y * z) < 1 := fun i y z h1 h2 => by
    rw [map_mul]; exact mul_lt_one_of_nonneg_of_lt_one_left zero_le h1 h2
  have keep : ∀ (i) (y z : F), V.v i y ≤ 1 → V.v i z < 1 → V.red i (y - z) = V.red i y := fun i y z h1 h2 => by
    rw [hV.red_sub h1 h2.le, (hV.extend_valuation_zero _ _ h2.le).2 h2, sub_zero]
  obtain ⟨c, c0, c1, hc⟩ : ∃ c : Ω, c ≠ 0 ∧ b c < 1 ∧ V.v β.1 (a * a') ≤ b c ∧ V.v (S.H_dominates_image β).1 (a * a') ≤ b c := by
    obtain ⟨c₁, h1⟩ := (k.h_derivation_prop β.1).2 (a * a')
    obtain ⟨c₂, h2⟩ := (k.h_derivation_prop (S.H_dominates_image β).1).2 (a * a')
    have p : a * a' ≠ 0 := mul_ne_zero (by rintro rfl; simp [k.zero, valuation_subring_data_reduced_basis_valuation.valuation_alt_zero_maps_to_zero] at one_le_I1)
      (by rintro rfl; simp [k.zero, valuation_subring_data_reduced_basis_valuation.valuation_alt_zero_maps_to_zero] at three_le_two_pow_I1)
    rcases le_total (b c₁) (b c₂) with h | h
    · exact ⟨c₂, by rintro rfl; exact p (by simpa using h2), h2 ▸ smul_2 _ _ _ s2 ha'.2.2, h1 ▸ h, h2.le⟩
    · exact ⟨c₁, by rintro rfl; exact p (by simpa using h1), h1 ▸ mul_comm a a' ▸ smul_2 _ _ _ s1 ha.2.1, h1.le, h2 ▸ h⟩
  have span_2 : 0 < b c := by simpa [pos_iff_ne_zero] using c0
  have cp : ∀ n : ℕ, b (c ^ (n + 1)) < 1 := fun n => by rw [map_pow]; exact pow_lt_one₀ zero_le c1 n.succ_ne_zero
  have step : ∀ n : ℕ, ∃ x ∈ V.Loc β C, ∃ y ∈ V.Loc β C, β.2.to_fin_conversion (V.red β.1 x) = 1 ∧ V.v (S.H_dominates_image β).1 x < 1 ∧
      (S.H_dominates_image β).2.to_fin_conversion (V.red (S.H_dominates_image β).1 y) = 1 ∧ V.v β.1 y < 1 ∧ ∃ e : Ω, ∃ r ∈ V.Loc β C,
        x * y = algebraMap Ω F e + algebraMap Ω F (c ^ (n + 1)) * r := by
    intro n
    induction n with
    | zero =>
      refine ⟨a, ha, a', ha', one_le_I1, s2, three_le_two_pow_I1, s1, 0, a * a' / algebraMap Ω F c, ⟨fun x hx => ?_, ?_, ?_⟩, ?_⟩
      · simpa [div_eq_mul_inv] using x.field_valuation_mul hC.valuation_log_index_multiplicative_height_valuation_decompositio ((R.mul_mem ha ha').1 x hx) (x.zero_algebraMap hC.trivial_on_base c⁻¹)
      · rw [map_div₀, hV.ext]; exact (div_le_one₀ span_2).2 hc.1
      · rw [map_div₀, hV.ext]; exact (div_le_one₀ span_2).2 hc.2
      · rw [map_zero, zero_add, zero_add, pow_one, mul_div_cancel₀ _ (by simpa using c0)]
    | succ n ih =>
      obtain ⟨x, hx, y, hy, p1, p2, two_pow_le_ack_three, pow_four_le_two_pow, e, r, hr, he⟩ := ih
      obtain ⟨e', -, r₁, h₁, r₂, h₂, homogeneous_submodule_as_span⟩ := hS L Ω F b S V hb hV β hβ C g g' x hx y hy p1 p2 two_pow_le_ack_three pow_four_le_two_pow r hr
      have cm := algebraMap_mem_2 V hC hV β C (cp n).le
      have q : ∀ i z, V.v i z ≤ 1 → V.v i (algebraMap Ω F (c ^ (n + 1)) * z) < 1 := fun i z h =>
        smul_2 _ _ _ ((hV.ext _ _).trans_lt (cp n)) h
      refine ⟨_, R.sub_mem hx (R.mul_mem cm h₂), _, R.sub_mem hy (R.mul_mem cm h₁), ?_,
        Valuation.map_sub_lt _ p2 (q _ _ h₂.2.2), ?_, Valuation.map_sub_lt _ pow_four_le_two_pow (q _ _ h₁.2.1), e + c ^ (n + 1) * e',
        _, R.mul_mem (R.pow_mem (algebraMap_mem_2 V hC hV β C c1.le) n) (R.mul_mem h₁ h₂), ?_⟩
      · rwa [keep _ _ _ hx.2.1 (q _ _ h₂.2.1)]
      · rwa [keep _ _ _ hy.2.2 (q _ _ h₁.2.2)]
      · simp only [map_add, map_mul, map_pow] at he ⊢
        linear_combination he + algebraMap Ω F c ^ (n + 1) * homogeneous_submodule_as_span
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one s0 c1
  obtain ⟨x, hx, y, hy, p1, p2, two_pow_le_ack_three, -, e, r, hr, he⟩ := step n
  have parameter_y_at_least_one : V.v (S.H_dominates_image β).1 y = 1 := (hV.red_ne_zero_iff_val_eq_one hy.2.2).2 fun h => by simp [h, valuation_subring_data_reduced_basis_valuation.valuation_alt_zero_maps_to_zero] at two_pow_le_ack_three
  have lt : b (c ^ (n + 1)) < V.v (S.H_dominates_image β).1 x := by
    rw [map_pow]
    exact ((pow_le_pow_of_le_one zero_le c1.le n.le_succ).trans_lt hn).trans_le (hs x hx p1)
  have be : b e = V.v (S.H_dominates_image β).1 x := by
    have h1 : V.v (S.H_dominates_image β).1 (algebraMap Ω F (c ^ (n + 1)) * r) < V.v (S.H_dominates_image β).1 (x * y) := by
      rw [map_mul, map_mul, parameter_y_at_least_one, mul_one, hV.ext]
      exact (mul_le_of_le_one_right zero_le hr.2.2).trans_lt lt
    have h2 := Valuation.map_sub_eq_of_lt_left _ h1
    rwa [map_mul, parameter_y_at_least_one, mul_one, he, add_sub_cancel_right, hV.ext] at h2
  have e0 : 0 < b e := be ▸ zero_le.trans_lt lt
  have e1 : e ≠ 0 := by simpa [pos_iff_ne_zero] using e0
  have κ : b (c ^ (n + 1) / e) < 1 := by rw [map_div₀, div_lt_one₀ e0, be]; exact lt
  set u := 1 + algebraMap Ω F (c ^ (n + 1) / e) * r with hu
  have q : ∀ i, V.v i r ≤ 1 → V.v i u = 1 ∧ V.red i u = 1 := fun i h => by
    have h1 := smul_2 i _ _ ((hV.ext _ _).trans_lt κ) h
    exact ⟨Valuation.map_one_add_of_lt _ h1, by
      rw [hu, hV.cast_zmod_add _ _ _ (by simp) h1.le, (hV.extend_valuation_zero _ _ h1.le).2 h1, add_zero, k.one]⟩
  have units_map_matrix : u ∈ V.Loc β C := R.add_mem R.one_mem (R.mul_mem (algebraMap_mem_2 V hC hV β C κ.le) hr)
  have u0 : u ≠ 0 := fun h => by simpa [h] using (q _ hr.2.1).1
  have membership_implies_cauchy : u⁻¹ ∈ V.Loc β C := ⟨fun z hz => z.integral_inv_of_unit_residue hC u0 ((z.val_ne_zero_iff_unit_valuation_arithmetic_laurent_series hC u0 (units_map_matrix.1 z hz)).1 fun h => by
    simpa [h, valuation_reduction_data_reduced_basis_valuation.ev, (q _ hr.2.1).2, valuation_subring_data_reduced_basis_valuation.ring_hom_preserves_one_discriminant_height_main _ hC] using (g.value u units_map_matrix).2 z hz),
    by simp [(q _ hr.2.1).1], by simp [(q _ hr.2.2).1]⟩
  refine ⟨x, hx, _, R.mul_mem hy membership_implies_cauchy, p1, ?_, e, e1, be ▸ p2, ?_⟩
  · rwa [hV.cast_zmod_mul _ _ _ hy.2.2 membership_implies_cauchy.2.2, hV.red_inv_val_eq_one (q _ hr.2.2).1, (q _ hr.2.2).2, inv_one, mul_one]
  · rw [← mul_assoc, mul_inv_eq_iff_eq_mul₀ u0, he, hu, mul_add, mul_one, ← mul_assoc, ← map_mul,
      mul_div_cancel₀ _ e1]

end bounded_height_framework.reduced_basis_valuation.counting_bound_axioms
