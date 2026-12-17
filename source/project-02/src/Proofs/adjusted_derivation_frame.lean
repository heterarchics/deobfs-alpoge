import Proofs.empty_module_5

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.Val.adjusted_derivation_and_frame

open reduced_basis_valuation
open scoped Classical

variable {k K : Type} [Field k] [Field K] [Algebra k K] [alg_closed_char_zero_with_transcendental_ext k K]

def adjusted_derivation (X : Frame k K) (a : Derivation ℤ K K) (z : K) : Derivation ℤ K K :=
  a - (a z / X.D z) • X.D.restrictScalars ℤ

variable (L : conjecture_bundle_reduced_basis_valuation)
include L

theorem zero_index_eq_zero (P : valuation_subring_data_reduced_basis_valuation k K) {z : K} (hz : P.to_fin_conversion z = 1) (j : ℤ) : P.basis_enum z j 0 = 0 := by
  have h := L.partial_sum_coeff_recovery k K P z 0 0 j (j + 1) (fun _ => 0) hz (Or.inl rfl) (by omega)
    (by simp)
  exact h.2 j (by simp)

theorem adjusted_derivation_commutes_with_val (X : Frame k K) (P : valuation_subring_data_reduced_basis_valuation k K) {z : K} (hz : P.to_fin_conversion z = 1)
    (d : Derivation ℤ k k) (a : Derivation ℤ K K) (hl : good_element_condition_growth_sequence_moments d a) (f : K) (i : ℤ) :
    P.basis_enum z i (adjusted_derivation X a z f) = d (P.basis_enum z i f) := by
  have hDz := X.frame_derivative_nonzero_at_root_reduced_basis_valuation L.trivial_on_base L.exists_derivation_unit L.derivation_scaling_value P hz
  have norm_nonneg_z : adjusted_derivation X a z z = 0 := by
    simp only [adjusted_derivation, Derivation.sub_apply, Derivation.smul_apply, Derivation.restrictScalars_apply,
      smul_eq_mul]
    rw [div_mul_cancel₀ _ hDz, sub_self]
  have hlift : ∀ c : k, adjusted_derivation X a z (algebraMap k K c) = algebraMap k K (d c) := by
    intro c
    simp only [adjusted_derivation, Derivation.sub_apply, Derivation.smul_apply, Derivation.restrictScalars_apply,
      smul_eq_mul, Derivation.map_algebraMap, mul_zero, sub_zero]
    exact hl c
  obtain ⟨-, h⟩ := L.h_derivation_coeff_formula k K P z (adjusted_derivation X a z) d hz hlift
  rw [h f i, norm_nonneg_z]
  rw [Finset.sum_eq_zero fun j _ => by rw [zero_index_eq_zero L P hz, zero_mul, zero_mul], add_zero]

theorem adjusted_derivation_preserves_condition (X : Frame k K) (P : valuation_subring_data_reduced_basis_valuation k K) {z : K} (hz : P.to_fin_conversion z = 1)
    (d : Derivation ℤ k k) (a : Derivation ℤ K K) (hl : good_element_condition_growth_sequence_moments d a) {n : ℤ} {f : K}
    (hf : P.upper_tail_sup n f) : P.upper_tail_sup n (adjusted_derivation X a z f) := by
  by_cases h0 : adjusted_derivation X a z f = 0
  · exact Or.inl h0
  refine Or.inr ?_
  by_contra hlt
  replace hlt := not_le.mp hlt
  have kernel_nonzero := (L.coeff_nonvanishing k K P z _ hz h0).2
  rw [adjusted_derivation_commutes_with_val L X P hz d a hl] at kernel_nonzero
  apply kernel_nonzero
  rcases hf with hf | hf
  · rw [hf, zero_index_eq_zero L P hz, map_zero]
  · have rational_in_zmultiples_implies_zero : f ≠ 0 := by
      rintro rfl
      exact h0 (map_zero _)
    rw [(L.coeff_nonvanishing k K P z f hz rational_in_zmultiples_implies_zero).1 _ (by omega), map_zero]

theorem frame_derivative_identity (X : Frame k K) (P : valuation_subring_data_reduced_basis_valuation k K) (d : Derivation ℤ k k) (a : Derivation ℤ K K)
    (hl : good_element_condition_growth_sequence_moments d a) (hx : a X.x = 0) {c : k} (ht : P.upper_tail_sup (X.K P + 1) (X.x - algebraMap k K c))
    {η : K} (hη : P.upper_tail_sup (-(2 * X.K P)) η) :
    X.residue_map_abbrev P (η * a P.frame_K_of_other_place / X.D P.frame_K_of_other_place) = -(d c * X.residue_map_abbrev P η) := by
  have hz := P.valuation_uniformizer_val L.h_val_surjective
  set z := P.frame_K_of_other_place
  set q := a z / X.D z
  have h_bound_109 : adjusted_derivation X a z (X.x - algebraMap k K c) = -algebraMap k K (d c) - q := by
    simp only [adjusted_derivation, Derivation.sub_apply, Derivation.smul_apply, Derivation.restrictScalars_apply,
      smul_eq_mul, map_sub, Derivation.map_algebraMap, hx, hl c, X.hD, mul_one, q]
    ring
  have hg := adjusted_derivation_preserves_condition L X P hz d a hl ht
  rw [h_bound_109] at hg
  have H_product_rule : P.upper_tail_sup (-(X.K P)) (-(η * (-algebraMap k K (d c) - q))) :=
    P.val_neg_valuation_algebraic_properties_3 L.valuation_log_index_multiplicative_height_valuation_decompositio (P.val_mono_valuation_algebraic_properties_3 (by omega) (P.field_valuation_mul L.valuation_log_index_multiplicative_height_valuation_decompositio hη hg))
  have heq : η * a z / X.D z =
      -(η * (-algebraMap k K (d c) - q)) + algebraMap k K (-d c) * η := by
    simp only [q, map_neg]
    ring
  rw [heq, (L.h_frame_map_linearity k K X P _ _ 0).1, L.frame_vanishing_2 k K X P _ H_product_rule,
    (L.h_frame_map_linearity k K X P η η (-d c)).2]
  ring

theorem frame_derivative_vanishes (X : Frame k K) (P : valuation_subring_data_reduced_basis_valuation k K) (d : Derivation ℤ k k) (a : Derivation ℤ K K)
    (hl : good_element_condition_growth_sequence_moments d a) (hx : a X.x = 0) (hK : X.K P = -2) (add_order_eq_n : P.upper_tail_sup (-1) X.x)
    {η : K} (hη : P.upper_tail_sup (-(2 * X.K P)) η) : X.residue_map_abbrev P (η * a P.frame_K_of_other_place / X.D P.frame_K_of_other_place) = 0 := by
  have hz := P.valuation_uniformizer_val L.h_val_surjective
  set z := P.frame_K_of_other_place
  set q := a z / X.D z
  have h_bound_109 : adjusted_derivation X a z X.x = -q := by
    simp only [adjusted_derivation, Derivation.sub_apply, Derivation.smul_apply, Derivation.restrictScalars_apply,
      smul_eq_mul, hx, X.hD, mul_one, zero_sub, q]
  have hg := adjusted_derivation_preserves_condition L X P hz d a hl add_order_eq_n
  rw [h_bound_109] at hg
  have hq := P.val_neg_valuation_algebraic_properties_3 L.valuation_log_index_multiplicative_height_valuation_decompositio hg
  rw [neg_neg] at hq
  have H_product_rule : P.upper_tail_sup (-(X.K P)) (η * q) := P.val_mono_valuation_algebraic_properties_3 (by omega) (P.field_valuation_mul L.valuation_log_index_multiplicative_height_valuation_decompositio hη hq)
  rw [mul_div_assoc]
  exact L.frame_vanishing_2 k K X P _ H_product_rule

end bounded_height_framework.scheme_height_bounds.Val.adjusted_derivation_and_frame

namespace bounded_height_framework.scheme_height_bounds.Val

open reduced_basis_valuation
open scoped Classical

theorem val_prop_8_main_result : val_prop_8 := by
  intro L hO k K _ _ _ _ X s b hb d a hl hx η hη
  obtain ⟨pred_trace, -, -, hfin, hy⟩ := hO k K X s b hb
  have h_upper_tail_sup_3 : ∀ P : valuation_subring_data_reduced_basis_valuation k K, P.upper_tail_sup (-(2 * X.K P)) η := by
    intro P
    have h := (L.valuation_ring_membership k K _ η).1 hη P
    simpa [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] using h
  have hxc : ∀ c : k, X.x - algebraMap k K c ≠ 0 := fun c h =>
    pred_trace (sub_eq_zero.mp h ▸ isAlgebraic_algebraMap c)
  have existence_special_eigenvector : ∀ P : valuation_subring_data_reduced_basis_valuation k K, X.residue_map_abbrev P (η * a P.frame_K_of_other_place / X.D P.frame_K_of_other_place) =
      ∑ i, if P.upper_tail_sup 1 (X.x - algebraMap k K (b i)) then -(d (b i) * X.residue_map_abbrev P η) else 0 := by
    intro P
    by_cases h0 : P.upper_tail_sup 0 X.x
    · have h1 : P.upper_tail_sup 1 (X.x - algebraMap k K (P.val X.x)) := L.val_residue_approx k K P _ h0
      obtain ⟨-, -, contrapositive_vanishing_witt_vector, h_valuation_power, pointwise_eq_hyp⟩ := (hy P).2 _ h1
      have ht : P.upper_tail_sup (X.K P + 1) (X.x - algebraMap k K (P.val X.x)) :=
        Or.inr (by rw [contrapositive_vanishing_witt_vector]; omega)
      rw [adjusted_derivation_and_frame.frame_derivative_identity L X P d a hl hx ht (h_upper_tail_sup_3 P)]
      by_cases hc : P.val X.x ∈ Set.range b
      · obtain ⟨i0, kernel_preservation_bounded_height_polynomials_and_eigenform_exi⟩ := hc
        rw [Finset.sum_eq_single i0]
        · simp only [kernel_preservation_bounded_height_polynomials_and_eigenform_exi, h1, ↓reduceIte]
        · intro j _ hj
          refine ite_eq_right_iff.mpr fun independent_on_Z => ?_
          exfalso
          have hbj : b j ≠ P.val X.x := by
            rw [← kernel_preservation_bounded_height_polynomials_and_eigenform_exi]
            exact fun h => hj (hb.inj h)
          have k_nonneg := pointwise_eq_hyp (b j) hbj
          rcases independent_on_Z with h | h
          · exact hxc _ h
          · omega
        · simp
      · have hK0 := h_valuation_power hc
        have hr : X.residue_map_abbrev P η = 0 := L.frame_vanishing_2 k K X P η (by simpa [hK0] using h_upper_tail_sup_3 P)
        rw [hr, mul_zero, neg_zero]
        refine (Finset.sum_eq_zero fun i _ => ?_).symm
        simp
    · have degree_bound_eq_2 := ((hy P).1 h0)
      have hx0 : P.to_fin_conversion X.x = -1 := by simpa using degree_bound_eq_2.2 0
      rw [adjusted_derivation_and_frame.frame_derivative_vanishes L X P d a hl hx degree_bound_eq_2.1 (Or.inr hx0.ge) (h_upper_tail_sup_3 P)]
      refine (Finset.sum_eq_zero fun i _ => ?_).symm
      exact ite_eq_right_iff.mpr fun h => absurd ((hy P).2 _ h).1 h0
  have hsupp : ∀ i, (Function.support fun P : valuation_subring_data_reduced_basis_valuation k K =>
      if P.upper_tail_sup 1 (X.x - algebraMap k K (b i)) then -(d (b i) * X.residue_map_abbrev P η) else 0).Finite := by
    intro i
    refine (hfin (b i)).subset fun P hP => ?_
    by_contra h
    exact hP (ite_eq_right_iff.mpr fun h' => absurd h' h)
  unfold frame_deriv_sum
  rw [finsum_congr existence_special_eigenvector, finsum_sum_comm _ _ fun i _ => hsupp i, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold int_to_zmod_reduction
  simp only [finsum_eq_if]
  rw [neg_mul_eq_neg_mul, mul_finsum]
  refine finsum_congr fun P => ?_
  split_ifs <;> ring

end bounded_height_framework.scheme_height_bounds.Val
