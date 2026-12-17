import Proofs.tensor_norm_box_property
import Proofs.tensor_box_submodule_filtration

namespace bounded_height_framework.reduced_basis_valuation.integral_closure_condition_integral_closure_valuation_correspondence

open Module TensorProduct
open scoped NNReal Classical

namespace derivation_valuation_shift_property

variable {k F : Type} [Field k] [Field F] [Algebra k F] [alg_closed_char_zero_with_transcendental_ext k F] (hC : conjecture_bundle_reduced_basis_valuation) (P : valuation_subring_data_reduced_basis_valuation k F)
include hC

theorem valuation_zero_at_zero_valuation_residue_field_approximation : P.val (0 : F) = 0 :=
  P.val_one_eq hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.multiplicative_to_additive_valuation hC.trivial_on_base hC.val_residue_approx (c := 0) (Or.inl (by simp))

theorem zero_index_eq_zero (z : F) (j : ℤ) : P.basis_enum z j 0 = 0 := by
  have hr : ∀ m, P.reduced_power z 0 m = 0 := by
    intro m
    induction m with
    | zero => simp [valuation_subring_data_reduced_basis_valuation.reduced_power]
    | succ m ih => simp [valuation_subring_data_reduced_basis_valuation.reduced_power, ih, valuation_zero_at_zero_valuation_residue_field_approximation hC P]
  unfold valuation_subring_data_reduced_basis_valuation.basis_enum
  split_ifs
  · rfl
  · rw [hr, valuation_zero_at_zero_valuation_residue_field_approximation hC P]

theorem of_vanishing_below {z g : F} {m : ℤ} (hz : P.to_fin_conversion z = 1) (h : ∀ i < m, P.basis_enum z i g = 0) : P.upper_tail_sup m g := by
  by_cases hg : g = 0
  · exact Or.inl hg
  refine Or.inr ?_
  by_contra hlt
  push Not at hlt
  exact (hC.coeff_nonvanishing k F P z g hz hg).2 (h _ hlt)

theorem taylor_coeff_beyond_degree_is_zero {z g : F} {m i : ℤ} (hz : P.to_fin_conversion z = 1) (hg : P.upper_tail_sup m g) (hi : i < m) : P.basis_enum z i g = 0 := by
  by_cases h0 : g = 0
  · rw [h0]; exact zero_index_eq_zero hC P z i
  · exact (hC.coeff_nonvanishing k F P z g hz h0).1 i (lt_of_lt_of_le hi ((P.iff_le_valuation h0).1 hg))

end derivation_valuation_shift_property

open derivation_valuation_shift_property in
theorem lattice_reduction_implies_valuation_shift : prop_implies_lattice_reduction_valuation_main_results_4 := by
  intro hC k F _ _ _ _ X P z hz
  have gen_frame_properties : ∀ (d : Derivation ℤ k k) a, good_element_condition_growth_sequence_moments d a →
      (∀ e ≤ (1 : ℤ), P.upper_tail_sup e (a z) → ∀ n f, P.upper_tail_sup n f → P.upper_tail_sup (n + e - 1) (a f)) ∧
      (P.upper_tail_sup 0 (a z) → ∀ f, P.upper_tail_sup 0 f → P.upper_tail_sup 0 (a f)) ∧
      (a z ≠ 0 → P.to_fin_conversion (a z) = 0 → ∀ f, P.to_fin_conversion f ≠ 0 → a f ≠ 0 ∧ P.to_fin_conversion (a f) = P.to_fin_conversion f - 1) := by
    intro d a hl
    have h_one_le_pow_5 := hC.h_derivation_coeff_formula k F P z a d hz hl
    have hi : ∀ e ≤ (1 : ℤ), P.upper_tail_sup e (a z) → ∀ n f, P.upper_tail_sup n f → P.upper_tail_sup (n + e - 1) (a f) := by
      intro e he hae n f hf
      apply of_vanishing_below hC P hz
      intro i hi
      rw [h_one_le_pow_5.2 f i, taylor_coeff_beyond_degree_is_zero hC P hz hf (show i < n by omega), map_zero, zero_add]
      apply Finset.sum_eq_zero
      intro j hj
      rw [Finset.mem_Icc] at hj
      by_cases h_z_prop : a z = 0
      · rw [h_z_prop, zero_index_eq_zero hC P, zero_mul, zero_mul]
      · have hj' : e ≤ j := ((P.iff_le_valuation h_z_prop).1 hae).trans hj.1
        rw [taylor_coeff_beyond_degree_is_zero hC P hz hf (show i - j + 1 < n by omega), mul_zero]
    refine ⟨hi, ?_, ?_⟩
    · intro h0 f hf
      have := h_one_le_pow_5.1.2 ((hC.valuation_ring_char k F P _).2 h0)
      exact (hC.valuation_ring_char k F P _).1 (this f ((hC.valuation_ring_char k F P f).2 hf))
    · intro h_z_prop add_order_eq_n f hf
      have rational_in_zmultiples_implies_zero : f ≠ 0 := fun h => hf (by rw [h, P.valuation_alt_zero_maps_to_zero])
      have : CharZero k := alg_closed_char_zero_with_transcendental_ext.char_zero_k (k := k) (F := F)
      have hc : P.basis_enum z (P.to_fin_conversion f - 1) (a f) ≠ 0 := by
        rw [h_one_le_pow_5.2 f (P.to_fin_conversion f - 1), taylor_coeff_beyond_degree_is_zero hC P hz ((P.iff_le_valuation rational_in_zmultiples_implies_zero).2 le_rfl) (by omega), map_zero, zero_add,
          add_order_eq_n, show P.to_fin_conversion f - 1 + 1 - P.to_fin_conversion f = 0 by ring, Finset.Icc_self, Finset.sum_singleton,
          show P.to_fin_conversion f - 1 - 0 + 1 = P.to_fin_conversion f by ring]
        refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_
        · have := (hC.coeff_nonvanishing k F P z (a z) hz h_z_prop).2
          rwa [add_order_eq_n] at this
        · exact_mod_cast hf
        · exact (hC.coeff_nonvanishing k F P z f hz rational_in_zmultiples_implies_zero).2
      have kernel_nonzero : a f ≠ 0 := fun h => hc (by rw [h, zero_index_eq_zero hC P])
      refine ⟨kernel_nonzero, le_antisymm ?_ ?_⟩
      · by_contra hlt
        push Not at hlt
        exact hc (taylor_coeff_beyond_degree_is_zero hC P hz ((P.iff_le_valuation kernel_nonzero).2 le_rfl) hlt)
      · have h1 := hi 0 (by norm_num) (Or.inr (by rw [add_order_eq_n])) (P.to_fin_conversion f) f ((P.iff_le_valuation rational_in_zmultiples_implies_zero).2 le_rfl)
        have := (P.iff_le_valuation kernel_nonzero).1 h1
        omega
  refine ⟨gen_frame_properties, fun f hf => ?_⟩
  set δ : Derivation k F F := (X.D z)⁻¹ • X.D with h_det_eq_8
  have hDz := X.frame_derivative_nonzero_at_root_reduced_basis_valuation hC.trivial_on_base hC.exists_derivation_unit hC.derivation_scaling_value P hz
  have hij_result : δ z = 1 := by
    rw [h_det_eq_8, Derivation.smul_apply, smul_eq_mul, inv_mul_cancel₀ hDz]
  obtain ⟨h1, h2, h3⟩ := gen_frame_properties 0 _ (derivation_restrict_scalars_zero δ)
  have hR : ∀ g, (δ.restrictScalars ℤ) g = δ g := fun _ => rfl
  simp only [hR] at h1 h2 h3
  have norm_nonneg_z : P.upper_tail_sup 0 (δ z) := by rw [hij_result]; exact Or.inr (by rw [P.height_one_valuation_one hC.valuation_log_index_multiplicative_height_valuation_decompositio])
  have hreg : ∀ (j : ℕ) g, P.upper_tail_sup 0 g → P.upper_tail_sup 0 (δ^[j] g) := by
    intro j
    induction j with
    | zero => intro g hg; simpa using hg
    | succ j ih =>
      intro g hg
      rw [Function.iterate_succ_apply']
      exact h2 norm_nonneg_z _ (ih g hg)
  have h_equiv : ∀ (m : ℤ) g, P.upper_tail_sup m g → P.upper_tail_sup (m - 1) (δ g) := fun m g hg => by
    simpa using h1 0 (by norm_num) norm_nonneg_z m g hg
  have h_flatness : ∀ g, P.to_fin_conversion g ≠ 0 → δ g ≠ 0 ∧ P.to_fin_conversion (δ g) = P.to_fin_conversion g - 1 :=
    h3 (by rw [hij_result]; exact one_ne_zero) (by rw [hij_result, P.height_one_valuation_one hC.valuation_log_index_multiplicative_height_valuation_decompositio])
  refine ⟨fun j => hreg j f hf, fun n => ⟨fun hn j hj => ?_, ?_⟩⟩
  · have is_match_at : ∀ j : ℕ, P.upper_tail_sup ((n : ℤ) - j) (δ^[j] f) := by
      intro j
      induction j with
      | zero => simpa using hn
      | succ j ih =>
        rw [Function.iterate_succ_apply']
        have := h_equiv _ _ ih
        push_cast
        rwa [sub_sub] at this
    apply P.val_one_eq hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.multiplicative_to_additive_valuation hC.trivial_on_base hC.val_residue_approx
    rw [map_zero, sub_zero]
    exact P.val_mono_valuation_algebraic_properties_3 (by omega) (is_match_at j)
  · induction n generalizing f with
    | zero => intro _; simpa using hf
    | succ n ih =>
      intro h
      have hn : P.upper_tail_sup n f := ih f hf (fun j hj => h j (by omega))
      by_cases rational_in_zmultiples_implies_zero : f = 0
      · exact Or.inl rational_in_zmultiples_implies_zero
      rw [P.iff_le_valuation rational_in_zmultiples_implies_zero] at hn ⊢
      by_contra hlt
      push Not at hlt
      have heq : P.to_fin_conversion f = n := by push_cast at hlt; omega
      rcases Nat.eq_zero_or_pos n with rfl | hpos
      · have frame_derivative_formula : P.val f = 0 := by simpa using h 0 (by omega)
        have := P.val_residue_exists hC.val_residue_approx      hf
        rw [frame_derivative_formula, map_zero, sub_zero, P.iff_le_valuation rational_in_zmultiples_implies_zero] at this
        omega
      · obtain ⟨kernel_nonzero, add_order_eq_n⟩ := h_flatness f (by omega)
        have h_degree_bound_13 := ih (δ f) (h2 norm_nonneg_z f hf) (fun j hj => by
          rw [← Function.iterate_succ_apply]; exact h (j + 1) (by omega))
        have := (P.iff_le_valuation kernel_nonzero).1 h_degree_bound_13
        omega

end bounded_height_framework.reduced_basis_valuation.integral_closure_condition_integral_closure_valuation_correspondence
