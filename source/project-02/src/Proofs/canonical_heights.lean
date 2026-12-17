import Proofs.principal_divisor_class

namespace bounded_height_framework.reduced_basis_valuation

open scoped Classical

variable {k F : Type} [Field k] [Field F] [Algebra k F] [alg_closed_char_zero_with_transcendental_ext k F]

private theorem truncated_valuation_support (morphism_evaluation_at_points : valuation_finite_support) {x : F} (hx : x ≠ 0) :
    (neg_val_definition k x).degree_2 = (property_closed_under_division k x).derivation_negativity_degree := by
  have hfin : (Function.support fun P : valuation_subring_data_reduced_basis_valuation k F => max 0 (-(P.to_fin_conversion x))).Finite := by
    refine (morphism_evaluation_at_points k F x hx).subset fun P hP => ?_
    intro h0
    apply hP
    simp only [h0, neg_zero, max_self]
  have happ : ∀ P : valuation_subring_data_reduced_basis_valuation k F, neg_val_definition k x P = max 0 (-(P.to_fin_conversion x)) := fun P =>
    divisor_data.finite_support_sum_eval _ hfin P
  have hsub : (neg_val_definition k x).support ⊆ (property_closed_under_division k x).support := by
    intro P hP
    rw [Finsupp.mem_support_iff] at hP ⊢
    rw [valuation_agrees_with morphism_evaluation_at_points hx]
    intro h0
    apply hP
    rw [happ, h0, neg_zero, max_self]
  unfold divisor_data.degree_2 divisor_data.derivation_negativity_degree
  rw [Finsupp.sum_of_support_subset _ hsub _ (fun _ _ => rfl), Finsupp.sum]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [happ, valuation_agrees_with morphism_evaluation_at_points hx]

private theorem finrank_subtraction_bound (hM : valuation_multiplicative_reduced_basis_valuation) (morphism_evaluation_at_points : valuation_finite_support) (hF : valuation_ring_finite_dimensional)
    (hI : valuation_ring_membership_char) (A : divisor_data k F) {z : F} (hz : z ≠ 0) :
    Module.finrank k (bounded_element_submodule k (A - property_closed_under_division k z)) ≤ Module.finrank k (bounded_element_submodule k A) := by
  have := hF k F A
  have is_unit_preserved_under_ring_map : ∀ f ∈ bounded_element_submodule k (A - property_closed_under_division k z), LinearMap.mulLeft k z⁻¹ f ∈ bounded_element_submodule k A := by
    intro f hf
    rw [hI k F] at hf ⊢
    intro P
    have hf' := hf P
    rw [Finsupp.sub_apply, valuation_agrees_with morphism_evaluation_at_points hz] at hf'
    have hzi : P.upper_tail_sup (-(P.to_fin_conversion z)) z⁻¹ :=
      (P.iff_le_valuation (inv_ne_zero hz)).mpr (le_of_eq (P.valuation_inv_negates hM hz).symm)
    have h := P.field_valuation_mul hM hzi hf'
    rw [show -P.to_fin_conversion z + -(A P - P.to_fin_conversion z) = -(A P) by ring] at h
    exact h
  refine LinearMap.finrank_le_finrank_of_injective
    (f := (LinearMap.mulLeft k z⁻¹).restrict is_unit_preserved_under_ring_map) ?_
  intro f g hfg
  apply Subtype.ext
  have h := congrArg Subtype.val hfg
  simp only [LinearMap.coe_restrict_apply, LinearMap.mulLeft_apply] at h
  exact mul_left_cancel₀ (inv_ne_zero hz) h

theorem main_result_204 : prop_implication_chain_2 := by
  intro hPL h_product_bound_6 h_d_mul_d_inv hF hS hI morphism_evaluation_at_points hM _ _ _ _ k F _ _ _ _
  obtain ⟨x, hxt, -⟩ := alg_closed_char_zero_with_transcendental_ext.finite_type_integral_finitely_generated (k := k) (F := F)
  have hnc : ∀ c : k, x ≠ algebraMap k F c := by
    rintro c rfl
    exact hxt (isAlgebraic_algebraMap c)
  have hx0 : x ≠ 0 := by simpa using hnc 0
  obtain ⟨c, hc⟩ := hPL k F x hnc
  obtain ⟨hfd, hpd⟩ := h_product_bound_6 k F x hnc
  set n := Module.finrank (IntermediateField.adjoin k {x}) F with hn
  have hnpos : 0 < n := Module.finrank_pos
  have pairing_eq_n : (neg_val_definition k x).degree_2 = n := by rw [truncated_valuation_support morphism_evaluation_at_points hx0, hpd]
  refine ⟨c + 1, fun E => ?_⟩
  set B := neg_val_definition k x
  set A := E ⊔ 0
  have subalgebra_le_e : E ≤ A := le_sup_left
  have h_poly_coeff_nonneg : 0 ≤ A := le_sup_right
  set r : ℕ := (c + A.degree_2 + 1).toNat
  have hr : c + A.degree_2 + 1 ≤ (r : ℤ) * n := by
    have h1 : c + A.degree_2 + 1 ≤ (r : ℤ) := Int.self_le_toNat _
    have h2 : (r : ℤ) ≤ (r : ℤ) * n := by
      have : (1 : ℤ) ≤ n := by exact_mod_cast hnpos
      nlinarith [Int.natCast_nonneg r]
    linarith
  have h_ih_result_3 : ((r : ℤ) • B).degree_2 = (r : ℤ) * n := by rw [divisor_data.divisor_smul_coeff, pairing_eq_n]
  have hsub : (r : ℤ) • B - A ≤ (r : ℤ) • B := sub_le_self _ h_poly_coeff_nonneg
  have h2 := hS k F _ _ hsub
  rw [sub_sub_cancel] at h2
  have hpos : 0 < Module.finrank k (bounded_element_submodule k ((r : ℤ) • B - A)) := by
    have := hc r
    have : (0 : ℤ) < Module.finrank k (bounded_element_submodule k ((r : ℤ) • B - A)) := by linarith
    exact_mod_cast this
  obtain ⟨z, z_not_in_lattice, norm_nonneg_z⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := bounded_element_submodule k ((r : ℤ) • B - A))
    (by intro h; rw [h, finrank_bot] at hpos; exact lt_irrefl 0 hpos)
  have hle : A - property_closed_under_division k z ≤ (r : ℤ) • B := by
    intro P
    rw [hI k F] at z_not_in_lattice
    have h := (P.iff_le_valuation norm_nonneg_z).mp (z_not_in_lattice P)
    rw [Finsupp.sub_apply, valuation_agrees_with morphism_evaluation_at_points norm_nonneg_z]
    rw [Finsupp.sub_apply] at h
    linarith
  have h3 := hS k F _ _ hle
  have h1 := hS k F _ _ subalgebra_le_e
  have h4 := finrank_subtraction_bound hM morphism_evaluation_at_points hF hI A norm_nonneg_z
  rw [divisor_data.degree_sub, divisor_data.degree_sub, h_d_mul_d_inv k F z norm_nonneg_z, h_ih_result_3] at h3
  rw [divisor_data.degree_sub] at h1
  have := hc r
  have h_a4_ne_zero : (Module.finrank k (bounded_element_submodule k (A - property_closed_under_division k z)) : ℤ) ≤ Module.finrank k (bounded_element_submodule k A) := by
    exact_mod_cast h4
  linarith

end bounded_height_framework.reduced_basis_valuation
