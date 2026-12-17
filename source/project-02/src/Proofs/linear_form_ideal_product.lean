import Proofs.principal_divisor_class

namespace bounded_height_framework.reduced_basis_valuation

open scoped Classical

variable {k F : Type} [Field k] [Field F] [Algebra k F] [alg_closed_char_zero_with_transcendental_ext k F]

private theorem product_of_members_in_sum_ideal (hI : valuation_ring_membership_char) (hM : valuation_multiplicative_reduced_basis_valuation) {D E : divisor_data k F} {a b : F}
    (ha : a ∈ bounded_element_submodule k D) (hb : b ∈ bounded_element_submodule k E) : a * b ∈ bounded_element_submodule k (D + E) := by
  rw [hI k F] at ha hb ⊢
  intro P
  rw [Finsupp.add_apply, neg_add]
  exact P.field_valuation_mul hM (ha P) (hb P)

private noncomputable def linear_form_from_pair (B : divisor_data k F) (s t : F) : (bounded_element_submodule k B × bounded_element_submodule k B) →ₗ[k] F :=
  (LinearMap.mulLeft k s).comp ((bounded_element_submodule k B).subtype.comp (LinearMap.fst k _ _)) +
    (LinearMap.mulLeft k t).comp ((bounded_element_submodule k B).subtype.comp (LinearMap.snd k _ _))

omit [alg_closed_char_zero_with_transcendental_ext k F] in
private theorem linear_form_from_pair_eval (B : divisor_data k F) (s t : F) (p : bounded_element_submodule k B × bounded_element_submodule k B) :
    linear_form_from_pair B s t p = s * p.1 + t * p.2 := rfl

private noncomputable def linear_map_to_ideal_product (hI : valuation_ring_membership_char) (hM : valuation_multiplicative_reduced_basis_valuation) {A B : divisor_data k F} {s t : F}
    (hs : s ∈ bounded_element_submodule k A) (ht : t ∈ bounded_element_submodule k A) : bounded_element_submodule k (B - A) →ₗ[k] bounded_element_submodule k B × bounded_element_submodule k B :=
  LinearMap.prod
    (LinearMap.codRestrict (bounded_element_submodule k B) ((LinearMap.mulLeft k t).comp (bounded_element_submodule k (B - A)).subtype)
      fun w => by
        have h := product_of_members_in_sum_ideal hI hM ht w.2
        rwa [add_sub_cancel] at h)
    (LinearMap.codRestrict (bounded_element_submodule k B) (-(LinearMap.mulLeft k s).comp (bounded_element_submodule k (B - A)).subtype)
      fun w => by
        have h := product_of_members_in_sum_ideal hI hM hs w.2
        rw [add_sub_cancel] at h
        exact neg_mem h)

private theorem range_of_linear_form_is_sum_ideal (hP : frame_data_structure_transcendence_main_implications) (hL : finrank_degree_formula) (hN : negative_degree_trivial_module) (hI : valuation_ring_membership_char)
    (hF : valuation_ring_finite_dimensional) (hM : valuation_multiplicative_reduced_basis_valuation) {A B : divisor_data k F} {s t : F} (hs : s ∈ bounded_element_submodule k A)
    (ht : t ∈ bounded_element_submodule k A) (hs0 : s ≠ 0) (height_of_finite_family_nonneg : t ≠ 0)
    (hst : ∀ P : valuation_subring_data_reduced_basis_valuation k F, P.to_fin_conversion s + A P = 0 ∨ P.to_fin_conversion t + A P = 0)
    (total_coeff_degree : 2 * (genus_2 k F : ℤ) - 2 < (B - A).degree_2) :
    LinearMap.range (linear_form_from_pair B s t) = bounded_element_submodule k (A + B) := by
  have := hF k F B
  have := hF k F (B - A)
  have := hF k F (A + B)
  have hA : 0 ≤ A.degree_2 := by
    by_contra h
    have hbot := hN k F A (by omega)
    rw [hbot, Submodule.mem_bot] at hs
    exact hs0 hs
  have hBA := divisor_data.degree_sub B A
  have hAB := divisor_data.add_is_additive A B
  have d_a_param := hL k F B (by omega)
  have hl_applied := hL k F (B - A) total_coeff_degree
  have h_nat_degree_mul := hL k F (A + B) (by omega)
  have hle : LinearMap.range (linear_form_from_pair B s t) ≤ bounded_element_submodule k (A + B) := by
    rintro _ ⟨p, rfl⟩
    rw [linear_form_from_pair_eval]
    exact add_mem (product_of_members_in_sum_ideal hI hM hs p.1.2) (product_of_members_in_sum_ideal hI hM ht p.2.2)
  have existence_of_differentiable_determinant_function : LinearMap.ker (linear_form_from_pair B s t) =
      LinearMap.range (linear_map_to_ideal_product (B := B) hI hM hs ht) := by
    ext p
    constructor
    · intro hp
      rw [LinearMap.mem_ker, linear_form_from_pair_eval] at hp
      obtain ⟨w, hw, h1, h2⟩ := hP k F A B s t p.1 p.2 hs ht hs0 height_of_finite_family_nonneg hst p.1.2 p.2.2 hp
      refine ⟨⟨w, hw⟩, ?_⟩
      ext
      · exact h1.symm
      · exact h2.symm
    · rintro ⟨w, rfl⟩
      rw [LinearMap.mem_ker, linear_form_from_pair_eval]
      show s * (t * (w : F)) + t * (-(s * (w : F))) = 0
      ring
  have hinj : Function.Injective (linear_map_to_ideal_product (B := B) hI hM hs ht) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro w hw
    have h := congrArg (fun p : bounded_element_submodule k B × bounded_element_submodule k B => (p.1 : F)) hw
    change t * (w : F) = 0 at h
    exact Subtype.ext ((mul_eq_zero.mp h).resolve_left height_of_finite_family_nonneg)
  have hrn := LinearMap.finrank_range_add_finrank_ker (linear_form_from_pair B s t)
  rw [existence_of_differentiable_determinant_function, LinearMap.finrank_range_of_inj hinj, Module.finrank_prod] at hrn
  apply Submodule.eq_of_le_of_finrank_eq hle
  have h_finrank_sum : (Module.finrank k (LinearMap.range (linear_form_from_pair B s t)) : ℤ) +
      Module.finrank k (bounded_element_submodule k (B - A)) = Module.finrank k (bounded_element_submodule k B) + Module.finrank k (bounded_element_submodule k B) := by
    exact_mod_cast hrn
  have h : (Module.finrank k (LinearMap.range (linear_form_from_pair B s t)) : ℤ) =
      Module.finrank k (bounded_element_submodule k (A + B)) := by omega
  exact_mod_cast h

theorem prop_b_trivial : prop_b_implication_chain_reduced_basis_valuation := by
  intro hP _ hL hN hI hF hM _ k F _ _ _ _ A B s t hs ht hs0 height_of_finite_family_nonneg hst total_coeff_degree f hf
  rw [← range_of_linear_form_is_sum_ideal hP hL hN hI hF hM hs ht hs0 height_of_finite_family_nonneg hst total_coeff_degree] at hf
  obtain ⟨p, rfl⟩ := hf
  exact ⟨p.1, p.1.2, p.2, p.2.2, rfl⟩

end bounded_height_framework.reduced_basis_valuation
