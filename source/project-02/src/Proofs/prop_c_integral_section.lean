import Proofs.scaled_span_lattice
import Proofs.valuation_conjugation_fixed_field

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.extended_scheme_cofinal_bounds.field_setup

open Module reduced_basis_valuation IntermediateField main_theorems_and_valuation_conditions
open scoped NNReal Classical Matrix

open conjugation_fixed_field_valuation in
theorem prop_c_holds_integral_section_main : prop_b_degree_injection_implies_base_case_condition := by
  intro o L Ω F _ _ _ _ _ _ t hB hg ρ r E η ξ hE b S M P w io hP hA f lam n N G k ω la c d d' hF hG hL hN hS hl h
  have pre := hP.model.pre
  obtain ⟨d₀, hd₀, ad_invariant_bot, -⟩ := h.sum_map_inl_x
  have relative_measure_of_cell_submodule : ∀ j, la j ≠ 0 := fun j h0 => by simpa [h0] using hl.size j
  have single_element : ∀ V : ValuationSubring F, (∀ a, algebraMap Ω F a ∈ V) → ∃ β, solution_point_data M P β V ∧ V.valuation (par_or_unit M P β) = 1 ∧
      value_group_s d V = V.valuation (G β) ∧ (V = ⊤ ∨ ∃ y : valuation_subring_data_reduced_basis_valuation Ω F, y.R = V ∧ M.sp y = β) := fun V hV => by
    obtain ⟨β, hO, hc⟩ := list_common_prefix_split (X := E.X) o.k o.valuation_extension_property_via_adjoin hB pre V hV
    refine ⟨β, ⟨hO, ?_⟩, valuation_of_constructed_element_is_one hP hV hO, (ad_invariant_bot V).trans (hd₀.size β V hO), hc⟩
    rw [← V.valuation_le_one_iff, map_div₀, valuation_of_constructed_element_is_one hP hV hO, div_one, V.valuation_le_one_iff]
    exact valuation_membership_preserved hP hO _ (.inr rfl)
  have fill : ∀ V : ValuationSubring F, (∀ a, algebraMap Ω F a ∈ V) → ∀ i ∈ d, ∀ e : Fin ρ → Ω,
      i.s • up F e ∈ energy_vector (g_image_finset d) V ⊓ energy_vector (g_image_finset d') V := fun V hV i hi e => by
    obtain ⟨β, hβ, hx, hs, -⟩ := single_element V hV
    have a0 : G β * par_or_unit M P β ^ k β ≠ 0 := mul_ne_zero (hG.eval_term.ne β) (pow_ne_zero _ fun h0 => by simp [h0] at hx)
    have a1 : i.s / (G β * par_or_unit M P β ^ k β) ∈ V := by
      rw [← valuation_le_iff_div_mem_extended_scheme_cofinal_bounds V a0, map_mul, map_pow, hx, one_pow, mul_one, ← hs]
      exact Finset.le_sup (f := fun i => V.valuation i.s) hi
    convert h.fill β V hβ (Submodule.sum_mem _ (t := Finset.univ) fun j _ =>
      valuation_ring_smul_mem (hV (e j / la j)) (scaled_span_contains_rescaled a0 a1 ⟨j, rfl⟩)) using 1
    ext j
    · have := (map_ne_zero (algebraMap Ω F)).2 (relative_measure_of_cell_submodule j)
      simp [up, Prod.fst_sum, Finset.sum_apply, Pi.single_apply, apply_ite (algebraMap Ω F)]
      field_simp
    · simp [up, Prod.snd_sum]
  refine ⟨⟨⟨?_, ?_⟩, fun V hV => ?_⟩, fun V hV i hi e => (fill V hV i hi e).1, fun V hV i hi e => (fill V hV i hi e).2⟩
  · obtain ⟨i, hi, -⟩ := Finset.mem_image.1 (Finset.mem_coe.1 (h.analytic_factorization_through_s.2.ge (Set.mem_insert _ _)))
    exact ⟨i, hi, h.analytic_factorization_through_s.1 i hi ▸ one_ne_zero⟩
  · rw [eq_top_iff, h.analytic_factorization_through_s.2, ← (Pi.basisFun Ω (Fin ρ)).span_eq, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    refine (Submodule.smul_mem_iff _ (relative_measure_of_cell_submodule j)).1 (Submodule.subset_span (.inr ⟨j, ?_⟩))
    simp [← Pi.single_smul]
  obtain ⟨β, hβ, hx, hs, hc⟩ := single_element V hV
  have h_s_c_ne_zero := o.scalar_compat L Ω F t hB hg E.X E.l E.k hE.can b S M P hP β V hβ.1
  rw [max_eq_left ((V.valuation_le_one_iff _).2 (hV t)), one_pow] at h_s_c_ne_zero
  have hl : E.l.sup V.valuation = (V.valuation (M.gen E.X β))⁻¹ ^ 3 := by
    rw [inv_pow]
    exact eq_inv_of_mul_eq_one_left h_s_c_ne_zero
  have h_group := valuation_gen_power_identity o.k o.valuation_extension_property_via_adjoin hB pre hG.eval_term hG.neg_low_s hc
  have hsg := h.top β V hβ
  rw [map_pow, map_inv₀] at h_group
  rw [map_div₀, map_mul, map_pow, hx, one_pow, mul_one, div_eq_mul_inv] at hsg
  refine ⟨by rw [hs, h_group, hl, ← pow_mul, ← pow_mul, Nat.mul_comm],
    by rw [hsg, h_group, hl, ← pow_succ, ← pow_mul, ← pow_mul, Nat.mul_comm], fun i hi j => ?_⟩
  have c1 : ∀ a, V.valuation (algebraMap Ω F a) ≤ 1 := fun a => (V.valuation_le_one_iff _).2 (hV a)
  have a1 := sup_column_spans_le (LinearMap.proj j ∘ₗ LinearMap.fst F (Fin ρ → F) F) (V.valuation (G β)) (by
    rintro _ ⟨_, rfl | ⟨j, rfl⟩, rfl⟩ <;> simpa [up, hx] using mul_le_of_le_one_right' (c1 _))
    (h.sec β V hβ _ (Finset.mem_image_of_mem _ hi))
  have a2 := (V.valuation_le_one_iff _).2 (scaled_lam_minus_target_in_V o.k o.valuation_extension_property_via_adjoin hB hP hF hc β (.inl rfl) j)
  rw [map_mul, map_div₀, hx, one_div] at a2
  rw [hs, ← sub_add_sub_cancel _ (i.g.2 * lam β j), ← mul_sub]
  refine V.valuation.map_add_le a1 ?_
  rw [map_mul]
  exact (mul_le_mul_left ((Finset.le_sup (f := fun i : ExtData Ω F ρ => V.valuation i.g.2) hi).trans_eq hsg) _).trans
    ((mul_assoc _ _ _).trans_le (mul_le_of_le_one_right' a2))

end bounded_height_framework.scheme_height_bounds.extended_scheme_cofinal_bounds.field_setup
