import Proofs.valuation_norm_properties
import Proofs.norm_decomposition_properties

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.integral_element_structure

open Module reduced_basis_valuation IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

theorem linear_form_separating_point_from_submodule {K W : Type} [Field K] [AddCommGroup W] [Module K W] {A : Submodule K W}
    {w : W} (hw : w ∉ A) : ∃ la : W →ₗ[K] K, (∀ z ∈ A, la z = 0) ∧ la w = 1 := by
  have h0 : A.mkQ w ≠ 0 := by
    rw [Submodule.mkQ_apply, Ne, Submodule.Quotient.mk_eq_zero]
    exact hw
  obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual K (W ⧸ A), φ (A.mkQ w) ≠ 0 := by
    by_contra h
    exact h0 ((Module.forall_dual_apply_eq_zero_iff K _).mp fun φ =>
      not_not.mp fun kernel_nonzero => h ⟨φ, kernel_nonzero⟩)
  refine ⟨(φ (A.mkQ w))⁻¹ • (φ ∘ₗ A.mkQ), fun z hz => ?_, ?_⟩
  · simp [(Submodule.Quotient.mk_eq_zero A).mpr hz]
  · rw [LinearMap.smul_apply, LinearMap.comp_apply, smul_eq_mul, inv_mul_cancel₀ hφ]

theorem valuation_group_multiplication {K : Type} [Field K] {V : ValuationSubring K} {x y : V.ValueGroup} {c : K}
    (hc : c ≠ 0) (hx : ∃ u : K, V.valuation u = x) (hy : ∃ u : K, V.valuation u = y)
    (h : ∀ a : K, V.valuation a ≤ x ↔ V.valuation a * V.valuation c ≤ y) :
    y = V.valuation c * x := by
  obtain ⟨u, rfl⟩ := hx
  obtain ⟨u', rfl⟩ := hy
  have frame_derivative_formula : V.valuation c ≠ 0 := (Valuation.ne_zero_iff _).mpr hc
  have e : V.valuation (u' / c) * V.valuation c = V.valuation u' := by
    rw [map_div₀, div_mul_cancel₀ _ frame_derivative_formula]
  refine le_antisymm ?_ ?_
  · have := (h (u' / c)).mpr e.le
    calc V.valuation u' = V.valuation (u' / c) * V.valuation c := e.symm
      _ ≤ V.valuation u * V.valuation c := mul_le_mul' this le_rfl
      _ = V.valuation c * V.valuation u := mul_comm _ _
  · rw [mul_comm]
    exact (h u).mp le_rfl

theorem span_element_in_valuation_closure {K W : Type} [Field K] [AddCommGroup W] [Module K W] {G : Set W} {u : W}
    (hu : u ∈ Submodule.span K G) : u ∈ mem_3 (⊤ : ValuationSubring K) 1 G := by
  induction hu using Submodule.span_induction with
  | mem g hg => exact unit_valuation_membership hg
  | zero => exact zero_mem _
  | add _ _ _ _ h h' => exact add_mem h h'
  | smul a _ _ h =>
    have ha : (⊤ : ValuationSubring K).valuation a ≤ 1 :=
      (ValuationSubring.valuation_le_one_iff _ a).mpr (ValuationSubring.mem_top a)
    exact submodule_smul_mem_iff a (by rw [mul_one]; exact ha) h

theorem sub_implies_prop_a_holds : sub_implies_unique_extension := by
  intro hSub L Ω K _ _ _ _ _ t x hL hx W _ _ _ G A w
  have := hx.closed
  refine ⟨fun hG hw => ?_, fun M w' M' h h' e => ?_⟩
  · obtain ⟨la, h_linear_form, analyticity_hyp⟩ := linear_form_separating_point_from_submodule hw
    obtain ⟨G', S, hS, hG'⟩ := hSub L Ω K t x hL hx W G (A ⊔ K ∙ w)
    have h_w_ne_zero : w ∈ A ⊔ K ∙ w := Submodule.mem_sup_right (Submodule.mem_span_singleton_self w)
    have key : ∀ (V : ValuationSubring K) u, u ∈ mem_3 V (weight_function_sieve_bilinear_intersection_axioms (norm_of_finset K S) V)⁻¹ (G' : Set W) ↔
        u ∈ A ⊔ K ∙ w ∧ u ∈ mem_3 V 1 (G : Set W) := fun V u => by
      rw [hG', inv_mul_cancel₀ (divisor_valuation_ne_zero _ _)]
    have hT : finset_nontrivial (G'.image la) := by
      have h1 := (key ⊤ w).mpr ⟨h_w_ne_zero, span_element_in_valuation_closure (hG ▸ Submodule.mem_top)⟩
      by_contra hn
      have hz : ∀ g ∈ G', la g = 0 := fun g hg => by
        by_contra h0
        exact hn ⟨la g, Finset.mem_image_of_mem _ hg, h0⟩
      have : la w = 0 :=
        (Submodule.span_le (p := LinearMap.ker la)).mpr (fun g hg => hz g hg) (basis_image_in_span h1)
      rw [analyticity_hyp] at this
      exact one_ne_zero this
    refine ⟨norm_of_finset K (G'.image la) - norm_of_finset K S, hw, fun V hV a => ?_⟩
    rw [valuation_sub_div]
    constructor
    · rintro ⟨z, hz, hm⟩
      have hu : a • w + z ∈ A ⊔ K ∙ w :=
        add_mem (Submodule.smul_mem _ a h_w_ne_zero) (Submodule.mem_sup_left hz)
      have h1 := mem_sub_map la ((key V _).mpr ⟨hu, hm⟩)
      have h2 := valuation_coefficient_bound_valuation_module_main_theorems (γ' := weight_function_sieve_bilinear_intersection_axioms (norm_of_finset K (G'.image la)) V) (fun y hy => by
        obtain ⟨g, hg, rfl⟩ := hy
        simpa using valuation_of_element_le_integral_closure (K := K) hT V (Finset.mem_image_of_mem la hg)) h1
      rw [map_add, map_smul, analyticity_hyp, h_linear_form z hz, smul_eq_mul, mul_one, add_zero] at h2
      rw [div_eq_mul_inv, mul_comm]
      exact h2
    · intro ha
      obtain ⟨g_at_base, hg0, e0⟩ := valuation_of_integral_closure_attained (K := K) hT V
      obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hg0
      change V.valuation (la g) = _ at e0
      have hX : weight_function_sieve_bilinear_intersection_axioms (norm_of_finset K (G'.image la)) V ≠ 0 := divisor_valuation_ne_zero _ _
      have hl : la g ≠ 0 := by
        intro h0
        rw [h0, map_zero] at e0
        exact hX e0.symm
      have frame_derivative_formula : V.valuation (a / la g) ≤ (weight_function_sieve_bilinear_intersection_axioms (norm_of_finset K S) V)⁻¹ := by
        rw [map_div₀, e0, div_eq_mul_inv]
        calc V.valuation a * (weight_function_sieve_bilinear_intersection_axioms (norm_of_finset K (G'.image la)) V)⁻¹
            ≤ weight_function_sieve_bilinear_intersection_axioms (norm_of_finset K (G'.image la)) V / weight_function_sieve_bilinear_intersection_axioms (norm_of_finset K S) V * (weight_function_sieve_bilinear_intersection_axioms (norm_of_finset K (G'.image la)) V)⁻¹ :=
              mul_le_mul' ha le_rfl
          _ = (weight_function_sieve_bilinear_intersection_axioms (norm_of_finset K S) V)⁻¹ := by
              rw [div_eq_mul_inv, mul_right_comm, mul_inv_cancel₀ hX, one_mul]
      obtain ⟨hu, hm⟩ := (key V _).mp (scaled_element_in_module_chart (Finset.mem_coe.mpr hg) frame_derivative_formula)
      obtain ⟨y, hy, z, hz, e1⟩ := Submodule.mem_sup.mp hu
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz
      have hc : c = a := by
        have := congrArg la e1
        rw [map_add, map_smul, map_smul, h_linear_form y hy, analyticity_hyp, smul_eq_mul, smul_eq_mul, mul_one,
          zero_add, div_mul_cancel₀ _ hl] at this
        exact this
      subst hc
      refine ⟨y, hy, ?_⟩
      rw [add_comm, e1]
      exact hm
  · have hw' : w' ∈ A ⊔ K ∙ w := e ▸ Submodule.mem_sup_right (Submodule.mem_span_singleton_self w')
    obtain ⟨z, hz, y, hy, rfl⟩ := Submodule.mem_sup.mp hw'
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
    have hc : c ≠ 0 := by
      rintro rfl
      exact h'.1 (by simpa using hz)
    refine ⟨c, hc, fun V hV => ?_⟩
    refine valuation_group_multiplication hc ?_ ?_ fun a => ?_
    · obtain ⟨u, -, hu⟩ := divisor_valuation_exists_nonzero M' V
      exact ⟨u, hu⟩
    · obtain ⟨u, -, hu⟩ := divisor_valuation_exists_nonzero M V
      exact ⟨u, hu⟩
    rw [← h'.2 V hV a, ← map_mul, ← h.2 V hV (a * c)]
    constructor
    · rintro ⟨z', hz', hm⟩
      refine ⟨a • z + z', add_mem (Submodule.smul_mem _ a hz) hz', ?_⟩
      convert hm using 1
      rw [smul_add, smul_smul]
      abel
    · rintro ⟨z', hz', hm⟩
      refine ⟨z' - a • z, sub_mem hz' (Submodule.smul_mem _ a hz), ?_⟩
      convert hm using 1
      rw [smul_add, smul_smul]
      abel

end bounded_height_framework.scheme_height_bounds.integral_element_structure
