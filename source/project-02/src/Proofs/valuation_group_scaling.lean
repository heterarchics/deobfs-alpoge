import Proofs.bounded_submodule_norm
import Proofs.quadratic_form_valuation

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.integral_element_structure

open Module reduced_basis_valuation IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

namespace valuation_group_scaling_bounds

variable {K W W' : Type} [Field K] [AddCommGroup W] [Module K W] [AddCommGroup W'] [Module K W']

theorem orbit_equiv_scalar_multiple {V : ValuationSubring K} {G : Set W} {c : K} (hc : c ≠ 0) {s : V.ValueGroup}
    (hs : V.valuation c = s) (y : W) : y ∈ mem_3 V s G ↔ c⁻¹ • y ∈ mem_3 V 1 G := by
  have h0 : V.valuation c ≠ 0 := by simpa using hc
  constructor
  · intro h
    exact submodule_smul_mem_iff c⁻¹ (by rw [map_inv₀, hs, ← hs, inv_mul_cancel₀ h0]) h
  · intro h
    have := submodule_smul_mem_iff (γ' := s) c (by rw [mul_one, hs]) h
    rwa [smul_smul, mul_inv_cancel₀ hc, one_smul] at this

theorem valuation_inverse_mul_bound {V : ValuationSubring K} {c : K} (hc : c ≠ 0) {s m : V.ValueGroup}
    (hs : V.valuation c = s) (a : K) : V.valuation (c⁻¹ * a) ≤ m ↔ V.valuation a ≤ m * s := by
  have h0 : V.valuation c ≠ 0 := by simpa using hc
  rw [map_mul, map_inv₀, hs]
  subst hs
  constructor
  · intro h
    calc V.valuation a = V.valuation c * ((V.valuation c)⁻¹ * V.valuation a) := by
          rw [mul_inv_cancel_left₀ h0]
      _ ≤ V.valuation c * m := mul_le_mul_right h _
      _ = m * V.valuation c := mul_comm _ _
  · intro h
    calc (V.valuation c)⁻¹ * V.valuation a ≤ (V.valuation c)⁻¹ * (m * V.valuation c) :=
          mul_le_mul_right h _
      _ = m := by rw [mul_comm m, inv_mul_cancel_left₀ h0]

end valuation_group_scaling_bounds

theorem valuation_group_scaling_bounds : submodule_to_quadratic_form_transfer_implication := by
  intro hSub L Ω K _ _ _ _ _ t x ht hx W W' _ _ _ _ _ G A' π
  have := hx.closed
  obtain ⟨G₀, S, sub_existence, hG₀⟩ := hSub L Ω K t x ht hx W G A'
  have hA' : ∀ V γ y, y ∈ mem_3 V γ (G₀ : Set W) → y ∈ A' := fun V γ y h => ((hG₀ V γ y).mp h).1
  refine ⟨G₀.image π, norm_of_finset K S, fun hG => ?_, fun A w hw M hk hA => ?_⟩
  · rw [Finset.coe_image, Submodule.span_image]
    congr 1
    apply le_antisymm
    · rw [Submodule.span_le]
      intro g hg
      exact hA' ⊤ 1 g (unit_valuation_membership hg)
    · intro y hy
      have h_y_property_3 : y ∈ Submodule.span K (G : Set W) := hG ▸ Submodule.mem_top
      obtain ⟨f, hf⟩ := (Submodule.mem_span_finset).mp h_y_property_3
      have h1 : y ∈ mem_3 (⊤ : ValuationSubring K) 1 (G : Set W) :=
        mem_R_iff_zero.mpr ⟨f, fun g _ => (⊤ : ValuationSubring K).valuation_le_one ⟨f g, trivial⟩,
          hf.2.symm⟩
      have h2 : y ∈ mem_3 (⊤ : ValuationSubring K) ((weight_function_sieve_bilinear_intersection_axioms (norm_of_finset K S) ⊤)⁻¹ * weight_function_sieve_bilinear_intersection_axioms (norm_of_finset K S) ⊤)
          (G : Set W) := by
        rwa [inv_mul_cancel₀ (divisor_valuation_ne_zero _ _)]
      exact basis_image_in_span ((hG₀ ⊤ _ y).mpr ⟨hy, h2⟩)
  · unfold matrix_reduction_step
    have h_w_ne_zero : w ∉ A ↔ π w ∉ A.map π := by
      refine not_congr ⟨fun h => ⟨w, h, rfl⟩, fun ⟨z, hz, e⟩ => ?_⟩
      have hd : w - z ∈ A' ⊓ LinearMap.ker π :=
        ⟨sub_mem hw (hA hz), by simp [LinearMap.mem_ker, e]⟩
      simpa using add_mem (hk hd) hz
    have key : ∀ V (a : K) (c : K), c ≠ 0 → V.valuation c = weight_function_sieve_bilinear_intersection_axioms (norm_of_finset K S) V →
        ((∃ z ∈ A.map π, a • π w + z ∈ mem_3 V 1 ((G₀.image π : Finset W') : Set W')) ↔
          ∃ z ∈ A, (c⁻¹ * a) • w + z ∈ mem_3 V 1 (G : Set W)) := by
      intro V a c hc h_s_c_ne_zero
      rw [Finset.coe_image]
      constructor
      · rintro ⟨_, ⟨z, hz, rfl⟩, h⟩
        obtain ⟨y, hy, e⟩ := valuation_module_map_surjective π h
        have hd : y - (a • w + z) ∈ A' ⊓ LinearMap.ker π :=
          ⟨sub_mem (hA' V 1 y hy) (add_mem (A'.smul_mem a hw) (hA hz)), by
            simp [LinearMap.mem_ker, e]⟩
        have hy' := ((hG₀ V 1 y).mp hy).2
        rw [one_mul, bounded_height_framework.scheme_height_bounds.integral_element_structure.valuation_group_scaling_bounds.orbit_equiv_scalar_multiple hc h_s_c_ne_zero] at hy'
        refine ⟨c⁻¹ • (z + (y - (a • w + z))), A.smul_mem _ (add_mem hz (hk hd)), ?_⟩
        convert hy' using 1
        simp only [smul_add, smul_sub, mul_smul]
        abel
      · rintro ⟨z, hz, h⟩
        refine ⟨π (c • z), ⟨c • z, A.smul_mem c hz, rfl⟩, ?_⟩
        have hy : a • w + c • z ∈ mem_3 V 1 (G₀ : Set W) := by
          refine (hG₀ V 1 _).mpr ⟨add_mem (A'.smul_mem a hw) (hA (A.smul_mem c hz)), ?_⟩
          rw [one_mul, bounded_height_framework.scheme_height_bounds.integral_element_structure.valuation_group_scaling_bounds.orbit_equiv_scalar_multiple hc h_s_c_ne_zero]
          convert h using 1
          simp only [smul_add, smul_smul, inv_mul_cancel₀ hc, one_smul]
        have := mem_sub_map π hy
        rw [map_add, map_smul] at this
        exact this
    constructor
    · rintro ⟨pair_fst, hst⟩
      refine ⟨h_w_ne_zero.mp pair_fst, fun V hV a => ?_⟩
      obtain ⟨c, hc, h_s_c_ne_zero⟩ := divisor_valuation_exists_nonzero (norm_of_finset K S) V
      rw [key V a c hc h_s_c_ne_zero, hst V hV, S_bound_add_le_shift, bounded_height_framework.scheme_height_bounds.integral_element_structure.valuation_group_scaling_bounds.valuation_inverse_mul_bound hc h_s_c_ne_zero]
    · rintro ⟨pair_fst, hst⟩
      refine ⟨h_w_ne_zero.mpr pair_fst, fun V hV a => ?_⟩
      obtain ⟨c, hc, h_s_c_ne_zero⟩ := divisor_valuation_exists_nonzero (norm_of_finset K S) V
      have := hst V hV (c * a)
      rw [key V _ c hc h_s_c_ne_zero, inv_mul_cancel_left₀ hc, S_bound_add_le_shift,
        ← bounded_height_framework.scheme_height_bounds.integral_element_structure.valuation_group_scaling_bounds.valuation_inverse_mul_bound hc h_s_c_ne_zero (c * a), inv_mul_cancel_left₀ hc] at this
      exact this

end bounded_height_framework.scheme_height_bounds.integral_element_structure
