import Proofs.valuation_approximation_hierarchy
import Proofs.derivation_valuation_bounds_3

noncomputable section
namespace bounded_height_framework.filter_structure_shift_lift_convexity.valuation_approximation_hierarchy
open valuation_derivation_degree.V Module Polynomial Height
open smooth_proper_integral_curve smooth_proper_integral_curve.derivation_interpolation_data smooth_proper_integral_curve.extended_curve_data ultraproduct_valuation_hierarchy

namespace height_monotonicity_and_roots

theorem mono {K L : Type} [Field K] [Field L] [Algebra K L] {g m N : ℕ} {x : place_type_measure_minkowski_constructions K L} {y : Fin m → place_type_measure_minkowski_constructions K L} {τ : L}
    {T : Finset (local_data_structure_discriminant_height_main K L)} {h h' : ℝ} (H : height_bound_with_places g x y τ T N h) (le : h ≤ h') : height_bound_with_places g x y τ T N h' := by
  obtain ⟨s, hs⟩ := H
  refine ⟨s, fun E _ _ σ hσ => ?_⟩
  obtain ⟨μ, μ', h₁, h₂, h₃⟩ := hs E σ hσ
  exact ⟨μ, μ', h₁, h₂, h₃.trans (mul_le_mul_of_nonneg_left le (Nat.cast_nonneg _))⟩

theorem aeval_root_via_embedding {F E K : Type} [Field F] [Field E] [Field K] [Algebra F E] [Algebra F K] (ψ : E →ₐ[F] K) {f : F[X]}
    {n : ℕ} {α : Fin n → E} (h : f.map (algebraMap F E) = ∏ i, (Polynomial.X - C (α i))) (a : K) :
    aeval a f = 0 ↔ ∃ i, a = ψ (α i) := by
  have e : aeval a f = eval₂ (ψ : E →+* K) a (f.map (algebraMap F E)) := by
    rw [eval₂_map, ψ.comp_algebraMap, aeval_def]
  rw [e, h, eval₂_finsetProd, Finset.prod_eq_zero_iff]
  simp [sub_eq_zero]

end height_monotonicity_and_roots
open height_monotonicity_and_roots

theorem prop_level_13_implies_weighted_family_ultraproduct_valuation_hierarchy (h : level12_prop_structure) : valuation_approximation_hierarchy.weighted_family := by
  intro g m hyp Φ₀ ν ν' s r k composition_is_well_behaved pos algebra_presentation_from_quadratic
  let Φ : presentation_data_field_extension_valuation := ⟨Φ₀, ν, ν', s, r, k, composition_is_well_behaved, pos, algebra_presentation_from_quadratic⟩
  obtain ⟨N, hN⟩ := h.bounded_height_struct Φ g m hyp
  obtain ⟨c₁, hc₁⟩ := h.good_family_preservation_2 N N.pos
  obtain ⟨c₂, hc₂⟩ := h.height_structure N N.pos
  refine ⟨2 * Real.log N + max c₁ c₂, fun F _ _ P w hg hw => ?_⟩
  let K := AlgebraicClosure F
  have : Algebra.IsAlgebraic ℚ K := Algebra.IsAlgebraic.trans ℚ F K
  obtain ⟨L, _, _, _, ι, x, y, d, S, E, _, _, σ, a, b, linear_combination_nonnegativity, top, low, size, valuation_subalgebra_aeval, bool_flag_fin4, e⟩ := h.graded_ring_data Φ m F K P w hw
  obtain ⟨T, good, hT⟩ := hN K L d S x y (linear_combination_nonnegativity.genus_2.trans hg) top linear_combination_nonnegativity.union_translated_tiles low
  have dual_product_coeff : ∀ τ, x.to_fin_conversion τ = 1 → ∀ c ≤ max c₁ c₂,
      height_bound_with_places g x y τ T N (w + (2 * Real.log N + max c₁ c₂) - c) := fun τ hτ c hc => by
    obtain ⟨l, relative_measure_of_cell_submodule, hl⟩ := h.valuation_ratio_factor K L Φ d S x τ _ _ hτ (size τ hτ) valuation_subalgebra_aeval bool_flag_fin4
    let : Algebra E K := σ.toAlgebra
    have : Algebra.IsAlgebraic E K := .tower_top (K := ℚ) E
    refine mono (h.log_height_bound_5 K L E g m _ _ Φ.k N x y τ T a b l pos (ultraproduct_valuation_hierarchy.height_monotonicity_and_roots.map_ne_x valuation_subalgebra_aeval.1) (ultraproduct_valuation_hierarchy.height_monotonicity_and_roots.map_ne_x bool_flag_fin4.1) relative_measure_of_cell_submodule
      fun β hβ => ?_) (by rw [← e]; linarith)
    obtain ⟨Δ, hΔ, wi, implies_sieve_eventually⟩ := hT β hβ
    exact ⟨Δ, hΔ, wi, hl _ _ (good Δ hΔ).1.ord implies_sieve_eventually⟩
  refine ⟨fun E' _ _ _ u f n α hu hf => ?_, fun j I g_at_base hj hI => ?_⟩
  · obtain ⟨z, mem, ord, inj, root⟩ := h.arith_def_transfer K L F P ι m x y u f linear_combination_nonnegativity hu
    obtain rfl : g = 0 := hg.symm.trans z
    have : Algebra.IsAlgebraic F E' := Algebra.IsAlgebraic.tower_top (K := ℚ) F
    let ψ : E' →ₐ[F] K := IsAlgClosed.lift
    let : Algebra E' K := ψ.toRingHom.toAlgebra
    have : Algebra.IsAlgebraic E' K := .tower_top (K := ℚ) E'
    have o : x.to_fin_conversion (ι u)⁻¹ = 1 := by rw [← zpow_neg_one, x.valuation_int_pow_scales, ord]; rfl
    have two : ∃ i i', α i ≠ α i' := by
      obtain ⟨i, hi⟩ := (aeval_root_via_embedding ψ hf _).1 ((root _).2 ⟨⟨0, by omega⟩, rfl⟩)
      obtain ⟨i', hi'⟩ := (aeval_root_via_embedding ψ hf _).1 ((root _).2 ⟨⟨1, by omega⟩, rfl⟩)
      exact ⟨i, i', fun c => zero_ne_one (congrArg Fin.val (inj (hi.trans (c ▸ hi'.symm))))⟩
    have := hc₁ K L E' m n x y (ι u) T _ α mem ord linear_combination_nonnegativity.union_translated_tiles two
      (fun i => (root _).1 ((aeval_root_via_embedding ψ hf _).2 ⟨i, rfl⟩))
      (fun Δ hΔ => (good Δ hΔ).1) (dual_product_coeff _ o c₁ (le_max_left _ _))
    rwa [sub_add_cancel] at this
  · obtain ⟨ψ, τ, ring, deg, kernel_intersection_below_degree⟩ := h.pair_factorization_prop K L F P ι m x y j I linear_combination_nonnegativity hj hI
    subst hg
    have := hc₂ K L F _ I ψ _ m x y τ T _ g_at_base deg ring linear_combination_nonnegativity.union_translated_tiles kernel_intersection_below_degree good (dual_product_coeff τ ring.param c₂ (le_max_right _ _))
    rwa [sub_add_cancel] at this

end bounded_height_framework.filter_structure_shift_lift_convexity.valuation_approximation_hierarchy
