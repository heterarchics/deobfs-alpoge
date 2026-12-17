import Proofs.valuation_approximation_hierarchy
import Proofs.ring_hom_lifting

namespace bounded_height_framework.filter_structure_shift_lift_convexity.valuation_approximation_hierarchy
open valuation_derivation_degree.V NumberField Module smooth_proper_integral_curve smooth_proper_integral_curve.derivation_interpolation_data.log_height_main_result ring_hom_lifting_2 WithZero height_bound_conjectures_2
namespace evaluation_scalar_product_formulas

section
variable {K L : Type} [Field K] [IsAlgClosed K] [Field L] [Algebra K L] [transcendence_cone_data K L] {x : place_type_measure_minkowski_constructions K L} {τ u : L} {ρ : K}

omit [IsAlgClosed K] [transcendence_cone_data K L] in
theorem evaluation_scalar_inv (hρ : ρ ≠ 0) (ou : x.to_fin_conversion u = 1) : x.to_fin_conversion (ρ⁻¹ • u) = 1 := by
  have u0 : u ≠ 0 := fun h => by simp [h, place_type_measure_minkowski_constructions.to_fin_conversion] at ou
  rw [Algebra.smul_def, x.height_one_valuation_mul ((map_ne_zero _).2 (inv_ne_zero hρ)) u0, x.valuation_complex_scalar_zero, ou, zero_add]

theorem evaluation_ratio_scalar (h_theta_prod_id : x.to_fin_conversion τ = 1) (ou : x.to_fin_conversion u = 1) : x.ev (τ / ρ⁻¹ • u) = x.ev (τ / u) * ρ := by
  have u0 : u ≠ 0 := fun h => by simp [h, place_type_measure_minkowski_constructions.to_fin_conversion] at ou
  have h_intro_64 : τ ≠ 0 := fun h => by simp [h, place_type_measure_minkowski_constructions.to_fin_conversion] at h_theta_prod_id
  rw [Algebra.smul_def, map_inv₀, mul_comm, ← div_div, div_inv_eq_mul, x.val_X_multiplicative _ (valuation_unit_bound_valuation_derivation_degree x ρ),
    x.valuation_residue_unique (f := algebraMap K L ρ) (a := ρ) (by simp)]
  rw [map_div₀, x.v_factors_through_W u0, x.v_factors_through_W h_intro_64, h_theta_prod_id, ou, div_self exp_ne_zero]

end

variable {E : Type} [Field E] [NumberField E]

theorem product_formula_log_evaluation_scalar_product_formulas (M : ℕ) : ∑ v : InfinitePlace E, v.mult * Real.log (v (M : E)) = finrank ℚ E * Real.log M := by
  simp only [InfinitePlace.map_natCast]
  rw [← Finset.sum_mul, ← Nat.cast_sum, InfinitePlace.sum_mult_eq]

theorem finsum_apply_eq {M M' : ℕ} (hM : M ≠ 0) (hM' : M' ≠ 0) {μ : InfinitePlace E → E} {μ' : FinitePlace E → E}
    (h : ∀ v, μ v ≠ 0) (h' : ∀ v, μ' v ≠ 0) (fin : (Set.range μ').Finite) :
    ∑ v : InfinitePlace E, v.mult * Real.log (v (μ v * (M : E)⁻¹)) + ∑ᶠ v : FinitePlace E, Real.log (v (μ' v * M')) =
      ∑ v : InfinitePlace E, v.mult * Real.log (v (μ v)) + ∑ᶠ v : FinitePlace E, Real.log (v (μ' v)) -
        finrank ℚ E * (Real.log M + Real.log M') := by
  have n : (M : E) ≠ 0 := Nat.cast_ne_zero.2 hM
  have n' : (M' : E) ≠ 0 := Nat.cast_ne_zero.2 hM'
  have e : ∀ v : InfinitePlace E, Real.log (v (μ v * (M : E)⁻¹)) = Real.log (v (μ v)) - Real.log (v M) := fun v => by
    rw [map_mul, map_inv₀, ← div_eq_mul_inv,
      Real.log_div (InfinitePlace.pos_iff.2 (h v)).ne' (InfinitePlace.pos_iff.2 n).ne']
  have e' : ∀ v : FinitePlace E, Real.log (v (μ' v * M')) = Real.log (v (μ' v)) + Real.log (v M') := fun v => by
    rw [map_mul, Real.log_mul (FinitePlace.pos_iff.2 (h' v)).ne' (FinitePlace.pos_iff.2 n').ne']
  have := product_formula_for_unit n'
  simp only [e, e', mul_sub, Finset.sum_sub_distrib]
  rw [finsum_add_distrib (log_finite_place_finite_support fin h') (log_finite_place_finite_support Set.finite_range_const fun _ => n')]
  rw [product_formula_log_evaluation_scalar_product_formulas] at this ⊢
  linarith

theorem finite_places_nonunit_finite_evaluation_scalar_product_formulas {ν : FinitePlace E → E} (fin : (Set.range ν).Finite) (h : ∀ v, ν v ≠ 0) :
    {v : FinitePlace E | v (ν v) ≠ 1}.Finite :=
  (log_finite_place_finite_support fin h).subset fun v frame_derivative_formula => Real.log_ne_zero_of_pos_of_ne_one (FinitePlace.pos_iff.2 (h v)) frame_derivative_formula

end evaluation_scalar_product_formulas
open evaluation_scalar_product_formulas

theorem ideal_rank_bound_from_prop_level_8 (h : prop_level_8_valuation_approximation_hierarchy_3) : valuation_approximation_hierarchy.ideal_rank_bound := by
  classical
  intro N hN
  refine ⟨Real.log (8 * N ^ 5 : ℕ) + Real.log (N ^ 3 : ℕ), ?_⟩
  intro K L _ _ _ _ _ _ F _ _ _ _ A I ψ g m x y τ T H hg hm hA ap hI hT ⟨s, hs⟩
  subst hm
  have M0 : 8 * N ^ 5 ≠ 0 := by positivity
  have gram_determinant_properties : N ^ 3 ≠ 0 := by positivity
  obtain ⟨s₁, h₁⟩ := h.additive_point_functor K L F A ψ _ x y τ hA ap
  choose! s₂ h₂ using fun (ρ : K) (hρ : ρ ≠ 0) (Δ : local_data_structure_discriminant_height_main K L) (image_in_domain : Δ ∈ T) => h.valuation_bound_exists K L F A ψ g _ x y τ
    (ρ⁻¹ • Δ.u) (fun k => ρ ^ k • Δ.z k) hA ap (evaluation_scalar_inv hρ (hT Δ image_in_domain).1.ord)
  obtain ⟨E, _, _, _, σ, sub⟩ := number_field_finite_subset_range F
    ((s ∪ s₁) ∪ (T.biUnion (s₂ ((8 * N ^ 5 : ℕ) : K)⁻¹) ∪ T.biUnion (s₂ (N ^ 3 : ℕ))))
  simp only [Finset.coe_union, Set.union_subset_iff, Finset.coe_biUnion, Set.iUnion₂_subset_iff] at sub
  obtain ⟨μ, μ', hμ, hμ', le⟩ := hs E σ sub.1.1
  obtain ⟨χ, inj, hχ⟩ := h₁ E σ sub.1.2
  have fin := delta_bounded_finite_range (σ : E →+* K) T (fun Δ => x.ev (τ / Δ.u)) fun v => (hμ' v).imp fun _ h => ⟨h.1, h.2.1⟩
  have d : ∀ v : InfinitePlace E, ∃ ι, adic_polynomial_approximation_property g χ v.1 ι (μ v * ((8 * N ^ 5 : ℕ) : E)⁻¹) := fun v => by
    obtain ⟨Δ, image_in_domain, e, φ, hφ, w⟩ := hμ v
    refine h₂ _ (inv_ne_zero (Nat.cast_ne_zero.2 M0)) Δ image_in_domain E σ χ _ _ {a | ‖φ a‖ ≤ 1} (sub.2.1 Δ image_in_domain) hχ ?_
      (fun a m => (hφ a).ge.trans m)
      ((h.scale_params_2 K L g _ N x y Δ _ hg hN ap (hT Δ image_in_domain).1).2 φ (by push_cast; rfl) (hT Δ image_in_domain).2 w)
    rw [evaluation_ratio_scalar hA.param (hT Δ image_in_domain).1.ord, map_mul, map_inv₀, map_natCast, ← e, RingHom.coe_coe]
  have d' : ∀ v : FinitePlace E, ∃ ι, adic_polynomial_approximation_property g χ v.1 ι (μ' v * (N ^ 3 : ℕ)) := fun v => by
    obtain ⟨Δ, image_in_domain, e, W, hW, w⟩ := hμ' v
    refine h₂ _ (Nat.cast_ne_zero.2 gram_determinant_properties) Δ image_in_domain E σ χ _ _ W.toSubring (sub.2.2 Δ image_in_domain) hχ ?_ (fun a m => (hW a).1 m)
      ((h.scale_params_2 K L g _ N x y Δ _ hg hN ap (hT Δ image_in_domain).1).1 W.toSubring (by push_cast; rfl) w)
    rw [evaluation_ratio_scalar hA.param (hT Δ image_in_domain).1.ord, map_mul, map_natCast, ← e, RingHom.coe_coe]
  refine ⟨E, _, inferInstance, _, χ, _, _, inj, fun i f m => σ.injective ?_, d, d', finite_places_nonunit_finite_evaluation_scalar_product_formulas
    ((fin.image (· * ((N ^ 3 : ℕ) : E))).subset ?_) fun v => (d' v).elim fun _ e => e.1, ?_⟩
  · exact ((hχ i f).trans (((y i).residue_map_eq_zero_iff (hI f m i).le).2 (hI f m i))).trans (map_zero σ).symm
  · rintro _ ⟨v, rfl⟩
    exact ⟨_, ⟨v, rfl⟩, rfl⟩
  rw [finsum_apply_eq M0 gram_determinant_properties (fun v => (d v).elim fun _ e => left_ne_zero_of_mul e.1)
    (fun v => (d' v).elim fun _ e => left_ne_zero_of_mul e.1) fin, ← mul_assoc, ← Nat.cast_mul, mul_comm (finrank F E),
    finrank_mul_finrank]
  linarith

end bounded_height_framework.filter_structure_shift_lift_convexity.valuation_approximation_hierarchy
