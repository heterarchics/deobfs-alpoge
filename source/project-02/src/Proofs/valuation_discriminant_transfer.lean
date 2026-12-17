import Proofs.valuation_approximation_hierarchy
import Proofs.ultraproduct_reduction_compat

noncomputable section
namespace bounded_height_framework.filter_structure_shift_lift_convexity.valuation_approximation_hierarchy
open valuation_derivation_degree.V Module IntermediateField Filter WithZero
open smooth_proper_integral_curve smooth_proper_integral_curve.derivation_interpolation_data smooth_proper_integral_curve.extended_curve_data ultraproduct_valuation_hierarchy
open scoped Classical

namespace valuation_one_characterization

theorem height_one_valuation_one {K L : Type} [Field K] [Field L] [Algebra K L] (x : place_type_measure_minkowski_constructions K L) (u : L) :
    x.to_fin_conversion u = 1 ↔ x.1 u ≤ exp (-1 : ℤ) ∧ ¬ x.1 u ≤ exp (-2 : ℤ) := by
  rcases eq_or_ne u 0 with rfl | h
  · simp [place_type_measure_minkowski_constructions.to_fin_conversion]
  · rw [x.v_factors_through_W h, exp_le_exp, exp_le_exp]
    omega

end valuation_one_characterization

open valuation_one_characterization in
theorem discriminant_transfer_from_extended_prop (_h : prop_level_16) : valuation_approximation_hierarchy.core_discriminant_transfer := by
  intro 𝒰 E L _ _ _ K Ω _ _ _ _ e ℓ he hl hψ _ _ _ _ g _ M π x Δ _ hπ G
  choose u hu using hl.1 Δ.u
  choose w hw using fun i => hl.1 (Δ.w i)
  choose q hq using fun i a a' => he.1 (Δ.q i a a')
  choose z hz using fun j => hl.1 (Δ.z j)
  have fin := Set.finite_Icc (2 * g) (4 * g + 1)
  have root_of_unity_or_theta : ∀ j : ℕ, ((Δ.z j * Δ.u ^ j : M) : Ω) = ℓ fun k => z j k * u k ^ j := fun j => by
    push_cast
    rw [← hu, ← hz, ← map_pow, ← map_mul]
    rfl
  refine ⟨fun k => ⟨Δ.n, u k, fun i => w i k, fun i a a' => q i a a' k, fun j => z j k⟩, fun _ => rfl, hu.symm,
    ?_, fun m y b b' hb W => ?_⟩
  · obtain ⟨one_le_I1, three_le_two_pow_I1⟩ := (height_one_valuation_one _ _).1 G.ord
    rw [hπ.val x _ u _ hu.symm] at one_le_I1 three_le_two_pow_I1
    have reg : ∀ i, ∀ᶠ k in 𝒰, (x k).1 (w i k) ≤ 1 := fun i =>
      (hπ.val x _ (w i) 0 (hw i).symm).1 (G.reg i)
    have sys : ∀ i, ∀ᶠ k in 𝒰, w i k = algebraMap (E k) (L k) ((x k).ev (w i k)) +
        u k * ∑ a, ∑ a', q i a a' k • (w a k * w a' k) := fun i => by
      have := congrArg (algebraMap M Ω) (G.sys i)
      simp only [map_add, map_mul, map_sum, Algebra.smul_def, ← IsScalarTower.algebraMap_apply,
        hπ.ev x _ _ (hw i).symm, ← hq, hψ, IntermediateField.algebraMap_apply, ← hw, ← hu] at this
      simp only [← map_mul, ← map_sum, ← map_add] at this
      refine ((ultraproduct_reduction_compatibility.map_eq_iff_x hl).1 this).mono fun k hk => ?_
      simpa [Algebra.smul_def, Finset.sum_apply] using hk
    have pole : ∀ j ∈ Set.Icc (2 * g) (4 * g + 1), ∀ᶠ k in 𝒰, z j k ∈ bounded_element_submodule (j • scaled_y0 (x k)) ∧
        (z j k * u k ^ j ∈ Set.range fun i => w i k) ∧ (x k).ev (z j k * u k ^ j) = 1 := fun j hj => by
      obtain ⟨p1, ⟨i, p2⟩, two_pow_le_ack_three⟩ := G.pole j hj
      rw [hπ.ev x _ _ (root_of_unity_or_theta j), ← map_one e] at two_pow_le_ack_three
      filter_upwards [(hπ.pole x _ _ j (hz j).symm).1 p1,
        (ultraproduct_reduction_compatibility.map_eq_iff_x hl).1 ((hw i).trans ((congrArg Subtype.val p2).trans (root_of_unity_or_theta j))), (ultraproduct_reduction_compatibility.map_eq_iff_x he).1 two_pow_le_ack_three]
        with k a b c using ⟨a, ⟨i, b⟩, c⟩
    filter_upwards [one_le_I1, Ultrafilter.eventually_not.2 three_le_two_pow_I1, eventually_all.2 reg, eventually_all.2 sys,
      (eventually_all_finite fin).2 pole] with k a b c d f using ⟨(height_one_valuation_one _ _).2 ⟨a, b⟩, c, d, f⟩
  · obtain ⟨period_matrix_col0, between_points_inequality, weight_vector_root_height_bounds_3_3⟩ := W
    have a1 := fun i => hb _ (hπ.ev x _ _ (hw i).symm ▸ period_matrix_col0 i)
    have a2 := fun i a a' => hb (q i a a') ((hq i a a').symm ▸ between_points_inequality i a a')
    have a3 := fun j hj i => hb _ (hπ.ev (fun k => y k i) _ _ (hz j).symm ▸ weight_vector_root_height_bounds_3_3 j hj i)
    filter_upwards [eventually_all.2 a1, eventually_all.2 fun i => eventually_all.2 fun a => eventually_all.2 (a2 i a),
      (eventually_all_finite fin).2 fun j hj => eventually_all.2 (a3 j hj)] with k c1 c2 matrix_divisibility_implies_subspace_preservation using ⟨c1, c2, matrix_divisibility_implies_subspace_preservation⟩

end bounded_height_framework.filter_structure_shift_lift_convexity.valuation_approximation_hierarchy
