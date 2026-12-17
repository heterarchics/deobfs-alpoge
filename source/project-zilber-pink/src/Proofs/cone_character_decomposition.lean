module
public import Proofs.cone_evaluation_decomp

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve.Cone.Order
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space katet_metric_space

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem bounded_lift_in_cone {f : ℝ → ℝ≥0} (hf : Measurable f) (hb : ∃ B : ℝ≥0, ∀ μ, f μ ≤ B) : polynomial_function_family p (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p f) := by
  obtain ⟨B, hB⟩ := hb
  refine ⟨⟨measurable_p_norm hf, ⟨B, ?_⟩⟩, fun μ hμ => by simp [cone_eval_on_support, hμ]⟩
  rintro _ ⟨μ, -, rfl⟩
  exact (le_each_member f μ).trans (hB μ)

theorem bounded_measurable_gives_cone_condition {a : ℕ → ℝ → ℝ≥0} (ha : decreasing_truncated_sequence_prop n a) : decreasing_truncated_sequence_prop n (truncate_at_j n (a 0)) := by
  obtain ⟨B, hB⟩ := ha.2.1
  refine ⟨fun m => ?_, ⟨B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · unfold truncate_at_j; split_ifs
    · exact ha.1 0
    · exact measurable_const
  · unfold truncate_at_j; split_ifs
    · exact hB 0 μ
    · exact zero_le
  · unfold truncate_at_j; split_ifs <;> first | exact le_rfl | exact zero_le | omega
  · unfold truncate_at_j; simp [show ¬ m < n by omega]

theorem distinct_zmod_lift_is_unit {v w : ZMod p} (h : v ≠ w) : IsUnit ((w.val : ZMod (p ^ n)) - (v.val : ZMod (p ^ n))) := by
  have hp := (Fact.out : p.Prime)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · haveI : Subsingleton (ZMod (p ^ 0)) := by rw [pow_zero]; infer_instance
    exact isUnit_of_subsingleton _
  · set x : ZMod (p ^ n) := (w.val : ZMod (p ^ n)) - (v.val : ZMod (p ^ n)) with hx
    have h_zero_locus_prop : ZMod.castHom (dvd_pow_self p hn.ne') (ZMod p) x = w - v := by
      rw [hx, map_sub, map_natCast, map_natCast, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    have complex_sign_to_zmod2 : ((x.val : ℕ) : ZMod p) = w - v := by
      rw [← h_zero_locus_prop, ZMod.castHom_apply, ZMod.cast_eq_val]
    have hnd : ¬ p ∣ x.val := fun hd =>
      (sub_ne_zero.2 h.symm) (by rw [← complex_sign_to_zmod2]; exact (ZMod.natCast_eq_zero_iff _ _).2 hd)
    rw [← ZMod.natCast_zmod_val x, ZMod.isUnit_iff_coprime]
    exact Nat.Coprime.pow_right n ((Nat.Prime.coprime_iff_not_dvd hp).2 hnd).symm

theorem character_decomposition_unit {E₁ E₂ : saturation_set → ZMod (p ^ n)} {v w : OnePoint (ZMod p)} (hvw : v ≠ w) :
    ∃ (β : (ZMod (p ^ n))ˣ) (χ : ZMod (p ^ n)),
      one_point_linear_combo E₁ E₂ w = fun ω => β * one_point_swap_combo E₁ E₂ v ω + χ * one_point_linear_combo E₁ E₂ v ω := by
  rcases v with _ | v <;> rcases w with _ | w
  · exact absurd rfl hvw
  · exact ⟨1, (w.val : ZMod (p ^ n)), by funext ω; simp [one_point_linear_combo, one_point_swap_combo]⟩
  · exact ⟨1, 0, by funext ω; simp [one_point_linear_combo, one_point_swap_combo]⟩
  · have kernel_nonzero : v ≠ w := fun h => hvw (h ▸ rfl)
    refine ⟨(distinct_zmod_lift_is_unit (n := n) kernel_nonzero).unit, 1, ?_⟩
    funext ω
    simp only [one_point_linear_combo, one_point_swap_combo, IsUnit.unit_spec]
    ring

end additive_combinatorics_sieve.Cone.Order
