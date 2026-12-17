module
public import Proofs.shifted_measure_bounds
import Proofs.height_limit_bound
import Proofs.sublattice_pairing_rel
import Proofs.shift_monotone_convexity
import Proofs.submodule_relation_lattice

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal

noncomputable section

namespace spectral_character_approximation.matroid_extension.measure_shift_properties

open entropy_decomposition_determinant spectral_character_approximation.matroid_extension spectral_character_approximation.matroid_extension.ring_like_structure_on_relation

variable {T : ring_like_structure_on_relation} {Λ : T.Sub Unit} {ι : Type} [Fintype ι]

theorem measure_subtraction_identity (h : is_unit_sub T Λ) {E : ℝ} (hE : 0 ≤ E) (hb : T.main_estimates_and_descent Λ E) {S : T.Sub ι}
    (hS : T.is_admissible_sub S) {n : T.Sub Unit} (hn : n ∈ T.L Unit) :
    (T.make_from_power Λ h).limit_under_at_top_def (Λ.pow ι ⊓ T.power_2 (-E) S) n = T.limit_under_at_top_def S n - T.limit_under_at_top_def S Λ := by
  set X := Λ.pow ι ⊓ T.power_2 (-E) S
  have hSC : S ∈ T.C ι := hS.1
  have hXC : X ∈ T.C ι :=
    (T.C ι).inf_mem (entropy_decomposition_determinant.ring_like_structure_on_relation.pow_mem_closed (T.pointwise_bound Unit h.1)) (T.power_in_span_2 (-E) S hSC)
  have h_max_bound_4 : X ≤ T.power_2 (-E) S := inf_le_right
  have power_bound_13 : T.power_2 E S ≤ X := by
    refine le_inf ?_ (entropy_decomposition_determinant.ring_like_structure_on_relation.antitone_in_time (by linarith) hSC)
    calc T.power_2 E S = S ⊓ T.power_2 E (T.o.pow ι) := (hS.2.2 E hE).symm
      _ ≤ T.power_2 E (T.o.pow ι) := inf_le_right
      _ = (T.power_2 E T.o).pow ι := entropy_decomposition_determinant.ring_like_structure_on_relation.translate_pow_commutes E (T.pointwise_bound Unit drop_distance_truncation.zero_mem_L)
      _ ≤ Λ.pow ι := entropy_decomposition_determinant.matroid_structure_entropy_decomposition_determinant_4.Sub.sub_pow_mono hb.1
  have ideal_restriction_norm_bound : ∀ φ : ℝ, T.power_2 (-(φ + -E)) S ≤ T.power_2 (-φ) X := fun φ => by
    have := (entropy_decomposition_determinant.ring_like_structure_on_relation.strict_mono_iff (-φ) (T.power_in_span_2 E S hSC) hXC).2 power_bound_13
    rwa [← entropy_decomposition_determinant.ring_like_structure_on_relation.add_apply_2 _ _ hSC, show -φ + E = -(φ + -E) by ring] at this
  have bound_monotone_exponent : ∀ φ : ℝ, T.power_2 (-φ) X ≤ T.power_2 (-(φ + E)) S := fun φ => by
    have := (entropy_decomposition_determinant.ring_like_structure_on_relation.strict_mono_iff (-φ) hXC (T.power_in_span_2 (-E) S hSC)).2 h_max_bound_4
    rwa [← entropy_decomposition_determinant.ring_like_structure_on_relation.add_apply_2 _ _ hSC, show -φ + -E = -(φ + E) by ring] at this
  have h_rel_ne_infinite : ∀ ψ : ℝ, T.rel (n.pow ι ⊓ T.power_2 (-ψ) S) S ≠ ∞ := fun ψ =>
    drop_distance_truncation.rel_le_shift_ne_infty hS inf_le_right
  have rel_ne_infinity : ∀ ψ : ℝ, T.rel S (n.pow ι ⊓ T.power_2 (-ψ) S) ≠ ∞ := fun ψ =>
    drop_distance_truncation.rel_pow_meet_shift_ne_infty hS hn (-ψ)
  have rel_finite_2 : T.rel X S ≠ ∞ := drop_distance_truncation.rel_le_shift_ne_infty hS h_max_bound_4
  have h_rel_ne_infty : T.rel S X ≠ ∞ := drop_distance_truncation.rel_pow_meet_shift_ne_infty hS h.1 (-E)
  have key : ∀ ψ : ℝ, T.top_index (n.pow ι ⊓ T.power_2 (-ψ) S) X =
      T.top_index (n.pow ι ⊓ T.power_2 (-ψ) S) S + T.top_index S X := fun ψ =>
    entropy_decomposition_determinant.ring_like_structure_on_relation.distance_additivity (h_rel_ne_infinite ψ) (rel_ne_infinity ψ) h_rel_ne_infty rel_finite_2
  have lo : ∀ φ : ℝ, T.top_index (n.pow ι ⊓ T.power_2 (-(φ + -E)) S) X ≤ T.top_index (n.pow ι ⊓ T.power_2 (-φ) X) X :=
    fun φ => drop_distance_truncation.monotone_drop_distance_truncation_2 (inf_le_inf_left _ (ideal_restriction_norm_bound φ))
      (drop_distance_truncation.rel_transitive_finite rel_finite_2 (rel_ne_infinity _))
      (ne_top_of_le_ne_top (drop_distance_truncation.rel_transitive_finite (h_rel_ne_infinite (φ + E)) h_rel_ne_infty)
        (ultrafilter_limit_completeness.rel_monotone_left _ (inf_le_inf_left _ (bound_monotone_exponent φ)) X))
  have hi : ∀ φ : ℝ, T.top_index (n.pow ι ⊓ T.power_2 (-φ) X) X ≤ T.top_index (n.pow ι ⊓ T.power_2 (-(φ + E)) S) X :=
    fun φ => drop_distance_truncation.monotone_drop_distance_truncation_2 (inf_le_inf_left _ (bound_monotone_exponent φ))
      (ne_top_of_le_ne_top (drop_distance_truncation.rel_transitive_finite rel_finite_2 (rel_ne_infinity (φ + -E)))
        (ultrafilter_limit_completeness.rel_antitone_right_submodule_relation_properties _ X (inf_le_inf_left _ (ideal_restriction_norm_bound φ))))
      (drop_distance_truncation.rel_transitive_finite (h_rel_ne_infinite _) h_rel_ne_infty)
  have hΛ : T.limit_under_at_top_def S Λ = T.top_index X S := entropy_decomposition_determinant.ring_like_structure_on_relation.limit_equals_meet_under_bound hS h.1 hb.2
  have h_dvd_div : T.top_index S X = -T.top_index X S := by
    rw [entropy_decomposition_determinant.ring_like_structure_on_relation.top_index, entropy_decomposition_determinant.ring_like_structure_on_relation.top_index]; ring
  have tb := entropy_decomposition_determinant.ring_like_structure_on_relation.tendsto_meet_expression hS hn
  have shift : ∀ c : ℝ, Tendsto (fun φ : ℝ => T.top_index (n.pow ι ⊓ T.power_2 (-(φ + c)) S) X) atTop
      (𝓝 (T.limit_under_at_top_def S n - T.limit_under_at_top_def S Λ)) := fun c => by
    have h1 : Tendsto (fun φ : ℝ => φ + c) atTop atTop := tendsto_atTop_add_const_right _ c tendsto_id
    have h2 := (tb.comp h1).add_const (T.top_index S X)
    rw [h_dvd_div, ← hΛ, ← sub_eq_add_neg] at h2
    refine h2.congr fun φ => ?_
    simp only [Function.comp_apply]
    rw [key (φ + c), h_dvd_div, hΛ]
  have tX := tendsto_of_tendsto_of_tendsto_of_le_of_le (shift (-E)) (shift E) lo hi
  have int_to_real_matrix := entropy_decomposition_determinant.ring_like_structure_on_relation.tendsto_meet_expression (T := T.make_from_power Λ h) (restricted_measure_properties h hE hb hS).1 hn
  exact tendsto_nhds_unique int_to_real_matrix tX

end spectral_character_approximation.matroid_extension.measure_shift_properties
