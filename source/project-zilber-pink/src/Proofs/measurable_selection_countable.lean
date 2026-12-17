module
public import Proofs.schmidt_decomposition_approximation
public import Proofs.tail_sum_minkowski
public import Proofs.bilinear_form_bounds_2
import Proofs.exp_dominance_perturbation

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace entropy_decomposition_determinant.measure_minkowski_constructions

open normed_smul_metric_space
namespace mirror_pair_structure
variable {R : ultrafilter_growth_data} (S : mirror_pair_structure R)

private theorem measurable_selection_from_countable_family {𝔖 : Set (ℕ → ℝ)} (count : 𝔖.Countable) (m : ℕ)
    {Q : (Fin m → indexed_integer_family_abbrev) → (Fin m → ℕ → ℝ) → (ℕ → ℕ) → Prop}
    (h : ∀ Z z, R.indexed_family_independence Z z → R.good_hypothesis (Q Z z)) : R.good_hypothesis fun P => ∀ z : Fin m → ℕ → ℝ,
      (∀ α, z α ∈ 𝔖) → (∀ α, R.sequence_growth_bounds (z α)) → ∃ Z, R.indexed_family_independence Z z ∧ Q Z z P := by
  have : Countable 𝔖 := count.to_subtype
  have key : ∀ y : Fin m → 𝔖, R.good_hypothesis fun P => (∀ α, R.sequence_growth_bounds (y α : ℕ → ℝ)) →
      ∃ Z, R.indexed_family_independence Z (fun α => (y α : ℕ → ℝ)) ∧ Q Z (fun α => (y α : ℕ → ℝ)) P := fun y =>
    ultrafilter_growth_data.good_hypothesis.compose_bounded_search_witness fun hy => by
      obtain ⟨Z, one_point_weighted_sum_probabilistic_independence_bounds, -⟩ := ultrafilter_growth_data.exists_indep_family_sum_elim (R := R) (σ := Empty) (Z := fun e => e.elim) (fun e => e.elim) hy
      exact (h Z _ one_point_weighted_sum_probabilistic_independence_bounds).mono fun P hP => ⟨Z, one_point_weighted_sum_probabilistic_independence_bounds, hP⟩
  exact (ultrafilter_growth_data.good_hypothesis.all key).mono fun P hP z hz hs => hP (fun α => ⟨z α, hz α⟩) hs

private theorem measurable_countable_set_property {𝔖 : Set (ℕ → ℝ)} (count : 𝔖.Countable) :
    R.good_hypothesis fun P => S.choose_bounded_ideal_data.range_isometry_property (.fin P) 𝔖 := by
  have hm : ∀ m : ℕ, R.good_hypothesis fun P => ∀ z : Fin m → ℕ → ℝ, (∀ α, z α ∈ 𝔖) → (∀ α, R.sequence_growth_bounds (z α)) →
      ∃ Z, R.indexed_family_independence Z z ∧ S.choose_bounded_ideal_data.sieve_construction_estimates (.fin P) (Set.range (S.choose_bounded_ideal_data.K Z)) :=
    fun m => measurable_selection_from_countable_family count m fun Z _ one_point_weighted_sum_probabilistic_independence_bounds =>
      exponential_dominance_and_sieve_inequality.range_image_under_fin_map (S := S) (cone_framework.compatible_family_truncated_gauge_approximation.locally_orthogonal_of_pointwise one_point_weighted_sum_probabilistic_independence_bounds)
  refine ((ultrafilter_growth_data.good_hypothesis.all hm).tower_le_prod ultrafilter_growth_data.fin_property_is_limit).mono fun P hP => ?_
  intro σ _ Z z one_point_weighted_sum_probabilistic_independence_bounds hz
  obtain ⟨hP, h_theta_param⟩ := hP
  let e := Fintype.equivFin σ
  have h_comap_ker : R.indexed_family_independence (Z ∘ e.symm) (z ∘ e.symm) := one_point_weighted_sum_probabilistic_independence_bounds.comp e.symm.toEmbedding
  obtain ⟨Z₀, zero_set_exists, hc⟩ := hP _ (z ∘ e.symm) (fun α => hz _) h_comap_ker.2.1
  have h := S.choose_bounded_ideal_data.range_property_invariant_under_reindexing (cone_framework.compatible_family_truncated_gauge_approximation.locally_orthogonal_of_pointwise h_comap_ker) e (S.choose_bounded_ideal_data.range_property_invariant_under_Z_equivalence h_theta_param zero_set_exists h_comap_ker hc)
  have e' : (Z ∘ e.symm) ∘ e = Z := by funext β; simp
  rwa [e'] at h

private theorem measurable_exponential_bound_property {𝔖 : Set (ℕ → ℝ)} (count : 𝔖.Countable) :
    R.good_hypothesis fun P => ∀ (Z : Fin 2 → indexed_integer_family_abbrev) z, R.indexed_family_independence Z z → (∀ α, z α ∈ 𝔖) →
      (∀ᶠ i in (R.U : Filter ℕ), R.J i * Real.exp (z 1 i) ≤ Real.exp (z 0 i)) →
      S.choose_bounded_ideal_data.sieve_construction_estimates (.fin P) (Set.range (S.choose_bounded_ideal_data.K ![Z 0 + Z 1, Z 0])) := by
  have h2 := measurable_selection_from_countable_family count 2 (Q := fun Z z P =>
      (∀ᶠ i in (R.U : Filter ℕ), R.J i * Real.exp (z 1 i) ≤ Real.exp (z 0 i)) →
      S.choose_bounded_ideal_data.sieve_construction_estimates (.fin P) (Set.range (S.choose_bounded_ideal_data.K ![Z 0 + Z 1, Z 0])))
    fun Z z one_point_weighted_sum_probabilistic_independence_bounds => ultrafilter_growth_data.good_hypothesis.compose_bounded_search_witness fun hz => exponential_dominance_and_sieve_inequality.range_image_under_fin_map (S := S) (cone_framework.admissibility_of_difference_pair one_point_weighted_sum_probabilistic_independence_bounds hz)
  refine (h2.tower_le_prod ultrafilter_growth_data.fin_property_is_limit).mono fun P hP Z z one_point_weighted_sum_probabilistic_independence_bounds hz left_kernel_of_one_minus_eps => ?_
  obtain ⟨Z₀, zero_set_exists, hc⟩ := hP.1 z hz one_point_weighted_sum_probabilistic_independence_bounds.2.1
  exact S.choose_bounded_ideal_data.range_property_for_difference_pairs hP.2 zero_set_exists one_point_weighted_sum_probabilistic_independence_bounds left_kernel_of_one_minus_eps (hc left_kernel_of_one_minus_eps)

private theorem measurable_pairwise_relation_property (hn : 0 < R.n) {𝔖 : Set (ℕ → ℝ)} (count : 𝔖.Countable) :
    R.good_hypothesis fun P => ∀ w ∈ 𝔖, ∀ w' ∈ 𝔖, exponential_dominance_and_sieve_inequality.transcendence_structure_bounded_growth_height_transcendence R w w' → S.choose_bounded_ideal_data.matrix_reduction_relation (.fin P) 𝔖 w w' := by
  have hm : ∀ m : ℕ, R.good_hypothesis fun P => ∀ z : Fin m → ℕ → ℝ, (∀ α, z α ∈ 𝔖) → (∀ α, R.sequence_growth_bounds (z α)) →
      ∃ Z, R.indexed_family_independence Z z ∧ ∀ α γ : Fin m, α ≠ γ → exponential_dominance_and_sieve_inequality.transcendence_structure_bounded_growth_height_transcendence R (z α) (z γ) →
        S.choose_bounded_ideal_data.nu_invariance_under_update_indexed_family_kernel (.fin P) (ring_hom_agreement_on_vanishing_elements P) Z α γ :=
    fun m => measurable_selection_from_countable_family count m fun Z z one_point_weighted_sum_probabilistic_independence_bounds =>
      ultrafilter_growth_data.good_hypothesis.all fun α => ultrafilter_growth_data.good_hypothesis.all fun γ =>
      ultrafilter_growth_data.good_hypothesis.compose_bounded_search_witness fun kernel_nonzero => ultrafilter_growth_data.good_hypothesis.compose_bounded_search_witness fun val_power_bound => exponential_dominance_and_sieve_inequality.positivity_perturbation hn one_point_weighted_sum_probabilistic_independence_bounds kernel_nonzero val_power_bound
  refine (((ultrafilter_growth_data.good_hypothesis.all hm).tower_le_prod ultrafilter_growth_data.fin_property_is_limit).tower_le_prod ultrafilter_growth_data.ramsey_membership).mono fun P hP => ?_
  obtain ⟨⟨hP, h_theta_param⟩, h_ball_bound_2⟩ := hP
  intro w hw w' hw' val_power_bound σ _ _ Z z α γ a kernel_nonzero one_point_weighted_sum_probabilistic_independence_bounds hα hγ hz hI
  have hz' : ∀ δ, z δ ∈ 𝔖 := fun δ => by
    by_cases h1 : δ = α
    · rwa [h1, hα]
    by_cases h2 : δ = γ
    · rwa [h2, hγ]
    exact hz δ h1 h2
  have inv_preserved : exponential_dominance_and_sieve_inequality.transcendence_structure_bounded_growth_height_transcendence R (z α) (z γ) := by rw [hα, hγ]; exact val_power_bound
  let e := Fintype.equivFin σ
  have h_comap_ker : R.indexed_family_independence (Z ∘ e.symm) (z ∘ e.symm) := one_point_weighted_sum_probabilistic_independence_bounds.comp e.symm.toEmbedding
  obtain ⟨Z₀, zero_set_exists, hs⟩ := hP _ (z ∘ e.symm) (fun β => hz' _) h_comap_ker.2.1
  have exp_dominance : exponential_dominance_and_sieve_inequality.transcendence_structure_bounded_growth_height_transcendence R ((z ∘ e.symm) (e α)) ((z ∘ e.symm) (e γ)) := by
    simp only [Function.comp_apply, Equiv.symm_apply_apply]; exact inv_preserved
  have h_ne_2 : e α ≠ e γ := e.injective.ne kernel_nonzero
  have h1 := S.choose_bounded_ideal_data.invariant_under_Z_equivalence h_theta_param zero_set_exists h_comap_ker h_ne_2 ⟨_, exp_dominance.sum_satisfies zero_set_exists h_ne_2 h_ball_bound_2⟩ (hs _ _ h_ne_2 exp_dominance)
  have h2 := S.choose_bounded_ideal_data.invariant_under_reindexing_indexed_family_kernel (cone_framework.compatible_family_truncated_gauge_approximation.locally_orthogonal_of_pointwise h_comap_ker) e kernel_nonzero ⟨z α, by
    simp only [Function.comp_apply, Equiv.symm_apply_apply]; exact inv_preserved.sum_satisfies one_point_weighted_sum_probabilistic_independence_bounds kernel_nonzero h_ball_bound_2⟩ h1
  have e' : (Z ∘ e.symm) ∘ e = Z := by funext β; simp
  rw [e'] at h2
  exact h2 a hI

variable {𝔖 : Set (ℕ → ℝ)} (count : 𝔖.Countable)
include count

omit count in
theorem lift_preserves_property_probabilistic_independence_bounds (hn : 0 < R.n) :
    ∀ 𝔖 : Set (ℕ → ℝ), 𝔖.Countable → ∃ 𝒢 : ℕ → Finset ℕ, (∀ i, 𝒢 i ⊆ R.holds_for_small_eta i) ∧
    {p : ℕ × ℕ | p.2 ∈ 𝒢 p.1} ∈ R.density_zero_filter ∧ ∀ P : ℕ → ℕ, (∀ᶠ i in (R.U : Filter ℕ), P i ∈ 𝒢 i) →
      S.choose_bounded_ideal_data.good_function_structure_probabilistic_independence_bounds 𝔖 P := by
  intro 𝔖 count
  obtain ⟨𝒢, h𝒢, h_ae_nonsingular, cone_satisfaction⟩ := ((measurable_countable_set_property S count).tower_le_prod
    ((measurable_exponential_bound_property S count).tower_le_prod (measurable_pairwise_relation_property S hn count))).dense_nonempty
  exact ⟨𝒢, h𝒢, h_ae_nonsingular, cone_satisfaction⟩
end mirror_pair_structure

end entropy_decomposition_determinant.measure_minkowski_constructions
