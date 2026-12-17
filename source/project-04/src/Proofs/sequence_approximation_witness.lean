module

public import Proofs.siegel_lemma_data
public import Proofs.tail_sum_weight
public import Proofs.indexed_family_kernel_bounds
import Proofs.exp_dominance_ramsey

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace entropy_decomposition_determinant.measure_minkowski_constructions

open normed_smul_metric_space
namespace mirror_pair_structure
variable {R : ultrafilter_growth_data} (S : mirror_pair_structure R)

private theorem exists_approximating_sequence_witness_weighted_valuation {σ : Type} [Fintype σ] {z : σ → ℕ → ℝ} (hz : ∀ α, R.sequence_growth_bounds (z α)) :
    ∃ Z, R.indexed_family_independence Z z :=
  (ultrafilter_growth_data.exists_independent_family_with_extension_property (σ := Empty) (Z := fun α => α.elim) (fun α => α.elim) hz).imp fun _ => And.left

private theorem countable_family_property_transfer {𝔖 : Set (ℕ → ℝ)} (count : 𝔖.Countable)
    {Q : ∀ m, (Fin m → indexed_integer_family_abbrev) → (Fin m → ℕ → ℝ) → (ℕ → ℕ) → Prop}
    (h : ∀ m Z z, R.indexed_family_independence Z z → R.good_hypothesis (Q m Z z)) : R.good_hypothesis fun P => ∀ m (z : Fin m → ℕ → ℝ),
      (∀ α, z α ∈ 𝔖) → (∀ α, R.sequence_growth_bounds (z α)) → ∃ Z, R.indexed_family_independence Z z ∧ Q m Z z P := by
  refine .all fun m => .ramsey_all_set_countable (Set.countable_pi fun _ => count) fun z _ => .ramsey_imp_const_ramsey_property_combinatorics_2 fun hz => ?_
  obtain ⟨Z, morphism_evaluation_at_points⟩ := exists_approximating_sequence_witness_weighted_valuation hz
  exact (h m Z z morphism_evaluation_at_points).mono fun P hP => ⟨Z, morphism_evaluation_at_points, hP⟩

private theorem finite_type_reindexing {𝔖 : Set (ℕ → ℝ)} {Q : ∀ m, (Fin m → indexed_integer_family_abbrev) → (Fin m → ℕ → ℝ) → Prop}
    (h : ∀ m (z : Fin m → ℕ → ℝ), (∀ α, z α ∈ 𝔖) → (∀ α, R.sequence_growth_bounds (z α)) → ∃ Z, R.indexed_family_independence Z z ∧ Q m Z z)
    {σ : Type} [Fintype σ] {Z : σ → indexed_integer_family_abbrev} {z} (morphism_evaluation_at_points : R.indexed_family_independence Z z) (hz : ∀ α, z α ∈ 𝔖) :
    ∃ (m : ℕ) (e : σ ≃ Fin m) (Z₀ : Fin m → indexed_integer_family_abbrev), R.indexed_family_independence Z₀ (z ∘ e.symm) ∧ R.indexed_family_independence (Z₀ ∘ e) z ∧
      Q m Z₀ (z ∘ e.symm) := by
  let e := Fintype.equivFin σ
  obtain ⟨Z₀, zero_set_exists, hQ⟩ := h _ (z ∘ e.symm) (fun _ => hz _) fun _ => morphism_evaluation_at_points.2.1 _
  exact ⟨_, e, Z₀, zero_set_exists, by simpa [Function.comp_def] using zero_set_exists.comp e.toEmbedding, hQ⟩

variable {𝔖 : Set (ℕ → ℝ)} (count : 𝔖.Countable)
include count

private theorem main_property_holds_witness_weighted_valuation_3 : R.good_hypothesis fun P => S.subtype_structure_instance.range_isometry_property (.fin P) 𝔖 := by
  have role_composition_with_sign_type := countable_family_property_transfer count (Q := fun _ Z _ P => S.subtype_structure_instance.sieve_construction_estimates (.fin P) (Set.range (S.K Z)))
    fun _ _ _ morphism_evaluation_at_points => exponential_dominance_and_sieve_inequality.filter_relation_for_range_K (.is_good_family_intro morphism_evaluation_at_points)
  refine (role_composition_with_sign_type.ramsey_and ultrafilter_growth_data.fin_property_is_limit).mono fun P ⟨h, hP⟩ σ _ Z z morphism_evaluation_at_points hz => ?_
  obtain ⟨m, e, Z₀, zero_set_exists, finite_reindex_prop, clean⟩ := finite_type_reindexing h morphism_evaluation_at_points hz
  exact S.subtype_structure_instance.transfer_indexed_family_kernel hP finite_reindex_prop morphism_evaluation_at_points (S.subtype_structure_instance.reindex_indexed_family_kernel_2 (.is_good_family_intro zero_set_exists) e clean)

private theorem two_sequence_exponential_bound : R.good_hypothesis fun P => ∀ (Z : Fin 2 → indexed_integer_family_abbrev) z, R.indexed_family_independence Z z → (∀ α, z α ∈ 𝔖) →
    (∀ᶠ i in (R.U : Filter ℕ), R.J i * Real.exp (z 1 i) ≤ Real.exp (z 0 i)) →
    S.subtype_structure_instance.sieve_construction_estimates (.fin P) (Set.range (S.subtype_structure_instance.K ![Z 0 + Z 1, Z 0])) := by
  have role_composition_with_sign_type : R.good_hypothesis fun P => ∀ z ∈ {z : Fin 2 → ℕ → ℝ | ∀ α, z α ∈ 𝔖}, (∀ α, R.sequence_growth_bounds (z α)) →
      (∀ᶠ i in (R.U : Filter ℕ), R.J i * Real.exp (z 1 i) ≤ Real.exp (z 0 i)) →
      ∃ Z, R.indexed_family_independence Z z ∧ S.subtype_structure_instance.sieve_construction_estimates (.fin P) (Set.range (S.K ![Z 0 + Z 1, Z 0])) := by
    refine .ramsey_all_set_countable (Set.countable_pi fun _ => count) fun z _ => .ramsey_imp_const_ramsey_property_combinatorics_2 fun hz => .ramsey_imp_const_ramsey_property_combinatorics_2 fun distance_p1X_2L => ?_
    obtain ⟨Z, morphism_evaluation_at_points⟩ := exists_approximating_sequence_witness_weighted_valuation hz
    exact (exponential_dominance_and_sieve_inequality.filter_relation_for_range_K (cone_framework.pair_construction_from_growth morphism_evaluation_at_points distance_p1X_2L)).mono fun P hP => ⟨Z, morphism_evaluation_at_points, hP⟩
  refine (role_composition_with_sign_type.ramsey_and ultrafilter_growth_data.fin_property_is_limit).mono fun P ⟨h, hP⟩ Z z morphism_evaluation_at_points hz distance_p1X_2L => ?_
  obtain ⟨Z₀, zero_set_exists, clean⟩ := h z hz morphism_evaluation_at_points.2.1 distance_p1X_2L
  exact S.subtype_structure_instance.pair_transfer hP zero_set_exists morphism_evaluation_at_points distance_p1X_2L clean

private theorem pairwise_relation_property (hn : 0 < R.n) : R.good_hypothesis fun P => ∀ w ∈ 𝔖, ∀ w' ∈ 𝔖,
    exponential_dominance_and_sieve_inequality.exp_dominance_condition R w w' → S.subtype_structure_instance.field_lifting_and_implicit_function (.fin P) 𝔖 w w' := by
  have role_composition_with_sign_type := countable_family_property_transfer count (Q := fun _ Z z P => ∀ α γ, α ≠ γ → exponential_dominance_and_sieve_inequality.exp_dominance_condition R (z α) (z γ) →
      S.subtype_structure_instance.nu_invariance_under_update_indexed_family_kernel (.fin P) (card_le_pow_self P) Z α γ)
    fun _ _ _ morphism_evaluation_at_points => .all fun _ => .all fun _ => .ramsey_imp_const_ramsey_property_combinatorics_2 fun kernel_nonzero => .ramsey_imp_const_ramsey_property_combinatorics_2 fun distance_p1X_2L => exponential_dominance_and_sieve_inequality.ramsey_existence_under_exponential_dominance hn morphism_evaluation_at_points kernel_nonzero distance_p1X_2L
  refine (role_composition_with_sign_type.ramsey_and ultrafilter_growth_data.membership_implies_limit).mono fun P ⟨h, shift_join⟩ w hw w' hw' distance_p1X_2L σ _ _ Z z α γ a kernel_nonzero morphism_evaluation_at_points hα hγ lower_step_map ha => ?_
  subst hα hγ
  have hz : ∀ δ, z δ ∈ 𝔖 := fun δ => by
    by_cases h₁ : δ = α
    · rwa [h₁]
    by_cases h₂ : δ = γ
    · rwa [h₂]
    exact lower_step_map δ h₁ h₂
  obtain ⟨m, e, Z₀, zero_set_exists, finite_reindex_prop, step⟩ := finite_type_reindexing h morphism_evaluation_at_points hz
  have size := Exists.intro _ (distance_p1X_2L.implies_pointwise finite_reindex_prop kernel_nonzero shift_join)
  exact S.subtype_structure_instance.substitution_preserves_condition (ultrafilter_growth_data.finite_partition_membership shift_join) finite_reindex_prop morphism_evaluation_at_points kernel_nonzero size (S.subtype_structure_instance.reindex_indexed_family_kernel_3 (.is_good_family_intro zero_set_exists) e kernel_nonzero
    size (step _ _ (e.injective.ne kernel_nonzero) (by simpa using distance_p1X_2L))) a ha

omit count in
theorem support_constraint (hn : 0 < R.n) :
    ∀ 𝔖 : Set (ℕ → ℝ), 𝔖.Countable → ∃ 𝒢 : ℕ → Finset ℕ, (∀ i, 𝒢 i ⊆ R.shift_join i) ∧
    {p : ℕ × ℕ | p.2 ∈ 𝒢 p.1} ∈ R.density_zero_filter ∧ ∀ P : ℕ → ℕ, (∀ᶠ i in (R.U : Filter ℕ), P i ∈ 𝒢 i) →
      S.subtype_structure_instance.good_function_structure_probabilistic_independence_bounds 𝔖 P := fun _ count =>
  ((S.main_property_holds_witness_weighted_valuation_3 count).ramsey_and ((S.two_sequence_exponential_bound count).ramsey_and (S.pairwise_relation_property count hn))).almost_every_nonempty
end mirror_pair_structure

end entropy_decomposition_determinant.measure_minkowski_constructions
