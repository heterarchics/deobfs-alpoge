module

public import Proofs.flat_covering_card_bound
public import Proofs.uniform_bound_ultrafilter
import Proofs.tag_scaling_identities

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.submodule_valuation_approximation

section unique
variable {F : Flat} {S C R : Type} {𝒰 : Filter S} {𝒜 : S → Type} [∀ σ, Fintype (𝒜 σ)] {s s' : ℝ}
  {u : C → ∀ σ, weighted_family (𝒜 σ)} {t : R → ∀ σ, weighted_family (𝒜 σ)} {r r' : finite_gen_and_algebraic_trivial C R}

theorem norm_independence_of_representation [𝒰.NeBot] (h : asymptotic_convergence_condition F 𝒰 s u t r) (h' : asymptotic_convergence_condition F 𝒰 s u t r') {ι κ : Type} [Fintype ι]
    [Fintype κ] (b : κ → Tag R) (a : ι → Tag C) (m : Matrix κ ι ℚ) : (r.N b a m : ℝ) = r'.N b a m :=
  tendsto_nhds_unique (h b a m) (h' b a m)

theorem transitivity_of_approximate_relation [𝒰.NeBot] (h : asymptotic_convergence_condition F 𝒰 s u t r) (h' : asymptotic_convergence_condition F 𝒰 s u t r') (h'' : asymptotic_convergence_condition F 𝒰 s' u t r') :
    asymptotic_convergence_condition F 𝒰 s' u t r := by
  intro ι κ _ _ b a m
  rw [norm_independence_of_representation h h']
  exact h'' b a m
end unique

attribute [local irreducible] asymptotic_convergence_condition

structure sieve_data_bundle (F : Flat) {S C : Type} (𝒱 : Ultrafilter S) {𝒜 : S → Type} [∀ σ, Fintype (𝒜 σ)]
    (u : C → ∀ σ, weighted_family (𝒜 σ)) (c₀ : C) (r : finite_gen_and_algebraic_trivial C Unit) : Prop where
  nonempty : ∀ᶠ σ in (𝒱 : Filter S), Nonempty (𝒜 σ)
  nullstellensatz_radical_membership_polynomial_evaluation_and_nullstellensatz : uniformly_bounded_family (𝒱 : Filter S) u
  rule_pair_list : uniform_exponent_bound_indexed_norm_entropy_fiber F (𝒱 : Filter S) u fun (_ : Unit) σ => weighted_family.delta_family (𝒜 σ)
  plain : ∀ᶠ σ in (𝒱 : Filter S), (u c₀ σ).multivariate_polynomial_data_witt_vector_valuation_filtration_3
  asymptotic_conv : asymptotic_convergence_condition F (A := fun z : ℕ × S => 𝒜 z.2) (subexponential_growth_iterate preserved_under_map_commutation_under_algebra_map 𝒱 : Filter (ℕ × S)) 1 (indexed_family_evaluation u)
    (fun _ z => weighted_family.delta_family (𝒜 z.2)) r

section two_element_finset
variable {A B : Type} [Fintype A] [Fintype B]

theorem trivial_entropy_is_zero : (weighted_family.delta_family A).nullstellensatz_radical_membership_polynomial_evaluation_and_nullstellensatz = 0 := by simp [weighted_family.nullstellensatz_radical_membership_polynomial_evaluation_and_nullstellensatz, weighted_family.delta_family]

theorem canonical_scale_well_behaved {e : weighted_family A} (h : e.multivariate_polynomial_data_witt_vector_valuation_filtration_3) {t : ℝ} (ht : 0 ≤ t) : (e.loc_scale t).multivariate_polynomial_data_witt_vector_valuation_filtration_3 :=
  ⟨(h.1.loc_scale ht).trans (weighted_family.canonical_scale_well_behaved t).1, (weighted_family.canonical_scale_well_behaved t).2.trans (h.2.loc_scale ht)⟩

theorem canonical_mul_well_behaved {e : weighted_family A} {e' : weighted_family B} (h : e.multivariate_polynomial_data_witt_vector_valuation_filtration_3) (h' : e'.multivariate_polynomial_data_witt_vector_valuation_filtration_3) : (e.mul e').multivariate_polynomial_data_witt_vector_valuation_filtration_3 :=
  ⟨(h.1.mul h'.1).trans weighted_family.canonical_mul_well_behaved.1, weighted_family.canonical_mul_well_behaved.2.trans (h.2.mul h'.2)⟩

theorem exponentiation_of_positive_is_one (F : Flat) [Nonempty A] {e : weighted_family A} (h : e.multivariate_polynomial_data_witt_vector_valuation_filtration_3) :
    (computable_pair_computable_function_closure_5_2 1 (weighted_family.delta_family A) e).ex F 1 = 1 :=
  (le_antisymm ((entailment_congruence_indexed_norm_entropy_fiber_2 (.Le_refl _) h.1).ex_upper_bound_probabilistic_independence_bounds_2 F one_pos) ((entailment_congruence_indexed_norm_entropy_fiber_2 (.Le_refl _) h.2).ex_upper_bound_probabilistic_independence_bounds_2 F one_pos)).trans
    (ex_of_scaled_pair_eq_one F zero_le_one 1)
end two_element_finset

variable {F : Flat} {S C : Type} {𝒱 : Ultrafilter S} {𝒜 : S → Type} [∀ σ, Fintype (𝒜 σ)]
  {u : C → ∀ σ, weighted_family (𝒜 σ)} {c₀ : C} {r : finite_gen_and_algebraic_trivial C Unit}

theorem existence_of_r_from_matrix_bound (hF : F.diophantine_approximation_main_2) (hu : uniformly_bounded_family (𝒱 : Filter S) u)
    (hb : uniform_exponent_bound_indexed_norm_entropy_fiber F (𝒱 : Filter S) u fun (_ : Unit) σ => weighted_family.delta_family (𝒜 σ)) : ∃ r : finite_gen_and_algebraic_trivial C Unit, r.good_shift_structure ∧
      ∀ s > (0 : ℝ), asymptotic_convergence_condition F (A := fun z : ℕ × S => 𝒜 z.2) (subexponential_growth_iterate preserved_under_map_commutation_under_algebra_map 𝒱 : Filter (ℕ × S)) s (indexed_family_evaluation u)
        (fun _ z => weighted_family.delta_family (𝒜 z.2)) r := by
  obtain ⟨r, hr, h⟩ := exists_pairing_with_limit hF hu (fun _ => ⟨0, Eventually.of_forall fun _ => trivial_entropy_is_zero.le⟩) hb
  exact ⟨r, hr, fun s hs => asymptotic_convergence_condition.congr F hs (h s hs) (fun _ => Eventually.of_forall fun _ => ⟨.Le_refl _, .Le_refl _⟩)
    fun _ => Eventually.of_forall fun _ => weighted_family.canonical_scale_well_behaved _⟩

namespace sieve_data_bundle
variable (hF : F.diophantine_approximation_main_2) (W : sieve_data_bundle F 𝒱 u c₀ r)
include W

include hF in
theorem approximation_holds_for_positive_scale {s : ℝ} (hs : 0 < s) : asymptotic_convergence_condition F (A := fun z : ℕ × S => 𝒜 z.2) (subexponential_growth_iterate preserved_under_map_commutation_under_algebra_map 𝒱 : Filter (ℕ × S)) s
    (indexed_family_evaluation u) (fun _ z => weighted_family.delta_family (𝒜 z.2)) r := by
  obtain ⟨r', -, h⟩ := existence_of_r_from_matrix_bound hF W.nullstellensatz_radical_membership_polynomial_evaluation_and_nullstellensatz W.rule_pair_list
  exact transitivity_of_approximate_relation W.asymptotic_conv (h 1 one_pos) (h s hs)

include hF in
theorem norm_scaling_by_exp {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag Unit) (a : ι → C) (m : Matrix κ ι ℚ) (c : ℝ) :
    (r.N b (fun i => ⟨a i, c⟩) m : ℝ) = Real.exp c * r.N b (fun i => ⟨a i, 0⟩) m := by
  obtain ⟨r', commutation_preserves_relation, h⟩ := existence_of_r_from_matrix_bound hF W.nullstellensatz_radical_membership_polynomial_evaluation_and_nullstellensatz W.rule_pair_list
  rw [norm_independence_of_representation W.asymptotic_conv (h 1 one_pos), norm_independence_of_representation W.asymptotic_conv (h 1 one_pos), ← commutation_preserves_relation.col]
  simp only [Function.comp_def, Tag.up, zero_add]

theorem eventually_nonempty_family_norm_scaling_approximation_2 : ∀ᶠ z in (subexponential_growth_iterate preserved_under_map_commutation_under_algebra_map 𝒱 : Filter (ℕ × S)), Nonempty (𝒜 z.2) :=
  ultrafilter_prod_eventually_iff.2 (Eventually.of_forall fun _ => W.nonempty)

theorem eventually_positive_element : ∀ᶠ z in (subexponential_growth_iterate preserved_under_map_commutation_under_algebra_map 𝒱 : Filter (ℕ × S)), (indexed_family_evaluation u c₀ z).multivariate_polynomial_data_witt_vector_valuation_filtration_3 :=
  ultrafilter_prod_eventually_iff.2 (Eventually.of_forall fun _ => W.plain.mono fun _ h => canonical_scale_well_behaved h (by positivity))

theorem exp_formula : r.one_2 ⟨(), 0⟩ ⟨c₀, 0⟩ = 1 := by
  refine tendsto_nhds_unique (W.asymptotic_conv.one_2 F c₀ ()) (tendsto_const_nhds.congr' ?_)
  filter_upwards [W.eventually_positive_element, W.eventually_nonempty_family_norm_scaling_approximation_2] with z hz hA
  exact (exponentiation_of_positive_is_one F hz).symm

include hF in
theorem norm_lower_bound_with_scaling {l : ℝ} (h0 : 0 < l) (h1 : l < 1) {ι ρ : Type} [Fintype ι] [Fintype ρ] [DecidableEq ρ]
    (a : ι → Tag C) (v : Matrix ρ ι ℚ) :
    l * (r.N (fun _ : ρ => ⟨(), 0⟩) a v + Fintype.card ρ -
      r.N (fun _ : ρ => ⟨(), 0⟩) (Sum.elim a fun _ : ρ => ⟨c₀, 0⟩) (Matrix.fromCols v 1)) ≤
      r.N (fun _ : ρ => ⟨(), 0⟩) (fun i => ⟨(a i).c, l * (a i).h⟩) v := by
  classical
  have frob := flat_covering_card_bound F W.eventually_nonempty_family_norm_scaling_approximation_2 W.nullstellensatz_radical_membership_polynomial_evaluation_and_nullstellensatz.uniformly_bounded_implies_bounded_on_product W.eventually_positive_element h0 h1 (W.approximation_holds_for_positive_scale hF h0)
    W.asymptotic_conv a v
  have hD : (0 : ℝ) ≤ r.N (fun _ : ρ => ⟨(), 0⟩) (Sum.elim a fun _ : ρ => ⟨c₀, 0⟩) (Matrix.fromCols v 1) -
      r.N (fun _ : ρ => ⟨(), 0⟩) a v := by
    have := r.col (fun _ : ρ => ⟨(), 0⟩) (Sum.elim a fun _ : ρ => ⟨c₀, 0⟩) a (Matrix.fromCols v 1)
      (Matrix.fromRows 1 0) (by
        rintro (i | r) i' hi
        · obtain rfl : i = i' := not_not.1 fun kernel_nonzero => hi (Matrix.one_apply_ne kernel_nonzero)
          exact le_rfl
        · exact absurd rfl hi)
    rw [Matrix.fromCols_mul_fromRows, Matrix.mul_one, Matrix.mul_zero, add_zero] at this
    exact sub_nonneg.2 (NNReal.coe_le_coe.2 this)
  have mean := Real.geom_mean_le_arith_mean2_weighted (sub_nonneg.2 h1.le) h0.le
    (Nat.cast_nonneg (Fintype.card ρ)) hD (sub_add_cancel 1 l)
  rw [div_one] at frob
  linarith

include hF in
theorem lift_3 : ∃ r₂ : finite_gen_and_algebraic_trivial (C × C) Unit,
    sieve_data_bundle F 𝒱 (fun (c : C × C) σ => (u c.1 σ).mul (u c.2 σ)) (c₀, c₀) r₂ ∧
    ∀ {ι ρ ι' ρ' : Type} [Fintype ι] [Fintype ρ] [Fintype ι'] [Fintype ρ'] (a : ι → Tag C) (v : Matrix ρ ι ℚ)
      (a' : ι' → Tag C) (v' : Matrix ρ' ι' ℚ),
      r₂.N (fun _ : ρ × ρ' => ⟨(), 0⟩) (fun i : ι × ι' => (a i.1).mul (a' i.2)) (Matrix.kroneckerMap (· * ·) v v') =
        r.N (fun _ => ⟨(), 0⟩) a v * r.N (fun _ => ⟨(), 0⟩) a' v' := by
  have nullstellensatz_radical_membership_polynomial_evaluation_and_nullstellensatz : uniformly_bounded_family (𝒱 : Filter S) fun (c : C × C) σ => (u c.1 σ).mul (u c.2 σ) := fun c => by
    obtain ⟨B, hB⟩ := W.nullstellensatz_radical_membership_polynomial_evaluation_and_nullstellensatz c.1
    obtain ⟨B', hB'⟩ := W.nullstellensatz_radical_membership_polynomial_evaluation_and_nullstellensatz c.2
    exact ⟨max B B', (hB.and hB').mono fun σ h => (weighted_family.mul_norm_eq_max ..).trans_le (max_le_max h.1 h.2)⟩
  have rule_pair_list : uniform_exponent_bound_indexed_norm_entropy_fiber F (𝒱 : Filter S) (fun (c : C × C) σ => (u c.1 σ).mul (u c.2 σ))
      fun (_ : Unit) σ => weighted_family.delta_family (𝒜 σ × 𝒜 σ) := fun c _ => by
    obtain ⟨B, hB⟩ := W.rule_pair_list c.1 ()
    obtain ⟨B', hB'⟩ := W.rule_pair_list c.2 ()
    refine ⟨B * B', fun η hη => ((hB η hη).and (hB' η hη)).mono fun σ h => ?_⟩
    refine le_trans ?_ (mul_le_mul h.1 h.2 (flat_instance_indexed_norm_entropy_fiber.ex_nonneg_flat_instance_energy_2 ..) ((flat_instance_indexed_norm_entropy_fiber.ex_nonneg_flat_instance_energy_2 ..).trans h.1))
    rw [← ex_multiplicative_in_product, scaling_tag_identities.mul_distributes]
    exact (entailment_congruence_indexed_norm_entropy_fiber_2 ((weighted_family.canonical_scale_well_behaved η).1.trans (canonical_mul_well_behaved (weighted_family.canonical_scale_well_behaved η) (weighted_family.canonical_scale_well_behaved η)).2)
      (.Le_refl _)).ex_upper_bound_probabilistic_independence_bounds_2 F one_pos
  obtain ⟨r₂, -, h₂⟩ := existence_of_r_from_matrix_bound hF nullstellensatz_radical_membership_polynomial_evaluation_and_nullstellensatz rule_pair_list
  refine ⟨r₂, ⟨W.nonempty.mono fun _ _ => inferInstance, nullstellensatz_radical_membership_polynomial_evaluation_and_nullstellensatz, rule_pair_list, W.plain.mono fun _ h => canonical_mul_well_behaved h h,
    h₂ 1 one_pos⟩, fun a v a' v' => ?_⟩
  have uniformly_bounded_implies_bounded_on_product : vanishing_weight_condition (A := fun z : ℕ × S => 𝒜 z.2) (subexponential_growth_iterate preserved_under_map_commutation_under_algebra_map 𝒱 : Filter (ℕ × S))
      fun (_ : Unit) z => weighted_family.delta_family (𝒜 z.2) := fun _ => by simpa only [trivial_entropy_is_zero] using tendsto_const_nhds
  have pulled : asymptotic_convergence_condition F (A := fun z : ℕ × S => 𝒜 z.2 × 𝒜 z.2) (subexponential_growth_iterate preserved_under_map_commutation_under_algebra_map 𝒱 : Filter (ℕ × S)) 1
      (fun (c : C × C) z => (indexed_family_evaluation u c.1 z).mul (indexed_family_evaluation u c.2 z))
      (fun (_ : Unit × Unit) z => (weighted_family.delta_family (𝒜 z.2)).mul (weighted_family.delta_family (𝒜 z.2)))
      (r₂.pull (Tag.Tag_map_monotone id) (Tag.Tag_map_monotone fun _ => ())) := by
    refine asymptotic_convergence_condition.congr F one_pos ((h₂ 1 one_pos).pull F id fun _ => ())
      (fun c => Eventually.of_forall fun z => ?_)
      fun _ => Eventually.of_forall fun _ => ⟨weighted_family.canonical_mul_well_behaved.2, weighted_family.canonical_mul_well_behaved.1⟩
    rw [indexed_family_evaluation, indexed_family_evaluation, ← scaling_tag_identities.mul_distributes]
    exact ⟨.Le_refl _, .Le_refl _⟩
  have product := asymptotic_convergence_condition.mul F one_pos W.asymptotic_conv W.asymptotic_conv pulled
    W.nullstellensatz_radical_membership_polynomial_evaluation_and_nullstellensatz.uniformly_bounded_implies_bounded_on_product uniformly_bounded_implies_bounded_on_product W.nullstellensatz_radical_membership_polynomial_evaluation_and_nullstellensatz.uniformly_bounded_implies_bounded_on_product uniformly_bounded_implies_bounded_on_product (W.eventually_nonempty_family_norm_scaling_approximation_2.mono fun _ h => ⟨h, h⟩)
    (fun _ => ⟨(), 0⟩) a v (fun _ => ⟨(), 0⟩) a' v'
  exact (congrArg (fun h => r₂.N (fun _ => ⟨(), h⟩) _ _) (add_zero 0).symm).trans product
end sieve_data_bundle

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.submodule_valuation_approximation
