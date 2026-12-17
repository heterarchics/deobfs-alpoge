module

public import Proofs.equivalence_morphism_height
import Proofs.one_point_approximation_construction
import Proofs.orthogonal_map_distance
import Proofs.isometry_action_invariance

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.approximation_relation_fundamental
open normed_smul_metric_space katet_metric_space
open matrix_step_filtration_foundations
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M N : finite_strict_complete_distance.{0} K} {a : group_action_on_matroid (eventually_basis_fixing_subgroup p) M} {b : group_action_on_matroid (eventually_basis_fixing_subgroup p) N}
open full_equivalence_data one_point_action_gl_transform shifted_map_pairing_identities
variable {ι : Type} (𝒢 : ι → full_equivalence_data a) {X : full_equivalence_data a}
structure step_idempotent_structure {η ε : ℝ} (Φ : approximation_structure_probabilistic_independence_bounds X η) (Φ' : approximation_structure_probabilistic_independence_bounds X ε) (D : finite_strict_complete_distance.chain_transfer_class M M) : Prop where
  H₀ : Φ'.H₀ = D.to_module_map Φ.H₀
  fix : ∀ x, (∀ i, (𝒢 i).pairwise_condition_abbreviation 0 x) → D.to_module_map x = x
  u_range_countable : ∀ δ, Φ.filter_structure_shift_lift_convexity δ → Φ'.filter_structure_shift_lift_convexity δ
variable {𝒢}
namespace step_idempotent_structure
variable {η η' ε : ℝ} {Φ : approximation_structure_probabilistic_independence_bounds X η} {Φ₁ : approximation_structure_probabilistic_independence_bounds X η'} {Φ' : approximation_structure_probabilistic_independence_bounds X ε} {D D' : finite_strict_complete_distance.chain_transfer_class M M}
theorem identity_2 (Φ : approximation_structure_probabilistic_independence_bounds X η) : step_idempotent_structure 𝒢 Φ Φ (equivariant_morphism_structure.identity_2 a).map_gen_x.tochain_transfer_class :=
  ⟨rfl, fun _ _ => rfl, fun _ => id⟩
theorem trans (h : step_idempotent_structure 𝒢 Φ Φ₁ D) (h' : step_idempotent_structure 𝒢 Φ₁ Φ' D') : step_idempotent_structure 𝒢 Φ Φ' (D'.comp D) where
  H₀ := by rw [h'.H₀, h.H₀]; rfl
  fix x hx := by rw [finite_strict_complete_distance.chain_transfer_class.comp_coe_x, h.fix x hx, h'.fix x hx]
  u_range_countable δ hs := h'.u_range_countable δ (h.u_range_countable δ hs)
variable (h : step_idempotent_structure 𝒢 Φ Φ' D)
include h
theorem determinant_increases_distance {x : M.F} (hx : ∀ i, (𝒢 i).pairwise_condition_abbreviation 0 x) (y : M.F) : fin_sum_inclusion y x ≤ fin_sum_inclusion (D.to_module_map y) x := by
  simpa only [h.fix x hx] using inverse_isometry_distance_increases D y x
theorem approximation_H0_inequality {x x' : M.F} (hx : ∀ i, (𝒢 i).pairwise_condition_abbreviation 0 x ∧ (𝒢 i).pairwise_condition_abbreviation 0 x') :
    codimension_irreducible_component_dimension_3 x x' Φ'.H₀ ≤ codimension_irreducible_component_dimension_3 x x' Φ.H₀ := by
  rw [codimension_irreducible_component_dimension_3, codimension_irreducible_component_dimension_3, h.H₀]
  linarith [h.determinant_increases_distance (fun i => (hx i).1) Φ.H₀, h.determinant_increases_distance (fun i => (hx i).2) Φ.H₀]
theorem sig (hc : ∀ i, all_four_evals_vanish X (𝒢 i)) (hV : codimension_irreducible_component_dimension_3 X.V X.V' Φ.H₀ ≤ 0) :
    Φ'.sig = D.to_module_map Φ.sig := by
  have perm_invariant_family_pointwise : D.to_module_map X.V' = X.V' := h.fix _ fun i => (membership_of_V (hc i)).2
  have h₁ := h.determinant_increases_distance (fun i => (membership_of_V (hc i)).1) Φ.H₀
  have h₂ := X.V_V_prime_orthogonal.determinant_increases_distance (D.to_module_map Φ.H₀)
  rw [approximation_structure_probabilistic_independence_bounds.sig, approximation_structure_probabilistic_independence_bounds.sig, h.H₀, inverse_isometry_additive_under_condition D, inverse_isometry_preserves_smul, perm_invariant_family_pointwise]
  rw [inverse_isometry_preserves_smul, perm_invariant_family_pointwise, inner_smul_right_normed_cone_structure, inner_smul_right_normed_cone_structure]
  rw [codimension_irreducible_component_dimension_3] at hV
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
end step_idempotent_structure
variable [IsAlgClosed K] (hM : M.lift_sum_formula = 1) (hc : ∀ i, all_four_evals_vanish X (𝒢 i))
include hM hc
theorem approximation_single_index (i : ι) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) : ∃ η > 0, ∀ Φ : approximation_structure_probabilistic_independence_bounds X η,
    ∃ (Φ' : approximation_structure_probabilistic_independence_bounds X ε) (D : finite_strict_complete_distance.chain_transfer_class M M),
      step_idempotent_structure 𝒢 Φ Φ' D ∧ codimension_irreducible_component_dimension_3 ((𝒢 i).f 0) ((𝒢 i).h 0) Φ'.H₀ ≤ δ := by
  obtain ⟨η, hη, cut⟩ := approximation_structure_probabilistic_independence_bounds.exists_approximation_with_small_disagreement hM X hε
  have hB : 0 < p_adic_norm_formula X.compose_with_map + η + 1 := by linarith [norm_nonneg_normed_cone_structure_3 X.compose_with_map]
  have lim := (step_function_structure_entropy_decomposition_determinant.shift_approximates_x ((𝒢 i).f 0)).add ((tendsto_pow_atTop_atTop_of_one_lt
    (Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt)).const_div_atTop (2 : ℝ))
  rw [add_zero] at lim
  obtain ⟨n, hn⟩ := (lim.eventually (eventually_le_nhds (div_pos (half_pos hδ) hB))).exists
  have submodule_family_from_aux := approximation_data_exists_one_point_action_gl_transform hM (𝒢 i) n (θ := 0) (by simp) n
  generalize choose_valuation_data p (𝒢 i).weight_inverse_exists n 0 n = c at submodule_family_from_aux
  refine ⟨η, hη, fun Φ => ?_⟩
  obtain ⟨Φ', hH, hs⟩ := cut Φ _ submodule_family_from_aux.inv fun k hk => by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hk with rfl | rfl
    exacts [⟨submodule_family_from_aux.transitive_via _ (hc i).1, submodule_family_from_aux.transitive_via _ (hc i).2.1⟩,
      ⟨submodule_family_from_aux.transitive_via _ (hc i).2.2.1, submodule_family_from_aux.transitive_via _ (hc i).2.2.2⟩]
  have e₀ : Φ'.H₀ = _ := hH (e p 0)
  refine ⟨Φ', _, ⟨e₀, fun x hx => projection_fixes_agreement_point _ (submodule_family_from_aux.transitive_via x (hx i)), hs⟩, ?_⟩
  have key := mul_le_mul hn (show p_adic_norm_formula Φ.H₀ ≤ p_adic_norm_formula X.compose_with_map + η + 1 by linarith [h0_height_bound Φ])
    (norm_nonneg_normed_cone_structure_3 _) (div_pos (half_pos hδ) hB).le
  rw [div_mul_cancel₀ _ hB.ne'] at key
  rw [e₀]
  refine (submodule_family_from_aux.approximation_H0_inequality (y := c.map_gen_x.to_module_map Φ.H₀) fun _ => c.comap_unit_satisfies_pairing _).trans ?_
  rw [inverse_isometry_preserves_norm]
  linarith
theorem approximation_finite_set (h : ∀ i k, all_four_evals_vanish (𝒢 i) (𝒢 k)) {δ : ℝ} (hδ : 0 < δ) (s : Finset ι) {ε : ℝ}
    (hε : 0 < ε) : ∃ η > 0, ∀ Φ : approximation_structure_probabilistic_independence_bounds X η, ∃ (Φ' : approximation_structure_probabilistic_independence_bounds X ε) (D : finite_strict_complete_distance.chain_transfer_class M M), step_idempotent_structure 𝒢 Φ Φ' D ∧
      ∀ i ∈ s, codimension_irreducible_component_dimension_3 ((𝒢 i).f 0) ((𝒢 i).h 0) Φ'.H₀ ≤ δ := by
  classical
  induction s using Finset.induction_on generalizing ε with
  | empty => exact ⟨ε, hε, fun Φ => ⟨Φ, _, step_idempotent_structure.identity_2 Φ, by simp⟩⟩
  | @insert i s _ ih =>
    obtain ⟨η₁, hη₁, one⟩ := approximation_single_index hM hc i hε hδ
    obtain ⟨η, hη, linear_functional_nonneg_on_metrics⟩ := ih hη₁
    refine ⟨η, hη, fun Φ => ?_⟩
    obtain ⟨Φ₁, D, hD, hs⟩ := linear_functional_nonneg_on_metrics Φ
    obtain ⟨Φ', D', hD', hi⟩ := one Φ₁
    refine ⟨Φ', _, hD.trans hD', (Finset.forall_mem_insert _ _ _).2 ⟨hi, fun k hk => ?_⟩⟩
    exact (hD'.approximation_H0_inequality fun m => ⟨(h k m).1, (h k m).2.1⟩).trans (hs k hk)
end entropy_decomposition_determinant.probabilistic_independence_bounds.approximation_relation_fundamental
