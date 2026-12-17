module

public import Proofs.approximation_relation_preservation
import Proofs.one_point_approximation
import Proofs.shifted_proximity_bounds
import Proofs.spectral_sum_isometry

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.approximation_relation_fundamental
open normed_smul_metric_space katet_metric_space
open matrix_step_filtration_foundations
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M N : finite_strict_complete_distance.{0} K} {a : group_action_on_matroid (eventually_basis_fixing_subgroup p) M} {b : group_action_on_matroid (eventually_basis_fixing_subgroup p) N}
open full_equivalence_data one_point_action_gl_transform shifted_map_pairing_identities
variable {ι : Type} (𝒢 : ι → full_equivalence_data a) {X : full_equivalence_data a}

structure step_idempotent_structure {η ε : ℝ} (Φ : approximation_structure_probabilistic_independence_bounds X η) (Φ' : approximation_structure_probabilistic_independence_bounds X ε) (D : finite_strict_complete_distance.submodule_morphism M M) : Prop where
  H₀ : Φ'.H₀ = D.to_module_map Φ.H₀
  fix : ∀ x, (∀ i, (𝒢 i).pairwise_condition_abbreviation 0 x) → D.to_module_map x = x
  E_element_sum_zero : ∀ δ, Φ.filter_structure_shift_lift_convexity δ → Φ'.filter_structure_shift_lift_convexity δ
variable {𝒢}
namespace step_idempotent_structure
variable {η η' ε : ℝ} {Φ : approximation_structure_probabilistic_independence_bounds X η} {Φ₁ : approximation_structure_probabilistic_independence_bounds X η'} {Φ' : approximation_structure_probabilistic_independence_bounds X ε} {D D' : finite_strict_complete_distance.submodule_morphism M M}
theorem Le_refl (Φ : approximation_structure_probabilistic_independence_bounds X η) : step_idempotent_structure 𝒢 Φ Φ (group_compatible_matroid_morphism.Le_refl a).map_gen_x.tosubmodule_morphism := ⟨rfl, fun _ _ => rfl, fun _ h => h⟩
theorem trans (h : step_idempotent_structure 𝒢 Φ Φ₁ D) (h' : step_idempotent_structure 𝒢 Φ₁ Φ' D') : step_idempotent_structure 𝒢 Φ Φ' (D'.comp D) where
  H₀ := by rw [h'.H₀, h.H₀, finite_strict_complete_distance.submodule_morphism.comp_coe_2]
  fix x hx := by rw [finite_strict_complete_distance.submodule_morphism.comp_coe_2, h.fix x hx, h'.fix x hx]
  E_element_sum_zero δ hδ := h'.E_element_sum_zero δ (h.E_element_sum_zero δ hδ)
variable (h : step_idempotent_structure 𝒢 Φ Φ' D)
include h
theorem mirror_inner_product_nonpos {x : M.F} (hx : ∀ i, (𝒢 i).pairwise_condition_abbreviation 0 x) (y : M.F) : inner_product_def y x ≤ inner_product_def (D.to_module_map y) x := by
  simpa only [h.fix x hx] using distance_increases_under_map_probabilistic_independence_bounds D y x
theorem convexity_inequality {x x' : M.F} (hx : ∀ i, (𝒢 i).pairwise_condition_abbreviation 0 x ∧ (𝒢 i).pairwise_condition_abbreviation 0 x') :
    codimension_irreducible_component_dimension_3 x x' Φ'.H₀ ≤ codimension_irreducible_component_dimension_3 x x' Φ.H₀ := by
  rw [codimension_irreducible_component_dimension_3, codimension_irreducible_component_dimension_3, h.H₀]
  linarith [h.mirror_inner_product_nonpos (fun i => (hx i).1) Φ.H₀, h.mirror_inner_product_nonpos (fun i => (hx i).2) Φ.H₀]
theorem sig (hc : ∀ i, all_four_evals_vanish X (𝒢 i)) (hV : codimension_irreducible_component_dimension_3 X.V X.V' Φ.H₀ ≤ 0) : Φ'.sig = D.to_module_map Φ.sig := by
  have V := h.fix X.V fun i => (V_membership (hc i)).1
  have V' := h.fix X.V' fun i => (V_membership (hc i)).2
  have eval_with_bound := triple_relation_preservation D (by rw [V, V']; exact X.v_and_v_prime_orthogonal) (X.v_and_v_prime_orthogonal.zeta_map_compl_le_sup (neg_nonpos.1 hV))
  rw [approximation_structure_probabilistic_independence_bounds.sig, approximation_structure_probabilistic_independence_bounds.sig, d_map_add D (by rw [d_map_smul, bregman_smul_right, bregman_smul_right, eval_with_bound.2.2]), d_map_smul, V',
    h.H₀]
end step_idempotent_structure

variable [IsAlgClosed K] (hM : M.top_val = 1) (hc : ∀ i, all_four_evals_vanish X (𝒢 i))
include hM hc
theorem approximation_existence_single (i : ι) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) : ∃ η > 0, ∀ Φ : approximation_structure_probabilistic_independence_bounds X η,
    ∃ (Φ' : approximation_structure_probabilistic_independence_bounds X ε) (D : finite_strict_complete_distance.submodule_morphism M M), step_idempotent_structure 𝒢 Φ Φ' D ∧ codimension_irreducible_component_dimension_3 ((𝒢 i).f 0) ((𝒢 i).h 0) Φ'.H₀ ≤ δ := by
  obtain ⟨η, hη, cut⟩ := approximation_structure_probabilistic_independence_bounds.existence_delta_D_K hM X hε
  obtain ⟨κ, small, hκ⟩ := ((continuous_vanishes_near_zero (E := fun κ => 2 * κ * (hermitian_norm X.compose_with_map + ε)) (by fun_prop) (by simp)
    hδ).and self_mem_nhdsWithin).exists
  have hκ : 0 < κ := hκ
  have digit_weight : Tendsto (fun j : ℕ => 2 / (p : ℝ) ^ j) atTop (𝓝 0) :=
    (tendsto_pow_atTop_atTop_of_one_lt (Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt)).const_div_atTop 2
  obtain ⟨j, hj⟩ := (digit_weight.eventually (eventually_le_nhds (half_pos hκ))).exists
  obtain ⟨ϱ, h_kernel_cond⟩ := ((step_function_structure_entropy_decomposition_determinant.truncation_converges_orthogonal_pair_lattice_steps ((𝒢 i).f 0)).eventually (eventually_le_nhds (half_pos hκ))).exists
  have submodule_family_from_aux := approximation_exists_one_point_action_gl_transform hM (𝒢 i) j (θ := 0) ⟨le_rfl, zero_lt_one⟩ ϱ
  set c := choose_valuation_data p (𝒢 i).H_dominates_image j 0 ϱ
  refine ⟨η, hη, fun Φ => ?_⟩
  obtain ⟨Φ', hH, E_element_sum_zero⟩ := cut Φ c submodule_family_from_aux.inv fun n _ =>
    ⟨submodule_family_from_aux.lift_preserves _ (component_membership (hc i) n).1, submodule_family_from_aux.lift_preserves _ (component_membership (hc i) n).2⟩
  refine ⟨Φ', c.map_gen_x, ⟨hH _, fun x hx => stabilizer_fixes_point c (submodule_family_from_aux.lift_preserves x (hx i)), E_element_sum_zero⟩, ?_⟩
  have eval_with_bound : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate c.z c.z' Φ'.H₀ := by
    rw [approximation_structure_probabilistic_independence_bounds.H₀, hH]
    exact fun _ => c.comap_unit_satisfies_pairing _
  refine (submodule_family_from_aux.convexity_inequality eval_with_bound).trans (le_trans ?_ small)
  gcongr
  · exact sup_det_nonneg _
  · linarith
  · exact H0_norm_bound Φ'
theorem approximation_existence_finite (h : ∀ i k, all_four_evals_vanish (𝒢 i) (𝒢 k)) {δ : ℝ} (hδ : 0 < δ) (s : Finset ι) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ Φ : approximation_structure_probabilistic_independence_bounds X η, ∃ (Φ' : approximation_structure_probabilistic_independence_bounds X ε) (D : finite_strict_complete_distance.submodule_morphism M M), step_idempotent_structure 𝒢 Φ Φ' D ∧
      ∀ i ∈ s, codimension_irreducible_component_dimension_3 ((𝒢 i).f 0) ((𝒢 i).h 0) Φ'.H₀ ≤ δ := by
  induction s using Finset.cons_induction generalizing ε with
  | empty => exact ⟨ε, hε, fun Φ => ⟨Φ, _, .Le_refl Φ, by simp⟩⟩
  | cons i s _ ih =>
    obtain ⟨η₁, hη₁, last⟩ := approximation_existence_single hM hc i hε hδ
    obtain ⟨η, hη, first⟩ := ih hη₁
    refine ⟨η, hη, fun Φ => ?_⟩
    obtain ⟨Φ₁, D, cut, small⟩ := first Φ
    obtain ⟨Φ', D', h_valuation_bound_20, valuation_bound_via_invertible_matrix⟩ := last Φ₁
    refine ⟨Φ', _, cut.trans h_valuation_bound_20, (Finset.forall_mem_cons _ _).2 ⟨valuation_bound_via_invertible_matrix, fun k hk => ?_⟩⟩
    exact (h_valuation_bound_20.convexity_inequality fun m => component_membership (h k m) 0).trans (small k hk)

end entropy_decomposition_determinant.probabilistic_independence_bounds.approximation_relation_fundamental
