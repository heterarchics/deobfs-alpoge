module
public import Proofs.cone_mollifier_construction
public import Proofs.cone_basis_existence
public import Proofs.dense_orbit_bracket_invariance
public import Proofs.gaussian_factor_summation
public import Proofs.convex_finsum_properties
public import Proofs.shifted_distance_inner_product
public import Proofs.equidistribution_finsupp_span
public import Proofs.spectral_lift_constructions_2
public import Proofs.independence_factorization
public import Proofs.independent_family_properties

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve.convolution_product_pairing
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space katet_metric_space dense_module_embedding

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] (D : dense_data_structure W) {n : ℕ}


theorem convolution_shift_invariance_convolution_product_pairing {e f : saturation_set → ZMod p} (he : proper_analytic_action_data (pair_height_add e f)) {κ : ZMod p} (hκ : κ ≠ 0) {β : ℝ → ℝ≥0}
    (hβ : measurable_bdd_above_on_Ico p β) :
    D.convolution_decomposition_under_partition β e ⊞₂ D.convolution_decomposition_under_partition β f = D.convolution_decomposition_under_partition β (fun ω => e ω + κ * f ω) ⊞₂ D.convolution_decomposition_under_partition β f ∧
      D.convolution_decomposition_under_partition β e ⊞₂ D.convolution_decomposition_under_partition β (fun ω => e ω + κ * f ω) = D.convolution_decomposition_under_partition β e ⊞₂ D.convolution_decomposition_under_partition β f := by
  obtain ⟨B, -, hF⟩ := additive_combinatorics_sieve.Cone.cone_basis_existence.cone_basis_existence_2 D he
  have opaque_X_property_from_group_data : ∀ s : OnePoint (ZMod p), mem_support_pair p 2 (one_point_to_finsupp s) := by
    intro s l hl
    rw [Finset.mem_range]
    by_contra linear_le_tower
    have h0 : (0 : ℕ) ≠ l := by omega
    have h1 : (1 : ℕ) ≠ l := by omega
    apply Finsupp.mem_support_iff.1 hl
    induction s using OnePoint.rec with
    | infty => simp [one_point_to_finsupp, entropy_decomposition_determinant.probabilistic_independence_bounds.e, h1]
    | coe s => simp [one_point_to_finsupp, entropy_decomposition_determinant.probabilistic_independence_bounds.e, h0, h1]
  have h_linear_map : ∀ s, lipschitz_homomorphism_fiber_function.linear_combination_of_evaluations B β s =
      D.convolution_decomposition_under_partition β (fun ω => ∑ α : Fin 2, (one_point_to_finsupp s) α * (![e, f] : Fin 2 → saturation_set → ZMod p) α ω) :=
    fun s => hF β (one_point_to_finsupp s) hβ (one_point_embedding_nonzero s) (opaque_X_property_from_group_data s)
  have p_adic_prime_nonzero : lipschitz_homomorphism_fiber_function.linear_combination_of_evaluations B β ((0 : ZMod p) : OnePoint (ZMod p)) = D.convolution_decomposition_under_partition β e := by
    rw [h_linear_map]; congr 1; funext ω; simp [one_point_to_finsupp, entropy_decomposition_determinant.probabilistic_independence_bounds.e, Fin.sum_univ_two]
  have h_kappa_le_g : lipschitz_homomorphism_fiber_function.linear_combination_of_evaluations B β (κ : OnePoint (ZMod p)) = D.convolution_decomposition_under_partition β (fun ω => e ω + κ * f ω) := by
    rw [h_linear_map]; congr 1; funext ω; simp [one_point_to_finsupp, entropy_decomposition_determinant.probabilistic_independence_bounds.e, Fin.sum_univ_two]
  have not_dvd_eight : lipschitz_homomorphism_fiber_function.linear_combination_of_evaluations B β OnePoint.infty = D.convolution_decomposition_under_partition β f := by
    rw [h_linear_map]; congr 1; funext ω; simp [one_point_to_finsupp, entropy_decomposition_determinant.probabilistic_independence_bounds.e, Fin.sum_univ_two]
  have n0 : ((0 : ZMod p) : OnePoint (ZMod p)) ≠ OnePoint.infty := OnePoint.coe_ne_infty _
  have h_nonneg_n_kappa : (κ : OnePoint (ZMod p)) ≠ OnePoint.infty := OnePoint.coe_ne_infty _
  have zero_ne_kappa : ((0 : ZMod p) : OnePoint (ZMod p)) ≠ (κ : OnePoint (ZMod p)) := by
    rw [Ne, OnePoint.coe_eq_coe]; exact fun h => hκ h.symm
  have v1 := (lipschitz_homomorphism_fiber_function.v_vprime_decomposition_lipschitz_homomorphism_fiber_function B hβ n0).1
  have v2 := (lipschitz_homomorphism_fiber_function.v_vprime_decomposition_lipschitz_homomorphism_fiber_function B hβ h_nonneg_n_kappa).1
  have v3 := (lipschitz_homomorphism_fiber_function.v_vprime_decomposition_lipschitz_homomorphism_fiber_function B hβ zero_ne_kappa).1
  rw [p_adic_prime_nonzero, not_dvd_eight] at v1
  rw [h_kappa_le_g, not_dvd_eight] at v2
  rw [p_adic_prime_nonzero, h_kappa_le_g] at v3
  exact ⟨v1.symm.trans v2, v3.symm.trans v1⟩

section Sums

variable {K : Set W.M.F} {u v : ℕ → saturation_set → ZMod p}

omit [W.IsDense] in
theorem product_in_convex_set (hK : convex_hull_like_set K) (hm : ∀ i < n, ∀ γ, measurable_bdd_above_on_Ico p γ → D.convolution_decomposition_under_partition γ (u i) ∈ K) {β : ℕ → ℝ → ℝ≥0}
    (hβ : ∀ i, measurable_bdd_above_on_Ico p (β i)) : (span_of_finset_pairwise (Finset.range n) fun i => D.convolution_decomposition_under_partition (β i) (u i)) ∈ K :=
  (convex_finset_sum_and_digit_independence.cone_mem_cone hK).span_of_finset_pairwise fun i hi => hm i (Finset.mem_range.1 hi) _ (hβ i)

theorem bind_add_distributive (hK : convex_hull_like_set K) (hm : ∀ i < n, ∀ γ, measurable_bdd_above_on_Ico p γ → D.convolution_decomposition_under_partition γ (u i) ∈ K)
    (hu : ∀ i < n, proper_analytic_action_data (u i)) {β β' : ℕ → ℝ → ℝ≥0} (hβ : ∀ i, measurable_bdd_above_on_Ico p (β i)) (hβ' : ∀ i, measurable_bdd_above_on_Ico p (β' i)) :
    (span_of_finset_pairwise (Finset.range n) fun i => D.convolution_decomposition_under_partition (β i + β' i) (u i)) =
      (span_of_finset_pairwise (Finset.range n) fun i => D.convolution_decomposition_under_partition (β i) (u i)) ⊞₂ span_of_finset_pairwise (Finset.range n) fun i => D.convolution_decomposition_under_partition (β' i) (u i) := by
  rw [← convex_finset_sum_and_digit_independence.finset_sum_distributes_over_binary_op hK (fun i hi => hm i (Finset.mem_range.1 hi) _ (hβ i))
    (fun i hi => hm i (Finset.mem_range.1 hi) _ (hβ' i))]
  exact convex_finset_sum_and_digit_independence.finite_sum_congruence_scaled_grid_lattice_3 fun i hi => D.add (hβ i) (hβ' i) (hu i (Finset.mem_range.1 hi))

omit [W.IsDense] in
theorem mixed_product_convolution (hK : convex_hull_like_set K) (hm : ∀ i < n, ∀ γ, measurable_bdd_above_on_Ico p γ → D.convolution_decomposition_under_partition γ (u i) ∈ K)
    (hm' : ∀ i < n, ∀ γ, measurable_bdd_above_on_Ico p γ → D.convolution_decomposition_under_partition γ (v i) ∈ K) {β β' : ℕ → ℝ → ℝ≥0} (hβ : ∀ i, measurable_bdd_above_on_Ico p (β i))
    (hβ' : ∀ i, measurable_bdd_above_on_Ico p (β' i)) :
    (span_of_finset_pairwise (Finset.range n) fun i => D.convolution_decomposition_under_partition (β i) (u i) ⊞₂ D.convolution_decomposition_under_partition (β' i) (v i)) =
      (span_of_finset_pairwise (Finset.range n) fun i => D.convolution_decomposition_under_partition (β i) (u i)) ⊞₂ span_of_finset_pairwise (Finset.range n) fun i => D.convolution_decomposition_under_partition (β' i) (v i) :=
  convex_finset_sum_and_digit_independence.finset_sum_distributes_over_binary_op hK (fun i hi => hm i (Finset.mem_range.1 hi) _ (hβ i))
    (fun i hi => hm' i (Finset.mem_range.1 hi) _ (hβ' i))

omit [W.IsDense] in
theorem cross_pairing_expansion (hK : convex_hull_like_set K) (hm : ∀ i < n, ∀ γ, measurable_bdd_above_on_Ico p γ → D.convolution_decomposition_under_partition γ (u i) ∈ K)
    (hm' : ∀ i < n, ∀ γ, measurable_bdd_above_on_Ico p γ → D.convolution_decomposition_under_partition γ (v i) ∈ K) {β β' : ℕ → ℝ → ℝ≥0} (hβ : ∀ i, measurable_bdd_above_on_Ico p (β i))
    (hβ' : ∀ i, measurable_bdd_above_on_Ico p (β' i)) :
    fin_sum_inclusion (span_of_finset_pairwise (Finset.range n) fun i => D.convolution_decomposition_under_partition (β i) (u i)) (span_of_finset_pairwise (Finset.range n) fun j => D.convolution_decomposition_under_partition (β' j) (v j)) =
      ∑ j ∈ Finset.range n, ∑ i ∈ Finset.range n, fin_sum_inclusion (D.convolution_decomposition_under_partition (β' j) (v j)) (D.convolution_decomposition_under_partition (β i) (u i)) := by
  rw [convex_finset_sum_and_digit_independence.pairing_with_sum hK (product_in_convex_set D hK hm hβ) (fun j hj => hm' j (Finset.mem_range.1 hj) _ (hβ' j))]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [hermitian_trace_form_symmetric, convex_finset_sum_and_digit_independence.pairing_with_sum hK (hm' j (Finset.mem_range.1 hj) _ (hβ' j))
    (fun i hi => hm i (Finset.mem_range.1 hi) _ (hβ i))]

theorem independent_pairing_integral_formula (hK : convex_hull_like_set K) (hm : ∀ i < n, ∀ γ, measurable_bdd_above_on_Ico p γ → D.convolution_decomposition_under_partition γ (u i) ∈ K)
    (hu : ∀ i < n, proper_analytic_action_data (u i)) (hind : ∀ i < n, ∀ j < n, i ≠ j → Indep (u i) (u j)) {β β' : ℕ → ℝ → ℝ≥0}
    (hβ : ∀ i, measurable_bdd_above_on_Ico p (β i)) (hβ' : ∀ i, measurable_bdd_above_on_Ico p (β' i)) :
    fin_sum_inclusion (span_of_finset_pairwise (Finset.range n) fun i => D.convolution_decomposition_under_partition (β i) (u i)) (span_of_finset_pairwise (Finset.range n) fun j => D.convolution_decomposition_under_partition (β' j) (u j)) =
      ∑ i ∈ Finset.range n, ∫ μ, (β i μ * β' i μ : ℝ) ∂D.m := by
  rw [cross_pairing_expansion D hK hm hm hβ hβ']
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' := Finset.mem_range.1 hj
  rw [Finset.sum_eq_single j]
  · rw [D.invariant_2 (hβ' j) (hβ j) (hu j hj')]
    congr 1; funext μ; ring
  · intro i hi hij
    exact inner_indep_families_zero (hind j hj' i (Finset.mem_range.1 hi) (Ne.symm hij)) ((D.Z_is_equivalence (hβ' j)).valid_implies_well_formed _ (hu j hj'))
      ((D.Z_is_equivalence (hβ' j)).eqv.span_implies (hu j hj')) ((D.Z_is_equivalence (hβ i)).eqv.span_implies (hu i (Finset.mem_range.1 hi)))
  · intro h; exact absurd hj h

theorem cross_independent_pairing_zero (hK : convex_hull_like_set K) (hm : ∀ i < n, ∀ γ, measurable_bdd_above_on_Ico p γ → D.convolution_decomposition_under_partition γ (u i) ∈ K)
    (hm' : ∀ i < n, ∀ γ, measurable_bdd_above_on_Ico p γ → D.convolution_decomposition_under_partition γ (v i) ∈ K) (hu : ∀ i < n, proper_analytic_action_data (u i)) (boolean_component_weight : ∀ i < n, proper_analytic_action_data (v i))
    (hind : ∀ i < n, ∀ j < n, Indep (v j) (u i)) {β β' : ℕ → ℝ → ℝ≥0} (hβ : ∀ i, measurable_bdd_above_on_Ico p (β i))
    (hβ' : ∀ i, measurable_bdd_above_on_Ico p (β' i)) :
    fin_sum_inclusion (span_of_finset_pairwise (Finset.range n) fun i => D.convolution_decomposition_under_partition (β i) (u i)) (span_of_finset_pairwise (Finset.range n) fun j => D.convolution_decomposition_under_partition (β' j) (v j)) =
      0 := by
  rw [cross_pairing_expansion D hK hm hm' hβ hβ']
  refine Finset.sum_eq_zero fun j hj => Finset.sum_eq_zero fun i hi => ?_
  have hj' := Finset.mem_range.1 hj
  have hi' := Finset.mem_range.1 hi
  exact inner_indep_families_zero (hind i hi' j hj') ((D.Z_is_equivalence (hβ' j)).valid_implies_well_formed _ (boolean_component_weight j hj')) ((D.Z_is_equivalence (hβ' j)).eqv.span_implies (boolean_component_weight j hj'))
    ((D.Z_is_equivalence (hβ i)).eqv.span_implies (hu i hi'))

end Sums

theorem convolution_distance_squared_identity {E₁ V : saturation_set → ZMod (p ^ n)} (hE : proper_analytic_action_data (pair_height_add E₁ V)) {b k : ZMod p} (hb : b ≠ 0)
    (hk : k ≠ 0) {α γ : ℕ → ℝ → ℝ≥0} (hα : ∀ i, measurable_bdd_above_on_Ico p (α i)) (hγ : ∀ i, measurable_bdd_above_on_Ico p (γ i)) :
    dist (span_of_finset_pairwise (Finset.range n) (fun i => D.convolution_decomposition_under_partition (α i) (distribution_concentration_property p i ∘ E₁)) ⊞₂
          span_of_finset_pairwise (Finset.range n) fun i => D.convolution_decomposition_under_partition (γ i) (distribution_concentration_property p i ∘ V))
        (span_of_finset_pairwise (Finset.range n) (fun i => D.convolution_decomposition_under_partition (α i) fun ω => b * distribution_concentration_property p i (E₁ ω) + k * distribution_concentration_property p i (V ω)) ⊞₂
          span_of_finset_pairwise (Finset.range n) fun i => D.convolution_decomposition_under_partition (γ i) (distribution_concentration_property p i ∘ V)) ^ 2 =
      ∑ i ∈ Finset.range n, 2 * ∫ μ, ((α i μ - γ i μ : ℝ≥0) : ℝ) ^ 2 ∂D.m := by
  classical
  set κ : ZMod p := b⁻¹ * k with h_kappa_eq_sum
  have hκ : κ ≠ 0 := mul_ne_zero (inv_ne_zero hb) hk
  set Φ : Fin 2 × Fin n → saturation_set → ZMod p := fun a => distribution_concentration_property p a.2 ∘ ![E₁, V] a.1 with h_nat_degree_le_2
  have hΦ : proper_analytic_action_data fun ω a => Φ a ω := proper_analytic_action_data.pairwise_independent_mod_pow hE
  set Ψ₁ : Fin 2 × Fin n → saturation_set → ZMod p := fun a ω =>
    if a.1 = 0 then distribution_concentration_property p a.2 (E₁ ω) + κ * distribution_concentration_property p a.2 (V ω) else distribution_concentration_property p a.2 (V ω) with decomposition_case
  set Ψ₂ : Fin 2 × Fin n → saturation_set → ZMod p := fun a ω =>
    if a.1 = 0 then distribution_concentration_property p a.2 (E₁ ω) else distribution_concentration_property p a.2 (E₁ ω) + κ * distribution_concentration_property p a.2 (V ω) with tensor_case
  have h_fun_eq_iff : ∀ ω ω', (fun a => Φ a ω) = (fun a => Φ a ω') ↔
      ∀ i : Fin n, distribution_concentration_property p i (E₁ ω) = distribution_concentration_property p i (E₁ ω') ∧ distribution_concentration_property p i (V ω) = distribution_concentration_property p i (V ω') := by
    intro ω ω'
    constructor
    · intro h i
      exact ⟨by simpa [Φ] using congrFun h (0, i), by simpa [Φ] using congrFun h (1, i)⟩
    · intro h
      funext a
      obtain ⟨c, i⟩ := a
      fin_cases c
      · simpa [Φ] using (h i).1
      · simpa [Φ] using (h i).2
  have injective_iff_x : ∀ ω ω', (fun a => Ψ₁ a ω) = (fun a => Ψ₁ a ω') ↔
      ∀ i : Fin n, distribution_concentration_property p i (E₁ ω) = distribution_concentration_property p i (E₁ ω') ∧ distribution_concentration_property p i (V ω) = distribution_concentration_property p i (V ω') := by
    intro ω ω'
    constructor
    · intro h i
      have h0 : distribution_concentration_property p i (E₁ ω) + κ * distribution_concentration_property p i (V ω) = distribution_concentration_property p i (E₁ ω') + κ * distribution_concentration_property p i (V ω') := by
        simpa [Ψ₁] using congrFun h (0, i)
      have h1 : distribution_concentration_property p i (V ω) = distribution_concentration_property p i (V ω') := by simpa [Ψ₁] using congrFun h (1, i)
      refine ⟨?_, h1⟩
      rw [h1] at h0
      exact add_right_cancel h0
    · intro h
      funext a
      obtain ⟨c, i⟩ := a
      fin_cases c
      · simp [Ψ₁, (h i).1, (h i).2]
      · simpa [Ψ₁] using (h i).2
  have h_psi2_injective_iff : ∀ ω ω', (fun a => Ψ₂ a ω) = (fun a => Ψ₂ a ω') ↔
      ∀ i : Fin n, distribution_concentration_property p i (E₁ ω) = distribution_concentration_property p i (E₁ ω') ∧ distribution_concentration_property p i (V ω) = distribution_concentration_property p i (V ω') := by
    intro ω ω'
    constructor
    · intro h i
      have h0 : distribution_concentration_property p i (E₁ ω) = distribution_concentration_property p i (E₁ ω') := by simpa [Ψ₂] using congrFun h (0, i)
      have h1 : distribution_concentration_property p i (E₁ ω) + κ * distribution_concentration_property p i (V ω) = distribution_concentration_property p i (E₁ ω') + κ * distribution_concentration_property p i (V ω') := by
        simpa [Ψ₂] using congrFun h (1, i)
      refine ⟨h0, ?_⟩
      rw [h0] at h1
      exact mul_left_cancel₀ hκ (add_left_cancel h1)
    · intro h
      funext a
      obtain ⟨c, i⟩ := a
      fin_cases c
      · simpa [Ψ₂] using (h i).1
      · simp [Ψ₂, (h i).1, (h i).2]
  have h_next_bound : proper_analytic_action_data fun ω a => Ψ₁ a ω := proper_analytic_action_data.indep_respects_indistinguishability hΦ fun ω ω' => by rw [h_fun_eq_iff, injective_iff_x]
  have proper_analytic_action_16 : proper_analytic_action_data fun ω a => Ψ₂ a ω := proper_analytic_action_data.indep_respects_indistinguishability hΦ fun ω ω' => by rw [h_fun_eq_iff, h_psi2_injective_iff]
  set e : ℕ → saturation_set → ZMod p := fun i => distribution_concentration_property p i ∘ E₁ with hed
  set f : ℕ → saturation_set → ZMod p := fun i => distribution_concentration_property p i ∘ V with hfd
  set g : ℕ → saturation_set → ZMod p := fun i ω => e i ω + κ * f i ω with hgd
  have phi_eq_e : ∀ i (hi : i < n), Φ (0, ⟨i, hi⟩) = e i := fun i hi => by funext ω; simp [Φ, e]
  have h_factorization_5 : ∀ i (hi : i < n), Φ (1, ⟨i, hi⟩) = f i := fun i hi => by funext ω; simp [Φ, f]
  have term_neg_bound : ∀ i (hi : i < n), Ψ₁ (0, ⟨i, hi⟩) = g i := fun i hi => by funext ω; simp [Ψ₁, g, e, f]
  have psi1_eq_f : ∀ i (hi : i < n), Ψ₁ (1, ⟨i, hi⟩) = f i := fun i hi => by funext ω; simp [Ψ₁, f]
  have psi2_eq_e : ∀ i (hi : i < n), Ψ₂ (0, ⟨i, hi⟩) = e i := fun i hi => by funext ω; simp [Ψ₂, e]
  have h_psi_two_eq_g : ∀ i (hi : i < n), Ψ₂ (1, ⟨i, hi⟩) = g i := fun i hi => by funext ω; simp [Ψ₂, g, e, f]
  have neg_units_bounded : ∀ i < n, proper_analytic_action_data (e i) := fun i hi => by simpa [phi_eq_e i hi] using proper_analytic_action_data.one_2 hΦ (0, ⟨i, hi⟩)
  have monic_polynomial_eval : ∀ i < n, proper_analytic_action_data (f i) := fun i hi => by simpa [h_factorization_5 i hi] using proper_analytic_action_data.one_2 hΦ (1, ⟨i, hi⟩)
  have case_split_complex_function : ∀ i < n, proper_analytic_action_data (g i) := fun i hi => by simpa [term_neg_bound i hi] using proper_analytic_action_data.one_2 h_next_bound (0, ⟨i, hi⟩)
  have all_proper_analytic : ∀ i < n, proper_analytic_action_data (pair_height_add (e i) (f i)) := fun i hi => by
    simpa [phi_eq_e i hi, h_factorization_5 i hi] using index_pairing_independence.equidistributed_pair_iff hΦ (a := (0, ⟨i, hi⟩)) (b := (1, ⟨i, hi⟩)) (by simp)
  have h_indep_pairwise_2 : ∀ i < n, ∀ j < n, i ≠ j → Indep (e i) (e j) := fun i hi j hj hij => by
    simpa [phi_eq_e i hi, phi_eq_e j hj] using
      (index_pairing_independence.equidistributed_pair_iff hΦ (a := (0, ⟨i, hi⟩)) (b := (0, ⟨j, hj⟩)) (by simp [hij])).indep_2
  have pairwise_indep : ∀ i < n, ∀ j < n, i ≠ j → Indep (f i) (f j) := fun i hi j hj hij => by
    simpa [h_factorization_5 i hi, h_factorization_5 j hj] using
      (index_pairing_independence.equidistributed_pair_iff hΦ (a := (1, ⟨i, hi⟩)) (b := (1, ⟨j, hj⟩)) (by simp [hij])).indep_2
  have h_indep_pairs : ∀ i < n, ∀ j < n, i ≠ j → Indep (g i) (g j) := fun i hi j hj hij => by
    simpa [term_neg_bound i hi, term_neg_bound j hj] using
      (index_pairing_independence.equidistributed_pair_iff h_next_bound (a := (0, ⟨i, hi⟩)) (b := (0, ⟨j, hj⟩)) (by simp [hij])).indep_2
  have h_indep_32 : ∀ i < n, ∀ j < n, Indep (f j) (e i) := fun i hi j hj => by
    simpa [phi_eq_e i hi, h_factorization_5 j hj] using
      (index_pairing_independence.equidistributed_pair_iff hΦ (a := (1, ⟨j, hj⟩)) (b := (0, ⟨i, hi⟩)) (by simp)).indep_2
  have h_indep_pairwise : ∀ i < n, ∀ j < n, Indep (e j) (f i) := fun i hi j hj => by
    simpa [phi_eq_e j hj, h_factorization_5 i hi] using
      (index_pairing_independence.equidistributed_pair_iff hΦ (a := (0, ⟨j, hj⟩)) (b := (1, ⟨i, hi⟩)) (by simp)).indep_2
  have h_indep_11 : ∀ i < n, ∀ j < n, Indep (f j) (g i) := fun i hi j hj => by
    simpa [term_neg_bound i hi, psi1_eq_f j hj] using
      (index_pairing_independence.equidistributed_pair_iff h_next_bound (a := (1, ⟨j, hj⟩)) (b := (0, ⟨i, hi⟩)) (by simp)).indep_2
  have indep_pairwise : ∀ i < n, ∀ j < n, Indep (g j) (f i) := fun i hi j hj => by
    simpa [term_neg_bound j hj, psi1_eq_f i hi] using
      (index_pairing_independence.equidistributed_pair_iff h_next_bound (a := (0, ⟨j, hj⟩)) (b := (1, ⟨i, hi⟩)) (by simp)).indep_2
  have indep_all : ∀ i < n, ∀ j < n, Indep (g j) (e i) := fun i hi j hj => by
    simpa [psi2_eq_e i hi, h_psi_two_eq_g j hj] using
      (index_pairing_independence.equidistributed_pair_iff proper_analytic_action_16 (a := (1, ⟨j, hj⟩)) (b := (0, ⟨i, hi⟩)) (by simp)).indep_2
  obtain ⟨K₁, hK₁, hm₁, -, -⟩ := D.flat hΦ
  obtain ⟨K₂, hK₂, hm₂, -, -⟩ := D.flat h_next_bound
  obtain ⟨K₃, hK₃, h_common_multiple, -, -⟩ := D.flat proper_analytic_action_16
  have h_convolution_in_k1 : ∀ i < n, ∀ β, measurable_bdd_above_on_Ico p β → D.convolution_decomposition_under_partition β (e i) ∈ K₁ := fun i hi β hβ => by
    simpa [phi_eq_e i hi] using hm₁ β (0, ⟨i, hi⟩) hβ
  have convolution_in_set : ∀ i < n, ∀ β, measurable_bdd_above_on_Ico p β → D.convolution_decomposition_under_partition β (f i) ∈ K₁ := fun i hi β hβ => by
    simpa [h_factorization_5 i hi] using hm₁ β (1, ⟨i, hi⟩) hβ
  have h_convolution_in_k_2 : ∀ i < n, ∀ β, measurable_bdd_above_on_Ico p β → D.convolution_decomposition_under_partition β (g i) ∈ K₂ := fun i hi β hβ => by
    simpa [term_neg_bound i hi] using hm₂ β (0, ⟨i, hi⟩) hβ
  have conv_in_k2 : ∀ i < n, ∀ β, measurable_bdd_above_on_Ico p β → D.convolution_decomposition_under_partition β (f i) ∈ K₂ := fun i hi β hβ => by
    simpa [psi1_eq_f i hi] using hm₂ β (1, ⟨i, hi⟩) hβ
  have convolution_in_k3 : ∀ i < n, ∀ β, measurable_bdd_above_on_Ico p β → D.convolution_decomposition_under_partition β (e i) ∈ K₃ := fun i hi β hβ => by
    simpa [psi2_eq_e i hi] using h_common_multiple β (0, ⟨i, hi⟩) hβ
  have h_convolution_in_k : ∀ i < n, ∀ β, measurable_bdd_above_on_Ico p β → D.convolution_decomposition_under_partition β (g i) ∈ K₃ := fun i hi β hβ => by
    simpa [h_psi_two_eq_g i hi] using h_common_multiple β (1, ⟨i, hi⟩) hβ
  have hμ : ∀ i, measurable_bdd_above_on_Ico p (α i ⊓ γ i) := fun i => (hα i).min (hγ i).1
  have hδ : ∀ i, measurable_bdd_above_on_Ico p (α i - γ i) := fun i => (hα i).sub_2 (hγ i).1
  have h_delta_prime_bound : ∀ i, measurable_bdd_above_on_Ico p (γ i - α i) := fun i => (hγ i).sub_2 (hα i).1
  have eα : ∀ i, α i = α i ⊓ γ i + (α i - γ i) := fun i => by
    funext μ; simp only [Pi.add_apply, Pi.inf_apply, Pi.sub_apply]; rw [add_comm]; exact tsub_add_min.symm
  have eγ : ∀ i, γ i = α i ⊓ γ i + (γ i - α i) := fun i => by
    funext μ; simp only [Pi.add_apply, Pi.inf_apply, Pi.sub_apply]; rw [add_comm, inf_comm]
    exact tsub_add_min.symm
  have hg' : (span_of_finset_pairwise (Finset.range n) fun i => D.convolution_decomposition_under_partition (α i) fun ω => b * distribution_concentration_property p i (E₁ ω) + k * distribution_concentration_property p i (V ω)) =
      span_of_finset_pairwise (Finset.range n) fun i => D.convolution_decomposition_under_partition (α i) (g i) := by
    refine convex_finset_sum_and_digit_independence.finite_sum_congruence_scaled_grid_lattice_3 fun i hi => ?_
    have hi' := Finset.mem_range.1 hi
    have h : (fun ω => b * distribution_concentration_property p i (E₁ ω) + k * distribution_concentration_property p i (V ω)) = fun ω => b * g i ω := by
      funext ω
      show b * distribution_concentration_property p i (E₁ ω) + k * distribution_concentration_property p i (V ω) = b * (distribution_concentration_property p i (E₁ ω) + κ * distribution_concentration_property p i (V ω))
      rw [h_kappa_eq_sum, mul_add, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hb, one_mul]
    rw [h, D.lift_mul_invariance (hα i) (case_split_complex_function i hi') hb]
  rw [hg']
  change dist ((span_of_finset_pairwise (Finset.range n) fun i => D.convolution_decomposition_under_partition (α i) (e i)) ⊞₂
      span_of_finset_pairwise (Finset.range n) fun i => D.convolution_decomposition_under_partition (γ i) (f i))
      ((span_of_finset_pairwise (Finset.range n) fun i => D.convolution_decomposition_under_partition (α i) (g i)) ⊞₂
      span_of_finset_pairwise (Finset.range n) fun i => D.convolution_decomposition_under_partition (γ i) (f i)) ^ 2 = _
  have sc_from_ack_two : (span_of_finset_pairwise (Finset.range n) fun i => D.convolution_decomposition_under_partition (α i) (e i)) =
      (span_of_finset_pairwise (Finset.range n) fun i => D.convolution_decomposition_under_partition (α i ⊓ γ i) (e i)) ⊞₂
        span_of_finset_pairwise (Finset.range n) fun i => D.convolution_decomposition_under_partition (α i - γ i) (e i) := by
    rw [← bind_add_distributive D hK₁ h_convolution_in_k1 neg_units_bounded hμ hδ]
    exact convex_finset_sum_and_digit_independence.finite_sum_congruence_scaled_grid_lattice_3 fun i _ => by rw [← eα i]
  have gaussian_sum : (span_of_finset_pairwise (Finset.range n) fun i => D.convolution_decomposition_under_partition (γ i) (f i)) =
      (span_of_finset_pairwise (Finset.range n) fun i => D.convolution_decomposition_under_partition (α i ⊓ γ i) (f i)) ⊞₂
        span_of_finset_pairwise (Finset.range n) fun i => D.convolution_decomposition_under_partition (γ i - α i) (f i) := by
    rw [← bind_add_distributive D hK₁ convolution_in_set monic_polynomial_eval hμ h_delta_prime_bound]
    exact convex_finset_sum_and_digit_independence.finite_sum_congruence_scaled_grid_lattice_3 fun i _ => by rw [← eγ i]
  have sA' : (span_of_finset_pairwise (Finset.range n) fun i => D.convolution_decomposition_under_partition (α i) (g i)) =
      (span_of_finset_pairwise (Finset.range n) fun i => D.convolution_decomposition_under_partition (α i ⊓ γ i) (g i)) ⊞₂
        span_of_finset_pairwise (Finset.range n) fun i => D.convolution_decomposition_under_partition (α i - γ i) (g i) := by
    rw [← bind_add_distributive D hK₂ h_convolution_in_k_2 case_split_complex_function hμ hδ]
    exact convex_finset_sum_and_digit_independence.finite_sum_congruence_scaled_grid_lattice_3 fun i _ => by rw [← eα i]
  rw [sc_from_ack_two, gaussian_sum, sA']
  set A₁ := span_of_finset_pairwise (Finset.range n) fun i => D.convolution_decomposition_under_partition (α i ⊓ γ i) (e i) with hA₁
  set A₂ := span_of_finset_pairwise (Finset.range n) fun i => D.convolution_decomposition_under_partition (α i - γ i) (e i) with hA₂
  set B₁ := span_of_finset_pairwise (Finset.range n) fun i => D.convolution_decomposition_under_partition (α i ⊓ γ i) (f i) with hB₁
  set B₂ := span_of_finset_pairwise (Finset.range n) fun i => D.convolution_decomposition_under_partition (γ i - α i) (f i) with hB₂
  set B₃ := span_of_finset_pairwise (Finset.range n) fun i => D.convolution_decomposition_under_partition (α i - γ i) (f i) with h_b3_exists
  set C₁ := span_of_finset_pairwise (Finset.range n) fun i => D.convolution_decomposition_under_partition (α i ⊓ γ i) (g i) with hC₁
  set C₂ := span_of_finset_pairwise (Finset.range n) fun i => D.convolution_decomposition_under_partition (α i - γ i) (g i) with hC₂
  have a₁ : A₁ ∈ K₁ := product_in_convex_set D hK₁ h_convolution_in_k1 hμ
  have a₂ : A₂ ∈ K₁ := product_in_convex_set D hK₁ h_convolution_in_k1 hδ
  have b₁ : B₁ ∈ K₁ := product_in_convex_set D hK₁ convolution_in_set hμ
  have b₂ : B₂ ∈ K₁ := product_in_convex_set D hK₁ convolution_in_set h_delta_prime_bound
  have b₃ : B₃ ∈ K₁ := product_in_convex_set D hK₁ convolution_in_set hδ
  have c₁ : C₁ ∈ K₂ := product_in_convex_set D hK₂ h_convolution_in_k_2 hμ
  have c₂ : C₂ ∈ K₂ := product_in_convex_set D hK₂ h_convolution_in_k_2 hδ
  have b₁' : B₁ ∈ K₂ := product_in_convex_set D hK₂ conv_in_k2 hμ
  have b₂' : B₂ ∈ K₂ := product_in_convex_set D hK₂ conv_in_k2 h_delta_prime_bound
  have hY : (A₁ ⊞₂ A₂) ⊞₂ (B₁ ⊞₂ B₂) = A₂ ⊞₂ ((A₁ ⊞₂ B₁) ⊞₂ B₂) := by
    rw [op_commutativity A₁ A₂, hK₁.shift_associativity a₂ a₁ (hK₁.box _ b₁ _ b₂), hK₁.shift_associativity a₁ b₁ b₂]
  have hY' : (C₁ ⊞₂ C₂) ⊞₂ (B₁ ⊞₂ B₂) = C₂ ⊞₂ ((C₁ ⊞₂ B₁) ⊞₂ B₂) := by
    rw [op_commutativity C₁ C₂, hK₂.shift_associativity c₂ c₁ (hK₂.box _ b₁' _ b₂'), hK₂.shift_associativity c₁ b₁' b₂']
  have hCB : C₁ ⊞₂ B₁ = A₁ ⊞₂ B₁ := by
    rw [hC₁, hB₁, hA₁, ← mixed_product_convolution D hK₂ h_convolution_in_k_2 conv_in_k2 hμ hμ, ← mixed_product_convolution D hK₁ h_convolution_in_k1 convolution_in_set hμ hμ]
    exact convex_finset_sum_and_digit_independence.finite_sum_congruence_scaled_grid_lattice_3 fun i hi =>
      ((convolution_shift_invariance_convolution_product_pairing D (all_proper_analytic i (Finset.mem_range.1 hi)) hκ (hμ i)).1).symm
  have hΘ : A₂ ⊞₂ C₂ = A₂ ⊞₂ B₃ := by
    rw [hC₂, h_b3_exists, hA₂, ← mixed_product_convolution D hK₃ convolution_in_k3 h_convolution_in_k hδ hδ, ← mixed_product_convolution D hK₁ h_convolution_in_k1 convolution_in_set hδ hδ]
    exact convex_finset_sum_and_digit_independence.finite_sum_congruence_scaled_grid_lattice_3 fun i hi => (convolution_shift_invariance_convolution_product_pairing D (all_proper_analytic i (Finset.mem_range.1 hi)) hκ (hδ i)).2
  set G := (A₁ ⊞₂ B₁) ⊞₂ B₂ with hG
  have g₁ : G ∈ K₁ := hK₁.box _ (hK₁.box _ a₁ _ b₁) _ b₂
  have g₂ : G ∈ K₂ := by rw [hG, ← hCB]; exact hK₂.box _ (hK₂.box _ c₁ _ b₁') _ b₂'
  have hδδ' : ∑ i ∈ Finset.range n, ∫ μ, ((α i - γ i) μ * (γ i - α i) μ : ℝ) ∂D.m = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    have h0 : (fun μ => ((α i - γ i) μ * (γ i - α i) μ : ℝ)) = fun _ => 0 := by
      funext μ
      simp only [Pi.sub_apply]
      rcases le_total (α i μ) (γ i μ) with h | h
      · simp [tsub_eq_zero_of_le h]
      · simp [tsub_eq_zero_of_le h]
    rw [h0, integral_zero]
  have hip : fin_sum_inclusion G (A₂ ⊞₂ C₂) = fin_sum_inclusion G A₂ + fin_sum_inclusion G C₂ := by
    rw [hΘ, hK₁.add _ a₂ _ b₃ _ g₁]
    congr 1
    have l₁ : fin_sum_inclusion G B₃ = ∑ i ∈ Finset.range n, ∫ μ, ((α i - γ i) μ * (α i ⊓ γ i) μ : ℝ) ∂D.m := by
      rw [hermitian_trace_form_symmetric, hG, hK₁.add _ (hK₁.box _ a₁ _ b₁) _ b₂ _ b₃, hK₁.add _ a₁ _ b₁ _ b₃,
        cross_independent_pairing_zero D hK₁ convolution_in_set h_convolution_in_k1 monic_polynomial_eval neg_units_bounded h_indep_pairwise hδ hμ, independent_pairing_integral_formula D hK₁ convolution_in_set monic_polynomial_eval pairwise_indep hδ hμ,
        independent_pairing_integral_formula D hK₁ convolution_in_set monic_polynomial_eval pairwise_indep hδ h_delta_prime_bound, hδδ', zero_add, add_zero]
    have l₂ : fin_sum_inclusion G C₂ = ∑ i ∈ Finset.range n, ∫ μ, ((α i - γ i) μ * (α i ⊓ γ i) μ : ℝ) ∂D.m := by
      rw [hermitian_trace_form_symmetric, hG, ← hCB, hK₂.add _ (hK₂.box _ c₁ _ b₁') _ b₂' _ c₂, hK₂.add _ c₁ _ b₁' _ c₂,
        independent_pairing_integral_formula D hK₂ h_convolution_in_k_2 case_split_complex_function h_indep_pairs hδ hμ, cross_independent_pairing_zero D hK₂ h_convolution_in_k_2 conv_in_k2 case_split_complex_function monic_polynomial_eval h_indep_11 hδ hμ,
        cross_independent_pairing_zero D hK₂ h_convolution_in_k_2 conv_in_k2 case_split_complex_function monic_polynomial_eval h_indep_11 hδ h_delta_prime_bound, add_zero, add_zero]
    rw [l₁, l₂]
  have hr := lift_commute_and_matrix_identity G A₂ C₂ hip 1
  rw [one_smul] at hr
  rw [hY, hY', hCB, ← hG, hr]
  have a₂' : A₂ ∈ K₃ := product_in_convex_set D hK₃ convolution_in_k3 hδ
  have c₂' : C₂ ∈ K₃ := product_in_convex_set D hK₃ h_convolution_in_k hδ
  have hd : dist A₂ C₂ ^ 2 = p_adic_norm_formula A₂ ^ 2 + p_adic_norm_formula C₂ ^ 2 - 2 * fin_sum_inclusion A₂ C₂ := by simp only [fin_sum_inclusion]; ring
  rw [hd, ← norm_sq_eq_sq_norm, ← norm_sq_eq_sq_norm, independent_pairing_integral_formula D hK₃ convolution_in_k3 neg_units_bounded h_indep_pairwise_2 hδ hδ,
    independent_pairing_integral_formula D hK₃ h_convolution_in_k case_split_complex_function h_indep_pairs hδ hδ, cross_independent_pairing_zero D hK₃ convolution_in_k3 h_convolution_in_k neg_units_bounded case_split_complex_function indep_all hδ hδ, mul_zero, sub_zero,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← two_mul]
  congr 2
  funext μ
  simp [Pi.sub_apply, sq]

end additive_combinatorics_sieve.convolution_product_pairing
