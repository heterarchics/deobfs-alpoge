module

public import Proofs.scaled_log_quotient_measure
public import Proofs.equivariant_embedding_endomorphism

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.embedding_homomorphism_construction
open normed_smul_metric_space full_equivalence_data
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M : finite_strict_complete_distance.{0} K} {a : group_action_on_matroid (eventually_basis_fixing_subgroup p) M} {L : Type}

theorem linear_independent_two_basis_vectors {i j : ℕ} (h : i ≠ j) : LinearIndependent (ZMod p) ![e p i, e p j] :=
  LinearIndependent.pair_iff.2 fun s t hst =>
    ⟨by simpa [h] using congrArg (dual_eval_map p i) hst, by simpa [h.symm] using congrArg (dual_eval_map p j) hst⟩

theorem coefficients_vanish_at_h0 {X Y : full_equivalence_data a} (h : all_four_evals_vanish X Y) (i j : ℕ) : Y.pairwise_condition_abbreviation i (X.f j) ∧ Y.pairwise_condition_abbreviation i (X.h j) := by
  rcases eq_or_ne i j with rfl | ne
  · exact ⟨h.equiv_f_v_orthogonality (dual_basis_finite_support i) (by simp) (basis_ne_zero_x i) (.inr ⟨1, (one_smul _ _).symm⟩),
      h.equiv_h_psi_orthogonality (dual_basis_finite_support i) (by simp) (dual_basis_finite_support i) (.inr ⟨1, (one_smul _ _).symm⟩)⟩
  · exact ⟨h.equiv_f_v_orthogonality (dual_basis_finite_support i) (by simp) (basis_ne_zero_x j) (.inl (by simp [ne])),
      h.equiv_h_psi_orthogonality (dual_basis_finite_support i) (by simp) (dual_basis_finite_support j) (.inl (by simp [ne.symm]))⟩

section Block
variable [Fintype L] {t : L → ℕ ↪ ℕ} (ht : eventually_proj_converges t) {δ : eventually_basis_fixing_subgroup p →* eventually_basis_fixing_subgroup p} (hδ : equivariance_condition_scaled_gamma_and_measure_construction t Finset.univ δ)
include ht hδ
theorem transport_preserves_structure (X : full_equivalence_data a) (l : L) :
    good_pair_structure_probabilistic_independence_bounds (a.comp δ) (fun d => X.F (lmap_domain_finsupp (t l) d)) fun φ => X.H (comap_domain_linear (t l) φ) :=
  { reindex_exists X (t l) with
    module_map_equiv g d hd := by rw [group_action_on_matroid.comp_coe_2, X.module_map_equiv _ _ (embedding_preserves_nonzero_shifted_map_pairing_identities_2 hd), (hδ g).1 l (Finset.mem_univ l)]
    module_map_eq g φ hφ := (X.module_map_eq _ _ (hφ.comap_domain_linear _)).trans (congrArg X.H (hδ.finite_support_shift ht g l φ)) }
def transport_object (X : full_equivalence_data a) (l : L) : full_equivalence_data (a.comp δ) := (transport_preserves_structure ht hδ X l).good_pair_to_element
theorem transport_f_component (X : full_equivalence_data a) (l : L) (i : ℕ) : (transport_object ht hδ X l).f i = X.f (t l i) := reindex_f_eq X (t l) i
theorem transport_h_component (X : full_equivalence_data a) (l : L) (i : ℕ) : (transport_object ht hδ X l).h i = X.h (t l i) := reindex_h_eq X (t l) i
theorem transport_preserves_compatibility {X Y : full_equivalence_data a} (h : all_four_evals_vanish X Y) (l l' : L) : all_four_evals_vanish (transport_object ht hδ X l) (transport_object ht hδ Y l') := by
  simp only [all_four_evals_vanish, pairwise_condition_abbreviation, transport_f_component, transport_h_component]
  exact ⟨(coefficients_vanish_at_h0 h _ _).1, (coefficients_vanish_at_h0 h _ _).2, (coefficients_vanish_at_h0 h _ _).1, (coefficients_vanish_at_h0 h _ _).2⟩
theorem transport_pairing_formula [DecidableEq L] {X Y : full_equivalence_data a} (h : all_four_evals_vanish X Y) (l l' : L) :
    f_zero_distance (transport_object ht hδ X l) (transport_object ht hδ Y l') = if l = l' then f_zero_distance X Y else 0 := by
  rw [f_zero_distance, transport_f_component, transport_f_component]
  split_ifs with e
  · exact e ▸ h.f_f_invariant_under_relation (basis_ne_zero_x _)
  · exact h.f_f_vanishes_independent (linear_independent_two_basis_vectors fun e' => Set.disjoint_left.1 (ht e) ⟨0, rfl⟩ ⟨0, e'.symm⟩)
end Block

section Products
variable {X : Type} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X] {m : Measure ℝ} [IsFiniteMeasure m]
  (supp : m (Set.Ico 1 (p : ℝ))ᶜ = 0) {f : bounded_measurable_function (p := p) → X}
  (hf : ∀ γ γ', inner_product_form (f γ) (f γ') = ∫ μ, (γ.1 μ * γ'.1 μ : ℝ) ∂m)
include supp hf
theorem f_additive_on_pointwise_sum {γ γ' h_bounded_meas : bounded_measurable_function} (h : ∀ μ, h_bounded_meas.1 μ = γ.1 μ + γ'.1 μ) : f h_bounded_meas = f γ ⊞₂ f γ' := by
  have add : ∀ η, inner_product_form (f η) (f h_bounded_meas) = inner_product_form (f η) (f γ) + inner_product_form (f η) (f γ') := fun η => by
    rw [hf, hf, hf, ← integral_add (linear_gaussian_integrable supp η.2 γ.2) (linear_gaussian_integrable supp η.2 γ'.2)]
    simp only [h, NNReal.coe_add, mul_add]
  have sq : norm_from_origin (f γ ⊞₂ f γ') ^ 2 = norm_from_origin (f h_bounded_meas) ^ 2 := by
    rw [norm_add_sq_x, ← inner_self_eq_norm_sq_normed_cone_structure_2, ← inner_self_eq_norm_sq_normed_cone_structure_2, ← inner_self_eq_norm_sq_normed_cone_structure_2, add, dist_symm_normed_cone_structure (f h_bounded_meas), dist_symm_normed_cone_structure (f h_bounded_meas), add, add,
      dist_symm_normed_cone_structure (f γ') (f γ)]
    ring
  exact midpoint_eq_of_diam_bound ((sq_le_sq₀ (norm_nonneg_normed_cone_structure_2 _) (norm_nonneg_normed_cone_structure_2 _)).1 sq.ge) (by rw [sq, ← inner_self_eq_norm_sq_normed_cone_structure_2, add])
omit supp [Fact p.Prime] [IsFiniteMeasure m] in
theorem f_homogeneous_on_scalar {c : ℝ≥0} {γ γ' : bounded_measurable_function} (h : ∀ μ, γ'.1 μ = c * γ.1 μ) : f γ' = c • f γ := by
  have mul : ∀ η, inner_product_form (f η) (f γ') = c * inner_product_form (f η) (f γ) := fun η => by
    rw [hf, hf, ← integral_const_mul]
    simp only [h, NNReal.coe_mul, mul_left_comm]
  refine dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 ?_)
  rw [dist_sq_formula_geodesic_square_embedding, ← inner_self_eq_norm_sq_normed_cone_structure_2, ← inner_self_eq_norm_sq_normed_cone_structure_2, smul_distance_invariant, bregman_smul_right, mul, dist_symm_normed_cone_structure (f γ'), mul]
  ring
end Products

variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
def build_measure_from_family (P : bounded_measurable_function (p := p) → full_equivalence_data a) (m : Measure ℝ) [fin : IsFiniteMeasure m]
    (supp : m (Set.Ico 1 (p : ℝ))ᶜ = 0) (hc : ∀ γ γ', all_four_evals_vanish (P γ) (P γ'))
    (hip : ∀ γ γ', f_zero_distance (P γ) (P γ') = ∫ μ, (γ.1 μ * γ'.1 μ : ℝ) ∂m)
    (lift_to_non_T_sigma : ∀ (I : Set ℝ) (γ : bounded_measurable_function), (∀ μ, γ.1 μ = I.indicator Real.toNNReal μ) → (P γ).is_extremal_condition) :
    measure_supported_on_interval_with_add_smul_inner_product_axioms (P (.const 1)) :=
  have h_triple_bound_2 := fun γ γ' => ((hc γ γ').h_h_invariant_under_relation (dual_basis_finite_support 0)).trans (hip γ γ')
  { m := m, fin := fin, supp := supp, invariant_extends_to_all_levels := P, up_n_eq_low_iff := hip, one := ⟨rfl, rfl⟩, indicator_is_extremal := lift_to_non_T_sigma
    add γ γ' _ h := ⟨hc γ γ', f_additive_on_pointwise_sum supp hip h, f_additive_on_pointwise_sum supp h_triple_bound_2 h⟩
    smul _ _ _ h := ⟨f_homogeneous_on_scalar hip h, f_homogeneous_on_scalar h_triple_bound_2 h⟩ }

variable [IsAlgClosed K]
private theorem exists_sum_over_nodup_list (hM : M.top_val = 1) (X₀ : full_equivalence_data a) (Y : L → full_equivalence_data a) (hc : ∀ i j, all_four_evals_vanish (Y i) (Y j))
    {s : List L} (hs : s.Nodup) : ∃ Z : full_equivalence_data a, (∀ d, Z.F d = (s.map fun i => (Y i).F d).foldr (· ⊞₂ ·) 0) ∧
      (∀ φ, Z.H φ = (s.map fun i => (Y i).H φ).foldr (· ⊞₂ ·) 0) ∧
      (∀ V, (∀ i, all_four_evals_vanish (Y i) V) → all_four_evals_vanish Z V ∧ f_zero_distance Z V = (s.map fun i => f_zero_distance (Y i) V).sum) ∧
      ((∀ i j, i ≠ j → f_zero_distance (Y i) (Y j) = 0) → (∀ i, (Y i).is_extremal_condition) → Z.is_extremal_condition) := by
  induction s with
  | nil =>
    refine ⟨(0 : ℝ≥0) • X₀, by simp, by simp, fun V _ => ⟨?_, by simp [f_zero_distance, full_equivalence_data.f]⟩, fun _ _ => zero_smul_satisfies hM X₀⟩
    have : V.pairwise_condition_abbreviation 0 0 := (V.H_dominates_image.step_decomposition_iff 0).2 (by simp)
    simp only [all_four_evals_vanish, smul_F_component, smul_H_component, normed_smul_metric_space.zero_smul_eq_zero_normed_cone_structure_2, this, and_self]
  | cons i s ih =>
    obtain ⟨hi, hs⟩ := List.nodup_cons.1 hs
    obtain ⟨Z, hF, hH, hV, hU⟩ := ih hs
    obtain ⟨int_to_complex_embedding_multivariate_system_framework, h_second_component_2⟩ := hV (Y i) fun j => hc j i
    have sum := box_is_box_of int_to_complex_embedding_multivariate_system_framework.symm
    refine ⟨(Y i).box Z int_to_complex_embedding_multivariate_system_framework.symm, fun d => congrArg ((Y i).F d ⊞₂ ·) (hF d), fun φ => congrArg ((Y i).H φ ⊞₂ ·) (hH φ),
      fun V h => ⟨sum.Le_implies_mem (h i) (hV V h).1, ?_⟩, fun greedy_orthogonal_outside lift_to_non_T_sigma => is_extremal_condition.finsum_x hM sum ?_ (lift_to_non_T_sigma i) (hU greedy_orthogonal_outside lift_to_non_T_sigma)⟩
    · rw [sum.f_zero_distance (h i) (hV V h).1, (hV V h).2, List.map_cons, List.sum_cons]
    · rw [f_zero_distance, dist_symm_normed_cone_structure]
      refine h_second_component_2.trans (List.sum_eq_zero fun x hx => ?_)
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
      exact greedy_orthogonal_outside j i fun e => hi (e ▸ hj)

theorem exists_sum_over_fintype [Fintype L] (hM : M.top_val = 1) (X₀ : full_equivalence_data a) (Y : L → full_equivalence_data a)
    (hc : ∀ i j, all_four_evals_vanish (Y i) (Y j)) : ∃ Z : full_equivalence_data a, (∀ d, Z.F d = box_finset_sum Finset.univ fun i => (Y i).F d) ∧
      (∀ φ, Z.H φ = box_finset_sum Finset.univ fun i => (Y i).H φ) ∧
      (∀ V, (∀ i, all_four_evals_vanish (Y i) V) → all_four_evals_vanish Z V ∧ f_zero_distance Z V = ∑ i, f_zero_distance (Y i) V) ∧
      ((∀ i j, i ≠ j → f_zero_distance (Y i) (Y j) = 0) → (∀ i, (Y i).is_extremal_condition) → Z.is_extremal_condition) := by
  simpa only [Finset.sum_map_toList, box_finset_sum] using exists_sum_over_nodup_list hM X₀ Y hc (Finset.nodup_toList Finset.univ)

end entropy_decomposition_determinant.probabilistic_independence_bounds.embedding_homomorphism_construction
