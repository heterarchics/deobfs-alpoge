module

public import Proofs.factorization_alg_closed
public import Proofs.shifted_distance_inner_product
public import Proofs.zmod_digit_extraction
import Proofs.convex_cone_kalouza
import Proofs.quadratic_periodic_integral
import Proofs.parallel_set_convex_hull

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

set_option linter.dupNamespace false

noncomputable section

namespace entropy_decomposition_determinant.probabilistic_independence_bounds

open normed_smul_metric_space katet_metric_space

variable (p : ℕ) [Fact p.Prime]

abbrev algebraic_closure_zmod_p_probabilistic_independence_bounds_3 : Type := AlgebraicClosure (ZMod p)

def measurable_bdd_above_on_Ico (γ : ℝ → ℝ≥0) : Prop := Measurable γ ∧ BddAbove (γ '' Set.Ico 1 p)

def inverse_measure_on_Ico : Measure ℝ := (volume.restrict (Set.Ico (1 : ℝ) p)).withDensity fun μ =>
    ENNReal.ofReal μ⁻¹

def fibonacci_map_zmod_p {M : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)} (N : Finset (OnePoint (ZMod p))) (z : OnePoint (ZMod p) → M.F)
    (s : OnePoint (ZMod p)) : M.F :=
  limit_of_frobenius_twists p (N.map (onepoint_embedding_zmodp_to_k p)) (fun v => z (Function.invFun (onepoint_embedding_zmodp_to_k p) v)) (onepoint_embedding_zmodp_to_k p s)

def support_bounded_by_range_probabilistic_independence_bounds_3 (i : ℕ) (d : finsupp_zmod_p p) : Prop := d.support ⊆ Finset.range i

def vanishes_on_low_degree_basis (i : ℕ) (φ : witt_vector_height_bounds p) : Prop := ∀ l < i, φ (Finsupp.single l 1) = 0

def one_point_linear_evaluation (d d' : finsupp_zmod_p p) : OnePoint (ZMod p) → finsupp_zmod_p p
  | OnePoint.infty => d'
  | (s : ZMod p) => d + s • d'

structure admissible_data_probabilistic_independence_bounds (M : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) where
  M₀ : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)
  mass : M₀.top_val = 1
  a : group_action_on_matroid (eventually_basis_fixing_subgroup p) M₀
  X : full_equivalence_data a
  B : hilbert_space_like_structure X
  φ : M₀.tomatroid_structure_entropy_decomposition_determinant_4.Hom M.tomatroid_structure_entropy_decomposition_determinant_4
  is_pow_of_succ : ∀ (ι : Type) [Fintype ι] (S : M₀.Sub ι), finite_strict_complete_distance.is_pow_of_succ (M := M) (φ.app ι S) = finite_strict_complete_distance.is_pow_of_succ S

variable {p} {M M' : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)}

structure closed_convex_cone_with_fib (𝒦 : Set M.F) : Prop where
  cone : convex_cone_with_addition 𝒦
  closed : IsClosed 𝒦
  fib : ∀ N z s, (∀ v ∈ N, z v ∈ 𝒦) → fibonacci_map_zmod_p p N z s ∈ 𝒦

structure closed_convex_cone_pair_with_fib (𝒦 : Set (M.F × M'.F)) : Prop where
  zero : (0, 0) ∈ 𝒦
  smul : ∀ (c : ℝ≥0) x x', (x, x') ∈ 𝒦 → (c • x, c • x') ∈ 𝒦
  box : ∀ x x' y y', (x, x') ∈ 𝒦 → (y, y') ∈ 𝒦 → (x ⊞₂ y, x' ⊞₂ y') ∈ 𝒦
  closed : IsClosed 𝒦
  fib : ∀ N z z' s, (∀ v ∈ N, (z v, z' v) ∈ 𝒦) → (fibonacci_map_zmod_p p N z s, fibonacci_map_zmod_p p N z' s) ∈ 𝒦

set_option linter.unusedVariables false in
theorem halfspace_is_closed_cone (hM : M.top_val = 1) (u : M.F) : closed_convex_cone_with_fib {x | 0 ≤ inner_product_form u x} := by
  refine ⟨(halfspace_is_convex_cone_closed u).1, (halfspace_is_convex_cone_closed u).2, fun N z s hz => ?_⟩
  show 0 ≤ inner_product_form u (limit_of_frobenius_twists p _ _ _)
  rw [inner_symm_normed_cone_structure]
  refine le_trans (Finset.sum_nonneg fun v boolean_component_weight => ?_) (sum_seminorm_le_seminorm_sum p _ _ _ u)
  obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 boolean_component_weight
  rw [Function.leftInverse_invFun (onepoint_embedding_zmodp_to_k p).injective w, inner_symm_normed_cone_structure]
  exact hz w hw

set_option linter.unusedVariables false in
theorem sublevel_set_is_closed_cone (hM : M.top_val = 1) {n n' : M.F} (h : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair n n') :
    closed_convex_cone_with_fib {x | step_function_structure_entropy_decomposition_determinant.good_matrix_predicate n n' x} := by
  refine ⟨⟨h.witness_equivalence_under_condition.2 (relation_at_zero n n'),
    fun c _ hx => h.witness_equivalence_under_condition.2 ((h.witness_equivalence_under_condition.1 hx).smul c),
    fun _ hx _ hy => h.witness_equivalence_under_condition.2 (valid_params_probabilistic_independence_bounds.box h (h.witness_equivalence_under_condition.1 hx) (h.witness_equivalence_under_condition.1 hy))⟩,
    h.halfspace_nonempty.closed, fun N z s hz => closeness_preserved_under_frobenius_sum p _ _ _ h fun v boolean_component_weight => ?_⟩
  obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 boolean_component_weight
  simpa only [Function.leftInverse_invFun (onepoint_embedding_zmodp_to_k p).injective w, Set.mem_setOf_eq] using hz w hw

private theorem pred_dom_of_le {γ δ : ℝ → ℝ≥0} (hγ : measurable_bdd_above_on_Ico p γ) (hδ : Measurable δ)
    (hle : ∀ x, δ x ≤ γ x) :
    measurable_bdd_above_on_Ico p δ := by
  obtain ⟨b, hb⟩ := hγ.2
  exact ⟨hδ, b, by rintro _ ⟨x, hx, rfl⟩; exact (hle x).trans (hb ⟨x, hx, rfl⟩)⟩

private theorem inverse_error_bounded {γ : ℝ → ℝ≥0} (hγ : measurable_bdd_above_on_Ico p γ) :
    ∃ b, ∀ x ∈ Set.Ico (1 : ℝ) p, γ x ≤ b :=
  hγ.2.imp fun _ hb x hx => hb ⟨x, hx, rfl⟩

section section_name_13

set_option linter.unusedSectionVars false

theorem measurable_bdd_above_on_Ico.const (c : ℝ≥0) : measurable_bdd_above_on_Ico p fun _ => c :=
  ⟨measurable_const, c, by rintro _ ⟨x, -, rfl⟩; exact le_rfl⟩

theorem measurable_bdd_above_on_Ico.add {γ γ' : ℝ → ℝ≥0} (h : measurable_bdd_above_on_Ico p γ) (h' : measurable_bdd_above_on_Ico p γ') : measurable_bdd_above_on_Ico p (γ + γ') := by
  obtain ⟨⟨b, hb⟩, ⟨b', hb'⟩⟩ := And.intro (inverse_error_bounded h) (inverse_error_bounded h')
  exact ⟨h.1.add h'.1, b + b', by rintro _ ⟨x, hx, rfl⟩; exact add_le_add (hb x hx) (hb' x hx)⟩

theorem measurable_bdd_above_on_Ico.mul {γ γ' : ℝ → ℝ≥0} (h : measurable_bdd_above_on_Ico p γ) (h' : measurable_bdd_above_on_Ico p γ') : measurable_bdd_above_on_Ico p (γ * γ') := by
  obtain ⟨⟨b, hb⟩, ⟨b', hb'⟩⟩ := And.intro (inverse_error_bounded h) (inverse_error_bounded h')
  exact ⟨h.1.mul h'.1, b * b', by rintro _ ⟨x, hx, rfl⟩; exact mul_le_mul' (hb x hx) (hb' x hx)⟩

theorem measurable_bdd_above_on_Ico.smul {γ : ℝ → ℝ≥0} (h : measurable_bdd_above_on_Ico p γ) (c : ℝ≥0) : measurable_bdd_above_on_Ico p (c • γ) := by
  obtain ⟨b, hb⟩ := inverse_error_bounded h
  exact ⟨h.1.const_smul c, c * b, by
    rintro _ ⟨x, hx, rfl⟩; simpa using mul_le_mul_of_nonneg_left (hb x hx) (zero_le (a := c))⟩

theorem measurable_bdd_above_on_Ico.comp_2 {γ γ' : ℝ → ℝ≥0} (h : measurable_bdd_above_on_Ico p γ) (h' : Measurable γ') : measurable_bdd_above_on_Ico p (γ - γ') :=
  pred_dom_of_le h (h.1.sub h') fun _ => tsub_le_self

theorem measurable_bdd_above_on_Ico.min {γ γ' : ℝ → ℝ≥0} (h : measurable_bdd_above_on_Ico p γ) (h' : Measurable γ') : measurable_bdd_above_on_Ico p (γ ⊓ γ') :=
  pred_dom_of_le h (h.1.inf h') fun _ => inf_le_left

theorem measurable_bdd_above_on_Ico.pred_dom_indicator {γ : ℝ → ℝ≥0} (h : measurable_bdd_above_on_Ico p γ) {I : Set ℝ} (hI : MeasurableSet I) :
    measurable_bdd_above_on_Ico p (I.indicator γ) :=
  pred_dom_of_le h (h.1.indicator hI) fun x => Set.indicator_le_self _ _ x

theorem measurable_bdd_above_on_Ico.pred_dom_toNNReal : measurable_bdd_above_on_Ico p Real.toNNReal := by
  refine ⟨measurable_real_toNNReal, Real.toNNReal p, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact Real.toNNReal_le_toNNReal hx.2.le

private def measurable_bdd_above_on_Ico.pred_dom_to_subtype {γ : ℝ → ℝ≥0} (h : measurable_bdd_above_on_Ico p γ) : bounded_measurable_function (p := p) := ⟨γ, h⟩

end section_name_13

namespace admissible_data_probabilistic_independence_bounds

variable (B : admissible_data_probabilistic_independence_bounds p M)

open Classical in
def F (γ : ℝ → ℝ≥0) (d : finsupp_zmod_p p) : M.F :=
  if h : measurable_bdd_above_on_Ico p γ then finite_strict_complete_distance.lift_filter_from_submodule B.φ (B.is_pow_of_succ Unit) ((B.B.weighted_step_function ⟨γ, h⟩).F d) else 0

open Classical in
def H (γ : ℝ → ℝ≥0) (φ : witt_vector_height_bounds p) : M.F :=
  if h : measurable_bdd_above_on_Ico p γ then finite_strict_complete_distance.lift_filter_from_submodule B.φ (B.is_pow_of_succ Unit) ((B.B.weighted_step_function ⟨γ, h⟩).H φ) else 0

def m : Measure ℝ := B.B.m

instance : IsFiniteMeasure B.m := B.B.fin

private theorem F_unfold (B : admissible_data_probabilistic_independence_bounds p M) {γ : ℝ → ℝ≥0} (hγ : measurable_bdd_above_on_Ico p γ) (d : finsupp_zmod_p p) :
    B.F γ d = finite_strict_complete_distance.lift_filter_from_submodule B.φ (B.is_pow_of_succ Unit) ((B.B.weighted_step_function hγ.pred_dom_to_subtype).F d) :=
  dif_pos hγ

private theorem h_decomposition_identity (B : admissible_data_probabilistic_independence_bounds p M) {γ : ℝ → ℝ≥0} (hγ : measurable_bdd_above_on_Ico p γ) (φ : witt_vector_height_bounds p) :
    B.H γ φ = finite_strict_complete_distance.lift_filter_from_submodule B.φ (B.is_pow_of_succ Unit) ((B.B.weighted_step_function hγ.pred_dom_to_subtype).H φ) :=
  dif_pos hγ

private theorem one_is_unit_mod_p : measurable_bdd_above_on_Ico p (1 : ℝ → ℝ≥0) := (bounded_measurable_function.const (p := p) 1).2

private theorem transformed_measure_additive (B : admissible_data_probabilistic_independence_bounds p M) {γ γ' : ℝ → ℝ≥0} (hγ : measurable_bdd_above_on_Ico p γ) (hγ' : measurable_bdd_above_on_Ico p γ') :
    full_equivalence_data.structured_height_bound (B.B.weighted_step_function hγ.pred_dom_to_subtype) (B.B.weighted_step_function hγ'.pred_dom_to_subtype) (B.B.weighted_step_function (hγ.add hγ').pred_dom_to_subtype) :=
  B.B.add _ _ _ fun _ => rfl

private theorem equivariant_smul_preserves_equivariance (B : admissible_data_probabilistic_independence_bounds p M) {γ : ℝ → ℝ≥0} (hγ : measurable_bdd_above_on_Ico p γ) (c : ℝ≥0) :
    full_equivalence_data.Eqv (B.B.weighted_step_function (hγ.smul c).pred_dom_to_subtype) (c • B.B.weighted_step_function ⟨γ, hγ⟩) :=
  B.B.smul c _ _ fun _ => rfl

private theorem span_sum_eq_span (d d' : finsupp_zmod_p p) :
    Submodule.span (ZMod p) {d + d', d'} = Submodule.span (ZMod p) {d, d'} := by
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_) <;>
    rintro x (rfl | rfl | _)
  · exact add_mem (Submodule.subset_span (by simp)) (Submodule.subset_span (by simp))
  · exact Submodule.subset_span (by simp)
  · simpa using sub_mem (Submodule.subset_span (by simp) : x + d' ∈ Submodule.span
      (ZMod p) {x + d', d'})
      (Submodule.subset_span (by simp) : d' ∈ Submodule.span (ZMod p) {x + d', d'})
  · exact Submodule.subset_span (by simp)

private theorem linear_indep_sum_preserved {d d' : finsupp_zmod_p p}
    (h : LinearIndependent (ZMod p) ![d, d']) : LinearIndependent (ZMod p) ![d + d', d'] :=
  LinearIndependent.pair_iff.2 fun s t hst => by
    have := LinearIndependent.pair_iff.1 h s (s + t) (by rw [← hst]; module)
    exact ⟨this.1, by simpa [this.1] using this.2⟩

private theorem product_set_closed_property {M M' : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)} {𝒦 : Set (M.F × M'.F)}
    (h : closed_convex_cone_pair_with_fib 𝒦) : convex_cone_relation p 𝒦 where
  closed := h.closed
  smul c x hx := h.smul c x.1 x.2 hx
  box x hx y hy := h.box x.1 x.2 y.1 y.2 hx hy
  fib z z' s hz := h.fib Finset.univ z z' s fun v _ => hz v

private theorem diagonal_set_closed_property {M : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)} {𝒦 : Set M.F} (h : closed_convex_cone_with_fib 𝒦) :
    convex_cone_relation p {x : M.F × M.F | x.1 ∈ 𝒦} where
  closed := h.closed.preimage continuous_fst
  smul c x hx := h.cone.smul c x.1 hx
  box x hx y hy := h.cone.box x.1 hx y.1 hy
  fib z _ s hz := h.fib Finset.univ z s fun v _ => hz v

private abbrev unit_basis_extension {M : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)} {a : group_action_on_matroid (eventually_basis_fixing_subgroup p) M} {X : full_equivalence_data a}
    (B : hilbert_space_like_structure X) : hilbert_space_like_structure (B.weighted_step_function (bounded_measurable_function.const 1)) :=
  { B with one := ⟨rfl, rfl⟩ }

private theorem f_h_f_independence (B : admissible_data_probabilistic_independence_bounds p M) {γ γ' : ℝ → ℝ≥0} (hγ : measurable_bdd_above_on_Ico p γ) (hγ' : measurable_bdd_above_on_Ico p γ')
    {d v : finsupp_zmod_p p} {φ : witt_vector_height_bounds p} (hφ : is_nonzero_vanishing_eventually p φ) (hd : φ d ≠ 0) (boolean_component_weight : v ≠ 0)
    (hf : φ v = 0 ∨ ∃ c : ZMod p, v = c • d) :
    step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (B.F γ d) (B.H γ φ) (B.F γ' v) := by
  simp only [admissible_data_probabilistic_independence_bounds.F, admissible_data_probabilistic_independence_bounds.H, hγ, hγ', dite_true]
  exact (preserves_relation_matroid_filtration_valuation_3 B.φ (B.is_pow_of_succ Unit)).2 ((B.B.sub_right_in hγ'.pred_dom_to_subtype hγ.pred_dom_to_subtype).equiv_relation_F_H_pairing hφ hd boolean_component_weight hf)

private theorem f_h_h_independence (B : admissible_data_probabilistic_independence_bounds p M) {γ γ' : ℝ → ℝ≥0} (hγ : measurable_bdd_above_on_Ico p γ) (hγ' : measurable_bdd_above_on_Ico p γ')
    {d : finsupp_zmod_p p} {φ ψ : witt_vector_height_bounds p} (hφ : is_nonzero_vanishing_eventually p φ) (hd : φ d ≠ 0) (hψ : is_nonzero_vanishing_eventually p ψ)
    (hf : ψ d = 0 ∨ ∃ c : ZMod p, ψ = c • φ) :
    step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (B.F γ d) (B.H γ φ) (B.H γ' ψ) := by
  simp only [admissible_data_probabilistic_independence_bounds.F, admissible_data_probabilistic_independence_bounds.H, hγ, hγ', dite_true]
  exact (preserves_relation_matroid_filtration_valuation_3 B.φ (B.is_pow_of_succ Unit)).2 ((B.B.sub_right_in hγ'.pred_dom_to_subtype hγ.pred_dom_to_subtype).equiv_relation_H_H_pairing hφ hd hψ hf)

theorem measure_complement_zero : B.m (Set.Ico 1 (p : ℝ))ᶜ = 0 := B.B.supp

include B in
theorem val_eq_M_val : M.top_val = 1 := by
  have h := B.is_pow_of_succ Unit ⊤
  rw [matroid_structure_entropy_decomposition_determinant_4.Hom.hom_map_top_hom_submodule_lattice_action_3] at h
  exact h.trans B.mass

theorem F_one_d_eq {d} (hd : d ≠ 0) : B.F 1 d = finite_strict_complete_distance.lift_filter_from_submodule B.φ (B.is_pow_of_succ Unit) (B.X.F d) := by
  rw [admissible_data_probabilistic_independence_bounds.F, dite_eq_left_of_eq_true (eq_true one_is_unit_mod_p)]
  exact congrArg _ (B.B.one.F hd)

theorem h_at_one_decomposition {φ} (hφ : is_nonzero_vanishing_eventually p φ) : B.H 1 φ = finite_strict_complete_distance.lift_filter_from_submodule B.φ (B.is_pow_of_succ Unit) (B.X.H φ) := by
  rw [admissible_data_probabilistic_independence_bounds.H, dite_eq_left_of_eq_true (eq_true one_is_unit_mod_p)]
  exact congrArg _ (B.B.one.H hφ)

variable {γ γ' : ℝ → ℝ≥0} (hγ : measurable_bdd_above_on_Ico p γ) (hγ' : measurable_bdd_above_on_Ico p γ')

include hγ

theorem f_scalar_invariance {c : ZMod p} (hc : c ≠ 0) (d) : B.F γ (c • d) = B.F γ d := by
  rw [F_unfold B hγ, F_unfold B hγ, (B.B.weighted_step_function _).f_map_smul c d hc]

theorem f_map_smul (c : ℝ≥0) {d} (hd : d ≠ 0) : B.F (c • γ) d = c • B.F γ d := by
  rw [F_unfold B (hγ.smul c), F_unfold B hγ, (equivariant_smul_preserves_equivariance B hγ c).F hd, ← map_preserves_smul]
  rfl

theorem h_map_smul (c : ℝ≥0) {φ} (hφ : is_nonzero_vanishing_eventually p φ) : B.H (c • γ) φ = c • B.H γ φ := by
  rw [h_decomposition_identity B (hγ.smul c), h_decomposition_identity B hγ, (equivariant_smul_preserves_equivariance B hγ c).H hφ, ← map_preserves_smul]
  rfl

theorem top_relation {d φ} (hφ : is_nonzero_vanishing_eventually p φ) (h : φ d ≠ 0) : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (B.F γ d) (B.H γ φ) := by
  rw [F_unfold B hγ, h_decomposition_identity B hγ, map_preserves_relation_matroid_filtration_valuation]
  exact (B.B.weighted_step_function _).F_H_compatibility hφ h

theorem f_add_indep_swap {d d'} (h : LinearIndependent (ZMod p) ![d, d']) :
    B.F γ (d + d') ⊞₂ B.F γ d' = B.F γ d ⊞₂ B.F γ d' := by
  rw [F_unfold B hγ, F_unfold B hγ, F_unfold B hγ, ← map_preserves_addition_matroid_filtration_valuation, ← map_preserves_addition_matroid_filtration_valuation,
    (B.B.weighted_step_function _).F_span_invariance (linear_indep_sum_preserved h) (span_sum_eq_span d d')]

include hγ'

theorem f_map_add {d} (hd : d ≠ 0) : B.F (γ + γ') d = B.F γ d ⊞₂ B.F γ' d := by
  rw [F_unfold B (hγ.add hγ'), F_unfold B hγ, F_unfold B hγ', (transformed_measure_additive B hγ hγ').F hd, map_preserves_addition_matroid_filtration_valuation]

theorem h_map_add {φ} (hφ : is_nonzero_vanishing_eventually p φ) : B.H (γ + γ') φ = B.H γ φ ⊞₂ B.H γ' φ := by
  rw [h_decomposition_identity B (hγ.add hγ'), h_decomposition_identity B hγ, h_decomposition_identity B hγ', (transformed_measure_additive B hγ hγ').H hφ, map_preserves_addition_matroid_filtration_valuation]

theorem f_f_inner_product {d} (hd : d ≠ 0) : inner_product_form (B.F γ d) (B.F γ' d) = ∫ μ, (γ μ * γ' μ : ℝ) ∂B.m := by
  rw [F_unfold B hγ, F_unfold B hγ', preserves_inner_product, (B.B.sub_right_in _ _).f_f_inner_product hd, B.B.invariant_x]; rfl

theorem f_f_indep_zero {d d'} (h : LinearIndependent (ZMod p) ![d, d']) : inner_product_form (B.F γ d) (B.F γ' d') = 0 := by
  rw [F_unfold B hγ, F_unfold B hγ', preserves_inner_product, (B.B.sub_right_in _ _).equiv_F_orthogonality h]

theorem f_h_inner_product {d φ} (hφ : is_nonzero_vanishing_eventually p φ) (h : φ d ≠ 0) :
    inner_product_form (B.F γ d) (B.H γ' φ) = -∫ μ, (γ μ * γ' μ : ℝ) ∂B.m := by
  have hd : d ≠ 0 := by rintro rfl; exact h (map_zero φ)
  rw [F_unfold B hγ, h_decomposition_identity B hγ', preserves_inner_product, (B.B.sub_right_in _ _).f_h_inner_product hφ hd, ite_eq_right h, B.B.invariant_x]; rfl

theorem f_h_vanishing_zero {d φ} (hφ : is_nonzero_vanishing_eventually p φ) (hd : d ≠ 0) (h : φ d = 0) :
    inner_product_form (B.F γ d) (B.H γ' φ) = 0 := by
  rw [F_unfold B hγ, h_decomposition_identity B hγ', preserves_inner_product, (B.B.sub_right_in _ _).f_h_inner_product hφ hd, ite_eq_left h]

theorem h_h_inner_product {φ} (hφ : is_nonzero_vanishing_eventually p φ) : inner_product_form (B.H γ φ) (B.H γ' φ) = ∫ μ, (γ μ * γ' μ : ℝ) ∂B.m := by
  rw [h_decomposition_identity B hγ, h_decomposition_identity B hγ', preserves_inner_product, (B.B.sub_right_in _ _).h_h_inner_product hφ, B.B.invariant_x]; rfl

theorem h_h_indep_zero {φ φ'} (hφ : is_nonzero_vanishing_eventually p φ) (hφ' : is_nonzero_vanishing_eventually p φ')
    (h : LinearIndependent (ZMod p) ![φ, φ']) :
    inner_product_form (B.H γ φ) (B.H γ' φ') = 0 := by
  rw [h_decomposition_identity B hγ, h_decomposition_identity B hγ', preserves_inner_product, (B.B.sub_right_in _ _).equiv_H_orthogonality hφ hφ' h]

theorem B_F_congr_on_Ico (h : γ =ᵐ[B.m] γ') {d} (hd : d ≠ 0) : B.F γ d = B.F γ' d := by
  rw [F_unfold B hγ, F_unfold B hγ', (B.B.eqv_of_ae_equal (γ := measurable_bdd_above_on_Ico.pred_dom_to_subtype hγ)
      (γ' := measurable_bdd_above_on_Ico.pred_dom_to_subtype hγ') h).F hd]

omit hγ hγ'

theorem flat_commutes_with_sumSumSumComm {σ : Type} [Fintype σ] [DecidableEq σ] (d : σ → finsupp_zmod_p p) (φ : σ → witt_vector_height_bounds p)
    (hφ : ∀ α, is_nonzero_vanishing_eventually p (φ α)) (h : ∀ α β, φ α (d β) = if α = β then 1 else 0) :
    ∃ 𝒦 : Set M.F, convex_hull_like_set 𝒦 ∧
      (∀ γ α, measurable_bdd_above_on_Ico p γ → B.F γ (d α) ∈ 𝒦 ∧ B.H γ (φ α) ∈ 𝒦) ∧
      ∀ γ α, measurable_bdd_above_on_Ico p γ → ∀ x ∈ 𝒦, step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (B.F γ (d α)) (B.H γ (φ α)) x := by
  have one : ∀ α, φ α (d α) ≠ 0 := fun α => by simp [h]
  have comm : step_function_structure_entropy_decomposition_determinant.pairwise_orthogonality (J := {γ : ℝ → ℝ≥0 // measurable_bdd_above_on_Ico p γ} × σ) (fun j => B.F j.1.1 (d j.2))
      (fun j => B.H j.1.1 (φ j.2)) := by
    refine ⟨fun j => B.top_relation j.1.2 (hφ j.2) (one j.2), fun i j => ?_⟩
    have boolean_component_weight : d j.2 ≠ 0 := fun h0 => one j.2 (by simp [h0])
    rcases eq_or_ne i.2 j.2 with hij | hij
    · rw [hij]
      exact ⟨f_h_f_independence B i.1.2 j.1.2 (hφ _) (one _) boolean_component_weight (.inr ⟨1, (one_smul _ _).symm⟩),
        f_h_h_independence B i.1.2 j.1.2 (hφ _) (one _) (hφ _) (.inr ⟨1, (one_smul _ _).symm⟩)⟩
    exact ⟨f_h_f_independence B i.1.2 j.1.2 (hφ i.2) (one i.2) boolean_component_weight (.inl (by simp [h, hij])),
      f_h_h_independence B i.1.2 j.1.2 (hφ i.2) (one i.2) (hφ j.2) (.inl (by simp [h, Ne.symm hij]))⟩
  obtain ⟨𝒦, h₁, h₂, h₃⟩ := comm.parallel_set_convex_hull_specialized
  exact ⟨𝒦, h₁, fun γ α hγ => h₂ (⟨γ, hγ⟩, α), fun γ α hγ => h₃ (⟨γ, hγ⟩, α)⟩

theorem parallel_set {𝒦 : Set M.F} (cone_indep_bounds : closed_convex_cone_with_fib 𝒦) (i : ℕ) (hF : ∀ d, ¬ support_bounded_by_range_probabilistic_independence_bounds_3 p i d → B.F 1 d ∈ 𝒦)
    (hH : ∀ φ, is_nonzero_vanishing_eventually p φ → vanishes_on_low_degree_basis p i φ → B.H 1 φ ∈ 𝒦) {γ} (hγ : measurable_bdd_above_on_Ico p γ) :
    (∀ d, d ≠ 0 → B.F γ d ∈ 𝒦) ∧ ∀ φ, is_nonzero_vanishing_eventually p φ → vanishes_on_low_degree_basis p i φ → B.H γ φ ∈ 𝒦 := by
  have hS := convex_cone_relation.preimage_2 (diagonal_set_closed_property cone_indep_bounds) B.φ (B.is_pow_of_succ Unit) B.φ
    (B.is_pow_of_succ Unit)
  have key := convex_cone_relation.all hS B.mass B.mass (unit_basis_extension B.B) (unit_basis_extension B.B) (i := i)
    (fun φ hφ h_phi => by have := hH φ hφ h_phi; rwa [h_decomposition_identity B one_is_unit_mod_p] at this)
    (fun d hd => by have := hF d hd; rwa [F_unfold B one_is_unit_mod_p] at this) hγ.pred_dom_to_subtype
  exact ⟨fun d hd => F_unfold B hγ d ▸ key.1 d hd, fun φ hφ h_phi => h_decomposition_identity B hγ φ ▸ key.2 φ hφ h_phi⟩

theorem f_d0_membership {𝒦 : Set M.F} (cone_indep_bounds : closed_convex_cone_with_fib 𝒦) (i : ℕ) (d₀ : finsupp_zmod_p p) (h₀ : d₀ ≠ 0)
    (hi : support_bounded_by_range_probabilistic_independence_bounds_3 p i d₀)
    (hF : ∀ (c : ZMod p) (d : finsupp_zmod_p p), d ≠ 0 → (∀ l ∈ d.support, i ≤ l) → B.F 1 (c • d₀ + d) ∈ 𝒦)
    (hH : ∀ φ, is_nonzero_vanishing_eventually p φ → vanishes_on_low_degree_basis p i φ → B.H 1 φ ∈ 𝒦) {γ} (hγ : measurable_bdd_above_on_Ico p γ) : B.F γ d₀ ∈ 𝒦 := by
  have hS := convex_cone_relation.preimage_2 (diagonal_set_closed_property cone_indep_bounds) B.φ (B.is_pow_of_succ Unit) B.φ
    (B.is_pow_of_succ Unit)
  rw [F_unfold B hγ]
  exact convex_cone_relation.span_single hS B.mass B.mass (unit_basis_extension B.B) (unit_basis_extension B.B) (i := i)
    (fun φ hφ h_phi => by have := hH φ hφ h_phi; rwa [h_decomposition_identity B one_is_unit_mod_p] at this) h₀ hi
    (fun c d hd hdi => by have := hF c d hd hdi; rwa [F_unfold B one_is_unit_mod_p] at this) hγ.pred_dom_to_subtype

theorem pairing_membership_transfer (B' : admissible_data_probabilistic_independence_bounds p M') {𝒦 : Set (M.F × M'.F)} (cone_indep_bounds : closed_convex_cone_pair_with_fib 𝒦) (g : eventually_basis_fixing_subgroup p) (i : ℕ)
    (hF : ∀ d, ¬ support_bounded_by_range_probabilistic_independence_bounds_3 p i d → (B.F 1 d, B'.F 1 (g.1 d)) ∈ 𝒦)
    (hH : ∀ φ, is_nonzero_vanishing_eventually p φ → vanishes_on_low_degree_basis p i φ → (B.H 1 φ, B'.H 1 (φ ∘ₗ g.1.symm.toLinearMap)) ∈ 𝒦) {γ}
        (hγ : measurable_bdd_above_on_Ico p γ) :
    (∀ d, d ≠ 0 → (B.F γ d, B'.F γ (g.1 d)) ∈ 𝒦) ∧
      ∀ φ, is_nonzero_vanishing_eventually p φ → vanishes_on_low_degree_basis p i φ → (B.H γ φ, B'.H γ (φ ∘ₗ g.1.symm.toLinearMap)) ∈ 𝒦 := by
  have hS := convex_cone_relation.base_tag_true (a := B.a) (b := B'.a)
    (convex_cone_relation.preimage_2 (product_set_closed_property cone_indep_bounds) B.φ (B.is_pow_of_succ Unit) B'.φ
      (B'.is_pow_of_succ Unit)) 1 g
  have key := convex_cone_relation.all hS B.mass B'.mass (unit_basis_extension B.B) (unit_basis_extension B'.B)
    (i := i) (fun φ hφ h_phi => by
      have := hH φ hφ h_phi
      rw [h_decomposition_identity B one_is_unit_mod_p, h_decomposition_identity B' one_is_unit_mod_p] at this
      show (_, _) ∈ 𝒦
      rwa [group_action_on_matroid.group_action_identity_group_action_on_filtration, full_equivalence_data.module_map_eq _ g φ hφ])
    (fun d hd => by
      have moller_character_formula : d ≠ 0 := by rintro rfl; exact hd (by simp)
      have := hF d hd
      rw [F_unfold B one_is_unit_mod_p, F_unfold B' one_is_unit_mod_p] at this
      show (_, _) ∈ 𝒦
      rwa [group_action_on_matroid.group_action_identity_group_action_on_filtration, full_equivalence_data.module_map_equiv _ g d moller_character_formula]) hγ.pred_dom_to_subtype
  exact ⟨fun d hd => by
      rw [F_unfold B hγ, F_unfold B' hγ]; simpa only [Set.mem_setOf_eq, group_action_on_matroid.group_action_identity_group_action_on_filtration, full_equivalence_data.module_map_equiv _ g d hd] using key.1 d hd,
    fun φ hφ h_phi => by
      rw [h_decomposition_identity B hγ, h_decomposition_identity B' hγ]; simpa only [Set.mem_setOf_eq, group_action_on_matroid.group_action_identity_group_action_on_filtration, full_equivalence_data.module_map_eq _ g φ hφ] using key.2 φ hφ h_phi⟩

def is_orthogonal_to_span (y : M.F) : Prop := ∀ d φ, is_nonzero_vanishing_eventually p φ → φ d ≠ 0 → step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (B.F 1 d) (B.H 1 φ) y

private theorem sum_of_two_maps_is_valid {n : ℕ} (hn : n ≠ 0) : is_nonzero_vanishing_eventually p (dual_eval_map p 0 + dual_eval_map p n) := by
  refine ⟨fun h => ?_, Filter.eventually_atTop.2 ⟨n + 1, fun m hm => ?_⟩⟩
  · have := LinearMap.congr_fun h (e p 0)
    simp [basis_eval_at_index_probabilistic_independence_bounds, hn] at this
  · simp [basis_eval_at_index_probabilistic_independence_bounds, show (0 : ℕ) ≠ m by omega, show n ≠ m by omega]

private theorem metric_orthogonality_implies_nonpositive {X : Type} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X] {x z : ℕ → X}
    {y : X} {t c : ℝ} (ht : ∀ i, inner_product_form y (x i) = t) (hc : ∀ k, norm_from_origin (x k) ^ 2 ≤ c)
    (base_result_concludes_main_package : ∀ k w, inner_product_form w (x k) + inner_product_form w (z k) ≤ 0) (ho : ∀ i k, i < k → inner_product_form (x i) (z k) = 0) :
    t ≤ 0 := by
  have hx : ∀ k, inner_product_form (normed_smul_metric_space.average_in_convex_set x k) (x k) ≤ 0 := fun k => by
    have := normed_smul_metric_space.sum_dist_le_dist_midpoint (z k) x k
    rw [Finset.sum_eq_zero fun i hi => by rw [inner_symm_normed_cone_structure, ho i k (Finset.mem_range.1 hi)], inner_symm_normed_cone_structure] at this
    linarith [base_result_concludes_main_package k (normed_smul_metric_space.average_in_convex_set x k)]
  replace hc : ∀ n : ℕ, norm_from_origin (normed_smul_metric_space.average_in_convex_set x n) ^ 2 ≤ n * c := fun n => by
    induction n with
    | zero => simp [normed_smul_metric_space.average_in_convex_set]
    | succ n ih => rw [normed_smul_metric_space.average_in_convex_set, norm_sq_expansion]; push_cast; linarith [hc n, hx n]
  exact nonpositive_limit_under_growth_bound (C := c) (ξ := y) (fun n => by rw [centroid_eq_average, mul_comm]; exact hc n)
    fun i => (ht i).ge.trans_eq (inner_symm_normed_cone_structure _ _)

private theorem orthogonal_implies_zero_inner_product (B : admissible_data_probabilistic_independence_bounds p M) {y : M.F} (hy : B.is_orthogonal_to_span y) :
    (∀ d : finsupp_zmod_p p, d ≠ 0 → inner_product_form y (B.F 1 d) = 0) ∧
      (∀ φ : witt_vector_height_bounds p, is_nonzero_vanishing_eventually p φ → inner_product_form y (B.H 1 φ) = 0) := by
  have hsum : ∀ (d : finsupp_zmod_p p) (φ : witt_vector_height_bounds p), is_nonzero_vanishing_eventually p φ → φ d ≠ 0 →
      inner_product_form y (B.F 1 d) + inner_product_form y (B.H 1 φ) = 0 := fun d φ hφ hd =>
    ((admissible_data_probabilistic_independence_bounds.top_relation B one_is_unit_mod_p hφ hd).step_partition_characterization y).1 (hy d φ hφ hd)
  set t := inner_product_form y (B.F 1 (e p 0))
  have hF : ∀ n, inner_product_form y (B.F 1 (e p n)) = t := fun n => by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rfl
    linarith [hsum (e p 0) _ (sum_of_two_maps_is_valid hn.ne') (by simp [basis_eval_at_index_probabilistic_independence_bounds, hn.ne']),
      hsum (e p n) _ (sum_of_two_maps_is_valid hn.ne') (by simp [basis_eval_at_index_probabilistic_independence_bounds, hn.ne])]
  have hH : ∀ n, inner_product_form y (B.H 1 (dual_eval_map p n)) = -t := fun n => by
    linarith [hsum (e p n) _ (basis_vector_is_finite_support n) (by simp [basis_eval_at_index_probabilistic_independence_bounds]), hF n]
  have hFH : ∀ i k, i ≠ k → inner_product_form (B.F 1 (e p i)) (B.H 1 (dual_eval_map p k)) = 0 := fun i k hik =>
    admissible_data_probabilistic_independence_bounds.f_h_vanishing_zero B one_is_unit_mod_p one_is_unit_mod_p (basis_vector_is_finite_support k) (basis_ne_zero_x i)
      (by simp [basis_eval_at_index_probabilistic_independence_bounds, hik.symm])
  have log_lead_exists : ∀ k, norm_from_origin (B.F 1 (e p k)) ^ 2 = norm_from_origin (B.F 1 (e p 0)) ^ 2 := fun k => by
    simp only [← norm_sq_eq_sq_norm, B.f_f_inner_product one_is_unit_mod_p one_is_unit_mod_p (basis_ne_zero_x _)]
  have nat_le_mul_height_2 : ∀ k, norm_from_origin (B.H 1 (dual_eval_map p k)) ^ 2 = norm_from_origin (B.H 1 (dual_eval_map p 0)) ^ 2 := fun k => by
    simp only [← norm_sq_eq_sq_norm, B.h_h_inner_product one_is_unit_mod_p one_is_unit_mod_p (basis_vector_is_finite_support _)]
  have h_le_two_s_minus_t : ∀ k, step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (B.F 1 (e p k)) (B.H 1 (dual_eval_map p k)) := fun k =>
    admissible_data_probabilistic_independence_bounds.top_relation B one_is_unit_mod_p (basis_vector_is_finite_support k) (by simp [basis_eval_at_index_probabilistic_independence_bounds])
  have htF := metric_orthogonality_implies_nonpositive hF (fun k => (log_lead_exists k).le) (fun k => (h_le_two_s_minus_t k).determinant_increases_distance)
    fun i k h => hFH i k h.ne
  have w_height_bound := metric_orthogonality_implies_nonpositive (z := fun k => B.F 1 (e p k)) hH (fun k => (nat_le_mul_height_2 k).le)
    (fun k w => by linarith [(h_le_two_s_minus_t k).determinant_increases_distance w])
    fun i k h => by rw [inner_symm_normed_cone_structure]; exact hFH k i h.ne'
  have ht : t = 0 := le_antisymm htF (by linarith)
  refine ⟨fun d hd => ?_, fun φ hφ => ?_⟩
  · obtain ⟨l, hl⟩ := Finsupp.ne_iff.1 hd
    have := hsum d _ (basis_vector_is_finite_support l) (by simpa [dual_eval_map] using hl)
    linarith [hH l]
  · obtain ⟨l, hl⟩ := is_nonzero_vanishing_eventually.swap_product_zmod_approx hφ
    linarith [hsum (e p l) φ hφ hl, hF l]

private theorem nonneg_inner_product_pair_implies_orthogonal {n n' y : M.F} (h : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair n n') (hn : 0 ≤ inner_product_form y n)
    (hn' : 0 ≤ inner_product_form y n') : inner_product_form y n = 0 ∧ inner_product_form y n' = 0 ∧ step_function_structure_entropy_decomposition_determinant.good_matrix_predicate n n' y := by
  have := h.determinant_increases_distance y
  exact ⟨by linarith, by linarith, (h.step_partition_characterization y).2 (by linarith)⟩

theorem is_orthogonal_to_span.weighted_step_function {B : admissible_data_probabilistic_independence_bounds p M} {y : M.F} (h : B.is_orthogonal_to_span y) {γ} (hγ : measurable_bdd_above_on_Ico p γ) :
    (∀ d, d ≠ 0 → inner_product_form y (B.F γ d) = 0) ∧ (∀ φ, is_nonzero_vanishing_eventually p φ → inner_product_form y (B.H γ φ) = 0) ∧
      ∀ d φ, is_nonzero_vanishing_eventually p φ → φ d ≠ 0 → step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (B.F γ d) (B.H γ φ) y := by
  obtain ⟨h_one_mem, identity_in_h⟩ := orthogonal_implies_zero_inner_product B h
  obtain ⟨hF, hH⟩ := admissible_data_probabilistic_independence_bounds.parallel_set B (halfspace_is_closed_cone (admissible_data_probabilistic_independence_bounds.val_eq_M_val B) y) 0
    (fun d hd => (h_one_mem d fun h0 => hd (by simp [h0, support_bounded_by_range_probabilistic_independence_bounds_3])).ge) (fun φ hφ _ => (identity_in_h φ hφ).ge) hγ
  have h_lift_preserves_pair : ∀ (d : finsupp_zmod_p p) (φ : witt_vector_height_bounds p), is_nonzero_vanishing_eventually p φ → φ d ≠ 0 →
      inner_product_form y (B.F γ d) = 0 ∧ inner_product_form y (B.H γ φ) = 0 ∧ step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (B.F γ d) (B.H γ φ) y :=
    fun d φ hφ hd => nonneg_inner_product_pair_implies_orthogonal (admissible_data_probabilistic_independence_bounds.top_relation B hγ hφ hd)
      (hF d fun h0 => hd (by simp [h0])) (hH φ hφ fun l hl => absurd hl (Nat.not_lt_zero l))
  refine ⟨fun d hd => ?_, fun φ hφ => ?_, fun d φ hφ hd => (h_lift_preserves_pair d φ hφ hd).2.2⟩
  · obtain ⟨l, hl⟩ := Finsupp.ne_iff.1 hd
    exact (h_lift_preserves_pair d _ (basis_vector_is_finite_support l) (by simpa [dual_eval_map] using hl)).1
  · obtain ⟨l, hl⟩ := is_nonzero_vanishing_eventually.swap_product_zmod_approx hφ
    exact (h_lift_preserves_pair _ φ hφ hl).2.1

theorem nonneg_inner_product_implies_orthogonal {y : M.F} (hF : ∀ d, d ≠ 0 → 0 ≤ inner_product_form y (B.F 1 d))
    (hH : ∀ φ, is_nonzero_vanishing_eventually p φ → 0 ≤ inner_product_form y (B.H 1 φ)) :
    B.is_orthogonal_to_span y :=
  fun d φ hφ hd => (nonneg_inner_product_pair_implies_orthogonal (admissible_data_probabilistic_independence_bounds.top_relation B one_is_unit_mod_p hφ hd)
    (hF d fun h => hd (by simp [h])) (hH φ hφ)).2.2

theorem orthogonal_set_is_nonempty : closed_convex_cone_with_fib {y | B.is_orthogonal_to_span y} := by
  have hK : ∀ (d : finsupp_zmod_p p) (φ : witt_vector_height_bounds p) (hφ : is_nonzero_vanishing_eventually p φ) (hd : φ d ≠ 0),
      closed_convex_cone_with_fib {x | step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (B.F 1 d) (B.H 1 φ) x} := fun d φ hφ hd =>
    sublevel_set_is_closed_cone (admissible_data_probabilistic_independence_bounds.val_eq_M_val B) (admissible_data_probabilistic_independence_bounds.top_relation B one_is_unit_mod_p hφ hd)
  refine ⟨⟨fun d φ hφ hd => (hK d φ hφ hd).cone.zero,
    fun c x hx d φ hφ hd => (hK d φ hφ hd).cone.smul c x (hx d φ hφ hd),
    fun x hx x' hx' d φ hφ hd => (hK d φ hφ hd).cone.box x (hx d φ hφ hd) x' (hx' d φ hφ hd)⟩,
    ?_, fun N z s hz d φ hφ hd => (hK d φ hφ hd).fib N z s fun v boolean_component_weight => hz v boolean_component_weight d φ hφ hd⟩
  simp only [admissible_data_probabilistic_independence_bounds.is_orthogonal_to_span, Set.ofPred_forall]
  exact isClosed_iInter fun d => isClosed_iInter fun φ => isClosed_iInter fun hφ =>
    isClosed_iInter fun hd => (hK d φ hφ hd).closed

def scaled_norm_sq_fourier_mellin_transform_3 (l : ℝ≥0) : ℝ :=
  norm_from_origin (fibonacci_map_zmod_p p Finset.univ (fun v => l • B.F 1 (one_point_linear_evaluation p (Finsupp.single 0 1) (Finsupp.single 1 1) v))
                   OnePoint.infty) ^ 2

private theorem index_map_identity (v : OnePoint (ZMod p)) :
    one_point_linear_evaluation p (Finsupp.single 0 1) (Finsupp.single 1 1) v = one_point_to_finsupp v := by
  cases v <;> rfl

private theorem scaled_norm_sq_equals_vector_norm (B : admissible_data_probabilistic_independence_bounds p M) (l : ℝ≥0) : B.scaled_norm_sq_fourier_mellin_transform_3 l = (l • B.X).average_gap := by
  have h1 : ∀ v, l • B.F 1 (one_point_linear_evaluation p (Finsupp.single 0 1) (Finsupp.single 1 1) v) =
      finite_strict_complete_distance.lift_filter_from_submodule B.φ (B.is_pow_of_succ Unit) ((l • B.X).F (one_point_to_finsupp v)) := by
    intro v
    rw [index_map_identity, B.F_one_d_eq (one_point_embedding_nonzero v)]
    exact (step_function_structure_entropy_decomposition_determinant.f_commutes_with_scaling _ _ _ l _).symm
  rw [admissible_data_probabilistic_independence_bounds.scaled_norm_sq_fourier_mellin_transform_3, funext h1, full_equivalence_data.average_gap, full_equivalence_data.compose_with_map, evaluate_at_infty, fibonacci_map_zmod_p, commorphism_preserves_weighted_sum, finite_strict_complete_distance.lift_filter_from_submodule,
    (step_function_structure_entropy_decomposition_determinant.map_distance_and_norm_preserved _ _ _ _ 0).2]
  rfl

private theorem base_norm_sq_equals_measure_mass (B : admissible_data_probabilistic_independence_bounds p M) : normed_smul_metric_space.norm_from_origin (B.X.f 0) ^ 2 = B.m.real Set.univ := by
  have h := B.B.invariant_x (bounded_measurable_function.const 1) (bounded_measurable_function.const 1)
  rw [full_equivalence_data.f_zero_distance, B.B.one.1, normed_smul_metric_space.norm_sq_eq_sq_norm] at h
  rw [h]
  simp [bounded_measurable_function.const, admissible_data_probabilistic_independence_bounds.m]

theorem scaled_norm_sq_formula {l : ℝ≥0} (hl : 0 < l) : B.scaled_norm_sq_fourier_mellin_transform_3 l =
    (p + 1) ^ 2 * l ^ 2 / 2 * B.m.real Set.univ +
    ∫ μ, 2 * ((p + 1) * l / 2 - μ * (p : ℝ) ^ ⌈Real.logb p (l / μ)⌉) ^ 2 ∂B.m := by
  rw [scaled_norm_sq_equals_vector_norm, full_equivalence_data.size_squared_decomposition B.mass, ← full_equivalence_data.star_norm_equals_S B.mass B.X l OnePoint.infty,
    B.B.star_squared_integral_formula B.mass l hl]
  have hf : (l • B.X).f 0 = l • B.X.f 0 := rfl
  rw [hf, normed_smul_metric_space.norm_smul_nnreal, mul_pow, base_norm_sq_equals_measure_mass]
  simp only [admissible_data_probabilistic_independence_bounds.m]; ring

theorem measure_determined_by_scaled_norm (B' : admissible_data_probabilistic_independence_bounds p M') (hm : B.m Set.univ = B'.m Set.univ)
    (h : ∀ l, B.scaled_norm_sq_fourier_mellin_transform_3 l ≤ B'.scaled_norm_sq_fourier_mellin_transform_3 l) :
    B.m = B'.m := by
  refine measure_uniqueness_via_integral_bound B.B.supp B'.B.supp hm fun l hl => ?_
  have finrank_eq_2 : B.m.real Set.univ = B'.m.real Set.univ := by
    simp only [measureReal_def, hm]
  have := h l
  rw [scaled_norm_sq_formula B hl, scaled_norm_sq_formula B' hl, finrank_eq_2] at this
  exact (add_le_add_iff_left _).1 this

end admissible_data_probabilistic_independence_bounds

end entropy_decomposition_determinant.probabilistic_independence_bounds
