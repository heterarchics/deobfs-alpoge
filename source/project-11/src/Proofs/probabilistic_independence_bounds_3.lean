module

public import Proofs.alg_closed_root_existence
public import Proofs.transport_cost_inner_product
public import Proofs.zmod_p_adic_arithmetic
import Proofs.convex_cone_relation
import Proofs.triangular_wave_convolution
import Proofs.kkt_set_existence

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
set_option linter.dupNamespace false
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space katet_metric_space
variable (p : ℕ) [Fact p.Prime]

abbrev algebraic_closure_zmod_p_probabilistic_independence_bounds_2 : Type := AlgebraicClosure (ZMod p)
def measurable_bdd_above_condition (γ : ℝ → ℝ≥0) : Prop := Measurable γ ∧ BddAbove (γ '' Set.Ico 1 p)
def inverse_density_measure : Measure ℝ := (volume.restrict (Set.Ico (1 : ℝ) p)).withDensity fun μ => ENNReal.ofReal μ⁻¹
def map_fiber_function {M : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)} (N : Finset (OnePoint (ZMod p))) (z : OnePoint (ZMod p) → M.F)
    (s : OnePoint (ZMod p)) : M.F :=
  limit_of_frobenius_twists p (N.map (onepoint_embedding_zmodp_to_k p)) (fun v => z (Function.invFun (onepoint_embedding_zmodp_to_k p) v)) (onepoint_embedding_zmodp_to_k p s)
def support_bounded_by_range_probabilistic_independence_bounds_2 (i : ℕ) (d : finsupp_zmod_p p) : Prop := d.support ⊆ Finset.range i
def vanishes_on_basis_below (i : ℕ) (φ : monic_homogeneous_degree_condition p) : Prop := ∀ l < i, φ (Finsupp.single l 1) = 0
def one_point_linear_evaluation (d d' : finsupp_zmod_p p) : OnePoint (ZMod p) → finsupp_zmod_p p
  | OnePoint.infty => d'
  | (s : ZMod p) => d + s • d'

structure admissible_data_probabilistic_independence_bounds (M : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) where
  M₀ : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
  mass : M₀.top_val = 1
  a : group_action_on_matroid (eventually_basis_fixing_subgroup p) M₀
  X : full_equivalence_data a
  B : measure_supported_on_interval_with_add_smul_inner_product_axioms X
  φ : M₀.tomatroid_structure_entropy_decomposition_determinant_2.Hom M.tomatroid_structure_entropy_decomposition_determinant_2
  log_cubed_bound : ∀ (ι : Type) [Fintype ι] (S : M₀.Sub ι), finite_strict_complete_distance.log_cubed_bound (M := M) (φ.app ι S) = finite_strict_complete_distance.log_cubed_bound S

variable {p} {M M' : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)}
structure convex_cone_class (𝒦 : Set M.F) : Prop where
  cone : cone_structure_probabilistic_independence_bounds 𝒦
  closed : IsClosed 𝒦
  fib : ∀ N z s, (∀ v ∈ N, z v ∈ 𝒦) → map_fiber_function p N z s ∈ 𝒦
structure product_cone_class (𝒦 : Set (M.F × M'.F)) : Prop where
  zero : (0, 0) ∈ 𝒦
  smul : ∀ (c : ℝ≥0) x x', (x, x') ∈ 𝒦 → (c • x, c • x') ∈ 𝒦
  box : ∀ x x' y y', (x, x') ∈ 𝒦 → (y, y') ∈ 𝒦 → (x ⊞₂ y, x' ⊞₂ y') ∈ 𝒦
  closed : IsClosed 𝒦
  fib : ∀ N z z' s, (∀ v ∈ N, (z v, z' v) ∈ 𝒦) → (map_fiber_function p N z s, map_fiber_function p N z' s) ∈ 𝒦
set_option linter.unusedVariables false in
theorem sublevel_set_is_cone (hM : M.top_val = 1) (u : M.F) : convex_cone_class {x | 0 ≤ inner_product_form u x} where
  cone := (halfspace_is_cone_and_closed u).1
  closed := (halfspace_is_cone_and_closed u).2
  fib N z s hz := by
    refine le_trans ?_ ((sum_eval_le_agg_eval p _ _ _ u).trans_eq (dist_symm_normed_cone_structure _ _))
    refine Finset.sum_nonneg fun v boolean_component_weight => ?_
    obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 boolean_component_weight
    rw [Function.leftInverse_invFun (onepoint_embedding_zmodp_to_k p).injective, dist_symm_normed_cone_structure]
    exact hz w hw
set_option linter.unusedVariables false in
theorem level_set_is_cone (hM : M.top_val = 1) {n n' : M.F} (h : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair n n') : convex_cone_class {x | step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels n n' x} where
  cone := ⟨(h.step_decomposition_iff _).2 (dist_relation_zero n n'), fun c x hx => (h.step_decomposition_iff _).2 (sieve_parameter_conditions.smul ((h.step_decomposition_iff x).1 hx) c),
    fun x hx y hy => (h.step_decomposition_iff _).2 (sieve_parameter_conditions.box h ((h.step_decomposition_iff x).1 hx) ((h.step_decomposition_iff y).1 hy))⟩
  closed := (mirror_set_is_sublattice h).closed
  fib N z s hz := distance_preserved_under_construction p _ _ _ h fun v boolean_component_weight => by
    obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 boolean_component_weight
    rw [Function.leftInverse_invFun (onepoint_embedding_zmodp_to_k p).injective]
    exact hz w hw
private theorem convex_cone_class.equivalence_pair_proj {𝒦 : Set M.F} (h : convex_cone_class 𝒦) : product_cone_class {x : M.F × M'.F | x.1 ∈ 𝒦} :=
  ⟨h.cone.zero, fun c x _ => h.cone.smul c x, fun _ _ _ _ hx hy => h.cone.box _ hx _ hy,
    h.closed.preimage continuous_fst, fun N z _ s => h.fib N z s⟩
private theorem product_cone_class.product_cone_implies_convex_cone_relation {𝒦 : Set (M.F × M'.F)} (h : product_cone_class 𝒦) : convex_cone_relation p 𝒦 :=
  ⟨h.closed, fun c x => h.smul c x.1 x.2, fun _ hx _ hy => h.box _ _ _ _ hx hy,
    fun z z' s hz => h.fib Finset.univ z z' s fun v _ => hz v⟩

section section_name_14
set_option linter.unusedSectionVars false
theorem measurable_bdd_above_condition.const (c : ℝ≥0) : measurable_bdd_above_condition p fun _ => c := bounded_measurable_function.const_measurable_bdd_above c
theorem measurable_bdd_above_condition.add {γ γ' : ℝ → ℝ≥0} (h : measurable_bdd_above_condition p γ) (h' : measurable_bdd_above_condition p γ') : measurable_bdd_above_condition p (γ + γ') :=
  bounded_measurable_function.add_meas_bdd_above ⟨γ, h⟩ ⟨γ', h'⟩
theorem measurable_bdd_above_condition.mul {γ γ' : ℝ → ℝ≥0} (h : measurable_bdd_above_condition p γ) (h' : measurable_bdd_above_condition p γ') : measurable_bdd_above_condition p (γ * γ') := by
  obtain ⟨C, hC⟩ := h.2
  obtain ⟨C', hC'⟩ := h'.2
  refine ⟨h.1.mul h'.1, C * C', ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩
  exact mul_le_mul' (hC ⟨μ, hμ, rfl⟩) (hC' ⟨μ, hμ, rfl⟩)
theorem measurable_bdd_above_condition.smul {γ : ℝ → ℝ≥0} (h : measurable_bdd_above_condition p γ) (c : ℝ≥0) : measurable_bdd_above_condition p (c • γ) := bounded_measurable_function.smul_meas_bdd_above c ⟨γ, h⟩
omit [Fact p.Prime] in
private theorem measurable_bdd_above_condition.weight_dominate {γ γ' : ℝ → ℝ≥0} (h : measurable_bdd_above_condition p γ) (h' : Measurable γ') (le : ∀ μ, γ' μ ≤ γ μ) :
    measurable_bdd_above_condition p γ' := by
  obtain ⟨C, hC⟩ := h.2
  refine ⟨h', C, ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩
  exact (le μ).trans (hC ⟨μ, hμ, rfl⟩)
theorem measurable_bdd_above_condition.sub_2 {γ γ' : ℝ → ℝ≥0} (h : measurable_bdd_above_condition p γ) (h' : Measurable γ') : measurable_bdd_above_condition p (γ - γ') :=
  h.weight_dominate (h.1.sub h') fun _ => tsub_le_self
theorem measurable_bdd_above_condition.min {γ γ' : ℝ → ℝ≥0} (h : measurable_bdd_above_condition p γ) (h' : Measurable γ') : measurable_bdd_above_condition p (γ ⊓ γ') :=
  h.weight_dominate (h.1.inf h') fun _ => inf_le_left
theorem measurable_bdd_above_condition.admissible_indicator {γ : ℝ → ℝ≥0} (h : measurable_bdd_above_condition p γ) {I : Set ℝ} (hI : MeasurableSet I) :
    measurable_bdd_above_condition p (I.indicator γ) := h.weight_dominate (h.1.indicator hI) (Set.indicator_le_self I γ)
theorem measurable_bdd_above_condition.to_nnreal_instance : measurable_bdd_above_condition p Real.toNNReal := by
  refine ⟨measurable_real_toNNReal, Real.toNNReal p, ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩
  exact Real.toNNReal_le_toNNReal hμ.2.le
private def measurable_bdd_above_condition.admissible_to_subtype {γ : ℝ → ℝ≥0} (h : measurable_bdd_above_condition p γ) : bounded_measurable_function (p := p) := ⟨γ, h⟩
end section_name_14

namespace admissible_data_probabilistic_independence_bounds
variable (B : admissible_data_probabilistic_independence_bounds p M)
open Classical in
def F (γ : ℝ → ℝ≥0) (d : finsupp_zmod_p p) : M.F :=
  if h : measurable_bdd_above_condition p γ then finite_strict_complete_distance.cone_maps_to_cone B.φ (B.log_cubed_bound Unit) ((B.B.invariant_extends_to_all_levels ⟨γ, h⟩).F d) else 0
open Classical in
def H (γ : ℝ → ℝ≥0) (φ : monic_homogeneous_degree_condition p) : M.F :=
  if h : measurable_bdd_above_condition p γ then finite_strict_complete_distance.cone_maps_to_cone B.φ (B.log_cubed_bound Unit) ((B.B.invariant_extends_to_all_levels ⟨γ, h⟩).H φ) else 0
def m : Measure ℝ := B.B.m
instance : IsFiniteMeasure B.m := B.B.fin
theorem complement_Ico_measure_zero : B.m (Set.Ico 1 (p : ℝ))ᶜ = 0 := B.B.supp
include B in
theorem val_eq_M_val : M.top_val = 1 := by
  rw [← B.mass, finite_strict_complete_distance.top_val, finite_strict_complete_distance.top_val, ← B.log_cubed_bound Unit ⊤]
  exact congrArg finite_strict_complete_distance.log_cubed_bound (B.φ.app Unit).map_top'.symm
private theorem F_eq_via_subtype {γ} (hγ : measurable_bdd_above_condition p γ) (d) :
    B.F γ d = finite_strict_complete_distance.cone_maps_to_cone B.φ (B.log_cubed_bound Unit) ((B.B.invariant_extends_to_all_levels hγ.admissible_to_subtype).F d) := dite_eq_left hγ
private theorem H_eq_via_subtype {γ} (hγ : measurable_bdd_above_condition p γ) (φ) :
    B.H γ φ = finite_strict_complete_distance.cone_maps_to_cone B.φ (B.log_cubed_bound Unit) ((B.B.invariant_extends_to_all_levels hγ.admissible_to_subtype).H φ) := dite_eq_left hγ
theorem F_one_eq_X {d} (hd : d ≠ 0) : B.F 1 d = finite_strict_complete_distance.cone_maps_to_cone B.φ (B.log_cubed_bound Unit) (B.X.F d) :=
  (B.F_eq_via_subtype (measurable_bdd_above_condition.const 1) d).trans (congrArg _ (B.B.one.F hd))
theorem H_one_eq_X {φ} (hφ : is_nonzero_vanishing_eventually p φ) : B.H 1 φ = finite_strict_complete_distance.cone_maps_to_cone B.φ (B.log_cubed_bound Unit) (B.X.H φ) :=
  (B.H_eq_via_subtype (measurable_bdd_above_condition.const 1) φ).trans (congrArg _ (B.B.one.H hφ))
variable {γ γ' : ℝ → ℝ≥0} (hγ : measurable_bdd_above_condition p γ) (hγ' : measurable_bdd_above_condition p γ')
include hγ
theorem F_zmod_smul_invariant {c : ZMod p} (hc : c ≠ 0) (d) : B.F γ (c • d) = B.F γ d := by
  rw [B.F_eq_via_subtype hγ, B.F_eq_via_subtype hγ, full_equivalence_data.F_nnreal_smul _ c d hc]
theorem F_nnreal_smul (c : ℝ≥0) {d} (hd : d ≠ 0) : B.F (c • γ) d = c • B.F γ d := by
  rw [B.F_eq_via_subtype (hγ.smul c), B.F_eq_via_subtype hγ, (B.B.smul c hγ.admissible_to_subtype (hγ.smul c).admissible_to_subtype fun _ => rfl).F hd,
    full_equivalence_data.smul_F_component, isometry_preserves_smul_matroid_filtration_valuation]
theorem H_nnreal_smul (c : ℝ≥0) {φ} (hφ : is_nonzero_vanishing_eventually p φ) : B.H (c • γ) φ = c • B.H γ φ := by
  rw [B.H_eq_via_subtype (hγ.smul c), B.H_eq_via_subtype hγ, (B.B.smul c hγ.admissible_to_subtype (hγ.smul c).admissible_to_subtype fun _ => rfl).H hφ,
    full_equivalence_data.smul_H_component, isometry_preserves_smul_matroid_filtration_valuation]
theorem H_dominates_image {d φ} (hφ : is_nonzero_vanishing_eventually p φ) (h : φ d ≠ 0) : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (B.F γ d) (B.H γ φ) := by
  rw [B.F_eq_via_subtype hγ, B.H_eq_via_subtype hγ, isometry_preserves_relation_iff]
  exact full_equivalence_data.f_h_orthogonality_nonzero_coeff _ hφ h
theorem f_add_d_shifts_under_independent_pair {d d'} (h : LinearIndependent (ZMod p) ![d, d']) :
    B.F γ (d + d') ⊞₂ B.F γ d' = B.F γ d ⊞₂ B.F γ d' := by
  simp only [B.F_eq_via_subtype hγ, ← isometry_preserves_addition_matroid_filtration_valuation, full_equivalence_data.filter_additivity_over_independent_pair _ h]
include hγ'
theorem indicator_add_union {d} (hd : d ≠ 0) : B.F (γ + γ') d = B.F γ d ⊞₂ B.F γ' d := by
  rw [B.F_eq_via_subtype (hγ.add hγ'), B.F_eq_via_subtype hγ, B.F_eq_via_subtype hγ', ← isometry_preserves_addition_matroid_filtration_valuation,
    (B.B.add hγ.admissible_to_subtype hγ'.admissible_to_subtype (hγ.add hγ').admissible_to_subtype fun _ => rfl).F hd]
theorem h_additive_in_gamma {φ} (hφ : is_nonzero_vanishing_eventually p φ) : B.H (γ + γ') φ = B.H γ φ ⊞₂ B.H γ' φ := by
  rw [B.H_eq_via_subtype (hγ.add hγ'), B.H_eq_via_subtype hγ, B.H_eq_via_subtype hγ', ← isometry_preserves_addition_matroid_filtration_valuation,
    (B.B.add hγ.admissible_to_subtype hγ'.admissible_to_subtype (hγ.add hγ').admissible_to_subtype fun _ => rfl).H hφ]
theorem f_f_invariant_under_relation {d} (hd : d ≠ 0) : inner_product_form (B.F γ d) (B.F γ' d) = ∫ μ, (γ μ * γ' μ : ℝ) ∂B.m := by
  rw [B.F_eq_via_subtype hγ, B.F_eq_via_subtype hγ', preserves_distance_matroid_filtration_valuation, (B.B.Le_implies_mem _ _).f_f_invariant_under_relation hd, B.B.up_n_eq_low_iff]
  rfl
theorem pairing_f_f_orthogonal {d d'} (h : LinearIndependent (ZMod p) ![d, d']) : inner_product_form (B.F γ d) (B.F γ' d') = 0 := by
  rw [B.F_eq_via_subtype hγ, B.F_eq_via_subtype hγ', preserves_distance_matroid_filtration_valuation, (B.B.Le_implies_mem _ _).f_f_vanishes_independent h]
theorem f_h_cross_invariant {d φ} (hφ : is_nonzero_vanishing_eventually p φ) (h : φ d ≠ 0) :
    inner_product_form (B.F γ d) (B.H γ' φ) = -∫ μ, (γ μ * γ' μ : ℝ) ∂B.m := by
  have hd : d ≠ 0 := fun h0 => h (by rw [h0, map_zero])
  rw [B.F_eq_via_subtype hγ, B.H_eq_via_subtype hγ', preserves_distance_matroid_filtration_valuation, (B.B.Le_implies_mem _ _).f_h_cross_invariant hφ hd, ite_eq_right h, B.B.up_n_eq_low_iff]
  rfl
theorem pairing_f_h_zero_when_phi_vanishes {d φ} (hφ : is_nonzero_vanishing_eventually p φ) (hd : d ≠ 0) (h : φ d = 0) : inner_product_form (B.F γ d) (B.H γ' φ) = 0 := by
  rw [B.F_eq_via_subtype hγ, B.H_eq_via_subtype hγ', preserves_distance_matroid_filtration_valuation, (B.B.Le_implies_mem _ _).f_h_cross_invariant hφ hd, ite_eq_left h]
theorem h_h_invariant_under_relation {φ} (hφ : is_nonzero_vanishing_eventually p φ) : inner_product_form (B.H γ φ) (B.H γ' φ) = ∫ μ, (γ μ * γ' μ : ℝ) ∂B.m := by
  rw [B.H_eq_via_subtype hγ, B.H_eq_via_subtype hγ', preserves_distance_matroid_filtration_valuation, (B.B.Le_implies_mem _ _).h_h_invariant_under_relation hφ, B.B.up_n_eq_low_iff]
  rfl
theorem pairing_h_h_orthogonal {φ φ'} (hφ : is_nonzero_vanishing_eventually p φ) (hφ' : is_nonzero_vanishing_eventually p φ') (h : LinearIndependent (ZMod p) ![φ, φ']) :
    inner_product_form (B.H γ φ) (B.H γ' φ') = 0 := by
  rw [B.H_eq_via_subtype hγ, B.H_eq_via_subtype hγ', preserves_distance_matroid_filtration_valuation, (B.B.Le_implies_mem _ _).h_h_vanishes_independent hφ hφ' h]
theorem f_well_defined_ae (h : γ =ᵐ[B.m] γ') {d} (hd : d ≠ 0) : B.F γ d = B.F γ' d := by
  rw [B.F_eq_via_subtype hγ, B.F_eq_via_subtype hγ', (B.B.ae_eq_implies_equiv (γ := hγ.admissible_to_subtype) (γ' := hγ'.admissible_to_subtype) h).F hd]
omit hγ hγ'
theorem flat_comm_sum_sum_sum {σ : Type} [Fintype σ] [DecidableEq σ] (d : σ → finsupp_zmod_p p) (φ : σ → monic_homogeneous_degree_condition p)
    (hφ : ∀ α, is_nonzero_vanishing_eventually p (φ α)) (h : ∀ α β, φ α (d β) = if α = β then 1 else 0) : ∃ 𝒦 : Set M.F, convex_hull_like_set 𝒦 ∧
      (∀ γ α, measurable_bdd_above_condition p γ → B.F γ (d α) ∈ 𝒦 ∧ B.H γ (φ α) ∈ 𝒦) ∧
      ∀ γ α, measurable_bdd_above_condition p γ → ∀ x ∈ 𝒦, step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels (B.F γ (d α)) (B.H γ (φ α)) x := by
  have hd : ∀ α, φ α (d α) ≠ 0 := fun α => by simp [h]
  have comm : step_function_structure_entropy_decomposition_determinant.pairwise_orthogonality (fun q : bounded_measurable_function (p := p) × σ => B.F q.1.1 (d q.2)) fun q => B.H q.1.1 (φ q.2) := by
    refine ⟨fun q => B.H_dominates_image q.1.2 (hφ _) (hd _), fun ⟨γ, α⟩ ⟨γ', β⟩ => ?_⟩
    simp only [B.F_eq_via_subtype γ.2, B.F_eq_via_subtype γ'.2, B.H_eq_via_subtype γ.2, B.H_eq_via_subtype γ'.2, isometry_preserves_ternary_relation_iff]
    refine ⟨(B.B.Le_implies_mem _ _).equiv_f_v_orthogonality (hφ α) (hd α) (fun h0 => hd β (by rw [h0, map_zero])) ?_,
      (B.B.Le_implies_mem _ _).equiv_h_psi_orthogonality (hφ α) (hd α) (hφ β) ?_⟩
    all_goals obtain rfl | kernel_nonzero := eq_or_ne α β
    · exact .inr ⟨1, (one_smul _ _).symm⟩
    · exact .inl (by simp [h, kernel_nonzero])
    · exact .inr ⟨1, (one_smul _ _).symm⟩
    · exact .inl (by simp [h, kernel_nonzero.symm])
  obtain ⟨𝒦, h₁, h₂, h₃⟩ := comm.exists_kkt_set_with_orthogonality
  exact ⟨𝒦, h₁, fun γ α hγ => h₂ (⟨γ, hγ⟩, α), fun γ α hγ => h₃ (⟨γ, hγ⟩, α)⟩
private def pull (B' : admissible_data_probabilistic_independence_bounds p M') (𝒦 : Set (M.F × M'.F)) (g : eventually_basis_fixing_subgroup p) : Set (B.M₀.F × B'.M₀.F) :=
  {x | (finite_strict_complete_distance.cone_maps_to_cone B.φ (B.log_cubed_bound Unit) (B.a.to_module_map 1 x.1), finite_strict_complete_distance.cone_maps_to_cone B'.φ (B'.log_cubed_bound Unit) (B'.a.to_module_map g x.2)) ∈ 𝒦}
private theorem pullback_preserves_convex_cone_relation (B' : admissible_data_probabilistic_independence_bounds p M') {𝒦 : Set (M.F × M'.F)} (cone_indep_bounds : product_cone_class 𝒦) (g : eventually_basis_fixing_subgroup p) :
    convex_cone_relation p (B.pull B' 𝒦 g) := (cone_indep_bounds.product_cone_implies_convex_cone_relation.reindex_T B.φ (B.log_cubed_bound Unit) B'.φ (B'.log_cubed_bound Unit)).base_tag_true 1 g
private theorem pull_membership_f (B' : admissible_data_probabilistic_independence_bounds p M') {𝒦 : Set (M.F × M'.F)} (g : eventually_basis_fixing_subgroup p) {γ} (hγ : measurable_bdd_above_condition p γ) {d}
    (hd : d ≠ 0) : ((B.B.invariant_extends_to_all_levels hγ.admissible_to_subtype).F d, (B'.B.invariant_extends_to_all_levels hγ.admissible_to_subtype).F d) ∈ B.pull B' 𝒦 g ↔
      (B.F γ d, B'.F γ (g.1 d)) ∈ 𝒦 := by
  simp only [pull, Set.mem_ofPred_eq, group_action_on_matroid.action_map_one, full_equivalence_data.module_map_equiv _ g d hd, F_eq_via_subtype _ hγ]
private theorem pull_membership_h (B' : admissible_data_probabilistic_independence_bounds p M') {𝒦 : Set (M.F × M'.F)} (g : eventually_basis_fixing_subgroup p) {γ} (hγ : measurable_bdd_above_condition p γ) {φ}
    (hφ : is_nonzero_vanishing_eventually p φ) : ((B.B.invariant_extends_to_all_levels hγ.admissible_to_subtype).H φ, (B'.B.invariant_extends_to_all_levels hγ.admissible_to_subtype).H φ) ∈ B.pull B' 𝒦 g ↔
      (B.H γ φ, B'.H γ (finite_support_shift g φ)) ∈ 𝒦 := by
  simp only [pull, Set.mem_ofPred_eq, group_action_on_matroid.action_map_one, full_equivalence_data.module_map_eq _ g φ hφ, H_eq_via_subtype _ hγ]
private theorem pull_pair_from_field_component (B' : admissible_data_probabilistic_independence_bounds p M') {𝒦 : Set (M.F × M'.F)} (g : eventually_basis_fixing_subgroup p) {d} (hd : d ≠ 0)
    (h : (B.F 1 d, B'.F 1 (g.1 d)) ∈ 𝒦) : (B.X.F d, B'.X.F d) ∈ B.pull B' 𝒦 g := by
  rw [← B.B.one.F hd, ← B'.B.one.F hd]
  exact (B.pull_membership_f B' g (measurable_bdd_above_condition.const 1) hd).2 h
private theorem pull_pair_from_height_component (B' : admissible_data_probabilistic_independence_bounds p M') {𝒦 : Set (M.F × M'.F)} (g : eventually_basis_fixing_subgroup p) {φ} (hφ : is_nonzero_vanishing_eventually p φ)
    (h : (B.H 1 φ, B'.H 1 (finite_support_shift g φ)) ∈ 𝒦) : (B.X.H φ, B'.X.H φ) ∈ B.pull B' 𝒦 g := by
  rw [← B.B.one.H hφ, ← B'.B.one.H hφ]
  exact (B.pull_membership_h B' g (measurable_bdd_above_condition.const 1) hφ).2 h
private theorem pull_extend_from_level_one (B' : admissible_data_probabilistic_independence_bounds p M') {𝒦 : Set (M.F × M'.F)} (cone_indep_bounds : product_cone_class 𝒦) (g : eventually_basis_fixing_subgroup p) (i : ℕ)
    (hF : ∀ d, ¬ support_bounded_by_range_probabilistic_independence_bounds_2 p i d → (B.F 1 d, B'.F 1 (g.1 d)) ∈ 𝒦)
    (hH : ∀ φ, is_nonzero_vanishing_eventually p φ → vanishes_on_basis_below p i φ → (B.H 1 φ, B'.H 1 (finite_support_shift g φ)) ∈ 𝒦) {γ} (hγ : measurable_bdd_above_condition p γ) :
    (∀ d, d ≠ 0 → (B.F γ d, B'.F γ (g.1 d)) ∈ 𝒦) ∧
      ∀ φ, is_nonzero_vanishing_eventually p φ → vanishes_on_basis_below p i φ → (B.H γ φ, B'.H γ (finite_support_shift g φ)) ∈ 𝒦 := by
  obtain ⟨h₁, h₂⟩ := (B.pullback_preserves_convex_cone_relation B' cone_indep_bounds g).all B.mass B'.mass B.B B'.B (i := i)
    (fun φ hφ hi => B.pull_pair_from_height_component B' g hφ (hH φ hφ hi))
    (fun d hd => B.pull_pair_from_field_component B' g (fun h0 => hd (by simp [h0])) (hF d hd)) hγ.admissible_to_subtype
  exact ⟨fun d hd => (B.pull_membership_f B' g hγ hd).1 (h₁ d hd), fun φ hφ hi => (B.pull_membership_h B' g hγ hφ).1 (h₂ φ hφ hi)⟩
theorem span_set {𝒦 : Set M.F} (cone_indep_bounds : convex_cone_class 𝒦) (i : ℕ) (hF : ∀ d, ¬ support_bounded_by_range_probabilistic_independence_bounds_2 p i d → B.F 1 d ∈ 𝒦)
    (hH : ∀ φ, is_nonzero_vanishing_eventually p φ → vanishes_on_basis_below p i φ → B.H 1 φ ∈ 𝒦) {γ} (hγ : measurable_bdd_above_condition p γ) :
    (∀ d, d ≠ 0 → B.F γ d ∈ 𝒦) ∧ ∀ φ, is_nonzero_vanishing_eventually p φ → vanishes_on_basis_below p i φ → B.H γ φ ∈ 𝒦 :=
  B.pull_extend_from_level_one B cone_indep_bounds.equivalence_pair_proj 1 i hF hH hγ
theorem field_membership_via_support_decomposition {𝒦 : Set M.F} (cone_indep_bounds : convex_cone_class 𝒦) (i : ℕ) (d₀ : finsupp_zmod_p p) (h₀ : d₀ ≠ 0) (hi : support_bounded_by_range_probabilistic_independence_bounds_2 p i d₀)
    (hF : ∀ (c : ZMod p) (d : finsupp_zmod_p p), d ≠ 0 → (∀ l ∈ d.support, i ≤ l) → B.F 1 (c • d₀ + d) ∈ 𝒦)
    (hH : ∀ φ, is_nonzero_vanishing_eventually p φ → vanishes_on_basis_below p i φ → B.H 1 φ ∈ 𝒦) {γ} (hγ : measurable_bdd_above_condition p γ) : B.F γ d₀ ∈ 𝒦 := by
  refine (B.pull_membership_f B (𝒦 := {x | x.1 ∈ 𝒦}) 1 hγ h₀).1 ?_
  refine (B.pullback_preserves_convex_cone_relation B cone_indep_bounds.equivalence_pair_proj 1).span_single B.mass B.mass B.B B.B (i := i)
    (fun φ hφ hi => B.pull_pair_from_height_component B 1 hφ (hH φ hφ hi)) h₀ hi
    (fun c d hd hd' => B.pull_pair_from_field_component B 1 (fun h0 => ?_) (hF c d hd hd')) hγ.admissible_to_subtype
  obtain ⟨l, hl⟩ := Finsupp.support_nonempty_iff.2 hd
  have hl₀ : d₀ l = 0 := by
    by_contra h
    exact (Finset.mem_range.1 (hi (Finsupp.mem_support_iff.2 h))).not_ge (hd' l hl)
  exact Finsupp.mem_support_iff.1 hl (by simpa [hl₀] using DFunLike.congr_fun h0 l)
theorem pull_extend_from_level_one_symmetric (B' : admissible_data_probabilistic_independence_bounds p M') {𝒦 : Set (M.F × M'.F)} (cone_indep_bounds : product_cone_class 𝒦) (g : eventually_basis_fixing_subgroup p) (i : ℕ)
    (hF : ∀ d, ¬ support_bounded_by_range_probabilistic_independence_bounds_2 p i d → (B.F 1 d, B'.F 1 (g.1 d)) ∈ 𝒦)
    (hH : ∀ φ, is_nonzero_vanishing_eventually p φ → vanishes_on_basis_below p i φ → (B.H 1 φ, B'.H 1 (φ ∘ₗ g.1.symm.toLinearMap)) ∈ 𝒦) {γ} (hγ : measurable_bdd_above_condition p γ) :
    (∀ d, d ≠ 0 → (B.F γ d, B'.F γ (g.1 d)) ∈ 𝒦) ∧
      ∀ φ, is_nonzero_vanishing_eventually p φ → vanishes_on_basis_below p i φ → (B.H γ φ, B'.H γ (φ ∘ₗ g.1.symm.toLinearMap)) ∈ 𝒦 :=
  B.pull_extend_from_level_one B' cone_indep_bounds g i hF hH hγ
def is_invariant (y : M.F) : Prop := ∀ d φ, is_nonzero_vanishing_eventually p φ → φ d ≠ 0 → step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels (B.F 1 d) (B.H 1 φ) y
private theorem commute_map_with_sequence (x : ℕ → B.M₀.F) (n : ℕ) :
    partial_swap_sum (fun i => finite_strict_complete_distance.cone_maps_to_cone B.φ (B.log_cubed_bound Unit) (x i)) n = finite_strict_complete_distance.cone_maps_to_cone B.φ (B.log_cubed_bound Unit) (partial_swap_sum x n) := by
  induction n with
  | zero => exact (isometry_maps_zero_to_zero_matroid_filtration_valuation _ _).symm
  | succ n ih => rw [partial_swap_sum, partial_swap_sum, ih, isometry_preserves_addition_matroid_filtration_valuation]
private theorem is_invariant.one_2 {B : admissible_data_probabilistic_independence_bounds p M} {y : M.F} (h : B.is_invariant y) :
    (∀ d, d ≠ 0 → inner_product_form y (B.F 1 d) = 0) ∧ ∀ φ, is_nonzero_vanishing_eventually p φ → inner_product_form y (B.H 1 φ) = 0 := by
  have sum : ∀ d φ, is_nonzero_vanishing_eventually p φ → φ d ≠ 0 → inner_product_form y (B.F 1 d) + inner_product_form y (B.H 1 φ) = 0 := fun d φ hφ hd =>
    ((B.H_dominates_image (measurable_bdd_above_condition.const 1) hφ hd).step_decomposition_iff y).1 (h d φ hφ hd)
  have diag : ∀ n, inner_product_form y (B.F 1 (e p n)) + inner_product_form y (B.H 1 (dual_eval_map p n)) = 0 := fun n =>
    sum _ _ (dual_basis_finite_support n) (by simp)
  have T_r_determine_point : ∀ n, inner_product_form y (B.F 1 (e p n)) = inner_product_form y (B.F 1 (e p 0)) := fun n => by
    rcases eq_or_ne n 0 with rfl | hn
    · rfl
    have h₀ : (dual_eval_map p 0 + dual_eval_map p n) (e p 0) ≠ 0 := by simp [hn]
    have hφ : is_nonzero_vanishing_eventually p (dual_eval_map p 0 + dual_eval_map p n) := ⟨fun h0 => h₀ (by simp [h0]), by
      filter_upwards [eventually_gt_atTop n] with m hm
      simp [hm.ne, (Nat.zero_lt_of_lt hm).ne]⟩
    linarith [sum _ _ hφ h₀, sum (e p n) _ hφ (by simp [hn.symm])]
  have p_adic_norm_of_element := B.X.norm_squared_formula_bounded_linear_combination_extremality (Function.Embedding.refl ℕ)
  have le : inner_product_form y (B.F 1 (e p 0)) ≤ 0 := by
    refine sublinear_norm_implies_nonpositive (x := fun i => B.F 1 (e p i)) (ξ := y) (C := norm_from_origin (B.X.f 0) ^ 2) (fun n => ?_)
      fun i => by rw [dist_symm_normed_cone_structure _ y, T_r_determine_point i]
    simp only [B.F_one_eq_X (basis_ne_zero_x _), B.commute_map_with_sequence, isometry_preserves_norm_probabilistic_independence_bounds_2]
    exact (p_adic_norm_of_element n).1.le
  have ge : -inner_product_form y (B.F 1 (e p 0)) ≤ 0 := by
    refine sublinear_norm_implies_nonpositive (x := fun i => B.H 1 (dual_eval_map p i)) (ξ := y) (C := norm_from_origin (B.X.f 0) ^ 2) (fun n => ?_)
      fun i => by rw [dist_symm_normed_cone_structure _ y]; linarith [T_r_determine_point i, diag i]
    simp only [B.H_one_eq_X (dual_basis_finite_support _), B.commute_map_with_sequence, isometry_preserves_norm_probabilistic_independence_bounds_2]
    exact (p_adic_norm_of_element n).2.le
  refine ⟨fun d hd => ?_, fun φ hφ => ?_⟩
  · obtain ⟨l, hl⟩ := Finsupp.support_nonempty_iff.2 hd
    linarith [sum d _ (dual_basis_finite_support l) (Finsupp.mem_support_iff.1 hl), diag l, T_r_determine_point l]
  · obtain ⟨l, hl⟩ := hφ.nonzero_fibonacci_coefficient
    linarith [sum _ φ hφ hl, T_r_determine_point l]
theorem is_invariant.invariant_extends_to_all_levels {B : admissible_data_probabilistic_independence_bounds p M} {y : M.F} (h : B.is_invariant y) {γ} (hγ : measurable_bdd_above_condition p γ) :
    (∀ d, d ≠ 0 → inner_product_form y (B.F γ d) = 0) ∧ (∀ φ, is_nonzero_vanishing_eventually p φ → inner_product_form y (B.H γ φ) = 0) ∧
      ∀ d φ, is_nonzero_vanishing_eventually p φ → φ d ≠ 0 → step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels (B.F γ d) (B.H γ φ) y := by
  obtain ⟨h₁, h₂⟩ := B.span_set (sublevel_set_is_cone B.val_eq_M_val y) 0 (fun d hd => (h.one_2.1 d fun h0 => hd (by simp [support_bounded_by_range_probabilistic_independence_bounds_2, h0])).ge)
    (fun φ hφ _ => (h.one_2.2 φ hφ).ge) hγ
  have zero : ∀ d φ, is_nonzero_vanishing_eventually p φ → φ d ≠ 0 → inner_product_form y (B.F γ d) = 0 ∧ inner_product_form y (B.H γ φ) = 0 := fun d φ hφ hd => by
    have hF : 0 ≤ inner_product_form y (B.F γ d) := h₁ d fun h0 => hd (by rw [h0, map_zero])
    have hH : 0 ≤ inner_product_form y (B.H γ φ) := h₂ φ hφ fun l hl => absurd hl l.not_lt_zero
    constructor <;> linarith [(B.H_dominates_image hγ hφ hd).mirror_inner_product_nonpos y]
  refine ⟨fun d hd => ?_, fun φ hφ => ?_, fun d φ hφ hd => ((B.H_dominates_image hγ hφ hd).step_decomposition_iff y).2 ?_⟩
  · obtain ⟨l, hl⟩ := Finsupp.support_nonempty_iff.2 hd
    exact (zero d _ (dual_basis_finite_support l) (Finsupp.mem_support_iff.1 hl)).1
  · obtain ⟨l, hl⟩ := hφ.nonzero_fibonacci_coefficient
    exact (zero _ φ hφ hl).2
  · rw [(zero d φ hφ hd).1, (zero d φ hφ hd).2, add_zero]
theorem nonneg_pairing_implies_invariant {y : M.F} (hF : ∀ d, d ≠ 0 → 0 ≤ inner_product_form y (B.F 1 d)) (hH : ∀ φ, is_nonzero_vanishing_eventually p φ → 0 ≤ inner_product_form y (B.H 1 φ)) :
    B.is_invariant y := fun d φ hφ hd => by
  have H_dominates_image := B.H_dominates_image (measurable_bdd_above_condition.const 1) hφ hd
  exact (H_dominates_image.step_decomposition_iff y).2 (le_antisymm (H_dominates_image.mirror_inner_product_nonpos y)
    (add_nonneg (hF d fun h0 => hd (by rw [h0, map_zero])) (hH φ hφ)))
theorem invariant_set_is_open : convex_cone_class {y | B.is_invariant y} := by
  have h : ∀ d φ, is_nonzero_vanishing_eventually p φ → φ d ≠ 0 → convex_cone_class {y | step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels (B.F 1 d) (B.H 1 φ) y} := fun d φ hφ hd =>
    level_set_is_cone B.val_eq_M_val (B.H_dominates_image (measurable_bdd_above_condition.const 1) hφ hd)
  refine ⟨⟨fun d φ hφ hd => (h d φ hφ hd).cone.zero,
    fun c x hx d φ hφ hd => (h d φ hφ hd).cone.smul c x (hx d φ hφ hd),
    fun x hx y hy d φ hφ hd => (h d φ hφ hd).cone.box x (hx d φ hφ hd) y (hy d φ hφ hd)⟩, ?_,
    fun N z s hz d φ hφ hd => (h d φ hφ hd).fib N z s fun v boolean_component_weight => hz v boolean_component_weight d φ hφ hd⟩
  simp only [is_invariant, Set.ofPred_forall]
  exact isClosed_iInter fun d => isClosed_iInter fun φ => isClosed_iInter fun hφ => isClosed_iInter fun hd =>
    (h d φ hφ hd).closed
def scaled_norm_sq_fourier_mellin_transform_2 (l : ℝ≥0) : ℝ :=
  norm_from_origin (map_fiber_function p Finset.univ (fun v => l • B.F 1 (one_point_linear_evaluation p (Finsupp.single 0 1) (Finsupp.single 1 1) v)) OnePoint.infty) ^ 2
private theorem scaled_norm_eq_scaled_X_norm (l : ℝ≥0) : B.scaled_norm_sq_fourier_mellin_transform_2 l = (l • B.X).scaled_width_nnreal := by
  have line : ∀ v, one_point_linear_evaluation p (Finsupp.single 0 1) (Finsupp.single 1 1) v = one_point_to_finsupp v := fun v => by
    induction v using OnePoint.rec <;> rfl
  rw [full_equivalence_data.scaled_width_nnreal, full_equivalence_data.compose_with_map, ← isometry_preserves_norm_probabilistic_independence_bounds_2 B.φ (B.log_cubed_bound Unit), ← fib_commutes_with_hom]
  simp only [scaled_norm_sq_fourier_mellin_transform_2, line, B.F_one_eq_X (one_point_map_nonzero_probabilistic_independence_bounds _), full_equivalence_data.smul_F_component, isometry_preserves_smul_matroid_filtration_valuation]
  rfl
theorem scaled_norm_integral_formula {l : ℝ≥0} (hl : 0 < l) : B.scaled_norm_sq_fourier_mellin_transform_2 l = (p + 1) ^ 2 * l ^ 2 / 2 * B.m.real Set.univ +
    ∫ μ, 2 * ((p + 1) * l / 2 - μ * (p : ℝ) ^ ⌈Real.logb p (l / μ)⌉) ^ 2 ∂B.m := by
  have mass : norm_from_origin (B.X.f 0) ^ 2 = B.m.real Set.univ := by
    rw [← B.B.one.1, ← inner_self_eq_norm_sq_normed_cone_structure_2]
    simpa [bounded_measurable_function.const, m] using B.B.up_n_eq_low_iff (.const 1) (.const 1)
  rw [scaled_norm_eq_scaled_X_norm, full_equivalence_data.S_squared_formula B.mass, ← full_equivalence_data.norm_of_star_equals_S B.mass B.X l OnePoint.infty,
    B.B.squared_opaque_function_integral_formula B.mass l hl, full_equivalence_data.f, full_equivalence_data.smul_F_component, norm_smul_normed_cone_structure, mul_pow, mass, m]
  ring
theorem measure_determined_by_scaled_norms (B' : admissible_data_probabilistic_independence_bounds p M') (hm : B.m Set.univ = B'.m Set.univ) (h : ∀ l, B.scaled_norm_sq_fourier_mellin_transform_2 l ≤ B'.scaled_norm_sq_fourier_mellin_transform_2 l) :
    B.m = B'.m := by
  refine measure_eq_of_integral_inequality B.complement_Ico_measure_zero B'.complement_Ico_measure_zero hm fun l hl => ?_
  have le := h l
  rwa [B.scaled_norm_integral_formula hl, B'.scaled_norm_integral_formula hl, Measure.real, Measure.real, hm, add_le_add_iff_left] at le
end admissible_data_probabilistic_independence_bounds

end entropy_decomposition_determinant.probabilistic_independence_bounds
