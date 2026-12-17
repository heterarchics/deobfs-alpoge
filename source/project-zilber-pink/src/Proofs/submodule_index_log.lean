module
public import Proofs.zmod_p_pow_embeddings
public import Proofs.admissible_valuation_limit
public import Proofs.minkowski_frobenius_constructions

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section
open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.module_map_teichmuller
open _root_.entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space probabilistic_independence_bounds

section Modules
variable {p m : ℕ}

abbrev theta_function_properties_trace_identities_and_valuation_bounds (p m : ℕ) : Type := Submodule (ZMod (p ^ (m + 1))) (localization_at_prime_derivation_existence_localization p m)

def admissible_subgroup_condition (N : theta_function_properties_trace_identities_and_valuation_bounds p m) : Prop := ∀ᶠ l in atTop, single_finsupp_probabilistic_independence_bounds l ∈ N

def fg_or_eventually (N : theta_function_properties_trace_identities_and_valuation_bounds p m) : Prop := N.FG ∨ admissible_subgroup_condition N

def log_relative_index (A B : theta_function_properties_trace_identities_and_valuation_bounds p m) : ℝ := Real.logb p (B.toAddSubgroup.relIndex A.toAddSubgroup)

def map_submodule_by_linear (g : transfer_structure_congruence p m) (N : theta_function_properties_trace_identities_and_valuation_bounds p m) : theta_function_properties_trace_identities_and_valuation_bounds p m := N.map g.1.toLinearMap

def height_inv_real_le_two (a : localization_at_prime_derivation_existence_localization p m) (j : ℕ) : theta_function_properties_trace_identities_and_valuation_bounds p m := Submodule.span _ {(p : ZMod (p ^ (m + 1))) ^ (m + 1 - j) • a}

def sup_of_scaled_elements (g : transfer_structure_congruence p m) {d : ℕ} (j : Fin d → ℕ) : theta_function_properties_trace_identities_and_valuation_bounds p m := ⨆ l : Fin d, height_inv_real_le_two (probabilistic_independence_bounds.apply_group_element_at_index g l) (j l)

def tail_span (g : transfer_structure_congruence p m) (d : ℕ) : theta_function_properties_trace_identities_and_valuation_bounds p m := Submodule.span _ (probabilistic_independence_bounds.apply_group_element_at_index g '' Set.Ici d)

def hyp (g : transfer_structure_congruence p m) (l : ℕ) : theta_function_properties_trace_identities_and_valuation_bounds p m := Submodule.span _ (probabilistic_independence_bounds.apply_group_element_at_index g '' {l}ᶜ)

def matrix_split_data (g : transfer_structure_congruence p m) (N : theta_function_properties_trace_identities_and_valuation_bounds p m) : Prop :=
  ∃ (d : ℕ) (j : Fin d → ℕ), (∀ l, j l ≤ m + 1) ∧ (N = sup_of_scaled_elements g j ∨ N = sup_of_scaled_elements g j ⊔ tail_span g d)

def condition_at_index (g : transfer_structure_congruence p m) (l : ℕ) (N : theta_function_properties_trace_identities_and_valuation_bounds p m) : Prop := (N.FG ∧ N ≤ hyp g l) ∨ (admissible_subgroup_condition N ∧ probabilistic_independence_bounds.apply_group_element_at_index g l ∈ N)

def span_two_element_submodule (g : transfer_structure_congruence p m) (s : ZMod (p ^ (m + 1))) : theta_function_properties_trace_identities_and_valuation_bounds p m :=
  Submodule.span _ {probabilistic_independence_bounds.apply_group_element_at_index g 0 + s • probabilistic_independence_bounds.apply_group_element_at_index g 1, (p : ZMod (p ^ (m + 1))) • probabilistic_independence_bounds.apply_group_element_at_index g 1}

end Modules

inductive Cone {L : Type} [valued_complete_lattice L] (gen : Set (step_function_structure_entropy_decomposition_determinant L)) : step_function_structure_entropy_decomposition_determinant L → Prop
  | gen {y} : y ∈ gen → Cone gen y
  | zero : Cone gen 0
  | box {y y'} : Cone gen y → Cone gen y' → Cone gen (y ⊞₂ y')
  | smul {y} (c : ℝ≥0) : Cone gen y → Cone gen (c • y)

def sub_equiv_mapped_inductive {L : Type} [valued_complete_lattice L] (y : step_function_structure_entropy_decomposition_determinant L) : Prop := y.measure_m_equals_opaque_constant = gaussianReal 0 (p_adic_norm_formula y ^ 2).toNNReal

variable {p : ℕ} [Fact p.Prime]

open Classical in
def one_point_case_split_module_map_teichmuller {M : finite_strict_complete_distance.{0} (positive_valuation_set p)} (a b c : M.F) (v : OnePoint (positive_valuation_set p)) : M.F :=
  if v = ((0 : positive_valuation_set p) : OnePoint (positive_valuation_set p)) then a else if v = ((1 : positive_valuation_set p) : OnePoint (positive_valuation_set p)) then b else c

open Classical in
def three_point_finset (p : ℕ) [Fact p.Prime] : Finset (OnePoint (positive_valuation_set p)) :=
  {((0 : positive_valuation_set p) : OnePoint (positive_valuation_set p)), ((1 : positive_valuation_set p) : OnePoint (positive_valuation_set p)), OnePoint.infty}

structure zeta_modular_properties (m : ℕ) {M : finite_strict_complete_distance.{0} (positive_valuation_set p)} (κ : ℝ) (ζ : theta_function_properties_trace_identities_and_valuation_bounds p m → M.F) : Prop where
  mass : M.lift_sum_formula = 1
  pos : 0 < κ
  bot : ζ ⊥ = 0
  top : ζ ⊤ = 0
  mod : ∀ N N', fg_or_eventually N → fg_or_eventually N' → ζ N ⊞₂ ζ N' = ζ (N ⊔ N') ⊞₂ ζ (N ⊓ N')
  inner_product_formula : ∀ N N' : theta_function_properties_trace_identities_and_valuation_bounds p m, N.FG → N'.FG → fin_sum_inclusion (ζ N) (ζ N') = κ * log_relative_index (N ⊓ N') ⊥
  pairing_of_limits_formula : ∀ N C : theta_function_properties_trace_identities_and_valuation_bounds p m, N.FG → admissible_subgroup_condition C → fin_sum_inclusion (ζ N) (ζ C) = -(κ * log_relative_index N C)
  pairing_of_limits_via_join : ∀ C C' : theta_function_properties_trace_identities_and_valuation_bounds p m, admissible_subgroup_condition C → admissible_subgroup_condition C' → fin_sum_inclusion (ζ C) (ζ C') = κ * log_relative_index ⊤ (C ⊔ C')

structure zeta_flatness_and_base (m : ℕ) {M : finite_strict_complete_distance.{0} (positive_valuation_set p)} (κ : ℝ) (ζ : theta_function_properties_trace_identities_and_valuation_bounds p m → M.F) : Prop extends zeta_modular_properties m κ ζ where
  flat : ∀ g, convex_hull_like_set {y | Cone (ζ '' {N | matrix_split_data g N}) y}
  normal : ∀ g y, Cone (ζ '' {N | matrix_split_data g N}) y → sub_equiv_mapped_inductive y
  base : ∀ g, omega_comap p (three_point_finset p) (one_point_case_split_module_map_teichmuller (ζ (.span _ {probabilistic_independence_bounds.apply_group_element_at_index g 0})) (ζ (span_two_element_submodule g 1)) (ζ (.span _ {probabilistic_independence_bounds.apply_group_element_at_index g 1}))) =
    omega_comap p (three_point_finset p) (one_point_case_split_module_map_teichmuller (ζ (span_two_element_submodule g 0)) (ζ (.span _ {probabilistic_independence_bounds.apply_group_element_at_index g 0 + probabilistic_independence_bounds.apply_group_element_at_index g 1})) (ζ (.span _ {probabilistic_independence_bounds.apply_group_element_at_index g 1})))
  zeta_flatness : ∀ g (s : ZMod p),
    limit_of_frobenius_twists p (three_point_finset p) (one_point_case_split_module_map_teichmuller (ζ (.span _ {probabilistic_independence_bounds.apply_group_element_at_index g 0})) (ζ (span_two_element_submodule g 1)) (ζ (.span _ {probabilistic_independence_bounds.apply_group_element_at_index g 1}))) (proportional_entries_from p s) =
      ζ (.span _ {probabilistic_independence_bounds.apply_group_element_at_index g 0, probabilistic_independence_bounds.apply_group_element_at_index g 1}) ⊞₂ ζ (span_two_element_submodule g s.val)

structure equivariant_zeta_structure (m : ℕ) (Ω : finite_strict_complete_distance.{0} (positive_valuation_set p)) (κ : ℝ) where
  act : finite_strict_complete_distance.group_action_on_matroid (transfer_structure_congruence p m) Ω
  ζ : theta_function_properties_trace_identities_and_valuation_bounds p m → Ω.F
  f_prime_additive : zeta_flatness_and_base m κ ζ
  r_equivariance_under_sl2z : ∀ g N, fg_or_eventually N → act.to_module_map g (ζ N) = ζ (map_submodule_by_linear g N)
  multiplicative_theta_operator_algebra : ∀ g l j, j ≤ m + 1 → ∃ (M : finite_strict_complete_distance.{0} (positive_valuation_set p)) (φ : Ω.tomatroid_structure_entropy_decomposition_determinant_4.Hom M.tomatroid_structure_entropy_decomposition_determinant_4) (h : finite_strict_complete_distance.preserves_length φ) (o : M.F),
    step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (finite_strict_complete_distance.lift_filter_from_submodule φ (h Unit) (ζ (height_inv_real_le_two (probabilistic_independence_bounds.apply_group_element_at_index g l) j))) o ∧
    ∀ N, (∃ j' ≤ j, N = height_inv_real_le_two (probabilistic_independence_bounds.apply_group_element_at_index g l) j') ∨ condition_at_index g l N →
      step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (finite_strict_complete_distance.lift_filter_from_submodule φ (h Unit) (ζ (height_inv_real_le_two (probabilistic_independence_bounds.apply_group_element_at_index g l) j))) o (finite_strict_complete_distance.lift_filter_from_submodule φ (h Unit) (ζ N))

variable [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {n : ℕ}

structure multi_block_zeta_structure (ζ : measure_minkowski_constructions.greedy_basis_inductive W n) (κ : ℝ) {σ : Type} (j : σ → ℕ) (E : σ × Bool → saturation_set → ZMod (p ^ n)) where
  Ω : σ → finite_strict_complete_distance.{0} (positive_valuation_set p)
  X : ∀ β, equivariant_zeta_structure (j β) (Ω β) κ
  φ : ∀ β, (Ω β).tomatroid_structure_entropy_decomposition_determinant_4.Hom W.M.tomatroid_structure_entropy_decomposition_determinant_4
  theta_log_map : ∀ β, finite_strict_complete_distance.preserves_length (φ β)
  multidim_character_sum : ∀ β β' N N', β ≠ β' → fg_or_eventually N → fg_or_eventually N' →
    fin_sum_inclusion (finite_strict_complete_distance.lift_filter_from_submodule (φ β) (theta_log_map β Unit) ((X β).ζ N)) (finite_strict_complete_distance.lift_filter_from_submodule (φ β') (theta_log_map β' Unit) ((X β').ζ N')) = 0
  h_index_le_j : ∀ β (y : ZMod (p ^ n)) (i : Fin n), (i : ℕ) ≤ j β →
    finite_strict_complete_distance.lift_filter_from_submodule (φ β) (theta_log_map β Unit) ((X β).ζ (height_inv_real_le_two (single_finsupp_probabilistic_independence_bounds 0 + truncated_composition_in_kernel p (j β + 1) y • single_finsupp_probabilistic_independence_bounds 1) (i + 1))) =
      ζ (fun _ : Unit => E (β, false) + y • E (β, true)) (Pi.single ((), i) 1)
  pair_element_is_X : ∀ β (i : Fin n), (i : ℕ) ≤ j β →
    finite_strict_complete_distance.lift_filter_from_submodule (φ β) (theta_log_map β Unit) ((X β).ζ (height_inv_real_le_two (single_finsupp_probabilistic_independence_bounds 1) (i + 1))) = ζ (fun _ : Unit => E (β, true)) (Pi.single ((), i) 1)

structure global_zeta_properties (ζ : measure_minkowski_constructions.greedy_basis_inductive W n) (κ : ℝ) : Prop where
  pos : 0 < κ
  zeta : ∃ κ₁ l, measure_minkowski_constructions.minkowski_functional_axioms ζ κ κ₁ l
  normal : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → saturation_set → ZMod (p ^ n)) a,
    proper_analytic_action_data (fun ω α => E α ω) → sub_equiv_mapped_inductive (ζ E a)
  blocks : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (j : σ → ℕ) (E : σ × Bool → saturation_set → ZMod (p ^ n)),
    (∀ β, j β < n) → proper_analytic_action_data (fun ω α => E α ω) → Nonempty (multi_block_zeta_structure ζ κ j E)

end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.module_map_teichmuller
