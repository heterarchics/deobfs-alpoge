module
public import Proofs.zmod_embedding_constructions
public import Proofs.admissible_valuation_limit
public import Proofs.minkowski_frobenius_defs

@[expose] public section
open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller
open normed_smul_metric_space katet_metric_space probabilistic_independence_bounds

section Modules
variable {p m : ℕ}

abbrev cost_structure (p m : ℕ) : Type := Submodule (ZMod (p ^ (m + 1))) (finsupp_zmod_p_pow p m)

def eventually_in_submodule (N : cost_structure p m) : Prop := ∀ᶠ l in atTop, single_finsupp_probabilistic_independence_bounds l ∈ N

def fg_or_eventually (N : cost_structure p m) : Prop := N.FG ∨ eventually_in_submodule N

def log_relative_index (A B : cost_structure p m) : ℝ := Real.logb p (B.toAddSubgroup.relIndex A.toAddSubgroup)

def cyclic_permutation (g : transfer_structure_congruence p m) (N : cost_structure p m) : cost_structure p m := N.map g.1.toLinearMap

def span_scaled_element (a : finsupp_zmod_p_pow p m) (j : ℕ) : cost_structure p m := Submodule.span _ {(p : ZMod (p ^ (m + 1))) ^ (m + 1 - j) • a}

def pi_conjugates_u (g : transfer_structure_congruence p m) {d : ℕ} (j : Fin d → ℕ) : cost_structure p m := ⨆ l : Fin d, span_scaled_element (probabilistic_independence_bounds.no_bad_pair_up_to_r g l) (j l)

def tail_span (g : transfer_structure_congruence p m) (d : ℕ) : cost_structure p m := Submodule.span _ (probabilistic_independence_bounds.no_bad_pair_up_to_r g '' Set.Ici d)

def hyp (g : transfer_structure_congruence p m) (l : ℕ) : cost_structure p m := Submodule.span _ (probabilistic_independence_bounds.no_bad_pair_up_to_r g '' {l}ᶜ)

def matrix_split_data (g : transfer_structure_congruence p m) (N : cost_structure p m) : Prop :=
  ∃ (d : ℕ) (j : Fin d → ℕ), (∀ l, j l ≤ m + 1) ∧ (N = pi_conjugates_u g j ∨ N = pi_conjugates_u g j ⊔ tail_span g d)

def condition_at_index (g : transfer_structure_congruence p m) (l : ℕ) (N : cost_structure p m) : Prop := (N.FG ∧ N ≤ hyp g l) ∨ (eventually_in_submodule N ∧ probabilistic_independence_bounds.no_bad_pair_up_to_r g l ∈ N)

def span_two_element_submodule (g : transfer_structure_congruence p m) (s : ZMod (p ^ (m + 1))) : cost_structure p m :=
  Submodule.span _ {probabilistic_independence_bounds.no_bad_pair_up_to_r g 0 + s • probabilistic_independence_bounds.no_bad_pair_up_to_r g 1, (p : ZMod (p ^ (m + 1))) • probabilistic_independence_bounds.no_bad_pair_up_to_r g 1}

end Modules

inductive Cone {L : Type} [valued_complete_lattice L] (gen : Set (step_function_structure_entropy_decomposition_determinant L)) : step_function_structure_entropy_decomposition_determinant L → Prop
  | gen {y} : y ∈ gen → Cone gen y
  | zero : Cone gen 0
  | box {y y'} : Cone gen y → Cone gen y' → Cone gen (y ⊞₂ y')
  | smul {y} (c : ℝ≥0) : Cone gen y → Cone gen (c • y)

def sub_equiv_mapped_inductive {L : Type} [valued_complete_lattice L] (y : step_function_structure_entropy_decomposition_determinant L) : Prop := y.pushforward_measure = gaussianReal 0 (norm_from_origin y ^ 2).toNNReal

variable {p : ℕ} [Fact p.Prime]

open Classical in
def three_branch_moment_function {M : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)} (a b c : M.F) (v : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) : M.F :=
  if v = ((0 : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) then a else if v = ((1 : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) then b else c

open Classical in
def three_point_finset (p : ℕ) [Fact p.Prime] : Finset (OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) :=
  {((0 : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)), ((1 : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)), OnePoint.infty}

structure zeta_modular_properties (m : ℕ) {M : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)} (κ : ℝ) (ζ : cost_structure p m → M.F) : Prop where
  mass : M.top_val = 1
  pos : 0 < κ
  bot : ζ ⊥ = 0
  top : ζ ⊤ = 0
  mod : ∀ N N', fg_or_eventually N → fg_or_eventually N' → ζ N ⊞₂ ζ N' = ζ (N ⊔ N') ⊞₂ ζ (N ⊓ N')
  inner_product_formula : ∀ N N' : cost_structure p m, N.FG → N'.FG → inner_product_form (ζ N) (ζ N') = κ * log_relative_index (N ⊓ N') ⊥
  pairing_of_limits_formula : ∀ N C : cost_structure p m, N.FG → eventually_in_submodule C → inner_product_form (ζ N) (ζ C) = -(κ * log_relative_index N C)
  pairing_of_limits_via_join : ∀ C C' : cost_structure p m, eventually_in_submodule C → eventually_in_submodule C' → inner_product_form (ζ C) (ζ C') = κ * log_relative_index ⊤ (C ⊔ C')

structure zeta_flatness_and_base (m : ℕ) {M : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)} (κ : ℝ) (ζ : cost_structure p m → M.F) : Prop extends zeta_modular_properties m κ ζ where
  flat : ∀ g, convex_hull_like_set {y | Cone (ζ '' {N | matrix_split_data g N}) y}
  normal : ∀ g y, Cone (ζ '' {N | matrix_split_data g N}) y → sub_equiv_mapped_inductive y
  base : ∀ g, complex_place_gaussian_factor p (three_point_finset p) (three_branch_moment_function (ζ (.span _ {probabilistic_independence_bounds.no_bad_pair_up_to_r g 0})) (ζ (span_two_element_submodule g 1)) (ζ (.span _ {probabilistic_independence_bounds.no_bad_pair_up_to_r g 1}))) =
    complex_place_gaussian_factor p (three_point_finset p) (three_branch_moment_function (ζ (span_two_element_submodule g 0)) (ζ (.span _ {probabilistic_independence_bounds.no_bad_pair_up_to_r g 0 + probabilistic_independence_bounds.no_bad_pair_up_to_r g 1})) (ζ (.span _ {probabilistic_independence_bounds.no_bad_pair_up_to_r g 1})))
  zeta_flatness : ∀ g (s : ZMod p),
    limit_of_frobenius_twists p (three_point_finset p) (three_branch_moment_function (ζ (.span _ {probabilistic_independence_bounds.no_bad_pair_up_to_r g 0})) (ζ (span_two_element_submodule g 1)) (ζ (.span _ {probabilistic_independence_bounds.no_bad_pair_up_to_r g 1}))) (onepoint_embedding_zmodp_to_k p s) =
      ζ (.span _ {probabilistic_independence_bounds.no_bad_pair_up_to_r g 0, probabilistic_independence_bounds.no_bad_pair_up_to_r g 1}) ⊞₂ ζ (span_two_element_submodule g s.val)

structure equivariant_zeta_structure (m : ℕ) (Ω : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) (κ : ℝ) where
  act : finite_strict_complete_distance.group_action_on_matroid (transfer_structure_congruence p m) Ω
  ζ : cost_structure p m → Ω.F
  f_prime_additive : zeta_flatness_and_base m κ ζ
  r_equivariance_under_sl2z : ∀ g N, fg_or_eventually N → act.to_module_map g (ζ N) = ζ (cyclic_permutation g N)
  multiplication_is_invariant : ∀ g l j, j ≤ m + 1 → ∃ (M : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) (φ : Ω.tomatroid_structure_entropy_decomposition_determinant_4.Hom M.tomatroid_structure_entropy_decomposition_determinant_4) (h : finite_strict_complete_distance.preserves_length φ) (o : M.F),
    step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (finite_strict_complete_distance.lift_filter_from_submodule φ (h Unit) (ζ (span_scaled_element (probabilistic_independence_bounds.no_bad_pair_up_to_r g l) j))) o ∧
    ∀ N, (∃ j' ≤ j, N = span_scaled_element (probabilistic_independence_bounds.no_bad_pair_up_to_r g l) j') ∨ condition_at_index g l N →
      step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (finite_strict_complete_distance.lift_filter_from_submodule φ (h Unit) (ζ (span_scaled_element (probabilistic_independence_bounds.no_bad_pair_up_to_r g l) j))) o (finite_strict_complete_distance.lift_filter_from_submodule φ (h Unit) (ζ N))

variable [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {n : ℕ}

structure multi_block_zeta_structure (ζ : measure_minkowski_constructions.greedy_basis_inductive W n) (κ : ℝ) {σ : Type} (j : σ → ℕ) (E : σ × Bool → product_finite_type → ZMod (p ^ n)) where
  Ω : σ → finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)
  X : ∀ β, equivariant_zeta_structure (j β) (Ω β) κ
  φ : ∀ β, (Ω β).tomatroid_structure_entropy_decomposition_determinant_4.Hom W.M.tomatroid_structure_entropy_decomposition_determinant_4
  is_pow_of_succ : ∀ β, finite_strict_complete_distance.preserves_length (φ β)
  main_inequality_decay : ∀ β β' N N', β ≠ β' → fg_or_eventually N → fg_or_eventually N' →
    inner_product_form (finite_strict_complete_distance.lift_filter_from_submodule (φ β) (is_pow_of_succ β Unit) ((X β).ζ N)) (finite_strict_complete_distance.lift_filter_from_submodule (φ β') (is_pow_of_succ β' Unit) ((X β').ζ N')) = 0
  h_index_le_j : ∀ β (y : ZMod (p ^ n)) (i : Fin n), (i : ℕ) ≤ j β →
    finite_strict_complete_distance.lift_filter_from_submodule (φ β) (is_pow_of_succ β Unit) ((X β).ζ (span_scaled_element (single_finsupp_probabilistic_independence_bounds 0 + residual_map p (j β + 1) y • single_finsupp_probabilistic_independence_bounds 1) (i + 1))) =
      ζ (fun _ : Unit => E (β, false) + y • E (β, true)) (Pi.single ((), i) 1)
  pair_element_is_X : ∀ β (i : Fin n), (i : ℕ) ≤ j β →
    finite_strict_complete_distance.lift_filter_from_submodule (φ β) (is_pow_of_succ β Unit) ((X β).ζ (span_scaled_element (single_finsupp_probabilistic_independence_bounds 1) (i + 1))) = ζ (fun _ : Unit => E (β, true)) (Pi.single ((), i) 1)

structure global_zeta_properties (ζ : measure_minkowski_constructions.greedy_basis_inductive W n) (κ : ℝ) : Prop where
  pos : 0 < κ
  zeta : ∃ κ₁ l, measure_minkowski_constructions.minkowski_functional_axioms ζ κ κ₁ l
  normal : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → product_finite_type → ZMod (p ^ n)) a,
    uniform_random_variable (fun ω α => E α ω) → sub_equiv_mapped_inductive (ζ E a)
  blocks : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (j : σ → ℕ) (E : σ × Bool → product_finite_type → ZMod (p ^ n)),
    (∀ β, j β < n) → uniform_random_variable (fun ω α => E α ω) → Nonempty (multi_block_zeta_structure ζ κ j E)

end entropy_decomposition_determinant.module_map_teichmuller
