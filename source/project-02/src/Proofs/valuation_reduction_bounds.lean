import Proofs.valuation_reduced_basis
import Proofs.indexed_family_valuation

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation

open Module
open scoped NNReal Classical

structure setup_hypotheses_bundle : Prop where
  def_X : conjecture_bundle_reduced_basis_valuation
  combined_axioms : combined_axioms_bundle
  val_ev_dominated_by_const : valuation_approximation_main_reduced_basis_valuation

namespace modular_action_structure

def solution_data_conditions : Prop := ∀ (L : Type) [Field L] (S : galois_frame_structure L),
  (∀ i, S.d i = 2 * genus_2 L (S.K i) - 2 + S.val i) ∧ (∀ i P, S.indicator_divisor i P = if ⟨i, P⟩ ∈ S.count_in_N then 1 else 0) ∧
  (∀ β, S.gen β ≠ 0 ∧ β.2.to_fin_conversion (S.gen β) = (S.X β.1).K β.2 + S.indicator_divisor β.1 β.2) ∧
  ∀ n E q, (∀ β ∈ S.count_in_N, E β.1 β.2 = 0) → (q ∈ S.poly_degree_bound_structure n E ↔
    (∀ i, q i ∈ (S.X i).R n (n • S.indicator_divisor i + E i)) ∧ ∀ β ∈ S.count_in_N,
      β.2.val (q β.1 * S.gen β ^ n) = (-1) ^ n * (S.H_dominates_image β).2.val (q (S.H_dominates_image β).1 * S.gen (S.H_dominates_image β) ^ n))

def bounded_valuation_property_valuation_implication_chain_3 : Prop := uniformly_for_all_frames fun L _ F _ _ _ _ _ _ X b =>
  (∀ w z, valuation_subring_condition_Frame b w z → X.D z ≠ 0 ∧ ∀ f, w (X.D f / X.D z) ≤ w f) ∧
  ∀ (S : galois_frame_structure L) (V : valuation_reduction_data_reduced_basis_valuation F S), compatible_valuation_axioms b V → ∀ i, valuation_subring_condition_Frame b (V.v i) (V.z i) ∧ (∀ f, ∃ c, V.v i f = b c) ∧
    ∀ f, V.v i f ≤ 1 → (∀ c, V.red i f ≠ algebraMap L (S.K i) c) → valuation_subring_condition_Frame b (V.v i) f

def derivative_reduction_identity : Prop := induction_scheme_reduced_basis_valuation fun _ _ _ _ _ _ _ _ _ X _ S M =>
  ∀ i f, M.v i f ≤ 1 → M.scaled_reduction X 1 (X.D f) i = (S.X i).D (M.red i f)

def bounded_independent_size : Prop := induction_scheme_reduced_basis_valuation fun _ Ω F _ _ _ _ _ _ _ b S M => ∀ (s : S.ι → F) (W : Submodule Ω F), s ≠ 0 →
  Module.Finite Ω W → has_orthogonal_basis b (fun q => Finset.univ.sup fun i => M.v i (q * s i)) W

def nonarchimedean_log_bound : Prop := induction_scheme_reduced_basis_valuation fun _ Ω F _ _ _ _ _ _ _ b S M => ∀ β,
  (∀ ξ, M.approx_condition_D b β ξ → M.v β.1 (M.par β - algebraMap Ω F ξ) = 1 ∧
    M.red β.1 (M.par β - algebraMap Ω F ξ) = M.red β.1 (M.par β) ∧
    (β ∈ S.count_in_N → M.v (S.H_dominates_image β).1 (M.par β - algebraMap Ω F ξ) = b ξ)) ∧
  (β ∈ S.count_in_N → ∀ x, M.Over x β → x.to_fin_conversion (M.par β) = 0) ∧
  ∀ a, a ≠ 0 → ∃ m : Ω →₀ ℤ, (∀ ξ ∈ m.support, M.approx_condition_D b β ξ) ∧ ∀ x, M.Over x β → x.to_fin_conversion a = m (x.val (M.par β)) ∧
    x.to_fin_conversion (m.prod fun ξ j => (M.par β - algebraMap Ω F ξ) ^ j) = x.to_fin_conversion a

def unit_lift_condition : Prop := induction_scheme_reduced_basis_valuation fun _ _ _ _ _ _ _ _ _ _ b _ M => ∀ β u, (∀ x, M.Over x β → x.to_fin_conversion u = 0) →
  M.v β.1 u = 1 → β.2.upper_tail_sup 1 (M.red β.1 u - 1) → M.One b β u

def element_representation_property : Prop := induction_scheme_reduced_basis_valuation fun _ Ω _ _ _ _ _ _ _ _ b S M => ∀ β, ∀ a ∈ M.computable_with_exp_bound β,
  ∃ (n : ℕ) (e : Ω) (c c' : ℕ → Ω) (u : _), b e ≤ 1 ∧ (∀ k, b (c k) ≤ 1 ∧ b (c' k) ≤ 1) ∧ M.One b β u ∧
    a = (e • 1 + ∑ k ∈ Finset.range n, (c k • M.par β ^ (k + 1) + c' k • M.par (S.H_dominates_image β) ^ (k + 1))) * u

def stalk_eval_at_point : Prop := induction_scheme_reduced_basis_valuation fun L Ω _ _ _ _ _ _ _ _ b _ M => ∀ β, (∃ x, M.Over x β) ∧ ∀ a ∈ M.computable_with_exp_bound β,
  β.2.upper_tail_sup 0 (M.red β.1 a) ∧ ∀ x, M.Over x β → b (x.val a - algebraMap L Ω (β.2.val (M.red β.1 a))) < 1

def Lift : Prop := induction_scheme_reduced_basis_valuation fun L _ _ _ _ _ _ _ _ _ _ S M => ∀ (β : S.dependent_pair_type) y, β.2.upper_tail_sup 0 y →
  ∃ a ∈ M.computable_with_exp_bound β, M.red β.1 a = y ∧ (β ∈ S.count_in_N → M.red (S.H_dominates_image β).1 a = algebraMap L _ (β.2.val y))

def weighted_size_valuation : Prop := induction_scheme_reduced_basis_valuation fun L Ω F _ _ _ _ _ _ _ b _ M => ∀ β c, c ≠ 0 → M.approx_condition_D b β c →
  ∃ P : L → valuation_subring_data_reduced_basis_valuation Ω F, (∀ l, l ≠ 0 → M.Over (P l) β ∧ (P l).val (M.par β) = algebraMap L Ω l * c) ∧
    ∀ a, a ≠ 0 → ∃ s ≠ 0, ∀ᶠ l in Filter.cofinite, (P l).to_fin_conversion a = 0 ∧ b ((P l).val a) = s

def span_structure : Prop := induction_scheme_reduced_basis_valuation fun _ _ _ _ _ _ _ _ _ X _ S M => ∀ β, (∀ x, M.Over x β → x.to_fin_conversion (M.gen X β) = X.K x) ∧
  M.minimal_bound_implies_main X (-1) β.1 (M.gen X β) = 1 ∧ M.minimal_bound_implies_main X (-1) (S.H_dominates_image β).1 (M.gen X β) = 1 ∧
    β.2.to_fin_conversion (M.scaled_reduction X (-1) (M.gen X β) β.1 / S.gen β) = 0

def hypotheses_implies_solution_conditions : Prop := conjecture_bundle_reduced_basis_valuation → solution_data_conditions
def hypotheses_solution_implies_main : Prop := conjecture_bundle_reduced_basis_valuation → solution_data_conditions → skeleton_axioms
def main_property_alias : Prop := valuation_polynomial_identity
def hypotheses_implies_bounded_valuation : Prop := setup_hypotheses_bundle → bounded_valuation_property_valuation_implication_chain_3
def prop_k_lattice_reduction_core : Prop := setup_hypotheses_bundle → bounded_valuation_property_valuation_implication_chain_3 → derivative_reduction_identity ∧ derivative_condition
def prop_b_implication : Prop := setup_hypotheses_bundle → bounded_valuation_property_valuation_implication_chain_3 → bounded_independent_size
def prop_c_implication : Prop := setup_hypotheses_bundle → flat_data_structure
def cone_lift_transfer_2 : Prop := setup_hypotheses_bundle → flat_data_structure → nonarchimedean_log_bound
def prop_full_chain_to : Prop := setup_hypotheses_bundle → bounded_valuation_property_valuation_implication_chain_3 → flat_data_structure → nonarchimedean_log_bound → unit_lift_condition
def prop_full_chain_to_conclusion : Prop := setup_hypotheses_bundle → bounded_valuation_property_valuation_implication_chain_3 → flat_data_structure → nonarchimedean_log_bound → unit_lift_condition → epi_spec_lifting_property
def prop_g_implication_valuation_implication_chain_3 : Prop := setup_hypotheses_bundle → valuation_polynomial_identity → bounded_valuation_property_valuation_implication_chain_3 → flat_data_structure → epi_spec_lifting_property → element_representation_property
def prop_h_implication : Prop := setup_hypotheses_bundle → flat_data_structure → element_representation_property → stalk_eval_at_point
def lift_from_setup_hypotheses : Prop := setup_hypotheses_bundle → flat_data_structure → nonarchimedean_log_bound → epi_spec_lifting_property → Lift
def prop_j_implication : Prop := setup_hypotheses_bundle → flat_data_structure → element_representation_property → stalk_eval_at_point → matrix_split_data
def prop_c_alias_implication : Prop := setup_hypotheses_bundle → flat_data_structure → nonarchimedean_log_bound → epi_spec_lifting_property → theta_map_rational_linear
def prop_l_implication : Prop := setup_hypotheses_bundle → flat_data_structure → epi_spec_lifting_property → weighted_size_valuation
def prop_m_implication_valuation_implication_chain_3_3 : Prop := setup_hypotheses_bundle → flat_data_structure → epi_spec_lifting_property → stalk_eval_at_point → weighted_size_valuation → bounded_family_of_sections
def prop_n_implication : Prop := setup_hypotheses_bundle → flat_data_structure → nonarchimedean_log_bound → epi_spec_lifting_property → slope_bound_condition
def active_vertex_and_span_implies_span_structure : Prop := setup_hypotheses_bundle → skeleton_axioms → flat_data_structure → nonarchimedean_log_bound → derivative_reduction_identity → derivative_condition → span_structure ∧ condition_reduced_basis_valuation_2
def prop_i_field_extension_valuation : Prop := setup_hypotheses_bundle → skeleton_axioms → bounded_valuation_property_valuation_implication_chain_3 → span_structure → condition_reduced_basis_valuation_2 → entropy_structure
def implication_chain_to_from_seven_hypotheses : Prop := setup_hypotheses_bundle → skeleton_axioms → bounded_valuation_property_valuation_implication_chain_3 → bounded_independent_size → stalk_eval_at_point → Lift → entropy_structure → fill_condition
def implication_from_to : Prop := conjecture_bundle_reduced_basis_valuation → phase_map_structure_matrix_quadratic_forms_3

end modular_action_structure

structure skeleton_structure : Prop where
  skel : skeleton_axioms
  gaussSum : valuation_polynomial_identity
  vertex : derivative_condition
  coord : flat_data_structure
  factor : epi_spec_lifting_property
  split : matrix_split_data
  inside : theta_map_rational_linear
  middle : bounded_family_of_sections
  slope_bound_cond : slope_bound_condition
  degree : entropy_structure
  fill : fill_condition
  move : phase_map_structure_matrix_quadratic_forms_3
  cond_reduced_basis_2 : condition_reduced_basis_valuation_2
  valuation_implication : modular_action_structure.bounded_valuation_property_valuation_implication_chain_3
  derivative_reduction : modular_action_structure.derivative_reduction_identity
  clear : modular_action_structure.nonarchimedean_log_bound
  unit : modular_action_structure.unit_lift_condition
  eval_term : modular_action_structure.span_structure

end bounded_height_framework.reduced_basis_valuation
