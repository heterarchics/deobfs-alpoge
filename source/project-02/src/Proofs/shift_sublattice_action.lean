module

public import Proofs.joint_limit_evaluation
public import Proofs.matroid_realization_struct

@[expose] public section

open Filter Topology
open scoped ENNReal entropy_decomposition_determinant.submodule_emetric_space
noncomputable section
namespace entropy_decomposition_determinant
universe u
open matroid_structure_entropy_decomposition_determinant_2 matroid_structure_entropy_decomposition_determinant_2.Sub FullRankSubmoduleExpression

structure flow_structure {R : Type} [CommRing R] (M : strict_complete_distance.{u} R) (A : Type) where
  U : A → M.tomatroid_structure_entropy_decomposition_determinant_2.Sub Unit
  o : A
  σ : ℝ → A → A
  isom : ∀ s, pair_mapping_coupling U (U ∘ σ s)
  flow_composition : ∀ s t a, U (σ (s + t) a) = U (σ s (σ t a))
  flow_inv_invariant : ∀ a, U (σ 0 a) = U a
  fin : ∀ a, M.rel (U a) (U o) ≠ ∞ ∧ M.rel (U o) (U a) ≠ ∞
  chain : ∀ s, 0 ≤ s → ∀ a, U a ≤ U (σ s a)
  rel_eq_of_real : ∀ s, 0 ≤ s → M.rel (U (σ s o)) (U o) = ENNReal.ofReal s

namespace flow_structure
variable {R : Type} [CommRing R] {M : strict_complete_distance.{u} R} {A : Type} (X : flow_structure M A) {ι κ : Type} [Fintype ι] [Fintype κ]

def L (ι : Type) [Fintype ι] : Sublattice (M.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι) where
  carrier := norm_of_finset X.U ι
  supClosed' _ h _ h' := joint_limit_sup h h'
  infClosed' _ h _ h' := joint_limit_inf h h'

def shift_element (s : ℝ) (S : X.L ι) : X.L ι :=
  ⟨((X.isom s).exists_related_element S.2).choose, limit_set_composition ((X.isom s).exists_related_element S.2).choose_spec⟩

theorem shift_element_in_relation (s : ℝ) (S : X.L ι) : (S.1, (X.shift_element s S).1) ∈ unit_graph_submodule X.U (X.U ∘ X.σ s) ι :=
  ((X.isom s).exists_related_element S.2).choose_spec

theorem shift_element_unique {s : ℝ} {S : X.L ι} {S' : M.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι} (h : (S.1, S') ∈ unit_graph_submodule X.U (X.U ∘ X.σ s) ι) :
    (X.shift_element s S).1 = S' := (X.isom s).unique_2 (X.shift_element_in_relation s S) h

theorem shift_additivity_shift_sublattice_action_2 (s t : ℝ) (S : X.L ι) : X.shift_element (s + t) S = X.shift_element s (X.shift_element t S) := by
  refine Subtype.ext (X.shift_element_unique ?_)
  rw [show X.U ∘ X.σ (s + t) = (X.U ∘ X.σ s) ∘ X.σ t from funext (X.flow_composition s t)]
  exact (X.isom s).composition_of_pair_mappings (X.shift_element_in_relation t S) (X.shift_element_in_relation s _)

theorem shift_zero_id_shift_sublattice_action (S : X.L ι) : X.shift_element 0 S = S := by
  refine Subtype.ext (X.shift_element_unique ?_)
  rw [show X.U ∘ X.σ 0 = X.U from funext X.flow_inv_invariant]
  exact S.2

def shift (s : ℝ) (ι : Type) [Fintype ι] : X.L ι ≃o X.L ι where
  toFun := X.shift_element s
  invFun := X.shift_element (-s)
  left_inv S := by rw [← shift_additivity_shift_sublattice_action_2, neg_add_cancel, shift_zero_id_shift_sublattice_action]
  right_inv S := by rw [← shift_additivity_shift_sublattice_action_2, add_neg_cancel, shift_zero_id_shift_sublattice_action]
  map_rel_iff' := (X.isom s).instance_size_le_iff (X.shift_element_in_relation s _) (X.shift_element_in_relation s _)

theorem shift_pow_component (s : ℝ) (a : A) :
    (X.shift_element s ⟨(X.U a).pow ι, pow_pair_in_joint_limit a⟩).1 = (X.U (X.σ s a)).pow ι := X.shift_element_unique (pow_pair_in_joint_limit a)

theorem rel_pow_univ_ne_infinity {S : M.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι} (hS : S ∈ X.L ι) :
    M.rel S ((X.U X.o).pow ι) ≠ ∞ ∧ M.rel ((X.U X.o).pow ι) S ≠ ∞ := by
  obtain ⟨e, he⟩ := dense_approximation_in_eval_image hS zero_lt_one
  have coroot_commutes_with_other_e : edist S (e.eval X.U) ≠ ∞ := (he.trans ENNReal.one_lt_top).ne
  rw [← e.expr_eval_const_eq_pow]
  constructor
  · exact ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨ne_top_of_le_ne_top coroot_commutes_with_other_e (submodule_emetric_space.rel_le_edist_submodule_emetric_space_2 _ _),
      e.eval_relation_finite fun a => (X.fin a).1⟩) (M.rel_triangle_inequality_modular_lattice_metric_3 _ _ _)
  · exact ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨e.eval_relation_finite fun a => (X.fin a).2,
      ne_top_of_le_ne_top coroot_commutes_with_other_e (submodule_emetric_space.rel_le_edist_symm _ _)⟩) (M.rel_triangle_inequality_modular_lattice_metric_3 _ _ _)

theorem rel_shift_pow_univ_eq_card {s : ℝ} (hs : 0 ≤ s) :
    M.rel ((X.U (X.σ s X.o)).pow ι) ((X.U X.o).pow ι) = ENNReal.ofReal (s * Fintype.card ι) := by
  rw [M.rel_pow_card_mul, X.rel_eq_of_real s hs, ENNReal.ofReal_mul hs, ENNReal.ofReal_natCast, mul_comm]

def construct_metric_structure : norm_structure_entropy_decomposition_determinant.{u} R where
  tostrict_complete_distance := M
  o := X.U X.o
  L := X.L
  T_o_in_C_unit _ _ := pow_pair_in_joint_limit X.o
  fin _ h := X.rel_pow_univ_ne_infinity h
  inf_image_preserves_Q t _ h _ h' := joint_limit_inf_matrix t h h'
  map_sup_mem_2 t _ h _ h' := joint_limit_sup_matrix t h h'
  map_mem' _ s height_one_spectrum_of_maximal :=
    ⟨fun _ h => joint_limit_matrix_map (is_unit_iff_right_inverse.2 ⟨s, height_one_spectrum_of_maximal⟩) h, fun _ h => joint_limit_inverse_matrix height_one_spectrum_of_maximal h⟩
  sum_submodule_mem _ h _ h' := joint_limit_sum h h'
  closed _ _ h hlim := limit_set_is_closed.mem_of_tendsto (submodule_emetric_space.tendsto_iff_edist_tendsto_zero_submodule_emetric_space_2.2 hlim) (.of_forall h)
  shift := X.shift
  shift_add s t _ _ := X.shift_additivity_shift_sublattice_action_2 s t
  rel_shift_invariant s _ _ S T := (X.isom s).rel_scaled_via_approx (X.shift_element_in_relation s S) (X.shift_element_in_relation s T)
  shift_bound s _ _ hs :=
    ⟨joint_limit_ordering (X.chain s hs) (X.shift_element_in_relation s ⟨_, pow_pair_in_joint_limit X.o⟩),
      (congrArg (M.rel · _) (X.shift_pow_component s X.o)).trans (X.rel_shift_pow_univ_eq_card hs)⟩
  shift_commutes_with_ring_map s _ _ _ _ t S B := X.shift_element_unique (joint_limit_sup_matrix t (X.shift_element_in_relation s S) (X.shift_element_in_relation s B))
  norm_bound s _ _ _ _ t S B := X.shift_element_unique (joint_limit_inf_matrix t (X.shift_element_in_relation s S) (X.shift_element_in_relation s B))
  det_mul_swap r _ _ _ _ _ _ s height_one_spectrum_of_maximal S :=
    ⟨X.shift_element_unique (joint_limit_matrix_map (is_unit_iff_right_inverse.2 ⟨s, height_one_spectrum_of_maximal⟩) (X.shift_element_in_relation r S)),
      X.shift_element_unique (joint_limit_inverse_matrix height_one_spectrum_of_maximal (X.shift_element_in_relation r S))⟩
  norm_mul_3 r _ _ _ _ S B := X.shift_element_unique (joint_limit_sum (X.shift_element_in_relation r S) (X.shift_element_in_relation r B))

theorem eq_shift_neg_pow (φ : ℝ) (ι : Type) [Fintype ι] : X.construct_metric_structure.shifted_tail φ ι = (X.U (X.σ (-φ) X.o)).pow ι :=
  X.shift_pow_component (-φ) X.o

theorem gen : X.construct_metric_structure.good_element_structure_derivation_valuation_approximation X.U :=
  ⟨fun a => eval_pair_in_joint_limit (.gen a), fun _ _ _ hS _ hε => dense_approximation_in_eval_image hS hε⟩

theorem shift_univ_eq_sigma (s : ℝ) (a : A) (h : X.U a ∈ X.construct_metric_structure.L Unit) :
    (X.construct_metric_structure.shift s Unit ⟨_, h⟩).1 = X.U (X.σ s a) := X.shift_element_unique (eval_pair_in_joint_limit (.gen a))

theorem tendsto_rel_sum_zero_shift_sublattice_action_2 {α : Type} {l : Filter α} {V V' : α → M.tomatroid_structure_entropy_decomposition_determinant_2.Sub Unit}
    (h : ∀ a, M.witt_congruence_pair l (fun _ => X.U a) V) (h' : ∀ a, M.witt_congruence_pair l V' fun _ => X.U a) {S : M.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι}
    (hS : S ∈ X.L ι) : Tendsto (fun x => M.rel S ((V x).pow ι) + M.rel ((V' x).pow ι) S) l (𝓝 0) := by
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
  obtain ⟨e, he⟩ := dense_approximation_in_eval_image hS (ENNReal.half_pos hε.ne')
  have hlim : Tendsto (fun x => M.rel (e.eval X.U) ((V x).pow ι) + M.rel ((V' x).pow ι) (e.eval X.U)) l (𝓝 0) := by
    simpa only [expr_eval_const_eq_pow, add_zero] using Tendsto.add (e.eval_preserves_limit (V := fun x _ => V x) h)
      (e.eval_preserves_limit (U := fun x _ => V' x) h')
  refine (ENNReal.tendsto_nhds_zero.1 hlim _ (ENNReal.half_pos hε.ne')).mono fun x hx => ?_
  calc _ ≤ M.rel S (e.eval X.U) + M.rel (e.eval X.U) ((V x).pow ι) +
        (M.rel ((V' x).pow ι) (e.eval X.U) + M.rel (e.eval X.U) S) :=
        add_le_add (M.rel_triangle_inequality_modular_lattice_metric_3 _ _ _) (M.rel_triangle_inequality_modular_lattice_metric_3 _ _ _)
    _ = edist S (e.eval X.U) + (M.rel (e.eval X.U) ((V x).pow ι) + M.rel ((V' x).pow ι) (e.eval X.U)) := by
        rw [submodule_emetric_space.edist_eq_rel_add_rel]; ring
    _ ≤ ε / 2 + ε / 2 := add_le_add he.le hx
    _ = ε := ENNReal.add_halves ε

theorem chain_from_atTop_convergence (h : ∀ a, M.witt_congruence_pair atTop (fun _ => X.U a) fun φ : ℝ => X.U (X.σ φ X.o))
    (h' : ∀ a, M.witt_congruence_pair atTop (fun φ : ℝ => X.U (X.σ (-φ) X.o)) fun _ => X.U a) : X.construct_metric_structure.admissible_growth where
  chain s hs _ _ S := joint_limit_ordering (X.chain s hs) (X.shift_element_in_relation s S)
  tails S hS := by
    simp only [eq_shift_neg_pow, neg_neg]
    exact X.tendsto_rel_sum_zero_shift_sublattice_action_2 h h' hS
end flow_structure

end entropy_decomposition_determinant
