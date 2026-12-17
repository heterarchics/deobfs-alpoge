module

public import Proofs.evaluation_pair_limit_set
public import Proofs.matroid_realization_struct

@[expose] public section

open Filter Topology
open scoped ENNReal entropy_decomposition_determinant.submodule_emetric_space
noncomputable section
namespace entropy_decomposition_determinant
universe u
open matroid_structure_entropy_decomposition_determinant_4 matroid_structure_entropy_decomposition_determinant_4.Sub FullRankSubmoduleExpression

structure flow_structure {R : Type} [CommRing R] (M : strict_complete_distance.{u} R) (A : Type) where
  U : A → M.tomatroid_structure_entropy_decomposition_determinant_4.Sub Unit
  o : A
  σ : ℝ → A → A
  isom : ∀ s, pair_mapping_coupling U (U ∘ σ s)
  flow_composition : ∀ s t a, U (σ (s + t) a) = U (σ s (σ t a))
  flow_inv_invariant : ∀ a, U (σ 0 a) = U a
  fin : ∀ a, M.rel (U a) (U o) ≠ ∞ ∧ M.rel (U o) (U a) ≠ ∞
  chain : ∀ s, 0 ≤ s → ∀ a, U a ≤ U (σ s a)
  rel_eq_of_real : ∀ s, 0 ≤ s → M.rel (U (σ s o)) (U o) = ENNReal.ofReal s

namespace flow_structure
variable {R : Type} [CommRing R] {M : strict_complete_distance.{u} R} {A : Type} (X : flow_structure M A) {ι κ : Type} [Fintype ι]
  [Fintype κ]

def L (ι : Type) [Fintype ι] : Sublattice (M.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι) where
  carrier := epsilon_closure X.U ι
  supClosed' _ h _ h' := limit_set_sup h h'
  infClosed' _ h _ h' := limit_set_inf h h'

def shift_action_shift_sublattice_action (s : ℝ) (S : X.L ι) : X.L ι :=
  ⟨((X.isom s).exists_related_element S.2).choose,
    compose_limit_membership ((X.isom s).exists_related_element S.2).choose_spec⟩

theorem shift_pair_in_relation (s : ℝ) (S : X.L ι) :
    (S.1, (X.shift_action_shift_sublattice_action s S).1) ∈ unit_graph_submodule X.U (X.U ∘ X.σ s) ι := by
  exact ((X.isom s).exists_related_element S.2).choose_spec
theorem shift_first_component_unique {s : ℝ} {S : X.L ι} {S' : M.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι}
    (h : (S.1, S') ∈ unit_graph_submodule X.U (X.U ∘ X.σ s) ι) :
    (X.shift_action_shift_sublattice_action s S).1 = S' := by
  exact (X.isom s).unique_2 (X.shift_pair_in_relation s S) h
theorem shift_additivity_shift_sublattice_action_3 (s t : ℝ) (S : X.L ι) :
    X.shift_action_shift_sublattice_action (s + t) S = X.shift_action_shift_sublattice_action s (X.shift_action_shift_sublattice_action t S) := by
  have h := (X.isom s).coupling_composition (X.shift_pair_in_relation t S) (X.shift_pair_in_relation s _)
  exact Subtype.ext (X.shift_first_component_unique (by simpa only [Function.comp_def, X.flow_composition] using h))
theorem shift_zero_identity_shift_sublattice_action (S : X.L ι) : X.shift_action_shift_sublattice_action 0 S = S := by
  exact Subtype.ext (X.shift_first_component_unique (by simp only [Function.comp_def, X.flow_inv_invariant]; exact S.2))
def shift (s : ℝ) (ι : Type) [Fintype ι] : X.L ι ≃o X.L ι where
  toFun := X.shift_action_shift_sublattice_action s
  invFun := X.shift_action_shift_sublattice_action (-s)
  left_inv S := by rw [← shift_additivity_shift_sublattice_action_3, neg_add_cancel, shift_zero_identity_shift_sublattice_action]
  right_inv S := by rw [← shift_additivity_shift_sublattice_action_3, add_neg_cancel, shift_zero_identity_shift_sublattice_action]
  map_rel_iff' := (X.isom s).phi_app_le_iff (X.shift_pair_in_relation s _) (X.shift_pair_in_relation s _)

theorem shift_of_base_point (s : ℝ) (a : A) :
    (X.shift_action_shift_sublattice_action s ⟨(X.U a).pow ι, pow_pair_in_limit_set a⟩).1 = (X.U (X.σ s a)).pow ι := by
  exact X.shift_first_component_unique (pow_pair_in_limit_set a)
theorem base_point_finite_relation {S : M.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι} (hS : S ∈ X.L ι) :
    M.rel S ((X.U X.o).pow ι) ≠ ∞ ∧ M.rel ((X.U X.o).pow ι) S ≠ ∞ := by
  obtain ⟨e, he⟩ := single_limit_set_approximation hS one_pos
  have h₁ := eval_rel_finite (V := fun _ => X.U X.o) (fun a => (X.fin a).1) e
  have h₂ := eval_rel_finite (U := fun _ => X.U X.o) (fun a => (X.fin a).2) e
  rw [eval_constant_submodule] at h₁ h₂
  exact ⟨ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨(le_self_add.trans_lt he).ne_top, h₁⟩)
      (M.rel_triangle_ineq _ _ _),
    ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨h₂, (le_add_self.trans_lt he).ne_top⟩)
      (M.rel_triangle_ineq _ _ _)⟩
theorem shift_base_point_distance {s : ℝ} (hs : 0 ≤ s) :
    M.rel ((X.U (X.σ s X.o)).pow ι) ((X.U X.o).pow ι) = ENNReal.ofReal (s * Fintype.card ι) := by
  rw [M.rel_pow_fintype_eq_card_nsmul, X.rel_eq_of_real s hs, ENNReal.ofReal_mul hs, ENNReal.ofReal_natCast, mul_comm]
def structured_instance : admissible_lattice_structure_entropy_decomposition_determinant_3.{u} R where
  tostrict_complete_distance := M
  o := X.U X.o
  L := X.L
  o_in_C_unit _ _ := pow_pair_in_limit_set X.o
  fin _ h := X.base_point_finite_relation h
  Q_preserved_under_inf_preimage t _ h _ h' := limit_set_inf_transpose t h h'
  map_sup_mem t _ h _ h' := limit_set_sup_map t h h'
  map_mem' _ s height_one_spectrum_of_maximal :=
    ⟨fun _ h => limit_set_map_matrix (matrix_right_invertible_iff.2 ⟨s, height_one_spectrum_of_maximal⟩) h, fun _ h => limit_set_inverse_map height_one_spectrum_of_maximal h⟩
  sum_submodule_mem _ h _ h' := limit_set_sum h h'
  closed _ _ h hlim := single_limit_set_is_closed.mem_of_tendsto (submodule_emetric_space.tendsto_iff_edist_tendsto_zero_submodule_emetric_space_3.2 hlim) (.of_forall h)
  shift := X.shift
  shift_add s t _ _ := X.shift_additivity_shift_sublattice_action_3 s t
  rel_shift_invariant s _ _ S T := (X.isom s).rel_scaled_via_approx (X.shift_pair_in_relation s S) (X.shift_pair_in_relation s T)
  shift_bound s _ _ hs :=
    ⟨limit_set_ordering (X.chain s hs) (X.shift_pair_in_relation s ⟨_, pow_pair_in_limit_set X.o⟩),
      (congrArg (M.rel · _) (X.shift_of_base_point s X.o)).trans (X.shift_base_point_distance hs)⟩
  shift_commutes_with_ring_map s _ _ _ _ t S B :=
    X.shift_first_component_unique (limit_set_sup_map t (X.shift_pair_in_relation s S) (X.shift_pair_in_relation s B))
  norm_bound s _ _ _ _ t S B :=
    X.shift_first_component_unique (limit_set_inf_transpose t (X.shift_pair_in_relation s S) (X.shift_pair_in_relation s B))
  det_mul_swap r _ _ _ _ _ _ s height_one_spectrum_of_maximal S :=
    ⟨X.shift_first_component_unique (limit_set_map_matrix (matrix_right_invertible_iff.2 ⟨s, height_one_spectrum_of_maximal⟩) (X.shift_pair_in_relation r S)),
      X.shift_first_component_unique (limit_set_inverse_map height_one_spectrum_of_maximal (X.shift_pair_in_relation r S))⟩
  norm_mul_2 r _ _ _ _ S B :=
    X.shift_first_component_unique (limit_set_sum (X.shift_pair_in_relation r S) (X.shift_pair_in_relation r B))

theorem eq_pow_x (φ : ℝ) (ι : Type) [Fintype ι] : X.structured_instance.shifted_tail φ ι = (X.U (X.σ (-φ) X.o)).pow ι := by
  exact X.shift_of_base_point (-φ) X.o
theorem gen : X.structured_instance.span_relation_cone_pairing_decomposition X.U := by
  exact ⟨fun a => eval_pair_in_limit_set (FullRankSubmoduleExpression.gen a), fun _ _ _ hS _ hε => single_limit_set_approximation hS hε⟩
theorem shift_single_index (s : ℝ) (a : A) (h : X.U a ∈ X.structured_instance.L Unit) :
    (X.structured_instance.shift s Unit ⟨_, h⟩).1 = X.U (X.σ s a) := by
  exact X.shift_first_component_unique (S := ⟨_, h⟩) (eval_pair_in_limit_set (FullRankSubmoduleExpression.gen a))
theorem tendsto_rel_sum_zero_shift_sublattice_action_3 {α : Type} {l : Filter α} {V V' : α → M.tomatroid_structure_entropy_decomposition_determinant_4.Sub Unit}
    (h : ∀ a, M.corner_distance_structure l (fun _ => X.U a) V) (h' : ∀ a, M.corner_distance_structure l V' fun _ => X.U a) {S : M.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι}
    (hS : S ∈ X.L ι) :
    Tendsto (fun x => M.rel S ((V x).pow ι) + M.rel ((V' x).pow ι) S) l (𝓝 0) := by
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
  obtain ⟨e, he⟩ := single_limit_set_approximation hS (ENNReal.half_pos hε.ne')
  have h₁ := eval_filter_limit (U := fun _ => X.U) (V := fun x _ => V x) h e
  have h₂ := eval_filter_limit (U := fun x _ => V' x) (V := fun _ => X.U) h' e
  simp only [eval_constant_submodule] at h₁ h₂
  filter_upwards [ENNReal.tendsto_nhds_zero.1 (by simpa using h₁.add h₂) _
    (ENNReal.half_pos hε.ne')] with x hx
  refine le_trans ?_ ((add_le_add he.le hx).trans_eq (ENNReal.add_halves ε))
  exact (add_le_add (M.rel_triangle_ineq _ (e.eval X.U) _)
    (M.rel_triangle_ineq _ (e.eval X.U) _)).trans_eq (by rw [submodule_emetric_space.edist_def_unfold]; ring)
theorem to_witness (h : ∀ a, M.corner_distance_structure atTop (fun _ => X.U a) fun φ : ℝ => X.U (X.σ φ X.o))
    (h' : ∀ a, M.corner_distance_structure atTop (fun φ : ℝ => X.U (X.σ (-φ) X.o)) fun _ => X.U a) : X.structured_instance.chain_and_tails_property := by
  exact ⟨fun s hs ι _ A => limit_set_ordering (X.chain s hs) (X.shift_pair_in_relation s A),
    fun A hA => by simp only [X.eq_pow_x, neg_neg]; exact X.tendsto_rel_sum_zero_shift_sublattice_action_3 h h' hA⟩
end flow_structure

end entropy_decomposition_determinant
