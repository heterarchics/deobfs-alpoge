module
public import Proofs.gamma_bound_majorant
public import Proofs.weighted_sum_generators
public import Proofs.shift_weight_linearity

@[expose] public section
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller
open normed_smul_metric_space probabilistic_independence_bounds

theorem Cone.cone_mem_cone {L : Type} [valued_complete_lattice L] (gen : Set (step_function_structure_entropy_decomposition_determinant L)) : convex_cone_with_addition {y | Cone gen y} :=
  ⟨.zero, fun c _ h => .smul c h, fun _ h _ h' => .box h h'⟩

theorem Cone.above_mem_C {L : Type} [valued_complete_lattice L] {gen 𝒦 : Set (step_function_structure_entropy_decomposition_determinant L)} (h : convex_cone_with_addition 𝒦) (sub : gen ⊆ 𝒦)
    {y : step_function_structure_entropy_decomposition_determinant L} (hy : Cone gen y) : y ∈ 𝒦 := by
  induction hy with
  | gen hy => exact sub hy
  | zero => exact h.zero
  | box _ _ ih ih' => exact h.box _ ih _ ih'
  | smul c _ ih => exact h.smul c _ ih

variable {p m : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {D : dense_data_structure W} (S : zeta_measure_structure D) {γ : ℝ → ℝ≥0}
  {lam : ℝ≥0} {ι : ℕ ↪ ℕ} {g : transfer_structure_congruence p m} {d : ℕ}

def parameter_constraints_modular_lift_approximations (g : transfer_structure_congruence p m) (d : ℕ) : Prop :=
  tail_span g d = tail_span 1 d ∧ (pi_conjugates_u g fun _ : Fin d => m + 1) = low p m d

theorem stabilization_eventually_holds (g : transfer_structure_congruence p m) : ∀ᶠ d in atTop, parameter_constraints_modular_lift_approximations g d :=
  (eventually_map_low_eq_low_module_map_teichmuller_3 g).mono fun _ h => h.2

theorem parameter_constraints_modular_lift_approximations.stabilization_entry_bounded (approximation_implies_eventually_probabilistic_independence_bounds : parameter_constraints_modular_lift_approximations g d) (l : Fin d) {j : ℕ} (hj : j ≤ m + 1) :
    span_scaled_element (probabilistic_independence_bounds.no_bad_pair_up_to_r g l) j ≤ low p m d := by
  rw [← approximation_implies_eventually_probabilistic_independence_bounds.2]
  exact (valuation_monotone_module_map_teichmuller _ hj).trans (le_iSup (fun k : Fin d => span_scaled_element (probabilistic_independence_bounds.no_bad_pair_up_to_r g k) (m + 1)) l)

omit [Fact p.Prime] in
theorem parameter_constraints_modular_lift_approximations.stabilization_large_index_in_range (approximation_implies_eventually_probabilistic_independence_bounds : parameter_constraints_modular_lift_approximations g d) {l : ℕ} (hl : d ≤ l) : single_finsupp_probabilistic_independence_bounds l ∈ tail_span g d := by
  rw [approximation_implies_eventually_probabilistic_independence_bounds.1]
  exact Submodule.subset_span ⟨l, hl, rfl⟩

namespace zeta_measure_structure

def construct_sieve_object (γ : ℝ → ℝ≥0) (ι : ℕ ↪ ℕ) (g : transfer_structure_congruence p m) (d : ℕ) : Set W.M.F :=
  {x | Cone {y | ∃ (l : Fin d) (j : ℕ), j ≤ m + 1 ∧
    y = S.G γ (m + 1) j (teichmuller_rep_eval ι (probabilistic_independence_bounds.no_bad_pair_up_to_r g l))} x}

def eval_family_on_support (γ : ℝ → ℝ≥0) (lam : ℝ≥0) (ι : ℕ ↪ ℕ) (g : transfer_structure_congruence p m) (d : ℕ) : Set W.M.F :=
  {y | ∃ z ∈ S.construct_sieve_object γ ι g d, ∃ b : ℝ≥0, y = z ⊞₂ b • S.weight_majorant_definition γ lam ι m d}

variable [W.IsDense] (ok : valid_encoding_structure_conditional_midpoint_protocol p γ lam)
include ok

theorem mapped_element_in_cone {j : Fin d → ℕ} (hj : ∀ l, j l ≤ m + 1) :
    S.canonical_lift_to_function γ ι (pi_conjugates_u g j) ∈ S.construct_sieve_object γ ι g d := by
  rw [S.constructed_object_factors_through_evaluation ok.pf hj, g_function_construction]
  exact (Cone.cone_mem_cone _).span_of_finset_pairwise fun l _ => Cone.gen ⟨l, j l, hj l, rfl⟩

theorem cone_set_satisfies_property : convex_hull_like_set (S.construct_sieve_object γ ι g d) := by
  obtain ⟨ℒ, flat, sub, -⟩ :=
    S.existence_orthogonal_cone_family (n := m + 1) (E := fun l : Fin d => teichmuller_rep_eval ι (probabilistic_independence_bounds.no_bad_pair_up_to_r g l)) (measurable_split_coordinates g d)
  have le : S.construct_sieve_object γ ι g d ⊆ ℒ := fun x => Cone.above_mem_C ⟨flat.zero, flat.smul, flat.box⟩
    (by rintro _ ⟨l, j, hj, rfl⟩; exact sub l _ (.gen (.inl ⟨γ, j, ok.pf, hj, rfl⟩)))
  exact ⟨Cone.zero, fun c _ h => Cone.smul c h, fun _ h _ h' => Cone.box h h',
    fun x hx y hy z hz => flat.add x (le hx) y (le hy) z (le hz)⟩

theorem cone_element_has_target_property {z : W.M.F} (hz : z ∈ S.construct_sieve_object γ ι g d) : sub_equiv_mapped_inductive z := by
  obtain ⟨a, rfl⟩ :=
    S.cone_generated_by_G (E := fun l : Fin d => teichmuller_rep_eval ι (probabilistic_independence_bounds.no_bad_pair_up_to_r g l)) ok.pf (measurable_split_coordinates g d) hz
  exact S.has_property_weighted_sum_generators ok.pf (measurable_split_coordinates g d) a

theorem cone_element_bounded_by_lower (approximation_implies_eventually_probabilistic_independence_bounds : parameter_constraints_modular_lift_approximations g d) {z : W.M.F} (hz : z ∈ S.construct_sieve_object γ ι g d) :
    step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (S.canonical_lift_to_function γ ι (low p m d)) (S.weight_majorant_definition γ lam ι m d) z := by
  have o := (S.triple_property_of_approximation (ι := ι) ok m d).1
  refine o.witness_equivalence_under_condition.2 (Cone.above_mem_C (𝒦 := {z | normed_smul_metric_space.valid_params_probabilistic_independence_bounds _ _ z})
    ⟨by simp [normed_smul_metric_space.valid_params_probabilistic_independence_bounds], fun c _ h => h.smul c, fun _ h _ h' => valid_params_probabilistic_independence_bounds.box o h h'⟩ ?_ hz)
  rintro _ ⟨l, j, hj, rfl⟩
  rw [← S.constructed_object_at_coordinate_equals_G ok.pf (basis_vector_is_unit g l) hj]
  exact o.witness_equivalence_under_condition.1 (S.ordering_below_low_bound ok (approximation_implies_eventually_probabilistic_independence_bounds.stabilization_entry_bounded l hj))

theorem extended_cone_set_satisfies_property (approximation_implies_eventually_probabilistic_independence_bounds : parameter_constraints_modular_lift_approximations g d) : convex_hull_like_set (S.eval_family_on_support γ lam ι g d) := by
  have top_relation := (S.triple_property_of_approximation (ι := ι) ok m d).1
  exact (S.cone_set_satisfies_property ok).shift top_relation.symm fun x hx =>
    (add_comm _ _).trans (top_relation.witness_equivalence_under_condition.1 (S.cone_element_bounded_by_lower ok approximation_implies_eventually_probabilistic_independence_bounds hx))

theorem extended_cone_element_has_target_property (approximation_implies_eventually_probabilistic_independence_bounds : parameter_constraints_modular_lift_approximations g d) {y : W.M.F} (hy : y ∈ S.eval_family_on_support γ lam ι g d) : sub_equiv_mapped_inductive y := by
  obtain ⟨z, hz, b, rfl⟩ := hy
  have top : S.canonical_lift_to_function γ ι (low p m d) ∈ S.construct_sieve_object γ ι g d := approximation_implies_eventually_probabilistic_independence_bounds.2 ▸ S.mapped_element_in_cone ok fun _ => le_rfl
  refine free_addition_preserves (S.triple_property_of_approximation ok m d).1 (S.cone_element_bounded_by_lower ok approximation_implies_eventually_probabilistic_independence_bounds hz) (fun a a' => ?_) b
  exact S.cone_element_has_target_property ok (Cone.box (Cone.smul a hz) (Cone.smul a' top))

theorem eventually_in_scaled_set {N : cost_structure p m} (h : matrix_split_data g N) :
    ∀ᶠ d in atTop, S.modular_filter_def γ lam ι N ∈ S.eval_family_on_support γ lam ι g d := by
  obtain ⟨d₀, j, hj, h⟩ := h
  have hj' {c d} (hc : c ≤ m + 1) (l : Fin d) :
      (if hl : (l : ℕ) < d₀ then j ⟨l, hl⟩ else c) ≤ m + 1 := by
    split_ifs; exacts [hj _, hc]
  rcases h with rfl | rfl
  · filter_upwards [eventually_ge_atTop d₀] with d hd
    rw [S.fg_case_simplifies (is_fg_module_map_teichmuller_4 g j), span_extend_index hd]
    exact ⟨_, S.mapped_element_in_cone ok (hj' (Nat.zero_le _)), 0, by simp⟩
  · filter_upwards [stabilization_eventually_holds g, eventually_ge_atTop d₀] with d approximation_implies_eventually_probabilistic_independence_bounds hd
    rw [span_join_extend_index hd, S.limit_equals_stabilized_sum ok fun l hl => le_sup_right (a := pi_conjugates_u g _) (approximation_implies_eventually_probabilistic_independence_bounds.stabilization_large_index_in_range hl),
      ← approximation_implies_eventually_probabilistic_independence_bounds.2, span_meet_const_is_span (hj' le_rfl)]
    exact ⟨_, S.mapped_element_in_cone ok (hj' le_rfl), 1, by rw [one_smul]⟩

theorem cone_point_eventually_in_set {y : W.M.F} (h : Cone (S.modular_filter_def γ lam ι '' {N | matrix_split_data g N}) y) :
    ∀ᶠ d in atTop, y ∈ S.eval_family_on_support γ lam ι g d := by
  induction h with
  | gen hy =>
    obtain ⟨N, hN, rfl⟩ := hy
    exact S.eventually_in_scaled_set ok hN
  | zero => exact (stabilization_eventually_holds g).mono fun d approximation_implies_eventually_probabilistic_independence_bounds => (S.extended_cone_set_satisfies_property ok approximation_implies_eventually_probabilistic_independence_bounds).zero
  | box _ _ ih ih' =>
    filter_upwards [ih, ih', stabilization_eventually_holds g] with d a b approximation_implies_eventually_probabilistic_independence_bounds
    exact (S.extended_cone_set_satisfies_property ok approximation_implies_eventually_probabilistic_independence_bounds).box _ a _ b
  | smul c _ ih =>
    filter_upwards [ih, stabilization_eventually_holds g] with d a approximation_implies_eventually_probabilistic_independence_bounds
    exact (S.extended_cone_set_satisfies_property ok approximation_implies_eventually_probabilistic_independence_bounds).smul c _ a

end zeta_measure_structure
end entropy_decomposition_determinant.module_map_teichmuller
