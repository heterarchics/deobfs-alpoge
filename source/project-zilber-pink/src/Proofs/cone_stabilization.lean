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

theorem Cone.lift_zero_mem {L : Type} [valued_complete_lattice L] {gen 𝒦 : Set (step_function_structure_entropy_decomposition_determinant L)} (h : convex_cone_with_addition 𝒦) (sub : gen ⊆ 𝒦)
    {y : step_function_structure_entropy_decomposition_determinant L} (hy : Cone gen y) : y ∈ 𝒦 := by
  induction hy with
  | gen hy => exact sub hy
  | zero => exact h.zero
  | box _ _ ih ih' => exact h.box _ ih _ ih'
  | smul c _ ih => exact h.smul c _ ih

variable {p m : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {D : dense_data_structure W} (S : zeta_measure_structure D) {γ : ℝ → ℝ≥0}
  {lam : ℝ≥0} {ι : ℕ ↪ ℕ} {g : transfer_structure_congruence p m} {d : ℕ}

def parameter_constraints_modular_lift_approximations (g : transfer_structure_congruence p m) (d : ℕ) : Prop :=
  tail_span g d = tail_span 1 d ∧ (sup_of_scaled_elements g fun _ : Fin d => m + 1) = low p m d

theorem stabilization_eventually_holds (g : transfer_structure_congruence p m) : ∀ᶠ d in atTop, parameter_constraints_modular_lift_approximations g d :=
  (eventually_map_low_eq_low_module_map_teichmuller_3 g).mono fun _ h => h.2

theorem parameter_constraints_modular_lift_approximations.submodule_finrank_bound (nilpotent_vector_in_span : parameter_constraints_modular_lift_approximations g d) (l : Fin d) {j : ℕ} (hj : j ≤ m + 1) :
    height_inv_real_le_two (probabilistic_independence_bounds.apply_group_element_at_index g l) j ≤ low p m d := by
  rw [← nilpotent_vector_in_span.2]
  exact (divisibility_property_implication _ hj).trans (le_iSup (fun k : Fin d => height_inv_real_le_two (probabilistic_independence_bounds.apply_group_element_at_index g k) (m + 1)) l)

omit [Fact p.Prime] in
theorem parameter_constraints_modular_lift_approximations.stabilization_large_index_in_range (nilpotent_vector_in_span : parameter_constraints_modular_lift_approximations g d) {l : ℕ} (hl : d ≤ l) : single_finsupp_probabilistic_independence_bounds l ∈ tail_span g d := by
  rw [nilpotent_vector_in_span.1]
  exact Submodule.subset_span ⟨l, hl, rfl⟩

namespace zeta_measure_structure

def derivation_orbit_set (γ : ℝ → ℝ≥0) (ι : ℕ ↪ ℕ) (g : transfer_structure_congruence p m) (d : ℕ) : Set W.M.F :=
  {x | Cone {y | ∃ (l : Fin d) (j : ℕ), j ≤ m + 1 ∧
    y = S.G γ (m + 1) j (theta_specialization ι (probabilistic_independence_bounds.apply_group_element_at_index g l))} x}

def eval_family_on_support (γ : ℝ → ℝ≥0) (lam : ℝ≥0) (ι : ℕ ↪ ℕ) (g : transfer_structure_congruence p m) (d : ℕ) : Set W.M.F :=
  {y | ∃ z ∈ S.derivation_orbit_set γ ι g d, ∃ b : ℝ≥0, y = z ⊞₂ b • S.weight_majorant_definition γ lam ι m d}

variable [W.IsDense] (ok : base_change_data p γ lam)
include ok

theorem mapped_element_in_cone {j : Fin d → ℕ} (hj : ∀ l, j l ≤ m + 1) :
    S.canonical_lift_to_function γ ι (sup_of_scaled_elements g j) ∈ S.derivation_orbit_set γ ι g d := by
  rw [S.constructed_object_factors_through_evaluation ok.pf hj, g_function_construction]
  exact (Cone.cone_mem_cone _).span_of_finset_pairwise fun l _ => Cone.gen ⟨l, j l, hj l, rfl⟩

theorem cone_set_satisfies_property : convex_hull_like_set (S.derivation_orbit_set γ ι g d) := by
  obtain ⟨ℒ, flat, sub, -⟩ :=
    S.existence_orthogonal_cone_family (n := m + 1) (E := fun l : Fin d => theta_specialization ι (probabilistic_independence_bounds.apply_group_element_at_index g l)) (coordinate_expansion_is_polynomial g d)
  have le : S.derivation_orbit_set γ ι g d ⊆ ℒ := fun x => Cone.lift_zero_mem ⟨flat.zero, flat.smul, flat.box⟩
    (by rintro _ ⟨l, j, hj, rfl⟩; exact sub l _ (.gen (.inl ⟨γ, j, ok.pf, hj, rfl⟩)))
  exact ⟨Cone.zero, fun c _ h => Cone.smul c h, fun _ h _ h' => Cone.box h h',
    fun x hx y hy z hz => flat.add x (le hx) y (le hy) z (le hz)⟩

theorem cone_element_has_target_property {z : W.M.F} (hz : z ∈ S.derivation_orbit_set γ ι g d) : sub_equiv_mapped_inductive z := by
  obtain ⟨a, rfl⟩ :=
    S.cone_generated_by_G (E := fun l : Fin d => theta_specialization ι (probabilistic_independence_bounds.apply_group_element_at_index g l)) ok.pf (coordinate_expansion_is_polynomial g d) hz
  exact S.has_property_weighted_sum_generators ok.pf (coordinate_expansion_is_polynomial g d) a

theorem cone_element_bounded_by_lower (nilpotent_vector_in_span : parameter_constraints_modular_lift_approximations g d) {z : W.M.F} (hz : z ∈ S.derivation_orbit_set γ ι g d) :
    step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (S.canonical_lift_to_function γ ι (low p m d)) (S.weight_majorant_definition γ lam ι m d) z := by
  have o := (S.triple_property_of_approximation (ι := ι) ok m d).1
  refine o.witness_equivalence_under_condition.2 (Cone.lift_zero_mem (𝒦 := {z | normed_smul_metric_space.valid_params_probabilistic_independence_bounds _ _ z})
    ⟨by simp [normed_smul_metric_space.valid_params_probabilistic_independence_bounds], fun c _ h => h.smul c, fun _ h _ h' => valid_params_probabilistic_independence_bounds.box o h h'⟩ ?_ hz)
  rintro _ ⟨l, j, hj, rfl⟩
  rw [← S.constructed_object_at_coordinate_equals_G ok.pf (basis_vector_is_unit g l) hj]
  exact o.witness_equivalence_under_condition.1 (S.ordering_below_low_bound ok (nilpotent_vector_in_span.submodule_finrank_bound l hj))

theorem extended_cone_set_satisfies_property (nilpotent_vector_in_span : parameter_constraints_modular_lift_approximations g d) : convex_hull_like_set (S.eval_family_on_support γ lam ι g d) := by
  have weight_inverse_exists := (S.triple_property_of_approximation (ι := ι) ok m d).1
  exact (S.cone_set_satisfies_property ok).shift weight_inverse_exists.symm fun x hx =>
    (add_comm _ _).trans (weight_inverse_exists.witness_equivalence_under_condition.1 (S.cone_element_bounded_by_lower ok nilpotent_vector_in_span hx))

theorem extended_cone_element_has_target_property (nilpotent_vector_in_span : parameter_constraints_modular_lift_approximations g d) {y : W.M.F} (hy : y ∈ S.eval_family_on_support γ lam ι g d) : sub_equiv_mapped_inductive y := by
  obtain ⟨z, hz, b, rfl⟩ := hy
  have top : S.canonical_lift_to_function γ ι (low p m d) ∈ S.derivation_orbit_set γ ι g d := nilpotent_vector_in_span.2 ▸ S.mapped_element_in_cone ok fun _ => le_rfl
  refine free_addition_preserves (S.triple_property_of_approximation ok m d).1 (S.cone_element_bounded_by_lower ok nilpotent_vector_in_span hz) (fun a a' => ?_) b
  exact S.cone_element_has_target_property ok (Cone.box (Cone.smul a hz) (Cone.smul a' top))

theorem eventually_in_scaled_set {N : theta_function_properties_trace_identities_and_valuation_bounds p m} (h : matrix_split_data g N) :
    ∀ᶠ d in atTop, S.modular_filter_def γ lam ι N ∈ S.eval_family_on_support γ lam ι g d := by
  obtain ⟨d₀, j, hj, h⟩ := h
  have hj' {c d} (hc : c ≤ m + 1) (l : Fin d) :
      (if hl : (l : ℕ) < d₀ then j ⟨l, hl⟩ else c) ≤ m + 1 := by
    split_ifs; exacts [hj _, hc]
  rcases h with rfl | rfl
  · filter_upwards [eventually_ge_atTop d₀] with d hd
    rw [S.fg_case_simplifies (is_fg_module_map_teichmuller_4 g j), span_extend_index hd]
    exact ⟨_, S.mapped_element_in_cone ok (hj' (Nat.zero_le _)), 0, by simp⟩
  · filter_upwards [stabilization_eventually_holds g, eventually_ge_atTop d₀] with d nilpotent_vector_in_span hd
    rw [span_join_extend_index hd, S.limit_equals_stabilized_sum ok fun l hl => le_sup_right (a := sup_of_scaled_elements g _) (nilpotent_vector_in_span.stabilization_large_index_in_range hl),
      ← nilpotent_vector_in_span.2, span_meet_const_is_span (hj' le_rfl)]
    exact ⟨_, S.mapped_element_in_cone ok (hj' le_rfl), 1, by rw [one_smul]⟩

theorem cone_point_eventually_in_set {y : W.M.F} (h : Cone (S.modular_filter_def γ lam ι '' {N | matrix_split_data g N}) y) :
    ∀ᶠ d in atTop, y ∈ S.eval_family_on_support γ lam ι g d := by
  induction h with
  | gen hy =>
    obtain ⟨N, hN, rfl⟩ := hy
    exact S.eventually_in_scaled_set ok hN
  | zero => exact (stabilization_eventually_holds g).mono fun d nilpotent_vector_in_span => (S.extended_cone_set_satisfies_property ok nilpotent_vector_in_span).zero
  | box _ _ ih ih' =>
    filter_upwards [ih, ih', stabilization_eventually_holds g] with d a b nilpotent_vector_in_span
    exact (S.extended_cone_set_satisfies_property ok nilpotent_vector_in_span).box _ a _ b
  | smul c _ ih =>
    filter_upwards [ih, stabilization_eventually_holds g] with d a nilpotent_vector_in_span
    exact (S.extended_cone_set_satisfies_property ok nilpotent_vector_in_span).smul c _ a

end zeta_measure_structure
end entropy_decomposition_determinant.module_map_teichmuller
