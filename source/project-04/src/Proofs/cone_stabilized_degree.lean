module
public import Proofs.weight_majorant_approximation
public import Proofs.weighted_sum_generators
public import Proofs.shift_convexity_weight

@[expose] public section
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller
open normed_smul_metric_space probabilistic_independence_bounds

theorem Cone.cone_mem_cone {L : Type} [valued_complete_lattice L] (gen : Set (step_function_structure_entropy_decomposition_determinant L)) : cone_structure_probabilistic_independence_bounds {y | Cone gen y} :=
  ⟨.zero, fun c _ hy => .smul c hy, fun _ hy _ hy' => .box hy hy'⟩

theorem Cone.mem_2 {L : Type} [valued_complete_lattice L] {gen 𝒦 : Set (step_function_structure_entropy_decomposition_determinant L)} (h : cone_structure_probabilistic_independence_bounds 𝒦) (sub : gen ⊆ 𝒦) {y : step_function_structure_entropy_decomposition_determinant L}
    (hy : Cone gen y) : y ∈ 𝒦 := by
  induction hy with
  | gen hy => exact sub hy
  | zero => exact h.zero
  | box _ _ ih ih' => exact h.box _ ih _ ih'
  | smul c _ ih => exact h.smul c _ ih

variable {p m : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {D : dense_data_structure W} (S : graded_system D) {γ : ℝ → ℝ≥0} {lam : ℝ≥0}
  {ι : ℕ ↪ ℕ} {g : transfer_structure_congruence p m} {d : ℕ}

def tendsto_cubic_bound (g : transfer_structure_congruence p m) (d : ℕ) : Prop := tail_span g d = tail_span 1 d ∧ (const_map_witt_vector_valuation_filtration_2 g fun _ : Fin d => m + 1) = low p m d

theorem eventually_stabilized_degree_proof (g : transfer_structure_congruence p m) : ∀ᶠ d in atTop, tendsto_cubic_bound g d := (eventually_map_low_eq_low_module_map_teichmuller_2 g).mono fun _ h => h.2

theorem tendsto_cubic_bound.stabilized_degree_component_bound (implies_sieve_eventually : tendsto_cubic_bound g d) (l : Fin d) {j : ℕ} (hj : j ≤ m + 1) : span_scaled_element (probabilistic_independence_bounds.derivation_wronskian_property_transfer g l) j ≤ low p m d :=
  implies_sieve_eventually.2 ▸ (monotone_module_map_teichmuller _ hj).trans (le_iSup (fun l : Fin d => span_scaled_element (probabilistic_independence_bounds.derivation_wronskian_property_transfer g l) (m + 1)) l)

omit [Fact p.Prime] in
theorem tendsto_cubic_bound.stabilized_degree_membership (implies_sieve_eventually : tendsto_cubic_bound g d) {l : ℕ} (hl : d ≤ l) : single_finsupp_probabilistic_independence_bounds l ∈ tail_span g d :=
  implies_sieve_eventually.1 ▸ Submodule.subset_span ⟨l, hl, rfl⟩

namespace graded_system

def construct_jacket_instance (γ : ℝ → ℝ≥0) (ι : ℕ ↪ ℕ) (g : transfer_structure_congruence p m) (d : ℕ) : Set W.M.F :=
  {x | Cone {y | ∃ (l : Fin d) (j : ℕ), j ≤ m + 1 ∧ y = S.G γ (m + 1) j (teichmuller_rep_eval ι (probabilistic_independence_bounds.derivation_wronskian_property_transfer g l))} x}

def triple_from_pair (γ : ℝ → ℝ≥0) (lam : ℝ≥0) (ι : ℕ ↪ ℕ) (g : transfer_structure_congruence p m) (d : ℕ) : Set W.M.F :=
  {y | ∃ z ∈ S.construct_jacket_instance γ ι g d, ∃ b : ℝ≥0, y = z ⊞₂ b • S.weight_majorant_definition γ lam ι m d}

variable [W.IsDense] (ok : valid_encoding_structure_conditional_midpoint_protocol p γ lam)
include ok

theorem scaled_index_in_set {j : Fin d → ℕ} (hj : ∀ l, j l ≤ m + 1) : S.canonical_lift_to_function γ ι (const_map_witt_vector_valuation_filtration_2 g j) ∈ S.construct_jacket_instance γ ι g d := by
  rw [S.lift_agrees_with_construction ok.pf hj]
  exact (Cone.cone_mem_cone _).box_finset_sum fun l _ => .gen ⟨l, j l, hj l, rfl⟩

theorem set_is_weighted_sum_generators_2 : convex_hull_like_set (S.construct_jacket_instance γ ι g d) := by
  obtain ⟨ℒ, flat, mem, -⟩ := S.cone_separation_existence (coordinate_eval_is_measurable (ι := ι) g d)
  refine flat.subset_cone_is_cone (Cone.cone_mem_cone _) fun x hx => Cone.mem_2 flat.cone_mem_cone ?_ hx
  rintro _ ⟨l, j, hj, rfl⟩
  exact mem l _ (.gen (.inl ⟨γ, j, ok.pf, hj, rfl⟩))

theorem element_of_set_satisfies {z : W.M.F} (hz : z ∈ S.construct_jacket_instance γ ι g d) : sub_equiv_mapped_inductive z := by
  obtain ⟨a, rfl⟩ := S.cone_generator_characterization ok.pf (coordinate_eval_is_measurable (ι := ι) g d) hz
  exact S.weighted_sum_has_property_weighted_sum_generators ok.pf (coordinate_eval_is_measurable g d) a

theorem relation_holds_on_set (implies_sieve_eventually : tendsto_cubic_bound g d) {z : W.M.F} (hz : z ∈ S.construct_jacket_instance γ ι g d) :
    step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels (S.canonical_lift_to_function γ ι (low p m d)) (S.weight_majorant_definition γ lam ι m d) z := by
  have o := (S.approximation_and_bound (ι := ι) ok m d).1
  refine Cone.mem_2 (𝒦 := {z | step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels (S.canonical_lift_to_function γ ι (low p m d)) (S.weight_majorant_definition γ lam ι m d) z})
    ⟨o.mirror_eq_alternate_char.2 (dist_relation_zero _ _), fun c _ hx => o.mirror_smul_x hx c, fun _ hx _ hy => o.mirror_add hx hy⟩ ?_ hz
  rintro _ ⟨l, j, hj, rfl⟩
  rw [← S.lift_of_component ok.pf (unnamed_module_map_teichmuller g l) hj]
  exact S.below_low_2 ok (implies_sieve_eventually.stabilized_degree_component_bound l hj)

theorem set_is_weighted_sum_generators_3 (implies_sieve_eventually : tendsto_cubic_bound g d) : convex_hull_like_set (S.triple_from_pair γ lam ι g d) :=
  have o := (S.approximation_and_bound (ι := ι) ok m d).1.symm
  (S.set_is_weighted_sum_generators_2 ok).shift o fun _ hz => o.mirror_eq_alternate_char.1 (S.relation_holds_on_set ok implies_sieve_eventually hz).symm

theorem element_of_satisfies (implies_sieve_eventually : tendsto_cubic_bound g d) {y : W.M.F} (hy : y ∈ S.triple_from_pair γ lam ι g d) : sub_equiv_mapped_inductive y := by
  obtain ⟨z, hz, b, rfl⟩ := hy
  have top : S.canonical_lift_to_function γ ι (low p m d) ∈ S.construct_jacket_instance γ ι g d := implies_sieve_eventually.2 ▸ S.scaled_index_in_set ok fun _ => le_rfl
  exact free_convolution_transfer (S.approximation_and_bound ok m d).1 (S.relation_holds_on_set ok implies_sieve_eventually hz)
    (fun a c => S.element_of_set_satisfies (ι := ι) (g := g) (d := d) ok (.box (.smul a hz) (.smul c top))) b

theorem eventually_in_weighted_sum_generators {N : cost_structure p m} (h : matrix_split_data g N) : ∀ᶠ d in atTop, S.shifted_embedding_minus γ lam ι N ∈ S.triple_from_pair γ lam ι g d := by
  obtain ⟨d₀, j, hj, e⟩ := h
  filter_upwards [eventually_stabilized_degree_proof g, eventually_ge_atTop d₀] with d implies_sieve_eventually hd
  have bound : ∀ c ≤ m + 1, ∀ l : Fin d, (if hl : (l : ℕ) < d₀ then j ⟨l, hl⟩ else c) ≤ m + 1 := fun c hc l => by
    split_ifs
    exacts [hj _, hc]
  rcases e with rfl | rfl
  · refine ⟨_, S.scaled_index_in_set ok (bound 0 (Nat.zero_le _)), 0, ?_⟩
    rw [S.fg_s_implies_s_eq (is_fg_module_map_teichmuller_2 g j), ← extend_index hd, normed_smul_metric_space.zero_smul_eq_zero_normed_cone_structure_2, infop_zero_right]
  · refine ⟨_, S.scaled_index_in_set ok (bound _ le_rfl), 1, ?_⟩
    rw [sup_extend hd, S.decomposition_2 ok fun l hl => Submodule.mem_sup_right (implies_sieve_eventually.stabilized_degree_membership hl), ← implies_sieve_eventually.2,
      sup_meet_cancel (bound _ le_rfl), one_smul]

theorem cone_limit_in {y : W.M.F} (h : Cone (S.shifted_embedding_minus γ lam ι '' {N | matrix_split_data g N}) y) :
    ∀ᶠ d in atTop, y ∈ S.triple_from_pair γ lam ι g d := by
  have flat := (eventually_stabilized_degree_proof g).mono fun d implies_sieve_eventually => S.set_is_weighted_sum_generators_3 (ι := ι) ok implies_sieve_eventually
  induction h with
  | gen hy =>
    obtain ⟨N, hN, rfl⟩ := hy
    exact S.eventually_in_weighted_sum_generators ok hN
  | zero => exact flat.mono fun _ h => h.zero
  | box _ _ ih ih' => filter_upwards [flat, ih, ih'] with d h hy hy' using h.box _ hy _ hy'
  | smul c _ ih => filter_upwards [flat, ih] with d h hy using h.smul c _ hy

end graded_system
end entropy_decomposition_determinant.module_map_teichmuller
