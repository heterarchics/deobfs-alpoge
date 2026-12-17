import Proofs.pair_correlation_complexity

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.pair_correlation_complexity
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions
open bounded_height_framework.G
open entropy_decomposition_determinant.module_map_teichmuller (boolean_formula root_system_parameters sieve_parameter_context relative_rank_complement)
open entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup (quaternion_structure full_setup_structure valid_params_probabilistic_independence_bounds cell_lifting_data p_adic_hodge_data alg_hom_rename gen_set_at_j Z_F_family eventually_nonempty_extension_unitary_approximation_setup_3 nonempty_truncated_object expression_node_count)

theorem cubic_inequality_bound {ρ a : ℝ} (σ : ℝ) (h : max 2 (|ρ + a| + 2) ≤ σ) : ρ * σ + a * σ + 3 ≤ σ ^ 3 ∧ 2 < σ ^ 3 := by
  have h₂ : 2 ≤ σ := (le_max_left _ _).trans h
  have h₃ : ρ + a + 2 ≤ σ := by linarith [le_abs_self (ρ + a), (le_max_right _ _).trans h]
  have h₄ : σ ^ 2 ≤ σ ^ 3 := by nlinarith
  constructor <;> nlinarith

section Prime
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
  {p : ℕ} [Fact p.Prime] [NeZero p] {W : probabilistic_independence_bounds.alg_closure_zmod_p_probabilistic_independence_bounds p} {n : ℕ} {ζ : measure_minkowski_constructions.greedy_basis_inductive W n} {κ : ℝ}
  {E : seminorm_structure dep → probabilistic_independence_bounds.saturation_set → ZMod (p ^ n)} (d : quaternion_structure ζ κ (alg_hom_rename dep) E) {P : valid_params_probabilistic_independence_bounds}

theorem existence_nonempty_modular_structure (ok : P.base_change_data (alg_hom_rename dep) κ) (h_k_g_snd : P.R + P.Δ + 3 ≤ p) (hp : p ≠ 2) :
    ∃ (D : ℕ) (m : cell_lifting_data d.to_transfer_data P D), Nonempty (p_adic_hodge_data p (dep := dep) m.a.T D P.N) := by
  obtain ⟨c, hc⟩ := d.exists_nonempty_solution_for_odd_prime hp
  obtain ⟨D, hD, hD'⟩ := (hc.and (eventually_nonempty_extension_unitary_approximation_setup_3 d.to_transfer_data ok c)).exists
  obtain ⟨m⟩ := hD' hD
  have hΔ : 0 < P.Δ := (mul_pos_iff_of_pos_left ok.ε_pos).1 (lt_of_lt_of_le (by norm_num) ok.tower_one_lower_bound)
  have hN : 0 < P.N := (mul_pos_iff_of_pos_left ok.ε_pos).1 (ok.equiv_preserves_discriminant ▸ hΔ)
  exact ⟨D, m, nonempty_truncated_object (dep := dep) m.a.rep (fun I β => m.predicate_monotone_in_radius_v2 h_k_g_snd I β) (by linarith [ok.h_five_n_le_r])⟩

variable (ok : P.base_change_data (alg_hom_rename dep) κ) (h_k_g_snd : P.R + P.Δ + 3 ≤ p) {D : ℕ} {m : cell_lifting_data d.to_transfer_data P D}
  (h : p_adic_hodge_data p (dep := dep) m.a.T D P.N)

theorem pair_evaluation_membership (hB : transference_struct) (not_indep_x : ∀ l, 0 < dep l ∧ dep l ≤ n) {s : sieve_parameter_context} {σ : ℝ}
    (hA : P.A = s.A * σ) (hN : P.N = s.N * σ) (hΔ : P.Δ = s.ε * P.N) {k : ℕ} {V : Type} (y : V → ι → ℤ)
    (a : move_type ι V) (ha : a.base_change_data k) :
    (bounded_height_framework.G.packaged_transference_data d ok h_k_g_snd h).Pair ((sieve_parameter_context.S dep s (map_2 (fun v l => ((y v l : ℤ) : ZMod (p ^ n))) a)).eval (step_construction ζ E σ))
      (bounded_height_framework.zmod_to_submodule p dep P.N y a) := by
  cases a with
  | t z T θ =>
    obtain ⟨l, hl⟩ := ha.1
    refine .inl ⟨fun l => (((y z l : ℤ) : ZMod (p ^ n)).val : ℤ), T, θ * P.N,
      ⟨⟨(l, 0), (not_indep_x l).1⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hl⟩⟩, hB.eval_S_t_equals_inf_sup d ⟨⟨(l, 0), (not_indep_x l).1⟩⟩ hA hN hΔ _ T θ, ?_⟩
    change module_map_teichmuller.graded_ideal_witt_constructions.dual_annihilator_of_submodule p dep _ P.N _ = module_map_teichmuller.graded_ideal_witt_constructions.dual_annihilator_of_submodule p dep _ P.N _
    rw [hB.zmod_reduction_cell_eval_decomposition_2 (n := n) (fun l => (not_indep_x l).2)]
  | c ω γ =>
    obtain ⟨l, hl⟩ := ha.2.1
    exact .inr ⟨ω, γ * P.N, ha.1, ⟨⟨(l, 0), (not_indep_x l).1⟩, hl⟩, hB.val_of_algebra_map d ⟨⟨(l, 0), (not_indep_x l).1⟩⟩ hA hN hΔ ω γ, rfl⟩
end Prime

theorem main_proposition_statement_holds : main_proposition_statement := by
  intro hB ι _ _ dep n k kernel_nonzero not_indep_x h_intro_86 C ε hε hC h_kernel_bound epsilon_minus_one_mem h_extra_14 boolean_weight A ρ v₀ σ₀ hA boolean_component_weight par
  have hne' : Nonempty (partition_block dep) := ⟨⟨(kernel_nonzero.some, 0), (not_indep_x kernel_nonzero.some).1⟩⟩
  set b : ℝ := (Fintype.card (module_map_teichmuller.graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) : ℝ) with hb
  have epsilon_bound_3 : 100 * (b + 1) * ε ≤ 1 := h_extra_14
  intro p _ _ W ζ σ E V y ex equiv_extension_preserves_injectivity hσ hp
  obtain ⟨P, proportional_to_algebraic, auxiliary_type_unit_fin2_or_empty, congruence_sequence_property, h_par, ok, atom_2⟩ := par σ ((le_max_left _ _).trans hσ)
  obtain ⟨cut, two⟩ := cubic_inequality_bound (ρ := ρ) (a := ε * (ε / A)) σ ((le_max_right _ _).trans hσ)
  have discriminant_eq_2 : P.Δ = ε * P.N := h_par ▸ ok.equiv_preserves_discriminant
  have h_k_g_snd : P.R + P.Δ + 3 ≤ p := by
    rw [congruence_sequence_property, discriminant_eq_2, auxiliary_type_unit_fin2_or_empty, ← mul_assoc ε]
    exact cut.trans hp
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact absurd (two.trans_le hp) (by norm_num)
  have ex' : module_map_teichmuller.global_zeta_properties ζ (σ ^ 2) := ex
  have lt : ∀ β : module_map_teichmuller.graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep, alg_hom_rename dep β < n := fun β => lt_of_lt_of_le β.2 (not_indep_x β.1.1).2
  obtain ⟨reindex_family_via_equiv_structure_transfer_via_reindexing⟩ := ex'.blocks (alg_hom_rename dep) E lt equiv_extension_preserves_injectivity
  let d : quaternion_structure ζ (σ ^ 2) (alg_hom_rename dep) E := ⟨ex', lt, equiv_extension_preserves_injectivity, reindex_family_via_equiv_structure_transfer_via_reindexing⟩
  obtain ⟨D, m, ⟨h⟩⟩ := existence_nonempty_modular_structure d ok h_k_g_snd hp2
  let S := bounded_height_framework.G.packaged_transference_data d ok h_k_g_snd h
  have p_adic_prime_nonzero : rel_distance_mod_p_transference_main_2 ⟨A, ε, hA, hε⟩ ζ E σ = S.X.p_adic_prime_nonzero S.P :=
    congrArg₂ valued_lattice.rel (hB.eval_M_equals_dM_P d hne' proportional_to_algebraic) (hB.eval_equals_P d hne' proportional_to_algebraic auxiliary_type_unit_fin2_or_empty discriminant_eq_2)
  refine ⟨?_, fun x x' hx hx' hw => ?_⟩
  · have Z_satisfies_relation := (abs_le.1 S.x_approximates_r_times_volume).1
    have small : 10 * b * P.ε ≤ 1 / 2 := by rw [h_par]; nlinarith
    have pos : 0 ≤ P.r * volume.real (module_map_teichmuller.unitary_approximation_setup.simplex_x (module_map_teichmuller.graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) P.N) := boolean_component_weight.le.trans atom_2
    rw [p_adic_prime_nonzero]
    change -(10 * b * P.ε * (P.r * volume.real (module_map_teichmuller.unitary_approximation_setup.simplex_x _ P.N))) ≤
      S.X.p_adic_prime_nonzero S.P - P.r * volume.real (module_map_teichmuller.unitary_approximation_setup.simplex_x _ P.N) at Z_satisfies_relation
    nlinarith
  · have pr := pair_evaluation_membership d ok h_k_g_snd h hB not_indep_x (s := ⟨A, ε, hA, hε⟩) proportional_to_algebraic auxiliary_type_unit_fin2_or_empty discriminant_eq_2 (k := k) y
    have key := h_kernel_bound S ((le_of_eq h_par).trans epsilon_minus_one_mem) (move_type ι V)
      (fun a => (sieve_parameter_context.S dep ⟨A, ε, hA, hε⟩ (map_2 (fun v l => ((y v l : ℤ) : ZMod (p ^ n))) a)).eval (step_construction ζ E σ))
      (bounded_height_framework.zmod_to_submodule p dep P.N y) x x'
      (hx.mono fun a ha => pr a ha) (hx'.mono fun a ha => pr a ha)
    have h_scale_eq_p : sieve_parameter_context.N ⟨A, ε, hA, hε⟩ * σ = P.N := auxiliary_type_unit_fin2_or_empty.symm
    simp only [eval_mod_p, module_map_teichmuller.boolean_formula.eval_bind_eval]
    rw [h_scale_eq_p, p_adic_prime_nonzero]
    refine key.trans (mul_le_mul_of_nonneg_right ?_ S.x_of_p_strictly_positive.le)
    change C * _ * P.ε ≤ 1 / (k : ℝ)
    rw [h_par]
    have hw' : ((expression_node_count x : ℝ) + expression_node_count x') ≤ k := by exact_mod_cast hw
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw' hC) hε.le).trans boolean_weight

end bounded_height_framework.E.pair_correlation_complexity
