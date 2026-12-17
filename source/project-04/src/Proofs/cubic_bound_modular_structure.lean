import Proofs.pair_correlation_complexity

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.pair_correlation_complexity
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions
open bounded_height_framework.G
open entropy_decomposition_determinant.module_map_teichmuller (boolean_formula search_witness ultrafilter_limit_structure_reduction_valuation_roth relative_rank_complement)
open entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup (diophantine_data full_setup_structure sieve_parameter_conditions valuation_data_structure_bounded_ackermann_dependence_framework lifted_basis_structure alg_hom_rename gen_set_at_j alg_hom_eval eventually_nonempty_extension_unitary_approximation_setup_2 nonempty_truncation_existence expression_node_count)

theorem cubic_inequality_bound {ρ a : ℝ} (σ : ℝ) (h : max 2 (|ρ + a| + 2) ≤ σ) : ρ * σ + a * σ + 3 ≤ σ ^ 3 ∧ 2 < σ ^ 3 := by
  have h₂ : 2 ≤ σ := (le_max_left _ _).trans h
  have h₃ : ρ + a + 2 ≤ σ := by linarith [le_abs_self (ρ + a), (le_max_right _ _).trans h]
  have h₄ : σ ^ 2 ≤ σ ^ 3 := by nlinarith
  constructor <;> nlinarith

section Prime
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
  {p : ℕ} [Fact p.Prime] [NeZero p] {W : probabilistic_independence_bounds.alg_closure_zmod_p_probabilistic_independence_bounds p} {n : ℕ} {ζ : measure_minkowski_constructions.greedy_basis_inductive W n} {κ : ℝ}
  {E : dimension_parameters dep → probabilistic_independence_bounds.product_finite_type → ZMod (p ^ n)} (d : diophantine_data ζ κ (alg_hom_rename dep) E) {P : sieve_parameter_conditions}

theorem existence_nonempty_modular_structure (ok : P.valid_encoding_structure_conditional_midpoint_protocol (alg_hom_rename dep) κ) (h_k_g_snd : P.R + P.Δ + 3 ≤ p) (hp : p ≠ 2) :
    ∃ (D : ℕ) (m : valuation_data_structure_bounded_ackermann_dependence_framework d.property_transfer_to_module P D), Nonempty (lifted_basis_structure p (dep := dep) m.a.T D P.N) := by
  obtain ⟨c, hc⟩ := d.existence_nonempty_structure_for_large_D hp
  obtain ⟨D, hD, hD'⟩ := (hc.and (eventually_nonempty_extension_unitary_approximation_setup_2 d.property_transfer_to_module ok c)).exists
  obtain ⟨m⟩ := hD' hD
  have hΔ : 0 < P.Δ := (mul_pos_iff_of_pos_left ok.ε_pos).1 (lt_of_lt_of_le (by norm_num) ok.sigma_tendsto_at_top)
  have hN : 0 < P.N := (mul_pos_iff_of_pos_left ok.ε_pos).1 (ok.equiv_preserves_discriminant ▸ hΔ)
  exact ⟨D, m, nonempty_truncation_existence (dep := dep) m.a.rep (fun I β => m.step_indicator_diff_orthogonal_pair_lattice_steps h_k_g_snd I β) (by linarith [ok.h_five_n_le_r])⟩

variable (ok : P.valid_encoding_structure_conditional_midpoint_protocol (alg_hom_rename dep) κ) (h_k_g_snd : P.R + P.Δ + 3 ≤ p) {D : ℕ} {m : valuation_data_structure_bounded_ackermann_dependence_framework d.property_transfer_to_module P D}
  (h : lifted_basis_structure p (dep := dep) m.a.T D P.N)

theorem pair_evaluation_membership (hB : transference_struct) (not_indep_x : ∀ l, 0 < dep l ∧ dep l ≤ n) {s : ultrafilter_limit_structure_reduction_valuation_roth} {σ : ℝ}
    (hA : P.A = s.A * σ) (hN : P.N = s.N * σ) (hΔ : P.Δ = s.ε * P.N) {k : ℕ} {V : Type} (y : V → ι → ℤ)
    (a : move_type ι V) (ha : a.valid_encoding_structure_conditional_midpoint_protocol k) :
    (bounded_height_framework.G.packaged_transference_data d ok h_k_g_snd h).Pair ((ultrafilter_limit_structure_reduction_valuation_roth.S dep s (map_3 (fun v l => ((y v l : ℤ) : ZMod (p ^ n))) a)).eval (step_construction ζ E σ))
      (bounded_height_framework.zmod_to_submodule p dep P.N y a) := by
  cases a with
  | t z T θ =>
    obtain ⟨l, hl⟩ := ha.1
    refine .inl ⟨fun l => (((y z l : ℤ) : ZMod (p ^ n)).val : ℤ), T, θ * P.N,
      ⟨⟨(l, 0), (not_indep_x l).1⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hl⟩⟩, hB.sS_t_eval d ⟨⟨(l, 0), (not_indep_x l).1⟩⟩ hA hN hΔ _ T θ, ?_⟩
    change module_map_teichmuller.graded_ideal_witt_constructions.dual_annihilator_of_submodule p dep _ P.N _ = module_map_teichmuller.graded_ideal_witt_constructions.dual_annihilator_of_submodule p dep _ P.N _
    rw [hB.zmod_reduction_cell_eval_decomposition_2 (n := n) (fun l => (not_indep_x l).2)]
  | c ω γ =>
    obtain ⟨l, hl⟩ := ha.2.1
    exact .inr ⟨ω, γ * P.N, ha.1, ⟨⟨(l, 0), (not_indep_x l).1⟩, hl⟩, hB.sS_c_eval d ⟨⟨(l, 0), (not_indep_x l).1⟩⟩ hA hN hΔ ω γ, rfl⟩
end Prime

theorem main_proposition_statement_holds : main_proposition_statement := by
  intro hB ι _ _ dep n k kernel_nonzero not_indep_x h_intro_64 C ε hε hC h_kernel_bound epsilon_minus_one_mem h_extra_15 boolean_weight A ρ v₀ σ₀ hA fatou_component par
  have hne' : Nonempty (partition_block dep) := ⟨⟨(kernel_nonzero.some, 0), (not_indep_x kernel_nonzero.some).1⟩⟩
  set b : ℝ := (Fintype.card (module_map_teichmuller.graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) : ℝ) with hb
  have epsilon_bound_2 : 100 * (b + 1) * ε ≤ 1 := h_extra_15
  intro p _ _ W ζ σ E V y ex pair_AD_satisfies hσ hp
  obtain ⟨P, proportional_to_algebraic, auxiliary_type_unit_fin2_or_empty, gamma_matrix_symplectic_identities, h_par, ok, atom_2⟩ := par σ ((le_max_left _ _).trans hσ)
  obtain ⟨cut, two⟩ := cubic_inequality_bound (ρ := ρ) (a := ε * (ε / A)) σ ((le_max_right _ _).trans hσ)
  have discriminant_eq_2 : P.Δ = ε * P.N := h_par ▸ ok.equiv_preserves_discriminant
  have h_k_g_snd : P.R + P.Δ + 3 ≤ p := by
    rw [gamma_matrix_symplectic_identities, discriminant_eq_2, auxiliary_type_unit_fin2_or_empty, ← mul_assoc ε]
    exact cut.trans hp
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact absurd (two.trans_le hp) (by norm_num)
  have ex' : module_map_teichmuller.compatible_shift_sequences ζ (σ ^ 2) := ex
  have lt : ∀ β : module_map_teichmuller.graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep, alg_hom_rename dep β < n := fun β => lt_of_lt_of_le β.2 (not_indep_x β.1.1).2
  obtain ⟨interleaved_element_construction⟩ := ex'.blocks (alg_hom_rename dep) E lt pair_AD_satisfies
  let d : diophantine_data ζ (σ ^ 2) (alg_hom_rename dep) E := ⟨ex', lt, pair_AD_satisfies, interleaved_element_construction⟩
  obtain ⟨D, m, ⟨h⟩⟩ := existence_nonempty_modular_structure d ok h_k_g_snd hp2
  let S := bounded_height_framework.G.packaged_transference_data d ok h_k_g_snd h
  have le_E_j : rel_distance_mod_p_transference_main_2 ⟨A, ε, hA, hε⟩ ζ E σ = S.X.le_E_j S.P :=
    congrArg₂ valued_lattice.rel (hB.sM_eval d hne' proportional_to_algebraic) (hB.s_eval d hne' proportional_to_algebraic auxiliary_type_unit_fin2_or_empty discriminant_eq_2)
  refine ⟨?_, fun x x' hx hx' hw => ?_⟩
  · have of_target := (abs_le.1 S.x_eval_volume_approx_bound).1
    have small : 10 * b * P.ε ≤ 1 / 2 := by rw [h_par]; nlinarith
    have pos : 0 ≤ P.r * volume.real (module_map_teichmuller.unitary_approximation_setup.simplex_x (module_map_teichmuller.graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) P.N) := fatou_component.le.trans atom_2
    rw [le_E_j]
    change -(10 * b * P.ε * (P.r * volume.real (module_map_teichmuller.unitary_approximation_setup.simplex_x _ P.N))) ≤
      S.X.le_E_j S.P - P.r * volume.real (module_map_teichmuller.unitary_approximation_setup.simplex_x _ P.N) at of_target
    nlinarith
  · have pr := pair_evaluation_membership d ok h_k_g_snd h hB not_indep_x (s := ⟨A, ε, hA, hε⟩) proportional_to_algebraic auxiliary_type_unit_fin2_or_empty discriminant_eq_2 (k := k) y
    have key := h_kernel_bound S ((le_of_eq h_par).trans epsilon_minus_one_mem) (move_type ι V)
      (fun a => (ultrafilter_limit_structure_reduction_valuation_roth.S dep ⟨A, ε, hA, hε⟩ (map_3 (fun v l => ((y v l : ℤ) : ZMod (p ^ n))) a)).eval (step_construction ζ E σ))
      (bounded_height_framework.zmod_to_submodule p dep P.N y) x x'
      (hx.mono fun a ha => pr a ha) (hx'.mono fun a ha => pr a ha)
    have h_scale_eq_p : ultrafilter_limit_structure_reduction_valuation_roth.N ⟨A, ε, hA, hε⟩ * σ = P.N := auxiliary_type_unit_fin2_or_empty.symm
    simp only [eval_mod_p, module_map_teichmuller.boolean_formula.eval_bind_free_lattice_evaluation]
    rw [h_scale_eq_p, le_E_j]
    refine key.trans (mul_le_mul_of_nonneg_right ?_ S.x_positive_frobenius_weighted_sandwich.le)
    change C * _ * P.ε ≤ 1 / (k : ℝ)
    rw [h_par]
    have hw' : ((expression_node_count x : ℝ) + expression_node_count x') ≤ k := by exact_mod_cast hw
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw' hC) hε.le).trans boolean_weight

end bounded_height_framework.E.pair_correlation_complexity
