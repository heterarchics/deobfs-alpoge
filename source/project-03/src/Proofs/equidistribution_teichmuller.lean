module

public import Proofs.opaque_shift_composition
public import Proofs.zmod_lattice_rank
public import Proofs.frobenius_weighted_sandwich_2
public import Proofs.witt_vector_unit_construction
public import Proofs.pair_sigma_equiv

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller
open unitary_approximation_setup

private theorem map_preserves_eventually_predicate {α β : Type} {q : β → Prop} {f : α → β} {x : boolean_formula α} (h : x.holds_free_lattice_evaluation fun a => q (f a)) :
    (x.map f).holds_free_lattice_evaluation q := boolean_formula.holds_free_lattice_evaluation.bind_2 (q := fun a => q (f a)) (q' := q) (g := fun a => .atom (f a)) (fun _ ha => ha) h

private theorem map_preserves_nonzero {V V' : Type} (f : V → V') {a : move_type V} (h : a.valid_encoding_structure_conditional_midpoint_protocol) : (a.map f).valid_encoding_structure_conditional_midpoint_protocol := by
  cases a <;> exact h

private theorem cubic_growth_dominance {ρ a : ℝ} : ∃ σ₁ : ℝ, ∀ σ, σ₁ ≤ σ → ρ * σ + a * σ + 3 ≤ σ ^ 3 ∧ 2 < σ ^ 3 := by
  refine ⟨max 2 (|ρ + a| + 2), fun σ h => ?_⟩
  have h₂ : 2 ≤ σ := (le_max_left _ _).trans h
  have h₃ : ρ + a + 2 ≤ σ := by linarith [le_abs_self (ρ + a), (le_max_right _ _).trans h]
  have h₄ : σ ^ 2 ≤ σ ^ 3 := by nlinarith
  constructor <;> nlinarith

section Prime
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : probabilistic_independence_bounds.alg_closure_zmod_p_probabilistic_independence_bounds p} {n : ℕ} {ζ : measure_minkowski_constructions.greedy_basis_inductive W n} {σ : ℝ}
  {E : is_norm_on_R2 n → probabilistic_independence_bounds.product_finite_type → ZMod (p ^ n)} (d : filtered_measure_data ζ (σ ^ 2) (alg_hom_rename (module_map_teichmuller.graded_ideal_witt_constructions.special_index_seq n)) (extend_family_with_bool E)) {P : sieve_parameter_conditions}

private theorem diagram_data_existence (ok : P.valid_encoding_structure_conditional_midpoint_protocol (alg_hom_rename (module_map_teichmuller.graded_ideal_witt_constructions.special_index_seq n)) (σ ^ 2)) (h_k_g_snd : P.R + P.Δ + 3 ≤ p) (hp : p ≠ 2) :
    ∃ (D : ℕ) (m : cell_lifting_data d.mem_range_iff_scalar_condition P D), Nonempty (lifted_basis_structure p (dep := module_map_teichmuller.graded_ideal_witt_constructions.special_index_seq n) m.a.T D P.N) := by
  obtain ⟨c, hc⟩ := d.existence_nonempty_structure_for_large_D hp
  obtain ⟨D, hD, hD'⟩ := (hc.and (eventually_nonempty_extension_unitary_approximation_setup_2 d.mem_range_iff_scalar_condition ok c)).exists
  obtain ⟨m⟩ := hD' hD
  have hΔ : 0 < P.Δ := (mul_pos_iff_of_pos_left ok.ε_pos).1 (lt_of_lt_of_le (by norm_num) ok.sigma_tendsto_at_top)
  have hN : 0 < P.N := (mul_pos_iff_of_pos_left ok.ε_pos).1 (ok.equiv_preserves_discriminant ▸ hΔ)
  exact ⟨D, m, nonempty_truncation_existence (dep := module_map_teichmuller.graded_ideal_witt_constructions.special_index_seq n) m.a.rep (fun I β => m.step_indicator_diff_orthogonal_pair_lattice_steps h_k_g_snd I β) (by linarith [ok.h_five_n_le_r])⟩

variable (ok : P.valid_encoding_structure_conditional_midpoint_protocol (alg_hom_rename (module_map_teichmuller.graded_ideal_witt_constructions.special_index_seq n)) (σ ^ 2)) (h_k_g_snd : P.R + P.Δ + 3 ≤ p) {D : ℕ} {m : cell_lifting_data d.mem_range_iff_scalar_condition P D}
  (h : lifted_basis_structure p (dep := module_map_teichmuller.graded_ideal_witt_constructions.special_index_seq n) m.a.T D P.N)
abbrev unitary_approximation_setup.pair_construction_module_map_teichmuller : full_setup_structure (module_map_teichmuller.graded_ideal_witt_constructions.special_index_seq n) := ⟨p, W.M, σ ^ 2, d.mem_range_iff_scalar_condition, P, ok, D, m, h_k_g_snd, h⟩

private theorem computable_pair_computable_function_closure_5_2 (hn : 0 < n) {s : scale_params} (hA : P.A = s.A * σ) (hN : P.N = s.N * σ) (hΔ : P.Δ = s.ε * P.N)
    (a : move_type (tree_truncation_data (ZMod (p ^ n)))) (ha : a.valid_encoding_structure_conditional_midpoint_protocol) :
    (pair_construction_module_map_teichmuller d ok h_k_g_snd h).Pair ((s.S n a).eval (step_construction ζ E σ)) (zmod_to_submodule p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n P.N a) := by
  cases a with
  | t z T θ => exact .inl ⟨fun l => ((z l).val : ℤ), T, θ * P.N, image_of_nonempty_finset_is_nonempty_unitary_approximation_setup_2 hn ha.1, sS_t_eval d hA hN hΔ z T θ, rfl⟩
  | c ω γ =>
    obtain ⟨l, hl⟩ := ha.2.1
    obtain ⟨β, rfl⟩ := existence_bounded_coupling hn l
    exact .inr ⟨ω, γ * P.N, ha.1, ⟨β, hl⟩, sS_c_eval d hA hN hΔ ω γ, rfl⟩
end Prime

theorem equidistribution_property_main_result : equidistribution_property opaque_function_via_compatible_shift_sequences normalized_relative_rank := by
  intro n V 𝒲 η hn h_theta_param hη
  obtain ⟨C, ε₀, hC, hε₀, H⟩ := main_approximation_theorem_unitary_approximation_setup (graded_ideal_witt_constructions.special_index_seq n)
  set k : ℝ := (𝒲.map fun q => ((expression_node_count q.1 : ℝ) + expression_node_count q.2)).sum with hk
  have hk₀ : ∀ x ∈ 𝒲.map fun q => ((expression_node_count q.1 : ℝ) + expression_node_count q.2), 0 ≤ x := by
    intro x hx
    obtain ⟨q, -, rfl⟩ := List.mem_map.1 hx
    positivity
  have nat_degree_le_k : ∀ q ∈ 𝒲, ((expression_node_count q.1 : ℝ) + expression_node_count q.2) ≤ k := fun q hq =>
    List.single_le_sum hk₀ _ (List.mem_map_of_mem hq)
  have hk₁ : 0 ≤ k := List.sum_nonneg hk₀
  set b : ℝ := (Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule (graded_ideal_witt_constructions.special_index_seq n)) : ℝ) with hb
  have hb₀ : 0 ≤ b := Nat.cast_nonneg _
  set ε := min ε₀ (min (1 / (100 * (b + 1))) (η / (C * k + 1))) with hε
  have εpos : 0 < ε := by positivity
  have h_extra_16 : 100 * (b + 1) * ε ≤ 1 := by
    have : ε ≤ 1 / (100 * (b + 1)) := (min_le_right _ _).trans (min_le_left _ _)
    rwa [le_div_iff₀ (by positivity), mul_comm] at this
  have ck_eps_le_eta : C * k * ε ≤ η := by
    have : ε ≤ η / (C * k + 1) := (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this
    nlinarith
  obtain ⟨A, ρ, v₀, σ₀, hA, boolean_component_weight, par⟩ := exists_z_pair_eq_sig (alg_hom_rename (graded_ideal_witt_constructions.special_index_seq n)) εpos h_extra_16
  obtain ⟨σ₁, h_growth_3⟩ := cubic_growth_dominance (ρ := ρ) (a := ε * (ε / A))
  refine ⟨⟨A, ε, hA, εpos⟩, v₀ / 2, max σ₀ σ₁, by positivity, ?_⟩
  intro p _ _ W ζ σ E y ex pair_AD_satisfies hσ hp val h_prime
  obtain ⟨P, proportional_to_algebraic, auxiliary_type_unit_fin2_or_empty, gamma_matrix_symplectic_identities, h_par, ok, atom_2⟩ := par σ ((le_max_left _ _).trans hσ)
  obtain ⟨cut, two⟩ := h_growth_3 σ ((le_max_right _ _).trans hσ)
  have discriminant_eq_3 : P.Δ = ε * P.N := h_par ▸ ok.equiv_preserves_discriminant
  have h_k_g_snd : P.R + P.Δ + 3 ≤ p := by
    rw [gamma_matrix_symplectic_identities, discriminant_eq_3, auxiliary_type_unit_fin2_or_empty, ← mul_assoc ε]
    exact cut.trans hp
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact absurd (two.trans_le hp) (by norm_num)
  obtain ⟨interleaved_element_construction⟩ := global_zeta_properties.blocks ex (alg_hom_rename (module_map_teichmuller.graded_ideal_witt_constructions.special_index_seq n)) (extend_family_with_bool E) (valuation_lt_n hn) (measurability_of_extended_family pair_AD_satisfies)
  let d : filtered_measure_data ζ (σ ^ 2) (alg_hom_rename (module_map_teichmuller.graded_ideal_witt_constructions.special_index_seq n)) (extend_family_with_bool E) := ⟨ex, valuation_lt_n hn, measurability_of_extended_family pair_AD_satisfies, interleaved_element_construction⟩
  obtain ⟨D, m, ⟨h⟩⟩ := diagram_data_existence d ok h_k_g_snd hp2
  let S := pair_construction_module_map_teichmuller d ok h_k_g_snd h
  have relative_measure_of_cell_submodule : h_prime = S.X.relative_measure_of_cell_submodule S.P := congrArg₂ valued_lattice.rel (sM_eval d proportional_to_algebraic) (s_eval d proportional_to_algebraic auxiliary_type_unit_fin2_or_empty discriminant_eq_3)
  have pair := computable_pair_computable_function_closure_5_2 d ok h_k_g_snd h hn (s := ⟨A, ε, hA, εpos⟩) proportional_to_algebraic auxiliary_type_unit_fin2_or_empty discriminant_eq_3
  refine ⟨?_, fun q hq => ?_⟩
  · have of_target := (abs_le.1 S.x_eval_volume_approx_bound).1
    have small : 10 * b * P.ε ≤ 1 / 2 := by rw [h_par]; nlinarith
    have pos : 0 ≤ P.r * volume.real (simplex_x (module_map_teichmuller.graded_ideal_witt_constructions.tree_node_tree_pullback_submodule (module_map_teichmuller.graded_ideal_witt_constructions.special_index_seq n)) P.N) := boolean_component_weight.le.trans atom_2
    rw [relative_measure_of_cell_submodule]
    change -(10 * b * P.ε * (P.r * volume.real (simplex_x _ P.N))) ≤ S.X.relative_measure_of_cell_submodule S.P - P.r * volume.real (simplex_x _ P.N) at of_target
    nlinarith
  · have key := H S (h_par.le.trans (min_le_left _ _)) _ (fun a => (scale_params.S ⟨A, ε, hA, εpos⟩ n a).eval (step_construction ζ E σ))
      (zmod_to_submodule p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n P.N) (q.1.map (move_type.map y)) (q.2.map (move_type.map y))
      (map_preserves_eventually_predicate ((h_theta_param q hq).1.mono fun a ha => pair _ (map_preserves_nonzero y ha)))
      (map_preserves_eventually_predicate ((h_theta_param q hq).2.mono fun a ha => pair _ (map_preserves_nonzero y ha)))
    have h_scale_eq_p : scale_params.N ⟨A, ε, hA, εpos⟩ * σ = P.N := auxiliary_type_unit_fin2_or_empty.symm
    simp only [val, boolean_formula.eval_bind_free_lattice_evaluation]
    rw [h_scale_eq_p, relative_measure_of_cell_submodule]
    refine key.trans (mul_le_mul_of_nonneg_right ?_ S.x_positive_frobenius_weighted_sandwich.le)
    rw [node_count_map_invariant, node_count_map_invariant]
    change C * _ * P.ε ≤ η
    rw [h_par]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (nat_degree_le_k q hq) hC) εpos.le).trans ck_eps_le_eta

end entropy_decomposition_determinant.module_map_teichmuller
