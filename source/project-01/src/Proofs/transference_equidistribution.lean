import Proofs.property_transference_main
import Proofs.equidistribution_teichmuller

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework_2.G
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions
open entropy_decomposition_determinant.module_map_teichmuller (galois_setting bounded_poly_property ultrafilter_limit_structure_reduction_valuation_roth relative_rank_complement)
open entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup (enriched_data full_setup_structure sieve_parameter_conditions cell_lifting_data lifted_basis_structure alg_hom_rename gen_set_at_j chi_extended main_approximation_theorem_unitary_approximation_setup exists_z_pair_eq_sig eventually_nonempty_extension_unitary_approximation_setup_2 nonempty_truncation_existence expression_node_count node_count_map_invariant
  node_count_at_least_one)

structure transference_struct : Prop where
  sM_eval : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {p : ℕ} [Fact p.Prime] [NeZero p]
    {W : probabilistic_independence_bounds.alg_closure_zmod_p_probabilistic_independence_bounds p} {n : ℕ} {ζ : measure_minkowski_constructions.greedy_basis_inductive W n} {κ : ℝ} {E : dimension_parameters dep → probabilistic_independence_bounds.product_finite_type → ZMod (p ^ n)}
    (d : enriched_data ζ κ (alg_hom_rename dep) E) {σ : ℝ} {s : ultrafilter_limit_structure_reduction_valuation_roth} {P : sieve_parameter_conditions}, Nonempty (partition_block dep) → P.A = s.A * σ →
      (ultrafilter_limit_structure_reduction_valuation_roth.M dep s (V := ι → ZMod (p ^ n))).eval (step_construction ζ E σ) = d.holds_commutation_under_algebra_map.M P
  s_eval : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {p : ℕ} [Fact p.Prime] [NeZero p]
    {W : probabilistic_independence_bounds.alg_closure_zmod_p_probabilistic_independence_bounds p} {n : ℕ} {ζ : measure_minkowski_constructions.greedy_basis_inductive W n} {κ : ℝ} {E : dimension_parameters dep → probabilistic_independence_bounds.product_finite_type → ZMod (p ^ n)}
    (d : enriched_data ζ κ (alg_hom_rename dep) E) {σ : ℝ} {s : ultrafilter_limit_structure_reduction_valuation_roth} {P : sieve_parameter_conditions}, Nonempty (partition_block dep) → P.A = s.A * σ → P.N = s.N * σ →
      P.Δ = s.ε * P.N →
      (ultrafilter_limit_structure_reduction_valuation_roth.computable_with_exp_bound dep s (V := ι → ZMod (p ^ n))).eval (step_construction ζ E σ) = d.holds_commutation_under_algebra_map.computable_with_exp_bound P
  sS_t_eval : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {p : ℕ} [Fact p.Prime] [NeZero p]
    {W : probabilistic_independence_bounds.alg_closure_zmod_p_probabilistic_independence_bounds p} {n : ℕ} {ζ : measure_minkowski_constructions.greedy_basis_inductive W n} {κ : ℝ} {E : dimension_parameters dep → probabilistic_independence_bounds.product_finite_type → ZMod (p ^ n)}
    (d : enriched_data ζ κ (alg_hom_rename dep) E) {σ : ℝ} {s : ultrafilter_limit_structure_reduction_valuation_roth} {P : sieve_parameter_conditions}, Nonempty (partition_block dep) → P.A = s.A * σ → P.N = s.N * σ →
      P.Δ = s.ε * P.N →
    ∀ (z : ι → ZMod (p ^ n)) (T : Finset ι) (θ : ℝ),
      (ultrafilter_limit_structure_reduction_valuation_roth.S dep s (.t z T θ)).eval (step_construction ζ E σ) =
        d.holds_commutation_under_algebra_map.M P ⊓ d.holds_commutation_under_algebra_map.Y (fun β => ((z β.1.1).val : ℤ)) (chi_extended (gen_set_at_j dep T)) 0
          ((gen_set_at_j dep T).card * P.A - θ * P.N) ⊔ d.holds_commutation_under_algebra_map.computable_with_exp_bound P
  sS_c_eval : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {p : ℕ} [Fact p.Prime] [NeZero p]
    {W : probabilistic_independence_bounds.alg_closure_zmod_p_probabilistic_independence_bounds p} {n : ℕ} {ζ : measure_minkowski_constructions.greedy_basis_inductive W n} {κ : ℝ} {E : dimension_parameters dep → probabilistic_independence_bounds.product_finite_type → ZMod (p ^ n)}
    (d : enriched_data ζ κ (alg_hom_rename dep) E) {σ : ℝ} {s : ultrafilter_limit_structure_reduction_valuation_roth} {P : sieve_parameter_conditions}, Nonempty (partition_block dep) → P.A = s.A * σ → P.N = s.N * σ →
      P.Δ = s.ε * P.N →
    ∀ (ω : ι → ℝ≥0) (γ : ℝ),
      (ultrafilter_limit_structure_reduction_valuation_roth.S dep s (V := ι → ZMod (p ^ n)) (.c ω γ)).eval (step_construction ζ E σ) =
        d.holds_commutation_under_algebra_map.M P ⊓ d.holds_commutation_under_algebra_map.Y 0 0 (fun β => ω β.1.1) (γ * P.N) ⊔ d.holds_commutation_under_algebra_map.computable_with_exp_bound P
  zmod_reduction_cell_eval_decomposition_2 : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {p : ℕ} [Fact p.Prime] {n : ℕ},
    (∀ l, dep l ≤ n) → ∀ (y : ι → ℤ) (w : ι → ℝ) (θ : ℝ),
      module_map_teichmuller.graded_ideal_witt_constructions.comap_submodule_graded_ideal_witt_constructions dep (probabilistic_independence_bounds.alg_closure p) (module_map_teichmuller.graded_ideal_witt_constructions.int_to_witt_vector p (probabilistic_independence_bounds.alg_closure p) y) w θ =
        module_map_teichmuller.graded_ideal_witt_constructions.comap_submodule_graded_ideal_witt_constructions dep (probabilistic_independence_bounds.alg_closure p)
          (module_map_teichmuller.graded_ideal_witt_constructions.int_to_witt_vector p (probabilistic_independence_bounds.alg_closure p) fun l => (((y l : ZMod (p ^ n))).val : ℤ)) w θ

private theorem cubic_growth_dominance {ρ a : ℝ} : ∃ σ₁ : ℝ, ∀ σ, σ₁ ≤ σ → ρ * σ + a * σ + 3 ≤ σ ^ 3 ∧ 2 < σ ^ 3 := by
  refine ⟨max 2 (|ρ + a| + 2), fun σ h => ?_⟩
  have h₂ : 2 ≤ σ := (le_max_left _ _).trans h
  have h₃ : ρ + a + 2 ≤ σ := by linarith [le_abs_self (ρ + a), (le_max_right _ _).trans h]
  have h₄ : σ ^ 2 ≤ σ ^ 3 := by nlinarith
  constructor <;> nlinarith

section Prime
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
  {p : ℕ} [Fact p.Prime] [NeZero p] {W : probabilistic_independence_bounds.alg_closure_zmod_p_probabilistic_independence_bounds p} {n : ℕ} {ζ : measure_minkowski_constructions.greedy_basis_inductive W n} {κ : ℝ}
  {E : dimension_parameters dep → probabilistic_independence_bounds.product_finite_type → ZMod (p ^ n)} (d : enriched_data ζ κ (alg_hom_rename dep) E) {P : sieve_parameter_conditions}

private theorem diagram_data_existence (ok : P.density_condition_good_points_density (alg_hom_rename dep) κ) (h_k_g_snd : P.R + P.Δ + 3 ≤ p) (hp : p ≠ 2) :
    ∃ (D : ℕ) (m : cell_lifting_data d.holds_commutation_under_algebra_map P D), Nonempty (lifted_basis_structure p (dep := dep) m.a.T D P.N) := by
  obtain ⟨c, hc⟩ := d.existence_nonempty_structure_for_large_D hp
  obtain ⟨D, hD, hD'⟩ := (hc.and (eventually_nonempty_extension_unitary_approximation_setup_2 d.holds_commutation_under_algebra_map ok c)).exists
  obtain ⟨m⟩ := hD' hD
  have hΔ : 0 < P.Δ := (mul_pos_iff_of_pos_left ok.ε_pos).1 (lt_of_lt_of_le (by norm_num) ok.sigma_tendsto_at_top)
  have hN : 0 < P.N := (mul_pos_iff_of_pos_left ok.ε_pos).1 (ok.equiv_preserves_discriminant ▸ hΔ)
  exact ⟨D, m, nonempty_truncation_existence (dep := dep) m.a.rep (fun I β => m.step_indicator_diff_orthogonal_pair_lattice_steps h_k_g_snd I β) (by linarith [ok.h_five_n_le_r])⟩

variable (ok : P.density_condition_good_points_density (alg_hom_rename dep) κ) (h_k_g_snd : P.R + P.Δ + 3 ≤ p) {D : ℕ} {m : cell_lifting_data d.holds_commutation_under_algebra_map P D}
  (h : lifted_basis_structure p (dep := dep) m.a.T D P.N)
abbrev packaged_transference_data : full_setup_structure dep := ⟨p, W.M, κ, d.holds_commutation_under_algebra_map, P, ok, D, m, h_k_g_snd, h⟩

private theorem pair_evaluation_bound (hB : transference_struct) (not_indep_x : ∀ l, 0 < dep l ∧ dep l ≤ n) {s : ultrafilter_limit_structure_reduction_valuation_roth} {σ : ℝ}
    (hA : P.A = s.A * σ) (hN : P.N = s.N * σ) (hΔ : P.Δ = s.ε * P.N) {k : ℕ} {V : Type} (y : V → ι → ℤ)
    (a : move_type ι V) (ha : a.density_condition_good_points_density k) :
    (packaged_transference_data d ok h_k_g_snd h).Pair ((ultrafilter_limit_structure_reduction_valuation_roth.S dep s (map_3 (fun v l => ((y v l : ℤ) : ZMod (p ^ n))) a)).eval (step_construction ζ E σ))
      (bounded_height_framework_2.zmod_to_submodule p dep P.N y a) := by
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

theorem transference_result_equidistribution_lower_bound (hB : transference_struct) : G_property_transference_main_2 module_map_teichmuller.opaque_function_via_compatible_shift_sequences := by
  intro ι _ _ dep n k V 𝒲 η _hne not_indep_x h_theta_param hη
  have hne' : Nonempty (partition_block dep) := ⟨⟨(_hne.some, 0), (not_indep_x _hne.some).1⟩⟩
  obtain ⟨C, ε₀, hC, hε₀, H⟩ := main_approximation_theorem_unitary_approximation_setup dep
  set kw : ℝ := (𝒲.map fun q => ((expression_node_count q.1 : ℝ) + expression_node_count q.2)).sum with h_nk_plus_k_bound
  have hk₀ : ∀ x ∈ 𝒲.map fun q => ((expression_node_count q.1 : ℝ) + expression_node_count q.2), 0 ≤ x := by
    intro x hx
    obtain ⟨q, -, rfl⟩ := List.mem_map.1 hx
    positivity
  have nat_degree_le_k : ∀ q ∈ 𝒲, ((expression_node_count q.1 : ℝ) + expression_node_count q.2) ≤ kw := fun q hq =>
    List.single_le_sum hk₀ _ (List.mem_map_of_mem hq)
  have hk₁ : 0 ≤ kw := List.sum_nonneg hk₀
  set b : ℝ := (Fintype.card (module_map_teichmuller.graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) : ℝ) with hb
  have hb₀ : 0 ≤ b := Nat.cast_nonneg _
  set ε := min ε₀ (min (1 / (100 * (b + 1))) (η / (C * kw + 1))) with hε
  have εpos : 0 < ε := by positivity
  have h_extra_22 : 100 * (b + 1) * ε ≤ 1 := by
    have : ε ≤ 1 / (100 * (b + 1)) := (min_le_right _ _).trans (min_le_left _ _)
    rwa [le_div_iff₀ (by positivity), mul_comm] at this
  have ck_eps_le_eta : C * kw * ε ≤ η := by
    have : ε ≤ η / (C * kw + 1) := (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this
    nlinarith
  obtain ⟨A, ρ, v₀, σ₀, hA, ratio_le_sum_cross, par⟩ := exists_z_pair_eq_sig (alg_hom_rename dep) εpos h_extra_22
  obtain ⟨σ₁, h_growth_2⟩ := cubic_growth_dominance (ρ := ρ) (a := ε * (ε / A))
  refine ⟨⟨A, ε, hA, εpos⟩, v₀ / 2, max σ₀ σ₁, by positivity, ?_⟩
  intro p _ _ W ζ σ E y ex bool_generator hσ hp
  obtain ⟨P, diophantine_approximation_property_diophantine_inductive_bounds, auxiliary_type_unit_fin2_or_empty, gamma_matrix_symplectic_identities, h_par, ok, atom_2⟩ := par σ ((le_max_left _ _).trans hσ)
  obtain ⟨cut, two⟩ := h_growth_2 σ ((le_max_right _ _).trans hσ)
  have discriminant_eq_3 : P.Δ = ε * P.N := h_par ▸ ok.equiv_preserves_discriminant
  have h_k_g_snd : P.R + P.Δ + 3 ≤ p := by
    rw [gamma_matrix_symplectic_identities, discriminant_eq_3, auxiliary_type_unit_fin2_or_empty, ← mul_assoc ε]
    exact cut.trans hp
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact absurd (two.trans_le hp) (by norm_num)
  have ex' : module_map_teichmuller.compatible_shift_sequences ζ (σ ^ 2) := ex
  have lt : ∀ β : module_map_teichmuller.graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep, alg_hom_rename dep β < n := fun β => lt_of_lt_of_le β.2 (not_indep_x β.1.1).2
  obtain ⟨trace_ball⟩ := ex'.blocks (alg_hom_rename dep) E lt bool_generator
  let d : enriched_data ζ (σ ^ 2) (alg_hom_rename dep) E := ⟨ex', lt, bool_generator, trace_ball⟩
  obtain ⟨D, m, ⟨h⟩⟩ := diagram_data_existence d ok h_k_g_snd hp2
  let S := packaged_transference_data d ok h_k_g_snd h
  have integral_operator_analytic : rel_distance_mod_p_transference_main_2 ⟨A, ε, hA, εpos⟩ ζ E σ = S.X.integral_operator_analytic S.P :=
    congrArg₂ valued_lattice.rel (hB.sM_eval d hne' diophantine_approximation_property_diophantine_inductive_bounds) (hB.s_eval d hne' diophantine_approximation_property_diophantine_inductive_bounds auxiliary_type_unit_fin2_or_empty discriminant_eq_3)
  refine ⟨?_, fun q hq => ?_⟩
  · have of_target := (abs_le.1 S.x_eval_volume_approx_bound).1
    have small : 10 * b * P.ε ≤ 1 / 2 := by rw [h_par]; nlinarith
    have pos : 0 ≤ P.r * volume.real (module_map_teichmuller.unitary_approximation_setup.simplex_x (module_map_teichmuller.graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) P.N) := ratio_le_sum_cross.le.trans atom_2
    rw [integral_operator_analytic]
    change -(10 * b * P.ε * (P.r * volume.real (module_map_teichmuller.unitary_approximation_setup.simplex_x _ P.N))) ≤
      S.X.integral_operator_analytic S.P - P.r * volume.real (module_map_teichmuller.unitary_approximation_setup.simplex_x _ P.N) at of_target
    nlinarith
  · have pr := pair_evaluation_bound d ok h_k_g_snd h hB not_indep_x (s := ⟨A, ε, hA, εpos⟩) diophantine_approximation_property_diophantine_inductive_bounds auxiliary_type_unit_fin2_or_empty discriminant_eq_3 (k := k) y
    have key := H S (h_par.le.trans (min_le_left _ _)) (move_type ι V)
      (fun a => (ultrafilter_limit_structure_reduction_valuation_roth.S dep ⟨A, ε, hA, εpos⟩ (map_3 (fun v l => ((y v l : ℤ) : ZMod (p ^ n))) a)).eval (step_construction ζ E σ))
      (bounded_height_framework_2.zmod_to_submodule p dep P.N y) q.1 q.2
      ((h_theta_param q hq).1.mono fun a ha => pr a ha) ((h_theta_param q hq).2.mono fun a ha => pr a ha)
    have h_scale_eq_p : ultrafilter_limit_structure_reduction_valuation_roth.N ⟨A, ε, hA, εpos⟩ * σ = P.N := auxiliary_type_unit_fin2_or_empty.symm
    simp only [eval_mod_p, module_map_teichmuller.galois_setting.eval_bind_one_eq_ev_compose]
    rw [h_scale_eq_p, integral_operator_analytic]
    refine key.trans (mul_le_mul_of_nonneg_right ?_ S.x_positive_frobenius_weighted_sandwich.le)
    change C * _ * P.ε ≤ η
    rw [h_par]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (nat_degree_le_k q hq) hC) εpos.le).trans ck_eps_le_eta

end bounded_height_framework_2.G
