import Proofs.schmidt_subspace_approximation

set_option autoImplicit false
noncomputable section
namespace approximation_growth_bounds.P
open matrix_quadratic_form_bounds Matrix Complex
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (upper_triangle_function finset_inr_univ sym restrict_upper transcendence_flatness_framework tau_shifted_sum positive_definite_endomorphism)
variable {g : ℕ}

abbrev congruent_mod_n (g : ℕ) := Fin g → ℂ
def maximal_ideal_lift_condition (F : congruent_mod_n g → ℂ) : Prop := ∃ C : ℝ, ∀ u : Fin g → ℝ, ‖F fun i => u i‖ ≤ C * Real.exp (C * ‖u‖)
def submatrix_2 (Λ : ℕ) (a b : Fin g → ℝ) (F : congruent_mod_n g → ℂ) (v : upper_triangle_function g) : ℂ :=
  ∑' n : Fin g → ℤ, let u : congruent_mod_n g := fun j => a j + Λ * n j
    F u * ex (u ⬝ᵥ sym v *ᵥ u / 2 + u ⬝ᵥ fun j => (b j : ℂ))
def tau_condition (M : ℕ) (c : separating_model_data g M) (F : congruent_mod_n g → ℂ) (v : upper_triangle_function g) : ℂ :=
  ex ((∑ j, ((c (.inr j) : ℕ) : ℂ) * (c (.inl j) : ℕ)) / (2 * M ^ 2)) *
    submatrix_2 1 (fun j => -((c (.inr j) : ℕ) : ℝ) / M) (fun j => ((c (.inl j) : ℕ) : ℝ) / M) F v
def section_retraction_structure (M : ℕ) (k : Fin g → ℤ) (c : fin_g_coproduct g → ℕ) (F : congruent_mod_n g → ℂ) (v : upper_triangle_function g) : ℂ :=
  submatrix_2 (M / 2) (fun j => k j - (c (.inr j) % 2 : ℕ) / M) (fun j => (c (.inl j) % 2 : ℕ) / M) F v
structure mu_axioms (μ : (congruent_mod_n g → ℂ) → upper_triangle_function g → ℂ) : Prop where
  add : ∀ F F', maximal_ideal_lift_condition F → maximal_ideal_lift_condition F' → ∀ v ∈ transcendence_flatness_framework g, μ (F + F') v = μ F v + μ F' v
  smul : ∀ (z : ℂ) F v, μ (z • F) v = z * μ F v
  analytic : ∀ F, maximal_ideal_lift_condition F → AnalyticOnNhd ℂ (μ F) (transcendence_flatness_framework g)
  frame_derivation_id : ∀ F, maximal_ideal_lift_condition F → ∀ v ∈ transcendence_flatness_framework g, ∀ Δ, fderiv ℂ (μ F) v Δ = Real.pi * I * μ (fun u => u ⬝ᵥ sym Δ *ᵥ u * F u) v
  gen : ∀ (w : congruent_mod_n g) (k : ℕ), ∀ v ∈ transcendence_flatness_framework g, ∀ x : ℂ, HasDerivAt (fun x => μ (fun u => (u ⬝ᵥ w) ^ k * exp (u ⬝ᵥ x • w)) v)
    (μ (fun u => (u ⬝ᵥ w) ^ (k + 1) * exp (u ⬝ᵥ x • w)) v) x
def exp_decay_factor (i : Option (Fin g)) : Fin g → ℤ := i.elim 0 fun i => Pi.single i 1
variable (M : ℕ)
def spec_condition_a (v : upper_triangle_function g) : ℂ := section_retraction_structure M 0 0 1 v
def shifted_basis_orthogonal (v : upper_triangle_function g) : triplet_structure g := of fun i j => section_retraction_structure M (exp_decay_factor (some i)) 0 (fun u => u j) v / section_retraction_structure M (exp_decay_factor (some i)) 0 1 v
def factorial_power_bound_inductive_growth_and_conjugacy_bounds (v : upper_triangle_function g) : triplet_structure g := of fun i j => section_retraction_structure M 0 0 (fun u => u i * u j) v / spec_condition_a M v
def h_lift_zmod (v : upper_triangle_function g) : triplet_structure g := (shifted_basis_orthogonal M v)⁻¹ᵀ * factorial_power_bound_inductive_growth_and_conjugacy_bounds M v * (shifted_basis_orthogonal M v)⁻¹
def theta_log_map (k : Fin g → ℤ) (v : upper_triangle_function g) : ℂ :=
  log (section_retraction_structure M k 0 1 v / ex ((fun j => (k j : ℂ)) ⬝ᵥ sym v *ᵥ (fun j => (k j : ℂ)) / 2)) / (2 * Real.pi * I)
def min_gap_nnreal (v : upper_triangle_function g) : upper_triangle_function g := fun p => theta_log_map M (exp_decay_factor (some p.1.1) + exp_decay_factor (some p.1.2)) v - theta_log_map M (exp_decay_factor (some p.1.1)) v -
  theta_log_map M (exp_decay_factor (some p.1.2)) v + theta_log_map M 0 v
def exists_renaming_subgroup (v : upper_triangle_function g) : matrix_over g ℂ := (fromBlocks 1 (sym v) 0 1 : matrix_over g ℂ) *
  (fromBlocks 1 0 ((2 * Real.pi * I : ℂ) • factorial_power_bound_inductive_growth_and_conjugacy_bounds M v) 1 : matrix_over g ℂ) *
  fromBlocks (shifted_basis_orthogonal M v)⁻¹ 0 0 (shifted_basis_orthogonal M v)ᵀ
def shifted_basis_vector (p : finset_inr_univ g) (v : upper_triangle_function g) : upper_triangle_function g := restrict_upper ((shifted_basis_orthogonal M v)⁻¹ * sym (Pi.single p 1) * (shifted_basis_orthogonal M v)⁻¹ᵀ)
def weighted_sum_construction_probabilistic_independence_bounds (v : upper_triangle_function g) : Matrix (finset_inr_univ g) (finset_inr_univ g) ℂ := of fun p k => (shifted_basis_vector M p v + fderiv ℂ (min_gap_nnreal M) v (shifted_basis_vector M p v)) k
def tau_scales_unit_v (v : upper_triangle_function g) (i : Fin g) (u : congruent_mod_n g) : ℂ := (u ᵥ* (shifted_basis_orthogonal M v)⁻¹) i
abbrev triangular_action_conditions (g M : ℕ) := separating_model_data g M ⊕ separating_model_data g M × Fin g ⊕ (Option (Fin g) × Option (Fin g)) × separating_model_data g M
def real_to_complex : triangular_action_conditions g M → upper_triangle_function g → ℂ
  | .inl c => fun v => tau_condition M c 1 v / spec_condition_a M v
  | .inr (.inl (c, i)) => fun v => tau_condition M c (tau_scales_unit_v M v i) v / spec_condition_a M v
  | .inr (.inr (k, c)) => fun v => spec_condition_a M v / section_retraction_structure M (exp_decay_factor k.1 + exp_decay_factor k.2) (fun i => c i) 1 v
def w_of_WEx_identity (v : upper_triangle_function g) (i j : Fin g) (u : congruent_mod_n g) : ℂ := tau_scales_unit_v M v i u * tau_scales_unit_v M v j u - h_lift_zmod M v i j
def W_cubed_zero (v : upper_triangle_function g) (i j k : Fin g) (u : congruent_mod_n g) : ℂ := tau_scales_unit_v M v i u * tau_scales_unit_v M v j u * tau_scales_unit_v M v k u -
  (h_lift_zmod M v i j * tau_scales_unit_v M v k u + h_lift_zmod M v i k * tau_scales_unit_v M v j u + h_lift_zmod M v j k * tau_scales_unit_v M v i u)
def W_Ex_zero_if_EE_eigen (v : upper_triangle_function g) (i j k l : Fin g) (u : congruent_mod_n g) : ℂ := w_of_WEx_identity M v i j u * w_of_WEx_identity M v k l u -
  (h_lift_zmod M v i k * w_of_WEx_identity M v j l u + h_lift_zmod M v i l * w_of_WEx_identity M v j k u + h_lift_zmod M v j k * w_of_WEx_identity M v i l u + h_lift_zmod M v j l * w_of_WEx_identity M v i k u) -
  (h_lift_zmod M v i k * h_lift_zmod M v j l + h_lift_zmod M v i l * h_lift_zmod M v j k)
def auxiliary_structure_hypotheses_transcendence_flatness_framework (g M : ℕ) : Prop := iterated_power_tower_bounded_height_finiteness 3 (g + 8) ≤ M ∧ 4 ∣ M

def analytic_framework_hypotheses : Prop := ∀ g, (∀ z : ℂ, maximal_ideal_lift_condition fun _ : congruent_mod_n g => z) ∧ (∀ w : congruent_mod_n g, maximal_ideal_lift_condition (fun u => u ⬝ᵥ w) ∧ maximal_ideal_lift_condition fun u => exp (u ⬝ᵥ w)) ∧
  (∀ F F' : congruent_mod_n g → ℂ, maximal_ideal_lift_condition F → maximal_ideal_lift_condition F' → maximal_ideal_lift_condition (F + F') ∧ maximal_ideal_lift_condition (F * F')) ∧ divisibility_structure g ⊆ transcendence_flatness_framework g ∧ IsOpen (divisibility_structure g) ∧ Convex ℝ (divisibility_structure g) ∧
  (∀ Λ (a b : Fin g → ℝ), 0 < Λ → mu_axioms (submatrix_2 Λ a b)) ∧ ∀ M (c : separating_model_data g M) (v : upper_triangle_function g), mu_axioms (tau_condition M c) ∧
    tau_condition M c 1 v = rational_theta_series M (sym v) c ∧ ∀ j, tau_condition M c (fun u => u j) v = tau_shifted_sum (sym v) (fun i => ((c i : ℕ) : ℂ) / M) j
def fourier_decomposition_existence : Prop := ∀ g M (k : Fin g → ℤ) (c : fin_g_coproduct g → ℕ), 0 < M → 2 ∣ M → ∃ z : separating_model_data g M → ℂ,
  (∀ d, z d ≠ 0 → ∀ i, (d i : ℕ) % 2 = c i % 2) ∧ ∀ F, maximal_ideal_lift_condition F → ∀ v ∈ transcendence_flatness_framework g, section_retraction_structure M k c F v = ∑ d, z d * tau_condition M d F v
def int_weight_to_lie (z u : congruent_mod_n g) : ℂ := exp (u ⬝ᵥ z)
def bilinear_decomposition_property : Prop := ∀ g M (c : Fin 4 → separating_model_data g M), 0 < M → 2 ∣ M → (∀ i, 2 ∣ ∑ r, (c r i : ℕ)) → ∃ z : (Fin 4 → separating_model_data g M) → ℂ,
  ∀ v ∈ transcendence_flatness_framework g, ∀ s t : congruent_mod_n g, tau_condition M (c 0) (int_weight_to_lie s) v * tau_condition M (c 1) (int_weight_to_lie t) v * tau_condition M (c 2) 1 v * tau_condition M (c 3) 1 v =
    ∑ d, z d * (tau_condition M (d 0) (int_weight_to_lie ((1 / 2 : ℂ) • (s + t))) v * tau_condition M (d 1) (int_weight_to_lie ((1 / 2 : ℂ) • (s + t))) v *
      (tau_condition M (d 2) (int_weight_to_lie ((1 / 2 : ℂ) • (s - t))) v * tau_condition M (d 3) (int_weight_to_lie ((1 / 2 : ℂ) • (s - t))) v))
def TM : Prop := ∀ g (w w' : upper_triangle_function g → ℝ) (f f' : upper_triangle_function g → ℂ), (∀ z : ℂ, bounded_degree_condition_witness_weighted_valuation (fun _ : upper_triangle_function g => ‖z‖) fun _ => z) ∧
  (∀ i j, bounded_degree_condition_witness_weighted_valuation (fun v : upper_triangle_function g => 3 * q_nonneg g ^ 2 * tail_2 v j j ^ 2) fun v => sym v i j) ∧ (bounded_degree_condition_witness_weighted_valuation w f → ((∀ v ∈ divisibility_structure g, w v ≤ w' v) → bounded_degree_condition_witness_weighted_valuation w' f) ∧
    (Set.EqOn f f' (divisibility_structure g) → bounded_degree_condition_witness_weighted_valuation w f') ∧ (bounded_degree_condition_witness_weighted_valuation w' f' → bounded_degree_condition_witness_weighted_valuation (w + w') (f + f') ∧ bounded_degree_condition_witness_weighted_valuation (2 * (w * w')) (f * f')) ∧
    ((∀ v ∈ divisibility_structure g, w v ≤ 1 / 2) → bounded_degree_condition_witness_weighted_valuation 2 (fun v => (1 + f v)⁻¹) ∧ bounded_degree_condition_witness_weighted_valuation (2 * w) fun v => log (1 + f v))) ∧
  ∀ D : upper_triangle_function g → triplet_structure g, (∀ i j, bounded_degree_condition_witness_weighted_valuation (fun _ => 1 / (q_nonneg g : ℝ)) fun v => D v i j) →
    (∀ v ∈ divisibility_structure g, (1 + D v).det ≠ 0) ∧ ∀ i j, bounded_degree_condition_witness_weighted_valuation 2 fun v => (1 + D v)⁻¹ i j
def p_henselian_ring_conditions : Prop := ∀ g Λ (a b : Fin g → ℝ) (l : List (Fin g)), iterated_power_tower_bounded_height_finiteness 2 (g + 8) ≤ Λ → (∀ j, |a j| ≤ 3) → l.length ≤ 2 →
  bounded_degree_condition_witness_weighted_valuation (fun v => (l.map fun j => (tail_2 v j j ^ 2)⁻¹).prod / Λ) fun v => submatrix_2 Λ a b (fun u => (l.map fun j => u j - a j).prod) v /
    ex ((fun j => (a j : ℂ)) ⬝ᵥ sym v *ᵥ (fun j => (a j : ℂ)) / 2 + ∑ j, (a j : ℂ) * b j) - if l = [] then 1 else 0
def p_henselian_separation_property : Prop := ∀ g M, auxiliary_structure_hypotheses_transcendence_flatness_framework g M → (∀ p, bounded_degree_condition_witness_weighted_valuation (fun _ => 1 / (q_nonneg g : ℝ) ^ 4) fun v : upper_triangle_function g => min_gap_nnreal M v p) ∧
  (∀ i j, bounded_degree_condition_witness_weighted_valuation (fun _ => 4) fun v : upper_triangle_function g => (exists_renaming_subgroup M v * (fromBlocks 1 (-sym (v + min_gap_nnreal M v)) 0 1 : matrix_over g ℂ)) i j) ∧ ∀ v ∈ divisibility_structure g,
    (∀ i j c, section_retraction_structure M (exp_decay_factor i + exp_decay_factor j) c 1 v ≠ 0) ∧ (shifted_basis_orthogonal M v).det ≠ 0 ∧ (weighted_sum_construction_probabilistic_independence_bounds M v).det ≠ 0 ∧
    (∀ p, ex (v p + min_gap_nnreal M v p) = section_retraction_structure M (exp_decay_factor (some p.1.1) + exp_decay_factor (some p.1.2)) 0 1 v * spec_condition_a M v /
      (section_retraction_structure M (exp_decay_factor (some p.1.1)) 0 1 v * section_retraction_structure M (exp_decay_factor (some p.1.2)) 0 1 v))
def implies_nondegeneracy : Prop := analytic_framework_hypotheses → TM → p_henselian_ring_conditions → p_henselian_separation_property
def equivalence_invariance_statement : Prop := ∀ g M, auxiliary_structure_hypotheses_transcendence_flatness_framework g M → ∀ (c : separating_model_data g M) i j k l, transcendental_witness (real_to_complex M) 90 (fun v => tau_condition M c (w_of_WEx_identity M v i j) v / spec_condition_a M v) ∧
  transcendental_witness (real_to_complex M) 90 (fun v => tau_condition M c (W_cubed_zero M v i j k) v / spec_condition_a M v) ∧ transcendental_witness (real_to_complex M) 90 fun v => tau_condition M c (W_Ex_zero_if_EE_eigen M v i j k l) v / spec_condition_a M v
def implies_boundedness_of_ratios_theta_series_analytic_framework_2 : Prop := analytic_framework_hypotheses → fourier_decomposition_existence → bilinear_decomposition_property → p_henselian_separation_property → equivalence_invariance_statement
def ring_homomorphism_transfer : Prop := ∀ g M, auxiliary_structure_hypotheses_transcendence_flatness_framework g M → (∀ a, AnalyticOnNhd ℂ (real_to_complex M a) (divisibility_structure g)) ∧ ∀ p : finset_inr_univ g,
  (∀ a, transcendental_witness (real_to_complex M) 200 fun v => fderiv ℂ (real_to_complex M a) v (shifted_basis_vector M p v)) ∧ (∀ k, transcendental_witness (real_to_complex M) 200 fun v => weighted_sum_construction_probabilistic_independence_bounds M v p k) ∧
  ∃ Ω : upper_triangle_function g → matrix_over g ℂ, (∀ i j, transcendental_witness (real_to_complex M) 200 fun v => Ω v i j) ∧
    ∀ v ∈ divisibility_structure g, ∀ i j, fderiv ℂ (fun u => exists_renaming_subgroup M u i j) v (shifted_basis_vector M p v) = (exists_renaming_subgroup M v * Ω v) i j
def implies_analyticity_conditions : Prop := analytic_framework_hypotheses → fourier_decomposition_existence → p_henselian_separation_property → equivalence_invariance_statement → ring_homomorphism_transfer
def existence_of_algebraic_dependence_polynomial : Prop := ∀ g M b, good_function_structure_probabilistic_independence_bounds g M b → ∀ f f' : upper_triangle_function g → ℂ, transcendental_witness (real_to_complex M) b f → transcendental_witness (real_to_complex M) b f' → (∀ v ∈ divisibility_structure g, f' v ≠ 0) →
  ∃ P : MvPolynomial (Option (finset_inr_univ g)) ℂ, P ≠ 0 ∧ P.totalDegree ≤ E 1 b ∧
    ∀ v ∈ divisibility_structure g, MvPolynomial.eval (fun o => o.elim (f v / f' v) fun p => ex (v p + min_gap_nnreal M v p)) P = 0
def implies_polynomial_dependence : Prop := analytic_framework_hypotheses → fourier_decomposition_existence → p_henselian_separation_property → existence_of_algebraic_dependence_polynomial
def implies_final_result : Prop := analytic_framework_hypotheses → p_henselian_separation_property → ring_homomorphism_transfer → existence_of_algebraic_dependence_polynomial → main_implication_approximation_growth_bounds

end approximation_growth_bounds.P
