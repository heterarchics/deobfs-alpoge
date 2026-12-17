import Proofs.multiplicative_complexity_bound
noncomputable section
namespace bounded_height_framework.algebraic_independence_bounding
namespace multiplicative_families_and_complexity
open MvPolynomial reduced_basis_valuation
open scoped Classical

def hom_of_family_map (Γ : reduction_problem_data) {W W' : Γ.P → Type} (f : ∀ π, W π → W' π) : Hom (Γ.top_index W) (Γ.top_index W') :=
  ⟨fun p => ⟨p.1, f p.1 p.2⟩, admissible_growth.of_size_dominated admissible_growth.id' fun _ => le_rfl, fun x => x, fun _ v => v, fun _ _ _ h => h⟩

theorem analytic_pullback_graph_labels_and_bundle_constructions {Γ : reduction_problem_data} {W W' : Γ.P → Type} {a : ∀ π, Γ.X π → W' π → ℂ} (h : is_section_with_fiber Γ W' a)
    (f : ∀ π, W π → W' π) : is_section_with_fiber Γ W fun π x w => a π x (f π w) := is_section_transcendence_main_implications.pull h (hom_of_family_map Γ f)

def map_sum_to_total (orbit_separation : conjecture_bundle_reduced_basis_valuation) {K : Type} [Field K] [Algebra ℂ K] [alg_closed_char_zero_with_transcendental_ext ℂ K] (f : K)
    (h : ∀ c : ℂ, f ≠ algebraMap ℂ K c) : Frame ℂ K :=
  ⟨f, (orbit_separation.exists_derivation_unit ℂ K f h).choose, (orbit_separation.exists_derivation_unit ℂ K f h).choose_spec⟩

theorem frame_element_not_algebraic {K : Type} [Field K] [Algebra ℂ K] (X : Frame ℂ K) : ∀ c : ℂ, X.x ≠ algebraMap ℂ K c :=
  fun c h => by
    have := X.hD
    rw [h, Derivation.map_algebraMap] at this
    exact zero_ne_one this

section
variable (hD : forcing_relation_axioms) (hT : definable_complex_functions_axioms) (hK : defining_structure) (h_divides : height_axioms_hold_transcendence_main_implications)
variable {Γ : reduction_problem_data} {C : ∀ π, Γ.X π → two_generator_field_structure}
include hD hT hK h_divides

theorem finite_sum_of_frame_elements (hC : transcendental_extension_transcendental_valuation_approximation_2 Γ C) {J : Γ.P → Type} [∀ π, Fintype (J π)] (left_kernel_of_one_minus_eps : uniform_measure_bound J) {φ : ∀ π x, J π → (C π x).K}
    (hφ : bounded_and_interpolates_with_type Γ C J φ) {a : ∀ π, Γ.X π → J π → ℂ} (ha : is_section_with_fiber Γ J a) :
    bounded_and_interpolates Γ C fun π x => ∑ j, a π x j • φ π x j :=
  sum_of_multiplicative_family hD hT hK h_divides hC left_kernel_of_one_minus_eps (φ := fun π x j => a π x j • φ π x j)
    (bounded_and_interpolates_with_type.intro fun _ ρ j => scalar_mul_cocycle_is_cocycle hT hK (hC.pull ρ) (is_section_with_fiber.forget_2 ha ρ j) (bounded_and_interpolates_with_type.forget_2 hφ ρ j))

theorem linear_independence_of_family (hC : transcendental_extension_transcendental_valuation_approximation_2 Γ C) {J : Γ.P → Type} (left_kernel_of_one_minus_eps : uniform_measure_bound J) {φ : ∀ π x, J π → (C π x).K}
    (hφ : bounded_and_interpolates_with_type Γ C J φ) : norm_decomposition Γ fun π x => LinearIndependent ℂ (φ π x) := by
  haveI : ∀ π, Fintype (J π) := fun π => have := left_kernel_of_one_minus_eps.1 π; Fintype.ofFinite _
  refine norm_decomposition.congr (hD.h_wide_submodule (W := J) (R := fun π x c => ∑ j, c j • φ π x j = 0 → ∀ j, c j = 0)
    fun Γ' ρ a ha => hD.imp (hK.eq (hC.pull ρ) (finite_sum_of_frame_elements hD hT hK h_divides (hC.pull ρ) (left_kernel_of_one_minus_eps.comp ρ.chain_from_atTop_convergence) (bounded_and_interpolates_with_type.pull hφ ρ) ha)
      (zero_is_cohomologous hT hK (hC.pull ρ))) (hD.h_defs_field (left_kernel_of_one_minus_eps.comp ρ.chain_from_atTop_convergence) fun _ ρ' j =>
        norm_decomposition.congr (hT.eq (is_section_with_fiber.forget_2 ha ρ' j) hT.zero) fun _ _ => Iff.rfl)) fun π x => Fintype.linearIndependent_iff

theorem psi_in_span_of_phi (hC : transcendental_extension_transcendental_valuation_approximation_2 Γ C) {J : Γ.P → Type} (left_kernel_of_one_minus_eps : uniform_measure_bound J) {φ : ∀ π x, J π → (C π x).K} {ψ : ∀ π x, (C π x).K}
    (hφ : bounded_and_interpolates_with_type Γ C J φ) (hψ : bounded_and_interpolates Γ C ψ) : norm_decomposition Γ fun π x => ψ π x ∈ Submodule.span ℂ (Set.range (φ π x)) := by
  haveI : ∀ π, Fintype (J π) := fun π => have := left_kernel_of_one_minus_eps.1 π; Fintype.ofFinite _
  refine norm_decomposition.congr (hD.h_congr_2 (W := J) (R := fun π x c => ∑ j, c j • φ π x j = ψ π x)
    fun Γ' ρ a ha => hK.eq (hC.pull ρ) (finite_sum_of_frame_elements hD hT hK h_divides (hC.pull ρ) (left_kernel_of_one_minus_eps.comp ρ.chain_from_atTop_convergence) (bounded_and_interpolates_with_type.pull hφ ρ) ha)
      (hψ.pull ρ)) fun π x => by rw [Submodule.mem_span_range_iff_exists_fun]

theorem shifted_coefficient_preserves_condition_multiplicative_families_and_complexity (Γ : reduction_problem_data) {D : Γ.P → ℕ} (cubic_expansion_param : admissible_growth D) {a : ∀ π, Γ.X π → ℕ × ℕ → ℂ}
    (ha : is_section_with_fiber Γ (fun _ => ℕ × ℕ) a) (i : Fin 2) : is_section_with_fiber Γ (fun _ => ℕ × ℕ) fun π x m =>
      if (if i = 0 then m.1 else m.2) < D π then ((if i = 0 then m.1 else m.2) + 1) *
        a π x (if i = 0 then (m.1 + 1, m.2) else (m.1, m.2 + 1)) else 0 := by
  have eta_T_extended : admissible_growth fun p : (Σ _ : Γ.P, ℕ × ℕ) => if (if i = 0 then p.2.1 else p.2.2) < D p.1 then
      (if i = 0 then p.2.1 else p.2.2) + 1 else 0 :=
    (cubic_expansion_param.comp (admissible_growth.approx_pi admissible_growth.id')).weight_dominate fun p => by split_ifs <;> omega
  refine is_section_transcendence_main_implications.congr (hT.ite (hD.pure (Γ := Γ.top_index fun _ => ℕ × ℕ) fun p => (if i = 0 then p.2.1 else p.2.2) < D p.1)
    (hT.mul (hT.nat eta_T_extended) (analytic_pullback_graph_labels_and_bundle_constructions ha fun _ m => if i = 0 then (m.1 + 1, m.2) else (m.1, m.2 + 1))) hT.zero)
    fun p x => ?_
  by_cases h : (if i = 0 then p.2.1 else p.2.2) < D p.1 <;> simp [h]

omit h_divides in
include h_divides in
theorem frame_derivative_preserves_condition (h_finite_dim : frame_properties_hold) (h_product_bound_6 : transcendence_degree_bound_transcendence_main_implications_2) (polynomial_evaluation_main_result : integral_degree_bound) (hC : transcendental_extension_transcendental_valuation_approximation_2 Γ C) {φ : ∀ π x, (C π x).K}
    {X : ∀ π x, Frame ℂ (C π x).K} (hX : bounded_and_interpolates Γ C fun π x => (X π x).x) (hφ : bounded_and_interpolates Γ C φ) :
    bounded_and_interpolates Γ C fun π x => (X π x).D (φ π x) := by
  obtain ⟨g, tg, hg⟩ := bounded_valuation_exists_multiplicative_families_and_complexity h_product_bound_6 hC
  obtain ⟨exists_derivative_operator, h_exists_deriv_op, h_u_distinct⟩ := hX.1
  obtain ⟨ev, h_eval_3, homogeneous_form_eval_diophantine_approximation_main_2⟩ := hφ.1
  refine hK.graph hC (e := fun π => 2 * ev π + 2 * g π + 2 * exists_derivative_operator π)
    ((((admissible_growth.const 2).mul h_eval_3).add ((admissible_growth.const 2).mul tg)).add ((admissible_growth.const 2).mul h_exists_deriv_op))
    (fun π x => ((h_finite_dim ℂ _).shift_deriv _ _).trans (by
      have := hg π x; have : element_degree_as_nat ℂ (X π x).x ≤ exists_derivative_operator π := h_u_distinct π x; have := homogeneous_form_eval_diophantine_approximation_main_2 π x; omega))
    fun Γ' ρ ψ hψ => ?_
  have cubic_expansion_param : admissible_growth fun π => exists_derivative_operator (ρ.par π) + ev (ρ.par π) + 1 := ((h_exists_deriv_op.add h_eval_3).add (admissible_growth.const 1)).comp ρ.chain_from_atTop_convergence
  refine norm_decomposition.congr (hD.h_wide_submodule (W := fun _ => ℕ × ℕ) (R := fun π x y =>
    aeval ![(X (ρ.par π) (ρ.pt x)).x, φ (ρ.par π) (ρ.pt x)] (q_cross_term (exists_derivative_operator (ρ.par π) + ev (ρ.par π) + 1) y) = 0 →
      aeval ![(X (ρ.par π) (ρ.pt x)).x, φ (ρ.par π) (ρ.pt x)] (q_cross_term (exists_derivative_operator (ρ.par π) + ev (ρ.par π) + 1) fun m =>
        if m.1 < exists_derivative_operator (ρ.par π) + ev (ρ.par π) + 1 then (m.1 + 1) * y (m.1 + 1, m.2) else 0) +
      aeval ![(X (ρ.par π) (ρ.pt x)).x, φ (ρ.par π) (ρ.pt x)] (q_cross_term (exists_derivative_operator (ρ.par π) + ev (ρ.par π) + 1) fun m =>
        if m.2 < exists_derivative_operator (ρ.par π) + ev (ρ.par π) + 1 then (m.2 + 1) * y (m.1, m.2 + 1) else 0) * ψ π x = 0)
    fun Γ'' ρ' a ha => ?_) fun π x => (polynomial_evaluation_main_result _ _ _ _ (by have : element_degree_as_nat ℂ (X (ρ.par π) (ρ.pt x)).x ≤ exists_derivative_operator (ρ.par π) := h_u_distinct _ _; omega)
      (by have := homogeneous_form_eval_diophantine_approximation_main_2 (ρ.par π) (ρ.pt x); omega)).2 _ _ rfl
  have implication_chain_2 := hC.pull (ρ'.trans ρ)
  have h_comp_convergence := cubic_expansion_param.comp ρ'.chain_from_atTop_convergence
  have P0 := aeval_of_multiplicative_pair hD hT hK h_divides implication_chain_2 h_comp_convergence (hX.pull (ρ'.trans ρ)) (hφ.pull (ρ'.trans ρ)) ha
  have valuation_subring_matrix_transfer := aeval_of_multiplicative_pair hD hT hK h_divides implication_chain_2 h_comp_convergence (hX.pull (ρ'.trans ρ)) (hφ.pull (ρ'.trans ρ)) (shifted_coefficient_preserves_condition_multiplicative_families_and_complexity hD hT hK h_divides Γ'' h_comp_convergence ha 0)
  have lie_adjoint_and_bilinear_forms := aeval_of_multiplicative_pair hD hT hK h_divides implication_chain_2 h_comp_convergence (hX.pull (ρ'.trans ρ)) (hφ.pull (ρ'.trans ρ)) (shifted_coefficient_preserves_condition_multiplicative_families_and_complexity hD hT hK h_divides Γ'' h_comp_convergence ha 1)
  exact norm_decomposition.congr (hD.imp (hK.eq implication_chain_2 P0 (zero_is_cohomologous hT hK implication_chain_2))
    (hK.eq implication_chain_2 (hK.add implication_chain_2 valuation_subring_matrix_transfer (hK.mul implication_chain_2 lie_adjoint_and_bilinear_forms (hψ.pull ρ'))) (zero_is_cohomologous hT hK implication_chain_2))) fun _ _ => by simp <;> exact Iff.rfl

omit hT h_divides in
theorem existence_from_frame_condition (orbit_separation : conjecture_bundle_reduced_basis_valuation) (h_finite_dim : frame_properties_hold) {R : ∀ π x, Frame ℂ (C π x).K → Prop} (e : Γ.P → ℕ)
    (hC : transcendental_extension_transcendental_valuation_approximation_2 Γ C) (cartan_element_bracket_action : admissible_growth e) (hb : ∀ π x X, R π x X → ∃ X', element_degree_as_nat ℂ X'.x ≤ e π ∧ R π x X')
    (hR : ∀ (Γ' : reduction_problem_data) (ρ : Hom Γ' Γ) (X : ∀ π x, Frame ℂ (ρ.pull_2 C π x).K), (bounded_and_interpolates Γ' (ρ.pull_2 C) fun π x => (X π x).x) →
      norm_decomposition Γ' fun π x => R (ρ.par π) (ρ.pt x) (X π x)) : norm_decomposition Γ fun π x => ∃ X, R π x X := by
  have ext : ∀ π x (X : Frame ℂ (C π x).K) h, map_sum_to_total orbit_separation X.x h = X := fun π x X _ => (h_finite_dim ℂ _).ext _ _ rfl
  refine norm_decomposition.congr (existence_transfer_principle hK (R := fun π x f => ∃ h : ∀ c : ℂ, f ≠ algebraMap ℂ _ c, R π x (map_sum_to_total orbit_separation f h)) e hC cartan_element_bracket_action
    (fun π x f ⟨h, hr⟩ => let ⟨X', h1, h2⟩ := hb π x _ hr; ⟨X'.x, h1, frame_element_not_algebraic X', by rw [ext]; exact h2⟩)
    fun Γ' ρ f hf => hD.given (R := fun π x => ∀ c : ℂ, f π x ≠ algebraMap ℂ _ c)
      (S := fun π x h => R (ρ.par π) (ρ.pt x) (map_sum_to_total orbit_separation (f π x) h))
      (hD.h_congr fun Γ'' ρ' a ha => hD.not (hK.eq (hC.pull (ρ'.trans ρ)) (hf.pull ρ') (hK.const (hC.pull (ρ'.trans ρ)) ha)))
      fun Γ'' ρ' h => hR Γ'' (ρ'.trans ρ) (fun π x => map_sum_to_total orbit_separation (f (ρ'.par π) (ρ'.pt x)) (h π x)) (hf.pull ρ'))
    fun π x => ⟨fun ⟨X, hX⟩ => ⟨X.x, frame_element_not_algebraic X, by rw [ext]; exact hX⟩, fun ⟨_, _, hr⟩ => ⟨_, hr⟩⟩

end
end multiplicative_families_and_complexity
end bounded_height_framework.algebraic_independence_bounding

