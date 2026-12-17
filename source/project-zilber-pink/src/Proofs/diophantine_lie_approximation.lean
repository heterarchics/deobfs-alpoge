import Proofs.lie_module_prime_filter

set_option autoImplicit false
noncomputable section
namespace matrix_quadratic_form_bounds
open Matrix Complex MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

def galois_conjugation_condition (g M : ℕ) : Prop := ∀ (σ : ℂ ≃+* ℂ), ∀ τ ∈ symm_implies g, ∃ τ' u, is_Galois_equivariant_pair σ τ τ' u ∧
  ∃ k : ℤ, u (2 * M ^ 2) = fromBlocks (k • 1) 0 0 1 ∧ σ (ex (1 / (2 * M ^ 2))) = ex (k / (2 * M ^ 2))
def lie_algebra_analytic_bound (g M : ℕ) : Prop := ∀ (τ : ℂ → triplet_structure g) (c₀ : separating_model_data g M), is_good_embedding_p_adic_galois_framework τ →
  (∀ t ∈ Metric.ball (0 : ℂ) 1, rational_theta_series M (τ t) c₀ ≠ 0) → ∃ 𝔩 : Lie g, compatible_tau_lie 𝔩 (τ 0) ∧
    (∀ t ∈ Metric.ball (0 : ℂ) 1, τ t ∈ shifted_set 𝔩 (τ 0)) ∧
    ∀ a b, is_algebraically_dependent a (matrix_eq_entrywise τ) → is_algebraically_dependent b (fun t => growth_factor_growth_sequence_moments M c₀ (τ t)) → product_height 𝔩 (τ 0) + 1 ≤ a + b
def diophantine_approximation_property_matrix_quadratic_form_bounds_2 (g M : ℕ) (c : ℝ) : Prop := ∀ (V : Set (triplet_structure g)) (ε : ℝ), ring_like_structure_on_relation (unrestricted_homogeneous_eval_set M) V → 0 < ε →
  ∃ C : ℝ, ∀ (T : ℝ) (S : Finset (triplet_structure g)) (v : triplet_structure g → indexed_function g ℤ), 1 ≤ T →
    (∀ p ∈ S, p ∈ V ∧ hermite_reduction_conditions c p ∧ good_matrix_predicate ((v p).map (Int.cast : ℤ → ℂ)) p ∧ ∀ a b, |(v p a b : ℝ)| ≤ T) →
    C * T ^ ε < S.card → ∃ p ∈ S, ∃ p' ∈ S, ∃ (τ : ℂ → triplet_structure g) (w : ℂ → indexed_function g ℂ),
      is_good_embedding_p_adic_galois_framework τ ∧ smooth_decay_condition (matrix_eq_entrywise w) ∧ τ 0 = p ∧ w 0 = (v p').map (Int.cast : ℤ → ℂ) ∧ is_algebraically_dependent 1 (matrix_eq_entrywise w) ∧
        ∀ t ∈ Metric.ball (0 : ℂ) 1, τ t ∈ V ∧ good_matrix_predicate (w t) (τ t)
def uniform_diophantine_property : Prop := ∀ g (c : ℝ), 0 < c → chain_threshold_structure fun M => diophantine_approximation_property_matrix_quadratic_form_bounds_2 g M c
theorem diophantine_from_hypothesis (h : counting_bound_abc_analytic_foundation) : uniform_diophantine_property := fun g c hc =>
  let ⟨M₀, h₀, h₁⟩ := h g
  ⟨M₀, h₀, fun M a b V ε hV hε => h₁ M a b V c ε hV hc hε⟩
def neighborhood_set_construction (M : ℕ) (p : triplet_structure g) : Set (triplet_structure g) := jet_universe_contains_special_set (lift_matrix_invariance g M) (h_omega_set (minimal_sub_object p))
def def_is_adelic_cover (M : ℕ) (S : Set (triplet_structure g)) (N : ℕ) : Prop :=
  ∃ (𝔥 : Lie g) (τ : triplet_structure g), good_sequence_properties 𝔥 τ ∧ valuation_divisibility_property_bounded_integer_matrix_constructions (𝔥 : Set (matrix_over g ℚ)) N ∧ S = jet_universe_contains_special_set (lift_matrix_invariance g M) (h_omega_set 𝔥)
def epsilon_M (M : ℕ) : ℂ := ex (1 / (2 * M ^ 2))
def filter_mul_step (τ : triplet_structure g) : matrix_over g ℂ := (-I) • toC (cast_to_complex τ)
def Over (Γ : Subgroup (multiplicative_submultiplicative g)) (M : ℕ) : Prop := ∀ γ : multiplicative_submultiplicative g, approx_mod_integer M γ.1 1 → γ ∈ Γ

def spec_condition_a : Prop := ∀ g M, 0 < M → galois_conjugation_condition g M →
  (∀ σ : ℂ ≃+* ℂ, σ (epsilon_M M) = epsilon_M M → ∀ p ∈ symm_implies g, ∃ p' u, is_Galois_equivariant_pair σ p p' u ∧ F.filtered_module_data (symm_implies g) (rational_theta_series M) σ p p') ∧
  ∀ p : triplet_structure g, matrix_entrywise_bounded_analytic p → ∀ c₀ c, growth_factor_growth_sequence_moments M c₀ p c ∈ F.algebraic_closure_Q_in_C
def spec_condition_b : Prop := ∀ g M 𝒯, filtration_pair g M 𝒯 →
  (∀ S, schneider_transcendence_height (lift_matrix_invariance g M) S ↔ ∃ (𝔥 : Lie g) (τ : triplet_structure g), good_sequence_properties 𝔥 τ ∧ S = jet_universe_contains_special_set (lift_matrix_invariance g M) (shifted_set 𝔥 τ)) ∧
  (∀ S, schneider_transcendence_height (lift_matrix_invariance g M) S → ∀ γ : multiplicative_submultiplicative g, schneider_transcendence_height (lift_matrix_invariance g M) (multiplicative_action_instance γ.1 '' S)) ∧
  ∀ p ∈ symm_implies g, IsLeast {S | schneider_transcendence_height (lift_matrix_invariance g M) S ∧ p ∈ S} (neighborhood_set_construction M p) ∧ dim (unrestricted_homogeneous_eval_set M) (neighborhood_set_construction M p) = sd p ∧
    ∀ N, def_is_adelic_cover M (neighborhood_set_construction M p) N ↔ ∃ 𝔥 : Lie g, good_sequence_properties 𝔥 p ∧ product_height 𝔥 p = sd p ∧ valuation_divisibility_property_bounded_integer_matrix_constructions (𝔥 : Set (matrix_over g ℚ)) N
def hypotheses_structure_linearization_hypotheses : Prop := ∀ g M 𝒯, filtration_pair g M 𝒯 → galois_conjugation_condition g M →
  F.Spec (symm_implies g) (rational_theta_series M) (schneider_transcendence_height (lift_matrix_invariance g M)) (neighborhood_set_construction M) (def_is_adelic_cover M) (epsilon_M M)
def transfer_data_property : Prop := ∀ (E Ω : Type) [Field E] [Field Ω] [Algebra E Ω] [CharZero E] (n : ℕ) (s : Fin n → Ω)
  (P : Fin n → MvPolynomial (Fin n) E), (∀ i, aeval s (P i) = 0) →
    (Matrix.of fun i j => aeval s (pderiv j (P i))).det ≠ 0 → ∀ i, IsAlgebraic E (s i)
def transcendence_degree_bound_matrix_quadratic_form_bounds : Prop := ∀ (κ κ' : Type) [Fintype κ] (r : ℕ) (s : ℂ → κ → ℂ) (f : ℂ → κ' → ℂ), smooth_decay_condition s → smooth_decay_condition f → is_algebraically_dependent r s →
  (∀ n, (κ' ≃ Fin n) → is_algebraically_dependent (r + n) fun t => Sum.elim (s t) (f t)) ∧
  ((∀ j, ∃ P : Polynomial (MvPolynomial κ ℂ), (∃ t ∈ Metric.ball (0 : ℂ) 1, P.map (eval (s t)) ≠ 0) ∧
    ∀ t ∈ Metric.ball (0 : ℂ) 1, (P.map (eval (s t))).eval (f t j) = 0) → is_algebraically_dependent r f)
def transcendence_degree_submodule_bound : Prop := ∀ (κ ι : Type) [Fintype κ] (m r : ℕ) (w : ℂ → κ → ℂ) (s : ℂ → Fin m → ℂ)
  (E : ι → MvPolynomial (κ ⊕ Fin m) ℂ) (U : Submodule ℂ (Fin m → ℂ)), smooth_decay_condition w → smooth_decay_condition s → is_algebraically_dependent r w →
  (∀ i, ∀ t ∈ Metric.ball (0 : ℂ) 1, eval (Sum.elim (w t) (s t)) (E i) = 0) →
  (∀ y, (∀ i, deriv (fun e : ℂ => eval (Sum.elim (w 0) (s 0 + e • y)) (E i)) 0 = 0) → y ∈ U) →
    is_algebraically_dependent (r + Module.finrank ℂ U) s
def real_part_adjoint_identity : Prop := ∀ g, ∀ τ₀ ∈ symm_implies g, (∀ s, evaluated_family_in_kernel τ₀ s * filter_mul_step τ₀ = evaluated_family_in_kernel τ₀ s ∧ filter_mul_step τ₀ * evaluated_family_in_kernel τ₀ s = -evaluated_family_in_kernel τ₀ s) ∧
  (∀ s ∈ p_adic_norm_bound τ₀, ∀ w, good_matrix_predicate w (inverse_cayley_shift τ₀ s) →
    tau_matrix τ₀ * (1 - evaluated_family_in_kernel τ₀ s) * primrec_fst_of_tuple w (filter_mul_step τ₀ + (2 : ℂ) • evaluated_family_in_kernel τ₀ s) * (1 + evaluated_family_in_kernel τ₀ s) * extract_row_from_torus τ₀ = 0) ∧
  ∀ (𝔥 : Lie g) N v, good_sequence_properties 𝔥 τ₀ → projection_structure_step_filtration_projection 𝔥 N v → primrec_fst_of_tuple (v.map (Int.cast : ℤ → ℂ)) (filter_mul_step τ₀) = (N : ℂ) • filter_mul_step τ₀ ∧
    ∀ s : triplet_structure g, s.IsSymm →
      tau_matrix τ₀ * (primrec_fst_of_tuple (v.map (Int.cast : ℤ → ℂ)) (evaluated_family_in_kernel τ₀ s) - (N : ℂ) • evaluated_family_in_kernel τ₀ s) * extract_row_from_torus τ₀ = 0 → s ∈ slice 𝔥 τ₀
def analytic_diophantine_approximation : Prop := ∀ g (𝔥 𝔩 : Lie g) N (v : indexed_function g ℤ) (τ : ℂ → triplet_structure g) (w : ℂ → indexed_function g ℂ), smooth_decay_condition (matrix_eq_entrywise τ) → smooth_decay_condition (matrix_eq_entrywise w) →
  is_algebraically_dependent 1 (matrix_eq_entrywise w) → w 0 = v.map (Int.cast : ℤ → ℂ) → projection_structure_step_filtration_projection 𝔥 N v → good_sequence_properties 𝔥 (τ 0) → compatible_tau_lie 𝔩 (τ 0) →
  (∀ t ∈ Metric.ball (0 : ℂ) 1, τ t ∈ shifted_set 𝔩 (τ 0) ∧ good_matrix_predicate (w t) (τ t)) →
    is_algebraically_dependent (1 + Module.finrank ℂ ↥(slice 𝔩 (τ 0) ⊓ slice 𝔥 (τ 0))) (matrix_eq_entrywise τ)
def iterated_tower_bounds : Prop := ∀ g M 𝒯, filtration_pair g M 𝒯 → lie_algebra_analytic_bound g M → ∀ (V : Set (triplet_structure g)) (𝔥 : Lie g) N (v : indexed_function g ℤ) (τ : ℂ → triplet_structure g)
  (w : ℂ → indexed_function g ℂ), ring_like_structure_on_relation (unrestricted_homogeneous_eval_set M) V → is_good_embedding_p_adic_galois_framework τ → smooth_decay_condition (matrix_eq_entrywise w) → is_algebraically_dependent 1 (matrix_eq_entrywise w) →
  w 0 = v.map (Int.cast : ℤ → ℂ) → projection_structure_step_filtration_projection 𝔥 N v → good_sequence_properties 𝔥 (τ 0) → product_height 𝔥 (τ 0) = sd (τ 0) →
  (∀ t ∈ Metric.ball (0 : ℂ) 1, τ t ∈ V ∧ good_matrix_predicate (w t) (τ t)) → F.level_relation (symm_implies g) (rational_theta_series M) (neighborhood_set_construction M) V (τ 0)
def irreducible_triple_structure : Prop := ∀ g M 𝒯, filtration_pair g M 𝒯 → ∀ (γ : multiplicative_submultiplicative g) (V : Set (triplet_structure g)) p, V ⊆ symm_implies g → p ∈ symm_implies g →
  F.level_relation (symm_implies g) (rational_theta_series M) (neighborhood_set_construction M) (multiplicative_action_instance γ.1 '' V) (multiplicative_action_instance γ.1 p) → F.level_relation (symm_implies g) (rational_theta_series M) (neighborhood_set_construction M) V p
def diophantine_approximation_and_covering : Prop := ∀ g M 𝒯 (c : ℝ), filtration_pair g M 𝒯 → lie_algebra_analytic_bound g M → 0 < c →
  (∀ τ ∈ symm_implies g, ∃ γ : multiplicative_submultiplicative g, hermite_reduction_conditions c (multiplicative_action_instance γ.1 τ)) → diophantine_approximation_property_matrix_quadratic_form_bounds_2 g M c →
  F.orbit_height_growth (symm_implies g) (rational_theta_series M) (neighborhood_set_construction M) (def_is_adelic_cover M)

def quadratic_form_norm_bound_matrix_quadratic_form_bounds : Prop := ∀ g (y : fin_g_coproduct g → ℚ) (c : ℝ), 0 < c → ∃ C : ℝ, ∀ τ ∈ symm_implies g,
  (τ.map im - c • (1 : Matrix (Fin g) (Fin g) ℝ)).PosSemidef → ‖coefficient_true_branch τ y‖ ≤ C
def power_existence_for_subgroups : Prop := ∀ g M 𝒯, filtration_pair g M 𝒯 → ∃ e : ℕ, 0 < e ∧
  (∀ (Γ : Subgroup (multiplicative_submultiplicative g)) k f, Over Γ M → modular_form_structure Γ k f → bounded_homogeneous_function_structure M (2 * e * k) fun τ => f τ ^ e) ∧
  ∀ k (P : MvPolynomial (separating_model_data g M) ℂ), P.IsHomogeneous k →
    modular_form_structure (lift_matrix_invariance g M) (e * k) fun τ => eval (rational_theta_series M τ) P ^ (2 * e)
def zero_locus_analyticity : Prop := ∀ g M 𝒯, filtration_pair g M 𝒯 → ∀ b (u : triplet_structure g → ℂ), bounded_homogeneous_function_structure M b u →
  ring_like_structure_on_relation (unrestricted_homogeneous_eval_set M) {τ ∈ symm_implies g | u τ = 0}
def finite_index_zero_locus_transfer : Prop := ∀ g (Γ Γ' : Subgroup (multiplicative_submultiplicative g)) k h, Γ'.FiniteIndex → modular_form_structure Γ' k h →
  ∃ f ∈ eval_family_on_support Γ, ∀ τ ∈ symm_implies g, f τ = 0 ↔ ∃ γ ∈ Γ, h (multiplicative_action_instance γ.1 τ) = 0
def analytic_class_characterization : Prop := ∀ g M 𝒯, filtration_pair g M 𝒯 → ∀ Γ : Subgroup (multiplicative_submultiplicative g), Over Γ M →
  ∀ W, ring_like_structure_on_relation (eval_family_on_support Γ) W ↔ ring_like_structure_on_relation (unrestricted_homogeneous_eval_set M) W ∧ jet_universe_contains_special_set Γ W = W
def main_conclusion_prop_matrix_quadratic_form_bounds : Prop := ∀ g M 𝒯, filtration_pair g M 𝒯 → ∀ Γ : Subgroup (multiplicative_submultiplicative g), Over Γ M →
  F.least_witness_exists (symm_implies g) (unrestricted_homogeneous_eval_set M) (schneider_transcendence_height (lift_matrix_invariance g M)) → finite_witness_set (unrestricted_homogeneous_eval_set M) (lift_matrix_invariance g M) →
    structural_properties (eval_family_on_support Γ) Γ ∧ finite_witness_set (eval_family_on_support Γ) Γ ∧ finite_cover_exists_irreducible_component_dimension_3 (eval_family_on_support Γ) Γ

theorem chain_threshold_structure.tower_le_prod {P Q : ℕ → Prop} (h : chain_threshold_structure P) (h' : chain_threshold_structure Q) : chain_threshold_structure fun M => P M ∧ Q M :=
  let ⟨a, ha, h₁⟩ := h
  let ⟨b, hb, h₂⟩ := h'
  ⟨a * b, Nat.mul_pos ha hb, fun M hM hd =>
    ⟨h₁ M hM ((Dvd.intro b rfl).trans hd), h₂ M hM ((Dvd.intro_left a rfl).trans hd)⟩⟩

theorem main_theorem_27 (hR : self_referential_property) (hL : self_referential_minimal_divisor_alt) (hG : self_referential_minimal_divisor) (hA : good_uniformization_hypotheses) (hC : uniform_diophantine_property) (hX : trivial_spectrum) (mod : m_property) (field_extension_property_bounded_lattice_approximation : spec_condition_b)
    (existence_of_torsion_free_subalgebra : hypotheses_structure_linearization_hypotheses) (opaque_implication_3 : diophantine_approximation_and_covering) (two_pow_le_ack_three : F.gaussian_sum_period_domain) (main_result_lifting_and_denominator_clearing : F.axiom_main_conclusion) (quad_form_bounds : main_conclusion_prop_matrix_quadratic_form_bounds) : main_subgroup_property := by
  intro g Γ ⟨N, hN, hΓ⟩
  obtain ⟨c, hc, h_main_bound_2⟩ := hR g
  obtain ⟨M₀, h₀, h⟩ := ((((hL g).tower_le_prod (hG g)).tower_le_prod (hA g)).tower_le_prod (hC g c hc)).tower_le_prod (hX g)
  obtain ⟨⟨⟨⟨⟨𝒯, l⟩, ga⟩, as⟩, co⟩, cast_to_complex⟩ := h (M₀ * N) (Nat.mul_pos h₀ hN) (Dvd.intro N rfl)
  have hs := existence_of_torsion_free_subalgebra g _ 𝒯 l ga
  have hm := mod g _ 𝒯 l
  refine quad_form_bounds g _ 𝒯 l Γ (fun γ hγ => hΓ γ fun i j => dvd_trans ?_ (hγ i j)) (two_pow_le_ack_three _ _ _ _ _ _ _ _ _ hm hs).1
    (main_result_lifting_and_denominator_clearing _ _ _ _ _ _ _ _ _ hm hs ?_ (opaque_implication_3 g _ 𝒯 c l as hc h_main_bound_2 co))
  · exact Int.natCast_dvd_natCast.2 (Dvd.intro_left M₀ rfl)
  · obtain ⟨c', k, hk⟩ := cast_to_complex
    refine ⟨c', k, fun d p hp hd => ?_⟩
    obtain ⟨𝔥, n, h1, h2, h3, h4⟩ := hk d p hp hd
    exact ⟨n, h4, (((field_extension_property_bounded_lattice_approximation g _ 𝒯 l).2.2 p hp).2.2 n).2 ⟨𝔥, h1, h2, h3⟩⟩

end matrix_quadratic_form_bounds
