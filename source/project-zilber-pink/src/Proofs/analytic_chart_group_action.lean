import Proofs.transcendence_main_hypotheses
import Proofs.carlson_transfer_bounds

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.group_action_analytic_chart_data
open Matrix Complex almost_complex_lattice_automorphic.data_bundle_almost_complex_lattice_automorphic almost_complex_lattice_automorphic.H Filter Topology Metric
open MvPolynomial (eval)
open matrix_quadratic_form_bounds.number_theoretic_transfer (shift_le_out relation_path_of_length well_separated_set weight_ker_subgroup matrix_compatibility_under_map weight_exception_sum_bound size_bound_class int_to_complex_polynomial zero_t sub_module_closure_inductive fraction_ring_embedding cocycle_like_condition p_adic_valuation_bound_spectral_decomposition_core)
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (bounded_coefficient_condition_bounded_growth_radical)
open almost_complex_lattice_automorphic.group_action_analytic_solution (main_structure_unitary_approximation_setup full_point approximation_structure_probabilistic_independence_bounds good_set_conditions fiber_action_on_point extend_action multiplicative_submultiplicative upper_triangle_function)
variable {g : main_structure_unitary_approximation_setup} {D : data_bundle_almost_complex_lattice_automorphic}
structure bounded_by_iterated (g : main_structure_unitary_approximation_setup) where
  c : ℂ
  R : ℝ
  β : ℂ → upper_triangle_function g
def bounded_by_iterated.integral_at_top (a : bounded_by_iterated g) : Prop := 0 < a.R ∧ AnalyticOnNhd ℂ a.β (ball a.c a.R) ∧ Set.MapsTo a.β (ball a.c a.R) g.X
def bounded_by_iterated.map_submodule_by_linear (γ : multiplicative_submultiplicative g) (a : bounded_by_iterated g) : bounded_by_iterated g := ⟨a.c, a.R, extend_action γ ∘ a.β⟩
def weight_split_data (a b : bounded_by_iterated g) : Prop := a.integral_at_top ∧ b.integral_at_top ∧ ‖a.c - b.c‖ ≤ min a.R b.R / 10 ∧ |a.R - b.R| ≤ ‖a.c - b.c‖ ∧
  Set.EqOn a.β b.β (ball a.c a.R ∩ ball b.c b.R)
def main_analytic_bound_statement_group_action_analytic_chart_data : Prop := ∃ C : ℕ, ∀ (g : main_structure_unitary_approximation_setup) (d e : Type) [Fintype d] [Fintype e] (h Δ : MvPolynomial d ℂ) (S : Set (full_point g d e))
  (Γ : Subgroup (multiplicative_submultiplicative g)) (b o : d → ℂ) (ρ Y : ℝ), good_set_conditions h S Γ → IsPreconnected S → (∀ o, eval o Δ ≠ 0 → weight_exception_sum_bound h b o) → eval o Δ ≠ 0 →
  (weight_ker_subgroup h b o).Finite → (weight_ker_subgroup h b o).Nonempty → well_separated_set (weight_ker_subgroup h b o) ρ → 1 ≤ Y → ((weight_ker_subgroup h b o).ncard : ℝ) ≤ Y → Real.exp (-Y) ≤ ρ →
  finite_covering_number Y S Γ → (∃ q, (b, q) ∈ S) → ∃ (a : bounded_by_iterated g) (k : ℕ), a.integral_at_top ∧ a.c = 0 ∧ ρ ≤ a.R ∧ (k : ℝ) ≤ C * Y ^ 3 ∧
    (∀ t ∈ ball (0 : ℂ) a.R, ∃ ξ, (b + t • o, (a.β t, ξ)) ∈ S) ∧ Submonoid.closure {γ : Γ | relation_path_of_length weight_split_data k a (a.map_submodule_by_linear γ.1)} = ⊤ ∧
    ∀ q, (b, q) ∈ S → ∃ γ ∈ Γ, ∃ a', relation_path_of_length weight_split_data k a a' ∧ a'.β a'.c = extend_action γ q.1
def real_span_of_B : Prop := ∀ (g : main_structure_unitary_approximation_setup) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial (Option d) ℂ) (S : Set (full_point g (Option d) e))
  (Γ : Subgroup (multiplicative_submultiplicative g)) (X r : ℝ) (y : d → ℂ), good_set_conditions h S Γ → finite_covering_number X S Γ → (∀ u ∈ bounded_coefficient_condition_bounded_growth_radical, eval (zero_t r y u) h ≠ 0) →
  (∀ u ∈ bounded_coefficient_condition_bounded_growth_radical, ∀ q, (zero_t r y u, q) ∈ S → ∃ β, analytic_section_into_set S r y β ∧ β u = q) ∧
    ∀ β, analytic_section_into_set S r y β → (∀ β', analytic_section_into_set S r y β' → ∀ γ ∈ Γ, β' I = fiber_action_on_point γ (β I) → ∀ u ∈ bounded_coefficient_condition_bounded_growth_radical, β' u = fiber_action_on_point γ (β u)) ∧
      ∃ m : ℕ, ∃ T ∈ Γ, 0 < m ∧ (m : ℝ) ≤ X ∧ ∀ u ∈ bounded_coefficient_condition_bounded_growth_radical, β (u + m) = fiber_action_on_point T (β u)
def group_action_bounds : Prop := ∀ D : data_bundle_almost_complex_lattice_automorphic, ∃ c : ℕ, ∀ y ∈ D.X, (D.real_quadratic_operator y).PosDef ∧ ∀ y' ∈ D.X, (ad D.L ℝ y *ᵥ y' = 0 → y = y') ∧
  ∀ κ, Eqv D κ y y' → (∀ γ ∈ D.tag_of 3, Eqv D κ (multiplicative_action_instance γ y) (multiplicative_action_instance γ y')) ∧ ∀ B, 2 ≤ B → κ ≤ B → ‖y‖ ≤ B → ‖y'‖ ≤ B ^ c ∧
    ∀ γ ∈ D.tag_of 3, y' = multiplicative_action_instance γ y → shift_le_out (B ^ c) γ.1 ∧ shift_le_out (B ^ c) (γ⁻¹).1
def nilpotent_matrix_statement : Prop := ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (T : Matrix κ κ ℤ) (C : ℝ) (c : ℕ), p_adic_valuation_bound_spectral_decomposition_core 4 (T - 1) →
  (∀ n : ℕ, shift_le_out (C * (n + 1) ^ c) (T ^ n)) → IsNilpotent (T - 1) ∧ (c = 0 → T = 1)
def nilpotent_periodic_statement : Prop := ∀ D : data_bundle_almost_complex_lattice_automorphic, ∃ c : ℕ, ∀ (m : ℕ) (β : ℂ → vec_2 D.n ℝ) (T : D.tag_of 3), Set.MapsTo β bounded_coefficient_condition_bounded_growth_radical D.X →
  AnalyticOnNhd ℂ (fun u => D.co D.y₀ (β u)) bounded_coefficient_condition_bounded_growth_radical → 0 < m → congruent_mod_n 4 T.1.1 1 → (∀ u ∈ bounded_coefficient_condition_bounded_growth_radical, β (u + m) = multiplicative_action_instance T.1 (β u)) →
  IsNilpotent (T.1.1 - 1) ∧ (T = 1 → ∃ b, structure_good_function D β b) ∧ (strong_valuation_condition D β → T = 1) ∧ Eqv D ((m + 2) ^ c) (β I) (multiplicative_action_instance T.1 (β I)) ∧
    ∀ b, structure_good_function D β b → Eqv D ((m + 2) ^ c) (β I) b
def combined_theorem_implication : Prop := F.theta_abelian_variety_heights → group_action_analytic_solution.domain_topology_conditions → analytic_equivalence_bound_instance → group_action_bounds → nilpotent_matrix_statement → nilpotent_periodic_statement
def int_to_real_matrix {n : ℕ} (y : sq_matrix n ℤ) : sq_matrix n ℝ := y.map Int.cast
def span_of_integer_set {n : ℕ} (Λ : Set (sq_matrix n ℤ)) : Submodule ℝ (sq_matrix n ℝ) := Submodule.span ℝ (int_to_real_matrix '' Λ)
def diophantine_approx_class (a b : vec_2 D.n ℝ) : Module.End ℝ (sq_matrix D.n ℝ) := LinearMap.mulLeft ℝ (ad D.L ℝ a) - LinearMap.mulRight ℝ (ad D.L ℝ b)
def Stab {n : ℕ} (φ : Module.End ℝ (sq_matrix n ℝ)) (Λ : Set (sq_matrix n ℤ)) : Prop := ∀ y ∈ span_of_integer_set Λ, φ y ∈ span_of_integer_set Λ
section
variable {G : Type} [Group G]
def structure_involution_properties (σ σ' : G →* D.tag_of 3) (Λ : Set (sq_matrix D.n ℤ)) : Prop := ∀ γ, ∀ y ∈ Λ, (σ γ).1.1 * y * (σ' γ)⁻¹.1.1 ∈ Λ
structure compatible_family_truncated_gauge_approximation (ρ : Bool → G →* D.tag_of 3) (𝒯 : Set (Bool → vec_2 D.n ℝ)) : Prop where
  mem : ∀ τ ∈ 𝒯, (∀ j, τ j ∈ D.X) ∧ ∀ γ, (fun j => multiplicative_action_instance (ρ j γ).1 (τ j)) ∈ 𝒯
  conn : IsPreconnected 𝒯
  four : ∀ j γ, congruent_mod_n 4 (ρ j γ).1.1 1
  key : ∀ i j Λ, structure_involution_properties (ρ j) (ρ i) Λ → ∀ τ ∈ 𝒯, ∀ τ' ∈ 𝒯, Stab (diophantine_approx_class (τ j - τ' j) (τ i - τ' i)) Λ
  split : ∃ Z, (∀ γ, multiplicative_action_instance (ρ false γ).1 Z = Z) ∧ ∀ Λ, structure_involution_properties (ρ false) (ρ false) Λ → ∀ τ ∈ 𝒯, Stab (diophantine_approx_class (τ false - Z) (τ false - Z)) Λ
def Core (σ : G →* D.tag_of 3) (v : sq_matrix D.n ℤ) (y : vec_2 D.n ℝ) : Prop :=
  ∃ x, (∀ γ, diophantine_approx_class (multiplicative_action_instance (σ γ).1 x) (multiplicative_action_instance (σ γ).1 x) (int_to_real_matrix v) = 0) ∧ ad D.L ℝ y *ᵥ x ≠ 0
def approx_condition_A (σ : G →* D.tag_of 3) (A : Set G) (B : ℝ) : Prop := ∀ a ∈ A, shift_le_out B (σ a).1.1 ∧ shift_le_out B (σ a)⁻¹.1.1
end
def projected_sym_set {d e : Type} (R : e7_structure D g) (S : Set (full_point g d e)) : Set (Bool → vec_2 D.n ℝ) :=
  closure ((fun p j => R.pt j p.2.1) '' S) ∩ {τ | ∀ j, τ j ∈ D.X}
def threshold_count (R : e7_structure D g) (Γ : Subgroup (multiplicative_submultiplicative g)) (j : Bool) : Γ →* D.tag_of 3 := (R.ρ j).comp Γ.subtype
def main_statement : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) (g : main_structure_unitary_approximation_setup) (R : e7_structure D g) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (full_point g d e)) Γ,
  good_set_conditions h S Γ → IsConnected S → (∀ γ ∈ Γ, ∀ j, congruent_mod_n 4 (R.ρ j γ).1.1 1) → compatible_family_truncated_gauge_approximation (threshold_count R Γ) (projected_sym_set R S)
def covering_implication : Prop := F.theta_abelian_variety_heights → F.gram_matrix_determinant → F.field_descent_valuation → F.axiom_equivariance → F.main_rank_bound → group_action_analytic_solution.domain_topology_conditions → matrix_entrywise_analytic_complex_structure_analytic_matrices.analytic_growth_bound_height_growth_analytic → group_action_analytic_solution.degree_growth_transfer → connected_set_covering_property → main_statement
def uniform_bound_scheme_group_action_analytic_chart_data (P : ∀ (D : data_bundle_almost_complex_lattice_automorphic) (_ : ℕ) (G : Type) [Group G], (Bool → G →* D.tag_of 3) → Set (Bool → vec_2 D.n ℝ) → Set G → ℝ → Prop) : Prop :=
  ∀ D : data_bundle_almost_complex_lattice_automorphic, ∃ c : ℕ, ∀ (G : Type) [Group G] ρ 𝒯 A B, compatible_family_truncated_gauge_approximation ρ 𝒯 → Submonoid.closure A = ⊤ → 2 ≤ B → P D c G ρ 𝒯 A B
def gl_n_over_l : Prop := ∀ n, ∃ c : ℕ, ∀ (G : Type) [Group G] (y : G → sq_matrix n ℤ) (A : Set G) (K : ℕ) (B : ℝ),
  Submonoid.closure A = ⊤ → cocycle_like_condition y → 2 ≤ B → (∀ k γ, sub_module_closure_inductive A k γ → shift_le_out (B ^ (k + 1)) (y γ)) →
  ∃ sc_reaches_class : ℕ, 0 < sc_reaches_class ∧ (sc_reaches_class : ℝ) ≤ B ^ (K + 2) ^ c ∧ ∀ l : ℕ, l.Prime → ¬ l ∣ sc_reaches_class → ∀ φ : sq_matrix n ℤ →+ sq_matrix n (ZMod l),
    (∀ γ, φ (y γ) = 0) ∨ fraction_ring_embedding K c fun γ => φ (y γ) = 0
def subvariety_rank_equivalence : Prop := ∀ D : data_bundle_almost_complex_lattice_automorphic, ∃ c : ℕ, ∀ (G : Type) [Group G] (σ σ' : G →* D.tag_of 3) (A : Set G) (y : sq_matrix D.n ℤ) (B : ℝ), 2 ≤ B →
  shift_le_out B y → approx_condition_A σ A B → approx_condition_A σ' A B → let o := fun γ => (σ γ).1.1 * y * (σ' γ)⁻¹.1.1
  (∀ k γ, sub_module_closure_inductive A k γ → shift_le_out ((B ^ c) ^ (k + 1)) (o γ) ∧ approx_condition_A σ {γ} ((B ^ c) ^ (k + 1))) ∧ ∃ (n : ℕ) (w : Fin n → G), n ≤ c ∧
    (∀ i, sub_module_closure_inductive A c (w i)) ∧ LinearIndependent ℝ (fun i => int_to_real_matrix (o (w i))) ∧ ∀ γ ∈ Submonoid.closure A, int_to_real_matrix (o γ) ∈ span_of_integer_set (Set.range (o ∘ w))
def algebraic_structure_statement : Prop := ∀ D : data_bundle_almost_complex_lattice_automorphic, ∃ c : ℕ, ∀ U y N v, D.compatible_tau_lie U y → D.projection_structure_step_filtration_projection U N v → (∀ B, 2 ≤ B → ‖y‖ ≤ B → shift_le_out (N * B ^ c) v) ∧
  (∀ x, diophantine_approx_class x x (int_to_real_matrix v) = 0 ↔ ∀ a ∈ U, ad D.L ℝ x *ᵥ int_to_rat_coe a ∈ real_span_lie U) ∧
  ∀ γ ∈ D.tag_of 3, D.projection_structure_step_filtration_projection (U.map (int_vec_to_rat γ).mulVecLin) N (γ.1 * v * (γ⁻¹).1)
def linear_independent_divisibility : Prop := ∀ D : data_bundle_almost_complex_lattice_automorphic, ∃ c : ℕ, ∀ U y N v (n : ℕ) (x : Fin n → sq_matrix D.n ℤ) (B : ℝ), D.compatible_tau_lie U y → D.projection_structure_step_filtration_projection U N v → 2 ≤ B →
  (N : ℝ) ≤ B → (∀ i, shift_le_out B (x i)) → LinearIndependent ℝ (fun i => int_to_real_matrix (x i)) → Stab (diophantine_approx_class y y) (Set.range x) →
  (∀ z ∈ span_of_integer_set (Set.range x), Commute z (int_to_real_matrix v)) ∨
    ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ B ^ c ∧ ∀ l, (∀ i, Commute (gamma_existence_2 l (x i)) (gamma_existence_2 l v)) → l ∣ m
def core_or_divisibility_statement : Prop := uniform_bound_scheme_group_action_analytic_chart_data fun D c _ _ ρ 𝒯 A B => ∀ s ∈ 𝒯, ∀ U N v, D.compatible_tau_lie U (s false) → D.projection_structure_step_filtration_projection U N v → (N : ℝ) ≤ B → approx_condition_A (ρ false) A B →
  (approx_condition_A (ρ true) A B → (∃ b, (fun _ => b) ∈ 𝒯) → s true ≠ s false → Core (ρ false) v (s false) ∨ ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ B ^ c ∧
    ∀ l v', (∀ γ, gamma_existence_2 l (ρ true γ * (ρ false γ)⁻¹).1.1 * gamma_existence_2 l v = v' * gamma_existence_2 l (ρ true γ * (ρ false γ)⁻¹).1.1) → l ∣ m) ∧
  ∀ T, shift_le_out B (ρ false T).1.1 → ρ false T ≠ 1 → Core (ρ false) v (s false) ∨ ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ B ^ c ∧
    ∀ l, (∀ γ, Commute (gamma_existence_2 l (ρ false (γ * T * γ⁻¹)).1.1) (gamma_existence_2 l v)) → l ∣ m
def conditional_main_alt : Prop := F.theta_abelian_variety_heights → group_action_bounds → nilpotent_matrix_statement → subvariety_rank_equivalence → linear_independent_divisibility → core_or_divisibility_statement
def uniqueness_claim : Prop := uniform_bound_scheme_group_action_analytic_chart_data fun D c _ _ ρ 𝒯 _ B => ∀ s ∈ 𝒯, ∀ τ ∈ 𝒯, ∀ U N v U' (N' : ℕ), unimodular_closure_property D U (s false) → D.projection_structure_step_filtration_projection U N v →
  Core (ρ false) v (s false) → unimodular_closure_property D U' (τ false) → D.valuation_divisibility_property_bounded_integer_matrix_constructions U' N' → (N' : ℝ) ≤ B → D.compatible_tau_lie U' (s false) → choice_admissibility D (s false) (B ^ c)
def conditional_core_propagation : Prop := F.theta_abelian_variety_heights → F.gram_matrix_determinant → F.galois_gl_finite_fiber → F.field_descent_valuation → F.axiom_dimension_formula → algebraic_structure_statement → lie_ideal_nerette_bound → uniqueness_claim
def smooth_function_bound_prop : Prop := ∀ D : data_bundle_almost_complex_lattice_automorphic, ∃ c : ℕ, ∀ z : sq_matrix D.n ℝ, ∃ F : Bool → sq_matrix D.n (MvPolynomial (Fin D.n) ℂ), ∀ y ∈ D.X,
  let f := fun b => (F b).map (eval (D.co D.y₀ y))
  (diophantine_approx_class y y z = 0 → f = 0) ∧ ∀ B μ : ℝ, 2 ≤ B → (shift_le_out μ z → ∀ b, shift_le_out (B ^ c * μ) (f b)) ∧
    (‖y‖ ≤ B → (∀ b, shift_le_out μ (f b)) → shift_le_out (B ^ c * μ) (diophantine_approx_class y y z))
def vanishing_propagation_prop : Prop := uniform_bound_scheme_group_action_analytic_chart_data fun _ c _ _ ρ 𝒯 A B => ∀ (η : ℝ) v, approx_condition_A (ρ false) A B → shift_le_out B v → ∀ τ ∈ 𝒯, ‖τ false‖ ≤ B →
  diophantine_approx_class (τ false) (τ false) (int_to_real_matrix v) = 0 → η * B ^ c ≤ 1 → (∀ γ, sub_module_closure_inductive A c γ →
    shift_le_out η (diophantine_approx_class (multiplicative_action_instance (ρ false γ).1 (τ false)) (multiplicative_action_instance (ρ false γ).1 (τ false)) (int_to_real_matrix v))) → ∀ τ' ∈ 𝒯, diophantine_approx_class (τ' false) (τ' false) (int_to_real_matrix v) = 0
def main_hypothesis_set_4 : Prop := F.theta_abelian_variety_heights → matrix_quadratic_form_bounds.number_theoretic_transfer.bounded_linear_independence_and_determinant → subvariety_rank_equivalence → vanishing_propagation_prop
structure hypothesis_structure_nonzero_weights (c₀ : ℕ) (R : e7_structure D g) (Γ : Subgroup (multiplicative_submultiplicative g)) (𝒯 : Set (Bool → vec_2 D.n ℝ)) (A : Set Γ) (a : bounded_by_iterated g) (Y : ℝ) : Prop where
  two : 2 ≤ Y
  height_bind_le : compatible_family_truncated_gauge_approximation (threshold_count R Γ) 𝒯
  gen : Submonoid.closure A = ⊤
  base : a.integral_at_top ∧ a.c = 0 ∧ Real.exp (-Y) ≤ a.R ∧ ∀ t ∈ ball (0 : ℂ) a.R, (R.pt · (a.β t)) ∈ 𝒯
  ch : ∃ k : ℕ, (k : ℝ) ≤ Y ∧ ∀ γ ∈ A, relation_path_of_length weight_split_data k a (a.map_submodule_by_linear γ.1)
  modular_form_norm_estimates : ∀ m Q : ℕ, 0 < Q → m ≤ Q → (m : ℝ) / Q < a.R → ∃ N, D.bound_predicate (R.pt false (a.β (m / Q))) N ∧ (N : ℝ) ≤ (Y + Real.log Q) ^ c₀
def arc_relation_property : Prop := ∀ D : data_bundle_almost_complex_lattice_automorphic, ∃ c : ℕ, ∀ (g : main_structure_unitary_approximation_setup) (R : e7_structure D g) k (a : bounded_by_iterated g), a.integral_at_top →
  (∀ b, relation_path_of_length weight_split_data k a b → b.integral_at_top ∧ ∀ t ∈ closedBall b.c (b.R / 2), ∀ j, Eqv D (2 ^ (c * (k + 1))) (R.pt j (a.β a.c)) (R.pt j (b.β t))) ∧
  ∀ (Γ : Subgroup (multiplicative_submultiplicative g)) (A : Set Γ) m γ, (∀ δ ∈ A, relation_path_of_length weight_split_data k a (a.map_submodule_by_linear δ.1)) → sub_module_closure_inductive A m γ → relation_path_of_length weight_split_data (m * (k + 1) + 1) a (a.map_submodule_by_linear γ.1)
def arc_relation_implication : Prop := analytic_equivalence_bound_instance → group_action_bounds → arc_relation_property
def growth_bound_def : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) c₀, ∃ c : ℕ, ∀ (g : main_structure_unitary_approximation_setup) (R : e7_structure D g) Γ 𝒯 A a (Y : ℝ), hypothesis_structure_nonzero_weights c₀ R Γ 𝒯 A a Y →
  ‖R.pt false (a.β 0)‖ ≤ Real.exp Y → ∃ τ ∈ 𝒯, ∃ (U : _) (N : ℕ), unimodular_closure_property D U (τ false) ∧ D.valuation_divisibility_property_bounded_integer_matrix_constructions U N ∧ (N : ℝ) ≤ Y ^ c ∧ ∀ τ' ∈ 𝒯, D.compatible_tau_lie U (τ' false)
def lie_implies_decomposition : Prop := F.gram_matrix_determinant → matrix_quadratic_form_bounds.number_theoretic_transfer.carlson_prop → group_action_bounds → arc_relation_property → algebraic_structure_statement → smooth_function_bound_prop → vanishing_propagation_prop → growth_bound_def
def main_implication_chain_d_group_action_analytic_chart_data : Prop := F.theta_abelian_variety_heights → F.gram_matrix_determinant → F.axiom_equivariance → group_action_analytic_solution.galois_module_decomposition → matrix_quadratic_form_bounds.number_theoretic_transfer.bounded_finite_fiber_structure → matrix_quadratic_form_bounds.number_theoretic_transfer.interpolation_property → analytic_equivalence_bound_instance → main_analytic_bound_statement_group_action_analytic_chart_data → real_span_of_B → group_action_bounds → nilpotent_periodic_statement → main_statement → gl_n_over_l → subvariety_rank_equivalence → algebraic_structure_statement →
  core_or_divisibility_statement → uniqueness_claim → arc_relation_property → growth_bound_def → finite_chart_decomposition
theorem galois_descent_main_group_action_analytic_chart_data (ht : main_conjecture_chain_4) (sz : ∀ S, degree_bound_from_log_prime S) (max_distance : main_alternative_conclusion) (le_H_plus_one_times_pi : F.gram_matrix_determinant) (sc_implies : matrix_quadratic_form_bounds.number_theoretic_transfer.existence_of_c_n) (cls : list_extension_existence) (s1 : def_family_of_subgroups true) (s2 : def_family_of_subgroups false)
    (eval_shift_hom : main_hypothesis_transcendence_main_hypotheses) (matrix_conjugate : lie_lattice_transfer_property_matrix_quadratic_form_bounds) (mk_indexed_function : ring_homomorphism_properties) (submatrix_2 : ∀ S, condition_one_x S) (S : zeta_measure_structure) (e : bounded_N_property S) : number_theoretic_transfer S :=
  ht S (sz S) (max_distance le_H_plus_one_times_pi sc_implies cls s1 s2 S (eval_shift_hom le_H_plus_one_times_pi matrix_conjugate mk_indexed_function S) (submatrix_2 S) e)
end almost_complex_lattice_automorphic.group_action_analytic_chart_data
