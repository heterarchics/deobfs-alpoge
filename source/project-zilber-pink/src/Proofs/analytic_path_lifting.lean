import Proofs.analytic_chart_transfer
set_option autoImplicit false
noncomputable section
namespace matrix_quadratic_form_bounds.number_theoretic_transfer
open Matrix Complex Filter Topology Metric
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (topologically_generates upper_triangle_function sym restrict_upper transcendence_flatness_framework extend_action upper_to_real_block coord_is_special conjugate_by_gamma_group_action_analytic_solution approximation_structure_probabilistic_independence_bounds full_point fiber_action_on_point good_set_conditions bounded_coefficient_condition_bounded_growth_radical entropy_bound_function sub_equiv_mapped_inductive)
open MvPolynomial (eval)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
abbrev support_interval := unitInterval

def analytic_continuation_uniqueness_number_theoretic_transfer_3 : Prop := ∀ (g : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (full_point g d e))
  (Γ : Subgroup (multiplicative_submultiplicative g)), good_set_conditions h S Γ → ∀ (Y : Type) [TopologicalSpace Y] (D : Set Y) (f : Y → d → ℂ)
  (β β' : Y → approximation_structure_probabilistic_independence_bounds g e), IsPreconnected D → ContinuousOn f D → ContinuousOn β D → ContinuousOn β' D →
    (∀ u ∈ D, (f u, β u) ∈ S ∧ (f u, β' u) ∈ S) → ∀ u0 ∈ D, β u0 = β' u0 → Set.EqOn β β' D
def jet_patch_extension : Prop := ∀ (g : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (full_point g d e))
  (Γ : Subgroup (multiplicative_submultiplicative g)), good_set_conditions h S Γ → ∀ (c : ℂ) (R : ℝ) (f : ℂ → d → ℂ), 0 < R → AnalyticOnNhd ℂ f (ball c R) →
    (∀ u ∈ ball c R, eval (f u) h ≠ 0) → ∀ q, (f c, q) ∈ S →
      ∃ β : ℂ → approximation_structure_probabilistic_independence_bounds g e, AnalyticOnNhd ℂ β (ball c R) ∧ β c = q ∧ ∀ u ∈ ball c R, (f u, β u) ∈ S
def global_from_local_section_number_theoretic_transfer_3 : Prop := good_uniformization_hypotheses.analytic_lift_along_path → jet_patch_extension
def bounded_at_level : Prop := ∀ (d Φ : Type) [Fintype d] [TopologicalSpace Φ] (h : MvPolynomial d ℂ) (S : Set ((d → ℂ) × Φ)),
  transfer_structure_embedding_tower_proportionality h S → (∀ (f : C(support_interval, d → ℂ)) q, (∀ t, eval (f t) h ≠ 0) → (f 0, q) ∈ S →
      ∃ c : C(support_interval, Φ), c 0 = q ∧ ∀ t, (f t, c t) ∈ S) ∧
    ∀ (H : C(support_interval × support_interval, d → ℂ)) (a c : C(support_interval, Φ)), (∀ x, eval (H x) h ≠ 0) → (∀ s, H (s, 1) = H (0, 1)) →
      a 0 = c 0 → (∀ s, (H (s, 0), a s) ∈ S) → (∀ t, (H (0, t), c t) ∈ S) →
      ∃ c' : C(support_interval, Φ), c' 0 = a 1 ∧ c' 1 = c 1 ∧ ∀ t, (H (1, t), c' t) ∈ S
def complement_retraction_property : Prop := ∀ (P : Set ℂ) (ρ : ℝ), P.Finite → well_separated_set P ρ → ∃ r : ℂ → ℂ, ContinuousOn r Pᶜ ∧ r 0 = 0 ∧
  ∀ t, t ∉ P → r t ∈ perturbed_point P ρ ∧ ∀ s ∈ Set.Icc (0 : ℝ) 1, (1 - s : ℝ) * t + s * r t ∉ P
def conjugate_symmetry_step : Prop := ∀ (d Φ : Type) [Fintype d] [TopologicalSpace Φ] (h : MvPolynomial d ℂ) (S : Set ((d → ℂ) × Φ))
  (b o o' : d → ℂ) (ρ : ℝ) (q q' : Φ), transfer_structure_embedding_tower_proportionality h S → (weight_ker_subgroup h b o).Finite → well_separated_set (weight_ker_subgroup h b o) ρ →
  (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ perturbed_point (weight_ker_subgroup h b o) ρ, t ∉ weight_ker_subgroup h b ((1 - s) • o + s • o')) →
  JoinedIn (matrix_compatibility_under_map S b o Set.univ) (0, q) (0, q') → JoinedIn (matrix_compatibility_under_map S b o' (perturbed_point (weight_ker_subgroup h b o) ρ)) (0, q) (0, q')
def combined_induction_conclusion : Prop := bounded_at_level → complement_retraction_property → conjugate_symmetry_step
def extension_existence_property : Prop := ∀ (d : Type) [Fintype d] (h : MvPolynomial d ℂ) (b : d → ℂ), eval b h ≠ 0 →
  (∀ o, (weight_ker_subgroup h b o).Finite ∧ (weight_ker_subgroup h b o).ncard ≤ h.totalDegree) ∧ ∃ D : MvPolynomial d ℂ, D ≠ 0 ∧
    D.totalDegree ≤ 4 * (h.totalDegree + 1) ^ 2 ∧ ∀ o, eval o D ≠ 0 → weight_exception_sum_bound h b o
def lift_decomposition_property : Prop := ∀ (d : Type) [Fintype d] (h : MvPolynomial d ℂ) (b o₁ : d → ℂ), eval b h ≠ 0 →
  (∀ o, (weight_ker_subgroup h b o).Finite) → weight_exception_sum_bound h b o₁ → ∃ ρ : ℝ, ∃ ε > 0, ∀ o ∈ ball o₁ ε, well_separated_set (weight_ker_subgroup h b o) ρ ∧
    ∀ o' ∈ ball o₁ ε, ∀ t ∈ perturbed_point (weight_ker_subgroup h b o) ρ, t ∉ weight_ker_subgroup h b o'
def discriminant_joined_transfer : Prop := ∀ (d Φ : Type) [Fintype d] [TopologicalSpace Φ] (h D : MvPolynomial d ℂ) (S : Set ((d → ℂ) × Φ))
  (b : d → ℂ) (q q' : Φ), transfer_structure_embedding_tower_proportionality h S → eval b h ≠ 0 → (∀ o, eval o D ≠ 0 → weight_exception_sum_bound h b o) →
  ∀ o o', eval o D ≠ 0 → eval o' D ≠ 0 →
    JoinedIn (matrix_compatibility_under_map S b o Set.univ) (0, q) (0, q') → JoinedIn (matrix_compatibility_under_map S b o' Set.univ) (0, q) (0, q')
def main_implication_chain_number_theoretic_transfer_3 : Prop := good_uniformization_hypotheses.nonvanishing_set_connected_symmetric_matrix_foundation → extension_existence_property → lift_decomposition_property → conjugate_symmetry_step → discriminant_joined_transfer
def nonvanishing_set_preconnected_dense : Prop := ∀ (d : Type) [Fintype d] (D : MvPolynomial d ℂ) (b w : d → ℂ) (r : ℝ), D ≠ 0 →
  IsPreconnected (ball w r ∩ {x | eval (x - b) D ≠ 0}) ∧ Dense {x : d → ℂ | eval (x - b) D ≠ 0}
def analytic_section_joining_number_theoretic_transfer : Prop := ∀ (d Φ : Type) [Fintype d] [TopologicalSpace Φ] (h : MvPolynomial d ℂ) (S : Set ((d → ℂ) × Φ))
  (b w : d → ℂ) (r : ℝ) (σ : (d → ℂ) → Φ), transfer_structure_embedding_tower_proportionality h S → eval b h ≠ 0 → 0 < r → ContinuousOn σ (ball w r) →
  (∀ x ∈ ball w r, (x, σ x) ∈ S) → ∃ q, ∀ᶠ x in 𝓝 w, JoinedIn (matrix_compatibility_under_map S b (x - b) Set.univ) (1, σ x) (0, q)
def joining_from_preconditions_number_theoretic_transfer_3 : Prop := bounded_at_level → extension_existence_property → analytic_section_joining_number_theoretic_transfer
def preserves_trivial_subring : Prop := ∀ (g : ℕ) (d e : Type) [Fintype d] [Fintype e] (h D : MvPolynomial d ℂ) (S : Set (full_point g d e))
  (Γ : Subgroup (multiplicative_submultiplicative g)) (b o : d → ℂ), good_set_conditions h S Γ → all_second_components_in_X S → IsPreconnected S → (∀ o, eval o D ≠ 0 → weight_exception_sum_bound h b o) →
  eval o D ≠ 0 → ∀ q q', (b, q) ∈ S → (b, q') ∈ S → JoinedIn (matrix_compatibility_under_map S b o Set.univ) (0, q) (0, q')
def full_joining_chain : Prop := good_uniformization_hypotheses.strip_domain_existence → good_uniformization_hypotheses.projection_is_covering_map → discriminant_joined_transfer → nonvanishing_set_preconnected_dense → analytic_section_joining_number_theoretic_transfer → preserves_trivial_subring

def additive_combinatorics_sieve : Prop := ∀ (X Y : Type) (r : X → X → Prop) (r' : Y → Y → Prop) (k m : ℕ) (a b c : X),
  (k ≤ m → r b b → relation_path_of_length r k a b → relation_path_of_length r m a b) ∧ (relation_path_of_length r k a b → relation_path_of_length r m b c → relation_path_of_length r (k + m) a c) ∧
  ((∀ x y, r x y → r y x) → relation_path_of_length r k a b → relation_path_of_length r k b a) ∧ (r a b ↔ relation_path_of_length r 1 a b) ∧
  (∀ f : X → Y, (∀ x y, r x y → r' (f x) (f y)) → relation_path_of_length r k a b → relation_path_of_length r' k (f a) (f b)) ∧
  (relation_path_of_length (relation_path_of_length r k) m a b → relation_path_of_length r (m * k) a b)
def finite_set_linear_traversal : Prop := ∀ (P : Set ℂ) (a u : ℂ) (η L x : ℝ) (k : ℕ), P.Finite → P.Nonempty → ‖u‖ = 1 → 0 < η →
  (∀ p ∈ P, η ≤ |((p - a) * (starRingEnd ℂ) u).im| ∧ ‖p - a‖ ≤ L) → 0 ≤ x → x ≤ L →
  100 * P.ncard * Real.log (2 + L / η) ≤ k → relation_path_of_length (close_to_complement P) k a (a + x * u)
def polynomial_step_bound : Prop := ∃ C : ℕ, ∀ (P : Set ℂ) (ρ Y : ℝ) (t : ℂ) (k : ℕ), P.Finite → P.Nonempty → well_separated_set P ρ → 1 ≤ Y →
  (P.ncard : ℝ) ≤ Y → Real.exp (-Y) ≤ ρ → t ∈ perturbed_point P ρ → C * Y ^ 2 ≤ k → relation_path_of_length (close_to_complement P) k t 0
def complex_traversal_chain : Prop := additive_combinatorics_sieve → finite_set_linear_traversal → polynomial_step_bound
def Ab_condition_def : Prop := ∀ (G X : Type) [Group G] [MulAction G X] (r : X → X → Prop) (F section_retraction_structure : Set X) (T : Finset X) (k : ℕ)
  (f₀ : X), (∀ x, r x x) → (∀ x y, r x y → r y x) → (∀ (γ : G) x y, r x y → r (γ • x) (γ • y)) →
  (∀ γ : G, ∀ f ∈ F, γ • f ∈ F) → (∀ x ∈ section_retraction_structure, ∃ f ∈ F, relation_path_of_length r k x f) →
  (∀ f ∈ F, ∀ f' ∈ F, Relation.ReflTransGen (fun x y => r x y ∧ x ∈ section_retraction_structure ∧ y ∈ section_retraction_structure) f f') →
  (∀ f ∈ F, ∃ γ : G, γ • f ∈ T) → f₀ ∈ F →
  Submonoid.closure {γ : G | relation_path_of_length r ((2 * T.card + 1) * (2 * k + 1)) f₀ (γ • f₀)} = ⊤ ∧
    ∀ f ∈ F, ∃ γ : G, relation_path_of_length r ((2 * T.card + 1) * (2 * k + 1)) f₀ (γ • f)
def group_generation_from_axioms : Prop := additive_combinatorics_sieve → Ab_condition_def
def fiber_chain_relation : Prop := ∀ (g : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (full_point g d e))
  (Γ : Subgroup (multiplicative_submultiplicative g)) (b o : d → ℂ), good_set_conditions h S Γ → all_second_components_in_X S → (weight_ker_subgroup h b o).Finite → (weight_ker_subgroup h b o).Nonempty →
  ∃ σ : ℂ × approximation_structure_probabilistic_independence_bounds g e → ℂ → approximation_structure_probabilistic_independence_bounds g e, let P := weight_ker_subgroup h b o
    let el : ℂ × approximation_structure_probabilistic_independence_bounds g e → bounded_by_iterated g := fun p => ⟨p.1, infDist p.1 P, fun t => (σ p t).1⟩
    let r : ℂ × approximation_structure_probabilistic_independence_bounds g e → ℂ × approximation_structure_probabilistic_independence_bounds g e → Prop := fun p q => close_to_complement P p.1 q.1 ∧ σ p q.1 = q.2
    (∀ p ∈ matrix_compatibility_under_map S b o Set.univ, r p p ∧ (∀ t ∈ ball p.1 (infDist p.1 P), (b + t • o, σ p t) ∈ S) ∧
      (∀ q, r p q → r q p ∧ weight_split_data (el p) (el q) ∧ ∀ γ ∈ Γ, r (p.1, fiber_action_on_point γ p.2) (q.1, fiber_action_on_point γ q.2)) ∧
      ∀ γ ∈ Γ, weight_split_data (el (p.1, fiber_action_on_point γ p.2)) ((el p).map (extend_action γ))) ∧
    ∀ A p q, JoinedIn (matrix_compatibility_under_map S b o A) p q →
      Relation.ReflTransGen (fun x y => r x y ∧ x ∈ matrix_compatibility_under_map S b o A ∧ y ∈ matrix_compatibility_under_map S b o A) p q
def covering_from_preconditions_number_theoretic_transfer : Prop := good_uniformization_hypotheses.s_unit_equation_bound → good_uniformization_hypotheses.strip_domain_existence → analytic_continuation_uniqueness_number_theoretic_transfer_3 → jet_patch_extension → fiber_chain_relation
def bounded_analytic_extension : Prop := ∃ C : ℕ, ∀ (g : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ)
  (S : Set (full_point g d e)) (Γ : Subgroup (multiplicative_submultiplicative g)) (b o : d → ℂ) (ρ Y : ℝ), good_set_conditions h S Γ → all_second_components_in_X S → (weight_ker_subgroup h b o).Finite →
  (weight_ker_subgroup h b o).Nonempty → well_separated_set (weight_ker_subgroup h b o) ρ → 1 ≤ Y → ((weight_ker_subgroup h b o).ncard : ℝ) ≤ Y → Real.exp (-Y) ≤ ρ →
  finite_covering_number Y S Γ → (∃ q, (b, q) ∈ S) →
  (∀ q q', (b, q) ∈ S → (b, q') ∈ S → JoinedIn (matrix_compatibility_under_map S b o Set.univ) (0, q) (0, q')) →
  ∃ (a : bounded_by_iterated g) (k : ℕ), a.integral_at_top ∧ a.c = 0 ∧ ρ ≤ a.R ∧ (k : ℝ) ≤ C * Y ^ 3 ∧
    (∀ t ∈ ball (0 : ℂ) a.R, ∃ ξ, (b + t • o, (a.β t, ξ)) ∈ S) ∧
    Submonoid.closure {γ : Γ | relation_path_of_length weight_split_data k a (a.map (extend_action γ.1))} = ⊤ ∧
    ∀ q, (b, q) ∈ S → ∃ γ ∈ Γ, ∃ a', relation_path_of_length weight_split_data k a a' ∧ a'.β a'.c = extend_action γ q.1
def main_bounded_extension_chain : Prop := good_uniformization_hypotheses.s_unit_equation_bound → good_uniformization_hypotheses.projection_is_covering_map → additive_combinatorics_sieve → conjugate_symmetry_step → polynomial_step_bound → Ab_condition_def → fiber_chain_relation → bounded_analytic_extension
end matrix_quadratic_form_bounds.number_theoretic_transfer
