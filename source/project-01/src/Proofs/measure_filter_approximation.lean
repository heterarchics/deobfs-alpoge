import Proofs.admissible_height_measure
import Proofs.prime_variety_dimension

set_option autoImplicit false
noncomputable section
namespace analytic_box_measure_dynamics.A
open MvPolynomial MeasureTheory Filter Topology Classical
open scoped BoundedContinuousFunction ENNReal
def induction_scheme_height_bound_dynamical_systems (P : ∀ (_ : mass_structure) {ι I : Type} [Fintype ι] [Fintype I] {d : ℕ}, Ideal (place_type_measure_minkowski_constructions ι) → ℕ → ∀ C : I → homogeneous_dynamical_system d, (∀ i, (C i).κ → place_type_measure_minkowski_constructions ι) → Prop) : Prop :=
  ∀ (A : mass_structure) (ι I : Type) [Fintype ι] [Fintype I] d (p : Ideal (place_type_measure_minkowski_constructions ι)) r (C : I → homogeneous_dynamical_system d) s, tree_node_tree_pullback_submodule p r → is_pull_family p C s → (sum_is_type_fn A p C s).NeBot → P A p r C s
def exists_torsion_bound : Prop := induction_scheme_height_bound_dynamical_systems fun A _ I _ _ _ p _ C s => ∀ (I' : Type) [Fintype I'] (f : I' → I), growth_param_conditions p (to_function (C ∘ f) (fun i => s (f i)) 0) →
  sum_is_type_fn A p (C ∘ f) (fun i => s (f i)) = sum_is_type_fn A p C s
def is_good_uniformization : Prop := induction_scheme_height_bound_dynamical_systems fun A _ _ _ _ _ p r C s => ∀ δ (ν : Measure (Fin r → ℂ)) c, growth_param_conditions p (to_function C s 0) → asymptotic_growth_condition (card_product_bound_T p (to_function C s 0)) r δ → reduction_structure_residue_map_module_structure ν c →
  ∃ μ, vanishing_limit_condition A p (sum_is_type_fn A p C s) μ ∧ ∀ᵐ τ ∂A.P, equidistribution_approximation p C s τ ν δ (μ τ)
def evaluation_limit_property : Prop := inductive_property_on_zero_sets fun ι _ p _ => ∀ (A : mass_structure) 𝓕 μ, 𝓕 ≤ gen p → 𝓕.NeBot → vanishing_limit_condition A p 𝓕 μ → ∀ (κ : Type) [Fintype κ] (a : κ → place_type_measure_minkowski_constructions ι),
  (∀ η, (∀ᶠ y in 𝓕, A.h (ev a y) ≤ η) → lower_bound_eventually A p a η μ) ∧ ∀ g p' 𝓕' μ', g ∉ p → vanishing_limit_condition A p' 𝓕' μ' → Tendsto (fun x => (eval x g)⁻¹ • ev a x) 𝓕 𝓕' →
    ∀ᵐ τ ∂A.P, (μ τ).map (fun z => (eval z (map (τ : ℂ →+* ℂ) g))⁻¹ • ev (iterated_power_tower_bounded_height_finiteness τ a) z) = μ' τ
def L_function_equivalence : Prop := ∀ (A : mass_structure) (ι : Type) [Fintype ι] (c : Finset ℂ) (B : ℝ) n (β : Fin n → place_type_measure_minkowski_constructions ι), ∃ G : Finset (Fin n → ℂ), 0 ∉ G ∧ ∀ p : Ideal (place_type_measure_minkowski_constructions ι), p.IsPrime →
  coefficients_in_subfield_complex_height_admissible_measure c p → (∃ᶠ y in gen p, A.h (ev (regular_add_scalar ι) y) ≤ B) → (∃ a : Fin n → ℂ, a ≠ 0 ∧ ∑ i, a i • β i ∈ p) → ∃ a ∈ G, ∑ i, a i • β i ∈ p
def spectral_data_statement : Prop := induction_scheme_height_bound_dynamical_systems fun A ι _ _ _ _ p _ C s => ∀ μ (c : Finset ℂ) (B : ℝ) (S : Set ℕ) (p' : ℕ → Ideal (place_type_measure_minkowski_constructions ι)) (μ' : ℕ → character_to_measure_map ι) (D : ℕ → is_good_transform → ℝ≥0∞),
  growth_param_conditions p (to_function C s 0) → vanishing_limit_condition A p (sum_is_type_fn A p C s) μ → zero_density Sᶜ → (∀ g ∉ p, zero_density {n | g ∈ p' n}) → (∀ n τ, IsProbabilityMeasure (μ' n τ)) →
  (∀ n ∈ S, (p' n).IsPrime ∧ p ≤ p' n ∧ coefficients_in_subfield_complex_height_admissible_measure c (p' n) ∧ (sum_is_type_fn A (p' n) C s).NeBot ∧ vanishing_limit_condition A (p' n) (sum_is_type_fn A (p' n) C s) (μ' n)) →
  (∀ n, AEMeasurable (D n) A.P ∧ ∫⁻ τ, D n τ ∂A.P ≤ .ofReal B) → ∀ᵐ τ ∂A.P, ∃ N : ℕ → ℕ, StrictMono N ∧ (∃ b, ∀ j, step_mean (N j) (fun n => (D n τ).toReal) ≤ b) ∧
    ∀ φ : (ι → ℂ) →ᵇ ℝ, Tendsto (fun j => step_mean (N j) fun n => |∫ z, φ z ∂μ' n τ - ∫ z, φ z ∂μ τ|) atTop (𝓝 0)
def polynomial_data_structure {Ω : Type} [Field Ω] [Algebra ℂ Ω] (S T : Set Ω) : Prop := ∀ x ∈ T, IsAlgebraic (IntermediateField.adjoin ℂ S) x
def vieta_pointing_main_property : Prop := ∀ (A : mass_structure) (I Ω : Type) [Fintype I] [Field Ω] [Algebra ℂ Ω] d (C : I → homogeneous_dynamical_system d) (y : ∀ i, (C i).κ → Ω), 2 ≤ d →
  (∀ i, y i ≠ 0 ∧ (C i).J ≤ reduction_valuation_roth.witt_ideal ℂ (y i)) → let cost_structure := fun S : Set I => choice_admissibility A (fun i : S => C i) fun i => y i
  let R := fun S : Set I => ⋃ i ∈ S, reduction_valuation_roth.ratio_in_field (y i)
  let F := fun (n : ℕ) (z : ∀ i, (C i).κ → Ω) i => (fun w k => aeval w ((C i).F k))^[n] (z i)
  let J := fun z : ∀ i, (C i).κ → Ω => {P : place_type_measure_minkowski_constructions (Σ i, (C i).κ) | (∃ m, P.IsWeightedHomogeneous (fun k => (Pi.single k.1 1 : I → ℕ)) m) ∧ aeval (fun k => z k.1 k.2) P = 0}
  (∀ (I' : Type) [Fintype I'] (f : I' → I), choice_admissibility A C y → choice_admissibility A (C ∘ f) fun i => y (f i)) ∧
  (∀ z, (∀ i, z i ≠ 0) → J z = J y → choice_admissibility A C y → choice_admissibility A C z) ∧ (∀ i, choice_admissibility A C y ↔ choice_admissibility A C (Function.update y i (F 1 y i))) ∧
  (∀ S T, cost_structure S → cost_structure T → polynomial_data_structure (R (S ∩ T)) (R S) → cost_structure (S ∪ T)) ∧ (∀ S T, cost_structure S → cost_structure T → reduction_valuation_roth.sqrt_eight_lambda_eta ℂ (R (S ∪ T)) = reduction_valuation_roth.sqrt_eight_lambda_eta ℂ (R S) + reduction_valuation_roth.sqrt_eight_lambda_eta ℂ (R T) → cost_structure (S ∪ T)) ∧
  (∀ x : ∀ i, (C i).κ → ℂ, (∀ i, y i = algebraMap ℂ Ω ∘ x i) → (choice_admissibility A C y ↔ ∀ i, (C i).exterior_clifford_module_structure (x i))) ∧ (∀ n > 0, J (F n y) = J y → choice_admissibility A C y) ∧
  ∀ S (z : ∀ i, (C i).κ → Ω), (∀ i, z i ≠ 0) → (∀ a, ⋂ n, J (F (a + n) y) = J z) → polynomial_data_structure (⋃ i ∈ S, reduction_valuation_roth.ratio_in_field (z i)) (⋃ i, reduction_valuation_roth.ratio_in_field (z i)) → cost_structure S → choice_admissibility A C y
open special_subvariety_dynamical_conjectures
abbrev count_ones {M D : ℕ} (θ : rigid_polynomial_system ℂ M D) : homogeneous_dynamical_system D :=
  ⟨Fin (M + 1), ⊥, θ.F, θ.homogeneous, fun _ _ _ => (bot_le : ⊥ ≤ reduction_valuation_roth.witt_ideal ℂ _), fun _ _ => (bot_le : ⊥ ≤ reduction_valuation_roth.witt_ideal ℂ _), fun x _ h => θ.factorial_from_nonvanishing x (congrFun h)⟩
def approximation_on_set (A : mass_structure) {M D : ℕ} (θ : rigid_polynomial_system ℂ M D) (S : Set (Fin (M + 1) → ℂ)) : Prop := ∀ ε > 0, is_dense_in {x : Fin (M + 1) → ℂ | place_product_bound A (count_ones θ) x < ε} S
def dense_image_property : Prop := ∀ N d (f : rigid_polynomial_system ℂ N d) Y, 2 ≤ d → smooth_proper_scheme_over_field Y → fiber_product_witness f Y → is_dense_in f.card_bound_diophantine_height_inequalities Y
def uniform_ideal_stabilization : Prop := ∀ (ι : Type) [Fintype ι] (F : ι → place_type_measure_minkowski_constructions ι) (p : Ideal (place_type_measure_minkowski_constructions ι)), p.IsPrime → ∃ (a b : ℕ) (I : Ideal (place_type_measure_minkowski_constructions ι)), 0 < b ∧ I.IsPrime ∧
  ∀ a' b', 0 < b' → ⨅ j, (Ideal.comap (bind₁ F))^[a + b * (a' + b' * j)] p = I
def eventual_degree_j_factorization : Prop := ∀ d (C : homogeneous_dynamical_system d) M (e : Fin (M + 1) ≃ C.κ), 2 ≤ d → ∀ᶠ j in atTop, ∃ θ : rigid_polynomial_system ℂ M (d ^ j), ∀ x ∈ zero_set_of_ideal C.J, θ.primrec_fst_of_tuple (x ∘ e) = (ev C.F)^[j] x ∘ e
def transcendence_degree : Prop := ∀ A N d (f : rigid_polynomial_system ℂ N d) Y, 2 ≤ d → smooth_proper_scheme_over_field Y → approximation_on_set A f Y → fiber_product_witness f Y
def final_contradiction : Prop := height_realization_exists → theta_submodule → transcendence_degree → dense_image_property → main_conjecture_polynomial_automorphism_dynamics ∧ schanuel_main

end analytic_box_measure_dynamics.A
