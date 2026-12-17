module
public import Proofs.witt_vector_teichmuller_transfer
public import Proofs.witt_filtration_axioms
public import Proofs.height_bound_assembly

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.algebraic_independence_bounding.matrix_word_data
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions NumberField Module diophantine_approximation_height_bounds bounded_height_framework.V.auxiliary_decomposition_data_height_bound_specialization bounded_height_framework.V.height_bound_assembly bounded_height_framework.V.graded_valuation_witt_vectors
open bounded_height_framework.height_bound_implications.Core (auxiliary_structure_system_frame equation_index_type)
open bounded_height_framework.height_bound_implications.shift_invariance_bounds (witt_mv_polynomial derivation_height_bounds)
open bounded_height_framework.height_bound_implications.subalgebra_extension_existence (jacobian_data_structure)
open Fintype (card)
variable (G : ℕ → ℕ)

section Covers
open Polynomial

def teichmuller_lift_property_teichmuller_lift_construction : Prop := ∀ N c n : ℕ, ∃ c' ≤ G (N + c + n), ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p]
  (η S : Type) [CommRing S] [Algebra K S] (x : η → WittVector p S) (g : (WittVector p S)[X]) (θ : WittVector p S)
  (u : S), g.natDegree ≤ N → (∀ k, witt_coefficient_membership_witt_vector_valuation_filtration_2 p K n x c (g.coeff k)) → g.eval θ = 0 →
    u * ((derivative g).eval θ).coeff 0 = 1 → witt_coefficient_membership_witt_vector_valuation_filtration_2 p K n x c (WittVector.teichmuller p (θ.coeff 0)) →
    witt_coefficient_membership_witt_vector_valuation_filtration_2 p K n x c (WittVector.teichmuller p u) → witt_coefficient_membership_witt_vector_valuation_filtration_2 p K n x c' θ

def polynomial_annihilation_bound : Prop := ∀ N M n k : ℕ, 0 < n → ∃ E k' : ℕ, E + k' ≤ G (N + M + n + k) ∧ 0 < E ∧
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K]
  [CharP K p] (η ζ Ω : Type) [Field Ω] [Algebra K Ω] (x : η → WittVector p Ω) (ε : Fin N → WittVector p Ω)
  (Z : Fin N → ζ → WittVector p Ω) (a : ζ → Fin (M + 1) → η) (R : computable_with_exp_bound K fun _ : ζ => n) (y : Ω),
    (∀ i, (action_2 ε i).coeff 0 ≠ 0) → (∀ j < N, ∃ l, (∏ i, (X - C (ε i))).coeff j = x l) →
    (∀ i w, ε i ^ M * Z i w = ∑ j, x (a w j) * ε i ^ (M - j)) → R ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 k → (∀ i, y = ev K _ (Z i) R) →
    (∑ i, action_2 ε i ^ E).coeff 0 ^ p ^ (n - 1) * y ∈ witt_filter_submodule p K n x k'

def exists_integer_polynomial_satisfying_two_properties : Prop := ∀ N E : ℕ, ∃ τ : MvPolynomial (Fin N) ℤ, main_estimates_and_descent (G (N + E)) τ ∧ tau_represents_power_sum E τ

def algebra_extension_with_polynomial : Prop := ∀ (γ σ ν ζ φ : Type) [Fintype ζ] [Fintype φ] (𝒜 : auxiliary_decomposition_data_height_bound_specialization γ (σ ⊕ ν) ζ φ) (M g : ℕ)
  (τ : MvPolynomial (Fin 𝒜.W.natDegree) ℤ), M + card ζ + card φ ≤ g → is_good_parameter g 𝒜 → main_estimates_and_descent g τ →
    ∃ ℬ, is_good_parameter (G g) ℬ ∧ hasse_deriv_lift_condition 𝒜 M τ ℬ

def ideal_membership_transfer_teichmuller_lift_construction : Prop := ∀ N M n k : ℕ, 0 < n → ∃ E k' : ℕ, E + k' ≤ G (N + M + n + k) ∧ 0 < E ∧ k ≤ k' ∧
  ∀ (γ σ ν ζ φ : Type) (𝒜 : auxiliary_decomposition_data_height_bound_specialization γ (σ ⊕ ν) ζ φ) (I : Ideal (MvPolynomial γ ℤ)) τ ℬ, 𝒜.W.natDegree = N →
    (∀ f, (𝒜.β f).natDegree ≤ M ∧ ∀ i, (𝒜.z f i).natDegree ≤ M) → 𝒜.minimal_polynomial_condition_valuation_derivation_framework I → tau_represents_power_sum E τ → hasse_deriv_lift_condition 𝒜 M τ ℬ →
    ∀ (p : ℕ) [Fact p.Prime] (c : γ → WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) f Q₀, ideal_vanishes_at_point_diophantine_approximation_framework_2_2 I c → witt_vector_evaluation_condition 𝒜 p n k c f Q₀ →
      ∃ R' ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 k', ℬ.witt_vector_height_bounds p n c f Q₀ R'

def property_transfer_to_algebra_teichmuller_lift_construction_2 : Prop := ∀ (γ σ ν ζ φ : Type) (𝒜 : auxiliary_decomposition_data_height_bound_specialization γ (σ ⊕ ν) ζ φ) (I : Ideal (MvPolynomial γ ℤ))
  (M E : ℕ) τ ℬ (d e : ℕ) (δ C r ρ : ℝ), 0 < E → 𝒜.minimal_polynomial_condition_valuation_derivation_framework I → tau_represents_power_sum E τ → hasse_deriv_lift_condition 𝒜 M τ ℬ →
    main_estimate_condition ℬ I d e δ C r ρ → main_estimate_condition 𝒜 I d e δ C r ρ
end Covers

open MvPolynomial

def perturbation_approximation_property_teichmuller_lift_construction : Prop := ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : auxiliary_structure_system_frame γ s Φ B)
  (I : Ideal (MvPolynomial γ ℤ)) (g : ℕ), implicit_function_property 𝓜 I → nondegeneracy_property 𝓜 I → system_size_bound g 𝓜 → ∃ N ≤ G g,
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n t : ℕ)
    (c : γ → WittVector p K), 0 < n → ideal_vanishes_at_point_diophantine_approximation_framework_2_2 I c → ∃ ρ : main_hypothesis_structure_valuation_geometric_conditions_2 p Φ (computable_with_exp_bound (witt_mv_polynomial K n Φ) fun _ : Fin s => n),
      (∀ f, ∀ j < n, ((ρ f).coeff j).coeff 0 = 0 ∧ ∀ J, ((ρ f).coeff j).coeff J ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 (N * dual_vector_sum_formula p 1 J)) ∧
      ∀ (A : Type) [CommRing A] [Algebra K A] (T ε : main_hypothesis_structure_valuation_geometric_conditions_2 p (Fin s) A) (Θ : WittVector p A) (v : main_hypothesis_structure_valuation_geometric_conditions_2 p Φ A),
        solution_triple_condition_graded_valuation_witt_vectors 𝓜 (fun g => WittVector.map (algebraMap K A) (c g)) T Θ v →
        (∀ J : grid_index_type fun _ : Fin s => n, t ≤ dual_vector_sum_formula p 1 J → ev K _ ε (monomial J 1) = 0) →
        ∃ (tiling_type : WittVector p A) (v' : main_hypothesis_structure_valuation_geometric_conditions_2 p Φ A),
          solution_triple_condition_graded_valuation_witt_vectors 𝓜 (fun g => WittVector.map (algebraMap K A) (c g)) (T + ε) tiling_type v' ∧ ∀ f, equation_index_type n (v' f) (v f *
            (1 + WittVector.map (eval₂Hom (ev K _ v).toRingHom fun x => (ε x.1.1).coeff x.1.2) (ρ f)))

def derivative_membership_extension : Prop := ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : auxiliary_structure_system_frame γ s Φ B)
  (I : Ideal (MvPolynomial γ ℤ)) (g : ℕ), implicit_function_property 𝓜 I → nondegeneracy_property 𝓜 I → system_size_bound g 𝓜 →
  ∀ n t : ℕ, 0 < n → ∃ D' ≤ G (g + n + t), ∀ (p : ℕ) [Fact p.Prime]
    (c : γ → WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)), ideal_vanishes_at_point_diophantine_approximation_framework_2_2 I c → ∀ (κ : combinatorial_data_structure Φ B s) (l E k : ℕ) Q R,
    R ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 k → κ.witt_vector_height_bounds 𝓜 l E p n c Q R → ∀ J, dual_vector_sum_formula p 1 J ≤ t →
      ∃ R', R' ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 (k + D' : ℕ) ∧ κ.witt_vector_height_bounds 𝓜 l (E + D') p n c (D p _ J Q) R'

def polynomial_decomposition_bound : Prop := ∀ s n k : ℕ, 0 < n → ∃ e ≤ G (s + n + k), ∀ (p : ℕ) [Fact p.Prime], e < p →
  ∀ (K : Type) [Field K] [CharP K p] [Infinite K] (Q : witt_mv_polynomial K n (Fin s)), Q ≠ 0 → Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 k →
    ∃ (m : ℕ) (J : Fin m → grid_index_type fun _ : Fin s => n) (A : Fin m → witt_mv_polynomial K n (Fin s)) (h : MvPolynomial (Fin s) K),
      h ≠ 0 ∧ h.totalDegree ≤ e ∧ map_stab p _ K h = ∑ i, A i * D p K (J i) Q ∧
      ∀ i, dual_vector_sum_formula p 1 (J i) ≤ (2 * (s + 1) * n : ℕ) ∧ A i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 e

def uniform_decomposition_with_transfer : Prop := ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : auxiliary_structure_system_frame γ s Φ B)
  (I : Ideal (MvPolynomial γ ℤ)) (g : ℕ), implicit_function_property 𝓜 I → nondegeneracy_property 𝓜 I → system_size_bound g 𝓜 →
  ∀ n : ℕ, 0 < n → ∃ D' ≤ G (g + n), ∀ k a : ℕ, ∃ e ≤ G (g + n + k + a), ∀ (p : ℕ) [Fact p.Prime], e < p →
    ∀ c : γ → WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p), ideal_vanishes_at_point_diophantine_approximation_framework_2_2 I c → ∀ Q₀ : witt_mv_polynomial (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n (Fin s), Q₀ ≠ 0 →
    Q₀ ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 k → ∃ (m : ℕ) (Q A : Fin m → witt_mv_polynomial (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n (Fin s))
      (h : MvPolynomial (Fin s) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)), h ≠ 0 ∧ h.totalDegree ≤ e ∧ map_stab p _ _ h = ∑ i, A i * Q i ∧
      ∀ i, A i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 e ∧ ∀ (κ : combinatorial_data_structure Φ B s) (l E : ℕ) R₀, R₀ ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 k → κ.witt_vector_height_bounds 𝓜 l E p n c Q₀ R₀ →
        ∃ R, R ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 e ∧ combinatorial_data_structure.witt_vector_height_bounds 𝓜 { κ with N := a * κ.N } (a * l) (a * E + D') p n c (Q i) R

def algebra_extension_existence : Prop := ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : auxiliary_structure_system_frame γ s Φ B)
  (g₀ : ℕ), system_size_bound g₀ 𝓜 → ∃ g ρ : ℕ, g + ρ ≤ G g₀ ∧ ∀ I : Ideal (MvPolynomial γ ℤ), implicit_function_property 𝓜 I →
    ∀ (Λ : Type) [CommRing Λ] (c : γ → Λ), ideal_vanishes_at_point_diophantine_approximation_framework_2_2 I c →
    ∃ (𝒜 : Type) (_ : CommRing 𝒜) (_ : Algebra Λ 𝒜) (M : jacobian_data_structure Λ 𝒜 s g ρ Φ B), specialization_property_height_bound_assembly 𝓜 c M

def bounded_coefficient_property_teichmuller_lift_construction (g : ℕ) {Φ B : Type} {s : ℕ} (κ : combinatorial_data_structure Φ B s) : Prop := (∀ i, (κ.e i).natAbs ≤ g) ∧ κ.ε + κ.N ≤ g

def main_construction_property_teichmuller_lift_construction : Prop := ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : auxiliary_structure_system_frame γ s Φ B)
  (φ : Type) [Fintype φ] (κ : φ → combinatorial_data_structure Φ B s) (l D g : ℕ), system_size_bound g 𝓜 → l + D + card φ ≤ g →
  (∀ f, bounded_coefficient_property_teichmuller_lift_construction g (κ f)) → ∃ 𝒜 : auxiliary_decomposition_data_height_bound_specialization γ (Fin s ⊕ Bool) (tower_data_probabilistic_independence_bounds Φ s) φ, is_good_parameter (G g) 𝒜 ∧
    (∀ I, implicit_function_property 𝓜 I → 𝒜.minimal_polynomial_condition_valuation_derivation_framework I) ∧
    (∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (c : γ → WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (f : φ) Q R,
      (κ f).witt_vector_height_bounds 𝓜 l D p n c Q R → 𝒜.witt_vector_height_bounds p n c f Q R) ∧
    ∀ (F : Type) [Field F] (c : γ → F) (t : Fin s → F) (ϑ : F) (v : Φ → F) (u : Bool → Fˣ),
      ring_hom_from_pq c t 𝓜.dl ≠ 0 → poly_eval_via_split_hom c t ϑ 𝓜.W = 0 → (∀ f, ring_hom_from_pq c t 𝓜.dl * v f = poly_eval_via_split_hom c t ϑ (𝓜.el f)) →
      let x : Fin s ⊕ Bool → F := Sum.elim t fun j => u j
      ring_hom_from_pq c x 𝒜.D ≠ 0 ∧ poly_eval_via_split_hom c x ϑ 𝒜.W = 0 ∧
        (∀ f i, poly_eval_via_split_hom c x ϑ (𝒜.z f i) / ring_hom_from_pq c x 𝒜.D = (κ f).sub_fin_succ 𝓜 v u i) ∧
        ∀ f, poly_eval_via_split_hom c x ϑ (𝒜.β f) / ring_hom_from_pq c x 𝒜.D = (κ f).defect_term 𝓜 l D v u

def finite_cardinality_bound_teichmuller_lift_construction : Prop := ∀ (Φ B : Type) [Fintype Φ] [Fintype B] (s g : ℕ), s + card Φ + card B ≤ g →
  {κ : combinatorial_data_structure Φ B s | bounded_coefficient_property_teichmuller_lift_construction g κ}.Finite ∧ {κ : combinatorial_data_structure Φ B s | bounded_coefficient_property_teichmuller_lift_construction g κ}.ncard ≤ G g

def ideal_decomposition_bound : Prop := ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : auxiliary_structure_system_frame γ s Φ B) (g : ℕ),
  0 < s → system_size_bound g 𝓜 → ∃ D c : ℕ, D + c ≤ G g ∧ ∀ l : ℕ, ∃ n W k : ℕ, n + W + k ≤ G (g + l) ∧ 0 < n ∧
    ∀ (A : ℕ) (I : Ideal (MvPolynomial γ ℤ)), implicit_function_property 𝓜 I →
      ideal_witt_vector_condition 𝓜 I {κ | κ.valid_configuration l c W A} l D n k (max k A)

def height_bound_over_number_fields_teichmuller_lift_construction : Prop :=
  ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : auxiliary_structure_system_frame γ s Φ B) (I : Ideal (MvPolynomial γ ℤ))
    (n k g : ℕ) (C : ℝ), implicit_function_property 𝓜 I → nondegeneracy_property 𝓜 I → system_size_bound g 𝓜 → 0 < n → n + k ≤ g → C ≤ g →
    ∃ e ≤ G g, ∀ (𝒞 : Set (combinatorial_data_structure Φ B s)) (l D p₀ d g' : ℕ) (C' r : ℝ), g + l + D + p₀ + d ≤ g' → C' ≤ g' →
    1 ≤ g' * r → (∀ κ ∈ 𝒞, bounded_coefficient_property_teichmuller_lift_construction g' κ) → ideal_witt_vector_condition 𝓜 I 𝒞 l D n k p₀ → ∃ ρ : ℝ, 1 ≤ G g' * ρ ∧
      ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
        ∀ (J : ℝ) (c : γ → F) (t : Fin s → F) (ϑ : F) (v : Φ → F) (u : Bool → Fˣ)
          (a : InfinitePlace F → combinatorial_data_structure Φ B s) (b : FinitePlace F → combinatorial_data_structure Φ B s),
          1 + Real.log |(discr F : ℝ)| ≤ ρ * J → ideal_vanishes_at_point_diophantine_approximation_framework_2_2 I c → (∀ g, ht (c g) ≤ ρ * J) → ht ϑ ≤ C * J →
          (∀ f, ht (v f) ≤ C * J) → (∀ j, ht (u j : F) ≤ C' * J) → ring_hom_from_pq c t 𝓜.dl ≠ 0 → poly_eval_via_split_hom c t ϑ 𝓜.W = 0 →
          (∀ f, ring_hom_from_pq c t 𝓜.dl * v f = poly_eval_via_split_hom c t ϑ (𝓜.el f)) →
          (∀ w, a w ∈ 𝒞 ∧ ∀ i, w ((a w).sub_fin_succ 𝓜 v u i) ≤ 1) → (∀ w, b w ∈ 𝒞 ∧ ∀ i, w ((b w).sub_fin_succ 𝓜 v u i) ≤ 1) →
          d * J ≤ logarithmic_height_sum_diophantine_approximation_framework_2 (fun κ : combinatorial_data_structure Φ B s => κ.defect_term 𝓜 l D v u) a b → height_bound_exists_diophantine_approximation_framework_2 e (r * J) t

def witt_vector_root_bound : Prop := ∀ G G', level_relation 1 G G' → teichmuller_lift_property_teichmuller_lift_construction G'
def lift_preserves_teichmuller_lift_construction_2 : Prop := ∀ G G', Lift G G' → teichmuller_lift_property_teichmuller_lift_construction G → polynomial_annihilation_bound G'
def companion_matrix_valuation : Prop := ∀ G G', level_relation 1 G G' → exists_integer_polynomial_satisfying_two_properties G'
def valuation_growth_transfer : Prop := ∀ G G', Lift G G' → algebra_extension_with_polynomial G'
def lift_preserves_teichmuller_lift_construction_4 : Prop := filtration_transfer_main → ∀ G G', Lift G G' → polynomial_annihilation_bound G → ideal_membership_transfer_teichmuller_lift_construction G'
def integrality_degree_monotone : Prop := property_transfer_to_algebra_teichmuller_lift_construction_2 → ∀ G G', Lift G G' → exists_integer_polynomial_satisfying_two_properties G → algebra_extension_with_polynomial G →
  ideal_membership_transfer_teichmuller_lift_construction G → existence_of_rho_teichmuller_lift_construction G (· = 1) → existence_of_rho_teichmuller_lift_construction G' fun _ => True
def hensel_lift_degree_bounds : Prop := ode_fixed_point_lipschitz → root_existence_lift → ∀ G G', Lift G G' → perturbation_approximation_property_teichmuller_lift_construction G'
def iterate_growth_bound : Prop := evaluation_extension_property_graded_valuation_witt_vectors → ∀ G G', Lift G G' → perturbation_approximation_property_teichmuller_lift_construction G → derivative_membership_extension G'
def hilbert_nullstellensatz_growth : Prop := evaluation_extension_property_graded_valuation_witt_vectors → ∀ G G', level_relation 1 G G' → polynomial_decomposition_bound G'
def iterate_growth_lower_bounds : Prop := ∀ G G', Lift G G' → derivative_membership_extension G → polynomial_decomposition_bound G → uniform_decomposition_with_transfer G'
def degree_bound_table_construction : Prop := ∀ G G', Lift G G' → algebra_extension_existence G'
def polynomial_height_degree_bounds : Prop := ∀ G G', Lift G G' → main_construction_property_teichmuller_lift_construction G'
def bounded_state_cardinality : Prop := ∀ G G', Lift G G' → finite_cardinality_bound_teichmuller_lift_construction G'
def conditional_lift_preserves_property_b_teichmuller_lift_construction_2 : Prop := Witt_vector_congruence_transfer → (∀ (p : ℕ) [Fact p.Prime], height_bound_implications.subalgebra_extension_existence.main_wit_existence_statement p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) →
  ∀ G G', Lift G G' → algebra_extension_existence G → ideal_decomposition_bound G'
def iterate_bound_monotonicity : Prop := ∀ G G', Lift G G' → uniform_decomposition_with_transfer G → main_construction_property_teichmuller_lift_construction G → finite_cardinality_bound_teichmuller_lift_construction G →
  (existence_of_rho_teichmuller_lift_construction G fun _ => True) → height_bound_over_number_fields_teichmuller_lift_construction G'
def conditional_lift_preserves_property_d_teichmuller_lift_construction_2 : Prop := flat_index_bound_existence → ∀ G G', Lift G G' → ideal_decomposition_bound G → height_bound_over_number_fields_teichmuller_lift_construction G →
  main_bounding_property G'

end bounded_height_framework.V.algebraic_independence_bounding.matrix_word_data
