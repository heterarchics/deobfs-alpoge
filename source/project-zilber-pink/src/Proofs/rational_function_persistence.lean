module
public import Proofs.growth_hierarchy_axioms
public import Proofs.teichmuller_lift_construction

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.four_distinct_indices
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions NumberField Module diophantine_approximation_height_bounds bounded_height_framework.height_bound_implications.rational_point_def bounded_height_framework.V.number_field_p_adic_transfer bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.algebraic_independence_bounding.matrix_word_data
open bounded_height_framework.V.group_action_separation_structure
open bounded_height_framework.height_bound_monomial_system (log_house discr_log_bound_height_bound_monomial_system)
open entropy_decomposition_determinant.probabilistic_independence_bounds (positive_valuation_set)
open Fintype (card)
variable (a : ℕ) (G : ℕ → ℕ)

section Rational
open MvPolynomial

def witt_vector_coefficient_evaluation {p : ℕ} [Fact p.Prime] {n : ℕ} {ζ S : Type} [CommRing S] [Algebra (positive_valuation_set p) S] (β : WittVector p S)
    (R : main_hypotheses_bundle_automorphic_transfer_framework_2 (positive_valuation_set p) fun _ : ζ => n) (z : triplet_structure p ζ S) : S := β.coeff 0 ^ p ^ (n - 1) * ev (positive_valuation_set p) _ z R

def decomposition_existence_property {γ σ ν ζ φ : Type} (𝒜 : group_action_separation_structure γ (σ ⊕ ν) ζ φ) (p : ℕ) [Fact p.Prime] (n k e : ℕ)
    (c : γ → WittVector p (positive_valuation_set p)) : Prop :=
  ∃ (m : ℕ) (A : Fin m → main_hypotheses_bundle_automorphic_transfer_framework_2 (positive_valuation_set p) fun _ : σ => n) (R : Fin m → φ → main_hypotheses_bundle_automorphic_transfer_framework_2 (positive_valuation_set p) fun _ : ζ => n)
    (h : MvPolynomial σ (positive_valuation_set p)), h ≠ 0 ∧ h.totalDegree ≤ e ∧ (∀ i, A i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 k ∧ ∀ f, R i f ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 k) ∧
    ∀ (S : Type) [Field S] [IsAlgClosed S] [Algebra (positive_valuation_set p) S] (x : triplet_structure p (σ ⊕ ν) S) (Θ : WittVector p S)
      (β : φ → WittVector p S) (Z : φ → triplet_structure p ζ S), let c' := fun g => WittVector.map (algebraMap (positive_valuation_set p) S) (c g)
      (eval_at_derivation c' x 𝒜.D).coeff 0 ≠ 0 → poly_eval_via_split_hom c' x Θ 𝒜.W = 0 →
      (∀ f i, eval_at_derivation c' x 𝒜.D * Z f i = poly_eval_via_split_hom c' x Θ (𝒜.z f i)) →
      (∀ f, eval_at_derivation c' x 𝒜.D * β f = poly_eval_via_split_hom c' x Θ (𝒜.β f)) →
      ∃ q : Fin m → S, (∀ i f, q i = witt_vector_coefficient_evaluation (β f) (R i f) (Z f)) ∧
        ev (positive_valuation_set p) _ (fun l => x (.inl l)) (conjugate_tau p (fun _ : σ => n) _ h) =
          ∑ i, ev (positive_valuation_set p) _ (fun l => x (.inl l)) (A i) * q i

def inductive_decomposition_scheme (q : ℕ → Prop) : Prop :=
  ∀ (γ σ ν ζ φ : Type) [Fintype γ] [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ] (𝒜 : group_action_separation_structure γ (σ ⊕ ν) ζ φ)
    (I : Ideal (MvPolynomial γ ℤ)) (n k e d g Q : ℕ) (δ C r : ℝ), q 𝒜.W.natDegree → 0 < n → n + card σ + d ≤ a →
    𝒜.coordinate_complexity_bound I → (∀ (p : ℕ) [Fact p.Prime], k < p → ∀ c, ideal_vanishes_at_point_diophantine_approximation_framework_2_2 I c → decomposition_existence_property 𝒜 p n k e c) →
    k + e + card γ + card ν + card ζ + card φ ≤ g → is_good_parameter g 𝒜 → 1 ≤ g * δ → C ≤ g → 1 ≤ (Q + 1) * r →
      ∃ ρ : ℝ, 1 ≤ (Q + 2) ^ G g * ρ ∧ main_estimate_condition 𝒜 I d e δ C r ρ

def base_bound_hypothesis : Prop := ∀ (d : ℕ) (ι κ : Type) [Fintype ι] [Fintype κ] (n s y k : ℕ),
  d + card ι + card κ + n + s ≤ y → y ≤ k → 0 < n → number_field_smoothness d ι κ n s k ((k + 2) ^ G y) ((k + 2) ^ G y)

def main_persistence_hypothesis : Prop := ∀ (d : ℕ) (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ), 0 < n → 0 < k →
  ∃ ρ : ℝ, 1 ≤ (k + 2) ^ G (d + card ι + card κ + n + s) * ρ ∧
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
  ∀ (J : ℝ) (z : ι → 𝓞 F) (r : κ → MvPolynomial ι (𝓞 F)) (u : ℕ → ι) (g : ℕ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (M : ℤ),
    discr_log_bound_height_bound_monomial_system F ≤ ρ * J → (∀ l, log_house (z l) ≤ τ l * J ∧ τ l ≤ k) →
    (∀ i, (r i).totalDegree ≤ k ∧ (∀ a, log_house ((r i).coeff a) ≤ ρ * J) ∧ eval z (r i) = 0) →
    (∀ j < s, g j ≤ k ∧ 0 ≤ γ j ∧ γ j + 1 / k ≤ g j * (one_le_pow_2 (Algebra.norm ℤ (z (u j))) / J)) → M ≠ 0 → one_le_pow_2 M ≤ k * J →
    ∃ (p : ℕ) (_ : Fact p.Prime) (σ : Fin d → (𝓞 F →+* WittVector p (probabilistic_independence_bounds.positive_valuation_set p))), ¬ (p : ℤ) ∣ M ∧ k < p ∧
      (∀ x, ∏ i, σ i x = ((Algebra.norm ℤ x : ℤ) : WittVector p (probabilistic_independence_bounds.positive_valuation_set p))) ∧
      ∀ Q ∈ null (ι := ι × Fin d) (κ := κ × Fin d) (φ := Unit) p (probabilistic_independence_bounds.positive_valuation_set p) n k
        (fun q => eval₂ ((WittVector.map C).comp (σ q.2))
          (fun l => teichm_ller_lift p (fun _ : ι × Fin d => n) (probabilistic_independence_bounds.positive_valuation_set p) (l, q.2)) (r q.1))
        (fun q => τ q.1) γ (fun j _ => (∏ i, conjugate_tau p _ _ (X (u j, i))) ^ g j) s,
        ev (probabilistic_independence_bounds.positive_valuation_set p) (fun _ : ι × Fin d => n) (fun q => σ q.2 (z q.1)) Q = 0

def rational_function_persistence : Prop := ∀ (γ α β σ : Type) [Fintype γ] [Fintype α] [Fintype β] [Fintype σ]
  (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (u : α) (n k d b a' κ E g Q : ℕ)
  (r : ℝ), card σ + d ≤ a → 0 < n → n + k + d + b + a' + κ + E + card γ + card α + card β + card σ ≤ g → main_estimates_and_descent g den →
  (∀ l, main_estimates_and_descent g (num l)) → 1 ≤ (Q + 1) * r → ∃ ρ : ℝ, 1 ≤ (Q + 2) ^ G g * ρ ∧
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (J γ' : ℝ) (c : γ → 𝓞 F) z τ M,
    auxiliary_solution_data den num k ρ J c z τ M → 0 ≤ γ' → (d * γ' + 1) * J ≤ b * one_le_pow_2 (Algebra.norm ℤ (z (.inl u))) →
    (∀ (p : ℕ) [Fact p.Prime], k < p → ¬ (p : ℤ) ∣ M → ∀ s : 𝓞 F →+* WittVector p (probabilistic_independence_bounds.positive_valuation_set p),
      witt_denominator_power p _ n (β := β) (specialize (s ∘ c) den) ≠ 0 →
      submodule_approximation_condition_number_field_p_adic_transfer_2 p _ n (specialize (s ∘ c) den) (fun l => specialize (s ∘ c) (num l)) e u τ γ' b a' κ E k) →
    homogeneous_polynomial_vanishing_number_field_p_adic_transfer κ (r * J) fun i => z (.inl (e i))

def rational_function_persistence_variant : Prop := ∀ (γ α β σ : Type) [Fintype γ] [Fintype α] [Fintype β] [Fintype σ]
  (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (u : α) (n k d κ g Q : ℕ) (r : ℝ),
  card σ + d ≤ a → 0 < n → 0 < k → n + k + d + κ + card γ + card α + card β + card σ ≤ g → main_estimates_and_descent g den →
  (∀ l, main_estimates_and_descent g (num l)) → 1 ≤ (Q + 1) * r → ∃ ρ : ℝ, 1 ≤ (Q + 2) ^ G g * ρ ∧
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (J γ' : ℝ) (c : γ → 𝓞 F) z τ M,
    auxiliary_solution_data den num k ρ J c z τ M → 0 ≤ γ' → (d * γ' + 1 / k) * J ≤ one_le_pow_2 (Algebra.norm ℤ (z (.inl u))) →
    (∀ (p : ℕ) [Fact p.Prime], k < p → ¬ (p : ℤ) ∣ M → ∀ s : 𝓞 F →+* WittVector p (probabilistic_independence_bounds.positive_valuation_set p),
      decomposition_data_divisor_weight_renamings p _ n (specialize (s ∘ c) den) (fun l => specialize (s ∘ c) (num l)) e u τ γ' κ k) →
    homogeneous_polynomial_vanishing_number_field_p_adic_transfer κ (r * J) fun i => z (.inl (e i))

def input_hypothesis : Prop := ∀ (γ σ ν ζ φ : Type) [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ] [Nonempty φ]
  (𝒜 : group_action_separation_structure γ (σ ⊕ ν) ζ φ) (n k e g : ℕ) den cof num, 0 < n → 𝒜.W.natDegree = 1 → unit_criterion_property 𝒜 (n * k) e den cof num →
  n + k + e + card σ + card ν + card ζ + card φ ≤ g → is_good_parameter g 𝒜 → main_estimates_and_descent g den → main_estimates_and_descent g cof →
  (∀ l, main_estimates_and_descent g (num l)) → ∀ (p : ℕ) [Fact p.Prime] (c' : Option γ → WittVector p (probabilistic_independence_bounds.positive_valuation_set p))
    (c : γ → WittVector p (probabilistic_independence_bounds.positive_valuation_set p)), (∀ g, c' (some g) = c' none * c g) → decomposition_existence_property 𝒜 p n k e c →
    ∀ (τ : independent_pair_structure (σ ⊕ ν) φ ⊕ non_indep_bounded_is_small ζ φ → ℝ) (s s' : ℝ), 0 ≤ s → (∀ f, τ (.inl (independent_pair_structure.mk_n_pair f true)) ≤ s ∧
      τ (.inl (.inr (.inl (f, 2)))) ≤ s' ∧ ∀ i, τ (.inr (some (f, true, i))) ≤ s) →
    ∀ k'' ≥ G g, decomposition_data_divisor_weight_renamings p _ n (specialize c' den) (fun l => specialize c' (num l)) independent_pair_structure.embed_option_sigma (.inr (.inr 0)) τ
      (τ (.inl (.inr (.inr 1))) + s' + (n * k : ℕ) * s) e k''

def derivative_decomposition_number_field_approximation_and_witt_vectors : Prop := ∀ s n k : ℕ, s + n ≤ a → 0 < n → ∃ e ≤ G k, ∀ (p : ℕ) [Fact p.Prime], e < p →
  ∀ (K : Type) [Field K] [CharP K p] [Infinite K] (Q : local_chart_data_theta_series_lie_algebra K n (Fin s)), Q ≠ 0 → Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 k →
    ∃ (m : ℕ) (J : Fin m → spanning_communicator_condition fun _ : Fin s => n) (A : Fin m → local_chart_data_theta_series_lie_algebra K n (Fin s)) (h : MvPolynomial (Fin s) K),
      h ≠ 0 ∧ h.totalDegree ≤ e ∧ conjugate_tau p _ K h = ∑ i, A i * D p K (J i) Q ∧
      ∀ i, degree_2 p 1 (J i) ≤ (2 * (s + 1) * n : ℕ) ∧ A i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 e

end Rational

section Covers
open Polynomial

def teichmuller_lift_number_field_approximation_and_witt_vectors : Prop := ∀ N c n : ℕ, n ≤ a → ∃ c' ≤ G (N + c), ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K]
  [CharP K p]
  (η S : Type) [CommRing S] [Algebra K S] (x : η → WittVector p S) (g : (WittVector p S)[X]) (θ : WittVector p S)
  (u : S), g.natDegree ≤ N → (∀ k, witt_coefficient_membership_witt_vector_valuation_filtration_2 p K n x c (g.coeff k)) → g.eval θ = 0 →
    u * ((derivative g).eval θ).coeff 0 = 1 → witt_coefficient_membership_witt_vector_valuation_filtration_2 p K n x c (WittVector.teichmuller p (θ.coeff 0)) →
    witt_coefficient_membership_witt_vector_valuation_filtration_2 p K n x c (WittVector.teichmuller p u) → witt_coefficient_membership_witt_vector_valuation_filtration_2 p K n x c' θ

def product_evaluation_bound_number_field_approximation_and_witt_vectors : Prop := ∀ N M n k : ℕ, n ≤ a → 0 < n → ∃ E k' : ℕ, E + k' ≤ G (N + M + k) ∧ 0 < E ∧
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K]
  [CharP K p] (η ζ Ω : Type) [Field Ω] [Algebra K Ω] (x : η → WittVector p Ω) (ε : Fin N → WittVector p Ω)
  (Z : Fin N → ζ → WittVector p Ω) (b : ζ → Fin (M + 1) → η) (R : main_hypotheses_bundle_automorphic_transfer_framework_2 K fun _ : ζ => n),
    (∀ i, (action_2 ε i).coeff 0 ≠ 0) → (∀ j < N, ∃ l, (∏ i, (X - C (ε i))).coeff j = x l) →
    (∀ i w, ε i ^ M * Z i w = ∑ j, x (b w j) * ε i ^ (M - j)) → R ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 k →
    ∑ i, (action_2 ε i ^ E).coeff 0 ^ p ^ (n - 1) * ev K _ (Z i) R ∈ witt_filter_submodule p K n x k'

def ideal_persistence : Prop := ∀ N M n k : ℕ, n ≤ a → 0 < n → ∃ E k' : ℕ, E + k' ≤ G (N + M + k) ∧ 0 < E ∧ k ≤ k' ∧
  ∀ (γ σ ν ζ φ : Type) [Fintype φ] [Nonempty φ] (𝒜 : group_action_separation_structure γ (σ ⊕ ν) ζ φ) (I : Ideal (MvPolynomial γ ℤ)) τ ℬ,
    𝒜.W.natDegree = N → (∀ f, (𝒜.β f).natDegree ≤ M ∧ ∀ i, (𝒜.z f i).natDegree ≤ M) → 𝒜.coordinate_complexity_bound I → tau_represents_power_sum E τ →
    hasse_deriv_lift_condition 𝒜 M τ ℬ → ∀ (p : ℕ) [Fact p.Prime] (c : γ → WittVector p (positive_valuation_set p)) (e : ℕ), ideal_vanishes_at_point_diophantine_approximation_framework_2_2 I c →
      decomposition_existence_property 𝒜 p n k e c → decomposition_existence_property ℬ p n k' e c
end Covers

def torus_chart_compatibility (P : (ℕ → ℕ) → Prop) : Prop := ∀ a G G', matrix_reduction_relation a G G' → P G'

structure hypothesis_bundle_number_field_approximation_and_witt_vectors : Prop where
  height : torus_chart_compatibility height_bound_from_witness
  witt_vector_algebra_map : torus_chart_compatibility specialization_height_bound_teichmuller_lift_construction
  residue : torus_chart_compatibility approximate_divisibility
  short : torus_chart_compatibility matrix_nonsingular_approximation
  algebra : torus_chart_compatibility witt_coefficient_vanishing
  main_nonvanishing_estimate : torus_chart_compatibility witt_vector_transfer_teichmuller_lift_construction
  merge : torus_chart_compatibility existence_of_numerator_denominator_decomposition
  rho_def : torus_chart_compatibility degree_one_factorization_existence
  weights : torus_chart_compatibility exists_integer_polynomial_satisfying_two_properties
  base : torus_chart_compatibility algebra_extension_with_polynomial
  witt_lift_plus_teichmuller : torus_chart_compatibility perturbation_approximation_property_teichmuller_lift_construction
  input : torus_chart_compatibility input_hypothesis

def step_base_to_main : Prop := ∀ a G G', matrix_reduction_relation a G G' → base_bound_hypothesis G → main_persistence_hypothesis G'
def step_algebra_to_rational : Prop := ∀ a G G', matrix_reduction_relation a G G' → (∀ b Q, G (b + Q) ≤ (Q + 2) ^ G b) → main_persistence_hypothesis G →
  witt_coefficient_vanishing G → matrix_nonsingular_approximation G → specialization_height_bound_teichmuller_lift_construction G → rational_function_persistence a G'
def step_rational_variant : Prop := ∀ a G G', matrix_reduction_relation a G G' → witt_vector_transfer_teichmuller_lift_construction G → specialization_height_bound_teichmuller_lift_construction G → rational_function_persistence a G →
  rational_function_persistence_variant a G'
def step_input_to_final : Prop := ∀ a G G', matrix_reduction_relation a G G' → rational_function_persistence_variant a G → existence_of_numerator_denominator_decomposition G → degree_one_factorization_existence G →
  input_hypothesis G → specialization_height_bound_teichmuller_lift_construction G → height_bound_from_witness G → inductive_decomposition_scheme a G' (· = 1)
def step_teichmuller_lift : Prop := ∀ a G G', matrix_reduction_relation a G G' → teichmuller_lift_number_field_approximation_and_witt_vectors a G'
def graph_property_transfer_first_to_second_number_field_approximation_and_witt_vectors_3 : Prop := ∀ a G G', matrix_reduction_relation a G G' → teichmuller_lift_number_field_approximation_and_witt_vectors a G → product_evaluation_bound_number_field_approximation_and_witt_vectors a G'
def graph_property_transfer_second_to_third_number_field_approximation_and_witt_vectors_3 : Prop := ∀ a G G', matrix_reduction_relation a G G' → product_evaluation_bound_number_field_approximation_and_witt_vectors a G → ideal_persistence a G'
def graph_property_chain_with_triviality : Prop := transfer_of_height_bound → ∀ a G G', matrix_reduction_relation a G G' → exists_integer_polynomial_satisfying_two_properties G → algebra_extension_with_polynomial G →
  ideal_persistence a G → inductive_decomposition_scheme a G (· = 1) → inductive_decomposition_scheme a G' fun _ => True
def iterate_bound_on_shifted_value : Prop := ∀ a i b Q, (tower_growth_function_number_field_approximation_and_witt_vectors a)^[i + 1] (b + Q) ≤ (Q + 2) ^ (tower_growth_function_number_field_approximation_and_witt_vectors a)^[i + 1] b

end bounded_height_framework.V.four_distinct_indices
