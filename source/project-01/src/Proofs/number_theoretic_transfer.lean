import Proofs.lie_ideal_theta_series
import Proofs.bounded_coeff_degree_bounds
import Proofs.gaussian_sum_divisibility
import Proofs.analytic_chart_transfer
import Proofs.diophantine_lie_ideal_bounds
import Proofs.diophantine_lie_approximation
import Proofs.theta_series_modular_2
set_option autoImplicit false
noncomputable section
namespace matrix_quadratic_form_bounds.number_theoretic_transfer
open Matrix Complex
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (upper_triangle_function sym product_formula_admissible approximation_structure_probabilistic_independence_bounds good_set_conditions)
open matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds (over_element_in_subring integral_closure_with_rationals kernel_sub val eval_ring_hom_transcendence_valuation_bounds_3 cone_data_transcendence_cone_existence separates_points_by_algebra_maps truncation_cone_approximation)
open matrix_quadratic_form_bounds.matrix_bound_from_data (field_structure_def closure_under_ops_analytic_closure_operations bounded_growth_embeddings)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g M m : ℕ}

def local_data_structure_local_embedding_approximation_2 (a : finite_index_full_lattice g) (c : extended_index_type_sieve_bilinear_intersection_axioms g M) : Prop := ∀ i, (2 * M : ℤ) ∣ 4 * ((c i : ℕ) : ℤ) - M * a i
def covering_set_property (T : Finset (extended_index_type_sieve_bilinear_intersection_axioms g M)) : Prop := T.card = 4 ^ g ∧ ∀ a : finite_index_full_lattice g, ∃ c ∈ T, local_data_structure_local_embedding_approximation_2 a c
def bounded_truncation_existence (g M : ℕ) : Prop := ∃ c : ℕ, ∀ (τ : valuation_ring_structure g) k η, closure_under_ops_analytic_closure_operations M k τ → bounded_growth_embeddings M k τ η →
  ∃ N, matrix_bound_from_data.low_rank_decomposition_circuit_complexity_encoding_3 τ N ∧ (N : ℝ) ≤ (Module.finrank ℚ k + η + 2) ^ c
def growth_parameters (g M : ℕ) : Prop :=
  16 ∣ M ∧ (∃ 𝒯, filtration_pair g M 𝒯 ∧ ∀ T, T ∈ 𝒯 ↔ covering_set_property T) ∧ galois_conjugation_condition g M ∧ bounded_truncation_existence g M
structure index_data_structure (g M m : ℕ) where
  (z ζ χ χ' : Fin m)
  (u u' ρ ρ' : extended_index_type_sieve_bilinear_intersection_axioms g M → Fin m)
abbrev adic_completion_fundamentals (g M : ℕ) := (Finset (extended_index_type_sieve_bilinear_intersection_axioms g M) × extended_index_type_sieve_bilinear_intersection_axioms g M) ⊕ (Finset (extended_index_type_sieve_bilinear_intersection_axioms g M) × (extended_index_type_sieve_bilinear_intersection_axioms g M → ℕ) × extended_index_type_sieve_bilinear_intersection_axioms g M)
def Is {F : Type} [CommRing F] (I : index_data_structure g M m) (X : ℕ) (ξ : Fin m → F) : adic_completion_fundamentals g M → Prop
  | .inl (T, c₁) => covering_set_property T ∧ ξ I.χ * ∏ c ∈ T, ξ (I.u c) = 1 ∧ ξ I.χ' * ∏ c ∈ T, ξ (I.u' c) = 1 ∧
      ξ I.z = ξ (I.u c₁) - ξ (I.u' c₁) ∧ ∀ c, ξ (I.u c) - ξ (I.u' c) = ξ I.z * ξ (I.ρ c)
  | .inr (Z, a, c₁) => c₁ ∉ Z ∧ 0 < a c₁ ∧ (∀ c, a c ≤ X) ∧ ξ I.z = ξ (I.u c₁) ∧ (∀ c, ξ (I.u' c) = ξ (I.u c)) ∧
      (∀ c ∈ Z, ξ (I.u c) = 0) ∧
      (∀ c ∉ Z, ξ (I.u c) ^ a c₁ = ξ I.z ^ a c * ξ (I.ρ c) ∧ ξ (I.ρ c) * ξ (I.ρ' c) = 1) ∧
      (∃ T, covering_set_property T ∧ Disjoint T Z) ∧ ∃ b : finite_index_full_lattice g, ∀ c, local_data_structure_local_embedding_approximation_2 b c → c ∈ Z ∨ 0 < a c
def tale_point_data (I : index_data_structure g M m) (c₀ : extended_index_type_sieve_bilinear_intersection_axioms g M) (τ τ' : valuation_ring_structure g) (ξ : Fin m → ℂ) : Prop :=
  τ ∈ symm_implies g ∧ τ' ∈ symm_implies g ∧ rational_theta_series M τ c₀ ≠ 0 ∧ rational_theta_series M τ' c₀ ≠ 0 ∧ ξ I.ζ = ex (1 / (8 * M ^ 2)) ∧
    ∀ c, ξ (I.u c) = boltzmann_factor M c₀ τ c ∧ ξ (I.u' c) = boltzmann_factor M c₀ τ' c
def unit_is_type_fn (l : ℕ) (c₀ : extended_index_type_sieve_bilinear_intersection_axioms g M) (τ : valuation_ring_structure g) (a : finite_index_full_lattice g) : ℂ := theta_function_evaluation_at_scaled_point (2 * l) τ a / rational_theta_series M τ c₀
def matrix_entries_regulated (N : ℕ) (a : real_matrix g ℤ) : Prop := approx_mod_integer N a 1 ∨ approx_mod_integer N a (-1)

section
variable {F : Type} [Field F] (l : ℕ) (v v' : indexed_function g ℤ) (ω z : F) (U U' : finite_index_full_lattice g → F) (O : ValuationSubring F)
def root_coefficient_relations (a : real_matrix g ℤ) : Prop := ∃ k : ℕ, ∀ x, O.valuation (U x - ω ^ k * U' (a *ᵥ x)) < 1
def combined_approximation_property_number_theoretic_transfer : Prop := ∃ γ : multiplicative_submultiplicative g, matrix_entries_regulated 32 γ.1 ∧ root_coefficient_relations ω U U' O γ.1
def matrix_commutator_condition (N : real_matrix g ℤ) : Prop := derivation_structure_standard_etale_charts l (Nᵀ * J (Fin g) ℤ + J (Fin g) ℤ * N) ∧ derivation_structure_standard_etale_charts l (commutator_kronecker N * v - v * commutator_kronecker N)
def quasi_norm_structure (a η : finite_index_full_lattice g) (D k : ℕ) : Prop :=
  0 < D ∧ O.valuation (U ((4 : ℤ) • a + (2 * l : ℤ) • η)) ^ D = O.valuation z ^ k
def packed_recurrence (N : real_matrix g ℤ) (s : ℤ) (a : finite_index_full_lattice g) (D k : ℕ) : Prop :=
  ∃ b t : ℤ, ¬ (l : ℤ) ∣ t ∧ t * (s * l ^ 2 * k - D * card_product_bound_T (N *ᵥ a) a) = D * l * b
def matroid_structure_entropy_decomposition_determinant_2 : adic_completion_fundamentals g M → Prop
  | .inl _ => ∃ γ : multiplicative_submultiplicative g, matrix_entries_regulated 32 γ.1 ∧ root_coefficient_relations ω U U' O γ.1 ∧ derivation_structure_standard_etale_charts l (kronecker_conjugation_matrix γ * v - v' * kronecker_conjugation_matrix γ)
  | .inr _ => ∃ N s, ¬ (l : ℤ) ∣ s ∧ matrix_commutator_condition l v N ∧ ∀ a, ∃ η D k, quasi_norm_structure l z U O a η D k ∧ packed_recurrence l N s a D k
def universal_condition : adic_completion_fundamentals g M → Prop
  | .inl _ => ∀ γ : multiplicative_submultiplicative g, matrix_entries_regulated 32 γ.1 → root_coefficient_relations ω U U' O γ.1 → derivation_structure_standard_etale_charts l (kronecker_conjugation_matrix γ * v - v' * kronecker_conjugation_matrix γ)
  | .inr _ => ∃ N s, ¬ (l : ℤ) ∣ s ∧ matrix_commutator_condition l v N ∧ ∀ a η D k, quasi_norm_structure l z U O a η D k → packed_recurrence l N s a D k
end
def valuation_ring_contraction (O : ValuationSubring ℂ) (σ : ℂ ≃+* ℂ) : Prop :=
  ∀ a, IsAlgebraic ℚ a → a ∈ O → O.valuation (σ a - a) < 1

section
variable {n : ℕ} {L : Type} [Field L] [CharZero L]
structure field_data (g : ℕ) (L : Type) [Field L] where
  ζ : ℤ → L
  (U U' : finite_index_full_lattice g → L)
  j : L →+* ℂ
  (τ τ' : valuation_ring_structure g)
structure field_data.density_condition_good_points_density (G : field_data g L) (I : index_data_structure g M m) (c₀ : extended_index_type_sieve_bilinear_intersection_axioms g M) (l : ℕ) (ξ : Fin m → L) : Prop where
  loc : tale_point_data I c₀ G.τ G.τ' fun i => G.j (ξ i)
  root : ∀ k, G.j (G.ζ k) = complex_exponential_at_rational (2 * l) k
  sys : ∀ a, G.j (G.U a) = unit_is_type_fn l c₀ G.τ a ∧ G.j (G.U' a) = unit_is_type_fn l c₀ G.τ' a
def field_data.embedding_conditions (G : field_data g L) (c₀ : extended_index_type_sieve_bilinear_intersection_axioms g M) (l : ℕ) (φ : L → ℂ) (τ τ' : valuation_ring_structure g) : Prop :=
  (∀ k, φ (G.ζ k) = complex_exponential_at_rational (2 * l) k) ∧ ∀ a, φ (G.U a) = unit_is_type_fn l c₀ τ a ∧ φ (G.U' a) = unit_is_type_fn l c₀ τ' a
def field_data.K (G : field_data g L) (T : Fin (n + 1) → L) (ξ : Fin m → L) : IntermediateField (kernel_sub T) L :=
  IntermediateField.adjoin (kernel_sub T) (Set.range ξ ∪ Set.range G.ζ ∪ Set.range G.U ∪ Set.range G.U')
def project_x {K : Type} [Field K] [Algebra K L] (E : IntermediateField K L) (σ : L ≃ₐ[K] L) : E →ₐ[K] L :=
  σ.toAlgHom.comp E.val
def prime_subgroup {K : Type} [Field K] [Algebra K L] (O : ValuationSubring L) (σ : L ≃ₐ[K] L) : ValuationSubring L :=
  O.comap (σ : L →+* L)
def bounded_prime_ideal (T : Fin (n + 1) → L) (E : IntermediateField (kernel_sub T) L) (ev : integral_closure_with_rationals T →+* ℂ) (w : ValuationSubring ℂ)
    (O : ValuationSubring L) : Prop :=
  ∀ a ∈ over_element_in_subring T, a ∈ E → O.valuation a < 1 → w.valuation (val ev a) < 1
structure enriched_data (I : index_data_structure g M m) (c₀ : extended_index_type_sieve_bilinear_intersection_axioms g M) (t : adic_completion_fundamentals g M) (τ τ' : valuation_ring_structure g) (S : Fin m → ℂ) (X Z : ℕ)
    (T : Fin (n + 1) → L) (ξ : Fin m → L) (ev : integral_closure_with_rationals T →+* ℂ) (N : ℕ) : Prop where
  two : 2 ≤ X
  mod : cone_data_transcendence_cone_existence S X Z T ξ ev N
  div : ∃ Q : MvPolynomial (Fin m) ℤ, linear_recurrence_and_polynomial_bounds.T_structure Q X (2 ^ X) ∧ T 0 = ξ I.z * MvPolynomial.aeval ξ Q
  loc : tale_point_data I c₀ τ τ' S
  ty : Is I X ξ t
def card_fin_func_bound (w : Fin (n + 1) → ℂ) : Option (Fin n) → ℂ := fun o => w ((finSuccEquiv n).symm o)
def rename_polynomial_with_factor (J : MvPolynomial (Fin (n + 1)) ℤ) : MvPolynomial (Option (Fin n)) ℤ :=
  MvPolynomial.rename (finSuccEquiv n) (MvPolynomial.X 0 * J)
abbrev spectral_decomposition_core (g n m : ℕ) := product_formula_admissible (g + g) (Option (Fin n)) (Fin m)
def analytic_one (q : approximation_structure_probabilistic_independence_bounds (g + g) (Fin m)) : valuation_ring_structure g := sym (extract_bool_block false q.1)
def two_nat_definable (q : approximation_structure_probabilistic_independence_bounds (g + g) (Fin m)) : valuation_ring_structure g := sym (extract_bool_block true q.1)
structure auxiliary_structure_for_height_bound (I : index_data_structure g M m) (c₀ : extended_index_type_sieve_bilinear_intersection_axioms g M) (T : Fin (n + 1) → L) (ξ : Fin m → L) (Y : ℕ)
    (J : MvPolynomial (Fin (n + 1)) ℤ) (S : Set (spectral_decomposition_core g n m)) (Γ : Subgroup (multiplicative_submultiplicative (g + g)))
    (ρ : Bool → Γ →* multiplicative_submultiplicative g) : Prop where
  nd : ¬ MvPolynomial.X 0 ∣ J
  size : size_bound_class Y (rename_polynomial_with_factor J)
  deg : J.totalDegree ≤ Y
  val_compatibility : good_set_conditions (int_to_complex_polynomial (rename_polynomial_with_factor J)) S Γ
  hs : ∀ p ∈ S, p.2.1 ∈ good_uniformization_hypotheses.transcendence_flatness_framework (g + g)
  r_equivariance_under_sl2z : ∀ γ : Γ, ∀ p ∈ S, analytic_one (good_uniformization_hypotheses.fiber_action_on_point γ.1 p.2) = H_det_one (ρ false γ).1 (analytic_one p.2) ∧
    two_nat_definable (good_uniformization_hypotheses.fiber_action_on_point γ.1 p.2) = H_det_one (ρ true γ).1 (two_nat_definable p.2)
  conn : IsConnected S
  main_existence_theorem_homogeneous_approximation_4 : partition_block S Γ ρ
  four : ∀ γ ∈ Γ, approx_mod_integer 4 γ.1 1
  st : ∀ j γ, ρ j γ ∈ stab_u g M ∧ approx_mod_integer 4 (ρ j γ).1 1
  bounded_cover : bounded_finite_cover_by_subgroup Y S Γ
  matrix_factorization_consequence : ∀ p ∈ S, tale_point_data I c₀ (analytic_one p.2) (two_nat_definable p.2) p.2.2 ∧ ∃ φ : integral_closure_with_rationals T →+* ℂ,
    p.1 = card_fin_func_bound (fun i => val φ (T i)) ∧ ∀ i, p.2.2 i = val φ (ξ i)
  sep : ∀ (σ : L ≃ₐ[kernel_sub T] L) i, σ (ξ i) ≠ ξ i → ∃ b ∈ integral_closure_with_rationals T, ∃ k : ℕ, (σ (ξ i) - ξ i) * b = (T 0 * eval_ring_hom_transcendence_valuation_bounds_3 T J) ^ k
end

def covering_set_existence_property : Prop := ∀ g, chain_threshold_structure fun M => ∃ 𝒯, filtration_pair g M 𝒯 ∧ ∀ T, T ∈ 𝒯 ↔ covering_set_property T
def log_height_upper_bound_number_theoretic_transfer : Prop := ∀ g, chain_threshold_structure fun M => ∃ A B : ℕ, ∀ (τ : valuation_ring_structure g) (k : field_structure_def) [NumberField k] (c₀ : extended_index_type_sieve_bilinear_intersection_axioms g M) (y : extended_index_type_sieve_bilinear_intersection_axioms g M → k),
  closure_under_ops_analytic_closure_operations M k τ → rational_theta_series M τ c₀ ≠ 0 → (∀ c, (y c : ℂ) = boltzmann_factor M c₀ τ c) →
    Height.logHeight y ≤ A * (Module.finrank ℚ k : ℝ) ^ B * (1 + Real.log |(NumberField.discr k : ℝ)|)
def prime_sum_vs_height_bound : Prop := ∀ g M, growth_parameters g M → ∃ c : ℕ, ∀ (τ : valuation_ring_structure g) (k : field_structure_def) [NumberField k] (c₀ : extended_index_type_sieve_bilinear_intersection_axioms g M) (y : extended_index_type_sieve_bilinear_intersection_axioms g M → k)
  (𝔥 : Lie g) (N A P : ℕ) (𝒬 : Finset ℕ), closure_under_ops_analytic_closure_operations M k τ → rational_theta_series M τ c₀ ≠ 0 → (∀ c, (y c : ℂ) = boltzmann_factor M c₀ τ c) →
  lie_ideal_commutator_condition 𝔥 τ → is_dense_orbit_condition (𝔥 : Set (real_matrix g ℚ)) N → 2 ≤ P → 0 < A → A ≤ P → Module.finrank ℚ k ≤ P → N ≤ 2 ^ P →
  (∀ p ∈ 𝒬, p.Prime ∧ ¬ p ∣ M ∧ ∃ O σ, O.valuation (p : ℂ) < 1 ∧ valuation_ring_contraction O σ ∧ ∃ c, σ (y c) ≠ y c) →
  choice_admissibility τ (P ^ c) ∨ ∑ p ∈ 𝒬, Real.log p ≤ Height.logHeight y / A + P ^ c
def list_extension_existence : Prop := ∀ g M m, growth_parameters g M → ∃ c : ℕ, ∀ (I : index_data_structure g M m) (c₀ : extended_index_type_sieve_bilinear_intersection_axioms g M) (t : adic_completion_fundamentals g M) (τ τ' : valuation_ring_structure g)
  (k : field_structure_def) [NumberField k] (y : Fin m → k) (𝔥 : Lie g) (N P : ℕ) (v : indexed_function g ℤ) (v' : ℕ → indexed_function g ℤ) (𝒬 : Finset ℕ),
  tale_point_data I c₀ τ τ' (fun i => y i) → Is I P y t → y I.z ≠ 0 → lie_ideal_commutator_condition 𝔥 τ → projection_structure_step_filtration_projection 𝔥 N v → 2 ≤ P →
  Module.finrank ℚ k ≤ P → N ≤ 2 ^ P →
  (∀ p ∈ 𝒬, p.Prime ∧ p ≠ 2 ∧ ∃ w : ValuationSubring k, w.valuation (p : k) < 1 ∧ (∀ i, y i ∈ w) ∧
    w.valuation (y I.z) < 1 ∧ ∀ O : ValuationSubring ℂ, O.comap (algebraMap k ℂ) = w → ∀ l : ℕ, l.Prime → P < l →
      l ≠ p → universal_condition l v (v' l) (y I.ζ : ℂ) (y I.z : ℂ) (unit_is_type_fn l c₀ τ) (unit_is_type_fn l c₀ τ') O t) →
  choice_admissibility τ (P ^ c) ∨ ∑ p ∈ 𝒬, Real.log p ≤ Height.logHeight (fun o : Option (Fin m) => o.elim 1 y) / P + P ^ c
def theta_abelian_variety_heights : Prop := ∀ g M m n, growth_parameters g M → ∃ c : ℕ, ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L]
  (I : index_data_structure g M m) c₀ t τ τ' S X Z (T : Fin (n + 1) → L) ξ ev N (𝔥 : Lie g) N₀ v (K : ℕ),
  enriched_data I c₀ t τ τ' S X Z T ξ ev N → X ^ c ≤ Z → lie_ideal_commutator_condition 𝔥 τ → projection_structure_step_filtration_projection 𝔥 N₀ v → N₀ ≤ 2 ^ X →
  choice_admissibility τ (X ^ c) ∨ ∃ (J : MvPolynomial (Fin (n + 1)) ℤ) (sc_reaches_class : ℕ), ¬ MvPolynomial.X 0 ∣ J ∧ J.totalDegree ≤ X ^ c ∧
    0 < sc_reaches_class ∧ sc_reaches_class ≤ 2 ^ (X + K) ^ c ∧ ∀ l : ℕ, l.Prime → ¬ l ∣ sc_reaches_class → X ^ c < l →
    ∃ (G : field_data g L) (eval2_vanishing_specialized : integral_closure_with_rationals T →+* ℂ) (O : ValuationSubring L), enriched_data I c₀ t τ τ' S X Z T ξ eval2_vanishing_specialized N ∧
      G.density_condition_good_points_density I c₀ l ξ ∧ G.embedding_conditions c₀ l (val eval2_vanishing_specialized) τ τ' ∧ separates_points_by_algebra_maps T (G.K T ξ) (T 0 * MvPolynomial.aeval T J) ∧
      linear_recurrence_and_polynomial_bounds.Over (eval_ring_hom_transcendence_valuation_bounds_3 T) (MvPolynomial.X 0) O ∧
      (t.isLeft → ∀ σ : L ≃ₐ[kernel_sub T] L, O.valuation (σ (ξ I.z)) < 1 → combined_approximation_property_number_theoretic_transfer (ξ I.ζ) G.U G.U' (prime_subgroup O σ)) ∧
      ∀ v', ∃ B : Finset (G.K T ξ →ₐ[kernel_sub T] L), B.card * K ≤ c * Module.finrank (kernel_sub T) (G.K T ξ) ∧ truncation_cone_approximation O B ∧
        ∀ σ : L ≃ₐ[kernel_sub T] L, O.valuation (σ (ξ I.z)) < 1 →
          matroid_structure_entropy_decomposition_determinant_2 l v v' (ξ I.ζ) (ξ I.z) G.U G.U' (prime_subgroup O σ) t → project_x (G.K T ξ) σ ∈ B
end matrix_quadratic_form_bounds.number_theoretic_transfer
