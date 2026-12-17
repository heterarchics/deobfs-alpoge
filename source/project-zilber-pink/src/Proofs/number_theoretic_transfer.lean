import Proofs.lie_ideal_theta_series
import Proofs.bounded_coeff_degree_bounds
import Proofs.gaussian_sum_divisibility
import Proofs.analytic_chart_transfer
import Proofs.diophantine_lie_ideal_bounds
import Proofs.diophantine_lie_approximation
import Proofs.theta_series_modular
set_option autoImplicit false
noncomputable section
namespace matrix_quadratic_form_bounds.number_theoretic_transfer
open Matrix Complex
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (upper_triangle_function sym full_point approximation_structure_probabilistic_independence_bounds good_set_conditions)
open matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds (over_element_in_subring integral_closure_with_rationals kernel_sub val eval_ring_hom_transcendence_valuation_bounds_3 presentation_data_descent_data_frobenius_lifting good_element_structure_valuation_integral_closure_convergence truncation_cone_approximation)
open matrix_quadratic_form_bounds.gaussian_sum_period_domain (vector_field_and_frame_conditions monotone_predicate_le bounded_growth_embeddings)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g M m : ℕ}

def local_data_structure_local_embedding_approximation_2 (a : lie_algebra_basis_structure g) (c : separating_model_data g M) : Prop := ∀ i, (2 * M : ℤ) ∣ 4 * ((c i : ℕ) : ℤ) - M * a i
def covering_set_property (T : Finset (separating_model_data g M)) : Prop := T.card = 4 ^ g ∧ ∀ a : lie_algebra_basis_structure g, ∃ c ∈ T, local_data_structure_local_embedding_approximation_2 a c
def bounded_truncation_existence (g M : ℕ) : Prop := ∃ c : ℕ, ∀ (τ : triplet_structure g) k η, monotone_predicate_le M k τ → bounded_growth_embeddings M k τ η →
  ∃ N, gaussian_sum_period_domain.bound_predicate τ N ∧ (N : ℝ) ≤ (Module.finrank ℚ k + η + 2) ^ c
def OpSubgroupStructure (g M : ℕ) : Prop :=
  16 ∣ M ∧ (∃ 𝒯, filtration_pair g M 𝒯 ∧ ∀ T, T ∈ 𝒯 ↔ covering_set_property T) ∧ galois_conjugation_condition g M ∧ bounded_truncation_existence g M
structure index_data_structure (g M m : ℕ) where
  (z ζ χ χ' : Fin m)
  (u u' ρ ρ' : separating_model_data g M → Fin m)
abbrev weight_decomposition_data (g M : ℕ) := (Finset (separating_model_data g M) × separating_model_data g M) ⊕ (Finset (separating_model_data g M) × (separating_model_data g M → ℕ) × separating_model_data g M)
def Is {F : Type} [CommRing F] (I : index_data_structure g M m) (X : ℕ) (ξ : Fin m → F) : weight_decomposition_data g M → Prop
  | .inl (T, c₁) => covering_set_property T ∧ ξ I.χ * ∏ c ∈ T, ξ (I.u c) = 1 ∧ ξ I.χ' * ∏ c ∈ T, ξ (I.u' c) = 1 ∧
      ξ I.z = ξ (I.u c₁) - ξ (I.u' c₁) ∧ ∀ c, ξ (I.u c) - ξ (I.u' c) = ξ I.z * ξ (I.ρ c)
  | .inr (Z, a, c₁) => c₁ ∉ Z ∧ 0 < a c₁ ∧ (∀ c, a c ≤ X) ∧ ξ I.z = ξ (I.u c₁) ∧ (∀ c, ξ (I.u' c) = ξ (I.u c)) ∧
      (∀ c ∈ Z, ξ (I.u c) = 0) ∧
      (∀ c ∉ Z, ξ (I.u c) ^ a c₁ = ξ I.z ^ a c * ξ (I.ρ c) ∧ ξ (I.ρ c) * ξ (I.ρ' c) = 1) ∧
      (∃ T, covering_set_property T ∧ Disjoint T Z) ∧ ∃ b : lie_algebra_basis_structure g, ∀ c, local_data_structure_local_embedding_approximation_2 b c → c ∈ Z ∨ 0 < a c
def shift_le_x (I : index_data_structure g M m) (c₀ : separating_model_data g M) (τ τ' : triplet_structure g) (ξ : Fin m → ℂ) : Prop :=
  τ ∈ symm_implies g ∧ τ' ∈ symm_implies g ∧ rational_theta_series M τ c₀ ≠ 0 ∧ rational_theta_series M τ' c₀ ≠ 0 ∧ ξ I.ζ = ex (1 / (8 * M ^ 2)) ∧
    ∀ c, ξ (I.u c) = growth_factor_growth_sequence_moments M c₀ τ c ∧ ξ (I.u' c) = growth_factor_growth_sequence_moments M c₀ τ' c
def pair_well_formed (l : ℕ) (c₀ : separating_model_data g M) (τ : triplet_structure g) (a : lie_algebra_basis_structure g) : ℂ := complex_span_of_rational_lattice (2 * l) τ a / rational_theta_series M τ c₀
def matrix_entrywise_polynomial_growth_bound (N : ℕ) (a : matrix_over g ℤ) : Prop := approx_mod_integer N a 1 ∨ approx_mod_integer N a (-1)

section
variable {F : Type} [Field F] (l : ℕ) (v v' : indexed_function g ℤ) (ω z : F) (U U' : lie_algebra_basis_structure g → F) (O : ValuationSubring F)
def projection_pair_data (a : matrix_over g ℤ) : Prop := ∃ k : ℕ, ∀ x, O.valuation (U x - ω ^ k * U' (a *ᵥ x)) < 1
def etale_mod_p_lifting : Prop := ∃ γ : multiplicative_submultiplicative g, matrix_entrywise_polynomial_growth_bound 32 γ.1 ∧ projection_pair_data ω U U' O γ.1
def nilpotent_triple (N : matrix_over g ℤ) : Prop := p_adic_valuation_bound_spectral_decomposition_core l (Nᵀ * J (Fin g) ℤ + J (Fin g) ℤ * N) ∧ p_adic_valuation_bound_spectral_decomposition_core l (commutator_kronecker N * v - v * commutator_kronecker N)
def bounded_by_s_class (a η : lie_algebra_basis_structure g) (D k : ℕ) : Prop :=
  0 < D ∧ O.valuation (U ((4 : ℤ) • a + (2 * l : ℤ) • η)) ^ D = O.valuation z ^ k
def Q_symmetric (N : matrix_over g ℤ) (s : ℤ) (a : lie_algebra_basis_structure g) (D k : ℕ) : Prop :=
  ∃ b t : ℤ, ¬ (l : ℤ) ∣ t ∧ t * (s * l ^ 2 * k - D * closure_transfer_across_spans (N *ᵥ a) a) = D * l * b
def matroid_structure_entropy_decomposition_determinant_4 : weight_decomposition_data g M → Prop
  | .inl _ => ∃ γ : multiplicative_submultiplicative g, matrix_entrywise_polynomial_growth_bound 32 γ.1 ∧ projection_pair_data ω U U' O γ.1 ∧ p_adic_valuation_bound_spectral_decomposition_core l (kronecker_conjugation_matrix γ * v - v' * kronecker_conjugation_matrix γ)
  | .inr _ => ∃ N s, ¬ (l : ℤ) ∣ s ∧ nilpotent_triple l v N ∧ ∀ a, ∃ η D k, bounded_by_s_class l z U O a η D k ∧ Q_symmetric l N s a D k
def symplectic_family_condition : weight_decomposition_data g M → Prop
  | .inl _ => ∀ γ : multiplicative_submultiplicative g, matrix_entrywise_polynomial_growth_bound 32 γ.1 → projection_pair_data ω U U' O γ.1 → p_adic_valuation_bound_spectral_decomposition_core l (kronecker_conjugation_matrix γ * v - v' * kronecker_conjugation_matrix γ)
  | .inr _ => ∃ N s, ¬ (l : ℤ) ∣ s ∧ nilpotent_triple l v N ∧ ∀ a η D k, bounded_by_s_class l z U O a η D k → Q_symmetric l N s a D k
end
def valuation_ring_contraction (O : ValuationSubring ℂ) (σ : ℂ ≃+* ℂ) : Prop :=
  ∀ a, IsAlgebraic ℚ a → a ∈ O → O.valuation (σ a - a) < 1

section
variable {n : ℕ} {L : Type} [Field L] [CharZero L]
structure field_data (g : ℕ) (L : Type) [Field L] where
  ζ : ℤ → L
  (U U' : lie_algebra_basis_structure g → L)
  j : L →+* ℂ
  (τ τ' : triplet_structure g)
structure field_data.base_change_data (G : field_data g L) (I : index_data_structure g M m) (c₀ : separating_model_data g M) (l : ℕ) (ξ : Fin m → L) : Prop where
  loc : shift_le_x I c₀ G.τ G.τ' fun i => G.j (ξ i)
  root : ∀ k, G.j (G.ζ k) = complex_exponential_at_rational (2 * l) k
  sys : ∀ a, G.j (G.U a) = pair_well_formed l c₀ G.τ a ∧ G.j (G.U' a) = pair_well_formed l c₀ G.τ' a
def field_data.compat_2 (G : field_data g L) (c₀ : separating_model_data g M) (l : ℕ) (φ : L → ℂ) (τ τ' : triplet_structure g) : Prop :=
  (∀ k, φ (G.ζ k) = complex_exponential_at_rational (2 * l) k) ∧ ∀ a, φ (G.U a) = pair_well_formed l c₀ τ a ∧ φ (G.U' a) = pair_well_formed l c₀ τ' a
def field_data.K (G : field_data g L) (T : Fin (n + 1) → L) (ξ : Fin m → L) : IntermediateField (kernel_sub T) L :=
  IntermediateField.adjoin (kernel_sub T) (Set.range ξ ∪ Set.range G.ζ ∪ Set.range G.U ∪ Set.range G.U')
def lift_zmod_equidistribution_approximation {K : Type} [Field K] [Algebra K L] (E : IntermediateField K L) (σ : L ≃ₐ[K] L) : E →ₐ[K] L :=
  σ.toAlgHom.comp E.val
def filter_add_step {K : Type} [Field K] [Algebra K L] (O : ValuationSubring L) (σ : L ≃ₐ[K] L) : ValuationSubring L :=
  O.comap (σ : L →+* L)
def bounded_prime_ideal (T : Fin (n + 1) → L) (E : IntermediateField (kernel_sub T) L) (ev : integral_closure_with_rationals T →+* ℂ) (w : ValuationSubring ℂ)
    (O : ValuationSubring L) : Prop :=
  ∀ a ∈ over_element_in_subring T, a ∈ E → O.valuation a < 1 → w.valuation (val ev a) < 1
structure quaternion_structure (I : index_data_structure g M m) (c₀ : separating_model_data g M) (t : weight_decomposition_data g M) (τ τ' : triplet_structure g) (S : Fin m → ℂ) (X Z : ℕ)
    (T : Fin (n + 1) → L) (ξ : Fin m → L) (ev : integral_closure_with_rationals T →+* ℂ) (N : ℕ) : Prop where
  two : 2 ≤ X
  mod : presentation_data_descent_data_frobenius_lifting S X Z T ξ ev N
  div : ∃ Q : MvPolynomial (Fin m) ℤ, linear_recurrence_and_polynomial_bounds.integer_matrix_properties Q X (2 ^ X) ∧ T 0 = ξ I.z * MvPolynomial.aeval ξ Q
  loc : shift_le_x I c₀ τ τ' S
  ty : Is I X ξ t
def matrix_to_complex (w : Fin (n + 1) → ℂ) : Option (Fin n) → ℂ := fun o => w ((finSuccEquiv n).symm o)
def rename_polynomial_with_factor (J : MvPolynomial (Fin (n + 1)) ℤ) : MvPolynomial (Option (Fin n)) ℤ :=
  MvPolynomial.rename (finSuccEquiv n) (MvPolynomial.X 0 * J)
abbrev spectral_decomposition_core (g n m : ℕ) := full_point (g + g) (Option (Fin n)) (Fin m)
def sum_deriv_f_eval (q : approximation_structure_probabilistic_independence_bounds (g + g) (Fin m)) : triplet_structure g := sym (extract_bool_block false q.1)
def auxiliary_main (q : approximation_structure_probabilistic_independence_bounds (g + g) (Fin m)) : triplet_structure g := sym (extract_bool_block true q.1)
structure auxiliary_structure_for_height_bound (I : index_data_structure g M m) (c₀ : separating_model_data g M) (T : Fin (n + 1) → L) (ξ : Fin m → L) (Y : ℕ)
    (J : MvPolynomial (Fin (n + 1)) ℤ) (S : Set (spectral_decomposition_core g n m)) (Γ : Subgroup (multiplicative_submultiplicative (g + g)))
    (ρ : Bool → Γ →* multiplicative_submultiplicative g) : Prop where
  nd : ¬ MvPolynomial.X 0 ∣ J
  size : size_bound_class Y (rename_polynomial_with_factor J)
  deg : J.totalDegree ≤ Y
  block_to_move_alt : good_set_conditions (int_to_complex_polynomial (rename_polynomial_with_factor J)) S Γ
  hs : ∀ p ∈ S, p.2.1 ∈ good_uniformization_hypotheses.transcendence_flatness_framework (g + g)
  r_equivariance_under_sl2z : ∀ γ : Γ, ∀ p ∈ S, sum_deriv_f_eval (good_uniformization_hypotheses.fiber_action_on_point γ.1 p.2) = multiplicative_action_instance (ρ false γ).1 (sum_deriv_f_eval p.2) ∧
    auxiliary_main (good_uniformization_hypotheses.fiber_action_on_point γ.1 p.2) = multiplicative_action_instance (ρ true γ).1 (auxiliary_main p.2)
  conn : IsConnected S
  fromBlocks_2 : partition_block S Γ ρ
  four : ∀ γ ∈ Γ, approx_mod_integer 4 γ.1 1
  st : ∀ j γ, ρ j γ ∈ lift_matrix_invariance g M ∧ approx_mod_integer 4 (ρ j γ).1 1
  bounded_cover : finite_covering_number Y S Γ
  special_mu_set : ∀ p ∈ S, shift_le_x I c₀ (sum_deriv_f_eval p.2) (auxiliary_main p.2) p.2.2 ∧ ∃ φ : integral_closure_with_rationals T →+* ℂ,
    p.1 = matrix_to_complex (fun i => val φ (T i)) ∧ ∀ i, p.2.2 i = val φ (ξ i)
  sep : ∀ (σ : L ≃ₐ[kernel_sub T] L) i, σ (ξ i) ≠ ξ i → ∃ b ∈ integral_closure_with_rationals T, ∃ k : ℕ, (σ (ξ i) - ξ i) * b = (T 0 * eval_ring_hom_transcendence_valuation_bounds_3 T J) ^ k
end

def covering_set_existence_property : Prop := ∀ g, chain_threshold_structure fun M => ∃ 𝒯, filtration_pair g M 𝒯 ∧ ∀ T, T ∈ 𝒯 ↔ covering_set_property T
def degree_bound_from_log_prime : Prop := ∀ g, chain_threshold_structure fun M => ∃ A B : ℕ, ∀ (τ : triplet_structure g) (k : vector_field_and_frame_conditions) [NumberField k] (c₀ : separating_model_data g M) (y : separating_model_data g M → k),
  monotone_predicate_le M k τ → rational_theta_series M τ c₀ ≠ 0 → (∀ c, (y c : ℂ) = growth_factor_growth_sequence_moments M c₀ τ c) →
    Height.logHeight y ≤ A * (Module.finrank ℚ k : ℝ) ^ B * (1 + Real.log |(NumberField.discr k : ℝ)|)
def prime_sum_vs_height_bound : Prop := ∀ g M, OpSubgroupStructure g M → ∃ c : ℕ, ∀ (τ : triplet_structure g) (k : vector_field_and_frame_conditions) [NumberField k] (c₀ : separating_model_data g M) (y : separating_model_data g M → k)
  (𝔥 : Lie g) (N A P : ℕ) (𝒬 : Finset ℕ), monotone_predicate_le M k τ → rational_theta_series M τ c₀ ≠ 0 → (∀ c, (y c : ℂ) = growth_factor_growth_sequence_moments M c₀ τ c) →
  unimodular_closure_property 𝔥 τ → valuation_divisibility_property_bounded_integer_matrix_constructions (𝔥 : Set (matrix_over g ℚ)) N → 2 ≤ P → 0 < A → A ≤ P → Module.finrank ℚ k ≤ P → N ≤ 2 ^ P →
  (∀ p ∈ 𝒬, p.Prime ∧ ¬ p ∣ M ∧ ∃ O σ, O.valuation (p : ℂ) < 1 ∧ valuation_ring_contraction O σ ∧ ∃ c, σ (y c) ≠ y c) →
  choice_admissibility τ (P ^ c) ∨ ∑ p ∈ 𝒬, Real.log p ≤ Height.logHeight y / A + P ^ c
def list_extension_existence : Prop := ∀ g M m, OpSubgroupStructure g M → ∃ c : ℕ, ∀ (I : index_data_structure g M m) (c₀ : separating_model_data g M) (t : weight_decomposition_data g M) (τ τ' : triplet_structure g)
  (k : vector_field_and_frame_conditions) [NumberField k] (y : Fin m → k) (𝔥 : Lie g) (N P : ℕ) (v : indexed_function g ℤ) (v' : ℕ → indexed_function g ℤ) (𝒬 : Finset ℕ),
  shift_le_x I c₀ τ τ' (fun i => y i) → Is I P y t → y I.z ≠ 0 → unimodular_closure_property 𝔥 τ → projection_structure_step_filtration_projection 𝔥 N v → 2 ≤ P →
  Module.finrank ℚ k ≤ P → N ≤ 2 ^ P →
  (∀ p ∈ 𝒬, p.Prime ∧ p ≠ 2 ∧ ∃ w : ValuationSubring k, w.valuation (p : k) < 1 ∧ (∀ i, y i ∈ w) ∧
    w.valuation (y I.z) < 1 ∧ ∀ O : ValuationSubring ℂ, O.comap (algebraMap k ℂ) = w → ∀ l : ℕ, l.Prime → P < l →
      l ≠ p → symplectic_family_condition l v (v' l) (y I.ζ : ℂ) (y I.z : ℂ) (pair_well_formed l c₀ τ) (pair_well_formed l c₀ τ') O t) →
  choice_admissibility τ (P ^ c) ∨ ∑ p ∈ 𝒬, Real.log p ≤ Height.logHeight (fun o : Option (Fin m) => o.elim 1 y) / P + P ^ c
def theta_abelian_variety_heights : Prop := ∀ g M m n, OpSubgroupStructure g M → ∃ c : ℕ, ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L]
  (I : index_data_structure g M m) c₀ t τ τ' S X Z (T : Fin (n + 1) → L) ξ ev N (𝔥 : Lie g) N₀ v (K : ℕ),
  quaternion_structure I c₀ t τ τ' S X Z T ξ ev N → X ^ c ≤ Z → unimodular_closure_property 𝔥 τ → projection_structure_step_filtration_projection 𝔥 N₀ v → N₀ ≤ 2 ^ X →
  choice_admissibility τ (X ^ c) ∨ ∃ (J : MvPolynomial (Fin (n + 1)) ℤ) (sc_reaches_class : ℕ), ¬ MvPolynomial.X 0 ∣ J ∧ J.totalDegree ≤ X ^ c ∧
    0 < sc_reaches_class ∧ sc_reaches_class ≤ 2 ^ (X + K) ^ c ∧ ∀ l : ℕ, l.Prime → ¬ l ∣ sc_reaches_class → X ^ c < l →
    ∃ (G : field_data g L) (eval2_vanishing_specialized : integral_closure_with_rationals T →+* ℂ) (O : ValuationSubring L), quaternion_structure I c₀ t τ τ' S X Z T ξ eval2_vanishing_specialized N ∧
      G.base_change_data I c₀ l ξ ∧ G.compat_2 c₀ l (val eval2_vanishing_specialized) τ τ' ∧ good_element_structure_valuation_integral_closure_convergence T (G.K T ξ) (T 0 * MvPolynomial.aeval T J) ∧
      linear_recurrence_and_polynomial_bounds.Over (eval_ring_hom_transcendence_valuation_bounds_3 T) (MvPolynomial.X 0) O ∧
      (t.isLeft → ∀ σ : L ≃ₐ[kernel_sub T] L, O.valuation (σ (ξ I.z)) < 1 → etale_mod_p_lifting (ξ I.ζ) G.U G.U' (filter_add_step O σ)) ∧
      ∀ v', ∃ B : Finset (G.K T ξ →ₐ[kernel_sub T] L), B.card * K ≤ c * Module.finrank (kernel_sub T) (G.K T ξ) ∧ truncation_cone_approximation O B ∧
        ∀ σ : L ≃ₐ[kernel_sub T] L, O.valuation (σ (ξ I.z)) < 1 →
          matroid_structure_entropy_decomposition_determinant_4 l v v' (ξ I.ζ) (ξ I.z) G.U G.U' (filter_add_step O σ) t → lift_zmod_equidistribution_approximation (G.K T ξ) σ ∈ B
end matrix_quadratic_form_bounds.number_theoretic_transfer
