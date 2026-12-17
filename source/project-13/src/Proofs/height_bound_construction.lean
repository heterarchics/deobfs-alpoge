import Proofs.algebraic_independence_bounding
import Proofs.number_field_approximation

section

noncomputable section
namespace bounded_height_framework.V.algebraic_independence_bounding.matrix_word_data
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial NumberField Module diophantine_approximation_height_bounds bounded_height_framework.height_bound_implications.shift_invariance_bounds
  bounded_height_framework.V.number_field_p_adic_transfer
open bounded_height_framework.height_bound_monomial_system (log_house discr_log_bound_height_bound_monomial_system)
open Fintype (card)
variable (G : ℕ → ℕ)

def is_good_parameter (g : ℕ) {γ ι ζ φ : Type} (𝒜 : auxiliary_decomposition_data_height_bound_specialization γ ι ζ φ) : Prop :=
  main_estimates_and_descent g 𝒜.D ∧ bounded_univariate_poly_of_mv g 𝒜.W ∧ (∀ f i, bounded_univariate_poly_of_mv g (𝒜.z f i)) ∧ ∀ f, bounded_univariate_poly_of_mv g (𝒜.β f)

def auxiliary_prop_for_main_result {γ σ ν ζ φ : Type} (𝒜 : auxiliary_decomposition_data_height_bound_specialization γ (σ ⊕ ν) ζ φ) (I : Ideal (MvPolynomial γ ℤ))
    (d e : ℕ) (δ C r ρ : ℝ) :
    Prop := ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ (J : ℝ) (c : γ → F) (t : σ ⊕ ν → F) (ϑ : F) (a : InfinitePlace F → φ) (b : FinitePlace F → φ),
      1 + Real.log |(discr F : ℝ)| ≤ ρ * J → ideal_vanishes_at_point_diophantine_approximation_framework_2_3 I c → (∀ g, ht (c g) ≤ ρ * J) →
          (∀ l, ht (t l) ≤ C * J) →
      ht ϑ ≤ C * J → eval_split_vars_hom c t 𝒜.D ≠ 0 → poly_eval_via_split_hom c t ϑ 𝒜.W = 0 →
          (∀ f, poly_eval_via_split_hom c t ϑ (𝒜.β f) ≠ 0) →
      (∀ (w : FinitePlace F) i, w (poly_eval_via_split_hom c t ϑ (𝒜.z (b w) i) / eval_split_vars_hom c t 𝒜.D) ≤ 1) →
      (∀ (v : InfinitePlace F) i, v (poly_eval_via_split_hom c t ϑ (𝒜.z (a v) i) / eval_split_vars_hom c t 𝒜.D) ≤ 1) →
      δ * J ≤ log_absolute_value_diophantine_approximation_framework_2 (fun f => poly_eval_via_split_hom c t ϑ (𝒜.β f) / eval_split_vars_hom c t 𝒜.D) a b →
      height_bound_exists_diophantine_approximation_framework_2 e (r * J) fun l => t (.inl l)

def parametric_height_bound_exists (q : ℕ → Prop) : Prop :=
  ∀ (γ σ ν ζ φ : Type) [Fintype γ] [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ]
      (𝒜 : auxiliary_decomposition_data_height_bound_specialization γ (σ ⊕ ν) ζ φ)
    (I : Ideal (MvPolynomial γ ℤ)) (n k e d g : ℕ) (δ C r : ℝ), q 𝒜.W.natDegree → 0 < n →
        𝒜.nondegenerate_derivative_condition I →
    𝒜.bounded_factorization_existence I n k e → n + k + e + d + card γ + card σ + card ν + card ζ + card φ ≤ g →
        is_good_parameter g 𝒜 →
    1 ≤ g * δ → C ≤ g → 1 ≤ g * r → ∃ ρ : ℝ, 1 ≤ G g * ρ ∧ auxiliary_prop_for_main_result 𝒜 I d e δ C r ρ

def p_adic_height_transfer : Prop := ∀ n N : ℕ, 0 < n → ∃ t ≤ G (n + N), ∀ k κ a : ℕ, ∃ E k' : ℕ,
  E + k' ≤ G (n + N + k + κ + a) ∧ ∀ (p : ℕ) [Fact p.Prime]
  (K α β σ : Type) [Field K] [CharP K p] [Fintype α] [Fintype β]
  (den : MvPolynomial α (WittVector p K))
  (num : β → MvPolynomial α (WittVector p K)) (e : σ → α) (u : α) (τ : α ⊕ β → ℝ) (γ t₀ : ℝ),
      den.totalDegree ≤ N →
  (∀ l, (num l).totalDegree ≤ N) → denominator_power_element p K n (β := β) den ≠ 0 → (∀ l, 0 ≤ τ l ∧ τ l ≤ t₀) →
  decomposition_data_divisor_weight_renamings p K n den num e u τ γ κ k → submodule_approximation_condition_number_field_p_adic_transfer_3 p K n den num e u τ (a * γ + t₀ * t) a a κ E k'

def integral_height_bound_teichmuller_lift_construction : Prop := ∀ (γ α β σ : Type) [Fintype γ] [Fintype α] [Fintype β] [Fintype σ]
  (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (u : α)
  (n k d κ g : ℕ) (r : ℝ),
  0 < n → 0 < k → n + k + d + κ + card γ + card α + card β + card σ ≤ g → main_estimates_and_descent g den →
  (∀ l, main_estimates_and_descent g (num l)) → 1 ≤ g * r → ∃ ρ : ℝ, 1 ≤ G g * ρ ∧
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (J γ' : ℝ) (c : γ → 𝓞 F) z τ M,
    number_field_data_structure_number_field_p_adic_transfer_3 den num k ρ J c z τ M → 0 ≤ γ' → (d * γ' + 1 / k) * J ≤
        negation_vector (Algebra.norm ℤ (z (.inl u))) →
    (∀ (p : ℕ) [Fact p.Prime], k < p → ¬ (p : ℤ) ∣ M → ∀ s : 𝓞 F →+* WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p),
      decomposition_data_divisor_weight_renamings p _ n (specialize (s ∘ c) den) (fun l => specialize (s ∘ c) (num l)) e u τ γ' κ k) →
    homogeneous_polynomial_vanishing_number_field_p_adic_transfer κ (r * J) fun i => z (.inl (e i))

def matrix_determinant_nonvanishing : Prop := ∀ (d : ℕ) (μ : Type) [Fintype μ] [DecidableEq μ], ∃ C : ℝ, C ≤
    G (d + card μ) ∧
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
      ∀ (y : μ → 𝓞 F) (w : ℕ) (L Y : ℝ), 0 ≤ L →
  (∀ i, log_house (y i) ≤ Y) → L + Y + C * discr_log_bound_height_bound_monomial_system F ≤ Real.log w →
  (∀ c : μ → 𝓞 F, (∀ i, log_house (c i) ≤ L) → ∑ i, c i * y i = 0 → c = 0) →
    ∃ (t : μ → 𝓞 F) (v : μ → μ → 𝓞 F), (Matrix.of fun b i => t b * y i + (w : 𝓞 F) * v b i).det ≠
        0 ∧ ∀ b i,
      log_house (t b * y i + (w : 𝓞 F) * v b i) ≤ Real.log w - L / 2 + C * discr_log_bound_height_bound_monomial_system F ∧
      log_house (t b) ≤ 2 * Real.log w ∧ log_house (v b i) ≤ 2 * Real.log w

def specialization_degree_bound_teichmuller_lift_construction : Prop := ∀ (γ α : Type) (f : MvPolynomial (γ ⊕ α) ℤ) (g : ℕ), main_estimates_and_descent g f →
  (∀ (R : Type) [CommRing R] (c : γ → R), (specialize c f).totalDegree ≤ g) ∧
  ∀ (F : Type) [Field F] [NumberField F] (c : γ → 𝓞 F) (L : ℝ), 1 ≤ L → (∀ j, log_house (c j) ≤ L) →
    (∀ a, log_house ((specialize c f).coeff a) ≤ G g * L) ∧ ∀ x : α → 𝓞 F, (∀ l, log_house (x l) ≤ L) →
        log_house (eval_split_vars_hom c x f) ≤ G g * L

def approximate_divisibility : Prop := ∀ (F : Type) [Field F] [NumberField F] (x : 𝓞 F) (m : ℤ), m ≠ 0 →
  ∃ y : 𝓞 F, (m : 𝓞 F) ∣ x - y ∧ log_house y ≤ negation_vector m + G (finrank ℚ F) * discr_log_bound_height_bound_monomial_system F

def p_adic_nullstellensatz : Prop := ∀ (d N n k a a' κ E : ℕ), 0 < n → ∃ c₀ ≤
    G (d + N + n + k + a + a' + κ + E),
  ∀ Γ : ℕ → ℕ, ∀ k' ≥ G (d + N + n + k + a + a' + κ + E + ∑ j ∈ Finset.range d, Γ j),
  ∀ (p : ℕ) [Fact p.Prime] (K α β σ μ : Type) [Field K] [CharP K p] [Fintype α] [Fintype β]
      [Fintype μ] [DecidableEq μ]
    (den : Fin d → MvPolynomial α (WittVector p K))
    (num : Fin d → β → MvPolynomial α (WittVector p K)) (e : σ → α)
    (u : α) (mon : μ → σ →₀ ℕ) (τ : variable_index_type_number_field_p_adic_transfer α β μ → ℝ) (γ' t s : ℝ) (γ : ℕ → ℝ),
    (∀ i, (den i).totalDegree ≤ N) → Function.Injective mon →
        (∀ b, Finsupp.degree b = κ → b ∈ Set.range mon) →
    (∀ l, 0 ≤ τ l ∧ τ l ≤ t) → (∀ b i, τ (.inr (.inr (.inr (b, i, true)))) ≤ s) →
    (∀ i, submodule_approximation_condition_number_field_p_adic_transfer_3 p K n (den i) (num i) e u (τ ∘ .inl) γ' a a' κ E k) →
    d * (γ' + E * τ (.inr (.inl 1))) ≤ γ 0 →
    (∀ j < d, c₀ * t + ∑ i ∈ Finset.range (j + 1),
        ((a' + Γ i) * s + Γ i * (d - 1) * τ (.inr (.inl 3))) ≤ γ (j + 1)) →
    ∀ x : tree_lift_data p (variable_index_type_number_field_p_adic_transfer α β μ × Fin d) K,
      (∀ Q ∈ null (ι := variable_index_type_number_field_p_adic_transfer α β μ × Fin d) (κ := (β ⊕ Bool ⊕ μ × μ) × Fin d)
          (φ := Unit) p K n k'
        (fun q => eval₂ (WittVector.map C)
            (fun l => teichm_ller_lift p (fun _ : variable_index_type_number_field_p_adic_transfer α β μ × Fin d => n) K (l, q.2))
          (denominator_constraints (den q.2) (num q.2) e u a E mon q.1)) (fun q => τ q.1) γ
        (fun j _ => (∏ i, map_stab p _ K (X (.inr (.inl (if j = 0 then 2 else 3)), i))) ^ (if j =
            0 then 1 else Γ (j - 1)))
        (d + 1), ev K _ x Q = 0) →
      ∃ i, (x (.inr (.inl 1), i) * eval (fun l => x (.inl (.inl l), i)) (den i) * x
          (.inr (.inl 3), i) *
        (Matrix.of fun b j => x (.inr (.inr (.inr (b, j, true))), i)).det).coeff 0 = 0

def main_height_bound_proposition : Prop := ∀ (ζ φ : Type) [Fintype ζ] [Fintype φ] (d A g : ℕ) (C : ℝ),
    card ζ + card φ + d + A ≤ g →
  C ≤ g → ∃ N ≤ G g,
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (J : ℝ) (z : φ → ζ → F) (β : φ → F)
    (a : InfinitePlace F → φ) (b : FinitePlace F → φ), discr_log_bound_height_bound_monomial_system F ≤ J → (∀ f i, ht (z f i) ≤ C * J) →
    (∀ f, β f ≠ 0 ∧ ht (β f) ≤ C * J) → (∀ (w : FinitePlace F) i, w (z (b w) i) ≤ 1) →
    (∀ (v : InfinitePlace F) i, v (z (a v) i) ≤ 1) →
    ∃ (n : φ → Bool → 𝓞 F) (w : φ → Bool → ζ → 𝓞 F) (y g : φ → 𝓞 F) (U M μ : 𝓞 F) (ν ν' : ℝ),
      (∀ f s, n f s ≠ 0 ∧ log_house (n f s) ≤ ν ∧ ∀ i, (w f s i : F) = n f s * z f i ∧ log_house (w f s i) ≤ ν) ∧
      (∀ f, log_house (y f) ≤ ν' ∧ log_house (g f) ≤ N * J) ∧ ν ≤ N * J ∧ ν' ≤ N * J ∧ U ≠ 0 ∧ log_house U ≤
          N * J ∧ M ≠ 0 ∧
      log_house M ≤ N * discr_log_bound_height_bound_monomial_system F ∧ log_house μ ≤ N * J ∧ ∑ f, (y f : F) * n f true ^ A / β f ≠ 0 ∧
      (M : F) * ∑ f, (y f : F) * n f true ^ A / β f =
        U * (∑ f, (g f : F) * n f false ^ A / β f + μ * ∑ f, (y f : F) * n f true ^ A / β f) ∧
      d * (ν' + A * ν) + log_absolute_value_diophantine_approximation_framework_2 β a b ≤ negation_vector (Algebra.norm ℤ U) + N * discr_log_bound_height_bound_monomial_system F

def linear_degree_factorization : Prop := ∀ (γ ι ζ φ : Type) [Fintype ζ] [Fintype φ] (𝒜 : auxiliary_decomposition_data_height_bound_specialization γ ι ζ φ)
    (A e g : ℕ),
  𝒜.W.natDegree = 1 → A + e + card ζ + card φ ≤ g → is_good_parameter g 𝒜 →
  ∃ den cof num, main_estimates_and_descent (G g) den ∧ main_estimates_and_descent (G g) cof ∧ (∀ l, main_estimates_and_descent (G g) (num l)) ∧
      unit_criterion_prop 𝒜 A e den cof num

def p_adic_linear_case_bound : Prop := ∀ (γ σ ν ζ φ : Type) [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ]
  (𝒜 : auxiliary_decomposition_data_height_bound_specialization γ (σ ⊕ ν) ζ φ) (n k e g : ℕ) den cof num, 0 < n → 𝒜.W.natDegree = 1 →
      unit_criterion_prop 𝒜 (n * k) e den cof num →
  n + k + e + card σ + card ν + card ζ + card φ ≤ g → is_good_parameter g 𝒜 → main_estimates_and_descent g den →
      main_estimates_and_descent g cof →
  (∀ l, main_estimates_and_descent g (num l)) → ∀ (p : ℕ) [Fact p.Prime]
      (c' : Option γ → WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))
    (c : γ → WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)), (∀ g, c' (some g) = c' none * c g) →
    ∀ (m : ℕ) (Q A : Fin m → witt_mv_polynomial (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n σ) (R : Fin m → φ → witt_mv_polynomial (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n ζ)
      (h : MvPolynomial σ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)), h ≠ 0 → h.totalDegree ≤ e → map_stab p _ _ h = ∑ i,
          A i * Q i →
    (∀ i, A i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 k ∧ ∀ f, R i f ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 k ∧ 𝒜.witt_vector_height_bounds p n c f (Q i) (R i f)) →
    ∀ (τ : independent_pair_structure (σ ⊕ ν) φ ⊕ non_indep_bounded_is_small ζ φ → ℝ) (s s' : ℝ), 0 ≤ s →
        (∀ f, τ (.inl (independent_pair_structure.pair_with_bool f true)) ≤ s ∧
      τ (.inl (.inr (.inl (f, 2)))) ≤ s' ∧ ∀ i, τ (.inr (some (f, true, i))) ≤ s) →
    ∀ k'' ≥ G g, decomposition_data_divisor_weight_renamings p _ n (specialize c' den) (fun l => specialize c' (num l)) independent_pair_structure.embed_option_sigma
        (.inr (.inr 0)) τ
      (τ (.inl (.inr (.inr 1))) + s' + (n * k : ℕ) * s) e k''

def ideal_scaling_transfer : Prop := annihilator_existence → ∀ G G', Lift G G' → integral_height_bound_teichmuller_lift_construction G → main_height_bound_proposition G →
  linear_degree_factorization G → p_adic_linear_case_bound G → specialization_degree_bound_teichmuller_lift_construction G → height_growth_bound_algebraic_independence_bounding G →
      parametric_height_bound_exists G' (· = 1)

end bounded_height_framework.V.algebraic_independence_bounding.matrix_word_data
