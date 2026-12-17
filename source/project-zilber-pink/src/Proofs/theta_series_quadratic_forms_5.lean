import Proofs.symplectic_modular_forms

noncomputable section
namespace matrix_quadratic_form_bounds
open Matrix Complex MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

abbrev fin_g_coproduct (g : ℕ) := Fin g ⊕ Fin g
abbrev Lie (g : ℕ) := LieSubalgebra ℚ (matrix_over g ℚ)
abbrev separating_model_data (g M : ℕ) := fin_g_coproduct g → Fin M
abbrev indexed_function (g : ℕ) (R : Type) := Matrix (fin_g_coproduct g × fin_g_coproduct g) (fin_g_coproduct g × fin_g_coproduct g) R
variable {g : ℕ}

def ex (z : ℂ) : ℂ := exp (2 * Real.pi * I * z)
def coefficient_true_branch (τ : triplet_structure g) (y : fin_g_coproduct g → ℚ) : ℂ :=
  ∑' n : Fin g → ℤ, let a : Fin g → ℂ := fun j => -(y (.inr j) : ℂ)
    let u : Fin g → ℂ := fun j => n j + a j
    let b : Fin g → ℂ := fun j => (y (.inl j) : ℂ)
    ex (u ⬝ᵥ τ *ᵥ u / 2 + u ⬝ᵥ b - a ⬝ᵥ b / 2)
def rational_theta_series (M : ℕ) (τ : triplet_structure g) (c : separating_model_data g M) : ℂ := coefficient_true_branch τ fun i => ((c i : ℕ) : ℚ) / M
def homogeneous_eval_set (K : Set ℂ) (M : ℕ) : Set (triplet_structure g → ℂ) :=
  {f | ∃ (k : ℕ) (P : MvPolynomial (separating_model_data g M) ℂ), P.IsHomogeneous k ∧ (∀ m, P.coeff m ∈ K) ∧
    f = fun τ => eval (rational_theta_series M τ) P}
def unrestricted_homogeneous_eval_set (M : ℕ) : Set (triplet_structure g → ℂ) := homogeneous_eval_set Set.univ M
def valid_params_probabilistic_independence_bounds {κ : Type} (x y : κ → ℂ) : Prop := ∃ s : ℂ, s ≠ 0 ∧ y = s • x
def lift_matrix_invariance (g M : ℕ) : Subgroup (multiplicative_submultiplicative g) :=
  Subgroup.closure {γ | ∀ τ ∈ symm_implies g, valid_params_probabilistic_independence_bounds (rational_theta_series M τ) (rational_theta_series M (multiplicative_action_instance γ.1 τ))}
def jet_universe_contains_special_set (Γ : Subgroup (multiplicative_submultiplicative g)) (X : Set (triplet_structure g)) : Set (triplet_structure g) := {τ | ∃ γ ∈ Γ, ∃ τ' ∈ X, τ = multiplicative_action_instance γ.1 τ'}
def chain_threshold_structure (P : ℕ → Prop) : Prop := ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M, 0 < M → M₀ ∣ M → P M
def growth_factor_growth_sequence_moments (M : ℕ) (c₀ : separating_model_data g M) (τ : triplet_structure g) (c : separating_model_data g M) : ℂ := rational_theta_series M τ c / rational_theta_series M τ c₀
def bounded_field_degree (F : Subfield ℂ) (M d : ℕ) (τ : triplet_structure g) : Prop :=
  ∃ L : IntermediateField F ℂ, FiniteDimensional F L ∧ Module.finrank F L ≤ d ∧
    ∀ c₀ c, growth_factor_growth_sequence_moments M c₀ τ c ∈ L
def mobius_transform_matrix_quadratic_form_bounds (α : matrix_over g ℚ) (τ : triplet_structure g) : triplet_structure g :=
  ((α.map (Rat.cast : ℚ → ℂ)).toBlocks₁₁ * τ + (α.map (Rat.cast : ℚ → ℂ)).toBlocks₁₂) *
    ((α.map (Rat.cast : ℚ → ℂ)).toBlocks₂₁ * τ + (α.map (Rat.cast : ℚ → ℂ)).toBlocks₂₂)⁻¹
def hermite_reduction_conditions (c : ℝ) (τ : triplet_structure g) : Prop :=
  τ ∈ symm_implies g ∧ (∀ i, c ≤ (τ i i).im) ∧ (∀ i j, c * |(τ i j).im| ≤ (τ i i).im) ∧
    (∀ m : Fin g → ℝ, c * ∑ i, (τ i i).im * m i ^ 2 ≤ m ⬝ᵥ τ.map im *ᵥ m) ∧ ∀ i j, |(τ i j).re| ≤ 1 / 2

def cast_to_complex (τ : triplet_structure g) : matrix_over g ℝ :=
  fromBlocks (τ.map re * (τ.map im)⁻¹) (-(τ.map im + τ.map re * (τ.map im)⁻¹ * τ.map re))
    (τ.map im)⁻¹ (-((τ.map im)⁻¹ * τ.map re))
def toR (A : matrix_over g ℚ) : matrix_over g ℝ := A.map (Rat.cast : ℚ → ℝ)
def omega_is_good (A : matrix_over g ℤ) : matrix_over g ℚ := A.map (Int.cast : ℤ → ℚ)
def anti_commutes_with_J {R : Type} [CommRing R] (A : matrix_over g R) : Prop := Aᵀ * J (Fin g) R + J (Fin g) R * A = 0
def anti_commuting_with_J (𝔩 : Lie g) : Prop := ∀ A ∈ 𝔩, anti_commutes_with_J A
abbrev real_span_lie (𝔩 : Lie g) : Submodule ℝ (matrix_over g ℝ) := real_span_of_rational_set (𝔩 : Set (matrix_over g ℚ))
def compatible_tau_lie (𝔩 : Lie g) (τ : triplet_structure g) : Prop :=
  τ ∈ symm_implies g ∧ anti_commuting_with_J 𝔩 ∧ ∀ A ∈ 𝔩, cast_to_complex τ * toR A - toR A * cast_to_complex τ ∈ real_span_lie 𝔩
def mono_order (τ : triplet_structure g) : Submodule ℝ (matrix_over g ℝ) :=
  LinearMap.ker (LinearMap.mulLeft ℝ (cast_to_complex τ) + LinearMap.mulRight ℝ (cast_to_complex τ))
def shifted_set (𝔩 : Lie g) (τ₀ : triplet_structure g) : Set (triplet_structure g) := {τ ∈ symm_implies g | cast_to_complex τ - cast_to_complex τ₀ ∈ real_span_lie 𝔩}
def product_height (𝔩 : Lie g) (τ : triplet_structure g) : ℕ := Module.finrank ℝ ↥(real_span_lie 𝔩 ⊓ mono_order τ) / 2
def stewart_theorem_identity (𝔩 : Lie g) (τ : triplet_structure g) : Prop := compatible_tau_lie 𝔩 τ ∧ ∀ coset_elem : Lie g, real_span_lie 𝔩 ⊓ mono_order τ ≤ real_span_lie coset_elem → 𝔩 ≤ coset_elem
def good_sequence_properties (𝔥 : Lie g) (τ : triplet_structure g) : Prop := τ ∈ symm_implies g ∧ anti_commuting_with_J 𝔥 ∧ cast_to_complex τ ∈ real_span_lie 𝔥
def minimal_sub_object (τ : triplet_structure g) : Lie g := sInf {𝔥 | cast_to_complex τ ∈ real_span_lie 𝔥}
def sd (τ : triplet_structure g) : ℕ := product_height (minimal_sub_object τ) τ
def valuation_divisibility_property_bounded_integer_matrix_constructions (U : Set (matrix_over g ℚ)) (N : ℕ) : Prop :=
  0 < N ∧ ∀ A : matrix_over g ℤ, ∃ B : matrix_over g ℤ, omega_is_good B ∈ U ∧ ∀ Y ∈ U, (((N : ℚ) • omega_is_good A - omega_is_good B) * Y).trace = 0
def matrix_entrywise_bounded_analytic (τ : triplet_structure g) : Prop := τ ∈ symm_implies g ∧ ∃ t : matrix_over g ℚ, anti_commutes_with_J t ∧
  ∀ A : matrix_over g ℚ, anti_commutes_with_J A → A * t = t * A → cast_to_complex τ * toR A = toR A * cast_to_complex τ

def approx_mod_integer (N : ℕ) (A B : matrix_over g ℤ) : Prop := ∀ i j, (N : ℤ) ∣ (A - B) i j
structure is_Galois_equivariant_pair (σ : ℂ ≃+* ℂ) (τ τ' : triplet_structure g) (u : ℕ → matrix_over g ℤ) : Prop where
  src : τ ∈ symm_implies g
  tgt : τ' ∈ symm_implies g
  galois_equivariant_pair_implies_approx_sequence : ∀ N N', 0 < N' → N ∣ N' → approx_mod_integer N (u N) (u N')
  mul : ∀ N : ℕ, 0 < N → ∃ k : ℤ, σ (ex (1 / N)) = ex (k / N) ∧
    approx_mod_integer N ((u N)ᵀ * J (Fin g) ℤ * u N) (k • J (Fin g) ℤ)
  val : ∃ κ : ℂ, κ ≠ 0 ∧ ∀ N N' : ℕ, 0 < N' → 2 * N ^ 2 ∣ N' → ∀ y : fin_g_coproduct g → ℤ,
    σ (coefficient_true_branch τ fun i => (y i : ℚ) / N) = κ * coefficient_true_branch τ' fun i => ((u N' *ᵥ y) i : ℚ) / N
def canonical_submodule_pair (u₁ sum_problem_instance_parameters : ℕ → matrix_over g ℤ) (α β : matrix_over g ℚ) : Prop :=
  ∃ (D : ℕ) (A B : matrix_over g ℤ), 0 < D ∧ omega_is_good A = (D : ℚ) • α ∧ omega_is_good B = (D : ℚ) • β ∧
    ∀ N, 0 < N → approx_mod_integer N (sum_problem_instance_parameters N * A) (B * u₁ N)
def perm_agreeing_below (u : ℕ → matrix_over g ℤ) (U U' : Set (matrix_over g ℚ)) : Prop :=
  ∀ N, 0 < N → ∀ A : matrix_over g ℤ, omega_is_good A ∈ U → ∃ B : matrix_over g ℤ, omega_is_good B ∈ U' ∧ approx_mod_integer N (u N * A) (B * u N)

def smooth_decay_condition {κ : Type} (f : ℂ → κ → ℂ) : Prop := ∀ i, DifferentiableOn ℂ (fun t => f t i) (Metric.ball 0 1)
def is_algebraically_dependent {κ : Type} (r : ℕ) (f : ℂ → κ → ℂ) : Prop :=
  ∀ j : Fin (r + 1) → κ, ∃ P : MvPolynomial (Fin (r + 1)) ℂ, P ≠ 0 ∧
    ∀ t ∈ Metric.ball (0 : ℂ) 1, eval (fun i => f t (j i)) P = 0
def matrix_eq_entrywise {κ : Type} (A : ℂ → Matrix κ κ ℂ) (t : ℂ) (p : κ × κ) : ℂ := A t p.1 p.2
def is_good_embedding_p_adic_galois_framework (τ : ℂ → triplet_structure g) : Prop :=
  smooth_decay_condition (matrix_eq_entrywise τ) ∧ (∀ t ∈ Metric.ball (0 : ℂ) 1, τ t ∈ symm_implies g) ∧ ∃ t ∈ Metric.ball (0 : ℂ) 1, τ t ≠ τ 0
def primrec_fst_of_tuple {R : Type} [CommRing R] (v : indexed_function g R) (Y : matrix_over g R) : matrix_over g R :=
  Matrix.of fun i j => ∑ q : fin_g_coproduct g × fin_g_coproduct g, v (i, j) q * Y q.1 q.2
def tau_matrix (τ : triplet_structure g) : Matrix (Fin g) (fin_g_coproduct g) ℂ := fromCols (1 : triplet_structure g) (-τ)
def extract_row_from_torus (τ : triplet_structure g) : Matrix (fin_g_coproduct g) (Fin g) ℂ := fromRows τ (1 : triplet_structure g)
def good_matrix_predicate (v : indexed_function g ℂ) (τ : triplet_structure g) : Prop := ∀ Y : matrix_over g ℂ,
  (tau_matrix τ * Y * extract_row_from_torus τ = 0 → tau_matrix τ * primrec_fst_of_tuple v Y * extract_row_from_torus τ = 0) ∧
  (tau_matrix τ * Y = 0 ∧ Y * extract_row_from_torus τ = 0 → tau_matrix τ * primrec_fst_of_tuple v Y = 0 ∧ primrec_fst_of_tuple v Y * extract_row_from_torus τ = 0)

structure Base (g M : ℕ) (c : ℝ) (𝒯 : Finset (Finset (separating_model_data g M))) : Prop where
  jet_implies : ∀ i, DifferentiableOn ℂ (fun τ : Fin g → Fin g → ℂ => rational_theta_series M (Matrix.of τ) i)
    {τ | Matrix.of τ ∈ symm_implies g}
  card : ∀ T ∈ 𝒯, T.card = 4 ^ g
  mono : ∀ γ : multiplicative_submultiplicative g, ∃ (π : separating_model_data g M ≃ separating_model_data g M) (ζ : separating_model_data g M → ℂ), (∀ i, ζ i ^ (8 * M ^ 2) = 1) ∧
    (∀ T ∈ 𝒯, T.map π.toEmbedding ∈ 𝒯) ∧ ∀ τ ∈ symm_implies g, ∃ s : ℂ, s ^ (16 * M ^ 2) = (den γ.1 τ).det ^ (8 * M ^ 2) ∧
      ∀ i, rational_theta_series M (multiplicative_action_instance γ.1 τ) (π i) = s * ζ i * rational_theta_series M τ i
  Z_F_family : ∀ τ ∈ symm_implies g, ∃ T ∈ 𝒯, ∏ i ∈ T, rational_theta_series M τ i ≠ 0
  decay : ∃ C δ : ℝ, 0 < δ ∧ ∀ τ, hermite_reduction_conditions c τ → (∃ i, δ ≤ ‖rational_theta_series M τ i‖) ∧ (∀ i, ‖rational_theta_series M τ i‖ ≤ C) ∧
    ∀ T ∈ 𝒯, ‖∏ i ∈ T, rational_theta_series M τ i‖ ≤ C * Real.exp (-(δ * ∑ i, (τ i i).im))
  image : ∀ x : separating_model_data g M → ℂ, (∃ T ∈ 𝒯, ∏ i ∈ T, x i ≠ 0) →
    (∀ (k : ℕ) (P : MvPolynomial (separating_model_data g M) ℂ), P.IsHomogeneous k →
      (∀ τ ∈ symm_implies g, eval (rational_theta_series M τ) P = 0) → eval x P = 0) → ∃ τ ∈ symm_implies g, valid_params_probabilistic_independence_bounds (rational_theta_series M τ) x
  sep : ∀ τ ∈ symm_implies g, ∀ τ' ∈ symm_implies g, valid_params_probabilistic_independence_bounds (rational_theta_series M τ) (rational_theta_series M τ') → ∃ γ ∈ lift_matrix_invariance g M, τ' = multiplicative_action_instance γ.1 τ
  gamma_component_divisibility : ∀ γ ∈ lift_matrix_invariance g M, approx_mod_integer (2 * M) γ.1 1 ∨ approx_mod_integer (2 * M) γ.1 (-1)
  derivative_injectivity : ∀ τ ∈ symm_implies g, ∀ (Δ : triplet_structure g) (s : ℂ), Δ.IsSymm →
    (∀ i, deriv (fun t : ℂ => rational_theta_series M (τ + t • Δ) i) 0 = s * rational_theta_series M τ i) → Δ = 0
def divisibility_base_property : Prop := ∀ g (c : ℝ), 0 < c → chain_threshold_structure fun M => 4 ∣ M ∧ ∃ 𝒯, Base g M c 𝒯
def self_referential_property : Prop := ∀ g, ∃ c : ℝ, 0 < c ∧ ∀ τ ∈ symm_implies g, ∃ γ : multiplicative_submultiplicative g, hermite_reduction_conditions c (multiplicative_action_instance γ.1 τ)
def analytic_zariski_dense_extension : Prop := ∀ (κ : Type) [Fintype κ] (P : Ideal (MvPolynomial κ ℂ)) (h : MvPolynomial κ ℂ)
  (n : ℕ) (A : Set (κ → ℂ)), P.IsPrime → vanishingIdeal ℂ A = P →
  (∀ q : Fin (n + 1) → MvPolynomial κ ℂ, ∃ R : MvPolynomial (Fin (n + 1)) ℂ, R ≠ 0 ∧ aeval q R ∈ P) →
  (∀ x ∈ closure A, eval x h ≠ 0 → x ∈ A) →
  (∀ x ∈ A, eval x h ≠ 0 → ∃ (Φ : (Fin n → ℂ) → κ → ℂ) (r : ℝ), 0 < r ∧ Φ 0 = x ∧
    DifferentiableOn ℂ Φ (Metric.ball 0 r) ∧ Function.Injective (fderiv ℂ Φ 0) ∧
    ∀ w ∈ Metric.ball (0 : Fin n → ℂ) r, Φ w ∈ A) →
  ∀ x ∈ zeroLocus ℂ P, eval x h ≠ 0 → x ∈ A

def good_uniformization_hypotheses : Prop := ∀ g, chain_threshold_structure fun M => ∀ (τ : ℂ → triplet_structure g) (c₀ : separating_model_data g M), is_good_embedding_p_adic_galois_framework τ →
  (∀ t ∈ Metric.ball (0 : ℂ) 1, rational_theta_series M (τ t) c₀ ≠ 0) → ∃ 𝔩 : Lie g, compatible_tau_lie 𝔩 (τ 0) ∧
    (∀ t ∈ Metric.ball (0 : ℂ) 1, τ t ∈ shifted_set 𝔩 (τ 0)) ∧
    ∀ a b, is_algebraically_dependent a (matrix_eq_entrywise τ) → is_algebraically_dependent b (fun t => growth_factor_growth_sequence_moments M c₀ (τ t)) → product_height 𝔩 (τ 0) + 1 ≤ a + b
def bounded_lattice_approximation : Prop := ∀ g, chain_threshold_structure fun M => ∀ W : Set (triplet_structure g), is_irreducible_component_irreducible_component_dimension_3 (unrestricted_homogeneous_eval_set M) W →
  ∃ (B : Set (triplet_structure g)) (h : triplet_structure g → ℂ) (𝔩 : Lie g), B ⊆ W ∧ h ∈ unrestricted_homogeneous_eval_set M ∧ (∃ τ ∈ W, h τ ≠ 0) ∧
    (∀ τ ∈ W, h τ ≠ 0 → τ ∈ jet_universe_contains_special_set (lift_matrix_invariance g M) B) ∧
    (∀ M', ∀ f ∈ unrestricted_homogeneous_eval_set M', ∀ f' ∈ unrestricted_homogeneous_eval_set M', (∀ τ ∈ B, f τ * f' τ = 0) →
      (∀ τ ∈ B, f τ = 0) ∨ ∀ τ ∈ B, f' τ = 0) ∧
    (∀ τ ∈ B, stewart_theorem_identity 𝔩 τ ∧ B ⊆ shifted_set 𝔩 τ) ∧
    ∀ A ∈ 𝔩, ∃ (n : ℕ) (c : Fin n → ℚ) (γ : Fin n → multiplicative_submultiplicative g),
      (∀ i, γ i ∈ lift_matrix_invariance g M ∧ ∀ τ ∈ B, multiplicative_action_instance (γ i).1 τ ∈ B) ∧ ∀ Y : matrix_over g ℚ, anti_commutes_with_J Y →
        A * Y - Y * A = ∑ i, c i • (omega_is_good (γ i).1 * Y * omega_is_good (γ i)⁻¹.1 - Y)
def counting_bound_abc_analytic_foundation : Prop := ∀ g, chain_threshold_structure fun M => ∀ (V : Set (triplet_structure g)) (c ε : ℝ), ring_like_structure_on_relation (unrestricted_homogeneous_eval_set M) V → 0 < c → 0 < ε →
  ∃ C : ℝ, ∀ (T : ℝ) (S : Finset (triplet_structure g)) (v : triplet_structure g → indexed_function g ℤ), 1 ≤ T →
    (∀ p ∈ S, p ∈ V ∧ hermite_reduction_conditions c p ∧ good_matrix_predicate ((v p).map (Int.cast : ℤ → ℂ)) p ∧ ∀ a b, |(v p a b : ℝ)| ≤ T) →
    C * T ^ ε < S.card → ∃ p ∈ S, ∃ p' ∈ S, ∃ (τ : ℂ → triplet_structure g) (w : ℂ → indexed_function g ℂ),
      is_good_embedding_p_adic_galois_framework τ ∧ smooth_decay_condition (matrix_eq_entrywise w) ∧ τ 0 = p ∧ w 0 = (v p').map (Int.cast : ℤ → ℂ) ∧ is_algebraically_dependent 1 (matrix_eq_entrywise w) ∧
        ∀ t ∈ Metric.ball (0 : ℂ) 1, τ t ∈ V ∧ good_matrix_predicate (w t) (τ t)
def lie_dimension_bound (F : Subfield ℂ) (M : ℕ) (V : Set (triplet_structure g)) : Prop := ∃ c κ : ℕ, ∀ d : ℕ, ∀ τ ∈ V, bounded_field_degree F M d τ →
  ∃ (𝔥 : Lie g) (N : ℕ), good_sequence_properties 𝔥 τ ∧ product_height 𝔥 τ = sd τ ∧ valuation_divisibility_property_bounded_integer_matrix_constructions (𝔥 : Set (matrix_over g ℚ)) N ∧ N ≤ c * d ^ κ
def trivial_spectrum : Prop := ∀ g, chain_threshold_structure fun M => lie_dimension_bound ⊥ M (symm_implies g)

def self_referential_minimal_divisor : Prop := ∀ g, chain_threshold_structure fun M => ∀ (σ : ℂ ≃+* ℂ), ∀ τ ∈ symm_implies g, ∃ τ' u, is_Galois_equivariant_pair σ τ τ' u ∧
  ∃ k : ℤ, u (2 * M ^ 2) = fromBlocks (k • 1) 0 0 1 ∧ σ (ex (1 / (2 * M ^ 2))) = ex (k / (2 * M ^ 2))
def automorphism_symplectic_coherence_matrix_quadratic_form_bounds : Prop := ∀ g σ (τ τ' τ'' : triplet_structure g) u u'' (α : matrix_over g ℚ), α ∈ symplecticGroup (Fin g) ℚ →
  is_Galois_equivariant_pair σ τ τ' u → is_Galois_equivariant_pair σ (mobius_transform_matrix_quadratic_form_bounds α τ) τ'' u'' →
    ∃ β ∈ symplecticGroup (Fin g) ℚ, canonical_submodule_pair u u'' α β ∧ τ'' = mobius_transform_matrix_quadratic_form_bounds β τ'
def automorphism_inverse_symplectic_matrix_quadratic_form_bounds : Prop := ∀ g σ (τ τ' : triplet_structure g) u, is_Galois_equivariant_pair σ τ τ' u →
  (∃ u', is_Galois_equivariant_pair σ.symm τ' τ u' ∧ ∀ N, 0 < N → approx_mod_integer N (u' N * u N) 1) ∧
  ∀ φ : matrix_over g ℚ, cast_to_complex τ * toR φ = toR φ * cast_to_complex τ → ∃ φ', canonical_submodule_pair u u φ φ' ∧ cast_to_complex τ' * toR φ' = toR φ' * cast_to_complex τ'
def automorphism_transitivity_and_group_action_matrix_quadratic_form_bounds : Prop := ∀ g, (∀ σ σ' (τ τ' τ'' : triplet_structure g) u u', is_Galois_equivariant_pair σ τ τ' u → is_Galois_equivariant_pair σ' τ' τ'' u' →
    is_Galois_equivariant_pair (σ.trans σ') τ τ'' fun N => u' N * u N) ∧
  ∀ γ : multiplicative_submultiplicative g, ∀ τ ∈ symm_implies g, approx_mod_integer 4 γ.1 1 ∨ approx_mod_integer 4 γ.1 (-1) → is_Galois_equivariant_pair (RingEquiv.refl ℂ) τ (multiplicative_action_instance γ.1 τ) fun _ => γ.1
def master_axioms : Prop := ∀ g, chain_threshold_structure fun M => ∀ (𝔩 : Lie g) τ, compatible_tau_lie 𝔩 τ →
  is_irreducible_component_irreducible_component_dimension_3 (unrestricted_homogeneous_eval_set M) (jet_universe_contains_special_set (lift_matrix_invariance g M) (shifted_set 𝔩 τ)) ∧ dim (unrestricted_homogeneous_eval_set M) (jet_universe_contains_special_set (lift_matrix_invariance g M) (shifted_set 𝔩 τ)) = product_height 𝔩 τ
def lie_lattice_transfer_property_matrix_quadratic_form_bounds : Prop := ∀ g σ (τ τ' : triplet_structure g) u, is_Galois_equivariant_pair σ τ τ' u → sd τ' = sd τ ∧
  ∀ 𝔩 : Lie g, stewart_theorem_identity 𝔩 τ → ∃ coset_elem : Lie g, stewart_theorem_identity coset_elem τ' ∧ perm_agreeing_below u 𝔩 coset_elem ∧
    Module.finrank ℚ coset_elem = Module.finrank ℚ 𝔩 ∧ product_height coset_elem τ' = product_height 𝔩 τ ∧ (𝔩 ≤ minimal_sub_object τ → coset_elem ≤ minimal_sub_object τ') ∧
    ∀ τ₁ ∈ shifted_set 𝔩 τ, ∃ τ₁' ∈ shifted_set coset_elem τ', ∃ u₁, is_Galois_equivariant_pair σ τ₁ τ₁' u₁ ∧ ∀ N, 0 < N → ∃ γ : multiplicative_submultiplicative g,
      approx_mod_integer 4 γ.1 1 ∧ multiplicative_action_instance γ.1 '' shifted_set coset_elem τ' = shifted_set coset_elem τ' ∧ approx_mod_integer N (u₁ N) (γ.1 * u N)
def def_integral_approximation_bound : Prop := ∀ g (c : ℝ), 0 < c → ∃ C : ℝ, ∀ (𝔩 : Lie g) τ N, hermite_reduction_conditions c τ → compatible_tau_lie 𝔩 τ →
  valuation_divisibility_property_bounded_integer_matrix_constructions (𝔩 : Set (matrix_over g ℚ)) N → ∃ v : indexed_function g ℤ, (∀ a b, |(v a b : ℝ)| ≤ C * N ^ 2) ∧
    ∀ A : matrix_over g ℤ, omega_is_good (primrec_fst_of_tuple v A) ∈ 𝔩 ∧ ∀ Y ∈ 𝔩, (((N : ℚ) • omega_is_good A - omega_is_good (primrec_fst_of_tuple v A)) * Y).trace = 0
def morphism_pair_property : Prop := ∀ g, chain_threshold_structure fun M => structural_properties (unrestricted_homogeneous_eval_set M) (lift_matrix_invariance g M) ∧ finite_witness_set (unrestricted_homogeneous_eval_set M) (lift_matrix_invariance g M)

end matrix_quadratic_form_bounds
