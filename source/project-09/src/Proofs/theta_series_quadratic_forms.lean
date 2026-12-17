import Proofs.symplectic_modular_forms

noncomputable section
namespace matrix_quadratic_form_bounds
open Matrix Complex MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

abbrev fin_g_coproduct (g : ℕ) := Fin g ⊕ Fin g
abbrev Lie (g : ℕ) := LieSubalgebra ℚ (matrix_bundle g ℚ)
abbrev connected_decomposition_group_action (g M : ℕ) := fin_g_coproduct g → Fin M
abbrev indexed_function (g : ℕ) (R : Type) := Matrix (fin_g_coproduct g × fin_g_coproduct g) (fin_g_coproduct g × fin_g_coproduct g) R
variable {g : ℕ}

def ex (z : ℂ) : ℂ := exp (2 * Real.pi * I * z)
def sc_nnreal (τ : tree_truncation_data g) (y : fin_g_coproduct g → ℚ) : ℂ :=
  ∑' n : Fin g → ℤ, let a : Fin g → ℂ := fun j => -(y (.inr j) : ℂ)
    let u : Fin g → ℂ := fun j => n j + a j
    let b : Fin g → ℂ := fun j => (y (.inl j) : ℂ)
    ex (u ⬝ᵥ τ *ᵥ u / 2 + u ⬝ᵥ b - a ⬝ᵥ b / 2)
def rational_theta_series (M : ℕ) (τ : tree_truncation_data g) (c : connected_decomposition_group_action g M) : ℂ := sc_nnreal τ fun i => ((c i : ℕ) : ℚ) / M
def homogeneous_eval_set (K : Set ℂ) (M : ℕ) : Set (tree_truncation_data g → ℂ) :=
  {f | ∃ (k : ℕ) (P : MvPolynomial (connected_decomposition_group_action g M) ℂ), P.IsHomogeneous k ∧ (∀ m, P.coeff m ∈ K) ∧
    f = fun τ => eval (rational_theta_series M τ) P}
def unrestricted_homogeneous_eval_set (M : ℕ) : Set (tree_truncation_data g → ℂ) := homogeneous_eval_set Set.univ M
def sieve_parameter_conditions {κ : Type} (x y : κ → ℂ) : Prop := ∃ s : ℂ, s ≠ 0 ∧ y = s • x
def stab_u (g M : ℕ) : Subgroup (multiplicative_submultiplicative g) :=
  Subgroup.closure {γ | ∀ τ ∈ set_of_positive_definite_symmetric g, sieve_parameter_conditions (rational_theta_series M τ) (rational_theta_series M (base_tag_true γ.1 τ))}
def orbit_action (Γ : Subgroup (multiplicative_submultiplicative g)) (X : Set (tree_truncation_data g)) : Set (tree_truncation_data g) := {τ | ∃ γ ∈ Γ, ∃ τ' ∈ X, τ = base_tag_true γ.1 τ'}
def chain_threshold_structure (P : ℕ → Prop) : Prop := ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M, 0 < M → M₀ ∣ M → P M
def ratio_def (M : ℕ) (c₀ : connected_decomposition_group_action g M) (τ : tree_truncation_data g) (c : connected_decomposition_group_action g M) : ℂ := rational_theta_series M τ c / rational_theta_series M τ c₀
def bounded_field_degree (F : Subfield ℂ) (M d : ℕ) (τ : tree_truncation_data g) : Prop :=
  ∃ L : IntermediateField F ℂ, FiniteDimensional F L ∧ Module.finrank F L ≤ d ∧
    ∀ c₀ c, ratio_def M c₀ τ c ∈ L
def mobius_transform_matrix_quadratic_form_bounds (α : matrix_bundle g ℚ) (τ : tree_truncation_data g) : tree_truncation_data g :=
  ((α.map (Rat.cast : ℚ → ℂ)).toBlocks₁₁ * τ + (α.map (Rat.cast : ℚ → ℂ)).toBlocks₁₂) *
    ((α.map (Rat.cast : ℚ → ℂ)).toBlocks₂₁ * τ + (α.map (Rat.cast : ℚ → ℂ)).toBlocks₂₂)⁻¹
def reduced_tau_conditions (c : ℝ) (τ : tree_truncation_data g) : Prop :=
  τ ∈ set_of_positive_definite_symmetric g ∧ (∀ i, c ≤ (τ i i).im) ∧ (∀ i j, c * |(τ i j).im| ≤ (τ i i).im) ∧
    (∀ m : Fin g → ℝ, c * ∑ i, (τ i i).im * m i ^ 2 ≤ m ⬝ᵥ τ.map im *ᵥ m) ∧ ∀ i j, |(τ i j).re| ≤ 1 / 2

def tau_to_symplectic (τ : tree_truncation_data g) : matrix_bundle g ℝ :=
  fromBlocks (τ.map re * (τ.map im)⁻¹) (-(τ.map im + τ.map re * (τ.map im)⁻¹ * τ.map re))
    (τ.map im)⁻¹ (-((τ.map im)⁻¹ * τ.map re))
def toR (A : matrix_bundle g ℚ) : matrix_bundle g ℝ := A.map (Rat.cast : ℚ → ℝ)
def int_to_rat_matrix (A : matrix_bundle g ℤ) : matrix_bundle g ℚ := A.map (Int.cast : ℤ → ℚ)
def anti_commutes_with_J {R : Type} [CommRing R] (A : matrix_bundle g R) : Prop := Aᵀ * J (Fin g) R + J (Fin g) R * A = 0
def lie_algebra_symplectic (𝔩 : Lie g) : Prop := ∀ A ∈ 𝔩, anti_commutes_with_J A
abbrev real_span_lie (𝔩 : Lie g) : Submodule ℝ (matrix_bundle g ℝ) := real_span_of_rational_set (𝔩 : Set (matrix_bundle g ℚ))
def compatible_tau_lie (𝔩 : Lie g) (τ : tree_truncation_data g) : Prop :=
  τ ∈ set_of_positive_definite_symmetric g ∧ lie_algebra_symplectic 𝔩 ∧ ∀ A ∈ 𝔩, tau_to_symplectic τ * toR A - toR A * tau_to_symplectic τ ∈ real_span_lie 𝔩
def centralizer_kernel (τ : tree_truncation_data g) : Submodule ℝ (matrix_bundle g ℝ) :=
  LinearMap.ker (LinearMap.mulLeft ℝ (tau_to_symplectic τ) + LinearMap.mulRight ℝ (tau_to_symplectic τ))
def coset_by_lie (𝔩 : Lie g) (τ₀ : tree_truncation_data g) : Set (tree_truncation_data g) := {τ ∈ set_of_positive_definite_symmetric g | tau_to_symplectic τ - tau_to_symplectic τ₀ ∈ real_span_lie 𝔩}
def half_dim_intersection (𝔩 : Lie g) (τ : tree_truncation_data g) : ℕ := Module.finrank ℝ ↥(real_span_lie 𝔩 ⊓ centralizer_kernel τ) / 2
def stewart_theorem_identity (𝔩 : Lie g) (τ : tree_truncation_data g) : Prop := compatible_tau_lie 𝔩 τ ∧ ∀ coset_elem : Lie g, real_span_lie 𝔩 ⊓ centralizer_kernel τ ≤ real_span_lie coset_elem → 𝔩 ≤ coset_elem
def good_sequence_properties (𝔥 : Lie g) (τ : tree_truncation_data g) : Prop := τ ∈ set_of_positive_definite_symmetric g ∧ lie_algebra_symplectic 𝔥 ∧ tau_to_symplectic τ ∈ real_span_lie 𝔥
def submodule_from_submodule (τ : tree_truncation_data g) : Lie g := sInf {𝔥 | tau_to_symplectic τ ∈ real_span_lie 𝔥}
def sd (τ : tree_truncation_data g) : ℕ := half_dim_intersection (submodule_from_submodule τ) τ
def is_dense_orbit_condition (U : Set (matrix_bundle g ℚ)) (N : ℕ) : Prop :=
  0 < N ∧ ∀ A : matrix_bundle g ℤ, ∃ B : matrix_bundle g ℤ, int_to_rat_matrix B ∈ U ∧ ∀ Y ∈ U, (((N : ℚ) • int_to_rat_matrix A - int_to_rat_matrix B) * Y).trace = 0
def matrix_growth_condition_closure (τ : tree_truncation_data g) : Prop := τ ∈ set_of_positive_definite_symmetric g ∧ ∃ t : matrix_bundle g ℚ, anti_commutes_with_J t ∧
  ∀ A : matrix_bundle g ℚ, anti_commutes_with_J A → A * t = t * A → tau_to_symplectic τ * toR A = toR A * tau_to_symplectic τ

def approx_mod_integer (N : ℕ) (A B : matrix_bundle g ℤ) : Prop := ∀ i j, (N : ℤ) ∣ (A - B) i j
structure is_Galois_equivariant_pair (σ : ℂ ≃+* ℂ) (τ τ' : tree_truncation_data g) (u : ℕ → matrix_bundle g ℤ) : Prop where
  src : τ ∈ set_of_positive_definite_symmetric g
  tgt : τ' ∈ set_of_positive_definite_symmetric g
  galois_equivariant_pair_implies_approx_sequence : ∀ N N', 0 < N' → N ∣ N' → approx_mod_integer N (u N) (u N')
  mul : ∀ N : ℕ, 0 < N → ∃ k : ℤ, σ (ex (1 / N)) = ex (k / N) ∧
    approx_mod_integer N ((u N)ᵀ * J (Fin g) ℤ * u N) (k • J (Fin g) ℤ)
  val : ∃ κ : ℂ, κ ≠ 0 ∧ ∀ N N' : ℕ, 0 < N' → 2 * N ^ 2 ∣ N' → ∀ y : fin_g_coproduct g → ℤ,
    σ (sc_nnreal τ fun i => (y i : ℚ) / N) = κ * sc_nnreal τ' fun i => ((u N' *ᵥ y) i : ℚ) / N
def canonical_submodule_pair (u₁ sum_problem_instance_parameters : ℕ → matrix_bundle g ℤ) (α β : matrix_bundle g ℚ) : Prop :=
  ∃ (D : ℕ) (A B : matrix_bundle g ℤ), 0 < D ∧ int_to_rat_matrix A = (D : ℚ) • α ∧ int_to_rat_matrix B = (D : ℚ) • β ∧
    ∀ N, 0 < N → approx_mod_integer N (sum_problem_instance_parameters N * A) (B * u₁ N)
def permutation_agreement_data (u : ℕ → matrix_bundle g ℤ) (U U' : Set (matrix_bundle g ℚ)) : Prop :=
  ∀ N, 0 < N → ∀ A : matrix_bundle g ℤ, int_to_rat_matrix A ∈ U → ∃ B : matrix_bundle g ℤ, int_to_rat_matrix B ∈ U' ∧ approx_mod_integer N (u N * A) (B * u N)

def is_differentiable_family {κ : Type} (f : ℂ → κ → ℂ) : Prop := ∀ i, DifferentiableOn ℂ (fun t => f t i) (Metric.ball 0 1)
def is_algebraically_dependent {κ : Type} (r : ℕ) (f : ℂ → κ → ℂ) : Prop :=
  ∀ j : Fin (r + 1) → κ, ∃ P : MvPolynomial (Fin (r + 1)) ℂ, P ≠ 0 ∧
    ∀ t ∈ Metric.ball (0 : ℂ) 1, eval (fun i => f t (j i)) P = 0
def entropy_entropy_decomposition_determinant {κ : Type} (A : ℂ → Matrix κ κ ℂ) (t : ℂ) (p : κ × κ) : ℂ := A t p.1 p.2
def germ_structure_main_theorem (τ : ℂ → tree_truncation_data g) : Prop :=
  is_differentiable_family (entropy_entropy_decomposition_determinant τ) ∧ (∀ t ∈ Metric.ball (0 : ℂ) 1, τ t ∈ set_of_positive_definite_symmetric g) ∧ ∃ t ∈ Metric.ball (0 : ℂ) 1, τ t ≠ τ 0
def pairing_action {R : Type} [CommRing R] (v : indexed_function g R) (Y : matrix_bundle g R) : matrix_bundle g R :=
  Matrix.of fun i j => ∑ q : fin_g_coproduct g × fin_g_coproduct g, v (i, j) q * Y q.1 q.2
def tau_matrix (τ : tree_truncation_data g) : Matrix (Fin g) (fin_g_coproduct g) ℂ := fromCols (1 : tree_truncation_data g) (-τ)
def extract_row_from_torus (τ : tree_truncation_data g) : Matrix (fin_g_coproduct g) (Fin g) ℂ := fromRows τ (1 : tree_truncation_data g)
def is_orthogonal_all_levels (v : indexed_function g ℂ) (τ : tree_truncation_data g) : Prop := ∀ Y : matrix_bundle g ℂ,
  (tau_matrix τ * Y * extract_row_from_torus τ = 0 → tau_matrix τ * pairing_action v Y * extract_row_from_torus τ = 0) ∧
  (tau_matrix τ * Y = 0 ∧ Y * extract_row_from_torus τ = 0 → tau_matrix τ * pairing_action v Y = 0 ∧ pairing_action v Y * extract_row_from_torus τ = 0)

structure Base (g M : ℕ) (c : ℝ) (𝒯 : Finset (Finset (connected_decomposition_group_action g M))) : Prop where
  gaussians_is_gaussian : ∀ i, DifferentiableOn ℂ (fun τ : Fin g → Fin g → ℂ => rational_theta_series M (Matrix.of τ) i)
    {τ | Matrix.of τ ∈ set_of_positive_definite_symmetric g}
  card : ∀ T ∈ 𝒯, T.card = 4 ^ g
  mono : ∀ γ : multiplicative_submultiplicative g, ∃ (π : connected_decomposition_group_action g M ≃ connected_decomposition_group_action g M) (ζ : connected_decomposition_group_action g M → ℂ), (∀ i, ζ i ^ (8 * M ^ 2) = 1) ∧
    (∀ T ∈ 𝒯, T.map π.toEmbedding ∈ 𝒯) ∧ ∀ τ ∈ set_of_positive_definite_symmetric g, ∃ s : ℂ, s ^ (16 * M ^ 2) = (den γ.1 τ).det ^ (8 * M ^ 2) ∧
      ∀ i, rational_theta_series M (base_tag_true γ.1 τ) (π i) = s * ζ i * rational_theta_series M τ i
  finset_sum_zf : ∀ τ ∈ set_of_positive_definite_symmetric g, ∃ T ∈ 𝒯, ∏ i ∈ T, rational_theta_series M τ i ≠ 0
  decay : ∃ C δ : ℝ, 0 < δ ∧ ∀ τ, reduced_tau_conditions c τ → (∃ i, δ ≤ ‖rational_theta_series M τ i‖) ∧ (∀ i, ‖rational_theta_series M τ i‖ ≤ C) ∧
    ∀ T ∈ 𝒯, ‖∏ i ∈ T, rational_theta_series M τ i‖ ≤ C * Real.exp (-(δ * ∑ i, (τ i i).im))
  image : ∀ x : connected_decomposition_group_action g M → ℂ, (∃ T ∈ 𝒯, ∏ i ∈ T, x i ≠ 0) →
    (∀ (k : ℕ) (P : MvPolynomial (connected_decomposition_group_action g M) ℂ), P.IsHomogeneous k →
      (∀ τ ∈ set_of_positive_definite_symmetric g, eval (rational_theta_series M τ) P = 0) → eval x P = 0) → ∃ τ ∈ set_of_positive_definite_symmetric g, sieve_parameter_conditions (rational_theta_series M τ) x
  sep : ∀ τ ∈ set_of_positive_definite_symmetric g, ∀ τ' ∈ set_of_positive_definite_symmetric g, sieve_parameter_conditions (rational_theta_series M τ) (rational_theta_series M τ') → ∃ γ ∈ stab_u g M, τ' = base_tag_true γ.1 τ
  poly_congruent_mod_uniformizer_implies_divisibility : ∀ γ ∈ stab_u g M, approx_mod_integer (2 * M) γ.1 1 ∨ approx_mod_integer (2 * M) γ.1 (-1)
  derivative_injectivity : ∀ τ ∈ set_of_positive_definite_symmetric g, ∀ (Δ : tree_truncation_data g) (s : ℂ), Δ.IsSymm →
    (∀ i, deriv (fun t : ℂ => rational_theta_series M (τ + t • Δ) i) 0 = s * rational_theta_series M τ i) → Δ = 0
def base_exists_for_all_c_matrix_quadratic_form_bounds : Prop := ∀ g (c : ℝ), 0 < c → chain_threshold_structure fun M => 4 ∣ M ∧ ∃ 𝒯, Base g M c 𝒯
def torus_shift_covering : Prop := ∀ g, ∃ c : ℝ, 0 < c ∧ ∀ τ ∈ set_of_positive_definite_symmetric g, ∃ γ : multiplicative_submultiplicative g, reduced_tau_conditions c (base_tag_true γ.1 τ)
def analytic_zariski_dense_extension : Prop := ∀ (κ : Type) [Fintype κ] (P : Ideal (MvPolynomial κ ℂ)) (h : MvPolynomial κ ℂ)
  (n : ℕ) (A : Set (κ → ℂ)), P.IsPrime → vanishingIdeal ℂ A = P →
  (∀ q : Fin (n + 1) → MvPolynomial κ ℂ, ∃ R : MvPolynomial (Fin (n + 1)) ℂ, R ≠ 0 ∧ aeval q R ∈ P) →
  (∀ x ∈ closure A, eval x h ≠ 0 → x ∈ A) →
  (∀ x ∈ A, eval x h ≠ 0 → ∃ (Φ : (Fin n → ℂ) → κ → ℂ) (r : ℝ), 0 < r ∧ Φ 0 = x ∧
    DifferentiableOn ℂ Φ (Metric.ball 0 r) ∧ Function.Injective (fderiv ℂ Φ 0) ∧
    ∀ w ∈ Metric.ball (0 : Fin n → ℂ) r, Φ w ∈ A) →
  ∀ x ∈ zeroLocus ℂ P, eval x h ≠ 0 → x ∈ A

def good_uniformization_hypotheses : Prop := ∀ g, chain_threshold_structure fun M => ∀ (τ : ℂ → tree_truncation_data g) (c₀ : connected_decomposition_group_action g M), germ_structure_main_theorem τ →
  (∀ t ∈ Metric.ball (0 : ℂ) 1, rational_theta_series M (τ t) c₀ ≠ 0) → ∃ 𝔩 : Lie g, compatible_tau_lie 𝔩 (τ 0) ∧
    (∀ t ∈ Metric.ball (0 : ℂ) 1, τ t ∈ coset_by_lie 𝔩 (τ 0)) ∧
    ∀ a b, is_algebraically_dependent a (entropy_entropy_decomposition_determinant τ) → is_algebraically_dependent b (fun t => ratio_def M c₀ (τ t)) → half_dim_intersection 𝔩 (τ 0) + 1 ≤ a + b
def bounded_lattice_approximation : Prop := ∀ g, chain_threshold_structure fun M => ∀ W : Set (tree_truncation_data g), is_irreducible_component_matrix_quadratic_form_bounds (unrestricted_homogeneous_eval_set M) W →
  ∃ (B : Set (tree_truncation_data g)) (h : tree_truncation_data g → ℂ) (𝔩 : Lie g), B ⊆ W ∧ h ∈ unrestricted_homogeneous_eval_set M ∧ (∃ τ ∈ W, h τ ≠ 0) ∧
    (∀ τ ∈ W, h τ ≠ 0 → τ ∈ orbit_action (stab_u g M) B) ∧
    (∀ M', ∀ f ∈ unrestricted_homogeneous_eval_set M', ∀ f' ∈ unrestricted_homogeneous_eval_set M', (∀ τ ∈ B, f τ * f' τ = 0) →
      (∀ τ ∈ B, f τ = 0) ∨ ∀ τ ∈ B, f' τ = 0) ∧
    (∀ τ ∈ B, stewart_theorem_identity 𝔩 τ ∧ B ⊆ coset_by_lie 𝔩 τ) ∧
    ∀ A ∈ 𝔩, ∃ (n : ℕ) (c : Fin n → ℚ) (γ : Fin n → multiplicative_submultiplicative g),
      (∀ i, γ i ∈ stab_u g M ∧ ∀ τ ∈ B, base_tag_true (γ i).1 τ ∈ B) ∧ ∀ Y : matrix_bundle g ℚ, anti_commutes_with_J Y →
        A * Y - Y * A = ∑ i, c i • (int_to_rat_matrix (γ i).1 * Y * int_to_rat_matrix (γ i)⁻¹.1 - Y)
def diophantine_approximation_on_set_matrix_quadratic_form_bounds : Prop := ∀ g, chain_threshold_structure fun M => ∀ (V : Set (tree_truncation_data g)) (c ε : ℝ), ring_like_structure_on_relation (unrestricted_homogeneous_eval_set M) V → 0 < c → 0 < ε →
  ∃ C : ℝ, ∀ (T : ℝ) (S : Finset (tree_truncation_data g)) (v : tree_truncation_data g → indexed_function g ℤ), 1 ≤ T →
    (∀ p ∈ S, p ∈ V ∧ reduced_tau_conditions c p ∧ is_orthogonal_all_levels ((v p).map (Int.cast : ℤ → ℂ)) p ∧ ∀ a b, |(v p a b : ℝ)| ≤ T) →
    C * T ^ ε < S.card → ∃ p ∈ S, ∃ p' ∈ S, ∃ (τ : ℂ → tree_truncation_data g) (w : ℂ → indexed_function g ℂ),
      germ_structure_main_theorem τ ∧ is_differentiable_family (entropy_entropy_decomposition_determinant w) ∧ τ 0 = p ∧ w 0 = (v p').map (Int.cast : ℤ → ℂ) ∧ is_algebraically_dependent 1 (entropy_entropy_decomposition_determinant w) ∧
        ∀ t ∈ Metric.ball (0 : ℂ) 1, τ t ∈ V ∧ is_orthogonal_all_levels (w t) (τ t)
def lie_dimension_bound (F : Subfield ℂ) (M : ℕ) (V : Set (tree_truncation_data g)) : Prop := ∃ c κ : ℕ, ∀ d : ℕ, ∀ τ ∈ V, bounded_field_degree F M d τ →
  ∃ (𝔥 : Lie g) (N : ℕ), good_sequence_properties 𝔥 τ ∧ half_dim_intersection 𝔥 τ = sd τ ∧ is_dense_orbit_condition (𝔥 : Set (matrix_bundle g ℚ)) N ∧ N ≤ c * d ^ κ
def lie_bound_for_torus : Prop := ∀ g, chain_threshold_structure fun M => lie_dimension_bound ⊥ M (set_of_positive_definite_symmetric g)

def field_automorphism_compatibility : Prop := ∀ g, chain_threshold_structure fun M => ∀ (σ : ℂ ≃+* ℂ), ∀ τ ∈ set_of_positive_definite_symmetric g, ∃ τ' u, is_Galois_equivariant_pair σ τ τ' u ∧
  ∃ k : ℤ, u (2 * M ^ 2) = fromBlocks (k • 1) 0 0 1 ∧ σ (ex (1 / (2 * M ^ 2))) = ex (k / (2 * M ^ 2))
def automorphism_symplectic_coherence_matrix_quadratic_form_bounds : Prop := ∀ g σ (τ τ' τ'' : tree_truncation_data g) u u'' (α : matrix_bundle g ℚ), α ∈ symplecticGroup (Fin g) ℚ →
  is_Galois_equivariant_pair σ τ τ' u → is_Galois_equivariant_pair σ (mobius_transform_matrix_quadratic_form_bounds α τ) τ'' u'' →
    ∃ β ∈ symplecticGroup (Fin g) ℚ, canonical_submodule_pair u u'' α β ∧ τ'' = mobius_transform_matrix_quadratic_form_bounds β τ'
def automorphism_inverse_symplectic_matrix_quadratic_form_bounds : Prop := ∀ g σ (τ τ' : tree_truncation_data g) u, is_Galois_equivariant_pair σ τ τ' u →
  (∃ u', is_Galois_equivariant_pair σ.symm τ' τ u' ∧ ∀ N, 0 < N → approx_mod_integer N (u' N * u N) 1) ∧
  ∀ φ : matrix_bundle g ℚ, tau_to_symplectic τ * toR φ = toR φ * tau_to_symplectic τ → ∃ φ', canonical_submodule_pair u u φ φ' ∧ tau_to_symplectic τ' * toR φ' = toR φ' * tau_to_symplectic τ'
def automorphism_transitivity_and_group_action_matrix_quadratic_form_bounds : Prop := ∀ g, (∀ σ σ' (τ τ' τ'' : tree_truncation_data g) u u', is_Galois_equivariant_pair σ τ τ' u → is_Galois_equivariant_pair σ' τ' τ'' u' →
    is_Galois_equivariant_pair (σ.trans σ') τ τ'' fun N => u' N * u N) ∧
  ∀ γ : multiplicative_submultiplicative g, ∀ τ ∈ set_of_positive_definite_symmetric g, approx_mod_integer 4 γ.1 1 ∨ approx_mod_integer 4 γ.1 (-1) → is_Galois_equivariant_pair (RingEquiv.refl ℂ) τ (base_tag_true γ.1 τ) fun _ => γ.1
def lie_orbit_dimension_formula : Prop := ∀ g, chain_threshold_structure fun M => ∀ (𝔩 : Lie g) τ, compatible_tau_lie 𝔩 τ →
  is_irreducible_component_matrix_quadratic_form_bounds (unrestricted_homogeneous_eval_set M) (orbit_action (stab_u g M) (coset_by_lie 𝔩 τ)) ∧ dim (unrestricted_homogeneous_eval_set M) (orbit_action (stab_u g M) (coset_by_lie 𝔩 τ)) = half_dim_intersection 𝔩 τ
def lie_lattice_transfer_property_matrix_quadratic_form_bounds : Prop := ∀ g σ (τ τ' : tree_truncation_data g) u, is_Galois_equivariant_pair σ τ τ' u → sd τ' = sd τ ∧
  ∀ 𝔩 : Lie g, stewart_theorem_identity 𝔩 τ → ∃ coset_elem : Lie g, stewart_theorem_identity coset_elem τ' ∧ permutation_agreement_data u 𝔩 coset_elem ∧
    Module.finrank ℚ coset_elem = Module.finrank ℚ 𝔩 ∧ half_dim_intersection coset_elem τ' = half_dim_intersection 𝔩 τ ∧ (𝔩 ≤ submodule_from_submodule τ → coset_elem ≤ submodule_from_submodule τ') ∧
    ∀ τ₁ ∈ coset_by_lie 𝔩 τ, ∃ τ₁' ∈ coset_by_lie coset_elem τ', ∃ u₁, is_Galois_equivariant_pair σ τ₁ τ₁' u₁ ∧ ∀ N, 0 < N → ∃ γ : multiplicative_submultiplicative g,
      approx_mod_integer 4 γ.1 1 ∧ base_tag_true γ.1 '' coset_by_lie coset_elem τ' = coset_by_lie coset_elem τ' ∧ approx_mod_integer N (u₁ N) (γ.1 * u N)
def bounded_lie_approximation_property_matrix_quadratic_form_bounds : Prop := ∀ g (c : ℝ), 0 < c → ∃ C : ℝ, ∀ (𝔩 : Lie g) τ N, reduced_tau_conditions c τ → compatible_tau_lie 𝔩 τ →
  is_dense_orbit_condition (𝔩 : Set (matrix_bundle g ℚ)) N → ∃ v : indexed_function g ℤ, (∀ a b, |(v a b : ℝ)| ≤ C * N ^ 2) ∧
    ∀ A : matrix_bundle g ℤ, int_to_rat_matrix (pairing_action v A) ∈ 𝔩 ∧ ∀ Y ∈ 𝔩, (((N : ℚ) • int_to_rat_matrix A - int_to_rat_matrix (pairing_action v A)) * Y).trace = 0
def morphism_pair_property : Prop := ∀ g, chain_threshold_structure fun M => main_hypotheses_matrix_quadratic_form_bounds (unrestricted_homogeneous_eval_set M) (stab_u g M) ∧ finite_witness_set (unrestricted_homogeneous_eval_set M) (stab_u g M)

end matrix_quadratic_form_bounds
