import Proofs.symplectic_modular_forms

noncomputable section
namespace matrix_quadratic_form_bounds
open Matrix Complex MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

abbrev fin_g_coproduct (g : ℕ) := Fin g ⊕ Fin g
abbrev Lie (g : ℕ) := LieSubalgebra ℚ (real_matrix g ℚ)
abbrev extended_index_type_sieve_bilinear_intersection_axioms (g M : ℕ) := fin_g_coproduct g → Fin M
abbrev indexed_function (g : ℕ) (R : Type) := Matrix (fin_g_coproduct g × fin_g_coproduct g) (fin_g_coproduct g × fin_g_coproduct g) R
variable {g : ℕ}

def ex (z : ℂ) : ℂ := exp (2 * Real.pi * I * z)
def coefficient_true_branch (τ : valuation_ring_structure g) (y : fin_g_coproduct g → ℚ) : ℂ :=
  ∑' n : Fin g → ℤ, let a : Fin g → ℂ := fun j => -(y (.inr j) : ℂ)
    let u : Fin g → ℂ := fun j => n j + a j
    let b : Fin g → ℂ := fun j => (y (.inl j) : ℂ)
    ex (u ⬝ᵥ τ *ᵥ u / 2 + u ⬝ᵥ b - a ⬝ᵥ b / 2)
def rational_theta_series (M : ℕ) (τ : valuation_ring_structure g) (c : extended_index_type_sieve_bilinear_intersection_axioms g M) : ℂ := coefficient_true_branch τ fun i => ((c i : ℕ) : ℚ) / M
def homogeneous_eval_set (K : Set ℂ) (M : ℕ) : Set (valuation_ring_structure g → ℂ) :=
  {f | ∃ (k : ℕ) (P : MvPolynomial (extended_index_type_sieve_bilinear_intersection_axioms g M) ℂ), P.IsHomogeneous k ∧ (∀ m, P.coeff m ∈ K) ∧
    f = fun τ => eval (rational_theta_series M τ) P}
def unrestricted_homogeneous_eval_set (M : ℕ) : Set (valuation_ring_structure g → ℂ) := homogeneous_eval_set Set.univ M
def sieve_parameter_conditions {κ : Type} (x y : κ → ℂ) : Prop := ∃ s : ℂ, s ≠ 0 ∧ y = s • x
def stab_u (g M : ℕ) : Subgroup (multiplicative_submultiplicative g) :=
  Subgroup.closure {γ | ∀ τ ∈ symm_implies g, sieve_parameter_conditions (rational_theta_series M τ) (rational_theta_series M (H_det_one γ.1 τ))}
def orbit_action (Γ : Subgroup (multiplicative_submultiplicative g)) (X : Set (valuation_ring_structure g)) : Set (valuation_ring_structure g) := {τ | ∃ γ ∈ Γ, ∃ τ' ∈ X, τ = H_det_one γ.1 τ'}
def chain_threshold_structure (P : ℕ → Prop) : Prop := ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M, 0 < M → M₀ ∣ M → P M
def boltzmann_factor (M : ℕ) (c₀ : extended_index_type_sieve_bilinear_intersection_axioms g M) (τ : valuation_ring_structure g) (c : extended_index_type_sieve_bilinear_intersection_axioms g M) : ℂ := rational_theta_series M τ c / rational_theta_series M τ c₀
def bounded_degree_ultraproduct_valuation_measure (F : Subfield ℂ) (M d : ℕ) (τ : valuation_ring_structure g) : Prop :=
  ∃ L : IntermediateField F ℂ, FiniteDimensional F L ∧ Module.finrank F L ≤ d ∧
    ∀ c₀ c, boltzmann_factor M c₀ τ c ∈ L
def mobius_transform_matrix_quadratic_form_bounds (α : real_matrix g ℚ) (τ : valuation_ring_structure g) : valuation_ring_structure g :=
  ((α.map (Rat.cast : ℚ → ℂ)).toBlocks₁₁ * τ + (α.map (Rat.cast : ℚ → ℂ)).toBlocks₁₂) *
    ((α.map (Rat.cast : ℚ → ℂ)).toBlocks₂₁ * τ + (α.map (Rat.cast : ℚ → ℂ)).toBlocks₂₂)⁻¹
def hermite_reduction_conditions (c : ℝ) (τ : valuation_ring_structure g) : Prop :=
  τ ∈ symm_implies g ∧ (∀ i, c ≤ (τ i i).im) ∧ (∀ i j, c * |(τ i j).im| ≤ (τ i i).im) ∧
    (∀ m : Fin g → ℝ, c * ∑ i, (τ i i).im * m i ^ 2 ≤ m ⬝ᵥ τ.map im *ᵥ m) ∧ ∀ i j, |(τ i j).re| ≤ 1 / 2

def cast_to_complex (τ : valuation_ring_structure g) : real_matrix g ℝ :=
  fromBlocks (τ.map re * (τ.map im)⁻¹) (-(τ.map im + τ.map re * (τ.map im)⁻¹ * τ.map re))
    (τ.map im)⁻¹ (-((τ.map im)⁻¹ * τ.map re))
def toR (A : real_matrix g ℚ) : real_matrix g ℝ := A.map (Rat.cast : ℚ → ℝ)
def int_to_rat_matrix (A : real_matrix g ℤ) : real_matrix g ℚ := A.map (Int.cast : ℤ → ℚ)
def subring_second_projection_condition {R : Type} [CommRing R] (A : real_matrix g R) : Prop := Aᵀ * J (Fin g) R + J (Fin g) R * A = 0
def anti_commuting_with_J (𝔩 : Lie g) : Prop := ∀ A ∈ 𝔩, subring_second_projection_condition A
abbrev real_span_lie (𝔩 : Lie g) : Submodule ℝ (real_matrix g ℝ) := real_span_of_rational_set (𝔩 : Set (real_matrix g ℚ))
def compatible_tau_lie (𝔩 : Lie g) (τ : valuation_ring_structure g) : Prop :=
  τ ∈ symm_implies g ∧ anti_commuting_with_J 𝔩 ∧ ∀ A ∈ 𝔩, cast_to_complex τ * toR A - toR A * cast_to_complex τ ∈ real_span_lie 𝔩
def P_monotone_decreasing (τ : valuation_ring_structure g) : Submodule ℝ (real_matrix g ℝ) :=
  LinearMap.ker (LinearMap.mulLeft ℝ (cast_to_complex τ) + LinearMap.mulRight ℝ (cast_to_complex τ))
def shifted_set (𝔩 : Lie g) (τ₀ : valuation_ring_structure g) : Set (valuation_ring_structure g) := {τ ∈ symm_implies g | cast_to_complex τ - cast_to_complex τ₀ ∈ real_span_lie 𝔩}
def ex_mem_degree_sum (𝔩 : Lie g) (τ : valuation_ring_structure g) : ℕ := Module.finrank ℝ ↥(real_span_lie 𝔩 ⊓ P_monotone_decreasing τ) / 2
def stewart_theorem_identity (𝔩 : Lie g) (τ : valuation_ring_structure g) : Prop := compatible_tau_lie 𝔩 τ ∧ ∀ coset_elem : Lie g, real_span_lie 𝔩 ⊓ P_monotone_decreasing τ ≤ real_span_lie coset_elem → 𝔩 ≤ coset_elem
def good_sequence_properties (𝔥 : Lie g) (τ : valuation_ring_structure g) : Prop := τ ∈ symm_implies g ∧ anti_commuting_with_J 𝔥 ∧ cast_to_complex τ ∈ real_span_lie 𝔥
def minimal_sub_object (τ : valuation_ring_structure g) : Lie g := sInf {𝔥 | cast_to_complex τ ∈ real_span_lie 𝔥}
def sd (τ : valuation_ring_structure g) : ℕ := ex_mem_degree_sum (minimal_sub_object τ) τ
def is_dense_orbit_condition (U : Set (real_matrix g ℚ)) (N : ℕ) : Prop :=
  0 < N ∧ ∀ A : real_matrix g ℤ, ∃ B : real_matrix g ℤ, int_to_rat_matrix B ∈ U ∧ ∀ Y ∈ U, (((N : ℚ) • int_to_rat_matrix A - int_to_rat_matrix B) * Y).trace = 0
def trivial_ad_span_condition (τ : valuation_ring_structure g) : Prop := τ ∈ symm_implies g ∧ ∃ t : real_matrix g ℚ, subring_second_projection_condition t ∧
  ∀ A : real_matrix g ℚ, subring_second_projection_condition A → A * t = t * A → cast_to_complex τ * toR A = toR A * cast_to_complex τ

def approx_mod_integer (N : ℕ) (A B : real_matrix g ℤ) : Prop := ∀ i j, (N : ℤ) ∣ (A - B) i j
structure is_Galois_equivariant_pair (σ : ℂ ≃+* ℂ) (τ τ' : valuation_ring_structure g) (u : ℕ → real_matrix g ℤ) : Prop where
  src : τ ∈ symm_implies g
  tgt : τ' ∈ symm_implies g
  zmod_cast_compatibility : ∀ N N', 0 < N' → N ∣ N' → approx_mod_integer N (u N) (u N')
  mul : ∀ N : ℕ, 0 < N → ∃ k : ℤ, σ (ex (1 / N)) = ex (k / N) ∧
    approx_mod_integer N ((u N)ᵀ * J (Fin g) ℤ * u N) (k • J (Fin g) ℤ)
  val : ∃ κ : ℂ, κ ≠ 0 ∧ ∀ N N' : ℕ, 0 < N' → 2 * N ^ 2 ∣ N' → ∀ y : fin_g_coproduct g → ℤ,
    σ (coefficient_true_branch τ fun i => (y i : ℚ) / N) = κ * coefficient_true_branch τ' fun i => ((u N' *ᵥ y) i : ℚ) / N
def shift_invariant_data (u₁ sum_problem_instance_parameters : ℕ → real_matrix g ℤ) (α β : real_matrix g ℚ) : Prop :=
  ∃ (D : ℕ) (A B : real_matrix g ℤ), 0 < D ∧ int_to_rat_matrix A = (D : ℚ) • α ∧ int_to_rat_matrix B = (D : ℚ) • β ∧
    ∀ N, 0 < N → approx_mod_integer N (sum_problem_instance_parameters N * A) (B * u₁ N)
def permutation_agreement_data (u : ℕ → real_matrix g ℤ) (U U' : Set (real_matrix g ℚ)) : Prop :=
  ∀ N, 0 < N → ∀ A : real_matrix g ℤ, int_to_rat_matrix A ∈ U → ∃ B : real_matrix g ℤ, int_to_rat_matrix B ∈ U' ∧ approx_mod_integer N (u N * A) (B * u N)

def structure_differentiable_at_zero {κ : Type} (f : ℂ → κ → ℂ) : Prop := ∀ i, DifferentiableOn ℂ (fun t => f t i) (Metric.ball 0 1)
def is_algebraically_dependent {κ : Type} (r : ℕ) (f : ℂ → κ → ℂ) : Prop :=
  ∀ j : Fin (r + 1) → κ, ∃ P : MvPolynomial (Fin (r + 1)) ℂ, P ≠ 0 ∧
    ∀ t ∈ Metric.ball (0 : ℂ) 1, eval (fun i => f t (j i)) P = 0
def zero_adjoined_range {κ : Type} (A : ℂ → Matrix κ κ ℂ) (t : ℂ) (p : κ × κ) : ℂ := A t p.1 p.2
def germ_structure_main_theorem (τ : ℂ → valuation_ring_structure g) : Prop :=
  structure_differentiable_at_zero (zero_adjoined_range τ) ∧ (∀ t ∈ Metric.ball (0 : ℂ) 1, τ t ∈ symm_implies g) ∧ ∃ t ∈ Metric.ball (0 : ℂ) 1, τ t ≠ τ 0
def primrec_fst_of_tuple {R : Type} [CommRing R] (v : indexed_function g R) (Y : real_matrix g R) : real_matrix g R :=
  Matrix.of fun i j => ∑ q : fin_g_coproduct g × fin_g_coproduct g, v (i, j) q * Y q.1 q.2
def tau_matrix (τ : valuation_ring_structure g) : Matrix (Fin g) (fin_g_coproduct g) ℂ := fromCols (1 : valuation_ring_structure g) (-τ)
def extract_row_from_torus (τ : valuation_ring_structure g) : Matrix (fin_g_coproduct g) (Fin g) ℂ := fromRows τ (1 : valuation_ring_structure g)
def good_matrix_predicate (v : indexed_function g ℂ) (τ : valuation_ring_structure g) : Prop := ∀ Y : real_matrix g ℂ,
  (tau_matrix τ * Y * extract_row_from_torus τ = 0 → tau_matrix τ * primrec_fst_of_tuple v Y * extract_row_from_torus τ = 0) ∧
  (tau_matrix τ * Y = 0 ∧ Y * extract_row_from_torus τ = 0 → tau_matrix τ * primrec_fst_of_tuple v Y = 0 ∧ primrec_fst_of_tuple v Y * extract_row_from_torus τ = 0)

structure Base (g M : ℕ) (c : ℝ) (𝒯 : Finset (Finset (extended_index_type_sieve_bilinear_intersection_axioms g M))) : Prop where
  c_prime_is_valid : ∀ i, DifferentiableOn ℂ (fun τ : Fin g → Fin g → ℂ => rational_theta_series M (Matrix.of τ) i)
    {τ | Matrix.of τ ∈ symm_implies g}
  card : ∀ T ∈ 𝒯, T.card = 4 ^ g
  mono : ∀ γ : multiplicative_submultiplicative g, ∃ (π : extended_index_type_sieve_bilinear_intersection_axioms g M ≃ extended_index_type_sieve_bilinear_intersection_axioms g M) (ζ : extended_index_type_sieve_bilinear_intersection_axioms g M → ℂ), (∀ i, ζ i ^ (8 * M ^ 2) = 1) ∧
    (∀ T ∈ 𝒯, T.map π.toEmbedding ∈ 𝒯) ∧ ∀ τ ∈ symm_implies g, ∃ s : ℂ, s ^ (16 * M ^ 2) = (den γ.1 τ).det ^ (8 * M ^ 2) ∧
      ∀ i, rational_theta_series M (H_det_one γ.1 τ) (π i) = s * ζ i * rational_theta_series M τ i
  chi_extended : ∀ τ ∈ symm_implies g, ∃ T ∈ 𝒯, ∏ i ∈ T, rational_theta_series M τ i ≠ 0
  decay : ∃ C δ : ℝ, 0 < δ ∧ ∀ τ, hermite_reduction_conditions c τ → (∃ i, δ ≤ ‖rational_theta_series M τ i‖) ∧ (∀ i, ‖rational_theta_series M τ i‖ ≤ C) ∧
    ∀ T ∈ 𝒯, ‖∏ i ∈ T, rational_theta_series M τ i‖ ≤ C * Real.exp (-(δ * ∑ i, (τ i i).im))
  image : ∀ x : extended_index_type_sieve_bilinear_intersection_axioms g M → ℂ, (∃ T ∈ 𝒯, ∏ i ∈ T, x i ≠ 0) →
    (∀ (k : ℕ) (P : MvPolynomial (extended_index_type_sieve_bilinear_intersection_axioms g M) ℂ), P.IsHomogeneous k →
      (∀ τ ∈ symm_implies g, eval (rational_theta_series M τ) P = 0) → eval x P = 0) → ∃ τ ∈ symm_implies g, sieve_parameter_conditions (rational_theta_series M τ) x
  sep : ∀ τ ∈ symm_implies g, ∀ τ' ∈ symm_implies g, sieve_parameter_conditions (rational_theta_series M τ) (rational_theta_series M τ') → ∃ γ ∈ stab_u g M, τ' = H_det_one γ.1 τ
  poly_congruent_mod_uniformizer_implies_divisibility : ∀ γ ∈ stab_u g M, approx_mod_integer (2 * M) γ.1 1 ∨ approx_mod_integer (2 * M) γ.1 (-1)
  injective_linear_preserves_rank : ∀ τ ∈ symm_implies g, ∀ (Δ : valuation_ring_structure g) (s : ℂ), Δ.IsSymm →
    (∀ i, deriv (fun t : ℂ => rational_theta_series M (τ + t • Δ) i) 0 = s * rational_theta_series M τ i) → Δ = 0
def base_transfer_along_lift : Prop := ∀ g (c : ℝ), 0 < c → chain_threshold_structure fun M => 4 ∣ M ∧ ∃ 𝒯, Base g M c 𝒯
def torus_shift_covering : Prop := ∀ g, ∃ c : ℝ, 0 < c ∧ ∀ τ ∈ symm_implies g, ∃ γ : multiplicative_submultiplicative g, hermite_reduction_conditions c (H_det_one γ.1 τ)
def analytic_zariski_dense_extension : Prop := ∀ (κ : Type) [Fintype κ] (P : Ideal (MvPolynomial κ ℂ)) (h : MvPolynomial κ ℂ)
  (n : ℕ) (A : Set (κ → ℂ)), P.IsPrime → vanishingIdeal ℂ A = P →
  (∀ q : Fin (n + 1) → MvPolynomial κ ℂ, ∃ R : MvPolynomial (Fin (n + 1)) ℂ, R ≠ 0 ∧ aeval q R ∈ P) →
  (∀ x ∈ closure A, eval x h ≠ 0 → x ∈ A) →
  (∀ x ∈ A, eval x h ≠ 0 → ∃ (Φ : (Fin n → ℂ) → κ → ℂ) (r : ℝ), 0 < r ∧ Φ 0 = x ∧
    DifferentiableOn ℂ Φ (Metric.ball 0 r) ∧ Function.Injective (fderiv ℂ Φ 0) ∧
    ∀ w ∈ Metric.ball (0 : Fin n → ℂ) r, Φ w ∈ A) →
  ∀ x ∈ zeroLocus ℂ P, eval x h ≠ 0 → x ∈ A

def good_uniformization_hypotheses : Prop := ∀ g, chain_threshold_structure fun M => ∀ (τ : ℂ → valuation_ring_structure g) (c₀ : extended_index_type_sieve_bilinear_intersection_axioms g M), germ_structure_main_theorem τ →
  (∀ t ∈ Metric.ball (0 : ℂ) 1, rational_theta_series M (τ t) c₀ ≠ 0) → ∃ 𝔩 : Lie g, compatible_tau_lie 𝔩 (τ 0) ∧
    (∀ t ∈ Metric.ball (0 : ℂ) 1, τ t ∈ shifted_set 𝔩 (τ 0)) ∧
    ∀ a b, is_algebraically_dependent a (zero_adjoined_range τ) → is_algebraically_dependent b (fun t => boltzmann_factor M c₀ (τ t)) → ex_mem_degree_sum 𝔩 (τ 0) + 1 ≤ a + b
def proper_valuation_subring : Prop := ∀ g, chain_threshold_structure fun M => ∀ W : Set (valuation_ring_structure g), is_irreducible_component_irreducible_component_dimension_3 (unrestricted_homogeneous_eval_set M) W →
  ∃ (B : Set (valuation_ring_structure g)) (h : valuation_ring_structure g → ℂ) (𝔩 : Lie g), B ⊆ W ∧ h ∈ unrestricted_homogeneous_eval_set M ∧ (∃ τ ∈ W, h τ ≠ 0) ∧
    (∀ τ ∈ W, h τ ≠ 0 → τ ∈ orbit_action (stab_u g M) B) ∧
    (∀ M', ∀ f ∈ unrestricted_homogeneous_eval_set M', ∀ f' ∈ unrestricted_homogeneous_eval_set M', (∀ τ ∈ B, f τ * f' τ = 0) →
      (∀ τ ∈ B, f τ = 0) ∨ ∀ τ ∈ B, f' τ = 0) ∧
    (∀ τ ∈ B, stewart_theorem_identity 𝔩 τ ∧ B ⊆ shifted_set 𝔩 τ) ∧
    ∀ A ∈ 𝔩, ∃ (n : ℕ) (c : Fin n → ℚ) (γ : Fin n → multiplicative_submultiplicative g),
      (∀ i, γ i ∈ stab_u g M ∧ ∀ τ ∈ B, H_det_one (γ i).1 τ ∈ B) ∧ ∀ Y : real_matrix g ℚ, subring_second_projection_condition Y →
        A * Y - Y * A = ∑ i, c i • (int_to_rat_matrix (γ i).1 * Y * int_to_rat_matrix (γ i)⁻¹.1 - Y)
def countable_fields : Prop := ∀ g, chain_threshold_structure fun M => ∀ (V : Set (valuation_ring_structure g)) (c ε : ℝ), ring_like_structure_on_relation (unrestricted_homogeneous_eval_set M) V → 0 < c → 0 < ε →
  ∃ C : ℝ, ∀ (T : ℝ) (S : Finset (valuation_ring_structure g)) (v : valuation_ring_structure g → indexed_function g ℤ), 1 ≤ T →
    (∀ p ∈ S, p ∈ V ∧ hermite_reduction_conditions c p ∧ good_matrix_predicate ((v p).map (Int.cast : ℤ → ℂ)) p ∧ ∀ a b, |(v p a b : ℝ)| ≤ T) →
    C * T ^ ε < S.card → ∃ p ∈ S, ∃ p' ∈ S, ∃ (τ : ℂ → valuation_ring_structure g) (w : ℂ → indexed_function g ℂ),
      germ_structure_main_theorem τ ∧ structure_differentiable_at_zero (zero_adjoined_range w) ∧ τ 0 = p ∧ w 0 = (v p').map (Int.cast : ℤ → ℂ) ∧ is_algebraically_dependent 1 (zero_adjoined_range w) ∧
        ∀ t ∈ Metric.ball (0 : ℂ) 1, τ t ∈ V ∧ good_matrix_predicate (w t) (τ t)
def lie_dimension_bound (F : Subfield ℂ) (M : ℕ) (V : Set (valuation_ring_structure g)) : Prop := ∃ c κ : ℕ, ∀ d : ℕ, ∀ τ ∈ V, bounded_degree_ultraproduct_valuation_measure F M d τ →
  ∃ (𝔥 : Lie g) (N : ℕ), good_sequence_properties 𝔥 τ ∧ ex_mem_degree_sum 𝔥 τ = sd τ ∧ is_dense_orbit_condition (𝔥 : Set (real_matrix g ℚ)) N ∧ N ≤ c * d ^ κ
def trivial_spectrum : Prop := ∀ g, chain_threshold_structure fun M => lie_dimension_bound ⊥ M (symm_implies g)

def field_automorphism_compatibility : Prop := ∀ g, chain_threshold_structure fun M => ∀ (σ : ℂ ≃+* ℂ), ∀ τ ∈ symm_implies g, ∃ τ' u, is_Galois_equivariant_pair σ τ τ' u ∧
  ∃ k : ℤ, u (2 * M ^ 2) = fromBlocks (k • 1) 0 0 1 ∧ σ (ex (1 / (2 * M ^ 2))) = ex (k / (2 * M ^ 2))
def automorphism_symplectic_coherence_matrix_quadratic_form_bounds : Prop := ∀ g σ (τ τ' τ'' : valuation_ring_structure g) u u'' (α : real_matrix g ℚ), α ∈ symplecticGroup (Fin g) ℚ →
  is_Galois_equivariant_pair σ τ τ' u → is_Galois_equivariant_pair σ (mobius_transform_matrix_quadratic_form_bounds α τ) τ'' u'' →
    ∃ β ∈ symplecticGroup (Fin g) ℚ, shift_invariant_data u u'' α β ∧ τ'' = mobius_transform_matrix_quadratic_form_bounds β τ'
def automorphism_inverse_symplectic_matrix_quadratic_form_bounds : Prop := ∀ g σ (τ τ' : valuation_ring_structure g) u, is_Galois_equivariant_pair σ τ τ' u →
  (∃ u', is_Galois_equivariant_pair σ.symm τ' τ u' ∧ ∀ N, 0 < N → approx_mod_integer N (u' N * u N) 1) ∧
  ∀ φ : real_matrix g ℚ, cast_to_complex τ * toR φ = toR φ * cast_to_complex τ → ∃ φ', shift_invariant_data u u φ φ' ∧ cast_to_complex τ' * toR φ' = toR φ' * cast_to_complex τ'
def automorphism_transitivity_and_group_action_matrix_quadratic_form_bounds : Prop := ∀ g, (∀ σ σ' (τ τ' τ'' : valuation_ring_structure g) u u', is_Galois_equivariant_pair σ τ τ' u → is_Galois_equivariant_pair σ' τ' τ'' u' →
    is_Galois_equivariant_pair (σ.trans σ') τ τ'' fun N => u' N * u N) ∧
  ∀ γ : multiplicative_submultiplicative g, ∀ τ ∈ symm_implies g, approx_mod_integer 4 γ.1 1 ∨ approx_mod_integer 4 γ.1 (-1) → is_Galois_equivariant_pair (RingEquiv.refl ℂ) τ (H_det_one γ.1 τ) fun _ => γ.1
def master_axioms : Prop := ∀ g, chain_threshold_structure fun M => ∀ (𝔩 : Lie g) τ, compatible_tau_lie 𝔩 τ →
  is_irreducible_component_irreducible_component_dimension_3 (unrestricted_homogeneous_eval_set M) (orbit_action (stab_u g M) (shifted_set 𝔩 τ)) ∧ dim (unrestricted_homogeneous_eval_set M) (orbit_action (stab_u g M) (shifted_set 𝔩 τ)) = ex_mem_degree_sum 𝔩 τ
def lie_lattice_transfer_property_matrix_quadratic_form_bounds : Prop := ∀ g σ (τ τ' : valuation_ring_structure g) u, is_Galois_equivariant_pair σ τ τ' u → sd τ' = sd τ ∧
  ∀ 𝔩 : Lie g, stewart_theorem_identity 𝔩 τ → ∃ coset_elem : Lie g, stewart_theorem_identity coset_elem τ' ∧ permutation_agreement_data u 𝔩 coset_elem ∧
    Module.finrank ℚ coset_elem = Module.finrank ℚ 𝔩 ∧ ex_mem_degree_sum coset_elem τ' = ex_mem_degree_sum 𝔩 τ ∧ (𝔩 ≤ minimal_sub_object τ → coset_elem ≤ minimal_sub_object τ') ∧
    ∀ τ₁ ∈ shifted_set 𝔩 τ, ∃ τ₁' ∈ shifted_set coset_elem τ', ∃ u₁, is_Galois_equivariant_pair σ τ₁ τ₁' u₁ ∧ ∀ N, 0 < N → ∃ γ : multiplicative_submultiplicative g,
      approx_mod_integer 4 γ.1 1 ∧ H_det_one γ.1 '' shifted_set coset_elem τ' = shifted_set coset_elem τ' ∧ approx_mod_integer N (u₁ N) (γ.1 * u N)
def def_integral_approximation_bound : Prop := ∀ g (c : ℝ), 0 < c → ∃ C : ℝ, ∀ (𝔩 : Lie g) τ N, hermite_reduction_conditions c τ → compatible_tau_lie 𝔩 τ →
  is_dense_orbit_condition (𝔩 : Set (real_matrix g ℚ)) N → ∃ v : indexed_function g ℤ, (∀ a b, |(v a b : ℝ)| ≤ C * N ^ 2) ∧
    ∀ A : real_matrix g ℤ, int_to_rat_matrix (primrec_fst_of_tuple v A) ∈ 𝔩 ∧ ∀ Y ∈ 𝔩, (((N : ℚ) • int_to_rat_matrix A - int_to_rat_matrix (primrec_fst_of_tuple v A)) * Y).trace = 0
def morphism_pair_property : Prop := ∀ g, chain_threshold_structure fun M => soundness_predicate (unrestricted_homogeneous_eval_set M) (stab_u g M) ∧ finite_witness_set (unrestricted_homogeneous_eval_set M) (stab_u g M)

end matrix_quadratic_form_bounds
