import Proofs.lattice_complexity_bound

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.implication_chain_framework
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space bounded_height_framework.E.structure_lt_m

def nonempty_solution_with_pi_bound_implication_chain_framework : Prop :=
  ∀ {A : matroid_structure_entropy_decomposition_determinant_3} {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → integer_valued_function) (z : σ → ℝ) (α γ : σ) (y : A.M.F) (ρ k H : ℕ)
    (N : Fin k → ℤ) (π : ℝ),
    realizes_L Z z π → α ≠ γ → Function.Injective N → (∀ v, |N v| ≤ H) → 1 ≤ H → A.finite_step_range_condition y → matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y ρ →
    Nonempty (theta_structure_torus_fourier_theta_series Z α γ y ρ k N H (2 * π + 2 * H * Real.exp (z γ - z α)))

def nonempty_solution_with_pi_prime_bound : Prop :=
  ∀ {A : matroid_structure_entropy_decomposition_determinant_3} {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → integer_valued_function) (α γ : σ) (y : A.M.F) (ρ k H : ℕ)
    (N : Fin k → ℤ) (π' : ℝ),
    (∀ δ, Loc (Z δ)) → 0 ≤ π' → (∀ v, trace_sequence (measure_m_equals_opaque_constant Z) (measure_m_equals_opaque_constant (unit_from_truncation Z α γ 1 (N v))) ≤ π') → Function.Injective N →
    (∀ v, |N v| ≤ H) → 1 ≤ H → A.finite_step_range_condition y → matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y ρ → Nonempty (theta_structure_torus_fourier_theta_series Z α γ y ρ k N H π')

def dependent_set_measure_bound : Prop :=
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → integer_valued_function) (α γ : σ) (I I' : Finset pair_index_type_entropy_decomposition_determinant) (x c π : ℝ) (χ : ℤ),
    α ≠ γ → entropy_decomposition_matrix_word_quotient_entropy_3 (fun _ : Unit => Z α) (fun _ => x) I' → Disjoint I I' → (∀ δ, δ ≠ α → DependsOn (Z δ) (I : Set pair_index_type_entropy_decomposition_determinant)) →
    probability_x (fun ω => Real.exp c < |(Z γ ω : ℝ)|) ≤ π → trace_sequence (measure_m_equals_opaque_constant Z) (measure_m_equals_opaque_constant (unit_from_truncation Z α γ 1 χ)) ≤ π + 2 * |(χ : ℝ)| * Real.exp (c - x)

def solution_element_property_implication_chain_framework : Prop :=
  ∀ {A : matroid_structure_entropy_decomposition_determinant_3} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → integer_valued_function} {α γ : σ} {y : A.M.F} {ρ k H : ℕ}
    {N : Fin k → ℤ} {π' : ℝ} (F : theta_structure_torus_fourier_theta_series Z α γ y ρ k N H π') (s : ℤ × ℤ), F.base_change_data s → F.E.bounded_prime_predicate (imag_det_def s)

def implication_chains_a_b : Prop :=
  ∀ {A : matroid_structure_entropy_decomposition_determinant_3} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → integer_valued_function} {α γ : σ} {y : A.M.F} {ρ k H : ℕ}
    {N : Fin k → ℤ} {π' : ℝ} (F : theta_structure_torus_fourier_theta_series Z α γ y ρ k N H π') {d : entropy_structure A} {n : ℕ} (S : chain_threshold_structure d n) (s : ℤ × ℤ),
    A.finite_step_range_condition y → F.base_change_data s → A.finite_step_range_condition (F.box_sum_over_finite_set s) ∧ matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (F.box_sum_over_finite_set s) (k * ρ) ∧ (F.box_sum_over_finite_set s).step_mean = k * y.step_mean ∧
      d.D (F.box_sum_over_finite_set s) ≤ F.step_integral S + (k * ρ : ℝ) ^ 2 * ht s

def prop_image_constant_weight : Prop :=
  ∀ {A : matroid_structure_entropy_decomposition_determinant_3} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → integer_valued_function} {α γ : σ} {y : A.M.F} {ρ k H : ℕ}
    {N : Fin k → ℤ} {π' : ℝ} (F : theta_structure_torus_fourier_theta_series Z α γ y ρ k N H π') (s s' : ℤ × ℤ), F.base_change_data s → F.base_change_data s' → p_adic_norm_formula (F.box_sum_over_finite_set s).is_rat_of = p_adic_norm_formula (F.box_sum_over_finite_set s').is_rat_of

def prop_main_transfer_estimate : Prop :=
  ∀ {A : matroid_structure_entropy_decomposition_determinant_3} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → integer_valued_function} {α γ : σ} {y : A.M.F} {ρ k H : ℕ}
    {N : Fin k → ℤ} {π' : ℝ} (F : theta_structure_torus_fourier_theta_series Z α γ y ρ k N H π') {d : entropy_structure A} {n : ℕ} (S : chain_threshold_structure d n) (s : ℤ × ℤ) (a : σ × Fin n → ℝ≥0) (e p m T : ℝ),
    0 < n → α ≠ γ → (∀ δ, Loc (Z δ)) → A.finite_step_range_condition y → multiplicative_homomorphism_structure S Z a y e p m →
    interleave_condition (fun j => a (α, j)) (fun j => a (γ, j)) → 0 < k → 2 * k + 8 ≤ S.pmin ∧ 2 * H < S.pmin → F.base_change_data s →
    ht s + Real.log (H + 1) ≤ T →
    let δ := k * e + √(4 * (k * ρ) * S.η)
    let μ := lift_sum_formula n S.κ (fun j => a (α, j)) - lift_sum_formula n S.κ (fun j => a (γ, j)) + S.threshold_function k (∑ x, (a x : ℝ))
    let m' := m + 4 * (k * ρ) * F.step_integral S / S.η + 2 * (k + 1) * T
    multiplicative_homomorphism_structure S (unit_from_truncation Z α γ s.2 s.1) a ((k : ℝ≥0)⁻¹ • F.box_sum_over_finite_set s) (δ / k + √(2 * μ / k)) (p - π') m' ∧
      ∀ m'', compatible_family_truncated_gauge_approximation S Z (p - π') m'' → m' + m'' < S.W.card →
        k * h_mu_property S a 0 ^ 2 - μ - δ * h_mu_property S a 0 ≤ p_adic_norm_formula (F.box_sum_over_finite_set s).is_rat_of * h_mu_property S a 0 ∧ p_adic_norm_formula (F.box_sum_over_finite_set s).is_rat_of ≤ k * h_mu_property S a 0 + δ

def prop_pmt_transfer_estimate : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : probabilistic_independence_bounds.alg_closure_zmod_p_probabilistic_independence_bounds p) (n : ℕ) (ζ : greedy_basis_inductive W n) (κ κ₁ : ℝ) (l : ℝ≥0)
    {σ : Type} [Fintype σ] [DecidableEq σ] (α γ : σ) (a : σ × Fin n → ℝ≥0) (k : ℕ) (e e₀ b : ℝ)
    (E : σ → saturation_set → ZMod (p ^ n)) (N : Fin k → ℤ) (s₁ s₂ : ℤ) (u : Fin k → W.M.F) (x : W.M.F),
    minkowski_functional_axioms ζ κ κ₁ l → minkowski_lower_bound_condition ζ κ α γ a k e → 0 < n → α ≠ γ → 0 < k → proper_analytic_action_data (fun ω α => E α ω) →
    Function.Injective (fun v => (N v : ZMod p)) → ¬ (p : ℤ) ∣ s₂ →
    (∀ v, dist (u v) (ζ (Function.update E α fun ω => E α ω + (N v : ZMod (p ^ n)) * E γ ω) a) ≤ e₀) →
    dist x (mackey_prime_characteristic (K := AlgebraicClosure (ZMod p)) p (fun v => embed_zmod_to_algebraic_closure (N v : ZMod p)) u (embed_zmod_to_algebraic_closure ((s₁ : ZMod p) / s₂))) ≤ b →
    let true_side_finset := Function.update E α fun ω => (s₂ : ZMod (p ^ n)) * E α ω + (s₁ : ZMod (p ^ n)) * E γ ω
    let r := p_adic_norm_formula (ζ E a)
    let δ := k * e₀ + b
    let μ := lift_sum_formula n κ (fun j => a (α, j)) - lift_sum_formula n κ (fun j => a (γ, j)) + e
    k * r ^ 2 - μ - δ * r ≤ fin_sum_inclusion x (ζ true_side_finset a) ∧ dist ((k : ℝ≥0)⁻¹ • x) (ζ true_side_finset a) ≤ δ / k + √(2 * μ / k) ∧
      p_adic_norm_formula x ≤ k * r + δ

def degree_weight_identities : Prop :=
  ∀ {A : matroid_structure_entropy_decomposition_determinant_3} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → integer_valued_function} {α γ : σ} {y : A.M.F} {ρ k H : ℕ}
    {N : Fin k → ℤ} {π' : ℝ} (F : theta_structure_torus_fourier_theta_series Z α γ y ρ k N H π') {d : entropy_structure A} {n : ℕ} (S : chain_threshold_structure d n) (s : ℤ × ℤ) (T : ℝ),
    F.base_change_data s → 2 * H < S.pmin → ht s + Real.log (H + 1) ≤ T →
    S.weight_exception_sum_bound (4 * (k * ρ) * F.step_integral S / S.η + 2 * (k + 1) * T) fun P =>
      ¬ ((P : ℕ) : ℤ) ∣ s.2 ∧ Function.Injective (fun v => (N v : ZMod P)) ∧
      (∀ v, ((s.1 - N v * s.2 : ℤ) : ZMod P) ≠ 0) ∧
      dist (A.field_map P (F.box_sum_over_finite_set s)) (mackey_prime_characteristic (K := AlgebraicClosure (ZMod P)) P (fun v => embed_zmod_to_algebraic_closure (N v : ZMod P))
        (fun v => A.field_map P (F.E.z v)) (embed_zmod_to_algebraic_closure ((s.1 : ZMod P) / s.2))) ≤ √(4 * (k * ρ) * S.η)

def scaled_distance_bounds : Prop :=
  ∀ {A : matroid_structure_entropy_decomposition_determinant_3} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → integer_valued_function} {α γ : σ} {y : A.M.F} {ρ k H : ℕ}
    {N : Fin k → ℤ} {π' : ℝ} (F : theta_structure_torus_fourier_theta_series Z α γ y ρ k N H π') {d : entropy_structure A} {n : ℕ} (S : chain_threshold_structure d n),
    A.finite_step_range_condition y → 2 ≤ k → (∀ v, N v < 0) → ∃ τ₀ : Nat.Primes → ℝ, (∀ ℓ, 0 ≤ τ₀ ℓ) ∧
      (∀ t : Finset Nat.Primes, ∑ ℓ ∈ t, τ₀ ℓ * Real.log (ℓ : ℕ) ≤ F.step_integral S) ∧
      ∀ (ℓ : Nat.Primes) (u : ℕ), 0 < u →
        let m : ℝ≥0 := padicValInt ℓ u
        dist ((A.pl ℓ).nonunit_iff_valuation_lt_one (m • (k : ℝ≥0)⁻¹ • F.box_sum_over_finite_set (0, 1))) ((A.pl ℓ).nonunit_iff_valuation_lt_one (m • (k : ℝ≥0)⁻¹ • F.box_sum_over_finite_set ((u : ℤ), 1))) ≤
          2 * m + √(m ^ 2 * (8 * (p_adic_norm_formula (F.box_sum_over_finite_set (0, 1)).is_rat_of / k) + 4) + 4 * m * (ρ + 1) * τ₀ ℓ / k)

def prop_difference_bound : Prop :=
  ∀ (n : ℕ) (κ : ℝ) (a a' : Fin n → ℝ≥0), 0 ≤ κ → interleave_condition a a' →
    0 ≤ lift_sum_formula n κ a - lift_sum_formula n κ a' ∧ lift_sum_formula n κ a - lift_sum_formula n κ a' ≤ n * κ

def prop_full_hypothesis_set : Prop := prop_pmt_transfer_estimate ∧ degree_weight_identities ∧ nonempty_solution_with_pi_prime_bound ∧ dependent_set_measure_bound ∧ nonempty_solution_with_pi_bound_implication_chain_framework ∧ solution_element_property_implication_chain_framework ∧ implication_chains_a_b ∧ prop_image_constant_weight ∧ prop_main_transfer_estimate ∧ scaled_distance_bounds ∧ prop_difference_bound

def prop_polynomial_growth_control : Prop :=
  ∀ {A : matroid_structure_entropy_decomposition_determinant_3} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → integer_valued_function} {α γ : σ} {y : A.M.F} {ρ k H : ℕ}
    {N : Fin k → ℤ} {π' : ℝ} (F : theta_structure_torus_fourier_theta_series Z α γ y ρ k N H π') {d : entropy_structure A} {n : ℕ} (S : chain_threshold_structure d n) (b C : ℕ) (J t : ℝ) (a : σ × Fin n → ℝ≥0) (e p m : ℝ) (s : ℤ × ℤ),
    automorphic_data_axioms S b J t → growth_param_conditions n b C S.c₀ J t → 0 < n → α ≠ γ → (∀ δ, Loc (Z δ)) → A.finite_step_range_condition y → multiplicative_homomorphism_structure S Z a y e p m →
    ∑ x, (a x : ℝ) ≤ t ^ 3 → interleave_condition (fun j => a (α, j)) (fun j => a (γ, j)) →
    0 < k ∧ (k : ℝ) ≤ t ^ 9 → (H : ℝ) ≤ t ^ 10 → (ρ : ℝ) ≤ t ^ (b + 16) →
    d.D y ≤ J ^ (5 / 4 : ℝ) → F.base_change_data s → ht s ≤ J ^ (3 / 2 : ℝ) →
    F.step_integral S ≤ J ^ (3 / 2 : ℝ) ∧ d.D (F.box_sum_over_finite_set s) ≤ J ^ 2 ∧ ((k * ρ : ℕ) : ℝ) ≤ J ^ (1 / 10 : ℝ) ∧
      multiplicative_homomorphism_structure S (unit_from_truncation Z α γ s.2 s.1) a ((k : ℝ≥0)⁻¹ • F.box_sum_over_finite_set s) (e + 1 + S.lam * √(n / k)) (p - π') (m + J ^ 5)

def prop_reduced_hypothesis_set : Prop := prop_pmt_transfer_estimate ∧ degree_weight_identities ∧ nonempty_solution_with_pi_bound_implication_chain_framework ∧ solution_element_property_implication_chain_framework ∧ implication_chains_a_b ∧ prop_image_constant_weight ∧ prop_main_transfer_estimate ∧ scaled_distance_bounds ∧ prop_difference_bound

def prop_alias_polynomial_growth : Prop := prop_polynomial_growth_control

end bounded_height_framework.E.implication_chain_framework
