import Proofs.patching_lipschitz_bounds

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.W
open Matrix Complex MvPolynomial MeasureTheory
open matrix_quadratic_form_bounds (valid_params_probabilistic_independence_bounds)
open matrix_quadratic_form_bounds.F (algebraic_closure_Q_in_C)

section
variable {A κ : Type} (X : Set A)
def Int (K : Set ℂ) (k : ℕ) (a : A → ℂ) (b : A → κ → ℂ) : Prop := ∃ P : Polynomial (MvPolynomial κ ℂ), P.Monic ∧
  (∀ m, (P.coeff m).IsHomogeneous ((P.natDegree - m) * k) ∧ ∀ μ, (P.coeff m).coeff μ ∈ K) ∧
    ∀ y ∈ X, P.eval₂ (eval (b y)) (a y) = 0
structure theta_function_properties_trace_identities_and_valuation_bounds (wt : κ → ℕ) (z : A → κ → ℂ) (e Δ Q : ℕ) (B : ℝ) : Prop where
  divisor_x_is_variable : ∀ j j' P P', IsWeightedHomogeneous wt P j → IsWeightedHomogeneous wt P' j' → (∀ y ∈ X, eval (z y) (P * P') = 0) →
    (∀ y ∈ X, eval (z y) P = 0) ∨ ∀ y ∈ X, eval (z y) P' = 0
  deg : ∀ j n (P : Fin n → MvPolynomial κ ℂ), (∀ i, IsWeightedHomogeneous wt (P i) j) →
    LinearIndependent ℂ (fun i (y : X) => eval (z y) (P i)) → n ≤ Δ * (j + 1) ^ e
  special_mu_set : ∃ S ⊆ X, (∀ y ∈ S, ∃ l : ℂ, l ≠ 0 ∧ ∀ i, bounded_integral_element_conjecture_hypothesis_coercions B (l ^ wt i * z y i)) ∧ ∀ j ≤ Q, ∀ P, IsWeightedHomogeneous wt P j →
    (∀ y ∈ S, eval (z y) P = 0) → ∀ y ∈ X, eval (z y) P = 0
def is_good_basis (b : A → κ → ℂ) : Prop := ∀ j P, IsHomogeneous P j → (∀ y ∈ X, eval (b y) P = 0) → P = 0
end
def null_space_span_bound_patching_and_fixed_points : Prop := ∀ (ι κ : Type) [Fintype κ] (a : ι → κ → ℂ) (B : ℝ) (ρ : ℕ), 0 ≤ B → (∀ i j, bounded_integral_element_conjecture_hypothesis_coercions B (a i j)) →
  (Set.range a).finrank ℂ ≤ ρ → ∀ x : κ → ℂ, (∀ i, a i ⬝ᵥ x = 0) → x ∈ Submodule.span ℂ
    {v | (∀ i, a i ⬝ᵥ v = 0) ∧ ∀ j, bounded_integral_element_conjecture_hypothesis_coercions (ρ * (B + ρ)) (v j)}
def algebraic_closure : Prop := ∀ (A κ κ' : Type) [Fintype κ] [Fintype κ'] (X : Set A) (B B' : ℝ) (k k' : ℕ) a (b : A → κ → ℂ)
  (c : A → κ' → ℂ), structure_ambient_group_axioms X B k a b → ((∀ i, structure_ambient_group_axioms X B' k' (b · i) c) → structure_ambient_group_axioms X (B + k * B') (k * k') a c) ∧
    structure_ambient_group_axioms X (k' * B) k (fun y => a y ^ k') (fun y i => b y i ^ k') ∧ structure_ambient_group_axioms X (k' * B) (k * k') (fun y => a y ^ k') b ∧
    (∀ d, bounded_integral_element_conjecture_hypothesis_coercions B' d → structure_ambient_group_axioms X (B + B') k (fun y => d * a y) b) ∧
    ∀ ρ : A → ℂ, structure_ambient_group_axioms X B k (fun y => ρ y ^ k * a y) fun y => ρ y • b y
def definable_lattice_transfer : Prop := ∀ e, ∃ c : ℕ, ∀ (A κ : Type) [Fintype κ] (X : Set A) (a : A → ℂ) (b : A → κ → ℂ) (k Δ : ℕ) (B : ℝ),
  0 ≤ B → theta_function_properties_trace_identities_and_valuation_bounds X (fun o : Option κ => o.elim k fun _ => 1) (fun y o => o.elim (a y) (b y)) e Δ ((Δ + k + 2) ^ c) B →
  (∃ I : Fin (e + 1) → κ, is_good_basis X fun y => b y ∘ I) → Int X Set.univ k a b → ∃ d, d ≠ 0 ∧
    bounded_integral_element_conjecture_hypothesis_coercions ((Δ + k + Fintype.card κ + B + 2) ^ c) d ∧ structure_ambient_group_axioms X ((Δ + k + Fintype.card κ + B + 2) ^ c) k (fun y => d * a y) b

section
variable {e : ℕ} (t : Fin e → ℂ)
def is_p_adic_valuation_cond (O : ValuationSubring ℂ) : Prop := ∀ p : MvPolynomial (Fin e) ℂ, (∀ μ, p.coeff μ ∈ algebraic_closure_Q_in_C) →
  (eval t p ∈ O ↔ ∀ μ, p.coeff μ ∈ O)
def weight_exception_sum_bound (L : ℕ) (C : ℝ) (a : ℂ) : Prop := ∀ σ : ℂ ≃+* ℂ, ∃ S : Set (Fin e → ℂ), L * volume S ≤ 1 ∧
  ∀ φ : ℂ ≃+* ℂ, (∀ x ∈ algebraic_closure_Q_in_C, φ x = σ x) → ‖φ ∘ t‖ ≤ 1 → φ ∘ t ∉ S → ‖φ a‖ ≤ C
def Dual (δ : Fin e → Derivation ℚ ℂ ℂ) : Prop := ∀ i j, δ i (t j) = if i = j then 1 else 0
def main_structure_holds : Subfield ℂ := algebraic_closure_Q_in_C ⊔ Subfield.closure (Set.range t)
def derivation_logarithmic_derivative_integrality (δ : Fin e → Derivation ℚ ℂ ℂ) (ν : ℕ) (E : Subfield ℂ) : Prop :=
  ∀ O, is_p_adic_valuation_cond t O → ∀ f ∈ E, ∀ j, ν * (δ j f / f) ∈ O
end
def triangular_group_structure {κ : Type} (Q : ℕ) (x : κ → ℂ) (f : ℂ) : Prop := ∃ R : Polynomial (MvPolynomial κ ℂ), R.map (eval x) ≠ 0 ∧
  R.natDegree ≤ Q ∧ (∀ m, (R.coeff m).totalDegree ≤ Q ∧ ∀ μ, (R.coeff m).coeff μ ∈ algebraic_closure_Q_in_C) ∧ R.eval₂ (eval x) f = 0
def Le {κ : Type} [Fintype κ] (B : ℝ) (w : ℕ) (a : ℂ) (b : κ → ℂ) : Prop :=
  (∀ (O : ValuationSubring ℂ) ρ, (∀ i, ρ * b i ∈ O) → ρ ^ w * a ∈ O) ∧ ∀ φ : ℂ ≃+* ℂ, ‖φ a‖ ≤ Real.exp B * ‖φ ∘ b‖ ^ w
def evaluate_group_homomorphism_at_point {e : ℕ} (δ : Fin e → Derivation ℚ ℂ ℂ) (f : Fin e → ℂ) : ℂ := (Matrix.of fun i j => δ i (f j) / f j).det
def polynomial_norm_bound_patching_and_fixed_points : Prop := ∀ e, ∃ c : ℝ, ∀ (p : MvPolynomial (Fin e) ℂ) (S : Set (Fin e → ℂ)) (C : ℝ), 2 * volume S ≤ 1 →
  (∀ x, ‖x‖ ≤ 1 → x ∉ S → ‖eval x p‖ ≤ C) → ∀ x, ‖x‖ ≤ 1 → ‖eval x p‖ ≤ Real.exp (c * p.totalDegree) * C
def schanuel_type_statement : Prop := ∀ e, ∃ c : ℝ, ∀ (t : Fin e → ℂ) (k : ℕ) (B : ℝ) (a : ℂ), AlgebraicIndependent ℚ t →
  Int (Set.univ : Set Unit) algebraic_closure_Q_in_C k (fun _ => a) (fun _ => (Fin.cons 1 t : Fin (e + 1) → ℂ)) → (∀ O, is_p_adic_valuation_cond t O → a ∈ O) →
  weight_exception_sum_bound t 2 (Real.exp B) a → structure_ambient_group_axioms (Set.univ : Set Unit) (B + c * k) k (fun _ => a) fun _ => (Fin.cons 1 t : Fin (e + 1) → ℂ)
def dual_galois_extension_property : Prop := ∀ e (t : Fin e → ℂ) δ, Dual t δ → derivation_logarithmic_derivative_integrality t δ 1 (main_structure_holds t) ∧ ∀ (E : IntermediateField (main_structure_holds t) ℂ) (ν μ : ℕ)
  (E' : IntermediateField E ℂ), FiniteDimensional (main_structure_holds t) E → FiniteDimensional E E' → derivation_logarithmic_derivative_integrality t δ ν E.toSubfield →
    (IsGalois E E' ∧ Module.finrank E E' ∣ μ ∨ (Module.finrank E E').factorial ∣ μ) → derivation_logarithmic_derivative_integrality t δ (ν * μ) E'.toSubfield
def derivative_ratio_bound_patching_and_fixed_points_3 : Prop := ∃ c : ℝ, ∀ (g : ℂ → ℂ) (r : ℝ) (n : ℕ), 0 < r → DifferentiableOn ℂ g (Metric.ball 0 r) →
  (∀ s ∈ Metric.ball (0 : ℂ) r, g s ≠ 0) → (∀ v, {s ∈ Metric.ball (0 : ℂ) r | g s = v}.encard ≤ n) →
    r * ‖deriv g 0 / g 0‖ ≤ c * n
def zero_set_measure_bound : Prop := ∀ e (p : MvPolynomial (Fin e) ℂ) (j : Fin e) (η : ℝ), p ≠ 0 → volume {x : Fin e → ℂ | ‖x‖ ≤ 1 ∧
  ∃ s : ℂ, ‖s‖ ≤ η ∧ eval (x + Pi.single j s) p = 0} ≤ ENNReal.ofReal (4 ^ e * p.totalDegree * η ^ 2)
def bounded_orbit_from_algebraic : Prop := ∀ e, ∃ c : ℕ, ∀ (t : Fin e → ℂ) δ Q L f j, Dual t δ → triangular_group_structure Q t f → weight_exception_sum_bound t L ((Q + L + 2) ^ c) (δ j f / f)
def algebraic_degree_composition_patching_and_fixed_points : Prop := ∀ e, ∃ c : ℕ, ∀ (κ : Type) (t : κ → ℂ) (x : Fin e → ℂ) Q f, (∀ i, triangular_group_structure Q t (x i)) → triangular_group_structure Q x f →
  triangular_group_structure ((Q + 2) ^ c) t f

section
variable (D : data_bundle_almost_complex_lattice_automorphic)
abbrev derivation_as_end : ℕ := good_dim D.L D.y₀
def cartan_matrix_condition (β : Fin (derivation_as_end D) → vec_2 D.n ℂ) : Prop := LinearIndependent ℂ β ∧ ∀ i, D.pm D.y₀ *ᵥ β i = β i
def prime_span_is_prime (v : vec_2 D.n ℂ) (f : vec_2 D.n ℝ → ℂ) (y : vec_2 D.n ℝ) : ℂ :=
  deriv (fun s : ℂ => f (Function.invFunOn (D.co D.y₀) D.X (D.co D.y₀ y + s • v))) 0
def taylor_determinant (β : Fin (derivation_as_end D) → vec_2 D.n ℂ) (s : vec_2 D.n ℝ → Fin (derivation_as_end D + 1) → ℂ) (y : vec_2 D.n ℝ) : ℂ :=
  (Matrix.of fun j => (Fin.cons (s y j) fun i => prime_span_is_prime D (β i) (s · j) y : Fin (derivation_as_end D + 1) → ℂ)).det
variable {r : ℕ} (M w : ℕ) (z : vec_2 D.n ℝ → Fin r → ℂ)
structure embedding_data_automorphic_transfer_framework (Δ : ℕ) : Prop where
  pos : irreducibility_and_nonzero D ∧ 0 < M ∧ 3 ∣ M ∧ 0 < w ∧ w + r ≤ Δ
  theta_specialization : ∀ i, D.symplectic_change_of_basis M w (z · i)
  sep : ∀ y ∈ D.X, ∀ y' ∈ D.X, valid_params_probabilistic_independence_bounds (z y) (z y') → ∃ γ ∈ D.tag_of M, y' = multiplicative_action_instance γ y
  derivative_injectivity : ∀ β, cartan_matrix_condition D β → ∀ y ∈ D.X, ∃ J, taylor_determinant D β (fun x => z x ∘ J) y ≠ 0
  int : ∀ M' k f, 0 < M' → D.symplectic_change_of_basis M' (w * k) f → Int D.X Set.univ k f z
  dim : ∀ M' k n (f : Fin n → vec_2 D.n ℝ → ℂ), 0 < M' → (∀ i, D.symplectic_change_of_basis M' k (f i)) →
    LinearIndependent ℂ (fun i (y : D.X) => f i y) → n ≤ Δ * M' ^ D.n ^ 2 * (k + 1) ^ derivation_as_end D
  coannihilator_map_to_series : ∀ β J, ∀ ε > 0, cartan_matrix_condition D β → ∃ K ⊆ D.X, IsCompact K ∧ ∀ y ∈ D.X \ jet_universe_contains_special_set (D.tag_of M) K,
    ‖taylor_determinant D β (fun x => z x ∘ J) y‖ ^ w ≤ ε * ‖z y‖ ^ (w * (derivation_as_end D + 1) + 1)
  uniform_bound_product_norm : ∀ y ∈ D.X, ∃ a, a ⬝ᵥ z y ≠ 0 ∧ ∀ ε > 0, ∃ K ⊆ D.X, IsCompact K ∧
    ∀ x ∈ D.X \ jet_universe_contains_special_set (D.tag_of M) K, ‖a ⬝ᵥ z x‖ ≤ ε * ‖z x‖
  hypothesis_assembly_result : ∀ k f g φ, D.symplectic_change_of_basis M k f → D.symplectic_change_of_basis M k g → D.smooth_decay_condition φ → (∀ y ∈ D.X, f y = φ y * g y) → (∀ y ∈ D.X, g y = 0) ∨
    ∀ y ∈ D.X, φ y = φ D.y₀
def is_zariski_dense_subset (Q : ℕ) (S : Set (vec_2 D.n ℝ)) : Prop := S ⊆ D.X ∧ ∀ k ≤ Q, ∀ f, D.symplectic_change_of_basis M k f → (∀ y ∈ S, f y = 0) → ∀ y ∈ D.X, f y = 0
def transfer_structure_linear_algebra_transfer (β : Fin (derivation_as_end D) → vec_2 D.n ℂ) (lam : ℂ) (Q : ℕ) (B : ℝ) : Prop := cartan_matrix_condition D β ∧ lam ≠ 0 ∧ ∃ S, is_zariski_dense_subset D M Q S ∧ ∀ y ∈ S,
  ∃ l : ℂ, l ≠ 0 ∧ (∀ i, bounded_integral_element_conjecture_hypothesis_coercions B (l * z y i)) ∧ ∀ J, bounded_integral_element_conjecture_hypothesis_coercions B (l ^ (w * (derivation_as_end D + 1) + 1) * (lam * taylor_determinant D β (fun x => z x ∘ J) y ^ w))
def field_data {κ : Type} (u : vec_2 D.n ℝ → κ → ℂ) (β : Fin (derivation_as_end D) → vec_2 D.n ℂ) (y : vec_2 D.n ℝ)
    (δ : Fin (derivation_as_end D) → Derivation ℚ ℂ ℂ) : Prop := y ∈ D.X ∧ matrix_quadratic_form_bounds.F.homogeneous_span_condition u algebraic_closure_Q_in_C D.X ∧ D.X ⊆ matrix_quadratic_form_bounds.F.unit_avoidance_subset D.X u algebraic_closure_Q_in_C y ∧
  ∀ i j k, u y k ≠ 0 → δ i (u y j / u y k) = prime_span_is_prime D (β i) (fun x => u x j / u x k) y
def p_adic_independence_condition_patching_and_fixed_points (β : Fin (derivation_as_end D) → vec_2 D.n ℂ) (lam : ℂ) (Δ : ℕ) (B : ℝ) : Prop := ∃ d, d ≠ 0 ∧ bounded_integral_element_conjecture_hypothesis_coercions B d ∧
  ∃ (J : Fin (derivation_as_end D) → Fin r) (j₀ : Fin r), ∀ y δ, field_data D z β y δ → ∃ n ≤ Δ, ∃ f : Fin n → Fin (derivation_as_end D) → ℂ,
    (∀ a j, triangular_group_structure Δ (fun i => z y (J i) / z y j₀) (f a j)) ∧ ∀ i, Le B w (d * z y i / lam) fun a => evaluate_group_homomorphism_at_point δ (f a)
end
def universal_tuple_predicate (P : ℕ → ∀ (D : data_bundle_almost_complex_lattice_automorphic) {r : ℕ}, ℕ → ℕ → (vec_2 D.n ℝ → Fin r → ℂ) → ℕ → Prop) : Prop :=
  ∀ n, ∃ c : ℕ, ∀ (D : data_bundle_almost_complex_lattice_automorphic) r M w (z : vec_2 D.n ℝ → Fin r → ℂ) Δ, D.n ≤ n → M ≤ Δ → embedding_data_automorphic_transfer_framework D M w z Δ → P c D M w z Δ
def auxiliary_linear_relation : Prop := universal_tuple_predicate fun c D _ M _ _ Δ => ∀ (k r' n : ℕ) (u : vec_2 D.n ℝ → Fin r' → ℂ) (h g : vec_2 D.n ℝ → Fin n → ℂ) (k' : ℕ)
  S (B : ℝ), 0 ≤ B → is_zariski_dense_subset D M (k + k') S → (∀ i, D.symplectic_change_of_basis M k (u · i)) → LinearIndependent ℂ (fun i (y : D.X) => u y i) →
  (∀ j, D.symplectic_change_of_basis M k' (g · j) ∧ ∃ a, ∀ y ∈ D.X, h y j = a ⬝ᵥ u y) → (∀ y ∈ D.X, h y ≠ 0 ∧ ∃ s : ℂ, g y = s • h y) →
  (∃ y ∈ D.X, g y ≠ 0) → (∀ y ∈ S, nonvanishing_up_to_scalar B (u y) ∧ (g y ≠ 0 → nonvanishing_up_to_scalar B (g y))) → ∃ (lam : ℂ) (a : Fin n → Fin r' → ℂ), lam ≠ 0 ∧
    (∀ j i, bounded_integral_element_conjecture_hypothesis_coercions ((Δ + k + n + B + 2) ^ c) (a j i)) ∧ ∀ y ∈ D.X, ∀ j, lam * h y j = a j ⬝ᵥ u y
def lam_power_invariance_axioms : Prop := universal_tuple_predicate fun c D _ M w z Δ => ∀ r' (u : vec_2 D.n ℝ → Fin r' → ℂ) β Q S (B : ℝ), 0 ≤ B → cartan_matrix_condition D β →
  (Δ + 2) ^ c ≤ Q → is_zariski_dense_subset D M Q S → LinearIndependent ℂ (fun i (y : D.X) => u y i) →
  (∀ f, D.symplectic_change_of_basis M (w * (w * (derivation_as_end D + 1) + 1)) f ↔ ∃ a, ∀ y ∈ D.X, f y = a ⬝ᵥ u y) → (∀ y ∈ S, nonvanishing_up_to_scalar B (z y) ∧ nonvanishing_up_to_scalar B (u y)) →
    ∃ lam, transfer_structure_linear_algebra_transfer D M w z β lam Q ((Δ + B + 2) ^ c)
def matrix_interpolation_property_patching_and_fixed_points : Prop := universal_tuple_predicate fun _ D r M _ z _ => ∀ β, cartan_matrix_condition D β → ∀ y ∈ D.X, ∃ A : Matrix (Fin (derivation_as_end D + 1)) (Fin r) ℂ,
  (∀ i, Int D.X Set.univ 1 (z · i) fun x => A *ᵥ z x) ∧ (∀ x ∈ D.X, valid_params_probabilistic_independence_bounds (A *ᵥ z x) (A *ᵥ z y) →
    taylor_determinant D β (fun x => A *ᵥ z x) x ≠ 0) ∧ ∃ K ⊆ D.X, IsCompact K ∧ ∀ᶠ p in nhds (A *ᵥ z y), ∀ x ∈ D.X,
      valid_params_probabilistic_independence_bounds (A *ᵥ z x) p → x ∈ jet_universe_contains_special_set (D.tag_of M) K
def weight_distribution_existence : Prop := universal_tuple_predicate fun c D _ M w z Δ => ∀ β lam (B : ℝ), 0 ≤ B → transfer_structure_linear_algebra_transfer D M w z β lam ((Δ + 2) ^ c) B →
  ∀ Ξ : Finset _, ↑Ξ ⊆ D.X → ∃ s 𝔇, refined_local_solution_data D z Ξ ((Δ + B + Real.log (1 + Ξ.card) + 2) ^ c) s 𝔇 ∧ ∃ d, d ≠ 0 ∧
    bounded_integral_element_conjecture_hypothesis_coercions ((Δ + B + Real.log (1 + Ξ.card) + 2) ^ c) d ∧ structure_ambient_group_axioms D.X ((Δ + B + Real.log (1 + Ξ.card) + 2) ^ c)
      (w * (derivation_as_end D + 1) + 1) (fun y => d * (lam * taylor_determinant D β s y ^ w)) s
def compactness_implies_independence (annihilator_is_zero : Bool) : Prop := universal_tuple_predicate fun c D _ M w z Δ => (annihilator_is_zero → ∃ K ⊆ D.X, IsCompact K ∧ D.X ⊆ jet_universe_contains_special_set (D.tag_of M) K) →
  ∀ β lam (B : ℝ), 0 ≤ B → transfer_structure_linear_algebra_transfer D M w z β lam ((Δ + 2) ^ c) B → p_adic_independence_condition_patching_and_fixed_points D w z β lam ((Δ + 2) ^ c) ((Δ + B + 2) ^ c)
def multivariate_polynomial_perturbation : Prop := ∀ e, ∃ c : ℕ, ∀ (p : MvPolynomial (Fin e) ℂ) (Q : ℕ) (B : ℝ), p ≠ 0 → p.totalDegree ≤ Q → 0 ≤ B →
  (∀ μ, bounded_integral_element_conjecture_hypothesis_coercions B (p.coeff μ)) → ∃ (U : Matrix (Fin e) (Fin e) ℤ) (q : Fin e → MvPolynomial (Fin e) ℂ), U.det = 1 ∧
    (∀ i j, |U i j| ≤ (Q + 2) ^ c) ∧ (∀ j, q j ≠ 0 ∧ (q j).totalDegree ≤ (Q + 2) ^ c ∧ (∀ i, j < i → (q j).degreeOf i = 0) ∧
      ∀ μ, bounded_integral_element_conjecture_hypothesis_coercions ((Q + B + 2) ^ c) ((q j).coeff μ)) ∧ ∀ x, (∀ j, eval x (q j) ≠ 0) → ∃ (ρ : Fin e → ℂ)
      (ψ : (Fin e → ℂ) → Fin e → ℂ), (∀ j, eval (Function.update x j (ρ j)) (q j) = 0) ∧ ψ 0 = x ∧
      DifferentiableOn ℂ ψ (Metric.ball 0 1) ∧ (∀ v ∈ Metric.ball 0 1, eval (U.map (Int.cast : ℤ → ℂ) *ᵥ ψ v) p ≠ 0) ∧
      ∏ j, ‖x j - ρ j‖ ≤ (Q + 2) ^ c * ‖(fderiv ℂ ψ 0).det‖

def apply_group_element_at_index {κ : Type} (x : κ → ℂ) : Subfield ℂ := algebraic_closure_Q_in_C ⊔ Subfield.closure (Set.range fun p : κ × κ => x p.1 / x p.2)
def weight_pair_condition {A κ κ' : Type} (X : Set A) (a : A → κ → ℂ) (b : A → κ' → ℂ) (ν : ℕ) : Prop :=
  matrix_quadratic_form_bounds.F.homogeneous_span_condition (fun y (p : κ × κ') => a y p.1 * b y p.2) algebraic_closure_Q_in_C X ∧ ∀ y ∈ X,
    X ⊆ matrix_quadratic_form_bounds.F.unit_avoidance_subset X (fun y (p : κ × κ') => a y p.1 * b y p.2) algebraic_closure_Q_in_C y → ∃ E : IntermediateField (apply_group_element_at_index (b y)) ℂ,
      FiniteDimensional (apply_group_element_at_index (b y)) E ∧ IsGalois (apply_group_element_at_index (b y)) E ∧ Module.finrank (apply_group_element_at_index (b y)) E ∣ ν ∧ apply_group_element_at_index (a y) ≤ E.toSubfield
def cross_domain_galois_bound (S : zeta_measure_structure) : Prop := ∀ (D D' : data_bundle_almost_complex_lattice_automorphic) r r' M M' w w' (z : _ → Fin r → ℂ) (z' : _ → Fin r' → ℂ) Δ (N : ℕ), 0 < N →
  embedding_data_automorphic_transfer_framework D M w z Δ → embedding_data_automorphic_transfer_framework D' M' w' z' Δ → definable_by_bounded_degree_polynomials D M w ((S.C D).θ M) z → definable_by_bounded_degree_polynomials D' M' w' ((S.C D').θ M') z' →
  ∃ ν, 0 < ν ∧ ν ≤ (N ^ 2 * (transpose_relation D.L ℤ).det.natAbs * (transpose_relation D'.L ℤ).det.natAbs * M * M') ^ D.n ^ 2 ∧ ∀ α, D'.matroid_isomorphism D α →
    (∀ i k, (α i k).den ∣ N) → weight_pair_condition D'.X (fun y => z (integrality_conditions_main α y)) z' ν ∧ weight_pair_condition D'.X z' (fun y => z (integrality_conditions_main α y)) ν
def comparison_with_auxiliary_multiplier : Prop := ∀ n, ∃ c : ℕ, ∀ (D D' : data_bundle_almost_complex_lattice_automorphic) (r r' M M' w w' : ℕ) (z : _ → Fin r → ℂ) (z' : _ → Fin r' → ℂ) (Δ : ℕ) β β' lam h_poly_witness
  (B : ℝ) (N ν : ℕ), D.n ≤ n → M ≤ Δ → M' ≤ Δ → |(transpose_relation D.L ℤ).det| ≤ Δ → |(transpose_relation D'.L ℤ).det| ≤ Δ → 0 ≤ B → 0 < N → 0 < ν →
  embedding_data_automorphic_transfer_framework D M w z Δ → embedding_data_automorphic_transfer_framework D' M' w' z' Δ → transfer_structure_linear_algebra_transfer D M w z β lam ((Δ + 2) ^ c) B → transfer_structure_linear_algebra_transfer D' M' w' z' β' h_poly_witness ((Δ + 2) ^ c) B →
  ∃ d, d ≠ 0 ∧ bounded_integral_element_conjecture_hypothesis_coercions ((Δ + B + Real.log (N * ν) + 2) ^ c) d ∧ ∀ α, D'.matroid_isomorphism D α → (∀ i k, (α i k).den ∣ N) →
    weight_pair_condition D'.X (fun y => z (integrality_conditions_main α y)) z' ν → weight_pair_condition D'.X z' (fun y => z (integrality_conditions_main α y)) ν →
      ∃ j, D'.smooth_decay_condition j ∧ paired_relation_structure D'.X ((Δ + B + Real.log (N * ν) + 2) ^ c) d w' w (fun y => j y • z (integrality_conditions_main α y)) z'
def lift_property_through_extension : Prop := universal_tuple_predicate fun c D _ M _ _ Δ => ∀ (k k' n n' r' : ℕ) (a : vec_2 D.n ℝ → Fin n → ℂ) (b : vec_2 D.n ℝ → Fin n' → ℂ)
  (u : vec_2 D.n ℝ → Fin r' → ℂ) S (B : ℝ), 0 ≤ B → 0 < k → 0 < k' → k + k' + n + n' ≤ Δ → is_zariski_dense_subset D M ((Δ + 2) ^ c) S → (∀ i, D.symplectic_change_of_basis M k (a · i)) →
  (∀ i, D.symplectic_change_of_basis M k' (b · i)) → LinearIndependent ℂ (fun i (y : D.X) => u y i) →
  (∀ f, D.symplectic_change_of_basis M (k * k') f ↔ ∃ x, ∀ y ∈ D.X, f y = x ⬝ᵥ u y) → (∀ i, Int D.X Set.univ k' (u · i) a ∧ Int D.X Set.univ k (u · i) b) →
  (∃ I : Fin (derivation_as_end D + 1) → _, is_good_basis D.X fun y => b y ∘ I) → (∀ y ∈ D.X, b y ≠ 0) →
  (∀ y ∈ S, nonvanishing_up_to_scalar B (a y) ∧ nonvanishing_up_to_scalar B (b y) ∧ nonvanishing_up_to_scalar B (u y)) → ∃ d ρ : ℂ, d ≠ 0 ∧ bounded_integral_element_conjecture_hypothesis_coercions ((Δ + B + 2) ^ c) d ∧
    paired_relation_structure D.X ((Δ + B + 2) ^ c) d k' k (fun y => ρ • a y) b
def transfer_property_matrix_determinant_diophantine_approximation : Prop := ∀ n, ∃ c : ℕ, ∀ (D D' : data_bundle_almost_complex_lattice_automorphic) (X : ℕ), D.n ≤ n → irreducibility_and_nonzero D → irreducibility_and_nonzero D' → |(transpose_relation D'.L ℤ).det| ≤ X →
  ∃ (𝓓 : Finset (Σ E : data_bundle_almost_complex_lattice_automorphic, Matrix (Fin E.n) (Fin D'.n) ℚ)) (q e : ℕ), 𝓓.card ≤ n ∧ 0 < q ∧ q ≤ (X + 2) ^ c ∧ 0 < e ∧ e ≤ n ∧
    (∀ α N, theta_functoriality D' D α N X → (∀ i k, (α i k).den ∣ N) → ∃ p ∈ 𝓓, ∃ η, p.1.matroid_isomorphism D η ∧ α = η * p.2 ∧ ∀ i k, (η i k).den ∣ q * N) ∧
    ∀ p ∈ 𝓓, irreducibility_and_nonzero p.1 ∧ p.1.n = D.n ∧ theta_functoriality D' p.1 p.2 1 ((X + 2) ^ c) ∧ (∀ t' t B l' y, root_system_parameters p.1 p.2 t' t → morphism_data_spectral_diophantine_framework D' B (t' 0) l' →
      integrality_conditions_main l' y = y → multiplicative_submultiplicative D' B y → ∃ l, morphism_data_spectral_diophantine_framework p.1 ((X + B + 2) ^ c) (t 0) l ∧ integrality_conditions_main l (integrality_conditions_main p.2 y) = integrality_conditions_main p.2 y ∧
        multiplicative_submultiplicative p.1 ((X + B + 2) ^ c) (integrality_conditions_main p.2 y)) ∧ ∃ j, D'.smooth_decay_condition j ∧ ∀ M w r (z : _ → Fin r → ℂ) Δ, embedding_data_automorphic_transfer_framework p.1 M w z Δ →
        (∀ i, D'.symplectic_change_of_basis M (e * w) fun y => j y ^ w * z (integrality_conditions_main p.2 y) i) ∧ ∀ M' k f, 0 < M' → D'.symplectic_change_of_basis M' (e * w * k) f →
          Int D'.X Set.univ k f fun y => j y ^ w • z (integrality_conditions_main p.2 y)
def extension_rank_statement : Prop := ∀ n w₀, 0 < w₀ → ∃ c : ℕ, ∀ (D : data_bundle_almost_complex_lattice_automorphic) (X M : ℕ), D.n ≤ n → 2 ≤ derivation_as_end D → irreducibility_and_nonzero D → |(transpose_relation D.L ℤ).det| ≤ X → 0 < M →
  3 ∣ M → M ≤ X → ∃ w, w₀ ∣ w ∧ ∀ r (z : vec_2 D.n ℝ → Fin r → ℂ), LinearIndependent ℂ (fun i (y : D.X) => z y i) →
    (∀ f, D.symplectic_change_of_basis M w f ↔ D.smooth_decay_condition f ∧ ∃ a, ∀ y ∈ D.X, f y = a ⬝ᵥ z y) → (∀ i, D.symplectic_change_of_basis M w (z · i)) → embedding_data_automorphic_transfer_framework D M w z ((X + 2) ^ c)
def main_hypothesis_bundle_patching_and_fixed_points (S : zeta_measure_structure) : Prop := (∀ D₀, bounded_element_approximation D₀ → irreducibility_and_nonzero D₀ → 2 ≤ derivation_as_end D₀) → extension_rank_statement → linear_independence_span_bound S → cross_domain_galois_bound S → algebraic_closure → lam_power_invariance_axioms → weight_distribution_existence → comparison_with_auxiliary_multiplier → lift_property_through_extension →
  transfer_property_matrix_determinant_diophantine_approximation → parametric_transfer_property S

end almost_complex_lattice_automorphic.W
