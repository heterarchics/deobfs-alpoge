import Proofs.integral_closure_valuation_subring

set_option autoImplicit false
noncomputable section
namespace matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds
open MvPolynomial

def monic_bounded_coeff_condition {σ : Type} (p : Polynomial (MvPolynomial σ ℤ)) (X : ℕ) : Prop :=
  p.Monic ∧ p.natDegree ≤ X ∧ ∀ k, integer_matrix_properties (p.coeff k) X (2 ^ X)

def poly_q : Prop := ∀ (σ : Type) [Fintype σ] (f : MvPolynomial σ ℤ) (D : ℕ) (B : ℝ), integer_matrix_properties f D B →
  f.totalDegree ≤ D ∧ ∀ μ, |((f.coeff μ : ℤ) : ℝ)| ≤ B
def lie_adjoint_and_bilinear_forms : Prop := ∀ (σ : Type) [Fintype σ] (f : MvPolynomial σ ℤ) (D : ℕ) (B : ℝ), f.totalDegree ≤ D →
  (∀ μ, |((f.coeff μ : ℤ) : ℝ)| ≤ B) → integer_matrix_properties f D (((D : ℝ) + 1) ^ Fintype.card σ * B)
def gaussian_sum_period_domain : Prop := ∀ (σ : Type) (f : MvPolynomial σ ℤ) (D : ℕ) (B : ℝ) (i : σ),
  (integer_matrix_properties f D B → integer_matrix_properties (pderiv i f) D (2 ^ D * B)) ∧ (∀ m : ℕ, integer_matrix_properties (X i ^ m * f) D B → integer_matrix_properties f D B) ∧
  (f ≠ 0 → ∃ (a : ℕ) (J : MvPolynomial σ ℤ), f = X i ^ a * J ∧ ¬ X i ∣ J)
def poincare_duality_integer_solution_transcendence_valuation_bounds_3 : Prop := ∀ (ρ μ : Type) [Fintype μ] (A : ρ → μ → ℤ) (B : ℕ), 1 ≤ B → (∀ i k, |A i k| ≤ B) →
  (∃ x : μ → ℚ, x ≠ 0 ∧ ∀ i, ∑ k, (A i k : ℚ) * x k = 0) →
  ∃ x : μ → ℤ, x ≠ 0 ∧ (∀ i, ∑ k, A i k * x k = 0) ∧ ∀ k, |x k| ≤ ((Fintype.card μ * B) ^ Fintype.card μ : ℕ)
def algebraic_independence_inverse_degree_transcendence_valuation_bounds_3 : Prop := ∀ (σ L : Type) [Fintype σ] [Field L] [CharZero L] (y : σ → L), AlgebraicIndependent ℚ y →
  AlgebraicIndependent ℚ (fun i => (y i)⁻¹) ∧ ∀ (G : MvPolynomial σ ℚ) (D : ℕ), (∀ i, G.degreeOf i ≤ D) ↔
    ∃ G' : MvPolynomial σ ℚ, aeval y G * (∏ i, (y i)⁻¹) ^ D = aeval (fun i => (y i)⁻¹) G'
def univariate_substitution_height_bound : Prop := ∀ (σ : Type) [Fintype σ] (P : MvPolynomial σ ℤ), P ≠ 0 → ∃ (c : σ → ℕ) (N : ℤ), N ≠ 0 ∧
  (∀ i, 1 ≤ c i ∧ c i ≤ P.totalDegree + 1) ∧
  let Q : Polynomial (MvPolynomial σ ℤ) :=
    aeval (fun i => Polynomial.C (X i) + Polynomial.C (C (c i : ℤ)) * Polynomial.X) P
  Q.natDegree = P.totalDegree ∧ Q.coeff P.totalDegree = C N ∧
  ∀ (D : ℕ) (B : ℝ), integer_matrix_properties P D B → ∀ k, integer_matrix_properties (Q.coeff k) D (((D : ℝ) + 2) ^ D * B)

def algebra_extension_step : Prop := ∀ (A B F : Type) [CommRing A] [CommRing B] [Field F] [IsAlgClosed F] (j : A →+* B) (φ : A →+* F),
  j.IsIntegral → RingHom.ker j ≤ RingHom.ker φ → ∃ ψ : B →+* F, ψ.comp j = φ
def quotient_ker_one_minus_sigma_mod_range : Prop := ∀ (σ L : Type) [Fintype σ] [Field L] [CharZero L] [IsAlgClosed L] (T : σ → L), IsTranscendenceBasis ℚ T →
  ∀ (F : Type) [Field F] [CharZero F] [IsAlgClosed F],
  (∀ t : σ → F, ∃ φ : integral_closure_with_rationals T →+* F, ∀ i, val φ (T i) = t i) ∧
  ∀ (φ : integral_closure_with_rationals T →+* F) (p : Polynomial L) (x : F), p.Monic → (∀ k, p.coeff k ∈ integral_closure_with_rationals T) →
    ∑ k ∈ Finset.range (p.natDegree + 1), val φ (p.coeff k) * x ^ k = 0 →
    ∃ a ∈ integral_closure_with_rationals T, p.eval a = 0 ∧ val φ a = x
def ideal_generation_bounds : Prop := ∀ (σ L : Type) [Fintype σ] [Field L] [CharZero L] [IsAlgClosed L] (T : σ → L), IsTranscendenceBasis ℚ T →
  ∀ a ∈ over_element_in_subring T, ∃ p : Polynomial (MvPolynomial σ ℤ), p.Monic ∧ p.natDegree = degree_2 T a ∧
    p.map (eval_ring_hom_transcendence_valuation_bounds_3 T) = (minpoly (kernel_sub T) a).map (algebraMap (kernel_sub T) L) ∧
    ∀ (D : ℕ) (B : ℝ), 1 ≤ B → lattice_reindexing_linear_maps T a D B → ∀ k, integer_matrix_properties (p.coeff k) ((degree_2 T a - k) * D) ((2 * B) ^ degree_2 T a)
def bounded_degree_and_evaluation_matrix : Prop := ∀ (σ L : Type) [Fintype σ] [Field L] [CharZero L] [IsAlgClosed L] (T : σ → L), IsTranscendenceBasis ℚ T →
  ∀ (a : L) (D : ℕ) (B : ℝ), 1 ≤ B →
  (a ∈ kernel_sub T → lattice_reindexing_linear_maps T a D B → ∃ f : MvPolynomial σ ℤ, aeval T f = a ∧ integer_matrix_properties f D B) ∧
  (∀ p : Polynomial L, p.Monic → p.eval a = 0 → (∀ k < p.natDegree, lattice_reindexing_linear_maps T (p.coeff k) ((p.natDegree - k) * D) B) →
    lattice_reindexing_linear_maps T a D (p.natDegree * B)) ∧
  ∀ (i : σ) (m : ℕ), a ∈ over_element_in_subring T → lattice_reindexing_linear_maps T (T i ^ m * a) D B → lattice_reindexing_linear_maps T a D (degree_2 T a * (2 * B) ^ degree_2 T a)
def height_bounds_and_monotonicity : Prop := ∀ (σ L : Type) [Fintype σ] [Field L] [CharZero L] [IsAlgClosed L] (T : σ → L), IsTranscendenceBasis ℚ T →
  ∀ (a : L) (D : ℕ) (B : ℝ), 1 ≤ B →
  (lattice_reindexing_linear_maps T a D B → ∀ (O : ValuationSubring L) (γ : O.ValueGroup), 1 ≤ γ → (∀ i, O.valuation (T i) ≤ γ) →
    O.valuation a ≤ γ ^ D) ∧
  ∀ (F k : Type) [Field F] [Field k] (φ : integral_closure_with_rationals T →+* F) (e : k →+* F) (t : σ → k) (x : k),
    (∀ i, e (t i) = val φ (T i)) → e x = val φ a →
    (∀ ν : AbsoluteValue k ℝ, IsNonarchimedean ν →
      (a ∈ over_element_in_subring T → (∀ i, ν (t i) ≤ 1) → ν x ≤ 1) ∧
      (lattice_reindexing_linear_maps T a D B → ∀ ρ : ℝ, 1 ≤ ρ → (∀ i, ν (t i) ≤ ρ) → ν x ≤ ρ ^ D)) ∧
    (lattice_reindexing_linear_maps T a D B → ∀ (ψ : k →+* ℂ) (ρ : ℝ), 1 ≤ ρ → (∀ i, ‖ψ (t i)‖ ≤ ρ) → ‖ψ x‖ ≤ B * ρ ^ D)
def equivariance_valuation_approximation : Prop := ∀ (σ L : Type) [Fintype σ] [Field L] [CharZero L] [IsAlgClosed L] (T : σ → L), IsTranscendenceBasis ℚ T →
  ∀ (F : Type) [Field F] (ev : integral_closure_with_rationals T →+* F) (a : L) (D Y n Z : ℕ), Indep (fun j => val ev (T j)) Z →
    lattice_reindexing_linear_maps T a D (2 ^ Y) → degree_2 T a ≤ n → n * D ≤ Z → n * (Y + 1) ≤ Z → val ev a = 0 → a = 0
def primitive_element_finite_extension_transcendence_valuation_bounds : Prop := ∀ (K L κ : Type) [Field K] [CharZero K] [Field L] [IsAlgClosed L] [Algebra K L]
  [Algebra.IsAlgebraic K L] [Fintype κ] (x : κ → L), ∃ c : κ → ℕ,
  (∀ i, c i ≤ Module.finrank K (IntermediateField.adjoin K (Set.range x)) ^ 2) ∧
  IntermediateField.adjoin K {∑ i, (c i : L) * x i} = IntermediateField.adjoin K (Set.range x)
def extension_existence_property : Prop := ∀ (σ L : Type) [Fintype σ] [Field L] [CharZero L] [IsAlgClosed L] (T : σ → L), IsTranscendenceBasis ℚ T →
  ∀ (u : L) (D : ℕ) (B : ℝ), 1 ≤ B → lattice_reindexing_linear_maps T u D B → lattice_reindexing_linear_maps T (tau_difference_formula T u) (degree_2 T u * D) ((2 * B) ^ degree_2 T u) ∧
  ∃ Δ : MvPolynomial σ ℤ, Δ ≠ 0 ∧ integer_matrix_properties Δ (degree_2 T u ^ 2 * D) ((2 * B) ^ degree_2 T u ^ 2) ∧
    (∃ b, lattice_reindexing_linear_maps T b (degree_2 T u ^ 2 * D) ((2 * B) ^ degree_2 T u ^ 2) ∧ tau_difference_formula T u * b = aeval T Δ) ∧
    ∀ p : Polynomial (MvPolynomial σ ℤ), p.map (eval_ring_hom_transcendence_valuation_bounds_3 T) = (minpoly (kernel_sub T) u).map (algebraMap (kernel_sub T) L) →
      ∃ a b : Polynomial (MvPolynomial σ ℤ), a * p + b * Polynomial.derivative p = Polynomial.C Δ
def algebraic_independence_transfer_transcendence_valuation_bounds : Prop := ∀ m : ℕ, ∃ c : ℕ, ∀ (σ κ R F : Type) [Fintype σ] [Fintype κ] [CommRing R] [IsDomain R] [Field F]
  [CharZero F] [IsAlgClosed F] (T : σ → R) (x : κ → R) (p : κ → Polynomial (MvPolynomial σ ℤ)) (ev : R →+* F)
  (f : MvPolynomial (σ ⊕ κ) ℤ) (X Z : ℕ), Fintype.card κ ≤ m → 2 ≤ X → X ^ c ≤ Z → Indep (fun i => ev (T i)) Z →
  AlgebraicIndependent ℤ T → (∀ j, monic_bounded_coeff_condition (p j) X ∧
    (p j).eval₂ (aeval T : MvPolynomial σ ℤ →ₐ[ℤ] R).toRingHom (x j) = 0) → integer_matrix_properties f X (2 ^ X) →
  ev (aeval (Sum.elim T x) f) = 0 → aeval (Sum.elim T x) f = 0

def specialization_to_transcendence_basis : Prop := ∀ m C : ℕ, ∃ C' : ℕ, ∀ (F : Type) [Field F] [CharZero F] [IsAlgClosed F] (S : Fin m → F) (P : ℕ),
  2 ≤ P → ∃ (r X : ℕ) (L : Type) (_ : Field L) (_ : CharZero L) (_ : IsAlgClosed L) (T : Fin r → L) (ξ : Fin m → L)
    (ev : integral_closure_with_rationals T →+* F) (N : ℕ), r ≤ m ∧ P ≤ X ∧ X ≤ P ^ C' ∧ presentation_data_descent_data_frobenius_lifting S X (X ^ C) T ξ ev N
def nonvanishing_or_specialization_dichotomy : Prop := ∀ m C : ℕ, ∃ C' : ℕ, ∀ (F : Type) [Field F] [CharZero F] [IsAlgClosed F] (S : Fin m → F) (i₀ : Fin m)
  (P : ℕ), S i₀ ≠ 0 → 2 ≤ P →
  (∃ (G : ℤ) (Q : MvPolynomial (Fin m) ℤ), G ≠ 0 ∧ |G| ≤ 2 ^ P ^ C' ∧ (G : F) = S i₀ * aeval S Q) ∨
  ∃ (n X : ℕ) (L : Type) (_ : Field L) (_ : CharZero L) (_ : IsAlgClosed L) (T : Fin (n + 1) → L) (ξ : Fin m → L)
    (ev : integral_closure_with_rationals T →+* F) (N : ℕ), n < m ∧ P ≤ X ∧ X ≤ P ^ C' ∧ presentation_data_descent_data_frobenius_lifting S X (X ^ C) T ξ ev N ∧
    ∃ Q : MvPolynomial (Fin m) ℤ, integer_matrix_properties Q X (2 ^ X) ∧ T 0 = ξ i₀ * aeval ξ Q
def finiteness_dichotomy_with_polynomial_data : Prop := ∀ m C : ℕ, ∃ C' : ℕ, ∀ (κ F : Type) [Fintype κ] [Field F] [CharZero F] [IsAlgClosed F] (S : κ → F)
  (i₀ : κ) (P : ℕ), Fintype.card κ ≤ m → S i₀ ≠ 0 → 2 ≤ P →
  (∃ (G : ℤ) (Q : MvPolynomial κ ℤ), G ≠ 0 ∧ |G| ≤ 2 ^ P ^ C' ∧ (G : F) = S i₀ * aeval S Q) ∨
  ∃ (n Y N a : ℕ) (G : Fin (n + 1) → MvPolynomial κ ℤ) (Q : MvPolynomial κ ℤ)
    (p : κ → Polynomial (MvPolynomial (Fin (n + 1)) ℤ)) (J : MvPolynomial (Fin (n + 1)) ℤ),
    n < m ∧ P ≤ Y ∧ Y ≤ P ^ C' ∧ 0 < N ∧ N ≤ 2 ^ Y ∧ (∀ j, integer_matrix_properties (G j) Y (2 ^ Y)) ∧ integer_matrix_properties Q Y (2 ^ Y) ∧
    Indep (fun j => aeval S (G j)) (Y ^ C) ∧ aeval S (G 0) = S i₀ * aeval S Q ∧
    ¬ X 0 ∣ J ∧ integer_matrix_properties J Y (2 ^ Y) ∧ a ≤ Y ∧
    ∀ j, monic_bounded_coeff_condition (p j) Y ∧ (p j).eval₂ (eval_ring_hom_transcendence_valuation_bounds_3 fun i => aeval S (G i)) (N * S j) = 0 ∧
      ∃ A B : Polynomial (MvPolynomial (Fin (n + 1)) ℤ),
        A * p j + B * Polynomial.derivative (p j) = Polynomial.C (X 0 ^ a * J)

def derivations_extend_to_transcendence_basis : Prop := ∀ (σ L : Type) [Fintype σ] [Field L] [CharZero L] [IsAlgClosed L] (T : σ → L), IsTranscendenceBasis ℚ T →
  ∀ w : σ → L, ∃ δ : Derivation ℤ L L, ∀ i, δ (T i) = w i
def derivation_height_bound_iteration : Prop := ∃ c : ℕ, ∀ (σ L : Type) [Fintype σ] [Field L] [CharZero L] [IsAlgClosed L] (T : σ → L), IsTranscendenceBasis ℚ T →
  ∀ (δ : Derivation ℤ L L) (i₀ : σ), δ (T i₀) = T i₀ → (∀ i, i ≠ i₀ → δ (T i) = 0) →
  ∀ (u : L) (X : ℕ) (q : MvPolynomial (Option σ) ℤ) (Λ : Finset (ℕ × ℕ)), 2 ≤ X → lattice_reindexing_linear_maps T u X (2 ^ X) → degree_2 T u ≤ X →
    integer_matrix_properties q X (2 ^ X) → Λ.card ≤ X → (∀ p ∈ Λ, p.1 ≤ X ∧ p.2 ≤ X) →
    lattice_reindexing_linear_maps T (tau_difference_formula T u ^ (2 * Λ.card) * avg_det δ Λ (aeval (fun o : Option σ => o.elim u T) q)) (X ^ c) (2 ^ X ^ c)

def subgroup_generation_by_frobenius : Prop := ∀ (R L : Type) [CommRing R] [Field L] (j : R →+* L) (π : R), Function.Injective j → Prime π →
  ∃ O : ValuationSubring L, Over j π O
def transcendence_degree_lower_bound_roth_type_height_bounds : Prop := ∀ n : ℕ, ∃ c : ℕ, ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (T : Fin (n + 1) → L), IsTranscendenceBasis ℚ T →
  ∀ (κ : Type) [Fintype κ] (x : κ → L) (X₂ C D₀ M N₀ : ℕ) (J : MvPolynomial (Fin (n + 1)) ℤ) (O : ValuationSubring L)
    (units_subgroup : IntermediateField (kernel_sub T) L) (B : Finset (units_subgroup →ₐ[kernel_sub T] L)),
    units_subgroup = IntermediateField.adjoin (kernel_sub T) (Set.range x) → Module.finrank (kernel_sub T) units_subgroup = N₀ → Fintype.card κ ≤ 2 ^ X₂ →
    (∀ i, lattice_reindexing_linear_maps T (x i) X₂ (2 ^ X₂)) → ¬ X 0 ∣ J → J.totalDegree ≤ C →
    good_element_structure_valuation_integral_closure_convergence T units_subgroup (T 0 * aeval T J) → Over (eval_ring_hom_transcendence_valuation_bounds_3 T) (X 0) O → truncation_cone_approximation O B →
    M * B.card * ((n + 1) * D₀ + 2 * N₀ * X₂ + (C + 1) * M + 1) ^ n < N₀ * D₀ ^ (n + 1) →
    ∃ ψ : units_subgroup, ψ ≠ 0 ∧ lattice_reindexing_linear_maps T (ψ : L) ((n + 1) * D₀ + 2 * N₀ * X₂) (2 ^ (X₂ + N₀ + D₀ + M + 2) ^ c) ∧
      ∀ ι ∈ B, O.valuation (ι ψ) ≤ O.valuation (T 0) ^ M
def base_case_congruence_lift : Prop := ∀ n : ℕ, ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (T : Fin (n + 1) → L), IsTranscendenceBasis ℚ T →
  ∀ (O : ValuationSubring L) (units_subgroup : IntermediateField (kernel_sub T) L) [FiniteDimensional (kernel_sub T) units_subgroup] (𝔪 : Ideal (over_element_in_subring T))
    (f : units_subgroup) (k : ℕ), 𝔪.IsPrime → Over (eval_ring_hom_transcendence_valuation_bounds_3 T) (X 0) O → T 0 ^ k * f ∈ over_element_in_subring T →
    (∀ ι : units_subgroup →ₐ[kernel_sub T] L, (∀ (b : units_subgroup) (h : (b : L) ∈ over_element_in_subring T), O.valuation (ι b) < 1 → ⟨b, h⟩ ∈ 𝔪) → ι f ∈ O) →
    ∃ (α : units_subgroup) (h : (α : L) ∈ over_element_in_subring T), ⟨α, h⟩ ∉ 𝔪 ∧ (α : L) * f ∈ over_element_in_subring T
def valuation_subring_equivalence_via_embedding : Prop := ∀ n : ℕ, ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (T : Fin (n + 1) → L), IsTranscendenceBasis ℚ T →
  ∀ (O O' : ValuationSubring L) (units_subgroup : IntermediateField (kernel_sub T) L) [FiniteDimensional (kernel_sub T) units_subgroup],
    Over (eval_ring_hom_transcendence_valuation_bounds_3 T) (X 0) O → Over (eval_ring_hom_transcendence_valuation_bounds_3 T) (X 0) O' → ∃ ι : units_subgroup →ₐ[kernel_sub T] L, ∀ a : units_subgroup, (a : L) ∈ O' ↔ ι a ∈ O
def power_series_order_bound : Prop := ∀ n : ℕ, ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (T : Fin (n + 1) → L), IsTranscendenceBasis ℚ T →
  ∀ (O : ValuationSubring L) (a : L), Over (eval_ring_hom_transcendence_valuation_bounds_3 T) (X 0) O → a ≠ 0 →
    ∃ (e : ℕ) (k : ℤ), 1 ≤ e ∧ e ≤ degree_2 T a ∧ O.valuation a ^ e = O.valuation (T 0) ^ k

end matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds
