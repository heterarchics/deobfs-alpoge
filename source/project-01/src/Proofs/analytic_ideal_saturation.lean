import Proofs.matrix_poly_differential_ops

noncomputable section

open MvPolynomial NumberField Topology derivation_frame_existence
open Filter hiding map

namespace ideal_saturation_main_theorems

structure combinatorial_data_structure (s N n d a b : ℕ) (θ : V_sum N (index_data_structure s N d)) where
  P : ∀ (L : Type) [Field L], approximate_eigen_valuation s N L → Prop
  basic : ∀ (L : Type) [Field L] (F : approximate_eigen_valuation s N L), P L F →
    support_bounded_by_degree_ideal_saturation_main_theorems d F ∧ homogeneous_effective_property n d a b (logHeight_sum_bound d F) ∧ ∃ I, (jacobian_coefficient_matrix I F).det ≠ 0
  move : ∀ (L : Type) [Field L] [CharZero L] (F : approximate_eigen_valuation s N L) (g : GL (Fin N) L), P L F → P L (matrix_substitution_polynomial g.val F)
  field : ∀ (K L : Type) [Field K] [CharZero K] [Field L] (φ : K →+* L) (F : approximate_eigen_valuation s N K), P L (map φ F) ↔ P K F
  build_monic_poly : ∀ (A E : Type) [CommRing A] [IsDomain A] [CharZero A] [Field E] [Algebra A E] [IsFractionRing A E]
    (F : approximate_eigen_valuation s N A), support_bounded_by_degree_ideal_saturation_main_theorems d F → local_holds_globally A fun L _ φ => CharZero L → P L (map φ F) → P E (map (algebraMap A E) F)
  inj : ∀ (p : ℕ) (k E : Type) [Field k] [Algebra k ℂ] [Field E] [Algebra k E] (F₀ : approximate_eigen_valuation s N E)
    (δ₀ : Fin p → Derivation k E E), P E F₀ → (∀ (v : Fin p → E) Y, derivation_coefficient_map_ideal_saturation_main_theorems (∑ i, v i • δ₀ i) F₀ = matrix_differential_operator_ideal_saturation_main_theorems Y F₀ → v = 0) →
    ∃ T : Set E, T.Finite ∧ ∀ (A : Subalgebra k E) (F : approximate_eigen_valuation s N A) (δ : Fin p → Derivation k A A), A.FG → T ⊆ A →
      map (A.val : A →+* E) F = F₀ → (∀ i (x : A), (δ i x : E) = δ₀ i x) →
        ∀ φ : A →ₐ[k] ℂ, LinearIndependent ℂ fun i => bilinear_form_evaluation_ideal_saturation_main_theorems d θ F φ (δ i)

def analytic_extension_property_ideal_saturation_main_theorems : Prop := ∀ (p : ℕ) (k A : Type) [Field k] [Algebra k ℂ] [CommRing A] [Algebra k A] [Algebra.FiniteType k A]
  (δ : Fin p → Derivation k A A) (φ : A →ₐ[k] ℂ) (v : Fin p → ℂ), ∃ (r : ℝ) (Φ : (Fin 1 → ℂ) → A →ₐ[k] ℂ), 0 < r ∧
    Φ 0 = φ ∧ ∀ x, AnalyticOnNhd ℂ (fun y => Φ y x) (Metric.ball 0 r) ∧
      fderiv ℂ (fun y => Φ y x) 0 (fun _ => 1) = ∑ i, v i * φ (δ i x)

def analytic_family_derivative_compatibility : Prop := ∀ (s N n d a b p : ℕ) (k A : Type) [Field k] [Algebra k ℂ] [CommRing A] [Algebra k A] (F : approximate_eigen_valuation s N A)
  (U : Set (Fin p → ℂ)) (Φ : (Fin p → ℂ) → A →ₐ[k] ℂ), homogeneous_effective_property n d a b (logHeight_sum_bound d F) → IsOpen U →
  (∀ x, AnalyticOnNhd ℂ (fun y => Φ y x) U) → good_family_structure n d a b U (fun y => span_2 (Φ y : A →+* ℂ) (logHeight_sum_bound d F)) ∧
    ∀ (q : ℕ) (δ : Fin q → Derivation k A A) (c : Fin q → ℂ) (y v : Fin p → ℂ),
      (∀ x, fderiv ℂ (fun y' => Φ y' x) y v = ∑ i, c i * Φ y (δ i x)) →
        tuple_l_a_P_Q_R d (fun y => span_2 (Φ y : A →+* ℂ) (logHeight_sum_bound d F)) y v = ∑ i, c i • span_2 (Φ y : A →+* ℂ) (logHeight_sum_bound d (derivation_coefficient_map_ideal_saturation_main_theorems (δ i) F))

def norm_bound_on_ball : Prop := ∀ (N n d a b : ℕ) (J : Type) (c R : ℝ) (θ : V_sum N J) (G : (Fin 1 → ℂ) → J → hermitian_complex_structure N),
  admissible_form_structure n d a b c θ → 0 < R → good_family_structure n d a b (Metric.ball 0 R) G → c * ‖coefficient_true_branch d θ G 0 fun _ => 1‖ ^ 2 ≤ 2 / R ^ 2

def derivation_independence_property : Prop := ∀ (s N n d a b p : ℕ) (c : ℝ) (θ : V_sum N (index_data_structure s N d)) (k A : Type) [Field k] [Algebra k ℂ]
  [CommRing A] [Algebra k A] (τ : Fin p → A) (δ : Fin p → Derivation k A A) (F : approximate_eigen_valuation s N A), admissible_form_structure n d a b c θ →
  homogeneous_effective_property n d a b (logHeight_sum_bound d F) → (∀ i j, δ i (τ j) = if i = j then 1 else 0) →
  (∀ φ : A →ₐ[k] ℂ, LinearIndependent ℂ fun i => bilinear_form_evaluation_ideal_saturation_main_theorems d θ F φ (δ i)) → analytic_weight_continuity δ (teichmuller_product d θ δ F)

def derivation_form_gl_invariance : Prop := ∀ (s N n d a b p : ℕ) (c : ℝ) (θ : V_sum N (index_data_structure s N d)) (k A : Type) [Field k] [Algebra k ℂ]
  [CommRing A] [Algebra k A] [Algebra.FiniteType k A] (δ : Fin p → Derivation k A A) (F : approximate_eigen_valuation s N A) (g : GL (Fin N) A),
  admissible_form_structure n d a b c θ → support_bounded_by_degree_ideal_saturation_main_theorems d F → homogeneous_effective_property n d a b (logHeight_sum_bound d F) → homogeneous_effective_property n d a b (logHeight_sum_bound d (matrix_substitution_polynomial g.val F)) →
    teichmuller_product d θ δ (matrix_substitution_polynomial g.val F) = teichmuller_product d θ δ F

def derivation_coefficient_bound_derivation_frame_existence : Prop := ∀ (s N n d a b p : ℕ) (c : ℝ) (θ : V_sum N (index_data_structure s N d)) (e : NullstellensatzCertificate s N (N - (n + 1)) d),
  admissible_form_structure n d a b c θ → ∃ (u u' : ℕ) (B : ℝ), ∀ (k A : Type) [Field k] [Algebra k ℂ] [CommRing A] [Algebra k A]
    [Algebra.FiniteType k A] (δ : Fin p → Derivation k A A) (F : approximate_eigen_valuation s N A) (φ : A →ₐ[k] ℂ) (l : Fin e.t) (R : ℝ),
    support_bounded_by_degree_ideal_saturation_main_theorems d F → homogeneous_effective_property n d a b (logHeight_sum_bound d F) → 1 ≤ R → (∀ α, ‖φ (F.coeff α)‖ ≤ R) →
      teichmuller_product d θ δ F φ * ‖φ (coefficient_extraction_ring_hom F (e.φ l) ^ u')‖ ^ 2 ≤
        B * R ^ (2 * u) * ∑ α : Fin p → column_degree_d_exponent_finset s N d, ‖φ (Matrix.of fun i j => δ i (F.coeff (α j).1)).det‖ ^ 2

def derivation_localization_bound : Prop := ∀ (s N n d a b : ℕ) (c : ℝ) (θ : V_sum N (index_data_structure s N d)) (k A' A ι : Type) [Field k] [Algebra k ℂ]
  [CommRing A'] [CommRing A] [Algebra k A'] [Algebra k A] [Algebra A' A] [IsScalarTower k A' A] [Finite ι] (y : ι → A')
  (e u : A') [IsLocalization.Away e A] (D' : Derivation k A' A') (D : Derivation k A A) (F : approximate_eigen_valuation s N A),
  admissible_form_structure n d a b c θ → Algebra.adjoin k (Set.range y) = ⊤ → D' e = e * u →
  (∀ x, D (algebraMap A' A x) = algebraMap A' A (D' x)) → homogeneous_effective_property n d a b (logHeight_sum_bound d F) →
    ∃ (m : ℕ) (B : ℝ), ∀ (φ : A →ₐ[k] ℂ) (R : ℝ), 1 ≤ R → (∀ i, ‖φ (algebraMap A' A (y i))‖ ≤ R) →
      ‖bilinear_form_evaluation_ideal_saturation_main_theorems d θ F φ D‖ ≤ B * R ^ m

def exterior_power_derivations : Prop := ∀ (s N n d a b p : ℕ) (c : ℝ) (θ : V_sum N (index_data_structure s N d)) (k E : Type) [Field k] [Algebra k ℂ]
  [Field E] [Algebra k E] (F₀ : approximate_eigen_valuation s N E), admissible_form_structure n d a b c θ → homogeneous_effective_property n d a b (logHeight_sum_bound d F₀) →
  ∃ T : Set E, T.Finite ∧ ∀ (A' A : Subalgebra k E) (e : E) (D : Fin p → Derivation k E E)
    (δ : Fin p → Derivation k A A) (M : Matrix (Fin p) (Fin p) A) (F : approximate_eigen_valuation s N A), good_subalgebra_with_derivations T A' e D → A' ≤ A →
    e⁻¹ ∈ A → map (A.val : A →+* E) F = F₀ → (∀ b (x : A), D b x = ∑ a, (M b a : E) * δ a x) →
      ∃ (q : ℕ) (y : Fin q → A) (B : ℝ), (∀ i, (y i : E) ∈ A') ∧
        ∀ φ : A →ₐ[k] ℂ, teichmuller_product d θ δ F φ * ‖φ M.det‖ ^ 2 ≤ B * ∑ i, ‖φ (y i)‖ ^ 2

def valuation_bound_with_derivations_derivation_frame_existence : Prop := ∀ (k E J : Type) [Field k] [Algebra k ℂ] [Field E] [Algebra k E] [Fintype J] (p : ℕ)
  (A : Subalgebra k E) [IsFractionRing A E] (τ : Fin p → A) (δ : Fin p → Derivation k A A) (W : (A →ₐ[k] ℂ) → ℝ)
  (κ : J → Type) [∀ j, Fintype (κ j)] (a : ∀ j, κ j → A) (b : J → A), 0 < p → A.FG →
  IsTranscendenceBasis k (fun i => (τ i : E)) → (∀ i j, δ i (τ j) = if i = j then 1 else 0) →
  (∀ i, ∃ D : Derivation k E E, ∀ x : A, (δ i x : E) = D x) → analytic_weight_continuity δ W →
  (∀ j, b j ≠ 0 ∧ ∃ B : ℝ, ∀ φ : A →ₐ[k] ℂ, W φ * ‖φ (b j)‖ ^ 2 ≤ B * ∑ β, ‖φ (a j β)‖ ^ 2) →
    ∃ (m : ℕ) (s : E), 0 < m ∧ s ≠ 0 ∧ ∀ O : ValuationSubring E, Over k O → ∀ i j,
      ∃ β, O.valuation (s * (one_2 τ i : A) * (b j : E) ^ m) ≤ O.valuation (a j β : E) ^ m

def parametric_predicate_wrapper (Q : ∀ (s N n d : ℕ), (∀ (L : Type) [Field L], approximate_eigen_valuation s N L → Prop) → Prop) : Prop :=
  ∀ (s N n d a b : ℕ) (c : ℝ) (θ : V_sum N (index_data_structure s N d)) (𝒞 : combinatorial_data_structure s N n d a b θ), admissible_form_structure n d a b c θ → Q s N n d 𝒞.P

def Core : Prop := parametric_predicate_wrapper fun s N n d P => ∀ (p : ℕ) (k E J : Type) [Field k] [Algebra k ℂ] [Field E] [Algebra k E]
  [Finite J] (τ : Fin p → E) (δ : Fin p → Derivation k E E) (F : approximate_eigen_valuation s N E) (h : J → GL (Fin N) E), 0 < p →
  (⊤ : IntermediateField k E).FG → IsTranscendenceBasis k τ → (∀ a b, δ a (τ b) = if a = b then 1 else 0) → P E F →
  (∀ (D : Derivation k E E) Y, derivation_coefficient_map_ideal_saturation_main_theorems D F = matrix_differential_operator_ideal_saturation_main_theorems Y F → D = 0) →
    ∃ (m : ℕ) (t : E), 0 < m ∧ t ≠ 0 ∧ ∀ O : ValuationSubring E, Over k O → ∀ i,
      (∃ z : Fin p → E, O.valuation (t * one_2 τ i) ≤ O.valuation (Matrix.of fun b a => δ a (z b) / z b).det ^ m) ∧
      ∀ j, ramification_condition_ramification_uniformization (N - (n + 1)) d O (matrix_substitution_polynomial (h j).val F) → ∃ α : Fin p → tree_node_tree_pullback_submodule s N →₀ ℕ,
        O.valuation (t * one_2 τ i) ≤ O.valuation (Matrix.of fun b a => δ a ((matrix_substitution_polynomial (h j).val F).coeff (α b))).det ^ m

def variant_with_algebraic_independence : Prop := parametric_predicate_wrapper fun s N n d P => ∀ (p : ℕ) (k L J : Type) [Field k] [Algebra k ℂ] [Field L] [Algebra k L]
  [Finite J] (τ : Fin p → L) (F : approximate_eigen_valuation s N L) (h : J → GL (Fin N) L), 0 < p → AlgebraicIndependent k τ → P L F →
  (∀ (D : Derivation k L L) Y, derivation_coefficient_map_ideal_saturation_main_theorems D F = matrix_differential_operator_ideal_saturation_main_theorems Y F → ∀ a, D (τ a) = 0) →
  (∀ D : Derivation k L L, (∀ a, D (τ a) = 0) → derivation_coefficient_map_ideal_saturation_main_theorems D F = 0 ∧ ∀ j i i', D ((h j).val i i') = 0) →
    ∃ (m : ℕ) (t : L), 0 < m ∧ t ≠ 0 ∧ ∀ O : ValuationSubring L, Over k O → ∀ i,
      (∃ (z : Fin p → L) (M : Matrix (Fin p) (Fin p) L), O.valuation (t * one_2 τ i) ≤ O.valuation M.det ^ m ∧
        ∀ (D : Derivation k L L) b, ∑ a, M b a * D (τ a) = D (z b) / z b) ∧
      ∀ j, ramification_condition_ramification_uniformization (N - (n + 1)) d O (matrix_substitution_polynomial (h j).val F) →
        ∃ (α : Fin p → tree_node_tree_pullback_submodule s N →₀ ℕ) (M : Matrix (Fin p) (Fin p) L), O.valuation (t * one_2 τ i) ≤ O.valuation M.det ^ m ∧
          ∀ (D : Derivation k L L) b, ∑ a, M b a * D (τ a) = D ((matrix_substitution_polynomial (h j).val F).coeff (α b))

def main_frame_existence_theorem : Prop := parametric_predicate_wrapper fun s N n d P => ∀ (k K : Type) [Field k] [Algebra k ℂ] [Field K] [Algebra k K]
  (F : approximate_eigen_valuation s N K) (𝒯 : Set (Set K)), P K F → 𝒯.Finite →
  (∀ T ∈ 𝒯, ∀ O : ValuationSubring K, Over k O → T ⊆ O → generic_integral_reduction (N - (n + 1)) d O F) →
    ∃ (p m : ℕ) (τ : Fin p → K) (f : K) (g : GL (Fin N) (AlgebraicClosure K)), AlgebraicIndependent k τ ∧ f ≠ 0 ∧
      (∀ α, IsAlgebraic (IntermediateField.adjoin k (Set.range fun a => algebraMap K (AlgebraicClosure K) (τ a)))
        ((matrix_substitution_polynomial g.val (map (algebraMap K (AlgebraicClosure K)) F)).coeff α)) ∧
      ∀ O : ValuationSubring K, Over k O →
        ∃ ρ, Frame k O {z | (∃ T ∈ 𝒯, T ⊆ O) → O.valuation z = 1} τ ρ ∧ ∀ i, f * one_2 τ i * ρ ^ m ∈ O

def bivariate_eval_subalgebra : Prop := ∀ (s N d p : ℕ) (K : Type) [Field K] [CharZero K] (x : column_degree_d_exponent_finset s N d → K) (τ : Fin p → K)
  (g : GL (Fin N) (AlgebraicClosure K)) (Q : (tree_node_tree_pullback_submodule s N →₀ ℕ) → Polynomial (MvPolynomial (Fin p) ℚ))
  (u₀ : MvPolynomial (column_degree_d_exponent_finset s N d) ℚ) (w : Fin p → MvPolynomial (column_degree_d_exponent_finset s N d) ℚ),
  IntermediateField.adjoin ℚ (Set.range x) = ⊤ → (∀ a, aeval x (w a) = aeval x u₀ * τ a) →
  (∀ α, aeval τ (Q α).leadingCoeff ≠ 0 ∧ (Q α).eval₂ ((algebraMap K (AlgebraicClosure K)).comp
    (aeval τ : MvPolynomial (Fin p) ℚ →ₐ[ℚ] K).toRingHom)
      ((matrix_substitution_polynomial g.val (map (algebraMap K (AlgebraicClosure K)) (reconstruct_from_coefficients_ideal_saturation_main_theorems x))).coeff α) = 0) →
  ∃ u : MvPolynomial (column_degree_d_exponent_finset s N d) ℚ, aeval x u ≠ 0 ∧ ∀ r, ∃ c : ℕ, ∀ (F : Type) [Field F] [NumberField F]
    (y : column_degree_d_exponent_finset s N d → F) (H : ℝ), Module.finrank ℚ F = r → 1 ≤ H →
    (∀ P : MvPolynomial (column_degree_d_exponent_finset s N d) ℚ, aeval x P = 0 → aeval y P = 0) → aeval y (u * u₀) ≠ 0 →
    (∀ a, size_bound_class H (aeval y (w a) / aeval y u₀)) →
      ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra F L) (h : GL (Fin N) L), Module.finrank ℚ L ≤ c ∧
        ∀ α, size_bound_class (c * H ^ c) ((matrix_substitution_polynomial h.val (map (algebraMap F L) (reconstruct_from_coefficients_ideal_saturation_main_theorems y))).coeff α)

def uniform_boundedness_principle : Prop := ∀ (ι : Type) [Finite ι] (Q : ℕ → ∀ (F : Type) [Field F] [NumberField F], (ι → F) → Prop),
  (∀ c c', c ≤ c' → ∀ (F : Type) [Field F] [NumberField F] y, Q c F y → Q c' F y) →
  (∀ (K : Type) [Field K] [CharZero K] (x : ι → K), IntermediateField.adjoin ℚ (Set.range x) = ⊤ →
    ∃ (u : MvPolynomial ι ℚ) (c : ℕ), aeval x u ≠ 0 ∧ ∀ (F : Type) [Field F] [NumberField F] (y : ι → F),
      (∀ P : MvPolynomial ι ℚ, aeval x P = 0 → aeval y P = 0) → aeval y u ≠ 0 → Q c F y) →
    ∃ c, ∀ (F : Type) [Field F] [NumberField F] (y : ι → F), Q c F y

def main_structure_unitary_approximation_setup : Prop := parametric_predicate_wrapper fun s N n d P => ∀ r : ℕ, ∃ c : ℕ, ∀ (K : Type) [Field K] [NumberField K],
  Module.finrank ℚ K = r → ∀ (M : ℕ) (F : approximate_eigen_valuation s N K), 0 < M → P K F →
    (∀ O : ValuationSubring K, O.valuation (M : K) = 1 → ramification_condition_ramification_uniformization (N - (n + 1)) d O F) → bounded_coefficients_after_extension c M F

def property_equivalence_existence : Prop := ∀ (s N n d a b : ℕ) (θ : V_sum N (index_data_structure s N d)), syzygy_condition n d a b θ →
  ∃ 𝒞 : combinatorial_data_structure s N n d a b θ, ∀ (L : Type) [Field L] (F : approximate_eigen_valuation s N L), 𝒞.P L F ↔ good_polynomial_structure_ideal_saturation_main_theorems n d a b F

end ideal_saturation_main_theorems
