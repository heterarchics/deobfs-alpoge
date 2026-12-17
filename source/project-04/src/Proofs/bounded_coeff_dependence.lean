import Proofs.computable_height_bounds_3
import Proofs.derivation_quadratic_form

noncomputable section

open MvPolynomial NumberField IsDedekindDomain Module
open Filter hiding map

namespace derivation_frame_existence.algebraic_independence_bounding

section evaluation_continuity_factorization
variable {ι κ L : Type} [Fintype ι] [Field L] {p c : ℕ}

def mvPoly_from_coeff_function {b : ℕ} (a : (Fin b → Option ι) → ℤ) : MvPolynomial ι ℤ := ∑ w, C (a w) * ∏ j, (w j).elim 1 X

def boolean_formula (b : ℕ) (P : MvPolynomial ι ℤ) : Prop := ∃ a : (Fin b → Option ι) → ℤ, (∀ w, (a w).natAbs ≤ b) ∧ P = mvPoly_from_coeff_function a

def Val (b : ℕ) (y : ι → L) (t : L) : Prop := ∃ P, boolean_formula b P ∧ aeval y P = t

def scaled_val_at_bound (b : ℕ) (y : ι → L) (t : L) : Prop := ∃ s, s ≠ 0 ∧ Val b y s ∧ Val b y (s * t)

def polynomial_data_structure (b : ℕ) (y : ι → L) (t : L) : Prop := ∃ a : Fin b → L, a ≠ 0 ∧ (∀ k, Val b y (a k)) ∧ ∑ k, a k * t ^ (k : ℕ) = 0

def independent_pair_structure (E : ℕ) (τ : ι → L) : Prop := ∀ P, boolean_formula E P → aeval τ P = 0 → P = 0

def sqrt_expression_vanishing (b : ℕ) (τ : ι → L) (u : L) (v : ι → L) : Prop := ∃ R : MvPolynomial (Option ι) ℤ, boolean_formula b R ∧
  aeval (fun o : Option ι => o.elim u τ) R = 0 ∧ aeval (fun o : Option ι => o.elim u τ) (pderiv none R) ≠ 0 ∧
    ∀ a, aeval (fun o : Option ι => o.elim u τ) (pderiv (some a) R) +
      v a * aeval (fun o : Option ι => o.elim u τ) (pderiv none R) = 0

def measurable_fibration_structure (b : ℕ) (y : ι → L) (h h' : Fin c → κ → L) : Prop := ∀ k : Fin c → κ, ∃ N ≤ b, 0 < N ∧ ∃ Q : Fin c → L,
  (∀ j, Val b (Sum.elim y (Sum.elim (fun j => h j (k j)) fun j => h' j (k j))) (Q j)) ∧ (N : L) = ∑ j, h j (k j) * Q j

def witness_determinant (u : Fin p → L) (v : Fin p → Fin p → L) : L := (Matrix.of fun a i => v a i / u i).det

def sigma_tendsto_at_top (s : L) (τ u : Fin p → L) (ξ : L) : Option (Fin p) ⊕ Option (Fin p ⊕ Fin p) → L :=
  Sum.elim (fun i => s / i.elim 1 τ) fun o => o.elim ξ⁻¹ (Sum.elim u fun i => (u i)⁻¹)

def herbrand_method_condition (E b : ℕ) (y : ι → L) (τ : Fin p → L) : Prop := ∃ c ≤ b, ∃ m ≤ b, ∃ (u : Fin c → Fin p → L)
  (v : Fin c → Fin p → Fin p → L) (ξ : Fin c → L) (f : L), independent_pair_structure E τ ∧ f ≠ 0 ∧ scaled_val_at_bound b y f ∧ (∀ a, τ a ≠ 0 ∧ scaled_val_at_bound b y (τ a)) ∧
  (∀ j, ξ j ≠ 0 ∧ witness_determinant (u j) (v j) ≠ 0 ∧ scaled_val_at_bound b y (ξ j) ∧ ∀ i, scaled_val_at_bound b y (u j i) ∧ sqrt_expression_vanishing b τ (u j i) fun a => v j a i) ∧
  measurable_fibration_structure b (fun _ : Unit => (0 : L)) (fun j (i : Option (Fin p)) => witness_determinant (u j) (v j) ^ m / f / i.elim 1 τ) (fun _ _ => 0) ∧
  measurable_fibration_structure b y (fun j => sigma_tendsto_at_top ((witness_determinant (u j) (v j) * ξ j) ^ m / f) τ (u j) (ξ j)) fun j => Sum.elim (fun _ => 0) fun _ => (ξ j)⁻¹

def polynomial_approximation_property_computable_height_bounds_4 {n : ℕ} (E b : ℕ) (F : MvPolynomial (Fin n) L) (y : ι → L) : Prop := ∃ p ≤ b, ∃ τ : Fin p → L,
  herbrand_method_condition E b y τ ∧ ∃ g g' : Matrix (Fin n) (Fin n) L, g * g' = 1 ∧ (∀ i j, polynomial_data_structure b y (g i j)) ∧
    ∀ α, polynomial_data_structure b τ ((subst g F).coeff α)

end evaluation_continuity_factorization

abbrev connected_decomposition_group_action (n d N : ℕ) : Type := (Fin d → Fin n) ⊕ (Fin n × Fin n) × (Fin N → Option (Fin n))

section
variable {n d N : ℕ} {A : Type} [CommRing A]

def degree_bounded_polynomial (y : connected_decomposition_group_action n d N → A) : MvPolynomial (Fin n) A := ∑ w : Fin d → Fin n, C (y (.inl w)) * ∏ j, X (w j)

def derivative_coefficient_polynomial (y : connected_decomposition_group_action n d N → A) (i j : Fin n) : MvPolynomial (Fin n) A :=
  ∑ w : Fin N → Option (Fin n), C (y (.inr ((i, j), w))) * ∏ k, (w k).elim 1 X

def multivariate_ideal_membership (y : connected_decomposition_group_action n d N → A) : Prop := ∀ i, X i ^ N = ∑ j, derivative_coefficient_polynomial y i j * pderiv j (degree_bounded_polynomial y)
end

def computable_function_closure_3 (P : ℕ → ℕ → Prop) : Prop := ∃ c : ℕ → ℕ, Computable c ∧ ∀ σ, P σ (c σ)

def closure_under_arithmetic : Prop := ∀ f g : ℕ → ℕ, (Primrec f → Primrec g → (Primrec fun σ => f σ + g σ) ∧ (Primrec fun σ => f σ * g σ) ∧
    (Primrec fun σ => f σ ^ g σ) ∧ Primrec fun σ => (f σ).factorial) ∧ (Computable f → Computable g →
  (Computable fun σ => f σ + g σ) ∧ (Computable fun σ => f σ * g σ) ∧ (Computable fun σ => f σ ^ g σ) ∧
    Computable fun σ => (f σ).factorial)

def bounded_coefficient_characterization : Prop := ∀ (ι : Type) [Fintype ι] (P : MvPolynomial ι ℤ) (b : ℕ),
  (P.totalDegree ≤ b → (∀ α, (P.coeff α).natAbs ≤ b) → boolean_formula b P) ∧ (∀ᶠ b' in atTop, boolean_formula b' P) ∧ (boolean_formula b P →
    (∀ b', b ≤ b' → boolean_formula b' P) ∧ P.totalDegree ≤ b ∧ ∑ α ∈ P.support, (P.coeff α).natAbs ≤ b * (Fintype.card ι + 1) ^ b)

def field_extension_data : Prop := ∀ (ι L : Type) [Fintype ι] [Field L] [CharZero L] (y : ι → L) (t : L),
  (t ∈ IntermediateField.adjoin ℚ (Set.range y) → ∀ᶠ b in atTop, scaled_val_at_bound b y t) ∧
  (IsAlgebraic (IntermediateField.adjoin ℚ (Set.range y)) t → (∀ᶠ b in atTop, polynomial_data_structure b y t) ∧
    ∀ [DecidableEq ι] (D : ι → Derivation ℚ L L), (∀ a i, D a (y i) = if a = i then 1 else 0) →
      ∀ᶠ b in atTop, sqrt_expression_vanishing b y t fun a => D a t)

def transcendence_height_bounds : Prop := ∀ (ι K L : Type) [Fintype ι] [Field K] [Field L] (φ : K →+* L) (E b p : ℕ) (y : ι → K),
  (∀ t, polynomial_data_structure b (φ ∘ y) (φ t) ↔ polynomial_data_structure b y t) ∧ ∀ τ' : Fin p → L, herbrand_method_condition E b (φ ∘ y) τ' ↔ ∃ τ, τ' = φ ∘ τ ∧ herbrand_method_condition E b y τ

def absolute_value_bound_property_computable_height_bounds_4 : Prop := ∀ (ι κ L : Type) [Fintype ι] [Field L] [CharZero L] (b c : ℕ) (y : ι → L) (h h' : Fin c → κ → L)
  (w : AbsoluteValue L ℝ), measurable_fibration_structure b y h h' → (∀ i, w (y i) ≤ 1) →
  (IsNonarchimedean w → ∃ j, ∀ k, w (h' j k) ≤ 1 → w (b.factorial : L) ≤ w (h j k)) ∧
    ((∀ N : ℕ, 0 < N → 1 ≤ w N) → ∃ j, ∀ k, w (h' j k) ≤ 1 →
      1 ≤ (c * b * (Fintype.card ι + 2 * c + 1) ^ b + 1 : ℕ) * w (h j k))

def valuation_ring_approximation_computable_height_bounds_4 : Prop := ∀ (ι κ L : Type) [Fintype ι] [Finite κ] [Field L] [CharZero L] (c : ℕ) (y : ι → L)
  (h h' : Fin c → κ → L), (∀ O : ValuationSubring L, Over ℚ O → (∀ i, y i ∈ O) →
    ∃ j, ∀ k, h' j k ∈ O → 1 ≤ O.valuation (h j k)) → ∀ᶠ b in atTop, measurable_fibration_structure b y h h'

def pair_with_step_bound : Prop := ∀ (ι K : Type) [Fintype ι] [Field K] [CharZero K] (p m : ℕ) (y : ι → K) (τ : Fin p → K) (f : K),
  AlgebraicIndependent ℚ τ → (∀ O : ValuationSubring K, Over ℚ O →
    ∃ ρ, Frame ℚ O {z | (∀ i, y i ∈ O) → O.valuation z = 1} τ ρ ∧ ∀ i, f * one_2 τ i * ρ ^ m ∈ O) →
  ∃ (c : ℕ) (u : Fin c → Fin p → K) (ξ : Fin c → K) (D : Fin c → Fin p → Derivation ℚ K K),
    (∀ j, ξ j ≠ 0 ∧ witness_determinant (u j) (fun a i => D j a (u j i)) ≠ 0 ∧ (∀ a i, D j a (τ i) = if a = i then 1 else 0) ∧
      ∀ i, u j i ∈ IntermediateField.adjoin ℚ (Set.range τ)) ∧
    ∀ O : ValuationSubring K, Over ℚ O → ∃ j, ξ j ∈ O ∧
      (∀ i, f * one_2 τ i / (witness_determinant (u j) (fun a i => D j a (u j i)) * ξ j) ^ m ∈ O) ∧
        ((∀ i, y i ∈ O) → O.valuation (ξ j) < 1 ∨ ∀ i, O.valuation (u j i) = 1)

def height_bound_adjoin_top : Prop := ∀ (ι K : Type) [Fintype ι] [Field K] [CharZero K] (p m : ℕ) (y : ι → K) (τ : Fin p → K)
  (f : K), IntermediateField.adjoin ℚ (Set.range y) = ⊤ → AlgebraicIndependent ℚ τ → f ≠ 0 →
  (∀ O : ValuationSubring K, Over ℚ O →
    ∃ ρ, Frame ℚ O {z | (∀ i, y i ∈ O) → O.valuation z = 1} τ ρ ∧ ∀ i, f * one_2 τ i * ρ ^ m ∈ O) →
      ∀ᶠ b in atTop, ∀ E, herbrand_method_condition E b y τ

def homogeneous_poly_realization : Prop := ∀ (n d N : ℕ) (A : Type) [CommRing A], (∀ y : connected_decomposition_group_action n d N → A, (degree_bounded_polynomial y).IsHomogeneous d ∧
    (multivariate_ideal_membership y → nondegenerate_polynomial (degree_bounded_polynomial y)) ∧ ∀ (B : Type) [CommRing B] (φ : A →+* B), degree_bounded_polynomial (φ ∘ y) = map φ (degree_bounded_polynomial y) ∧
      (multivariate_ideal_membership y → multivariate_ideal_membership (φ ∘ y)) ∧ (Function.Injective φ → multivariate_ideal_membership (φ ∘ y) → multivariate_ideal_membership y)) ∧
  ∀ (F : MvPolynomial (Fin n) A) (G : Fin n → Fin n → MvPolynomial (Fin n) A), F.IsHomogeneous d →
    (∀ i j, (G i j).totalDegree ≤ N) → ∃ y : connected_decomposition_group_action n d N → A, degree_bounded_polynomial y = F ∧ derivative_coefficient_polynomial y = G

def distance_completeness : Prop := ∀ (n d N : ℕ) (y : connected_decomposition_group_action n d N → ℂ), 3 ≤ d → multivariate_ideal_membership y → ∀ᶠ b in atTop, ∀ E, polynomial_approximation_property_computable_height_bounds_4 E b (degree_bounded_polynomial y) y

def computable_fin_encoding : Prop := ∀ E : ℕ → ℕ, Primrec E → computable_function_closure_3 fun σ c => ∀ n ≤ σ, ∀ d ≤ σ, ∀ N ≤ σ, ∀ y : connected_decomposition_group_action n d N → ℂ,
  3 ≤ d → multivariate_ideal_membership y → ∃ b ≤ c, polynomial_approximation_property_computable_height_bounds_4 (E b) b (degree_bounded_polynomial y) y

def log_height_bounds_2 : Prop := ∀ (b : ℕ) (ι K : Type) [Fintype ι] [Field K] [NumberField K] (τ : ι → K) (u : K) (v : ι → K),
  sqrt_expression_vanishing b τ u v → Height.logHeight₁ u ≤ b * ∑ a, Height.logHeight₁ (τ a) + finrank ℚ K * (b * (Fintype.card ι + 4))

def primitive_recursive_height_discriminant : Prop := ∃ E : ℕ → ℕ, Primrec E ∧ computable_function_closure_3 fun σ c => ∀ (b p N : ℕ) (ι K : Type) [Fintype ι] [Field K]
  [NumberField K] (y : ι → K) (τ : Fin p → K), b ≤ σ → p ≤ b → 0 < N → herbrand_method_condition (E b) b y τ →
  (∀ O : ValuationSubring K, O.valuation (N : K) = 1 → ∀ i, y i ∈ O) →
    ∀ a, Height.logHeight₁ (τ a) ≤ (2 * finrank ℚ K) ^ c * (1 + Real.log N + Real.log |(discr K : ℝ)|)

def ideal_power_membership_bound_computable_height_bounds_4 : Prop := ∀ (n e : ℕ) (L : Type) [Field L] (P : Fin n → MvPolynomial (Fin n) L), 0 < e →
  (∀ j, (P j).IsHomogeneous e) → (∀ i, ∃ k : ℕ, X i ^ k ∈ Ideal.span (Set.range P)) →
    ∀ i, X i ^ (n * e + 1) ^ n ∈ Ideal.span (Set.range P)

def coefficient_bound_construction_computable_height_bounds_4_3 : Prop := computable_function_closure_3 fun σ c => ∀ n ≤ σ, ∀ d ≤ σ, 2 ≤ d → ∃ e : NullstellensatzCertificate n d, e.N ≤ c ∧ d ≤ e.N ∧
  (∀ l i j, (e.G l i j).IsHomogeneous (e.N - (d - 1))) ∧ ∀ (F : mv_poly_8_vars n) (H : ℝ), 1 ≤ H → (∀ α, ‖F.coeff α‖ ≤ H) →
    ∀ l, ‖val F (e.φ l)‖ ≤ c * H ^ c ∧ ∀ i j β, ‖val F ((e.G l i j).coeff β)‖ ≤ c * H ^ c

def integral_solution_existence_computable_height_bounds_4 : Prop := ∀ (n d N : ℕ) (e : NullstellensatzCertificate n d) (K : Type) [Field K] [CharZero K] (F : MvPolynomial (Fin n) K), 0 < d →
  0 < N → (∀ l i j, (e.G l i j).totalDegree ≤ e.N) → F.IsHomogeneous d → cone_system_local_condition N F → ∃ y : connected_decomposition_group_action n d e.N → K,
    degree_bounded_polynomial y = F ∧ multivariate_ideal_membership y ∧ ∀ O : ValuationSubring K, O.valuation ((N * d : ℕ) : K) = 1 → ∀ i, y i ∈ O

def build_step_result (c r : ℕ) (H : ℝ) : ℝ := (2 * H) ^ (2 * r) ^ c

def tower_bound_properties_computable_height_bounds_4 : Prop := ∀ (c c' r r' k : ℕ) (H H' : ℝ), 1 ≤ r → 1 ≤ H → H ≤ build_step_result c r H ∧ (k : ℝ) ≤ build_step_result k r H ∧
  (c ≤ c' → r ≤ r' → H ≤ H' → build_step_result c r H ≤ build_step_result c' r' H') ∧ build_step_result c r H * build_step_result c' r H ≤ build_step_result (c + c' + 1) r H ∧
  build_step_result c r H ^ k ≤ build_step_result (c + k) r H ∧ build_step_result c r H ^ r ≤ build_step_result (c + 1) r H ∧
  (r' ≤ k * r → build_step_result c r' (build_step_result c' r H) ≤ build_step_result (c * (k + 1) + c' + 1) r H ∧ (r'.factorial : ℝ) ≤ build_step_result (2 * k + 2) r H) ∧
  Real.exp ((2 * r) ^ c * (1 + Real.log H)) ≤ build_step_result (c + 1) r H ∧ r * Real.log (build_step_result c r H) ≤ (2 * r) ^ (c + 1) * (1 + Real.log H)

def primitive_recursive_height_transfer : Prop := computable_function_closure_3 fun σ c => ∀ b ≤ σ, ∀ p ≤ σ, ∀ (L : Type) [Field L] [NumberField L] (a : Fin p → L) (y : L)
  (H : ℝ), 1 ≤ H → (∀ i, size_bound_class H (a i)) → polynomial_data_structure b a y → size_bound_class (build_step_result c (finrank ℚ L) H) y

def base_change_height_bound : Prop := computable_function_closure_3 fun σ c => ∀ n ≤ σ, ∀ d ≤ σ, 3 ≤ d → ∀ (K : Type) [Field K] [NumberField K]
  (N : ℕ) (F : MvPolynomial (Fin n) K), 0 < N → F.IsHomogeneous d → cone_system_local_condition N F →
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra K L) (g : GL (Fin n) L), finrank ℚ L ≤ c * finrank ℚ K ∧
      ∀ α, size_bound_class (build_step_result c (finrank ℚ K) (N * |(discr K : ℝ)|)) ((subst g.val (map (algebraMap K L) F)).coeff α)

def scalar_multiplication_factorization : Prop := computable_function_closure_3 fun σ c => ∀ n ≤ σ, ∀ d ≤ σ, 2 ≤ d → ∀ (L : Type) [Field L] [NumberField L]
  (F : MvPolynomial (Fin n) L) (H : ℝ), 1 ≤ H → F.IsHomogeneous d → nondegenerate_polynomial F → (∀ α, size_bound_class H (F.coeff α)) →
    ∃ b D : ℕ, 0 < b ∧ 0 < D ∧ (D : ℝ) ≤ build_step_result c (finrank ℚ L) H ∧ ∀ (L' : Type) [Field L'] [Algebra L L'],
      chain_and_tails_property d D (build_step_result c (finrank ℚ L) H) (map (algebraMap L L') (C ((b : L) ^ d) * F))

def complex_substitution_coefficient_bound : Prop := computable_function_closure_3 fun σ c => ∀ n ≤ σ, ∀ d ≤ σ, ∀ (F : mv_poly_8_vars n) (H : ℝ), F.IsHomogeneous d → 1 ≤ H →
  (∀ g : GL (Fin n) ℂ, 3 ≤ d → level_k_approximation_exists d H F → level_k_approximation_exists d H (subst g.val F) → ∀ i j, ‖g.val i j‖ ≤ c * H ^ 2) ∧
    ∀ (g : Matrix (Fin n) (Fin n) ℂ) (B : ℝ), (∀ α, ‖F.coeff α‖ ≤ H) → 1 ≤ B → (∀ i j, ‖g i j‖ ≤ B) →
      ∀ α, ‖(subst g F).coeff α‖ ≤ c * H * B ^ d

def lattice_basis_coordinate_bound_computable_height_bounds_4 : Prop := ∀ (m : ℕ) (M V : Type) [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] (Q : M →+ V), finrank ℤ M = m → (∀ x, x ≠ 0 → 1 ≤ ‖Q x‖) →
    ∃ b : Basis (Fin m) ℤ M, ∀ x j, |(b.repr x j : ℝ)| ≤ (6 * m + 13) ^ m * ‖Q x‖

def galois_lattice_approximation_property : Prop := computable_function_closure_3 fun σ c => ∀ n ≤ σ, ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [IsGalois ℚ L] (g : GL (Fin n) L) (b N : ℕ) (B : ℝ), 0 < b → 0 < N →
  (∀ (s : L ≃ₐ[K] L) i j, IsIntegral ℤ ((b : L) * ((g⁻¹).val * g.val.map s) i j) ∧
    ∀ ι : L →+* ℂ, ‖ι (((g⁻¹).val * g.val.map s) i j)‖ ≤ B) →
  (∀ O : ValuationSubring L, O.valuation (N : L) = 1 → ∀ i j, g.val i j ∈ O ∧ (g⁻¹).val i j ∈ O) →
    ∃ γ : GL (Fin n) K, ∀ i j,
      bounded_growth_embeddings (build_step_result c (finrank ℚ K) 1 * finrank ℚ L ^ 4 * b * N * |(discr K : ℝ)| * B)
        (((g⁻¹).val * γ.val.map (algebraMap K L)) i j)

def height_one_spectrum_approximation_property : Prop := computable_function_closure_3 fun σ c => ∀ n ≤ σ, ∀ (K : Type) [Field K] [NumberField K],
  ∀ (S : Finset (HeightOneSpectrum (𝓞 K))) (g : HeightOneSpectrum (𝓞 K) → GL (Fin n) K), (∀ v ∉ S, g v = 1) →
    ∃ (γ : GL (Fin n) K) (b : ℕ), 0 < b ∧ (b : ℝ) ≤ build_step_result c (finrank ℚ K) |(discr K : ℝ)| ∧
      ∀ (v : HeightOneSpectrum (𝓞 K)) i j,
      v.valuation K (((g v)⁻¹ * γ).val i j) ≤ 1 ∧ v.valuation K ((b : K) * (γ⁻¹ * g v).val i j) ≤ 1

def homogeneous_polynomial_change_of_basis_property : Prop := computable_function_closure_3 fun σ c => ∀ n ≤ σ, ∀ d ≤ σ, 3 ≤ d → ∀ (K : Type) [Field K] [NumberField K],
  ∀ (N : ℕ) (F : MvPolynomial (Fin n) K), 0 < N → F.IsHomogeneous d → cone_system_local_condition N F →
    ∃ g : GL (Fin n) K, ∀ α, bounded_growth_embeddings (build_step_result c (finrank ℚ K) (N * |(discr K : ℝ)|)) ((subst g.val F).coeff α)

def bounded_height_finite_set_computable_height_bounds_4 : Prop := ∀ (K : Type) [Field K] [NumberField K] (B : ℝ), 1 ≤ B →
  ∃ T : Finset K, (T.card : ℝ) ≤ Real.exp (16 * finrank ℚ K ^ 2 * B) ∧ ∀ x : K, Height.logHeight₁ x ≤ B → x ∈ T

structure main_hypotheses_structure_computable_height_bounds_4 : Prop where
  C0 : closure_under_arithmetic
  C1 : bounded_coefficient_characterization
  galois_ring_of_integers : bounded_coefficient_characterization → field_extension_data
  ring_hom_commutes : transcendence_height_bounds
  small_height_null_vector : bounded_coefficient_characterization → absolute_value_bound_property_computable_height_bounds_4
  pigeonhole_height_bound_height_comparison_framework : bounded_coefficient_characterization → valuation_ring_approximation_computable_height_bounds_4
  existence_of_good_step : field_extension_data → valuation_ring_approximation_computable_height_bounds_4 → pair_with_step_bound → height_bound_adjoin_top
  monomial_decomposition : homogeneous_poly_realization
  mv_poly_subst_adjoin : subst_operational_identities → main_frame_existence_theorem → field_extension_data → transcendence_height_bounds → height_bound_adjoin_top → homogeneous_poly_realization → distance_completeness
  product_ideal_membership_ideal_membership_bounds : bounded_coefficient_characterization → log_height_bounds_2
  norm_quotient_bound : tower_bound_properties_computable_height_bounds_4
  D1 : ideal_power_membership_bound_computable_height_bounds_4
  D2 : closure_under_arithmetic → ideal_power_membership_bound_computable_height_bounds_4 → coefficient_bound_construction_computable_height_bounds_4_3
  ring_hom_valuation_descend : subst_operational_identities → integral_model_coefficient_characterization → homogeneous_poly_realization → integral_solution_existence_computable_height_bounds_4
  ultraproduct_germs_and_hyperfilter : closure_under_arithmetic → tower_bound_properties_computable_height_bounds_4 → bounded_coefficient_characterization → primitive_recursive_height_transfer
  symmetric_maps_and_von_mangoldt_structure : closure_under_arithmetic → tower_bound_properties_computable_height_bounds_4 → subst_operational_identities → height_bound_properties_derivation_frame_existence → transcendence_height_bounds → homogeneous_poly_realization → computable_fin_encoding → primitive_recursive_height_discriminant → coefficient_bound_construction_computable_height_bounds_4_3 → integral_solution_existence_computable_height_bounds_4 → primitive_recursive_height_transfer → base_change_height_bound
  unified_hypotheses_bundle : closure_under_arithmetic → tower_bound_properties_computable_height_bounds_4 → coefficient_bound_construction_computable_height_bounds_4_3 → subst_operational_identities → valuation_theoretic_facts → scalar_multiplication_factorization
  transcendence_basis_valuation_finiteness : closure_under_arithmetic → subst_operational_identities → complex_substitution_coefficient_bound
  transcendence_degree_extension_finiteness : lattice_basis_coordinate_bound_computable_height_bounds_4
  numerical_bounds : closure_under_arithmetic → tower_bound_properties_computable_height_bounds_4 → valuation_theoretic_facts → lattice_basis_coordinate_bound_computable_height_bounds_4 → kaehler_trace_equivalence_heights_valuations_kahler → trace_bounded_implies_norm_bounded_derivation_frame_existence_3 → galois_lattice_approximation_property
  h_height_spectrum_2 : closure_under_arithmetic → tower_bound_properties_computable_height_bounds_4 → height_one_spectrum_approximation_property
  polynomial_coefficient_bound : closure_under_arithmetic → tower_bound_properties_computable_height_bounds_4 → subst_operational_identities → valuation_theoretic_facts → height_bound_properties_derivation_frame_existence → scalar_multiplication_factorization → valuation_substitution_properties → complex_substitution_coefficient_bound → galois_lattice_approximation_property → base_change_height_bound → homogeneous_polynomial_change_of_basis_property
  height_bound_7 : closure_under_arithmetic → tower_bound_properties_computable_height_bounds_4 → subst_operational_identities → valuation_theoretic_facts → height_bound_properties_derivation_frame_existence → homogeneous_polynomial_change_of_basis_property → height_bound_conjecture_derivation_frame_existence
  h_factorial_disc : closure_under_arithmetic → tower_bound_properties_computable_height_bounds_4 → subst_operational_identities → valuation_theoretic_facts → scalar_multiplication_factorization → valuation_substitution_properties → complex_substitution_coefficient_bound → lattice_basis_coordinate_bound_computable_height_bounds_4 → homogeneous_polynomial_change_of_basis_property → integral_coefficient_bound_conjecture
  computable_height_bound_2 : closure_under_arithmetic → tower_bound_properties_computable_height_bounds_4 → nullstellensatz_certificates_exist → subst_operational_identities → integral_model_coefficient_characterization → valuation_theoretic_facts → height_bound_properties_derivation_frame_existence → height_one_spectrum_approximation_property → homogeneous_polynomial_change_of_basis_property → computable_scaled_height_bound_exists
  bounded_height_finite_cover : height_bound_properties_derivation_frame_existence → bounded_height_finite_set_computable_height_bounds_4
  poly_degree_enumeration_bound : closure_under_arithmetic → bounded_height_finite_set_computable_height_bounds_4 → computable_scaled_height_bound_exists → noetherian_fiberwise_analysis

end derivation_frame_existence.algebraic_independence_bounding
