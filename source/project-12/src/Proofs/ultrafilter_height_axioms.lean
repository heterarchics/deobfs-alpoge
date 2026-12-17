module
public import Proofs.adelic_transcendence_setup
public import Proofs.dual_derivations_transcendence

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.adelic_transcendence_setup.finite_places_bijection
open NumberField Module diophantine_approximation_height_bounds Filter MvPolynomial

def good_curve_structure : Prop := (∀ (F : Type) [Field F] [NumberField F], ht (0 : F) = 0 ∧ ht (1 : F) = 0 ∧ ∀ x y : F,
    0 ≤ ht x ∧ ht (x + y) ≤ ht x + ht y + 1 ∧ ht (x * y) ≤ ht x + ht y ∧ ht (-x) = ht x ∧ ht x⁻¹ = ht x) ∧
  ∀ q : ℚ, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F], ht (q : F) ≤ C

def ultrafilter_limit_field_axioms : Prop := ∀ (U : Ultrafilter ℕ) (J : ℕ → ℝ) (F : ℕ → Type) [∀ i, Field (F i)] [∀ i, NumberField (F i)]
  (𝔸 : ultrafilter_limit_field_structure U J F), (∀ q : ℚ, ∀ᶠ i in U, 𝔸.val i q = q) ∧ (∀ x, ∀ᶠ i in U, 𝔸.val i (-x) = -𝔸.val i x) ∧
    (∀ x, ∀ᶠ i in U, 𝔸.val i x⁻¹ = (𝔸.val i x)⁻¹) ∧ (∀ x, x ≠ 0 → ∀ᶠ i in U, 𝔸.val i x ≠ 0) ∧
    (∀ x y, (∀ᶠ i in U, 𝔸.val i x = 𝔸.val i y) → x = y) ∧
    (∀ (τ : Type) (t : Finset τ) (v : τ → 𝔸.L), ∀ᶠ i in U,
      𝔸.val i (∑ k ∈ t, v k) = ∑ k ∈ t, 𝔸.val i (v k) ∧ 𝔸.val i (∏ k ∈ t, v k) = ∏ k ∈ t, 𝔸.val i (v k)) ∧
    (∀ (τ : Type) (v : τ → 𝔸.L) (f : MvPolynomial τ ℤ), ∀ᶠ i in U,
      𝔸.val i (aeval v f) = aeval (fun k => 𝔸.val i (v k)) f) ∧
    ∀ (τ : Type) [Fintype τ] [DecidableEq τ] (M : Matrix τ τ 𝔸.L), ∀ᶠ i in U,
      𝔸.val i M.det = (M.map (𝔸.val i)).det

def ultrafilter_limit_intermediate_field : Prop := ∀ (U : Ultrafilter ℕ) (J : ℕ → ℝ) (F : ℕ → Type) [∀ i, Field (F i)] [∀ i, NumberField (F i)]
  (𝔸 : ultrafilter_limit_field_structure U J F), Tendsto J U atTop → ∃ κ : IntermediateField ℚ 𝔸.L, ∀ x, x ∈ κ ↔ 𝔸.height_bound_algebraic_independence x

def ultrafilter_approximation_by_number_fields : Prop := ∀ (U : Ultrafilter ℕ) (J : ℕ → ℝ) (F : ℕ → Type) [∀ i, Field (F i)] [∀ i, NumberField (F i)]
  (𝔸 : ultrafilter_limit_field_structure U J F) (K : Type) [Field K] (ι : K →+* 𝔸.L) (G : Finset K),
    ∀ᶠ i in U, ∃ z : valuation_data_diophantine_approximation_framework_2 K (F i), ∀ g ∈ G, g ∈ z.A ∧ z.val g = 𝔸.val i (ι g)

def ultrafilter_height_bound : Prop := ∀ (U : Ultrafilter ℕ) (J : ℕ → ℝ) (F : ℕ → Type) [∀ i, Field (F i)]
  [∀ i, NumberField (F i)] (𝔸 : ultrafilter_limit_field_structure U J F) (K : Type) [Field K] [CharZero K] (ι : K →+* 𝔸.L)
  (κ : IntermediateField ℚ K) (s : ℕ) (T : Fin s → K), Tendsto J U atTop → (∀ y, 𝔸.height_bound_algebraic_independence y → ∃ x ∈ κ, ι x = y) →
    AlgebraicIndependent κ T → ∀ e : ℕ, ∃ c > (0 : ℝ), ∀ᶠ i in U, ∀ H : MvPolynomial (Fin s) (F i),
      H.totalDegree ≤ e → (∀ α, ht (H.coeff α) ≤ c * J i) → eval (fun k => 𝔸.val i (ι (T k))) H = 0 → H = 0

def finitely_generated_transcendence_extension_ultrafilter_height_main_assembly_2 : Prop := ∀ (L : Type) [Field L] [CharZero L] (κ : IntermediateField ℚ L) (y : Finset L),
  ∃ (K : Type) (_ : Field K) (_ : CharZero K) (ι : K →+* L) (κ' : IntermediateField ℚ K) (s : ℕ) (T : Fin s → K),
    (∀ x, x ∈ κ' ↔ ι x ∈ κ) ∧ (⊤ : IntermediateField κ' K).FG ∧ IsTranscendenceBasis κ' T ∧
      ι.fieldRange = Subfield.closure ((κ : Set L) ∪ y)

def derivation_span_by_transcendence_basis : Prop := ∀ (K : Type) [Field K] [CharZero K] (κ : IntermediateField ℚ K) (s : ℕ) (T : Fin s → K)
  (D : Fin s → Derivation ℚ K K), IsTranscendenceBasis κ T → derivation_logarithmic_matrix.dual_derivations_to_transcendence_basis κ D T →
    ∀ E : Derivation ℚ K K, (∀ x ∈ κ, E x = 0) → E = ∑ j, E (T j) • D j

def descent_to_finitely_generated : Prop := ∀ (K : Type) [Field K] [CharZero K] (κ : IntermediateField ℚ K) (s : ℕ) (T : Fin s → K)
  (τ : Type) [Finite τ] (y : τ → K), IsTranscendenceBasis κ T →
    ∃ (K₀ : Type) (_ : Field K₀) (_ : CharZero K₀) (j : K₀ →+* K) (infinite_place_coefficient_data : IntermediateField ℚ K₀) (T₀ : Fin s → K₀)
      (y₀ : τ → K₀), infinite_place_coefficient_data.FG ∧ (⊤ : IntermediateField infinite_place_coefficient_data K₀).FG ∧ IsTranscendenceBasis infinite_place_coefficient_data T₀ ∧ j ∘ T₀ = T ∧ j ∘ y₀ = y ∧
        ∀ x ∈ infinite_place_coefficient_data, j x ∈ κ

def derivation_compatibility_under_embedding_ultrafilter_height_main_assembly : Prop := ∀ (K₀ K : Type) [Field K₀] [CharZero K₀] [Field K] [CharZero K] (j : K₀ →+* K)
  (infinite_place_coefficient_data : IntermediateField ℚ K₀) (κ : IntermediateField ℚ K) (s : ℕ) (T₀ : Fin s → K₀) (D₀ : Fin s → Derivation ℚ K₀ K₀)
  (D : Fin s → Derivation ℚ K K), IsTranscendenceBasis infinite_place_coefficient_data T₀ → (∀ x ∈ infinite_place_coefficient_data, j x ∈ κ) → derivation_logarithmic_matrix.dual_derivations_to_transcendence_basis infinite_place_coefficient_data D₀ T₀ →
    derivation_logarithmic_matrix.dual_derivations_to_transcendence_basis κ D (j ∘ T₀) → ∀ a x, j (D₀ a x) = D a (j x)

def finite_places_bijection_primes : Prop := ∃ e : FinitePlace ℚ ≃ Nat.Primes, ∀ w : FinitePlace ℚ,
  Ideal.absNorm w.maximalIdeal.asIdeal = (e w : ℕ) ∧ ∀ x : ℚ, w x = weighted_norm_adelic_transcendence_setup (some (e w)) x

open Classical in
def log_sum_decomposition_ultrafilter_height_main_assembly : Prop := ∀ (B τ : Type) [Finite B] [Finite τ] (j : B → ℚ) (u : B → τ → ℚ), (∀ β k, u β k ≠ 0) →
  ∀ b : Option Nat.Primes → B, ∃ a b', height_sum_diophantine_approximation_framework_2_2 j u a b' = ∑ᶠ w, (Real.log (weighted_norm_adelic_transcendence_setup w (j (b w))) -
    w.elim 0 fun q => if ∃ k, weighted_norm_adelic_transcendence_setup w (u (b w) k) ≠ 1 then Real.log (q : ℕ) else 0)

def height_implies_Roth : Prop := good_curve_structure → adelic_ring_exists
def height_value_implies_main : Prop := good_curve_structure → ultrafilter_limit_field_axioms → ultrafilter_limit_intermediate_field
def value_distribution_implies_points : Prop := ultrafilter_limit_field_axioms → ultrafilter_approximation_by_number_fields
def value_distribution_implies_height_bound_ultrafilter_height_main_assembly_2 : Prop := ultrafilter_limit_field_axioms → ultrafilter_height_bound
def derivation_extension_implies_span_and_compatibility : Prop := derivation_logarithmic_matrix.derivation_uniqueness_from_basis_derivation_logarithmic_matrix_3 → derivation_span_by_transcendence_basis ∧ derivation_compatibility_under_embedding_ultrafilter_height_main_assembly
def dual_generated_span_implies_main : Prop := dual_derivations_exist_diophantine_approximation_framework_2 → ultrafilter_limit_intermediate_field → finitely_generated_transcendence_extension_ultrafilter_height_main_assembly_2 → derivation_span_by_transcendence_basis → field_generation_and_discriminant_condition
def places_bijection_implies_log_decomposition : Prop := finite_places_bijection_primes → log_sum_decomposition_ultrafilter_height_main_assembly
def gate_assembly : Prop :=
  ultrafilter_limit_field_axioms → ultrafilter_approximation_by_number_fields → ultrafilter_height_bound → descent_to_finitely_generated → derivation_compatibility_under_embedding_ultrafilter_height_main_assembly → log_sum_decomposition_ultrafilter_height_main_assembly → log_sum_bound_from_preliminaries

theorem main_assembly_theorem_ultrafilter_height_main_assembly (dual : dual_derivations_exist_diophantine_approximation_framework_2) (ext : derivation_logarithmic_matrix.derivation_uniqueness_from_basis_derivation_logarithmic_matrix_3) (height : good_curve_structure) (value : ultrafilter_limit_field_axioms)
    (generated : finitely_generated_transcendence_extension_ultrafilter_height_main_assembly_2) (constants : descent_to_finitely_generated) (prime_count_in_range : finite_places_bijection_primes) (ambient_affine_space : height_implies_Roth)
    (from_good : height_value_implies_main) (points : value_distribution_implies_points) (relation : value_distribution_implies_height_bound_ultrafilter_height_main_assembly_2) (aux_monotonicity : derivation_extension_implies_span_and_compatibility)
    (lintegral_tsum_ite_eq_change_of_vars : dual_generated_span_implies_main) (sum : places_bijection_implies_log_decomposition) (gate : gate_assembly) :
    adelic_ring_exists ∧ field_generation_and_discriminant_condition ∧ log_sum_bound_from_preliminaries :=
  ⟨ambient_affine_space height, lintegral_tsum_ite_eq_change_of_vars dual (from_good height value) generated (aux_monotonicity ext).1,
    gate value (points value) (relation value) constants (aux_monotonicity ext).2 (sum prime_count_in_range)⟩

end bounded_height_framework.V.adelic_transcendence_setup.finite_places_bijection
