module
public import Proofs.derivation_approximation_main
public import Proofs.derivation_valuation_extension
public import Proofs.height_bound_algebraic_independence

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.adelic_transcendence_setup.weighted_family
open NumberField Module diophantine_approximation_height_bounds Filter Matrix Height

def ultrafilter_algebraic_int_extension : Prop := ∀ (U : Ultrafilter ℕ) (J : ℕ → ℝ) (F : ℕ → Type) [∀ i, Field (F i)]
  [∀ i, NumberField (F i)] (d : ℕ) (h_limit_field : ultrafilter_limit_field_structure U J fun _ => ℚ) (𝔸 : ultrafilter_limit_field_structure U J F), Tendsto J U atTop →
    (∀ i, finrank ℚ (F i) = d) → ∃ j : h_limit_field.L →+* 𝔸.L, (∀ y, ∀ᶠ i in U, 𝔸.val i (j y) = (h_limit_field.val i y : ℚ)) ∧
      ∀ x : 𝔸.L, ∃ g : Polynomial h_limit_field.L, g.Monic ∧ g.eval₂ j x = 0

structure bounded_discriminant_data (P : Pair) (𝒰 : height_bound_algebraic_independence.pair_nonvanishing_indexed_family P) (d : ℕ) (ε : ℝ) : Type 1 where
  U : Ultrafilter ℕ
  J : ℕ → ℝ
  tendsto : Tendsto J U atTop
  F : ℕ → Type
  [field : ∀ i, Field (F i)]
  [numberField : ∀ i, NumberField (F i)]
  degree : ∀ i, finrank ℚ (F i) = d
  𝔸 : ultrafilter_limit_field_structure U J F
  ι : P.K →+* 𝔸.L
  cubic_growth_dominance : ∀ᶠ i in U, ∃ a b, ε * J i + Real.log |(discr (F i) : ℝ)| <
    height_sum_diophantine_approximation_framework_2_2 (fun β => 𝔸.val i (ι (P.determinant_ratio (𝒰.u β)))) (fun β k => 𝔸.val i (ι (𝒰.u β k))) a b

attribute [instance] bounded_discriminant_data.field bounded_discriminant_data.numberField

def no_bounded_discriminant_data : Prop := ∀ (P : Pair) (𝒰 : height_bound_algebraic_independence.pair_nonvanishing_indexed_family P) (d : ℕ), ∀ ε > (0 : ℝ), IsEmpty (bounded_discriminant_data P 𝒰 d ε)

structure tower_data_probabilistic_independence_bounds (K K₁ : Type) [Field K] [CharZero K] [Field K₁] [CharZero K₁] [Algebra K K₁] (s : ℕ) where
  κ : IntermediateField ℚ K
  T : Fin s → K
  basis : IsTranscendenceBasis κ T
  instance_construction_discriminant_height_main : Algebra.IsAlgebraic K K₁
  D : Fin s → Derivation ℚ K₁ K₁
  vertical : ∀ a, ∀ x ∈ κ, D a (algebraMap K K₁ x) = 0
  dual : ∀ a b, D a (algebraMap K K₁ (T b)) = if a = b then 1 else 0

def constrained_linear_decomposition {F Φ τ : Type} [Field F] [Fintype Φ] (ℓ : τ → F) (m : Φ → τ → F) (Q : Φ → F → Prop) : Prop :=
  ∃ γ : Φ → F, (∀ a, ℓ a = ∑ φ, γ φ * m φ a) ∧ ∀ φ, Q φ (γ φ)

def place_bounded_decomposition {F Φ τ : Type} [Field F] [NumberField F] [Fintype Φ] (N : ℕ) (x : F) (ℓ : τ → F) (f : Φ → F)
    (m : Φ → τ → F) : Prop :=
  (∀ v : InfinitePlace F, constrained_linear_decomposition ℓ m fun _ γ => v γ ≤ N) ∧ ∀ w : FinitePlace F,
    constrained_linear_decomposition ℓ m fun φ γ => w (N * γ) ≤ 1 ∧ (w (N : F) = 1 → w x = 1 → w (f φ) = 1 ∨ w γ < 1)

def place_bounded_decomposition_existence : Prop := ∀ (K K₁ : Type) [Field K] [CharZero K] [Field K₁] [CharZero K₁] [Algebra K K₁] (s : ℕ)
  (𝒯 : tower_data_probabilistic_independence_bounds K K₁ s) (u : Finset K₁), ∃ (Φ : Finset K) (G : Finset K₁) (N : ℕ), 0 < N ∧ (∀ f ∈ Φ, f ≠ 0) ∧
    ∀ (F : Type) [Field F] [NumberField F] (z : valuation_data_diophantine_approximation_framework_2 K₁ F), (∀ g ∈ G, g ∈ z.A) → ∀ x ∈ u,
      place_bounded_decomposition N (z.val x) (fun a => z.val (𝒯.D a x / x)) (fun f : Φ => z.val (algebraMap K K₁ f))
        fun (f : Φ) a => z.val (𝒯.D a (algebraMap K K₁ f) / algebraMap K K₁ f)

def integral_dependence_transfer : Prop := ∀ (P : Pair) (𝒰 : height_bound_algebraic_independence.pair_nonvanishing_indexed_family P) (K K₁ : Type) [Field K] [CharZero K] [Field K₁]
  [CharZero K₁] [Algebra K K₁] (s : ℕ) (𝒯 : tower_data_probabilistic_independence_bounds K K₁ s) (ι : P.K →+* K₁),
    ∃ (n : ℕ) (B : Type) (_ : Fintype B) (t : Fin n → K₁) (u : B → Fin n → K₁) (A : B → Matrix (Fin n) (Fin n) K₁)
      (S : Finset K) (G : Finset K₁) (N : ℕ), LinearIndependent K₁ (fun k a => 𝒯.D a (t k)) ∧
      (∀ β, (A β).det ≠ 0 ∧ ∀ k, u β k ≠ 0 ∧ ∀ a, 𝒯.D a (u β k) / u β k = ∑ l, 𝒯.D a (t l) * A β l k) ∧
      (∀ c ∈ S, c ∈ 𝒯.κ) ∧ ∀ (F : Type) [Field F] [NumberField F] (z : valuation_data_diophantine_approximation_framework_2 K₁ F), (∀ g ∈ G, g ∈ z.A) → ∀ a b,
        ∃ a' b', height_sum_diophantine_approximation_framework_2_2 (fun β => z.val (ι (P.determinant_ratio (𝒰.u β)))) (fun β k => z.val (ι (𝒰.u β k))) a b ≤
          height_sum_diophantine_approximation_framework_2_2 (fun β => z.val (A β).det) (fun β k => z.val (u β k)) a' b' +
            finrank ℚ F * (N + ∑ c ∈ S, ht (z.val (algebraMap K K₁ c)))

def controlled_padic_approximation {Φ τ : Type} (E : Finset Nat.Primes) (Λ : ℝ) (f : Φ → ℚ) (m : Φ → τ → ℚ) : Prop :=
  (∀ φ a, |(m φ a : ℝ)| ≤ Real.exp Λ) ∧ ∀ q : Nat.Primes, ∃ ρ : τ → ℚ, (q ∈ E → ρ = 0) ∧
    (∀ a, padicNorm q (ρ a) ≤ (q : ℕ)) ∧ ∀ φ a, padicNorm q (m φ a - padicValRat q (f φ) * ρ a) ≤ 1

def padic_matrix_existence : Prop := ∀ (𝒮 : setup_data) (X : structure_submodule_embedding_data 𝒮) (Φ : Finset X.K) (E : ℕ → Finset Nat.Primes) (η : ℝ),
  (∀ f ∈ Φ, f ≠ 0) → 0 < η → (∀ᶠ i in 𝒮.U, ∑ q ∈ E i, Real.log (q : ℕ) ≤ η * 𝒮.J i) →
    ∃ e : Matrix (Fin X.s) (Fin X.s) 𝒮.𝔸.L, e.det ≠ 0 ∧ ∀ᶠ i in 𝒮.U, controlled_padic_approximation (E i) (2 * η * 𝒮.J i)
      (fun f : Φ => 𝒮.𝔸.val i (X.ι f)) fun (f : Φ) a => 𝒮.𝔸.val i ((e *ᵥ X.log_derivatives X.D f) a)

def finite_place_evaluation : Prop := ∀ (F : Type) [Field F] [NumberField F],
  ∃ (q : FinitePlace F → Nat.Primes) (n : FinitePlace F → ℕ),
    (∀ w, 0 < n w ∧ (∀ x : ℚ, w (x : F) = ((padicNorm (q w) x : ℚ) : ℝ) ^ n w) ∧
      Ideal.absNorm w.maximalIdeal.asIdeal ≤ (q w : ℕ) ^ n w ∧
      ∀ x : F, w x < 1 → w x ≤ (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹) ∧
    ∀ S : Finset (FinitePlace F), ∑ w ∈ S, (n w * Real.log (q w : ℕ) -
      Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) ≤ Real.log |(discr F : ℝ)|

def nonarchimedean_bounds : Prop := ∀ (F : Type) [Field F] (w : AbsoluteValue F ℝ) (n : ℕ) (A : Matrix (Fin n) (Fin n) F)
  (ρ g : Fin n → F) (R : ℝ), IsNonarchimedean w → 1 ≤ R → (∀ a k, w (A a k) ≤ 1) → (∀ a k, w (ρ a * g k) ≤ R) →
    w (A + vecMulVec ρ g).det ≤ R

def height_bound_for_number_field_solutions : Prop := ∀ n N M : ℕ, 0 < N → ∃ C : ℝ, ∀ (F B Φ : Type) [Field F] [NumberField F] [Fintype B] [Fintype Φ]
  (j : B → F) (u : B → Fin n → F) (ℓ : B → Matrix (Fin n) (Fin n) F) (c : F) (f : Φ → ℚ) (m : Φ → Fin n → ℚ)
  (E : Finset Nat.Primes) (Λ : ℝ), Fintype.card Φ ≤ M → c ≠ 0 →
    (∀ β, j β ≠ 0 ∧ (∀ k, u β k ≠ 0) ∧ c * j β = (ℓ β).det) → (∀ φ, f φ ≠ 0) →
    (∀ q : Nat.Primes, (q : ℕ) ∣ N → q ∈ E) → controlled_padic_approximation E Λ f m →
    (∀ β k, place_bounded_decomposition N (u β k) (fun a => ℓ β a k) (fun φ => (f φ : F)) fun φ a => (m φ a : F)) →
    ∀ a b, height_sum_diophantine_approximation_framework_2_2 j u a b ≤ Real.log |(discr F : ℝ)| + finrank ℚ F * (n * Λ + C)

def growth_function_integral_condition : Prop := ∀ (𝒮 : setup_data) (L : Type) [Field L] [CharZero L] (j : 𝒮.𝔸.L →+* L) (K₀ : Type) [Field K₀]
  [CharZero K₀] (ι : K₀ →+* L), (⊤ : IntermediateField ℚ K₀).FG →
    (∀ x : L, ∃ g : Polynomial 𝒮.𝔸.L, g.Monic ∧ g.eval₂ j x = 0) →
    ∃ (X : structure_submodule_embedding_data 𝒮) (K₁ : Type) (_ : Field K₁) (_ : CharZero K₁) (_ : Algebra X.K K₁) (𝒯 : tower_data_probabilistic_independence_bounds X.K K₁ X.s)
      (ι₀ : K₀ →+* K₁) (ι₁ : K₁ →+* L), 𝒯.κ = X.κ ∧ ι₁.comp ι₀ = ι ∧ ι₁.comp (algebraMap X.K K₁) = j.comp X.ι ∧
      ∀ a f, 𝒯.D a (algebraMap X.K K₁ f) = algebraMap X.K K₁ (X.D a f)

def implication_to_main_result_1 : Prop := finite_places_bijection.good_curve_structure → finite_places_bijection.ultrafilter_limit_field_axioms → ultrafilter_algebraic_int_extension
def valuation_and_tau_fundamental : Prop := main_implication_framework.derivation_ratio_size_bound → place_bounded_decomposition_existence
def derivation_valuation_restriction_tools_dup : Prop := dual_derivations_exist_diophantine_approximation_framework_2 → derivation_logarithmic_matrix.derivation_uniqueness_from_basis_derivation_logarithmic_matrix_3 → finite_places_bijection.descent_to_finitely_generated → gamma_sequence_quadratic_weight →
  height_bound_algebraic_independence.height_comparison_inequality_height_bound_algebraic_independence → integral_dependence_transfer
def implication_chain_to_ultrafilter_discriminant_implication_chain_3 : Prop :=
  finite_places_bijection.ultrafilter_limit_field_axioms → derivation_logarithmic_matrix.derivation_uniqueness_from_basis_derivation_logarithmic_matrix_3 → modular_forms_eisenstein_galois.derivation_separation_extension → measure_exceeds_eta_plus_epsilon → padic_matrix_existence
def place_determinant_log_bounds : Prop := finite_place_evaluation → nonarchimedean_bounds → height_bound_for_number_field_solutions
def monic_factor_lift_util : Prop := dual_derivations_exist_diophantine_approximation_framework_2 → derivation_logarithmic_matrix.derivation_uniqueness_from_basis_derivation_logarithmic_matrix_3 → field_generation_and_discriminant_condition → growth_function_integral_condition
def basis_change_and_kernel_tools : Prop := adelic_ring_exists → finite_places_bijection.ultrafilter_limit_field_axioms → finite_places_bijection.ultrafilter_approximation_by_number_fields → ultrafilter_algebraic_int_extension → growth_function_integral_condition →
  integral_dependence_transfer → place_bounded_decomposition_existence → padic_matrix_existence → height_bound_for_number_field_solutions → no_bounded_discriminant_data
def implication_to_frame_existence : Prop := adelic_ring_exists → finite_places_bijection.ultrafilter_limit_field_axioms → height_bound_algebraic_independence.adjoin_height_bound → height_bound_algebraic_independence.logheight_one_bound →
  height_bound_algebraic_independence.weighted_height_sum_bound_height_bound_algebraic_independence_2 → no_bounded_discriminant_data → ∀ d, height_upper_bound_property_diophantine_approximation_framework_2 {d} fun C L => L + C

theorem main_theorem_ultrafilter_discriminant_implication_chain (dual : dual_derivations_exist_diophantine_approximation_framework_2) (ext : derivation_logarithmic_matrix.derivation_uniqueness_from_basis_derivation_logarithmic_matrix_3) (contraction : gamma_sequence_quadratic_weight)
    (sigma_type_weight_level_sets : single_degree_to_roth) (ambient_affine_space : adelic_ring_exists) (lintegral_tsum_ite_eq_change_of_vars : field_generation_and_discriminant_condition) (free : measure_exceeds_eta_plus_epsilon)
    (filtration_shift_parameters : finite_places_bijection.good_curve_structure) (values : finite_places_bijection.ultrafilter_limit_field_axioms) (points : finite_places_bijection.ultrafilter_approximation_by_number_fields)
    (constants : finite_places_bijection.descent_to_finitely_generated) (adjoin : modular_forms_eisenstein_galois.derivation_separation_extension) (bound : main_implication_framework.derivation_ratio_size_bound)
    (compare : height_bound_algebraic_independence.height_comparison_inequality_height_bound_algebraic_independence) (bounded_degree_polynomial_representation_height_integrality_etal : height_bound_algebraic_independence.adjoin_height_bound) (coordinate : height_bound_algebraic_independence.logheight_one_bound)
    (le : height_bound_algebraic_independence.weighted_height_sum_bound_height_bound_algebraic_independence_2) (option_eval_helper : finite_place_evaluation) (rankOne : nonarchimedean_bounds) (instance_construction_discriminant_height_main : implication_to_main_result_1)
    (expansion : valuation_and_tau_fundamental) (valuation_tools : derivation_valuation_restriction_tools_dup) (pole : implication_chain_to_ultrafilter_discriminant_implication_chain_3) (sum : place_determinant_log_bounds)
    (sub_fin_succ : monic_factor_lift_util) (contradiction : basis_change_and_kernel_tools) (frames : implication_to_frame_existence) : affine_slope_growth_bound_diophantine_approximation_height_bounds :=
  sigma_type_weight_level_sets (frames ambient_affine_space values bounded_degree_polynomial_representation_height_integrality_etal coordinate le
    (contradiction ambient_affine_space values points (instance_construction_discriminant_height_main filtration_shift_parameters values) (sub_fin_succ dual ext lintegral_tsum_ite_eq_change_of_vars)
      (valuation_tools dual ext constants contraction compare) (expansion bound) (pole values ext adjoin free)
      (sum option_eval_helper rankOne)))

end bounded_height_framework.V.adelic_transcendence_setup.weighted_family
