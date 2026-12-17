import Proofs.gauss_norm_height_bounds

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.Val

open Module reduced_basis_valuation IntermediateField Polynomial
open scoped NNReal Classical

abbrev weight_function_sieve_bilinear_intersection_axioms {k : Type} [Field k] (β : Valuation k ℝ≥0) : k → ℝ := fun a => β a

variable {k K : Type} [Field k] [Field K] [Algebra k K]

def local_data_structure_discriminant_height_main (β : Valuation k ℝ≥0) (x : K) (c : k) (ρ : ℝ) (w : Valuation K ℝ≥0) : Prop :=
  ∀ p, (w (aeval x p) : ℝ) = val_ev_dominated_by_const (weight_function_sieve_bilinear_intersection_axioms β) p c ρ

def trace_via_adjoin_simple (X : Frame k K) (φ : K) : Prop := aeval (AdjoinSimple.gen k X.x) (sqrt_eight_lambda_eta X φ) = Algebra.trace k⟮X.x⟯ K φ

def int_to_zmod_reduction (X : Frame k K) (c : k) (η : K) : k := ∑ᶠ (y : valuation_subring_data_reduced_basis_valuation k K) (_ : y.upper_tail_sup 1 (X.x - algebraMap k K c)), X.residue_map_abbrev y η

def fraction_ring_representation {s : ℕ} (b r : Fin s → k) : k[X] := ∑ i, C (r i) * ∏ j ∈ Finset.univ.erase i, (Polynomial.X - C (b j))

structure gauss_norm_structure (β : Valuation k ℝ≥0) (c : k) (ρ : ℝ) : Prop where
  coeff : ∀ p j, β ((taylor c p).coeff j) * ρ ^ j ≤ val_ev_dominated_by_const (weight_function_sieve_bilinear_intersection_axioms β) p c ρ
  is_match_at : ∀ p, ∃ j, val_ev_dominated_by_const (weight_function_sieve_bilinear_intersection_axioms β) p c ρ = β ((taylor c p).coeff j) * ρ ^ j
  zero : ∀ p, val_ev_dominated_by_const (weight_function_sieve_bilinear_intersection_axioms β) p c ρ = 0 ↔ p = 0
  add : ∀ p q, val_ev_dominated_by_const (weight_function_sieve_bilinear_intersection_axioms β) (p + q) c ρ ≤ max (val_ev_dominated_by_const (weight_function_sieve_bilinear_intersection_axioms β) p c ρ) (val_ev_dominated_by_const (weight_function_sieve_bilinear_intersection_axioms β) q c ρ)
  mul : ∀ p q, val_ev_dominated_by_const (weight_function_sieve_bilinear_intersection_axioms β) (p * q) c ρ = val_ev_dominated_by_const (weight_function_sieve_bilinear_intersection_axioms β) p c ρ * val_ev_dominated_by_const (weight_function_sieve_bilinear_intersection_axioms β) q c ρ
  const : ∀ a, val_ev_dominated_by_const (weight_function_sieve_bilinear_intersection_axioms β) (C a) c ρ = β a
  lin : ∀ a, val_ev_dominated_by_const (weight_function_sieve_bilinear_intersection_axioms β) (Polynomial.X - C a) c ρ = max ρ (β (c - a))
  shift_deriv : ∀ p, val_ev_dominated_by_const (weight_function_sieve_bilinear_intersection_axioms β) (derivative p) c ρ * ρ ≤ val_ev_dominated_by_const (weight_function_sieve_bilinear_intersection_axioms β) p c ρ

def property_transfer_to_separable (p : ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (_ : Frame k K) (s : ℕ), (Fin s → k) → Prop) :
    Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] [alg_closed_char_zero_with_transcendental_ext k K] (X : Frame k K) (s : ℕ) (b : Fin s → k),
  tower_solution X b → p k K X s b

def bounded_absolute_value_lifts_to_valuation_valuation_main_theorems_3 : Prop := ∀ (k : Type) [Field k] (v : AbsoluteValue k ℝ), (∀ n : ℕ, v n ≤ 1) →
  ∃ β : Valuation k ℝ≥0, ⇑v = weight_function_sieve_bilinear_intersection_axioms β

def gauss_norm_exists : Prop := ∀ (k : Type) [Field k] (β : Valuation k ℝ≥0) (c : k) (ρ : ℝ), 0 < ρ → gauss_norm_structure β c ρ

def valuation_extension_and_algebraic_closure : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (β : Valuation k ℝ≥0) (x : K) (c : k),
  (∀ ρ > 0, Transcendental k x → Algebra.IsAlgebraic k⟮x⟯ K → ∃ w, local_data_structure_discriminant_height_main β x c ρ w) ∧
  (IsAlgClosed k → ∀ e ≠ 0, ∀ w, local_data_structure_discriminant_height_main β x c (β e) w ↔ valuation_subring_condition_Frame β w ((x - algebraMap k K c) / algebraMap k K e))

def valuation_extension_trace_bound : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] [FiniteDimensional k K] [CharZero k]
  (w₀ : Valuation K ℝ≥0) (φ : K), ∃ w : Valuation K ℝ≥0, (∀ a, w (algebraMap k K a) = w₀ (algebraMap k K a)) ∧
    ∀ i : ℕ, w₀ (algebraMap k K (Algebra.trace k K (φ ^ i))) ≤ w φ ^ i

def jacobian_approximation : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] [FiniteDimensional k K] [CharZero k] (φ : K),
  ∃ e : ℕ → k, e 0 = 1 ∧ (∀ j : ℕ, j * e j = -∑ i ∈ Finset.range j, e i * Algebra.trace k K (φ ^ (j - i))) ∧
    ∑ j ∈ Finset.range (finrank k K + 1), e j • φ ^ (finrank k K - j) = 0

def valuation_bound_from_trace_powers : Prop := ∀ (k K Γ : Type) [Field k] [Field K] [Algebra k K] [FiniteDimensional k K] [CharZero k]
  [LinearOrderedCommGroupWithZero Γ] (w : Valuation K Γ) (φ : K) (γ : Γ) (N : ℕ), finrank k K ≤ N → w (N.factorial : K) = 1 →
    (∀ i < finrank k K, w (algebraMap k K (Algebra.trace k K (φ ^ (i + 1)))) ≤ γ ^ (i + 1)) → w φ ≤ γ

def frame_element_degree_bound : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] [alg_closed_char_zero_with_transcendental_ext k K] (X : Frame k K) (φ : K),
  (∀ y : valuation_subring_data_reduced_basis_valuation k K, y.upper_tail_sup 0 X.x → y.upper_tail_sup 0 φ) → trace_via_adjoin_simple X φ ∧
    ∀ m : ℕ, (∀ y : valuation_subring_data_reduced_basis_valuation k K, ¬y.upper_tail_sup 0 X.x → y.upper_tail_sup (m * y.to_fin_conversion X.x) φ) → (sqrt_eight_lambda_eta X φ).natDegree ≤ m

def frame_polynomial_evaluation_formula : Prop := property_transfer_to_separable fun k K _ _ _ X _ b => ∀ φ, (∀ y : valuation_subring_data_reduced_basis_valuation k K, y.upper_tail_sup 0 X.x → y.upper_tail_sup 0 φ) →
  ∀ c ∉ Set.range b, (sqrt_eight_lambda_eta X φ).eval c = ∑ᶠ (y : valuation_subring_data_reduced_basis_valuation k K) (_ : y.upper_tail_sup 1 (X.x - algebraMap k K c)), y.val φ

def l_function_analytic : Prop := property_transfer_to_separable fun k K _ _ _ X _ b => Transcendental k X.x ∧ FiniteDimensional k⟮X.x⟯ K ∧ 0 < degree_2 X ∧
  (∀ c, {y : valuation_subring_data_reduced_basis_valuation k K | y.upper_tail_sup 1 (X.x - algebraMap k K c)}.Finite) ∧ ∀ y : valuation_subring_data_reduced_basis_valuation k K,
    (¬y.upper_tail_sup 0 X.x → X.K y = -2 ∧ ∀ c, y.to_fin_conversion (X.x - algebraMap k K c) = -1) ∧
    ∀ c, y.upper_tail_sup 1 (X.x - algebraMap k K c) → y.upper_tail_sup 0 X.x ∧ y.val X.x = c ∧ X.K y = y.to_fin_conversion (X.x - algebraMap k K c) - 1 ∧
      (c ∉ Set.range b → X.K y = 0) ∧ ∀ c' ≠ c, y.to_fin_conversion (X.x - algebraMap k K c') = 0

def frame_power_integrality_degree : Prop := property_transfer_to_separable fun _ _ _ _ _ X s b => ∀ w : ℕ, ∀ φ ∈ X.R w 0, ∀ i : ℕ,
  trace_via_adjoin_simple X ((φ * minimal_poly_product X b ^ w) ^ i) ∧ (sqrt_eight_lambda_eta X ((φ * minimal_poly_product X b ^ w) ^ i)).natDegree ≤ (s - 2) * w * i

def frame_residue_sum_formula : Prop := property_transfer_to_separable fun k K _ _ _ X _ b => ∀ η ∈ X.R 2 0, ∑ i, int_to_zmod_reduction X (b i) η = 0 ∧ ∀ c ∉ Set.range b,
  ∑ᶠ (y : valuation_subring_data_reduced_basis_valuation k K) (_ : y.upper_tail_sup 1 (X.x - algebraMap k K c)), y.val η = ∑ i, int_to_zmod_reduction X (b i) η / (c - b i)

def ring_module_structure : Prop := property_transfer_to_separable fun _ _ _ _ _ X _ b => ∀ η ∈ X.R 2 0, trace_via_adjoin_simple X (η * minimal_poly_product X b) ∧
  sqrt_eight_lambda_eta X (η * minimal_poly_product X b) = fraction_ring_representation b (fun i => int_to_zmod_reduction X (b i) η) ∧
  sqrt_eight_lambda_eta X (η * minimal_poly_product X b ^ 2) = fraction_ring_representation b (fun i => int_to_zmod_reduction X (b i) η) * ∏ j, (Polynomial.X - C (b j)) ∧
  ∀ u, prod_mk_2 X b u η = ∑ i, u i * int_to_zmod_reduction X (b i) η

def frame_derivation_trace_formula : Prop := property_transfer_to_separable fun k K _ _ _ X _ b => ∀ (d : Derivation ℤ k k) (a : Derivation ℤ K K), good_element_condition_growth_sequence_moments d a →
  a X.x = 0 → ∀ η ∈ X.R 2 0, frame_deriv_sum X a η = -∑ i, d (b i) * int_to_zmod_reduction X (b i) η

def diophantine_approximation_main_4 : Prop := property_transfer_to_separable fun k _ _ _ _ X _ b => ∀ v : k → ℝ, (∀ a, 0 ≤ v a) → v 0 = 0 →
  (∀ a a', v (a * a') = v a * v a') → ∀ w : ℕ, ∀ φ ∈ X.R w 0, ∀ a : k,
    (∀ c ρ, 0 ≤ ρ → 0 ≤ g_image_finset v X b w φ c ρ ∧ g_image_finset v X b w (a • φ) c ρ = v a * g_image_finset v X b w φ c ρ) ∧
      0 ≤ pairwise_sup_bound v X b w φ ∧ pairwise_sup_bound v X b w (a • φ) = v a * pairwise_sup_bound v X b w φ

def frame_valuation_upper_bound : Prop := property_transfer_to_separable fun k _ _ _ _ X _ b => ∀ (β : Valuation k ℝ≥0) (w : ℕ), ∀ φ ∈ X.R w 0, ∀ c, ∀ ρ > 0,
  ∃ ν, local_data_structure_discriminant_height_main β X.x c ρ ν ∧ g_image_finset (weight_function_sieve_bilinear_intersection_axioms β) X b w φ c ρ ≤ ν φ * ρ ^ w

def equiv_structure : Prop := property_transfer_to_separable fun k _ _ _ _ X _ b => ∀ (β : Valuation k ℝ≥0) (N w : ℕ), degree_2 X ≤ N → β (N.factorial : k) = 1 →
  ∀ φ ∈ X.R w 0, ∀ c, ∀ ρ > 0, ∀ ν, local_data_structure_discriminant_height_main β X.x c ρ ν → ν φ * ρ ^ w ≤ g_image_finset (weight_function_sieve_bilinear_intersection_axioms β) X b w φ c ρ

def valuation_subring_membership_criterion_valuation_main_theorems : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (β : Valuation k ℝ≥0) (V : ValuationSubring K)
  (x : K) (s m : ℕ) (b : Fin s → k) (i : Fin s) (p : k[X]), (∀ a, algebraMap k K a ∈ V ↔ β a ≤ 1) →
  Function.Injective b → 2 ≤ s → (∀ c, x ≠ algebraMap k K c) → p.natDegree ≤ (s - 1) * m →
  (∀ j, V.valuation (x - algebraMap k K (b i)) ≤ V.valuation (x - algebraMap k K (b j))) →
  (∀ j ≠ i, val_ev_dominated_by_const (weight_function_sieve_bilinear_intersection_axioms β) p (b i) (β (b i - b j)) ≤
    (∏ l ∈ Finset.univ.erase i, max (β (b i - b j)) (β (b i - b l)) : ℝ≥0) ^ m) →
      aeval x p / (∏ l ∈ Finset.univ.erase i, (x - algebraMap k K (b l))) ^ m ∈ V

def frame_valuation_subring_membership : Prop := property_transfer_to_separable fun k K _ _ _ X _ b => ∀ (β : Valuation k ℝ≥0) (N w : ℕ) (V : ValuationSubring K),
  degree_2 X ≤ N → β (N.factorial : k) = 1 → (∀ a, algebraMap k K a ∈ V ↔ β a ≤ 1) → ∀ φ ∈ X.R w 0, pairwise_sup_bound (weight_function_sieve_bilinear_intersection_axioms β) X b w φ ≤ 1 →
    ∃ i, φ * (X.x - algebraMap k K (b i)) ^ w ∈ V

def derivative_root_valuation_bound : Prop := ∀ (E : Type) [Field E] [IsAlgClosed E] [CharZero E] (w : Valuation E ℝ≥0) (f : E[X]) (N : ℕ)
  (α α' : E), f ≠ 0 → f.natDegree ≤ N → f.IsRoot α → f.IsRoot α' → α ≠ α' →
    ∃ a, (derivative f).IsRoot a ∧ w (N.factorial : E) * w (α - a) ≤ w (α - α')

def nonarchimedean_coefficient_bounds : Prop := ∀ (E : Type) [Field E] (w : Valuation E ℝ≥0) (D : Derivation ℤ E E) (α : E) (R : Multiset E)
  (κ γ : ℝ≥0), (∀ a ∈ R, κ * max (w α) (w a) ≤ w (α - a)) → α ≠ 0 →
  (∀ j, γ * w (D (((α ::ₘ R).map fun a => Polynomial.X - C a).prod.coeff j)) ≤
    w (((α ::ₘ R).map fun a => Polynomial.X - C a).prod.coeff j)) → γ * κ ^ R.card * w (D α) ≤ w α

def valuation_integral_element_bound : Prop := ∀ (E : Type) [Field E] [IsAlgClosed E] [CharZero E] (w : Valuation E ℝ≥0) (D : Derivation ℤ E E)
  (k : Subfield E) (γ : ℝ≥0) (N : ℕ), (∀ a ∈ k, γ * w (D a) ≤ w a) → ∀ α : E, IsIntegral k α →
    (minpoly k α).natDegree ≤ N → γ * w (N.factorial : E) ^ N ^ 2 * w (D α) ≤ w α

def admissible_growth : Prop := property_transfer_to_separable fun k _ _ _ _ X _ _ => ∀ (β : Valuation k ℝ≥0) (N : ℕ), degree_2 X ≤ N → ∀ c, ∀ ρ > 0, ∀ ν,
  local_data_structure_discriminant_height_main β X.x c ρ ν → ∀ u, (β (N.factorial : k) : ℝ) ^ N ^ 2 * ν (X.D u) * ρ ≤ ν u

def valuation_sum_product_inequality_valuation_main_theorems : Prop := ∀ (k : Type) [Field k] (β : Valuation k ℝ≥0) (s : ℕ) (b r : Fin s → k) (c : k), ∀ ρ > (0 : ℝ),
  β (∑ i with β (b i - c) < ρ, r i) * ∏ j, max ρ (β (c - b j)) ≤ ρ * val_ev_dominated_by_const (weight_function_sieve_bilinear_intersection_axioms β) (fraction_ring_representation b r) c ρ

def valuation_partial_sum_rho_bound : Prop := property_transfer_to_separable fun k _ _ _ _ X _ b => ∀ β : Valuation k ℝ≥0, ∀ η ∈ X.R 2 0, ∀ c, ∀ ρ > (0 : ℝ),
  β (∑ i with β (b i - c) < ρ, int_to_zmod_reduction X (b i) η) * ρ ≤ g_image_finset (weight_function_sieve_bilinear_intersection_axioms β) X b 2 η c ρ ∧
    β (∑ i with β (b i - c) < ρ, int_to_zmod_reduction X (b i) η * (b i - c)) ≤ g_image_finset (weight_function_sieve_bilinear_intersection_axioms β) X b 2 η c ρ

def valuation_partition_existence : Prop := ∀ (k : Type) [Field k] (β : Valuation k ℝ≥0) (s : ℕ) (b : Fin s → k), Function.Injective b →
  ∃ p : Fin s → Fin s, (∀ u r : Fin s → k, ∑ i, r i = 0 →
    ∑ i, u i * r i = ∑ i, (u i - u (p i)) * ∑ l with β (b l - b i) < β (b i - b (p i)), r l) ∧
  ∀ i, p i ≠ i → ∀ l, β (b l - b (p i)) = β (b i - b (p i)) →
    ∃ j, p j = p i ∧ β (b j - b (p i)) = β (b i - b (p i)) ∧ β (b l - b j) < β (b i - b (p i)) ∧
      ∀ j', p j' = p i → β (b l - b j') < β (b i - b (p i)) → j' = j

def implicit_function_data_witt_verschiebung_filtration : Prop := ∀ (k : Type) [Field k] (β : Valuation k ℝ≥0) (s : ℕ) (b r u : Fin s → k), Function.Injective b →
  ∑ i, r i = 0 → (∀ i j, β (∑ l with β (b l - b i) < β (b i - b j), r l) * β (b i - b j) ≤ 1) →
  (∀ i (ρ : ℝ), β (∑ l with β (b l - b i) < ρ, r l * (b l - b i)) < 1) → (∀ π, β (conditional_on_K_parameters b u π) ≤ 1) →
  (∀ i j l, β (b i - b j) = β (b i - b l) → β (conditional_on_K_parameters b u (i, j) - conditional_on_K_parameters b u (i, l)) < 1) → β (∑ i, u i * r i) < 1

def valuation_coefficient_decomposition_existence : Prop := property_transfer_to_separable fun k _ _ _ _ X s b => ∀ β : Valuation k ℝ≥0, ∀ η ∈ X.R 2 0,
  ∃ Λ : Fin s × Fin s → k, (∀ π, β (Λ π) ≤ pairwise_sup_bound (weight_function_sieve_bilinear_intersection_axioms β) X b 2 η) ∧ ∀ u, prod_mk_2 X b u η = ∑ π, conditional_on_K_parameters b u π * Λ π

def valuation_small : Prop := property_transfer_to_separable fun k _ _ _ _ X s b => ∀ β : Valuation k ℝ≥0, ∀ η ∈ X.R 2 0, ∀ u : Fin s → k,
  (∀ i, {ρ | 0 < ρ ∧ 1 ≤ g_image_finset (weight_function_sieve_bilinear_intersection_axioms β) X b 2 η (b i) ρ}.Finite) → (∀ π, β (conditional_on_K_parameters b u π) ≤ 1) →
  (∀ i j l, β (b i - b j) = β (b i - b l) → β (conditional_on_K_parameters b u (i, j) - conditional_on_K_parameters b u (i, l)) < 1) → β (prod_mk_2 X b u η) < 1

def valuation_determinant_characterization : Prop := ∀ (k : Type) [Field k] (v : k → ℝ) (s r : ℕ) (b : Fin s → k) (u : Fin r → Fin s → k) (n : ℕ),
  (∀ a, 0 ≤ v a) → v 1 = 1 → 0 ≤ sup_det_log_bound v b u n ∧ ∀ y : ℝ, sup_det_log_bound v b u n ≤ y ↔ ∀ q ≤ n,
    ∀ (σ : Fin q → Fin r) (τ : Fin q → Fin s × Fin s), v (Matrix.of fun i j => conditional_on_K_parameters b (u (σ i)) (τ j)).det ≤ Real.exp y

def valuation_monotone_valuation_main_theorems : Prop := ∀ (k : Type) [Field k] (β : Valuation k ℝ≥0) (s r : ℕ) (b : Fin s → k) (u : Fin r → Fin s → k)
  (c : Fin s × Fin s → k) (ρ : Fin r → k), (∀ a π, β (conditional_on_K_parameters b (u a) π - c π * ρ a) ≤ 1) →
    ∀ n, sup_det_log_bound (weight_function_sieve_bilinear_intersection_axioms β) b u n ≤ sup_det_log_bound (weight_function_sieve_bilinear_intersection_axioms β) b u 1

def bounded_absolute_value_lifts_to_valuation_prop : Prop := bounded_absolute_value_lifts_to_valuation_valuation_main_theorems_3
def valuation_extension_property_alias_valuation_main_theorems : Prop := gauss_norm_exists
def valuation_implication_chain_valuation_main_theorems : Prop := counting_bound_axioms.algebraic_valuation_extension → gauss_norm_exists → valuation_extension_and_algebraic_closure
def valuation_extension_to_trace_bound : Prop := counting_bound_axioms.algebraic_valuation_extension → valuation_extension_trace_bound
def jacobian_approximation_alias : Prop := jacobian_approximation
def jacobian_to_valuation_bound : Prop := jacobian_approximation → valuation_bound_from_trace_powers
def lattice_reduction_to_frame_degree_bound : Prop := conjecture_bundle_reduced_basis_valuation → frame_element_degree_bound
def val_prop_3 : Prop := conjecture_bundle_reduced_basis_valuation → counting_bound_axioms.kappa_formula_for_linear_shift → l_function_analytic
def val_prop_4 : Prop := conjecture_bundle_reduced_basis_valuation → l_function_analytic → frame_element_degree_bound → frame_polynomial_evaluation_formula
def val_prop_5 : Prop := conjecture_bundle_reduced_basis_valuation → l_function_analytic → frame_element_degree_bound → frame_power_integrality_degree
def val_prop_6 : Prop := conjecture_bundle_reduced_basis_valuation → l_function_analytic → frame_residue_sum_formula
def val_prop_7 : Prop := conjecture_bundle_reduced_basis_valuation → l_function_analytic → frame_element_degree_bound → frame_polynomial_evaluation_formula → frame_residue_sum_formula → ring_module_structure
def val_prop_8 : Prop := conjecture_bundle_reduced_basis_valuation → l_function_analytic → frame_derivation_trace_formula
def val_prop_9 : Prop := conjecture_bundle_reduced_basis_valuation → derivation_extension_and_trace → l_function_analytic → ring_module_structure → frame_derivation_trace_formula → base_case_property_scheme_height_bounds
def preserves_multisorted_complexity_diophantine_complexity_bounds : Prop := l_function_analytic → frame_power_integrality_degree → diophantine_approximation_main_4
def val_prop_11 : Prop := gauss_norm_exists → valuation_extension_and_algebraic_closure → valuation_extension_trace_bound → l_function_analytic → frame_power_integrality_degree → frame_valuation_upper_bound
def val_prop_12_valuation_main_theorems_2 : Prop := gauss_norm_exists → valuation_bound_from_trace_powers → l_function_analytic → frame_power_integrality_degree → equiv_structure
def val_prop_13 : Prop := gauss_norm_exists → valuation_subring_membership_criterion_valuation_main_theorems
def val_prop_14 : Prop := gauss_norm_exists → valuation_bound_from_trace_powers → l_function_analytic → frame_power_integrality_degree → valuation_subring_membership_criterion_valuation_main_theorems → frame_valuation_subring_membership
def val_prop_15 : Prop := gauss_norm_exists → derivative_root_valuation_bound
def val_prop_16 : Prop := gauss_norm_exists → nonarchimedean_coefficient_bounds
def derivative_root_valuation_condition : Prop := derivative_root_valuation_bound → nonarchimedean_coefficient_bounds → valuation_integral_element_bound
def prop_f_reduced_basis_valuation : Prop := conjecture_bundle_reduced_basis_valuation → counting_bound_axioms.algebraic_valuation_extension → gauss_norm_exists → l_function_analytic → valuation_integral_element_bound → admissible_growth
def valuation_extension_to_sum_product_inequality : Prop := gauss_norm_exists → valuation_sum_product_inequality_valuation_main_theorems
def val_condition_d : Prop := gauss_norm_exists → l_function_analytic → frame_residue_sum_formula → ring_module_structure → valuation_sum_product_inequality_valuation_main_theorems → valuation_partial_sum_rho_bound
def val_condition_e : Prop := valuation_partition_existence
def val_condition_f : Prop := valuation_partition_existence → implicit_function_data_witt_verschiebung_filtration
def val_condition_g : Prop := frame_residue_sum_formula → ring_module_structure → diophantine_approximation_main_4 → valuation_partial_sum_rho_bound → valuation_partition_existence → valuation_coefficient_decomposition_existence
def val_condition_h : Prop := frame_residue_sum_formula → ring_module_structure → valuation_partial_sum_rho_bound → implicit_function_data_witt_verschiebung_filtration → valuation_small
def val_condition_i : Prop := valuation_determinant_characterization
def val_condition_j : Prop := valuation_determinant_characterization → valuation_monotone_valuation_main_theorems

structure entropy_admissibility : Prop where
  entropy_admissibility_2 : bounded_absolute_value_lifts_to_valuation_valuation_main_theorems_3
  poly : gauss_norm_exists
  affine_ratio_map : valuation_extension_and_algebraic_closure
  power_sum_newton_identity : jacobian_approximation
  h_trace_bound : valuation_extension_trace_bound
  induced_character_power_sum_holds : valuation_bound_from_trace_powers
  trace_coeff_sum : frame_element_degree_bound
  poly_eval_formula : frame_polynomial_evaluation_formula
  index_indicator : l_function_analytic
  polynomial_X_pow_times_renamed : frame_power_integrality_degree
  residue_sum_formula : frame_residue_sum_formula
  traceForm : ring_module_structure
  base_case_property : base_case_property_scheme_height_bounds
  double_variable_polynomial_map : diophantine_approximation_main_4
  valuation_upper_bound : frame_valuation_upper_bound
  below : equiv_structure
  subring_membership_3 : frame_valuation_subring_membership
  chain_from_atTop_convergence : admissible_growth
  valuation_coeff_decomp : valuation_coefficient_decomposition_existence
  entropy_ok : valuation_small
  pole : valuation_determinant_characterization
  valuation_main_thms : valuation_monotone_valuation_main_theorems

end bounded_height_framework.scheme_height_bounds.Val
