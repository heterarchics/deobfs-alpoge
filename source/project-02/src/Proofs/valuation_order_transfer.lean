import Proofs.hyperelliptic_transcendental
import Proofs.no_counterexample_height

noncomputable section
open NumberField Module Polynomial MeasureTheory Height IntermediateField Filter
open scoped LaurentSeries ENNReal Real
namespace bounded_height_framework.height_bound_conjectures_2.mordell_heights_and_laurent_derivatives
open bounded_height_framework.height_bound_conjectures_2.Field bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting

section
variable {k K K' κ L M : Type} [Field k] [Field K] [Field K'] [Field κ] [Field L] [Algebra k K] [Algebra K K']
  [Algebra κ L] [AddCommGroup M] [Module K M]

def is_root_of_minpoly_degree (n : ℕ) (f : K) (w : K') : Prop := w ^ n = algebraMap K K' f ∧ K⟮w⟯ = ⊤ ∧ finrank K K' = n

def residue_field_derivations (n : ℕ) (f : K) : Prop := ∀ (d : ℕ) (h : K), 0 < d → d < n → h ^ (2 * n) ≠ f ^ (2 * d)

variable (κ) in
def compatible_valuation_extension (w : AbsoluteValue k ℝ) {V : ValuationSubring K} (ρ : V →+* L) (φ : V) : Prop :=
  (∀ a, algebraMap k K a ∈ V ↔ w a ≤ 1) ∧ Function.Surjective ρ ∧
    ρ '' {f | f.1 ∈ (algebraMap k K).range} = (algebraMap κ L).range ∧ ρ φ ∉ (algebraMap κ L).range ∧
      finrank κ⟮ρ φ⟯ L = finrank k⟮φ.1⟯ K

def valuation_order_transfer_mordell_heights_and_laurent_derivatives (i j : K →ₐ[k] k⸨X⸩) (h : K) : Prop := ∀ P : ValuationSubring K, (∀ a, algebraMap k K a ∈ P) →
  (∃ y ∈ P, (i y).order < 0) → (∃ y ∈ P, (j y).order < 0) → h ∈ P

def opposite_order_embedding_pair (i j : K →ₐ[k] k⸨X⸩) (e : ℕ) (f : K) : Prop := (∃ t, (i t).order = 1) ∧ (∃ t, (j t).order = 1) ∧
  0 < e ∧ (i f).order = e ∧ (j f).order = -e ∧ valuation_order_transfer_mordell_heights_and_laurent_derivatives i j f ∧ valuation_order_transfer_mordell_heights_and_laurent_derivatives i j f⁻¹

def has_rational_expansion (O : ValuationSubring K) (D : K → M) (s : Set K) (η : M) : Prop :=
  η ∈ AddSubgroup.closure {m | ∃ a ∈ O, ∃ u ∈ O, u ∈ Subfield.closure s ∧ m = a • D u}

def rational_function (t x y : K) : K := ((5 * t ^ 2 - 6 * t + 5) * x ^ 4 - (18 * t ^ 2 - 12 * t + 2) * x ^ 3 +
  (27 * t ^ 2 - 18 * t + 3) * x ^ 2 - (20 * t ^ 2 - 12 * t) * x + 6 * t ^ 2 - ((2 * t - 2) * x - 2 * t) * y) /
    ((t - 3) ^ 2 * x ^ 4)

def frame_implies_derivative_nonvanishing (n : ℕ) : ℤ[X] := (X - 3) ^ n + 1
end

def ultraproduct_limit_property (P : ∀ (k K K' : Type) [Field k] [Field K] [Field K'] [Algebra k K] [Algebra K K'] [Algebra k K'], Prop) :
    Prop := ∀ (k K K' : Type) [Field k] [Field K] [Field K'] [Algebra k K] [Algebra K K'] [Algebra k K']
  [IsScalarTower k K K'], P k K K'

def existence_of_special_generator : Prop := ∀ (k K : Type) [Field k] [PerfectField k] [Field K] [Algebra k K] (φ : K)
  (j : K →ₐ[k] k⸨X⸩), FiniteDimensional k⟮φ⟯ K → (∃ t, (j t).order = 1) → ∃ g, transcendental_growth_condition k K g

def existence_of_root_extension : Prop := ∀ (K : Type) [Field K] (n : ℕ) (f : K), 0 < n → residue_field_derivations n f →
  ∃ (K' : Type) (_ : Field K') (_ : Algebra K K') (w : K'), is_root_of_minpoly_degree n f w

def embedding_extension_with_constant_term_mordell_heights_and_laurent_derivatives_3 : Prop := ultraproduct_limit_property fun k K K' _ _ _ _ _ _ => ∀ (n : ℕ) (f : K) (w : K') (j : K →ₐ[k] k⸨X⸩) (c : k),
  (n : k) ≠ 0 → is_root_of_minpoly_degree n f w → c ≠ 0 → (j f).order = 0 → (j f).coeff 0 = c ^ n → ∃ j' : K' →ₐ[k] k⸨X⸩,
    (∀ y, j' (algebraMap K K' y) = j y) ∧ (j' w).order = 0 ∧ (j' w).coeff 0 = c

def uniformly_bounded_params : Prop := ultraproduct_limit_property fun k K K' _ _ _ _ _ _ => ∀ (n : ℕ) (f φ : K) (w : K') (a : Fin n → K), (n : k) ≠ 0 →
  is_root_of_minpoly_degree n f w → (IsIntegral (Algebra.adjoin k {algebraMap K K' φ}) (∑ i, a i • w ^ i.1) ↔
    ∀ i, IsIntegral (Algebra.adjoin k {φ}) (a i ^ n * f ^ i.1))

def valuation_submodule_rank_formula_mordell_heights_and_laurent_derivatives : Prop := holds_for_all_nontrivial_derivations fun {k K} _ _ _ g j => ∀ i e f, opposite_order_embedding_pair i j e f → ∀ α : ℤ, ∀ᶠ β : ℤ in atTop,
  ∀ W : Submodule k K, (∀ h, h ∈ W ↔ h = 0 ∨ valuation_order_transfer_mordell_heights_and_laurent_derivatives i j h ∧ -α ≤ (i h).order ∧ -β ≤ (j h).order) →
    FiniteDimensional k W ∧ (finrank k W : ℤ) + g = α + β + 1

def genus_degree_gcd_relation : Prop := ultraproduct_limit_property fun k K K' _ _ _ _ _ _ => ∀ (g g' n e : ℕ) (f : K) (w : K') (i j : K →ₐ[k] k⸨X⸩),
  PerfectField k → (n : k) ≠ 0 → transcendental_growth_condition k K g → opposite_order_embedding_pair i j e f → is_root_of_minpoly_degree n f w → transcendental_growth_condition k K' g' →
    g' + n.gcd e = n * g + 1

def valuation_ring_existence_for_polynomial_relation : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K] (G : ℤ[X]) (N : ℤ)
  (x y : K) (w : FinitePlace F), (∀ (κ : Type) [Field κ], (N : κ) ≠ 0 → (2 : κ) ≠ 0 ∧
    (G.map (Int.castRingHom κ)).Separable ∧ 0 < (G.map (Int.castRingHom κ)).natDegree) → w N = 1 →
  good_pair_transcendental_pair_hyperelliptic (G.map (Int.castRingHom F)) x y → ∃ (V : ValuationSubring K) (κ L : Type) (_ : Field κ) (_ : Field L)
    (_ : Algebra κ L) (ρ : V →+* L) (hx : x ∈ V) (hy : y ∈ V), Finite κ ∧ (N : κ) ≠ 0 ∧ compatible_valuation_extension κ w.1 ρ ⟨x, hx⟩ ∧
      good_pair_transcendental_pair_hyperelliptic (G.map (Int.castRingHom κ)) (ρ ⟨x, hx⟩) (ρ ⟨y, hy⟩)

def absolute_value_integral_bound : Prop := ultraproduct_limit_property fun k K K' _ _ _ _ _ _ => ultraproduct_limit_property fun κ L L' _ _ _ _ _ _ =>
  ∀ (v : AbsoluteValue k ℝ) (V : ValuationSubring K) (ρ : V →+* L) (φ f : V) (g n : ℕ) (w : K') (w' : L'), 0 < n →
    compatible_valuation_extension κ v ρ φ → is_root_of_minpoly_degree n f.1 w → is_root_of_minpoly_degree n (ρ f) w' → transcendental_growth_condition κ L' g → local_growth_realization K' g v

def main_wit_existence_statement : Prop := holds_for_all_nontrivial_derivations fun {k K} _ _ _ _ j => ∀ η : k⸨X⸩, (∀ O : ValuationSubring K,
  (∀ a, algebraMap k K a ∈ O) → η ∈ AddSubgroup.closure {m | ∃ a ∈ O, ∃ u ∈ O,
    m = j a * LaurentSeries.derivative k (j u)}) → laurent_series_derivative_span_condition 1 (valuation_adjoin_subalgebra j) η

def derivation_valuation_bound_mordell_heights_and_laurent_derivatives_2 : Prop := ∀ (L : Type) [Field L] (D : Derivation ℤ L L) (O : ValuationSubring L) (s : Set L) (η : L),
  has_rational_expansion O D s η → ∃ u ∈ Subfield.closure s, O.valuation η ≤ O.valuation (D u / u)

def integral_inequality_for_polynomial_roots : Prop := ∀ (Φ Ψ : ℂ[X][X]) (h : ℂ → ℝ≥0∞), (∀ i, Ψ.coeff i = derivative (Φ.coeff i)) → Measurable h →
  ∫⁻ T, ∑' z : {z | Φ.evalEval z T = 0 ∧ (derivative Φ).evalEval z T ≠ 0 ∧ Ψ.evalEval z T ≠ 0},
    h z * ‖(derivative Φ).evalEval z.1 T / Ψ.evalEval z.1 T‖ₑ ^ 2 ≤ Φ.natDegree * ∫⁻ z, h z

def boundedness_from_degree_and_norm : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (g : ℕ) (G p : k[X]) (x y : K) (a b : k)
  (j : K →ₐ[k] k⸨X⸩) (σ : k →+* ℂ), transcendental_growth_condition k K g → hahn_series_embedding_condition j x y a b → y ^ 2 = aeval x G →
    finrank k⟮x⟯ K ^ 2 * top_val (p.map σ) (G.map σ) ≤ 1 → complex_integral_derivative_condition 1 (valuation_adjoin_subalgebra j) (j (aeval x p / y)) σ

def covering_measure_properties : Prop := (∀ (c : ℂ) (p G : ℂ[X]), c ≠ 0 → top_val (C c * p) G = ‖c‖ₑ ^ 2 * top_val p G) ∧
  ∀ G : ℂ[X], G.Separable → 3 ≤ G.natDegree → top_val 1 G < ⊤

def kaehler_differential_generators : Prop := ∀ (F : Type) [Field F] [NumberField F] (A : Subalgebra F F⸨X⸩) (η : InfinitePlace F → F⸨X⸩)
  (θ θ' : F⸨X⸩) (b c : F) (R : ℕ) (h : ℝ), b ≠ 0 → R ≠ 0 →
  (∀ v, laurent_series_derivative_span_condition 1 A (η v) ∧ (η v).coeff 0 ≠ 0 ∧ ∀ σ, InfinitePlace.mk σ = v → complex_integral_derivative_condition 1 A (η v) σ) →
  laurent_series_derivative_span_condition 1 A θ → laurent_series_derivative_span_condition 1 A θ' → θ.coeff 0 = R / b → θ'.coeff 0 = R * c / b →
  (∀ v : FinitePlace F, (v c < 1 → integer_valued_on_kernel 1 A θ v.1) ∧ integer_valued_on_kernel 1 A θ' v.1) → height_bound_for_derivative_data 1 (cast_succ_2 A F) h →
    logHeight₁ c - finrank ℚ F * Real.log R +
      ∑ v : InfinitePlace F, v.mult * (Real.log (v ((η v).coeff 0 * b)) - log⁺ (v c)) ≤ h

def valuation_order_nonnegativity : Prop := holds_for_all_ultraproducts fun {k K} _ _ _ _ x y => ∀ j a b, hahn_series_embedding_condition j x y a b → ∀ P : ValuationSubring K,
  (∀ c, algebraMap k K c ∈ P) → P.valuation (x - algebraMap k K a) < 1 → P.valuation (y - algebraMap k K b) < 1 →
    ∀ z ∈ P, 0 ≤ (j z).order

def valuation_approximation_quartic : Prop := ∀ (κ K : Type) [Field κ] [Field K] [Algebra κ K] (t : κ) (x y : K),
  6 * (t * (t + 1) * (3 * t - 1) * (t - 3)) ≠ 0 → good_pair_transcendental_pair_hyperelliptic (combined_field_map t) x y →
    (∃ i j : K →ₐ[κ] κ⸨X⸩, opposite_order_embedding_pair i j 4 (rational_function (algebraMap κ K t) x y) ∧
      ∀ h, field_membership_via_valuation_subring j h → (j h).order ≠ -1 ∧ (j h).order ≠ -2) ∧ ∃ q : K →ₐ[κ] κ⸨X⸩, (∃ s, (q s).order = 1) ∧
        (q (rational_function (algebraMap κ K t) x y)).order = 0 ∧ (q (rational_function (algebraMap κ K t) x y)).coeff 0 = 1

def genus_bound_for_cubic_relation : Prop := ultraproduct_limit_property fun κ K K' _ _ _ _ _ _ => ∀ (n : ℕ) (t : κ) (x y : K), PerfectField κ →
  (n : κ) ≠ 0 → 6 * (t * (t + 1) * (3 * t - 1) * (t - 3)) ≠ 0 → good_pair_transcendental_pair_hyperelliptic (combined_field_map t) x y →
    residue_field_derivations n (rational_function (algebraMap κ K t) x y) ∧
      ∀ w : K', is_root_of_minpoly_degree n (rational_function (algebraMap κ K t) x y) w → transcendental_growth_condition κ K' (2 * n + 1 - n.gcd 4)

def schwarz_lemma_ratios : Prop := ∀ (n t : ℕ) (a : ℚ), 0 < n → 13 ≤ t → a = (3 * t ^ 2 + 6 * t - 1) / (4 * (t ^ 2 - 1)) →
  ∃ (K : Type) (_ : Field K) (_ : Algebra ℚ K) (x y : K) (j : K →ₐ[ℚ] ℚ⸨X⸩) (b : ℚ), y ^ 2 = aeval x (combined_field_map (t : ℤ)) ∧
    hahn_series_embedding_condition j x y a b ∧ finrank ℚ⟮x⟯ K = 2 * n ∧ transcendental_growth_condition ℚ K (2 * n + 1 - n.gcd 4) ∧ ∀ w : FinitePlace ℚ,
      w (6 * n * (t * (t + 1) * (3 * t - 1) * (t - 3))) = 1 → local_growth_realization K (2 * n + 1 - n.gcd 4) w.1

def separable_poly_bezout : Prop := ∀ n : ℕ, 0 < n → ∃ N : ℤ, N ≠ 0 ∧ ∀ (κ : Type) [Field κ], (N : κ) ≠ 0 →
  (10 : κ) ≠ 0 ∧ (((X ^ 3 - 2) * frame_implies_derivative_nonvanishing n).map (Int.castRingHom κ)).Separable

def separable_cubic_degree_bound : Prop := ultraproduct_limit_property fun κ K K' _ _ _ _ _ _ => ∀ (G H : κ[X]) (x y : K), PerfectField κ → (2 : κ) ≠ 0 →
  (G * H).Separable → G.natDegree = 3 → 0 < H.natDegree → good_pair_transcendental_pair_hyperelliptic G x y → residue_field_derivations 2 (aeval x H) ∧
    ∀ (w : K') g, is_root_of_minpoly_degree 2 (aeval x H) w → transcendental_growth_condition κ K' g → g = H.natDegree + 1

def derivation_integrality_on_elliptic_curve : Prop := ∀ n : ℕ, 0 < n → ∃ R : ℕ, R ≠ 0 ∧ ∀ (L M : Type) [Field L] [AddCommGroup M] [Module L M]
  (D : Derivation ℤ L M) (O : ValuationSubring L) (x y w : L), y * w ≠ 0 → y ^ 2 = x ^ 3 - 2 →
    w ^ 2 = aeval x (frame_implies_derivative_nonvanishing n) → has_rational_expansion O D {x, y, w} ((R / y) • D x) ∧ has_rational_expansion O D {x, y, w} ((R / (y * w)) • D x)

def degree_eight_rational_polynomial_prop : Prop := ∀ n : ℕ, 0 < n → ∃ N : ℤ, N ≠ 0 ∧ ∀ (F : Type) [Field F] [NumberField F] (a b c : F), b ≠ 0 →
  c ≠ 0 → b ^ 2 = a ^ 3 - 2 → c ^ 2 = aeval a (frame_implies_derivative_nonvanishing n) → ∃ (K : Type) (_ : Field K) (_ : Algebra F K) (x y w : K)
    (j : K →ₐ[F] F⸨X⸩), y ^ 2 = x ^ 3 - 2 ∧ w ^ 2 = aeval x (frame_implies_derivative_nonvanishing n) ∧ hahn_series_embedding_condition j x y a b ∧ hahn_series_embedding_condition j x w a c ∧
      finrank F⟮x⟯ K = 4 ∧ transcendental_growth_condition F K (n + 1) ∧ ∀ v : FinitePlace F, v N = 1 → local_growth_realization K (n + 1) v.1

def log_height_bound_on_extensions : Prop := ∀ (n r : ℕ) (α β B : ℝ), 0 < n → bounded_degree_bound_property_mordell_heights_and_laurent_derivatives (n + 1) r α β B → ∃ s : ℝ,
  ∀ (F : Type) [Field F] [NumberField F] (a b c : F), finrank ℚ F ≤ r → b ≠ 0 → c ≠ 0 → b ^ 2 = a ^ 3 - 2 →
    c ^ 2 = aeval a (frame_implies_derivative_nonvanishing n) → logHeight₁ c ≤ β * Real.log |(NumberField.discr F : ℝ)| + s

structure extended_structure_field_extension_valuation : Prop extends core_hypotheses_bundle where
  slope : herbrand_dimension_formula_2.power_condition
  dimension_formula_conjecture_2 : herbrand_dimension_formula_2.dimension_formula_conjecture
  transcendental_pair : existence_of_transcendental_pair
  normal : sub_equiv_mapped_inductive
  hahn_embedding_exists : local_hahn_series_embedding_existence
  reverse : reflect_preserves_solution_pair_mordell_heights_and_laurent_derivatives_2
  hahn_series_order_valuation : hahn_series_order_and_valuation_subring
  leibniz : laurent_series_derivative_as_derivation
  radical : finite_place_integrality
  derivation_point_decomp : derivation_integral_point_decomposition
  change_of_variables_partition : holomorphic_polynomial_eval
  finite_support_2 : product_formula_finite_support
  nonvanishing_spectrum_set : finite_place_sum_bound_mordell_heights_and_laurent_derivatives
  h_genus_two_property : specific_polynomial_genus_two_property
  uniform_constant : uniform_constant_mod12
  h_asymptotic_degree_bound : asymptotic_degree_bound
  valuation_lt_one_7 : rational_approximation_bounds_mordell_heights_and_laurent_derivatives_3
  h_unbounded_cubic_2 : unbounded_height_cubic
  number_field_from_adjoin_construction : coprime_pair_height_bounds
  poly_x2_minus_3x_plus_1 : quadratic_discriminant_bound_mordell_heights_and_laurent_derivatives

def master_implies_mordell_heights_and_laurent_derivatives_2 : Prop := extended_structure_field_extension_valuation → existence_of_special_generator
def master_implies_mordell_heights_and_laurent_derivatives_3 : Prop := extended_structure_field_extension_valuation → valuation_submodule_rank_formula_mordell_heights_and_laurent_derivatives
def master_with_extras_implies : Prop := extended_structure_field_extension_valuation → uniformly_bounded_params → valuation_submodule_rank_formula_mordell_heights_and_laurent_derivatives → genus_degree_gcd_relation
def master_implies_mordell_heights_and_laurent_derivatives_4 : Prop := extended_structure_field_extension_valuation → valuation_ring_existence_for_polynomial_relation
def main_theorem_hypothesis_chain_witt_coefficient_bounds : Prop := extended_structure_field_extension_valuation → main_wit_existence_statement
def master_implies_mordell_heights_and_laurent_derivatives_6 : Prop := extended_structure_field_extension_valuation → integral_inequality_for_polynomial_roots
def master_with_implies_mordell_heights_and_laurent_derivatives_2 : Prop := extended_structure_field_extension_valuation → integral_inequality_for_polynomial_roots → boundedness_from_degree_and_norm
def alias_log_height_inequality : Prop := extended_structure_field_extension_valuation → kaehler_differential_generators
def master_with_implies_mordell_heights_and_laurent_derivatives_3 : Prop := extended_structure_field_extension_valuation → valuation_order_nonnegativity → valuation_approximation_quartic
def master_implies_mordell_heights_and_laurent_derivatives_8 : Prop := extended_structure_field_extension_valuation → valuation_order_nonnegativity
def master_full_chain_implies : Prop := extended_structure_field_extension_valuation → existence_of_special_generator → embedding_extension_with_constant_term_mordell_heights_and_laurent_derivatives_3 → genus_degree_gcd_relation → valuation_approximation_quartic → genus_bound_for_cubic_relation
def cof_condition : Prop :=
  extended_structure_field_extension_valuation → existence_of_root_extension → embedding_extension_with_constant_term_mordell_heights_and_laurent_derivatives_3 → valuation_ring_existence_for_polynomial_relation → absolute_value_integral_bound → genus_bound_for_cubic_relation → schwarz_lemma_ratios
def one_condition_mordell_heights_and_laurent_derivatives : Prop := extended_structure_field_extension_valuation → main_wit_existence_statement → boundedness_from_degree_and_norm → covering_measure_properties → kaehler_differential_generators → schwarz_lemma_ratios → no_counterexample_odd_gcd
def condition_3 : Prop := extended_structure_field_extension_valuation → uniformly_bounded_params → separable_cubic_degree_bound
def condition_2 : Prop := extended_structure_field_extension_valuation → separable_poly_bezout → derivation_integrality_on_elliptic_curve
def condition_4 : Prop :=
  extended_structure_field_extension_valuation → existence_of_special_generator → existence_of_root_extension → embedding_extension_with_constant_term_mordell_heights_and_laurent_derivatives_3 → valuation_ring_existence_for_polynomial_relation → absolute_value_integral_bound → separable_poly_bezout → separable_cubic_degree_bound → degree_eight_rational_polynomial_prop
def condition_5 : Prop :=
  extended_structure_field_extension_valuation → main_wit_existence_statement → derivation_valuation_bound_mordell_heights_and_laurent_derivatives_2 → boundedness_from_degree_and_norm → covering_measure_properties → kaehler_differential_generators → separable_poly_bezout → derivation_integrality_on_elliptic_curve → degree_eight_rational_polynomial_prop → log_height_bound_on_extensions
def fin_condition : Prop := extended_structure_field_extension_valuation → log_height_bound_on_extensions → no_counterexample_general

theorem main_conclusion_mordell_heights_and_laurent_derivatives (b : extended_structure_field_extension_valuation) (gen : master_implies_mordell_heights_and_laurent_derivatives_2) (h_genus_two_prop : existence_of_root_extension) (eval_exponential_tensor : embedding_extension_with_constant_term_mordell_heights_and_laurent_derivatives_3) (par : uniformly_bounded_params)
    (two : master_implies_mordell_heights_and_laurent_derivatives_3) (character_action_scalar_multiplication_gauss_sum_identities : master_with_extras_implies) (hyp : master_implies_mordell_heights_and_laurent_derivatives_4) (red : absolute_value_integral_bound) (loc : main_theorem_hypothesis_chain_witt_coefficient_bounds)
    (log : derivation_valuation_bound_mordell_heights_and_laurent_derivatives_2) (holo_poly_eval : master_implies_mordell_heights_and_laurent_derivatives_6) (conjecture_torsion_bound_via_field_extension : master_with_implies_mordell_heights_and_laurent_derivatives_2) (law : covering_measure_properties) (lifted_char_poly_eval : alias_log_height_inequality) (div : master_with_implies_mordell_heights_and_laurent_derivatives_3)
    (h_main_prop : master_full_chain_implies) (cof : cof_condition) (one : one_condition_mordell_heights_and_laurent_derivatives) (existence_result : separable_poly_bezout) (h_condition : condition_3)
    (h_condition_9 : condition_2) (h_condition_10 : condition_4) (h_condition_12 : condition_5) (fin : fin_condition)
    (padic_embedding_into_complex : master_implies_mordell_heights_and_laurent_derivatives_8) : no_counterexample_odd_gcd ∧ no_counterexample_general :=
  ⟨one b (loc b) (conjecture_torsion_bound_via_field_extension b (holo_poly_eval b)) law (lifted_char_poly_eval b)
      (cof b h_genus_two_prop eval_exponential_tensor (hyp b) red (h_main_prop b (gen b) eval_exponential_tensor (character_action_scalar_multiplication_gauss_sum_identities b par (two b)) (div b (padic_embedding_into_complex b)))),
    fin b (h_condition_12 b (loc b) log (conjecture_torsion_bound_via_field_extension b (holo_poly_eval b)) law (lifted_char_poly_eval b) existence_result (h_condition_9 b existence_result)
      (h_condition_10 b (gen b) h_genus_two_prop eval_exponential_tensor (hyp b) red existence_result (h_condition b par)))⟩

end bounded_height_framework.height_bound_conjectures_2.mordell_heights_and_laurent_derivatives
