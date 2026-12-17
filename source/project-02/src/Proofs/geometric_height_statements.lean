module
public import Proofs.manin_height_bound
public import Proofs.ideal_sheaf_height_bounds
public import Proofs.iterated_growth_bound

@[expose] public section

noncomputable section
namespace bounded_height_framework.distance_completeness.geometric_height_bound_statements
open diophantine_approximation_height_bounds AlgebraicGeometry NumberField Module IsLocalRing bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.height_bound_framework_2 bounded_height_framework.V.height_bound_framework_2.transcendence_height_bounds
open bounded_height_framework.V.extended_scheme_height_properties proper_integral_group_object_etale_derivations_galois_spectrum

def valuation_subring_existence_statement : Prop := ∀ (K M ι : Type) [Field K] [CharZero K] [Field M] [CharZero M] [Algebra K M] [Finite ι] (n : ℕ)
  (τ : Fin n → K) (R : Subalgebra ℚ M) (D : ι → Derivation ℚ M M) (H ρ : M), IsTranscendenceBasis ℚ τ →
  (⊤ : IntermediateField ℚ K).FG → Algebra.IsAlgebraic K M → (∀ x : M, IsAlgebraic R x) → R.FG →
  (∀ j, ∀ r ∈ R, IsIntegral R (D j r)) → H ∈ R → H ≠ 0 → (∀ j, IsIntegral R (D j H / H)) → IsIntegral R (H * ρ) →
  ¬ IsIntegral R ρ → ∃ O : ValuationSubring M, n_residue_valuation_subring ℚ n (O.comap (algebraMap K M)) ∧ (∀ r ∈ R, r ∈ O) ∧ ρ ∉ O ∧
    ∀ j (x : K), D j (algebraMap K M x) / algebraMap K M x ∈ O

def valuation_rank_comap_statement : Prop := ∀ (K M : Type) [Field K] [CharZero K] [Field M] [CharZero M] [Algebra K M] (n : ℕ)
  (O : ValuationSubring M), Algebra.IsAlgebraic K M → n_residue_valuation_subring ℚ n O → n_residue_valuation_subring ℚ n (O.comap (algebraMap K M))

def number_field_valuation_subring_maps : Prop := ∀ (k K : Type) [Field k] [NumberField k] [Field K] [CharZero K] [Algebra k K] (n : ℕ)
  (O : ValuationSubring K), n_residue_valuation_subring ℚ n O → n_residue_valuation_subring k n O

def geometric_valuation_bound_statement : Prop := ∀ (k : Type) [Field k] [NumberField k] (V : proper_integral_group_object_etale_derivations_galois_spectrum k) (U : V.X.affineOpens) (s n : ℕ)
  (t : Fin s → V.K) (τ : Fin V.dim → V.K) (shift_deriv : Basis (Fin V.dim) V.K (Derivation ℚ V.K V.K)) (K : V.divisor_data)
  (φ κ : V.K) (Y W : V.X.IdealSheafData) (c : ℚ≥0) (h j : Fin n → V.K), (∃ x, x ∈ U.1) → affine_open_spanning U t →
  (∀ a b, shift_deriv b (τ a) = if a = b then 1 else 0) → K.good_kahler_form (φ • max_minors_matrix τ) → K.ratio_regular_on_affine U κ →
  manin_condition_with_exponent Y c W → generates_ideal_on_affine_open Y U h → generates_ideal_on_affine_open W U j → (∃ i, h i ≠ 0) ∧ (∃ l, j l ≠ 0) ∧ ∀ l, j l ≠ 0 →
    ∀ O : ValuationSubring V.K, n_residue_valuation_subring ℚ V.dim O → rationals_and_elements_in_valuation_subring O t → ∃ (u : Fin V.dim → V.K) (i : Fin n),
      1 ≤ O.valuation ((κ / (φ * j l)) ^ c.den * h i ^ c.num * (Matrix.of fun a b => shift_deriv b (u a) / u a).det ^ c.den)

def ideal_sheaf_finite_support_statement : Prop := ∀ (k : Type) [Field k] (V : proper_integral_group_object_etale_derivations_galois_spectrum k) (Y : V.X.IdealSheafData),
  (Y ≠ ⊥ → Y.support ≠ ⊤) ∧ ∀ U : V.X.affineOpens, ∃ (n : ℕ) (h : ℕ → V.K), (∀ i ≥ n, h i = 0) ∧
    ∀ m ≥ n, generates_ideal_on_affine_open Y U fun i : Fin m => h i

def log_bounded_on_divisor_complement : Prop := ∀ (k : Type) [Field k] [NumberField k] (V : proper_integral_group_object_etale_derivations_galois_spectrum k) (Y : V.X.IdealSheafData)
  (l : V.real_valued_invariant) (U : V.X.affineOpens) (n : ℕ) (h : Fin n → V.K) (s : ℕ) (t : Fin s → V.K), bounded_height_function Y l →
  generates_ideal_on_affine_open Y U h → affine_open_spanning U t → ∀ N, ∃ N', ∀ (F : Type) [Field F] [NumberField F] [Algebra k F]
    (P : V.pointed_stalk_hom F) (w : valuation_subring_data_reduced_basis_valuation F), P.pt ∈ U.1 → P.pt ∉ Y.support → (∀ j, w.norm (P.gen_element_of_index_schanuel_main_existence (t j)) ≤ w.bound N) →
      |l F P w + Real.log (⨆ i, w.norm (P.gen_element_of_index_schanuel_main_existence (h i)))| ≤ Real.log (w.bound N')

def gauss_sum_weil_representation : Prop := ∀ (k : Type) [Field k] [NumberField k] (V : proper_integral_group_object_etale_derivations_galois_spectrum k) (Y : V.X.IdealSheafData),
  ∃ l, bounded_height_function Y l

def base_case_height_bound_statement : Prop := ∀ (k : Type) [Field k] [NumberField k] (V : proper_integral_group_object_etale_derivations_galois_spectrum k) (Y : V.X.IdealSheafData),
  is_regular_embedding Y → manin_condition_top Y 1

def inductive_step_height_bound_statement : Prop := ∀ (k : Type) [Field k] [NumberField k] (V : proper_integral_group_object_etale_derivations_galois_spectrum k) (Y : V.X.IdealSheafData)
  (r : ℕ), (∀ x ∈ Y.support, IsClosed ({x} : Set V.X) → ∃ z : Fin (r + 1) → V.X.presheaf.stalk x,
    minimal_generators_mod_sq z ∧ ∀ i, algebraMap _ V.K (z i) ∈ stalk_ideal_membership Y x) → manin_condition_top Y (r + 1 : ℕ)

variable (G : ℕ → ℕ)

def pair_valuation_inequality_statement : Prop := ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (s n e : ℕ) (t : Fin s → P.K)
  (b : Fin n → P.K), pair_good_condition g P T → constructible_set_conclusion_bundle.pair_orthogonality_condition P T → e ≤ g → (∀ j, bounded_dependence_with_constant g (P.x ∘ T) (t j)) →
  (∀ i, bounded_dependence_with_constant g (P.x ∘ T) (b i)) → (∃ i, b i ≠ 0) → (∀ O : ValuationSubring P.K, n_residue_valuation_subring ℚ P.n O →
    rationals_and_elements_in_valuation_subring O t → ∃ u i, 1 ≤ O.valuation (b i * P.determinant_ratio u ^ e)) →
  ∀ O : ValuationSubring P.K, rationals_and_elements_in_valuation_subring O t → ∃ u i, (∀ l, bounded_dependence_with_constant (G g) (P.x ∘ T) (u l)) ∧ P.determinant_ratio u ≠ 0 ∧
    1 ≤ O.valuation (b i * P.determinant_ratio u ^ e)

def pair_height_bound_statement_geometric_height_bound_statements : Prop := ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (s n e : ℕ) (t : Fin s → P.K)
  (b : Fin n → P.K), pair_good_condition g P T → constructible_set_conclusion_bundle.pair_orthogonality_condition P T → s ≤ g → n ≤ g → e ≤ g →
  (∀ j, bounded_dependence_with_constant g (P.x ∘ T) (t j)) → (∀ i, bounded_dependence_with_constant g (P.x ∘ T) (b i)) → (∃ i, b i ≠ 0) →
  (∀ O : ValuationSubring P.K, n_residue_valuation_subring ℚ P.n O → rationals_and_elements_in_valuation_subring O t →
    ∃ u i, 1 ≤ O.valuation (b i * P.determinant_ratio u ^ e)) →
  ∀ (F : Type) [Field F] [NumberField F] (z : pointed_stalk_hom P.K F) (w : valuation_subring_data_reduced_basis_valuation F), exponent_bound_membership (G g) (P.x ∘ T) z →
    (∀ j, w.norm (z.val (t j)) ≤ w.bound (nat_factorial g)) → ∃ u i, (∀ l, bounded_dependence_with_constant (G g) (P.x ∘ T) (u l)) ∧
      P.determinant_ratio u ≠ 0 ∧
        1 ≤ w.bound (nat_factorial (G g)) * (w.norm (z.val (b i)) * w.norm (z.val (P.determinant_ratio u)) ^ e)

def double_step_derivation_height_main_2 : Prop := derivation_logarithmic_matrix.valuation_construction_from_transcendence_basis_derivation_logarithmic_matrix_3 → derivation_valuation_main.derivation_valuation_bound_derivation_valuation_main_3 → valuation_rank_comap_statement → valuation_subring_existence_statement
def generating_tuple_nonvanishing_and_valuation_bounds : Prop := valuation_subring_stalk_existence → module_rank_equals_dimension → derivations_injective_exterior_pairing_kahler_differential_scheme_theory_2 → number_field_valuation_subring_maps → geometric_valuation_bound_statement
def implication_single_b : Prop := main_hypotheses_bundle_main_approximation_theorem → adjoin_element_norm_bound_valuation_wronskian_derivation_main_2 → affine_open_covering_property → log_bounded_on_divisor_complement
def transcendence_degree_wronskian_bounds : Prop := derivation_logarithmic_matrix.existence_dual_derivations → derivation_logarithmic_matrix.derivation_uniqueness_from_basis_derivation_logarithmic_matrix_3 → valuation_subring_existence_statement → ∀ G G', Lift G G' →
  has_nat_size.entropy_admissibility G → finite_solution_bound G → derivation_extension_algebraic_approximation_derivation_extension G → derivation_valuation_main.transcendence_basis_existence_derivation_valuation_main G → pair_valuation_inequality_statement G'
def lift_preserves_property_alt : Prop := main_hypotheses_bundle_main_approximation_theorem → ∀ G G', Lift G G' → has_nat_size.entropy_admissibility G → finite_solution_bound G → ghost_map_span_estimate G →
  pair_valuation_inequality_statement G → pair_height_bound_statement_geometric_height_bound_statements G'
def schwarz_lemma_height_bounds : Prop := main_hypotheses_bundle_main_approximation_theorem → dual_basis_prop → module_rank_equals_dimension → derivations_injective_exterior_pairing_kahler_differential_scheme_theory_2 → form_wedge_decomposition → geometric_valuation_bound_statement →
  ∀ G G', Lift G G' → has_nat_size.entropy_admissibility G → ranked_field_data G → simplified_dichotomy G → pair_height_bound_statement_geometric_height_bound_statements G → lower_bound_with_archimedean_correction G →
    germ_sum_height_bound G → (schmidt_subspace_theorem_instance_1 G → height_inequality_with_specific_error G') ∧ (schmidt_subspace_theorem_instance_2 G → height_inequality_with_multiplicative_error G')
def lift_implies_pair_of_implications : Prop := main_hypotheses_bundle_main_approximation_theorem → property_existence → ampleness_implies_effective_property → dual_basis_prop → module_rank_equals_dimension → derivations_injective_exterior_pairing_kahler_differential_scheme_theory_2 →
  adjoin_element_norm_bound_valuation_wronskian_derivation_main_2 → distance_completeness.log_bounded_on_divisor_complement → proper_closed_generic_point_regularity → ideal_sheaf_finite_support_statement → log_bounded_on_divisor_complement → ∀ G₀, simplified_dichotomy G₀ →
    ∀ G, (height_inequality_with_specific_error G → manin_height_bound_main_geometric_height_bound_statements_2) ∧ (height_inequality_with_multiplicative_error G → manin_mumford_condition_with_log_discriminant_geometric_height_bound_statements_2)
def implication_a_e_to_f_prop : Prop := main_hypotheses_bundle_main_approximation_theorem → affine_open_ring_hom → manin_height_bound_main_geometric_height_bound_statements_2 → manin_mumford_condition_bounded_degree_geometric_height_bound_statements_2
def taylor_coefficient_norm_bounds : Prop := main_hypotheses_bundle_main_approximation_theorem → property_existence → adjoin_element_norm_bound_valuation_wronskian_derivation_main_2 → ideal_sheaf_finite_support_statement → gauss_sum_weil_representation
def alternating_map_wronskian_identities : Prop := ideal_sheaf_decomposition_exists → arithmetic_setup_with_special_divisors → affine_open_ring_hom → module_rank_equals_dimension →
  derivation_basis_and_valuation_bound → base_case_height_bound_statement
def derivation_lifting_and_specialization : Prop := valuation_subring_construction → local_ring_kahler_differentials → affine_open_ring_hom → kaehler_differential_span_on_affine_open →
  exterior_power_kahler_relation → wronskian_injective_selection → module_rank_equals_dimension → ideal_sheaf_finite_support_statement → inductive_step_height_bound_statement

end bounded_height_framework.distance_completeness.geometric_height_bound_statements
