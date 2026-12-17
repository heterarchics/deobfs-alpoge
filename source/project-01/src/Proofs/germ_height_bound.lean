import Proofs.subspace_theorem_height
import Proofs.diophantine_roth_bound
import Proofs.germ_derivations_valuation
import Proofs.threshold_function_def
import Proofs.roth_height_bound_3

noncomputable section
namespace bounded_height_framework_2.V.height_bound_roth_theorem
open NumberField Module Height bounded_height_framework_2.V.four_distinct_indices bounded_height_framework_2.V.primcodable_structure bounded_height_framework_2.V.extended_scheme_height_properties bounded_height_framework_2.distance_completeness smooth_proper_scheme_over_field
open diophantine_approximation_height_bounds (is_scalar_tower_map)
open Fintype (card)

def lift_scale_factor (N : ℕ+) (S : ℕ) : ℕ+ := (N * computable_factorial_computable_function_closure_5 (2 ^ S)) ^ S

section
variable {K : Type} [Field K] [CharZero K] {n s : ℕ} (D : Fin n → Derivation ℚ K K)

def derivation_from_matrix_inverse (y : Fin n → K) (l : Fin n) : Derivation ℚ K K := ∑ j, (Matrix.of fun a i => D a (y i))⁻¹ l j • D j

def germ_auxiliary_set (t : Fin s → K) (h : K) : Set K := Set.range t ∪
  {u | ∃ (I : Fin n → Fin s) (L : List (Fin n)), L.length < n ∧ u = iterated_derivation (derivation_from_matrix_inverse D (t ∘ I)) L h}

def germ_valuation_covering (Φ : Set K) (t : Fin s → K) (b : K) : Prop :=
  ∀ O : ValuationSubring K, rationals_and_elements_in_valuation_subring O t → ∃ u : Fin n → K, (∀ i, u i ∈ Φ) ∧ 1 ≤ O.valuation (b * wronskian_determinant_diophantine_approximation_framework_2_2 D u)
end

def Germ.germ_log_inequality {F : Type} [Field F] [NumberField F] (𝒢 : Germ F) (Φ : Set 𝒢.K) (N : ℕ+) (w : surjective_valuation_structure F) (ℓ : ℝ) : Prop :=
  ∃ u : Fin 𝒢.s → 𝒢.K, (∀ i, u i ∈ Φ) ∧ wronskian_determinant_diophantine_approximation_framework_2_2 𝒢.D u ≠ 0 ∧
    ℓ ≤ Real.log (w.norm (𝒢.z.val (wronskian_determinant_diophantine_approximation_framework_2_2 𝒢.D u))) - archimedean_correction_term w (𝒢.z.val ∘ u) + Real.log (w.bound N)

def germ_height_bound_main (e : ℕ → ℕ → ℕ → ℕ) (err : ℕ → ℕ → ℕ → ℝ → ℝ) : Prop := ∀ (F : Type) [Field F] [NumberField F]
  (𝒢 : Germ F) (n a L β : ℕ) (Φ : Finset 𝒢.K), 𝒢.s ≤ n → 𝒢.valuation_compatibility_state_machine_expansion a 2 L 3 → 2 ^ (L + threshold_power a 2) ≤ β → Φ.card ≤ 2 ^ β →
  (∀ u ∈ Φ, 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 2 L u) → has_small_degree_annihilator (e n β (finrank ℚ F)) (𝒢.z.val ∘ 𝒢.T) ∨ ∀ (N : ℕ+) (ℓ : surjective_valuation_structure F → ℝ),
    ℓ.support.Finite → (∀ w, 𝒢.germ_log_inequality Φ N w (ℓ w)) → ∑ᶠ w, ℓ w ≤ (1 / 2 ^ β : ℝ) * ∑ i, logHeight₁ (𝒢.z.val (𝒢.T i)) +
      err n β (finrank ℚ F) (Real.log |(discr F : ℝ)|) + 2 * finrank ℚ F * Real.log (N : ℕ)

def germ_adjoin_propagation : Prop := ∀ (F ι : Type) [Field F] [CharZero F] [Finite ι] (𝒢 : Germ F) (a X L : ℕ) (t : ι → 𝒢.K),
  𝒢.valuation_compatibility_state_machine_expansion a X L 3 → (∀ l, 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X L (t l)) → IntermediateField.adjoin ℚ (Set.range t) = ⊤ →
    ∀ f, conditions X L 𝒢.T f → 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X L f

def finiteness_of_special_set : Prop := ∀ (K : Type) [Field K] [CharZero K] (n g : ℕ) (T : Fin n → K), n ≤ g → AlgebraicIndependent ℚ T →
  {f | bounded_dependence_with_constant g T f}.Finite ∧ {f | bounded_dependence_with_constant g T f}.ncard ≤ size (threshold_power g 2)

def germ_auxiliary_set_bound : Prop := ∀ (F : Type) [Field F] [CharZero F] (𝒢 : Germ F) (a X L s : ℕ) (t : Fin s → 𝒢.K) (h : 𝒢.K),
  𝒢.valuation_compatibility_state_machine_expansion a X L 4 → s ≤ a → (∀ j, 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X L (t j)) → 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X L h → (germ_auxiliary_set 𝒢.D t h).Finite ∧
    (germ_auxiliary_set 𝒢.D t h).ncard ≤ (a + 1) ^ (2 * a + 1) ∧ ∀ u ∈ germ_auxiliary_set 𝒢.D t h, 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X (L + threshold_power a 4) u

def ghost_map_span_estimate : Prop := ∀ (F α β : Type) [Field F] [NumberField F] [Fintype α] [Fintype β] (𝒢 : Germ F) (a L : ℕ)
  (y : α → 𝒢.K) (b : β → 𝒢.K), 𝒢.valuation_compatibility_state_machine_expansion a 2 L 0 → card α + card β ≤ a → (∀ i, 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 2 L (y i)) → (∀ j, 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 2 L (b j)) →
  (∀ O : ValuationSubring 𝒢.K, rationals_and_elements_in_valuation_subring O y → ∃ j, 1 ≤ O.valuation (b j)) → ∀ (w : surjective_valuation_structure F) (N : ℕ+),
    (∀ i, w.norm (𝒢.z.val (y i)) ≤ w.bound N) →
      ∃ j, b j ≠ 0 ∧ 1 ≤ w.bound (lift_scale_factor N (size (L + threshold_power a 4))) * w.norm (𝒢.z.val (b j))

def germ_matrix_norm_bound : Prop := ∀ (F : Type) [Field F] [NumberField F] (𝒢 : Germ F) (a L q s : ℕ) (t : Fin q → Fin s → 𝒢.K),
  𝒢.valuation_compatibility_state_machine_expansion a 2 L 1 → q ≤ a → (∀ i j, t i j ≠ 0 ∧ 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 2 L (t i j)) →
  (∀ O : ValuationSubring 𝒢.K, (∀ c : ℚ, (c : 𝒢.K) ∈ O) → ∃ i, rationals_and_elements_in_valuation_subring O (t i)) →
    ∀ w : surjective_valuation_structure F, ∃ i, ∀ j, w.norm (𝒢.z.val (t i j)) ≤ w.bound (lift_scale_factor 1 (size (L + threshold_power a 5)))

def germ_height_transfer : Prop := ∀ (F : Type) [Field F] [NumberField F] (𝒢 : Germ F) (a L s : ℕ) (t : Fin s → 𝒢.K) (b : 𝒢.K)
  (w : surjective_valuation_structure F) (N : ℕ+), 𝒢.valuation_compatibility_state_machine_expansion a 2 L 3 → (∀ j, 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 2 L (t j)) → 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 2 L b →
  (∀ j, w.norm (𝒢.z.val (t j)) ≤ w.bound N) → let N' := N ^ (𝒢.s + 1) * lift_scale_factor N (size (L + threshold_power a 5))
    (∀ Φ : Set 𝒢.K, Φ.Finite → s + Φ.ncard ^ 𝒢.s ≤ a → (∀ u ∈ Φ, 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 2 L u) → germ_valuation_covering 𝒢.D Φ t b →
      𝒢.germ_log_inequality Φ N' w (-Real.log (w.norm (𝒢.z.val b)) - w.mean_log_abs_norm)) ∧ (s + s ^ 𝒢.s ≤ a →
    (∀ O : ValuationSubring 𝒢.K, rationals_and_elements_in_valuation_subring O t → ∃ I : Fin 𝒢.s → Fin s, 1 ≤ O.valuation (b * to_matrix 𝒢.D (t ∘ I))) →
      𝒢.germ_log_inequality (Set.range t ∪ Set.range fun j => 1 + t j) N' w (-Real.log (w.norm (𝒢.z.val b))))

def germ_sum_height_bound : Prop := ∀ (F : Type) [Field F] [NumberField F] (𝒢 : Germ F) (a L q s m : ℕ) (t : Fin q → Fin s → 𝒢.K)
  (f : Fin q → 𝒢.K) (σ : Fin (𝒢.s + 1) → 𝒢.K), 𝒢.valuation_compatibility_state_machine_expansion a 2 L 3 → s < a → 0 < m → m ≤ a → (∀ i j, 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 2 L (t i j)) →
  (∀ i, f i ≠ 0 ∧ 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 2 L (f i)) → (∀ l, 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 2 L (σ l)) → σ 0 ≠ 0 →
  (AlgebraicIndependent ℚ fun l : Fin 𝒢.s => σ l.succ / σ 0) →
  (∀ i (O : ValuationSubring 𝒢.K), rationals_and_elements_in_valuation_subring O (t i) → ∀ l, σ l * f i ^ m ∈ O) → ∀ (c : surjective_valuation_structure F → Fin q) (N : ℕ+),
    (∀ (w : surjective_valuation_structure F) j, w.norm (𝒢.z.val (t (c w) j)) ≤ w.bound N) → ∑ i, logHeight₁ (𝒢.z.val (𝒢.T i)) ≤
      size (L + threshold_power a 3) * ((∑ᶠ w : surjective_valuation_structure F, -Real.log (w.norm (𝒢.z.val (f (c w))))) +
        finrank ℚ F * (1 + 2 * Real.log (lift_scale_factor N (size (L + threshold_power a 5)) : ℕ)))

def point_to_germ_realization : Prop := ∀ (k : Type) [Field k] [NumberField k] (V : smooth_proper_scheme_over_field k) (F : Type) [Field F] [Algebra k F]
  (P : V.pointed_stalk_hom F), ∃ z : bounded_height_framework_2.V.pointed_stalk_hom V.K F, z.val = P.pullback_section_to_ring ∧ (∀ f, f ∈ z.A ↔ is_function_field_element P.pt f) ∧ height_bound_framework_2.local_chart_data_spectral_sl2_analytic z ∧
    Subfield.closure (z.A : Set V.K) = ⊤

def derivation_basis_valuation_condition : Prop := ∀ (k : Type) [Field k] [NumberField k] (V : smooth_proper_scheme_over_field k) (q s : ℕ) (𝒜 : V.atlas_data q s)
  (shift_deriv : Basis (Fin V.dim) V.K (Derivation ℚ V.K V.K)), (∀ a b, shift_deriv b (𝒜.τ a) = if a = b then 1 else 0) →
  (∀ O : ValuationSubring V.K, (∀ c : ℚ, (c : V.K) ∈ O) → ∃ i, rationals_and_elements_in_valuation_subring O (𝒜.t i)) ∧ ∀ i, (∃ x, x ∈ (𝒜.U i).1) →
    (∀ (K : V.divisor_data) (φ κ : V.K), K.good_kahler_form (φ • pair_det 𝒜.τ) → K.ratio_regular_on_affine (𝒜.U i) κ →
      (∀ O : ValuationSubring V.K, rationals_and_elements_in_valuation_subring O (𝒜.t i) →
        ∃ I : Fin V.dim → Fin s, 1 ≤ O.valuation (κ / φ * to_matrix shift_deriv (𝒜.t i ∘ I))) ∧
      ∀ (D : V.divisor_data) (h : V.K), D.stalk_condition_at_closed_points → D.ratio_regular_on_affine (𝒜.U i) h →
        germ_valuation_covering shift_deriv (germ_auxiliary_set shift_deriv (𝒜.t i) h) (𝒜.t i) (κ / φ * h)) ∧
    ∀ (A : V.divisor_data) (m : ℕ) (f σ : V.K), A.ratio_regular_on_affine (𝒜.U i) f → A.periodic_eigenform_structure m σ →
      ∀ O : ValuationSubring V.K, rationals_and_elements_in_valuation_subring O (𝒜.t i) → σ * f ^ m ∈ O

def exponent_parameter (g j : ℕ) : ℕ := 2 ^ threshold_power g 5 + (Nat.log 2 (j + 1) + 1)

def error_function_transfer_height_bound_roth_theorem_2 : Prop := ∀ e err, height_bound_statement_height_bound_roth_theorem e err →
  diophantine_approximation_bound_height_bound_roth_theorem (fun g j d => e g (exponent_parameter g j) d + is_scalar_tower_map 3 (threshold_power g 3))
    fun g j d L => err g (exponent_parameter g j) d L + (d * is_scalar_tower_map 4 (threshold_power g 4) : ℕ)

def valuation_derivation_wronskian : Prop := product_formula_axiom → germ_closure_properties_height_bound_roth_theorem_2 → wit_jacobian_composition → coordinate_dependence → ∀ e err, height_bound_statement_height_bound_roth_theorem e err → germ_height_bound_main e err
def germ_implication_a : Prop := germ_closure_properties_height_bound_roth_theorem_2 → coordinate_dependence → germ_adjoin_propagation
def germ_implication_b : Prop := germ_closure_properties_height_bound_roth_theorem_2 → wit_jacobian_composition → germ_auxiliary_set_bound
def nonarchimedean_root_bounds : Prop := product_formula_axiom → germ_closure_properties_height_bound_roth_theorem_2 → germ_integral_polynomial_bound → ghost_map_span_estimate
def germ_implication_d : Prop := product_formula_axiom → germ_closure_properties_height_bound_roth_theorem_2 → ghost_map_span_estimate → germ_matrix_norm_bound
def germ_implication_e : Prop := product_formula_axiom → germ_closure_properties_height_bound_roth_theorem_2 → wit_jacobian_composition → ghost_map_span_estimate → germ_height_transfer
def germ_implication_f : Prop := product_formula_axiom → growth_hierarchy_axioms_number_field_approximation_and_witt_vectors → polynomial_l1_norm_height → skew_product_data orbit_height_bound.log_height_bounds_2 → germ_closure_properties_height_bound_roth_theorem_2 → coordinate_dependence →
  ghost_map_span_estimate → germ_sum_height_bound
def valuation_derivation_wronskian_2 : Prop := valuation_subring_point_existence → module_rank_equals_dimension → derivations_injective_exterior_pairing_kahler_differential_scheme_theory_2 → form_wedge_decomposition → derivation_basis_and_valuation_bound →
  derivation_basis_valuation_condition
def germ_weight_and_complexity_bounds : Prop := product_formula_axiom → derivations_existence_statement → germ_closure_properties_height_bound_roth_theorem_2 → point_to_germ_realization → derivation_basis_valuation_condition → germ_adjoin_propagation → finiteness_of_special_set →
  germ_auxiliary_set_bound → germ_matrix_norm_bound → germ_height_transfer → germ_sum_height_bound → (∀ e err, height_bound_statement_height_bound_roth_theorem e err → germ_height_bound_main e err) →
  error_function_transfer_height_bound_roth_theorem_2
def lift_preserves_property_3 : Prop := product_formula_axiom → derivations_existence_statement → point_to_germ_realization → derivation_basis_valuation_condition → germ_matrix_norm_bound → simplified_dichotomy threshold_function_def
def iterated_exp_bounds : Prop := error_function_transfer_height_bound_roth_theorem_2 → main_height_bound_theorem_height_bound_roth_theorem_3 → simplified_dichotomy threshold_function_def → explicit_diophantine_bound_height_bound_roth_theorem_2 ∧ threshold_hypothesis_conjunction
def implication_to_frame_existence : Prop := germ_closure_properties_height_bound_roth_theorem_2 → germ_base_case_and_morphism_compatibility → germ_specialization_extension → coordinate_dependence → main_height_bound_theorem_height_bound_roth_theorem_3 →
  height_bound_framework_2.height_bound_multivariable error_schedule_g error_schedule_g
def conjecture_F : Prop := polynomial_l1_norm_height → main_height_bound_theorem_height_bound_roth_theorem_3 → height_bound_framework_2.height_bound_simplex error_schedule_g error_schedule_g

end bounded_height_framework_2.V.height_bound_roth_theorem
