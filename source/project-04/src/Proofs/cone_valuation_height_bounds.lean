import Proofs.transcendence_valuation_subring

noncomputable section

namespace bounded_height_framework.height_bound_conjectures_2.Cone
open MvPolynomial Module bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding reduction_axioms

structure transcendence_cone_data (n : ℕ) : Type 1 where
  K : Type
  [field : Field K]
  [charZero : CharZero K]
  τ : Fin n → K
  D : Basis (Fin n) K (Derivation ℚ K K)
  basis : IsTranscendenceBasis ℚ τ
  dual : dual_derivations_lift_preservation_main_theorems D τ
  fg : (⊤ : IntermediateField ℚ K).FG

attribute [instance] transcendence_cone_data.field transcendence_cone_data.charZero

namespace transcendence_cone_data
variable {n r : ℕ} (X : transcendence_cone_data n)

def good_tuple_structure_truncated_gauge_approximation (s : ℕ) (e : Fin r → X.K) : Prop := r ≤ s ∧ ∀ i, bounded_dependence_with_constant s X.τ (e i)
def Le (O : ValuationSubring X.K) (m : ℕ) (f : X.K) (u : Fin n → X.K) : Prop :=
  O.valuation f ≤ O.valuation (multiplicity_limsup X.D u) ^ m
def cone_valuation_bounded_lift (t : Fin r → X.K) (m : ℕ) (f : X.K) : Prop := ∀ O, n_residue_valuation_subring n O → rationals_and_elements_in_valuation_subring O t → ∃ u, X.Le O m f u
def unit_valuation_bound_exists (t : Fin r → X.K) (m : ℕ) (f : X.K) : Prop :=
  ∀ O, n_residue_valuation_subring n O → rationals_and_elements_in_valuation_subring O t → ∃ u, (∀ i, O.valuation (u i) = 1) ∧ X.Le O m f u
def valuation_height_bounds_2 (O : ValuationSubring X.K) (e : ℕ) (f : X.K) : Prop :=
  ∀ B, 1 ≤ B → (∀ l, O.valuation (X.τ l) ≤ B) → O.valuation f ≤ B ^ e
def relaxed_valuation_bound (O : ValuationSubring X.K) (L m : ℕ) (f : X.K) : Prop := ∃ u, (∀ i, O.valuation (u i) = 1) ∧
  (X.Le O m f u ∨ ∃ π, O.valuation π < 1 ∧ π ^ L * multiplicity_limsup X.D u ≠ 0 ∧ X.valuation_height_bounds_2 O (2 * n) (π ^ L * multiplicity_limsup X.D u)⁻¹)
def denominator_clearing_pair_valuation_construction (s : ℕ) (b : X.K) (S : Set X.K) : Prop :=
  ∃ O l, valuation_subring_specialization s X.τ O ∧ bounded_dependence_with_constant s X.τ l ∧ b * l ∉ O ∧ ∀ f ∈ S, f * l ∈ O
end transcendence_cone_data

structure noether_normalization_data {n : ℕ} (B : transcendence_cone_data n) : Type 1 where
  Y : transcendence_cone_data n
  ι : B.K →+* Y.K
  map : ι ∘ B.τ = Y.τ
  r : ℕ
  t : Fin r → Y.K
  a : Y.K

structure cone_cover_data (n : ℕ) : Type 1 where
  B : transcendence_cone_data n
  N : ℕ
  y : Fin N → B.K
  m : ℕ
  log : Set (noether_normalization_data B)
  reg : Set (noether_normalization_data B)
  one : ∃ i, y i = 1
  basis : ∀ l, ∃ i, y i = B.τ l
  sub : reg ⊆ log
  nonempty : reg.Nonempty
  ne : ∀ C ∈ log, C.a ≠ 0
  cover : ∀ O : ValuationSubring B.K, (∀ q : ℚ, (q : B.K) ∈ O) → ∃ C ∈ log, ∃ O', rationals_and_elements_in_valuation_subring O' C.t ∧ O'.comap C.ι = O

namespace cone_cover_data
variable {n : ℕ} (P : cone_cover_data n)

def size_bound_class (s : ℕ) : Prop := has_rational_expansion s P.B.τ ∧ P.B.good_tuple_structure_truncated_gauge_approximation s P.y ∧ P.m ≤ s ∧
  ∀ C ∈ P.log, has_rational_expansion s C.Y.τ ∧ C.Y.good_tuple_structure_truncated_gauge_approximation s C.t ∧ bounded_dependence_with_constant s C.Y.τ C.a
def valid_transition (L : ℕ) (f : P.B.K) : Prop := (∀ C ∈ P.log, C.Y.cone_valuation_bounded_lift C.t (P.m * L) (C.a ^ L * C.ι f)) ∧
  ∀ C ∈ P.reg, C.Y.unit_valuation_bound_exists C.t (P.m * L) (C.a ^ L * C.ι f)
def combined_valuation_property (L : ℕ) (f : P.B.K) : Prop := ∀ i, (∀ C ∈ P.log, C.Y.cone_valuation_bounded_lift C.t P.m (C.a * C.ι (P.y i * f))) ∧
  ∀ C ∈ P.reg, ∀ O, rationals_and_elements_in_valuation_subring O C.t → C.Y.relaxed_valuation_bound O L P.m (C.a * C.ι (P.y i * f))
end cone_cover_data

def cone_universality_property : Prop := ∀ (n : ℕ) (Y : transcendence_cone_data n), (∀ (X : transcendence_cone_data n) (ι : X.K →+* Y.K), ι ∘ X.τ = Y.τ →
    (∀ j a, ι (X.D j a) = Y.D j (ι a)) ∧ (∀ u, ι (multiplicity_limsup X.D u) = multiplicity_limsup Y.D (ι ∘ u)) ∧
    (∀ s a, bounded_dependence_with_constant s Y.τ (ι a) ↔ bounded_dependence_with_constant s X.τ a) ∧ ∀ O, ∃ O' : ValuationSubring Y.K, O'.comap ι = O) ∧
  ∀ K : IntermediateField ℚ Y.K, (∀ l, Y.τ l ∈ K) → ∃ (X : transcendence_cone_data n) (ι : X.K →+* Y.K), ι ∘ X.τ = Y.τ ∧ Set.range ι = K

def cone_valuation_subring_property_cone_fundamental_theory_2 : Prop := ∀ (n : ℕ) (X : transcendence_cone_data n) (O : ValuationSubring X.K),
  (∀ q : MvPolynomial (Fin n) ℚ, Prime q → rationals_and_elements_in_valuation_subring O X.τ → O.valuation (aeval X.τ q) < 1 →
    (∀ c : MvPolynomial (Fin n) ℚ, ¬ q ∣ c → O.valuation (aeval X.τ c) = 1) →
      n_residue_valuation_subring n O ∧ ∀ u, aeval X.τ q * multiplicity_limsup X.D u ∈ O) ∧
  (∀ l, inverse_update_valuation_condition X.τ l O → n_residue_valuation_subring n O ∧ ∀ u, multiplicity_limsup X.D u ∈ O) ∧
  ∀ π ≠ (0 : X.K), n_residue_valuation_subring n O → O.valuation π < 1 →
    ∃ u₀, (∀ i, O.valuation (u₀ i) = 1) ∧ ∀ u, X.Le O 1 (π * multiplicity_limsup X.D u) u₀

def cone_inductive_step : Prop := ∀ (n e : ℕ) (P : cone_cover_data n) (b Δ : P.B.K), P.combined_valuation_property (e + 2 * n * P.m + 1) b →
  (∀ C ∈ P.log, ∀ O, rationals_and_elements_in_valuation_subring O C.t → C.Y.valuation_height_bounds_2 O e (C.ι Δ) ∧ C.Y.valuation_height_bounds_2 O e (C.a * C.ι (Δ * b))) →
    P.valid_transition (e + 2 * n * P.m + 1) (b ^ (e + 2 * n * P.m + 1) * Δ)

variable (G : ℕ → ℕ)

def cone_generating_tuple_property : Prop := ∀ (n : ℕ) (X : transcendence_cone_data n), (∃ s, has_rational_expansion s X.τ) ∧ ∀ s, has_rational_expansion s X.τ →
  ∃ (d : ℕ) (y : Fin (d + 2) → X.K) (T : Fin n → Fin (d + 2)), Function.Injective y ∧ y 0 = 0 ∧ y 1 = 1 ∧ gen y = ⊤ ∧
    y ∘ T = X.τ ∧ X.good_tuple_structure_truncated_gauge_approximation (2 * s + 2) y

def cone_integral_closure_property : Prop := ∀ (s n : ℕ) (X : transcendence_cone_data n), has_rational_expansion s X.τ →
  (∃ H : MvPolynomial (Fin n) ℤ, H ≠ 0 ∧ main_estimates_and_descent (G s) H ∧ ∀ O : ValuationSubring X.K, rationals_and_elements_in_valuation_subring O X.τ →
    O.valuation (aeval X.τ H) = 1 → ∀ x, IsIntegral (ring X.τ) x → ∀ j, X.D j x ∈ O) ∧
  (∃ (N : ℕ) (e : Fin N → X.K), X.good_tuple_structure_truncated_gauge_approximation (G s) e ∧
    ∀ x, IsIntegral (ring X.τ) x → (∀ l O, inverse_update_valuation_condition X.τ l O → x / X.τ l ^ s ∈ O) → x ∈ matrix_image e) ∧
  ∀ (N : ℕ) (w : Fin N → X.K) (O : ValuationSubring X.K), X.good_tuple_structure_truncated_gauge_approximation s w →
    ((∀ i, X.τ i ∈ gen w) → rationals_and_elements_in_valuation_subring O w → ∀ φ ∉ O, ∃ O', valuation_subring_specialization (G s) X.τ O' ∧ rationals_and_elements_in_valuation_subring O' w ∧ φ ∉ O') ∧
    (valuation_subring_specialization s X.τ O → (∃ l, w l ∉ O) → ∃ a : Fin N → ℤ, a ≠ 0 ∧ (∀ i, (a i).natAbs ≤ 2 ^ G s) ∧
      ∀ c : Fin N → ℚ, ∑ i, c i • w i ∈ O → ∑ i, c i * a i = 0)

def cone_polynomial_divisibility : Prop := ∀ s n : ℕ, n ≤ s → ∃ H : MvPolynomial (Fin n) ℤ, H ≠ 0 ∧ main_estimates_and_descent (G s) H ∧
  (∀ c : MvPolynomial (Fin n) ℤ, c ≠ 0 → main_estimates_and_descent s c → ∃ c', main_estimates_and_descent (G s) c' ∧ H = c * c') ∧
    ∀ (X : transcendence_cone_data n) (O : ValuationSubring X.K) (x : X.K), bounded_dependence_with_constant s X.τ x → X.valuation_height_bounds_2 O (G s) (aeval X.τ H * x)

def cone_transfer_property_cone_fundamental_theory : Prop :=
  ∀ (s n : ℕ) (X Y : transcendence_cone_data n) (ι : X.K →+* Y.K), ι ∘ X.τ = Y.τ → has_rational_expansion s Y.τ → has_rational_expansion (G s) X.τ

def cone_span_membership : Prop := ∀ (s n : ℕ) (P : cone_cover_data n), P.size_bound_class s → ∃ (N : ℕ) (e : Fin N → P.B.K), P.B.good_tuple_structure_truncated_gauge_approximation (G s) e ∧
  ∀ f, P.valid_transition 1 f → f ∈ matrix_image e

def cone_le_condition_lift : Prop := ∀ (s n m N r : ℕ) (X : transcendence_cone_data n) (e : Fin N → X.K) (t : Fin r → X.K), has_rational_expansion s X.τ → X.good_tuple_structure_truncated_gauge_approximation s e →
  X.good_tuple_structure_truncated_gauge_approximation s t → m ≤ s → ∀ f ∈ matrix_image e, X.cone_valuation_bounded_lift t m f → ∀ O, rationals_and_elements_in_valuation_subring O t → ∃ u, X.good_tuple_structure_truncated_gauge_approximation (G s) u ∧ X.Le O m f u

def cone_negative_le_condition : Prop := ∀ (s n m N r : ℕ) (X : transcendence_cone_data n) (e : Fin N → X.K) (t : Fin r → X.K) (b : X.K), has_rational_expansion s X.τ →
  X.good_tuple_structure_truncated_gauge_approximation s e → X.good_tuple_structure_truncated_gauge_approximation s t → m ≤ s → ¬ X.cone_valuation_bounded_lift t m b → X.denominator_clearing_pair_valuation_construction (G s) b {f | f ∈ matrix_image e ∧ X.cone_valuation_bounded_lift t m f}

def cone_trichotomy_property : Prop := ∀ (s n m r : ℕ) (X : transcendence_cone_data n) (t : Fin r → X.K) (b : X.K) (O : ValuationSubring X.K)
  (u : Fin n → X.K), has_rational_expansion s X.τ → X.good_tuple_structure_truncated_gauge_approximation s t → m ≤ s → bounded_dependence_with_constant s X.τ b → rationals_and_elements_in_valuation_subring O t → X.good_tuple_structure_truncated_gauge_approximation s u →
  (∀ i, O.valuation (u i) = 1) → multiplicity_limsup X.D u ≠ 0 → X.Le O m b u ∨ (∃ u', X.good_tuple_structure_truncated_gauge_approximation (G s) u' ∧
    (∀ i, O.valuation (u' i) = 1) ∧ O.valuation (multiplicity_limsup X.D u) < O.valuation (multiplicity_limsup X.D u')) ∨
      X.denominator_clearing_pair_valuation_construction (G s) b {f | X.unit_valuation_bound_exists t m f}

def cone_dichotomy_property : Prop := ∀ (s n L m r : ℕ) (X : transcendence_cone_data n) (t : Fin r → X.K) (b : X.K) (O : ValuationSubring X.K),
  has_rational_expansion s X.τ → X.good_tuple_structure_truncated_gauge_approximation s t → L ≤ s → m ≤ s → bounded_dependence_with_constant s X.τ b → rationals_and_elements_in_valuation_subring O t →
    X.relaxed_valuation_bound O L m b ∨ X.denominator_clearing_pair_valuation_construction (G s) b {f | X.unit_valuation_bound_exists t m f}

def cone_replacement_property : Prop := ∀ (s n L N : ℕ) (P : cone_cover_data n) (e : Fin (N + 1) → P.B.K), P.size_bound_class s → P.B.good_tuple_structure_truncated_gauge_approximation s e → L ≤ s →
  (∃ l, ¬ P.combined_valuation_property L (e l)) → ∃ e' : Fin N → P.B.K, P.B.good_tuple_structure_truncated_gauge_approximation (G s) e' ∧ (∀ i, e' i ∈ matrix_image e) ∧
    ∀ f ∈ matrix_image e, (∀ i, P.valid_transition 1 (P.y i * f)) → f ∈ matrix_image e'

def cone_nonzero_element_existence : Prop := ∀ (s n L N : ℕ) (P : cone_cover_data n) (e : Fin N → P.B.K), P.size_bound_class s → P.B.good_tuple_structure_truncated_gauge_approximation s e → L ≤ s →
  ∀ f ∈ matrix_image e, f ≠ 0 → (∀ i, P.valid_transition 1 (P.y i * f)) → ∃ b ∈ matrix_image e, b ≠ 0 ∧ bounded_dependence_with_constant (G s) P.B.τ b ∧ P.combined_valuation_property L b

def cone_key_existence_property : Prop := ∀ (s n : ℕ) (P : cone_cover_data n) (f : P.B.K), P.size_bound_class s → f ≠ 0 → (∀ i, P.valid_transition 1 (P.y i * f)) →
  ∃ (L : ℕ) (F : P.B.K), 0 < L ∧ L ≤ G s ∧ F ≠ 0 ∧ bounded_dependence_with_constant (G s) P.B.τ F ∧ P.valid_transition L F

def cone_implication_chain_1 : Prop := derivation_logarithmic_matrix.existence_dual_derivations → derivation_logarithmic_matrix.derivation_uniqueness_from_basis_derivation_logarithmic_matrix_3 → cone_universality_property
def cone_implication_chain_2 : Prop := cone_generating_tuple_property → prime_valuation_integrality_lift_preservation_main_theorems_2 → small_element_factorization → cone_valuation_subring_property_cone_fundamental_theory_2
def cone_main_implication_cone_fundamental_theory_4 : Prop := cone_valuation_subring_property_cone_fundamental_theory_2 → cone_inductive_step
def cone_lift_transfer_1 : Prop := cone_generating_tuple_property → ∀ G G', Lift G G' → integral_element_polynomial G → tuple_membership_characterization G → valuation_ring_extension_2 G → main_sieve_estimate G →
  cone_integral_closure_property G'
def cone_lift_transfer_2 : Prop := ∀ G G', Lift G G' → cone_polynomial_divisibility G'
def cone_lift_transfer_3 : Prop := cone_universality_property → ∀ G G', Lift G G' → size_bound_class.entropy_admissibility G → existence_monic_witness G → cone_transfer_property_cone_fundamental_theory G'
def cone_lift_transfer_4 : Prop := derivation_logarithmic_matrix.valuation_construction_from_transcendence_basis_derivation_logarithmic_matrix_3 → cone_universality_property → cone_valuation_subring_property_cone_fundamental_theory_2 → ∀ G G', Lift G G' → size_bound_class.entropy_admissibility G →
  cone_integral_closure_property G → cone_polynomial_divisibility G → cone_span_membership G'
def cone_lift_transfer_5 : Prop := ∀ G G', Lift G G' → size_bound_class.entropy_admissibility G → finite_coefficients_bound G → cone_integral_closure_property G → cone_le_condition_lift G → cone_negative_le_condition G'
def cone_lift_transfer_6 : Prop := jacobian_factorization_lift_preservation_main_theorems → derivation_subring_existence_lift_preservation_main_theorems → ∀ G G', Lift G G' → size_bound_class.entropy_admissibility G → matroid_extension G → filter_structure_shift_lift_convexity G → cone_trichotomy_property G'
def cone_lift_transfer_7 : Prop := ∀ G G', level_relation 1 G G' → cone_trichotomy_property G → cone_dichotomy_property G'
def height_power_bounds : Prop := cone_universality_property → ∀ G G', Lift G G' → size_bound_class.entropy_admissibility G → cone_integral_closure_property G → cone_negative_le_condition G → cone_dichotomy_property G →
  cone_replacement_property G'
def cone_lift_transfer_9 : Prop := ∀ G G', level_relation 1 G G' → cone_replacement_property G → cone_nonzero_element_existence G'
def cone_lift_transfer_10 : Prop := cone_universality_property → cone_inductive_step → ∀ G G', Lift G G' → size_bound_class.entropy_admissibility G → cone_polynomial_divisibility G → cone_span_membership G →
  cone_nonzero_element_existence G → cone_key_existence_property G'

end bounded_height_framework.height_bound_conjectures_2.Cone
