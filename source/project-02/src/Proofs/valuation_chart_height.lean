import Proofs.valuation_subring_cover

noncomputable section

open MvPolynomial bounded_height_framework.V.extended_scheme_height_properties NumberField Module Height
open scoped ENNReal

namespace bounded_height_framework.height_valuation_transfer

variable {L K : Type} [Field L] [Field K] [Algebra L K]

def smooth_locus_def (X : auxiliary_polynomial_system_height_bound_transcendence L K) : Prop := ∀ b, Algebra.Smooth L (X.local_deriv_bound b)

def is_valuation_ring_of_chart (X : auxiliary_polynomial_system_height_bound_transcendence L K) (O : ValuationSubring K) : Prop := O ≠ ⊤ ∧ ∃ b q, (O : Set K) = X.stalk_image_subring b q

def is_uniformizer_height_valuation_transfer (O : ValuationSubring K) (π : K) : Prop :=
  π ≠ 0 ∧ ∀ a, O.valuation a < 1 ↔ O.valuation a ≤ O.valuation π

def ramified_extension_of_valuation (E : IntermediateField L K) (O : ValuationSubring K) (D : ValuationSubring E) (e : ℕ) : Prop :=
  O.comap (algebraMap E K) = D ∧
    ∃ (π : K) (u : E), is_uniformizer_height_valuation_transfer O π ∧ is_uniformizer_height_valuation_transfer D u ∧ O.valuation (u : K) = O.valuation π ^ e

def valuation_invariant_height_valuation_transfer (X : auxiliary_polynomial_system_height_bound_transcendence L K) (μ : ValuationSubring K → ℝ≥0∞) (E : IntermediateField L K)
    (D : ValuationSubring E) : ℝ≥0∞ := ⨅ (O) (e : ℕ) (_ : is_valuation_ring_of_chart X O ∧ ramified_extension_of_valuation E O D e), e * μ O

def has_good_reduction_property (Y : auxiliary_polynomial_system_height_bound_transcendence L K) (μ : ValuationSubring K → ℝ≥0∞) {p m : ℕ} (ω : tensor_exterior_power L K p m) : Prop :=
  ∀ D, is_valuation_ring_of_chart Y D →
    ∃ (u : K) (a : ℕ), is_uniformizer_height_valuation_transfer D u ∧ a + m / μ D ≤ m ∧ is_expressible_over_set L p m (D : Set K) (u ^ a • ω)

def adjoin_is_algebraic_valuation_implication_chain_2 (Y : auxiliary_polynomial_system_height_bound_transcendence L K) (μ : ValuationSubring K → ℝ≥0∞) (p : ℕ) : Prop :=
  ∃ (m : ℕ) (ω : Fin (p + 1) → tensor_exterior_power L K p m), is_proportional_family L p m ω ∧ ∀ i, has_good_reduction_property Y μ (ω i)

def chart_compatibility_height_valuation_transfer {E : IntermediateField L K} (X : auxiliary_polynomial_system_height_bound_transcendence L K) (Y : auxiliary_polynomial_system_height_bound_transcendence L E) : Prop :=
  ∀ b q, ∃ c, ∀ i, ((Y.x i / Y.x c : E) : K) ∈ X.stalk_image_subring b q

def is_algebraically_closed_in (E : IntermediateField L K) : Prop := ∀ x : K, IsAlgebraic E x → x ∈ E

def has_good_reduction_invariant (E : IntermediateField L K) : Prop := Nonempty (auxiliary_polynomial_system_height_bound_transcendence L E) ∧ ∃ p, 0 < p ∧ has_transcendence_basis L E p ∧
  ∀ (X : auxiliary_polynomial_system_height_bound_transcendence L K) (Y : auxiliary_polynomial_system_height_bound_transcendence L E), smooth_locus_def X → smooth_locus_def Y → chart_compatibility_height_valuation_transfer X Y → adjoin_is_algebraic_valuation_implication_chain_2 Y (valuation_invariant_height_valuation_transfer X 1 E) p

variable (L K) in
def no_good_reduction_for_closed : Prop := ∀ E : IntermediateField L K, is_algebraically_closed_in E → ¬ has_good_reduction_invariant E

def span_closed (R : Set K) {ι : Type} [Fintype ι] (z : ι → K) : Set K :=
  {w | ∃ c : ι → K, (∀ i, c i ∈ R) ∧ w = ∑ i, c i * z i}

def localization_set (X : auxiliary_polynomial_system_height_bound_transcendence L K) (b : Fin (X.M + 1)) (q : PrimeSpectrum (X.local_deriv_bound b)) : Set K :=
  {w | ∃ s a : X.local_deriv_bound b, s ∉ q.asIdeal ∧ a ∈ q.asIdeal ∧ (s : K) * w = a}

structure delta_structure (X : auxiliary_polynomial_system_height_bound_transcendence L K) where
  count : ℕ
  size : ℕ
  eqn : Fin count → Fin size → MvPolynomial (Fin (X.M + 1)) L
  deg : Fin count → ℕ
  level : ℕ
  weight : Fin count → ℕ
  system_positive_at_index : 0 < level
  homogeneous : ∀ j l, (eqn j l).IsHomogeneous (deg j)
  proper : ∀ j, ∃ l, aeval X.x (eqn j l) ≠ 0

variable (L) in
def omega_tprod {p : ℕ} (m : ℕ) (τ : Fin p → K) (f : K) : tensor_exterior_power L K p m :=
  f • (PiTensorProduct.tprod K fun _ => kaehler_differential_wedge L p τ : tensor_exterior_power L K p m)

def is_special_point_height_valuation_transfer (X : auxiliary_polynomial_system_height_bound_transcendence L K) (y : Fin (X.M + 1) → L) : Prop :=
  y ≠ 0 ∧ ∀ (G : MvPolynomial (Fin (X.M + 1)) L) (e : ℕ), G.IsHomogeneous e → aeval X.x G = 0 → aeval y G = 0

variable {X : auxiliary_polynomial_system_height_bound_transcendence L K} (Δ : delta_structure X)

def eqn_poly (b : Fin (X.M + 1)) (j : Fin Δ.count) (l : Fin Δ.size) : K := aeval X.x (Δ.eqn j l) / X.x b ^ Δ.deg j

structure local_solution_data_height_valuation_transfer (b : Fin (X.M + 1)) (q : PrimeSpectrum (X.local_deriv_bound b)) {n : ℕ} (z : Fin n → K)
    (ι : Fin Δ.count → Option (Fin n)) : Prop where
  parameters : span_closed (X.stalk_image_subring b q) z = localization_set X b q
  distinct : ∀ j j' i, ι j = some i → ι j' = some i → j = j'
  ideal : ∀ j, span_closed (X.stalk_image_subring b q) (eqn_poly Δ b j) = span_closed (X.stalk_image_subring b q) ![(ι j).elim 1 z]

def admissible_system (n : ℕ) : Prop := has_transcendence_basis L K n ∧ smooth_locus_def X ∧ (∀ j, Δ.weight j ≤ Δ.level) ∧
  ∀ b (q : PrimeSpectrum (X.local_deriv_bound b)), q.asIdeal.IsMaximal → ∃ (z : Fin n → K) (ι : _), local_solution_data_height_valuation_transfer Δ b q z ι

def valuation_bound_height_valuation_transfer (O : ValuationSubring K) : ℝ≥0∞ := 1 ⊔ ⨆ (j) (_ : ∃ b, (∀ i, X.x i / X.x b ∈ O) ∧
  ∀ l, O.valuation (eqn_poly Δ b j l) < 1), (Δ.level : ℝ≥0∞) / Δ.weight j

def has_dense_specialization (E : IntermediateField L K) : Prop := Nonempty (auxiliary_polynomial_system_height_bound_transcendence L E) ∧ ∃ p, 0 < p ∧ has_transcendence_basis L E p ∧
  ∀ Y : auxiliary_polynomial_system_height_bound_transcendence L E, smooth_locus_def Y → adjoin_is_algebraic_valuation_implication_chain_2 Y (valuation_invariant_height_valuation_transfer X (valuation_bound_height_valuation_transfer Δ) E) p

def no_dense_specialization : Prop := ∀ E : IntermediateField L K, is_algebraically_closed_in E → ¬ has_dense_specialization Δ E

def tensor_representable_in_set (R : Set K) {n p m : ℕ} (z : Fin n → K) (ι : Fin Δ.count → Option (Fin n)) (ω : tensor_exterior_power L K p m) :
    Prop := ∃ c : (Fin m → Fin p → Fin n) → K, (∀ J, c J ∈ R) ∧ ω = ∑ J, (c J / ∏ j, (ι j).elim 1 fun i =>
      z i ^ (Fintype.card {a : Fin m × Fin p // J a.1 a.2 = i} * (Δ.level - Δ.weight j) / Δ.level)) •
        (PiTensorProduct.tprod K fun e => kaehler_differential_wedge L p (z ∘ J e) : tensor_exterior_power L K p m)

def joint_solvability_condition (n : ℕ) {p : ℕ} (m : ℕ) (τ : Fin p → K) (f : Fin (p + 1) → K) : Prop := 0 < p ∧
  is_proportional_family L p m (fun i => omega_tprod L m τ (f i)) ∧ ∀ i b (q : PrimeSpectrum (X.local_deriv_bound b)), q.asIdeal.IsMaximal →
    ∃ (z : Fin n → K) (ι : _), local_solution_data_height_valuation_transfer Δ b q z ι ∧ tensor_representable_in_set Δ (X.stalk_image_subring b q) z ι (omega_tprod L m τ (f i))

variable {F : Type} [Field F] [Algebra F L]

def number_field_solution_bound_height_valuation_transfer [NumberField F] (S : Finset (FinitePlace F)) (y : Fin (X.M + 1) → F) : Prop :=
  is_special_point_height_valuation_transfer X (algebraMap F L ∘ y) ∧ ∃ a : Fin Δ.count → Fin Δ.size → F,
    (∀ j l, algebraMap F L (a j l) = aeval (algebraMap F L ∘ y) (Δ.eqn j l)) ∧ ∀ w ∉ S, ∀ j,
      1 ≤ (⨆ l, w (a j l)) / (⨆ b, w (y b)) ^ Δ.deg j ∨ ((⨆ l, w (a j l)) / (⨆ b, w (y b)) ^ Δ.deg j) ^ Δ.weight j *
        (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) ^ Δ.level ≤ 1

def valuation_ring_solution_bound (T : Finset F) (y : Fin (X.M + 1) → F) : Prop :=
  is_special_point_height_valuation_transfer X (algebraMap F L ∘ y) ∧ ∃ a : Fin Δ.count → Fin Δ.size → F,
    (∀ j l, algebraMap F L (a j l) = aeval (algebraMap F L ∘ y) (Δ.eqn j l)) ∧ ∀ O : ValuationSubring F,
      (∀ c ∈ T, c ∈ O) → ∀ j b, y b ≠ 0 → (∀ i, y i / y b ∈ O) → (∃ l, 1 ≤ O.valuation (a j l / y b ^ Δ.deg j)) ∨
        ∃ x, O.valuation x < 1 ∧ ∀ l, O.valuation (a j l / y b ^ Δ.deg j) ^ Δ.weight j ≤ O.valuation x ^ Δ.level

variable (X) in
def IsDense (P : Set (Fin (X.M + 1) → F)) : Prop := ∀ (G : MvPolynomial (Fin (X.M + 1)) L) (e : ℕ), G.IsHomogeneous e →
  (∀ y ∈ P, aeval (algebraMap F L ∘ y) G = 0) → aeval X.x G = 0

variable (X) in
def specialization_exists {E : IntermediateField L K} (Y : auxiliary_polynomial_system_height_bound_transcendence L E) (y : Fin (X.M + 1) → F) (Q : Fin (Y.M + 1) → L) : Prop :=
  ∃ (e : ℕ) (q : Fin (Y.M + 1) → MvPolynomial (Fin (X.M + 1)) L) (c : K), ∀ i, (q i).IsHomogeneous e ∧
    aeval X.x (q i) = c * (Y.x i : K) ∧ aeval (algebraMap F L ∘ y) (q i) = Q i

variable (X) in
def finite_nonvanishing_specializations {E : IntermediateField L K} (Y : auxiliary_polynomial_system_height_bound_transcendence L E) (G : MvPolynomial (Fin (Y.M + 1)) L)
    (P : Set (Fin (X.M + 1) → F)) : Prop :=
  {Q : Projectivization L (Fin (Y.M + 1) → L) | aeval Q.rep G ≠ 0 ∧ ∃ y ∈ P, specialization_exists X Y y Q.rep}.Finite

def finite_scaled_specializations {N : ℕ} (G : MvPolynomial (Fin N) L) (P : Set (Fin N → F)) : Prop :=
  {Q : Projectivization L (Fin N → L) | aeval Q.rep G ≠ 0 ∧ ∃ y ∈ P, ∃ c : L, Q.rep = c • (algebraMap F L ∘ y)}.Finite

def main_density_implication : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (X : auxiliary_polynomial_system_height_bound_transcendence L K) (F : Type)
  [Field F] [CharZero F] [Algebra F L], (⊤ : IntermediateField ℚ F).FG →
    IsDense X {y : Fin (X.M + 1) → F | is_special_point_height_valuation_transfer X (algebraMap F L ∘ y)} → no_good_reduction_for_closed L K

def polynomial_witness_exists_height_valuation_transfer_3 : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (X : auxiliary_polynomial_system_height_bound_transcendence L K)
  (E : IntermediateField L K) (Y : auxiliary_polynomial_system_height_bound_transcendence L E), smooth_locus_def X → has_good_reduction_invariant E →
  ∃ (G : MvPolynomial (Fin (Y.M + 1)) L) (g : ℕ), G.IsHomogeneous g ∧ aeval Y.x G ≠ 0 ∧
    ∀ (F : Type) [Field F] [CharZero F] [Algebra F L], (⊤ : IntermediateField ℚ F).FG →
      finite_nonvanishing_specializations X Y G {y : Fin (X.M + 1) → F | is_special_point_height_valuation_transfer X (algebraMap F L ∘ y)}

def admissible_implies_no_dense_specialization_height_valuation_transfer_3 : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (X : auxiliary_polynomial_system_height_bound_transcendence L K)
  (Δ : delta_structure X) (n : ℕ), admissible_system Δ n →
  (∀ (F : Type) [Field F] [NumberField F] [Algebra F L] (S : Finset (FinitePlace F)),
    IsDense X {y | number_field_solution_bound_height_valuation_transfer Δ S y} → no_dense_specialization Δ) ∧
  ∀ (F : Type) [Field F] [CharZero F] [Algebra F L] (T : Finset F), (⊤ : IntermediateField ℚ F).FG →
    IsDense X {y | valuation_ring_solution_bound Δ T y} → no_dense_specialization Δ

def auxiliary_height_bound_for_subvariety : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (X : auxiliary_polynomial_system_height_bound_transcendence L K)
  (Δ : delta_structure X) (n : ℕ) (E : IntermediateField L K) (Y : auxiliary_polynomial_system_height_bound_transcendence L E), admissible_system Δ n → has_dense_specialization Δ E →
  ∃ (G : MvPolynomial (Fin (Y.M + 1)) L) (g : ℕ), G.IsHomogeneous g ∧ aeval Y.x G ≠ 0 ∧
    (∀ (F : Type) [Field F] [NumberField F] [Algebra F L] (S : Finset (FinitePlace F)),
      finite_nonvanishing_specializations X Y G {y | number_field_solution_bound_height_valuation_transfer Δ S y}) ∧
    ∀ (F : Type) [Field F] [CharZero F] [Algebra F L] (T : Finset F), (⊤ : IntermediateField ℚ F).FG →
      finite_nonvanishing_specializations X Y G {y | valuation_ring_solution_bound Δ T y}

def auxiliary_height_bound_for_variety : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (X : auxiliary_polynomial_system_height_bound_transcendence L K)
  (Δ : delta_structure X) (n : ℕ), 0 < n → admissible_system Δ n → adjoin_is_algebraic_valuation_implication_chain_2 X (valuation_bound_height_valuation_transfer Δ) n →
  ∃ (G : MvPolynomial (Fin (X.M + 1)) L) (g : ℕ), G.IsHomogeneous g ∧ aeval X.x G ≠ 0 ∧
    (∀ (F : Type) [Field F] [NumberField F] [Algebra F L] (S : Finset (FinitePlace F)),
      finite_scaled_specializations G {y | number_field_solution_bound_height_valuation_transfer Δ S y}) ∧
    ∀ (F : Type) [Field F] [CharZero F] [Algebra F L] (T : Finset F), (⊤ : IntermediateField ℚ F).FG →
      finite_scaled_specializations G {y | valuation_ring_solution_bound Δ T y}

def auxiliary_height_bound_with_finite_set : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Algebra.IsAlgebraic ℚ L] [Field K] [Algebra L K]
  (X : auxiliary_polynomial_system_height_bound_transcendence L K) (Δ : delta_structure X) (n : ℕ) (E : IntermediateField L K) (Y : auxiliary_polynomial_system_height_bound_transcendence L E), admissible_system Δ n →
  has_dense_specialization Δ E → ∃ (G : MvPolynomial (Fin (Y.M + 1)) L) (g : ℕ) (A : Finset L), G.IsHomogeneous g ∧
    aeval Y.x G ≠ 0 ∧ ∀ d, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] [Algebra F L], finrank ℚ F = d →
      (∀ a ∈ A, a ∈ Set.range (algebraMap F L)) → ∀ (S : Finset (FinitePlace F)) y (Q : Fin (Y.M + 1) → F),
        number_field_solution_bound_height_valuation_transfer Δ S y → specialization_exists X Y y (algebraMap F L ∘ Q) → aeval (algebraMap F L ∘ Q) G ≠ 0 → logHeight Q ≤
          C * (1 + Real.log |(discr F : ℝ)| + ∑ w ∈ S, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal))

def characterization_of_diophantine_condition : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (X : auxiliary_polynomial_system_height_bound_transcendence L K)
  (Δ : delta_structure X) (n : ℕ), admissible_system Δ n →
  (no_dense_specialization Δ ↔ ¬ ∃ (p m : ℕ) (τ : Fin p → K) (f : _), joint_solvability_condition Δ n m τ f) ∧
  ∀ (E : IntermediateField L K) (p : ℕ), Nonempty (auxiliary_polynomial_system_height_bound_transcendence L E) → has_transcendence_basis L E p → (has_dense_specialization Δ E ↔
    ∃ (m : ℕ) (τ : Fin p → E) (f : Fin (p + 1) → E), joint_solvability_condition Δ n m (fun i => (τ i : K)) fun i => (f i : K))

def field_pair_property_characterization : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K],
  Nonempty (auxiliary_polynomial_system_height_bound_transcendence L K) → (no_good_reduction_for_closed L K ↔ ¬ ∃ (p m : ℕ) (τ : Fin p → K) (f : Fin (p + 1) → K), 0 < p ∧
    is_proportional_family L p m (fun i => omega_tprod L m τ (f i)) ∧ ∀ i (O : ValuationSubring K),
      (∀ a : L, algebraMap L K a ∈ O) → is_expressible_over_set L p m (O : Set K) (omega_tprod L m τ (f i))) ∧
    (no_good_reduction_for_closed L K ↔ ∀ E : IntermediateField L K, ¬ has_good_reduction_invariant E)

end bounded_height_framework.height_valuation_transfer
