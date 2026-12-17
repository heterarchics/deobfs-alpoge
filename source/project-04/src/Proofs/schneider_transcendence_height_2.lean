import Proofs.valuation_subring_cover
import Proofs.transcendence_wronskian_heights

noncomputable section

open MvPolynomial bounded_height_framework.V bounded_height_framework.V.extended_scheme_height_properties NumberField Module

namespace bounded_height_framework.schneider_transcendence_height

variable {k K : Type} [Field k] [Field K] [Algebra k K]

variable (k) in
def curried_module {p : ℕ} (m : ℕ) (τ : Fin p → K) (f : K) : tensor_exterior_power k K p m :=
  f • (PiTensorProduct.tprod K fun _ => kaehler_differential_wedge k p τ : tensor_exterior_power k K p m)

variable (k K) in
def no_valuation_bound_exists : Prop := ¬ ∃ (p m : ℕ) (τ : Fin p → K) (f : Fin (p + 1) → K), 0 < p ∧
  is_proportional_family k p m (fun i => curried_module k m τ (f i)) ∧ ∀ i (O : ValuationSubring K),
    (∀ a : k, algebraMap k K a ∈ O) → is_expressible_over_set k p m (O : Set K) (curried_module k m τ (f i))

def valuation_bound_for_all_extensions_schneider_transcendence_height_3 : Prop := ∀ (k : Type) [Field k] [NumberField k] (V : projective_scheme_data k) (F : Type) [Field F]
  [NumberField F] [Algebra k F], ¬ V.has_nullstellary_property F → no_valuation_bound_exists k V.function_field_adjoin

structure delta_structure (Y : presentation_data_descent_data_frobenius_lifting k K) where
  count : ℕ
  size : ℕ
  eqn : Fin count → Fin size → MvPolynomial (Fin (Y.M + 1)) k
  deg : Fin count → ℕ
  level : ℕ
  weight : Fin count → ℕ
  pos_zero_two_g : 0 < level
  homogeneous : ∀ j l, (eqn j l).IsHomogeneous (deg j)
  proper : ∀ j, ∃ l, aeval Y.x (eqn j l) ≠ 0

namespace delta_structure
variable {Y : presentation_data_descent_data_frobenius_lifting k K} (Δ : delta_structure Y)

def delta_minimal_valuation_condition (O : ValuationSubring K) (j : Fin Δ.count) (z : K) : Prop := ∃ b l, (∀ i, Y.x i / Y.x b ∈ O) ∧
  O.valuation z = O.valuation (aeval Y.x (Δ.eqn j l) / Y.x b ^ Δ.deg j) ∧
    ∀ l', O.valuation (aeval Y.x (Δ.eqn j l')) ≤ O.valuation (aeval Y.x (Δ.eqn j l))

def delta_decomposition_property {p m : ℕ} (O : ValuationSubring K) (ω : tensor_exterior_power k K p m) : Prop :=
  ∃ (t : ℕ) (c : Fin t → K) (z : Fin t → Fin m → Fin p → K) (approximation_step_frobenius_approximation_convergence : Fin t → Fin m → Fin p → Option (Fin Δ.count)),
    (∀ a e i, (approximation_step_frobenius_approximation_convergence a e i).elim (O.valuation (z a e i) = 1) fun j => Δ.delta_minimal_valuation_condition O j (z a e i) ∨
      (Δ.weight j = 0 ∧ ∃ x, Δ.delta_minimal_valuation_condition O j x ∧ O.valuation x < 1)) ∧
    (∀ a, O.valuation (c a) ^ Δ.level ≤ ∏ e, ∏ i, O.valuation (z a e i) ^ (approximation_step_frobenius_approximation_convergence a e i).elim 0 Δ.weight) ∧
      ω = ∑ a, (c a / ∏ e, ∏ i, z a e i) • (PiTensorProduct.tprod K fun e => kaehler_differential_wedge k p (z a e) : tensor_exterior_power k K p m)

def delta_solution_property {p : ℕ} (m : ℕ) (τ : Fin p → K) (f : Fin (p + 1) → K) : Prop := 0 < p ∧
  is_proportional_family k p m (fun i => curried_module k m τ (f i)) ∧
    ∀ i (O : ValuationSubring K), (∀ a : k, algebraMap k K a ∈ O) → Δ.delta_decomposition_property O (curried_module k m τ (f i))

def height_bound_condition_delta_valuation_conditions {F : Type} [Field F] [NumberField F] [Algebra k F] (y : Fin (Y.M + 1) → F) (w : FinitePlace F) : Prop :=
  ∃ j, (⨆ l, w (aeval y (Δ.eqn j l))) / (⨆ b, w (y b)) ^ Δ.deg j < 1 ∧
    1 < ((⨆ l, w (aeval y (Δ.eqn j l))) / (⨆ b, w (y b)) ^ Δ.deg j) ^ Δ.weight j *
      (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) ^ Δ.level

def restricted_log_sum {F : Type} [Field F] [NumberField F] [Algebra k F] (y : Fin (Y.M + 1) → F) : ℝ :=
  ∑ᶠ (w : FinitePlace F) (_ : Δ.height_bound_condition_delta_valuation_conditions y w), Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)

end delta_structure

def specialization_property_schneider_transcendence_height (Y : presentation_data_descent_data_frobenius_lifting k K) {F : Type} [Field F] [Algebra k F] (y : Fin (Y.M + 1) → F) : Prop :=
  y ≠ 0 ∧ ∀ (G : MvPolynomial (Fin (Y.M + 1)) k) (e : ℕ), G.IsHomogeneous e → aeval Y.x G = 0 → aeval y G = 0

def main_height_inequality_schneider_transcendence_height_3 : Prop := ∀ (k K : Type) [Field k] [NumberField k] [Field K] [Algebra k K] (Y : presentation_data_descent_data_frobenius_lifting k K)
  (Δ : delta_structure Y) (p m e : ℕ) (τ : Fin p → K) (f : Fin (p + 1) → K) (q : Fin (p + 1) → MvPolynomial (Fin (Y.M + 1)) k)
  (c : K), Δ.delta_solution_property m τ f → (∀ i, (q i).IsHomogeneous e ∧ aeval Y.x (q i) = c * f i) → ∀ ε > (0 : ℝ),
    ∃ (G : MvPolynomial (Fin (Y.M + 1)) k) (g : ℕ), G.IsHomogeneous g ∧ aeval Y.x G ≠ 0 ∧ ∀ d, ∃ C : ℝ,
      ∀ (F : Type) [Field F] [NumberField F] [Algebra k F], finrank ℚ F = d → ∀ y : Fin (Y.M + 1) → F, specialization_property_schneider_transcendence_height Y y →
        aeval y G ≠ 0 → Height.logHeight (fun i => aeval y (q i)) ≤
          (1 + ε) * m * Δ.restricted_log_sum y + C * (1 + Real.log |(discr F : ℝ)|)

def auxiliary_polynomial_existence_schneider_transcendence_height_3 : Prop := ∀ (k K : Type) [Field k] [NumberField k] [Field K] [Algebra k K] (Y : presentation_data_descent_data_frobenius_lifting k K)
  (Δ : delta_structure Y) (p m : ℕ) (τ : Fin p → K) (f : Fin (p + 1) → K), Δ.delta_solution_property m τ f →
    ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (S : Finset (FinitePlace F)),
      ∃ (G : MvPolynomial (Fin (Y.M + 1)) k) (g : ℕ), G.IsHomogeneous g ∧ aeval Y.x G ≠ 0 ∧
        ∀ y : Fin (Y.M + 1) → F, specialization_property_schneider_transcendence_height Y y → (∀ w, Δ.height_bound_condition_delta_valuation_conditions y w → w ∈ S) → aeval y G = 0

variable (k) in
def log_derivatives (y : K) : Ω[K⁄k] := y⁻¹ • KaehlerDifferential.D k K y

variable (k) in
def kahler_span (O : ValuationSubring K) (E : Set K) : Submodule O Ω[K⁄k] := Submodule.span O (log_derivatives k '' E)

variable (k) in
def extended_span (O : ValuationSubring K) (l : K → ℚ) (E : Set K) : Submodule O (Ω[K⁄k] × K) := Submodule.span O
  ((fun y => (log_derivatives k y, (l y : K))) '' (E \ {0}) ∪ (fun c => (0, c)) '' {c | O.valuation c < 1})

def valuation_function_property (O : ValuationSubring K) (l : K → ℚ) : Prop :=
  (∀ x y, x ≠ 0 → y ≠ 0 → l (x * y) = l x + l y) ∧ ∀ x, O.valuation x = 1 → l x = 0

def galois_invariant_kahler : Prop := ∀ (k K E : Type) [Field k] [CharZero k] [Field K] [Field E] [Algebra k K] [Algebra k E]
  [Algebra K E] [IsScalarTower k K E] [FiniteDimensional K E] [IsGalois K E] (O : ValuationSubring E),
  (∀ a : k, algebraMap k E a ∈ O) → ∀ y : E, (∀ σ : E ≃ₐ[K] E, (∀ x, σ x ∈ O ↔ x ∈ O) → σ y = y) →
    log_derivatives k y ∈ kahler_span k O (Set.range (algebraMap K E))

def galois_preserving_kahler : Prop := ∀ (k K E : Type) [Field k] [CharZero k] [Field K] [Field E] [Algebra k K] [Algebra k E]
  [Algebra K E] [IsScalarTower k K E] [FiniteDimensional K E] [IsGalois K E] (O : ValuationSubring E),
  (∀ a : k, algebraMap k E a ∈ O) → (∀ (σ : E ≃ₐ[K] E) x, σ x ∈ O ↔ x ∈ O) → ∀ y : E,
    log_derivatives k y ∈ kahler_span k O (Set.range (algebraMap K E))

def alg_closed_kahler_algebraic : Prop := ∀ (k L : Type) [Field k] [CharZero k] [Field L] [IsAlgClosed L] [Algebra k L]
  (O : ValuationSubring L) (E : IntermediateField k L) (y : L), (∀ a : k, algebraMap k L a ∈ O) → IsAlgebraic E y →
    log_derivatives k y ∈ kahler_span k O E

def alg_closed_extended_containment_schneider_transcendence_height : Prop := ∀ (k L : Type) [Field k] [CharZero k] [Field L] [IsAlgClosed L] [Algebra k L]
  (O : ValuationSubring L) (l : L → ℚ) (E : IntermediateField k L) (y : L), (∀ a : k, algebraMap k L a ∈ O) →
    valuation_function_property O l → y ≠ 0 → IsAlgebraic E y → (log_derivatives k y, (l y : L)) ∈ extended_span k O l E

variable (k) in
def projection_property_schneider_transcendence_height (O : ValuationSubring K) (l : K → ℚ) (E T : Set K) (r : (Ω[K⁄k] × K) →ₗ[K] Ω[K⁄k] × K) : Prop :=
  (∀ y ∈ E, ∀ c, r (KaehlerDifferential.D k K y, c) = (KaehlerDifferential.D k K y, c)) ∧
    ∀ z ∈ T, z ≠ 0 → r (log_derivatives k z, (l z : K)) ∈ extended_span k O l E

def transcendental_projection_existence : Prop := ∀ (k L : Type) [Field k] [CharZero k] [Field L] [Algebra k L] (O : ValuationSubring L)
  (l : L → ℚ) (E : IntermediateField k L) [IsAlgClosed E] (t : L) (T : Finset L), (∀ a : k, algebraMap k L a ∈ O) →
    valuation_function_property O l → Transcendental E t → (∀ z ∈ T, z ∈ IntermediateField.adjoin E {t}) → ∃ r, projection_property_schneider_transcendence_height k O l E T r

def alg_closed_projection_existence : Prop := ∀ (k L : Type) [Field k] [CharZero k] [Field L] [IsAlgClosed L] [Algebra k L]
  (O : ValuationSubring L) (l : L → ℚ) (E : IntermediateField k L) (T : Finset L), (∀ a : k, algebraMap k L a ∈ O) →
    valuation_function_property O l → ∃ r, projection_property_schneider_transcendence_height k O l E T r

def det_ratio_def {p : ℕ} (D : Fin p → Derivation k K K) (u : Fin p → K) : K := (Matrix.of fun a i => D a (u i) / u i).det

def ax_schneider_transcendence : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (O : ValuationSubring K)
  (E : IntermediateField k K) (p : ℕ) (τ : Fin p → E) (T : Finset K), (∀ a : k, algebraMap k K a ∈ O) →
  IsTranscendenceBasis k τ → ∃ (u : Fin p → K) (D : Fin p → Derivation k K K), (∀ i, u i ∈ E) ∧
    (∀ a i, D a (τ i) = if a = i then 1 else 0) ∧ det_ratio_def D u ≠ 0 ∧ ∀ z : Fin p → K, (∀ i, z i ∈ T) →
      O.valuation (det_ratio_def D z) ≤ O.valuation (det_ratio_def D u) ∧ ((∃ i, O.valuation (u i) ≠ 1) →
        (∀ i, O.valuation (z i) = 1) → O.valuation (det_ratio_def D z) < O.valuation (det_ratio_def D u))

def char_p_evaluation_identity : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (p : ℕ),
  (∀ τ : Fin p → K, kaehler_differential_wedge k p τ ≠ 0 → AlgebraicIndependent k τ) ∧ ∀ (m : ℕ) (D : Fin p → Derivation k K K),
    ∃ ev : tensor_exterior_power k K p m →ₗ[K] K, ∀ z : Fin m → Fin p → K,
      ev (PiTensorProduct.tprod K fun e => kaehler_differential_wedge k p (z e)) = ∏ e, (Matrix.of fun a i => D a (z e i)).det

def ax_finite_valuation_cover : Prop := ∀ (K ι : Type) [Field K] (A B : ι → Finset K),
  (∀ O : ValuationSubring K, ∃ i, (∀ a ∈ A i, a ∈ O) ∧ ∀ b ∈ B i, O.valuation b < 1) →
    ∃ s : Finset ι, ∀ O : ValuationSubring K, ∃ i ∈ s, (∀ a ∈ A i, a ∈ O) ∧ ∀ b ∈ B i, O.valuation b < 1

def ax_nonarchimedean_valuation_subring : Prop := ∀ (K F : Type) [Field K] [Field F] (z : pointed_stalk_hom K F) (w : AbsoluteValue F ℝ),
  IsNonarchimedean w → ∃ O : ValuationSubring K, ∀ a ∈ z.A,
    (a ∈ O ↔ w (z.val a) ≤ 1) ∧ (O.valuation a < 1 ↔ w (z.val a) < 1)

def ax_rat_approximation_bound : Prop := ∀ (K B : Type) [Field K] [CharZero K] [Fintype B] (g : B → K) (f : K), (∀ β, g β ≠ 0) →
  (∀ O : ValuationSubring K, (∀ q : ℚ, (q : K) ∈ O) → ∃ β, f / g β ∈ O) → ∃ (G : Finset K) (N C : ℕ), 0 < N ∧
    ∀ (F : Type) [Field F] [CharZero F] (z : pointed_stalk_hom K F), (∀ a ∈ G, a ∈ z.A) → ∀ w : AbsoluteValue F ℝ,
      w N * w (z.val f) ≤ C * ⨆ β, w (z.val (g β))

def hasse_deriv_lift_condition {p : ℕ} (τ : Fin p → K) (f : Fin (p + 1) → K) (P : diophantine_approximation_height_bounds.Pair) (ι : P.K →+* K) (h : P.n = p)
    (τ₀ : Fin P.n → P.K) (f₀ : Fin (p + 1) → P.K) : Prop := (∀ a : k, algebraMap k K a ∈ ι.range) ∧
  (∀ i, ι (τ₀ i) = τ (i.cast h)) ∧ (∀ i, ι (f₀ i) = f i) ∧ IsTranscendenceBasis ℚ τ₀ ∧
    ∀ a i, P.shift_deriv a (τ₀ i) = if a = i then 1 else 0

def infinite_place_bounds : Prop := ∀ (k K : Type) [Field k] [NumberField k] [Field K] [Algebra k K] (Y : presentation_data_descent_data_frobenius_lifting k K)
  (Δ : delta_structure Y) (p m : ℕ) (τ : Fin p → K) (f : Fin (p + 1) → K), Δ.delta_solution_property m τ f →
    ∃ P ι h τ₀ f₀, hasse_deriv_lift_condition (k := k) τ f P ι h τ₀ f₀

def ax_valuation_divisibility : Prop := ∀ (k K : Type) [Field k] [NumberField k] [Field K] [Algebra k K] (Y : presentation_data_descent_data_frobenius_lifting k K)
  (Δ : delta_structure Y) (p m : ℕ) (τ : Fin p → K) (f : Fin (p + 1) → K) P ι h τ₀ f₀, Δ.delta_solution_property m τ f →
  hasse_deriv_lift_condition (k := k) τ f P ι h τ₀ f₀ → ∀ O : ValuationSubring K, (∀ a : k, algebraMap k K a ∈ O) →
    ∃ (u : Fin P.n → P.K) (y : K), P.determinant_ratio u ≠ 0 ∧ y ≠ 0 ∧
      (∀ i, (f i / ι (P.determinant_ratio u) ^ m) ^ Δ.level / y ^ m ∈ O) ∧
      (((∀ i, O.valuation (ι (u i)) = 1) ∧ y = 1) ∨ ∃ x, O.valuation x < 1 ∧
        (y = x ^ Δ.level ∨ ∃ j, Δ.delta_minimal_valuation_condition O j x ∧ y = x ^ Δ.weight j))

def ax_height_bound : Prop := ∀ (k K : Type) [Field k] [NumberField k] [Field K] [Algebra k K] (Y : presentation_data_descent_data_frobenius_lifting k K)
  (Δ : delta_structure Y) (p m : ℕ) (τ : Fin p → K) (f : Fin (p + 1) → K) P ι h τ₀ f₀, Δ.delta_solution_property m τ f →
  hasse_deriv_lift_condition (k := k) τ f P ι h τ₀ f₀ → ∃ (r : ℕ) (u : Fin r → Fin P.n → P.K) (G : Finset K) (C : ℝ),
    (∀ β, P.determinant_ratio (u β) ≠ 0) ∧ ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (z : pointed_stalk_hom K F),
      (∀ a ∈ G, a ∈ z.A) → (∀ a : k, z.val (algebraMap k K a) = algebraMap k F a) → ∃ a b,
        Height.logHeight (fun i => z.val (f i)) ≤
          m * height_sum_diophantine_approximation_framework_2_2 (fun β => z.val (ι (P.determinant_ratio (u β)))) (fun β i => z.val (ι (u β i))) a b +
            m * Δ.restricted_log_sum (fun i => z.val (Y.x i)) + C * finrank ℚ F

def ax_asymptotic_height_bound : Prop := ∀ (k K : Type) [Field k] [NumberField k] [Field K] [Algebra k K] (Y : presentation_data_descent_data_frobenius_lifting k K)
  (Δ : delta_structure Y) (p m : ℕ) (τ : Fin p → K) (f : Fin (p + 1) → K), Δ.delta_solution_property m τ f → ∀ ε > (0 : ℝ),
    ∃ G : Finset K, ∀ d, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] [Algebra k F], finrank ℚ F = d →
      ∀ z : pointed_stalk_hom K F, (∀ a ∈ G, a ∈ z.A) → (∀ a : k, z.val (algebraMap k K a) = algebraMap k F a) →
        Height.logHeight (fun i => z.val (f i)) ≤
          (1 + ε) * m * Δ.restricted_log_sum (fun i => z.val (Y.x i)) + C * (1 + Real.log |(discr F : ℝ)|)

def ax_homogeneous_polynomial_nonvanishing : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (Y : presentation_data_descent_data_frobenius_lifting k K) (T : Finset K),
  ∃ (G : MvPolynomial (Fin (Y.M + 1)) k) (g : ℕ), G.IsHomogeneous g ∧ aeval Y.x G ≠ 0 ∧
    ∀ (F : Type) [Field F] [Algebra k F] (y : Fin (Y.M + 1) → F), specialization_property_schneider_transcendence_height Y y → aeval y G ≠ 0 → ∃ z : pointed_stalk_hom K F,
      (∀ a ∈ T, a ∈ z.A) ∧ (∀ a : k, z.val (algebraMap k K a) = algebraMap k F a) ∧
        ∀ i, Y.x i ∈ z.A ∧ y i = y 0 * z.val (Y.x i)

def pair_nonvanishing_indexed_family : Prop := height_upper_bound_property_diophantine_approximation_framework_2 Set.univ fun C L => C * (1 + L)

end bounded_height_framework.schneider_transcendence_height
