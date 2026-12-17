import Proofs.valuation_chart_height

noncomputable section

open bounded_height_framework.V.extended_scheme_height_properties bounded_height_framework.height_valuation_transfer

namespace bounded_height_framework.schanuel_main

variable {L K : Type} [Field L] [Field K] [Algebra L K] {t p m : ℕ}

variable (L) in
def submodule_2 (c : Fin t → K) (y : Fin t → Fin p → K) : ⋀[K]^p Ω[K⁄L] := ∑ a, c a • kaehler_differential_wedge L p (y a)

def decomposition_property (O : ValuationSubring K) (ω : ⋀[K]^p Ω[K⁄L]) : Prop :=
  ∃ (t : ℕ) (c : Fin t → K) (y : Fin t → Fin p → K), (∀ a, c a ∈ O) ∧ ω = submodule_2 L (fun a => c a / ∏ i, y a i) y

def integral_element_tensor_product (O : ValuationSubring K) (η : tensor_exterior_power L K p m) : Prop :=
  ∃ (t : ℕ) (c : Fin t → K) (y : Fin t → Fin m → Fin p → K), (∀ a, c a ∈ O) ∧
    η = ∑ a, (c a / ∏ e, ∏ i, y a e i) • (PiTensorProduct.tprod K fun e => kaehler_differential_wedge L p (y a e) : tensor_exterior_power L K p m)

def line_chart (m : ℕ) (ω : ⋀[K]^p Ω[K⁄L]) (f : K) : tensor_exterior_power L K p m :=
  f • (PiTensorProduct.tprod K fun _ => ω : tensor_exterior_power L K p m)

def good_position_condition {X : auxiliary_polynomial_system_height_bound_transcendence L K} (Δ : delta_structure X) (n m : ℕ) (ω : ⋀[K]^p Ω[K⁄L]) (f : Fin (p + 1) → K) : Prop := 0 < p ∧
  is_proportional_family L p m (fun i => line_chart m ω (f i)) ∧ ∀ i b (q : PrimeSpectrum (X.local_deriv_bound b)), q.asIdeal.IsMaximal →
    ∃ (z : Fin n → K) (ι : _), local_solution_data_height_valuation_transfer Δ b q z ι ∧ tensor_representable_in_set Δ (X.stalk_image_subring b q) z ι (line_chart m ω (f i))

def vanishing_sum_under_integrality_hypothesis : Prop := ∀ (L K : Type) [Field L] [Algebra L ℂ] [Field K] [Algebra L K] (t p : ℕ) (c : Fin t → K)
  (y : Fin t → Fin p → K), Nonempty (auxiliary_polynomial_system_height_bound_transcendence L K) →
  (∀ O : ValuationSubring K, (∀ a : L, algebraMap L K a ∈ O) → decomposition_property O (submodule_2 L c y)) →
    ∑ a, kaehler_differential_wedge L (p + 1) (Fin.cons (c a) (y a)) = 0

def nonvanishing_implies_not_algebraic_independent : Prop := ∀ (L K : Type) [Field L] [Algebra L ℂ] [Field K] [Algebra L K] (p m : ℕ) (ω : ⋀[K]^p Ω[K⁄L])
  (f : Fin (p + 2) → K), Nonempty (auxiliary_polynomial_system_height_bound_transcendence L K) → line_chart m ω (f 0) ≠ 0 →
  (∀ i (O : ValuationSubring K), (∀ a : L, algebraMap L K a ∈ O) → integral_element_tensor_product O (line_chart m ω (f i))) →
    ¬ AlgebraicIndependent L fun i : Fin (p + 1) => f i.succ / f 0

def valuation_data_structure_transcendence_setup : Prop := ∀ (L K : Type) [Field L] [Algebra L ℂ] [Field K] [Algebra L K] (p m : ℕ) (ω : ⋀[K]^p Ω[K⁄L])
  (f : Fin (p + 1) → K), Nonempty (auxiliary_polynomial_system_height_bound_transcendence L K) → is_proportional_family L p m (fun i => line_chart m ω (f i)) →
  (∀ i (O : ValuationSubring K), (∀ a : L, algebraMap L K a ∈ O) → integral_element_tensor_product O (line_chart m ω (f i))) →
    ∃ a : K, ω = a • kaehler_differential_wedge L p fun i => f i.succ / f 0

def delta_condition_equivalence : Prop := ∀ (L K : Type) [Field L] [Algebra L ℂ] [Field K] [Algebra L K] (X : auxiliary_polynomial_system_height_bound_transcendence L K)
  (Δ : delta_structure X) (n : ℕ), admissible_system Δ n →
    (no_dense_specialization Δ ↔ ¬ ∃ (p m : ℕ) (ω : ⋀[K]^p Ω[K⁄L]) (f : _), good_position_condition Δ n m ω f)

def condition_equivalence_schanuel_main : Prop := ∀ (L K : Type) [Field L] [Algebra L ℂ] [Field K] [Algebra L K] (X : auxiliary_polynomial_system_height_bound_transcendence L K),
  smooth_locus_def X → (no_good_reduction_for_closed L K ↔ ¬ ∃ (p m : ℕ) (ω : ⋀[K]^p Ω[K⁄L]) (f : Fin (p + 1) → K), 0 < p ∧
    is_proportional_family L p m (fun i => line_chart m ω (f i)) ∧ ∀ i b q, is_expressible_over_set L p m (X.stalk_image_subring b q) (line_chart m ω (f i)))

end bounded_height_framework.schanuel_main
