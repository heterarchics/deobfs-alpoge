import Proofs.height_place_inequality_bounds

noncomputable section
namespace bounded_height_framework_2.witt_vector_valuation_filtration
open MvPolynomial NumberField Module bounded_height_framework_2.V bounded_height_framework_2.V.four_distinct_indices bounded_height_framework_2.V.primcodable_structure number_field_data
open bounded_height_framework_2.algebraic_number_theory_minkowski bounded_height_framework_2.field_jacobian_criterion_main
open bounded_height_framework_2.One (lead det_update_col_def)
open diophantine_approximation_height_bounds (ht)
open Fintype (card)

structure data_bundle_witt_vector_valuation_filtration_3 (F : Type) [Field F] [NumberField F] (s r : ℕ) where
  K : ℕ
  D : ℕ
  W : ℕ
  T : ℕ
  y : ℕ
  t : ℕ
  J : ℝ
  x : Fin s ⊕ Fin r → F
  ν : Matrix (Fin s ⊕ Fin r) (Fin s) F
  L : Fin s → ℝ
  u : Bool → F
  infinite_place_coefficient_data : InfinitePlace F → monomial_kind (Fin s ⊕ Fin r)
  κ₁ : FinitePlace F → monomial_kind (Fin s ⊕ Fin r)

structure combinatorial_data_witt_vector_valuation_filtration_3 (s r : ℕ) (φ : Type) where
  π : ℕ → Fin (s + r) → Fin s ⊕ Fin r
  l₁ : Fin s ⊕ Fin r
  shape : φ → monomial_kind (Fin s ⊕ Fin r)
  order : φ → Fin (s + 1) → (Fin (s + r) ≃ Fin s ⊕ Fin r)
  cls : monomial_kind (Fin s ⊕ Fin r) → (Fin (s + 1) → (Fin (s + r) ≃ Fin s ⊕ Fin r)) → φ

namespace data_bundle_witt_vector_valuation_filtration_3
variable {F : Type} [Field F] [NumberField F] {s r : ℕ} (d : data_bundle_witt_vector_valuation_filtration_3 F s r)

def loc_scale : ℕ := ⌈Real.exp (d.J / (10 * d.K * d.T))⌉₊

def log_threshold : ℝ := Real.log d.loc_scale

def size (j : ℕ) (k : Fin (s + r)) : ℕ :=
  if h : (k : ℕ) < j ∧ (k : ℕ) < s then
    ⌈(max (d.L ⟨k, h.2⟩) 0 + ((s + r) ^ 2 : ℕ) * Real.log 2) / d.log_threshold⌉₊
  else ⌈((s + r) ^ 2 : ℕ) * Real.log 2 / d.log_threshold⌉₊

def codimension_irreducible_component_dimension_3 (j : ℕ) : ℕ :=
  if s ≤ j then d.y else
    codimension_irreducible_component_dimension_3 (j + 1) + (2 * codimension_irreducible_component_dimension_3 (j + 1) + 1) * (j + 2) + 1 + 11 * (d.K + 1)
termination_by s - j

def first : ℕ := max 1 (Finset.univ.filter fun k : Fin s => d.L k < 2 * d.K * d.J).card

def size_at_zero (j : ℕ) : ℕ := if h : 0 < s + r then d.size j ⟨0, h⟩ else 0

def size_at_pred (j : ℕ) : ℕ := if h : j - 1 < s + r then d.size j ⟨j - 1, h⟩ else 0

def shifted_n (j : ℕ) : ℕ :=
  if j = d.first then
    d.T * ∑ i, d.size j i + Finset.univ.sup (d.size j) + (d.codimension_irreducible_component_dimension_3 j + 3) * d.size_at_zero j -
      d.T * d.size_at_zero j
  else
    d.T * ∑ i, d.size j i + Finset.univ.sup (d.size j) + d.codimension_irreducible_component_dimension_3 j * d.size_at_pred j -
      d.codimension_irreducible_component_dimension_3 (j - 1) * d.size_at_pred j

end data_bundle_witt_vector_valuation_filtration_3

namespace data_bundle_witt_vector_valuation_filtration_3
variable {F : Type} [Field F] [NumberField F] {s r : ℕ} (d : data_bundle_witt_vector_valuation_filtration_3 F s r) {φ : Type}

def extend_derivations_to_adjoin (π : Fin (s + r) → Fin s ⊕ Fin r) (j : ℕ) : Matrix (Fin s ⊕ Fin r) (Fin (s + r)) F :=
  fun l k => if h : (k : ℕ) < j ∧ (k : ℕ) < s then d.ν l ⟨k, h.2⟩ else if l = π k then 1 else 0

def inverse_flag (b : Bool) : F := if b then ((d.loc_scale : ℕ) : F)⁻¹ else 1

def reduction_matrix (ch : combinatorial_data_witt_vector_valuation_filtration_3 s r φ) (κ : monomial_kind (Fin s ⊕ Fin r)) (j : ℕ) :
    Matrix (Fin s ⊕ Fin r) (Fin (s + r)) F :=
  place_transition_matrix κ (d.u κ.real) * d.extend_derivations_to_adjoin (ch.π j) j *
    Matrix.diagonal fun k => d.inverse_flag κ.real ^ d.size j k
end data_bundle_witt_vector_valuation_filtration_3

section Factors
variable {F ι : Type} [Field F] {n : ℕ}

def bounded_lu_decomposition (M : Matrix ι (Fin n) F) (τ : Fin n ≃ ι) (Y : Matrix ι (Fin n) F)
    (B : Matrix (Fin n) (Fin n) F) : Prop :=
  M = Y * B ∧ (∀ i k, k < i → B i k = 0) ∧ (∀ i, B i i * lead M τ i.castSucc = lead M τ i.succ) ∧
    (∀ l i, bounded_rational_expression ((n + 1) ^ 2) (fun q : ι × Fin n => M q.1 q.2) (Y l i)) ∧
    (∀ i k, bounded_rational_expression ((n + 1) ^ 2) (fun q : ι × Fin n => M q.1 q.2) (B i k)) ∧
    ∀ w : AbsoluteValue F ℝ, (∀ i l, w (One.det_update_col_def M τ i l) ≤ w (lead M τ i.succ)) → ∀ c : ℝ,
      ((2 : ℝ) ^ n ^ 2 ≤ c ∨ 1 ≤ c ∧ IsNonarchimedean w) → (∀ l i, w (Y l i) ≤ 1) ∧
      (∀ k (X : ℝ), (∀ l, w (M l k) ≤ X) → ∀ i, w (B i k) ≤ c * X) ∧
      ∀ τ' j, w (lead M τ' j) ≤ c * w (lead M τ j)

open Classical in
def cross_file_main_result (M : Matrix ι (Fin n) F) (τ : Fin n ≃ ι) :
    Matrix ι (Fin n) F × Matrix (Fin n) (Fin n) F :=
  if ∀ i, lead M τ i ≠ 0 then Classical.epsilon fun p => bounded_lu_decomposition M τ p.1 p.2 else (M, 1)

def choose_ordering {s r : ℕ} (w : AbsoluteValue F ℝ) (M : Matrix (Fin s ⊕ Fin r) (Fin (s + r)) F) :
    Fin (s + r) ≃ Fin s ⊕ Fin r :=
  @Classical.epsilon _ ⟨finSumFinEquiv.symm⟩ fun τ =>
    (∀ i, lead M τ i ≠ 0) ∧ ∀ i l, w (One.det_update_col_def M τ i l) ≤ w (lead M τ i.succ)
end Factors

namespace data_bundle_witt_vector_valuation_filtration_3
variable {F : Type} [Field F] [NumberField F] {s r : ℕ} (d : data_bundle_witt_vector_valuation_filtration_3 F s r) {φ : Type}

def step_decomposition_threshold_weight_reduction_data (ch : combinatorial_data_witt_vector_valuation_filtration_3 s r φ) (f : φ) (j : ℕ) :
    Matrix (Fin s ⊕ Fin r) (Fin (s + r)) F × Matrix (Fin (s + r)) (Fin (s + r)) F :=
  cross_file_main_result (d.reduction_matrix ch (ch.shape f) j) (ch.order f (Fin.ofNat _ j))

def build_chain_data (ch : combinatorial_data_witt_vector_valuation_filtration_3 s r φ) : elimination_data_witt_vector_valuation_filtration_3 s r φ :=
  ⟨d.first, ch.π, d.size, d.codimension_irreducible_component_dimension_3, d.shifted_n, ch.shape, ch.l₁⟩

def eval_variable_type (ch : combinatorial_data_witt_vector_valuation_filtration_3 s r φ) (e : ℕ) : subadditive_bound_class s r φ F where
  x := d.x
  ν := d.ν
  u := d.u
  v := d.inverse_flag
  u' f l := d.x l * d.u (ch.shape f).real ^ (-(ch.shape f).e l)
  t f l := d.u (ch.shape f).real ^ (if (ch.shape f).kind = 2 then 1 else 0) /
    (d.x l * d.u (ch.shape f).real ^ (-(ch.shape f).e l))
  y j f q := match q.1 with
    | some l => if (ch.shape f).kind = 1 ∧ l = (ch.shape f).i₀ then 0
        else (d.step_decomposition_threshold_weight_reduction_data ch f j).1 l q.2
    | none => if (ch.shape f).kind = 1 then (d.step_decomposition_threshold_weight_reduction_data ch f j).1 (ch.shape f).i₀ q.2 else 0
  b j f q := (d.step_decomposition_threshold_weight_reduction_data ch f j).2 q.1 q.2
  β o f := match o with
    | none => d.x ch.l₁ ^ (if 0 ≤ (ch.shape f).e ch.l₁ then e + d.t else e)
    | some j => (∏ l, d.x l) ^ d.D *
        (∏ i : Fin (s + r) with j.val ≤ i.val, (d.step_decomposition_threshold_weight_reduction_data ch f j).2 i i) ^
          (d.T - 2 * d.codimension_irreducible_component_dimension_3 j - 1) /
        (d.u (ch.shape f).real ^ (ch.shape f).valuation_log_sup d.D d.W *
          d.inverse_flag (ch.shape f).real ^ d.shifted_n j)

def classify_infinite_place (ch : combinatorial_data_witt_vector_valuation_filtration_3 s r φ) (w : InfinitePlace F) : φ :=
  ch.cls (d.infinite_place_coefficient_data w) fun j => choose_ordering w.1 (d.reduction_matrix ch (d.infinite_place_coefficient_data w) j)

def classify_finite_place (ch : combinatorial_data_witt_vector_valuation_filtration_3 s r φ) (w : FinitePlace F) : φ :=
  ch.cls (d.κ₁ w) fun j => choose_ordering w.1 (d.reduction_matrix ch (d.κ₁ w) j)
end data_bundle_witt_vector_valuation_filtration_3
end bounded_height_framework_2.witt_vector_valuation_filtration
