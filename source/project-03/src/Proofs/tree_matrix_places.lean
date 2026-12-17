module
public import Proofs.cell_solution_data
public import Proofs.table_frame_compatibility

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module diophantine_approximation_height_bounds Polynomial IntermediateField valuation_derivation_degree.V char_p_frobenius_coefficients
open scoped Polynomial.Bivariate

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

@[ext] structure configuration_data (s : graph_data_with_weight_condition) where
  infinite : Bool
  good : Bool
  lines : Set s.extended_vertex_type
  line : Fin (fiber_dim_formula s.σ.g 4) → s.extended_vertex_type
  poly_implies_tower_bound : Fin (fiber_dim_formula s.σ.g 4) → extended_fiber_index s.σ.g → Fin s.degree_bound_extended_vertex_fiber_types
  bump_function : Fin (fiber_dim_formula s.σ.g 4) → Fin (fiber_dim_formula s.σ.g 4) → extended_fiber_index s.σ.g → Fin s.degree_bound_extended_vertex_fiber_types
  index : Fin (fiber_dim_formula s.σ.g 4) → Fin (s.local_height_error_bound + 1)
  weighted_cone_sum_is_cone_element : ∀ l, line l ∈ lines
  bump_fn_eq_coeff_plus_pivot : ∀ l c i, (bump_function l c i : ℕ) = poly_implies_tower_bound l i + if i = s.pivot_as_sum_inl c then 1 else 0

namespace configuration_data

variable {s : graph_data_with_weight_condition}

instance : Finite (configuration_data s) :=
  Finite.of_injective (fun t : configuration_data s => (t.infinite, t.good, t.lines, t.line, t.poly_implies_tower_bound, t.bump_function, t.index))
    fun t t' h => by
      simp only [Prod.mk.injEq] at h
      obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := h
      exact configuration_data.ext h₁ h₂ h₃ h₄ h₅ h₆ h₇

def sym2_nat_abs_sq (t : configuration_data s) : ℕ := if t.infinite then 1 else 0

def loc_scale {R : Type} [CommRing R] (t : configuration_data s) (A : ℕ) (inverse_tendsto_to_one : fiber_index_type s.σ.g → R) (computable_inv_computable_function_closure_2 : R) :
    extended_fiber_index s.σ.g → R
  | .inl i => if t.infinite then (if i.1.1 = 4 then inverse_tendsto_to_one i else computable_inv_computable_function_closure_2 ^ A) else 1
  | .inr true => 1
  | .inr false => if t.good then 1 else 0

def degree_threshold_bound (Λ : Set (configuration_data s)) (A : ℕ) (pivot : Fin (fiber_dim_formula s.σ.g 4)) : cell_data s Λ where
  lines f := f.1.lines
  ε f := f.1.sym2_nat_abs_sq
  epsilon_upper_bound_one_over_hundred f := by unfold sym2_nat_abs_sq; split_ifs <;> simp
  A := A
  pivot := pivot
  line f := f.1.line
  weighted_cone_sum_is_cone_element f := f.1.weighted_cone_sum_is_cone_element
  poly_implies_tower_bound f := f.1.poly_implies_tower_bound
  bump_function f := f.1.bump_function
  bump_fn_eq_coeff_plus_pivot f := f.1.bump_fn_eq_coeff_plus_pivot
  index f l := f.1.index l

end configuration_data

namespace global_covering_structure

variable {s : graph_data_with_weight_condition} {d : ℕ} {la : s.σ.Γ → bounded_by_Q s.σ.g d} {X : geometric_setup_linear_recurrence_and_polynomial_bounds s.σ.g d}
  {e : Fin (quadratic_in_m_t s.σ.g d) → X.K} (C : global_covering_structure la X e) (f : fiber_index_type s.σ.g → X.K) (t : configuration_data s)
  (sc : extended_fiber_index s.σ.g → X.F)

def matrix_from_tree : Matrix (Fin (fiber_dim_formula s.σ.g 4)) (Fin (fiber_dim_formula s.σ.g 4)) X.F := Matrix.of fun l a =>
  ((C.build_frame (t.line l)).trace_polynomial (∏ c, (sc c • C.scalar_family_evaluation f (t.line l) c) ^ (t.bump_function l a c : ℕ))).coeff (t.index l)

variable (z : X.F) (pivot : Fin (fiber_dim_formula s.σ.g 4))

structure finite_place_condition (l : HeightOneSpectrum (𝓞 X.F)) : Prop where
  finite : t.infinite = false
  mem : ∀ η ∈ t.lines, ∀ c, sc c • C.scalar_family_evaluation f η c ∈ (C.build_frame η).padic_integral_closure l
  inverse : ∃ N, N * C.matrix_from_tree f t sc = 1 ∧ ∀ j, l.valuation X.F (z * sc (s.pivot_as_sum_inl pivot) * N pivot j) ≤ 1

structure infinite_place_condition (v : InfinitePlace X.F) (B : ℝ) : Prop where
  infinite : t.infinite = true
  norm_le : ∀ η ∈ t.lines, ∀ c, (C.build_frame η).matrix_max_abs_entry v s.local_height_error_bound (sc c • C.scalar_family_evaluation f η c) ≤ (s.β.r + 2) ^ s.β.r
  inverse : ∃ N, N * C.matrix_from_tree f t sc = 1 ∧ ∀ j, v (z * sc (s.pivot_as_sum_inl pivot) * N pivot j) ≤ B

end global_covering_structure

variable {hT : combined_properties_bundle_structure} {s : graph_data_with_weight_condition} {d : ℕ} {Ω : Type}

structure auxiliary_data_structure_linear_recurrence_and_polynomial_bounds (V : reduced_family_structure hT s d Ω) (pivot : Fin (fiber_dim_formula s.σ.g 4)) (A : ℕ) (c δ : ℝ) (o : Ω) where
  q : ℕ
  U : ℕ
  t : fiber_index_type s.σ.g → (V.X o).F
  spectrum_to_set : HeightOneSpectrum (𝓞 (V.X o).F) → configuration_data s
  place_to_set : InfinitePlace (V.X o).F → configuration_data s
  q_pos : 0 < q
  u_pos_2 : 0 < U
  single_one_ne_zero : ∀ i, t i ≠ 0
  log_denominator_bound : Real.log q ≤ c * V.J o
  log_numerator_bound_linear_recurrence_and_polynomial_bounds : Real.log U ≤ c * V.J o
  h_height_bound_30 : ∀ i, ht (t i) ≤ c * V.J o
  log_q_lower_bound : δ * V.J o / 8 ≤ Real.log q
  z24_over_m12D2k_bound : ∀ (v : InfinitePlace (V.X o).F) a,
    v (t ⟨valuation_subring_structure.step_5a17_reduction s.σ.g s.σ.two_le, a⟩ * (q : (V.X o).F)⁻¹ ^ 8) ≤ 2
  finite_place_cond : ∀ l, (V.C o).finite_place_condition (V.f o) (spectrum_to_set l)
    ((spectrum_to_set l).loc_scale A (fun i => (t i)⁻¹) (q : (V.X o).F)⁻¹) U pivot l
  infinite_place_cond : ∀ v, (V.C o).infinite_place_condition (V.f o) (place_to_set v)
    ((place_to_set v).loc_scale A (fun i => (t i)⁻¹) (q : (V.X o).F)⁻¹) (U * (q : (V.X o).F) ^ 8) pivot v
    (Real.exp (c * (V.X o).size))

namespace auxiliary_data_structure_linear_recurrence_and_polynomial_bounds

variable {V : reduced_family_structure hT s d Ω} {pivot : Fin (fiber_dim_formula s.σ.g 4)} {A : ℕ} {c δ : ℝ} {o : Ω}
  (h : auxiliary_data_structure_linear_recurrence_and_polynomial_bounds V pivot A c δ o)

def pair_from_finset : Set (configuration_data s) := Set.range h.spectrum_to_set ∪ Set.range h.place_to_set

abbrev loc_scale (t : configuration_data s) : extended_fiber_index s.σ.g → (V.X o).F :=
  t.loc_scale A (fun i => (h.t i)⁻¹) (h.q : (V.X o).F)⁻¹

structure divisor_data_condition {Λ : Set (configuration_data s)} (D : cell_solution_data s Λ (V.X o).F) : Prop where
  h_coefficient_2 : D.base.h_coefficient_2 = (h.U : (V.X o).F)⁻¹
  computable_inv_computable_function_closure_2 : D.base.computable_inv_computable_function_closure_2 = (h.q : (V.X o).F)⁻¹
  table : ∀ f η, (D.classes.table f η).table_frame_compatibility ((V.C o).build_frame η)
    fun i => h.loc_scale f.1 i • (V.C o).scalar_family_evaluation (V.f o) η i
  θ : ∀ f a, D.θ f a =
    if f.1.infinite then h.t ⟨valuation_subring_structure.step_5a17_reduction s.σ.g s.σ.two_le, a⟩ * (h.q : (V.X o).F)⁻¹ ^ 8 else 1
  M : ∀ f N, N * (V.C o).matrix_from_tree (V.f o) f.1 (h.loc_scale f.1) = 1 → ∀ j, D.M f j =
    h.U * (h.q : (V.X o).F) ^ (8 * f.1.sym2_nat_abs_sq) * h.loc_scale f.1 (s.pivot_as_sum_inl pivot) * N pivot j

end auxiliary_data_structure_linear_recurrence_and_polynomial_bounds

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
