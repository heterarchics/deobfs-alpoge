import Proofs.nonarch_valuation_classes
import Proofs.ultraproduct_fiber_transfer
import Proofs.diophantine_approximation_conjecture

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.matrix_step_function_data_structure

open Module reduced_basis_valuation IntermediateField binary_tree ultraproduct_transfer_framework MvPolynomial
open scoped Classical

variable {k k' K K' : Type} [Field k] [Field K] [Algebra k K] [Field k'] [Field K'] [Algebra k' K']

def exponential_weight_set {r M : ℕ} (Q : Fin M → valuation_subring_data_reduced_basis_valuation k K) (f : Fin r → K) : Matrix (Fin r) (Fin M) k := .of fun i j => (Q j).val (f i)

def wt (v : k → ℝ) {s M : ℕ} (b : Fin s → k) (ξ : Fin M → k) (w : ℕ) (j : Fin M) : ℝ := (⨅ l, v (ξ j - b l)) ^ w

def approximation_conditions_one_point_action_gl_transform (X : Frame k K) (s w L : ℕ) : Prop := s * w * degree_2 X + s + degree_2 X ≤ L

def singular_system_condition {s r n' : ℕ} (p : Fin n' → MvPolynomial (Fin s) ℤ) (b : Fin s → k) (u : Fin r → Fin s → k) : Prop :=
  n' + r = s ∧ LinearIndependent k u ∧ LinearIndependent k (fun j i => aeval b (pderiv i (p j))) ∧
    ∀ j, aeval b (p j) = 0 ∧ ∀ a, ∑ i, u a i * aeval b (pderiv i (p j)) = 0

theorem singular_system_equiv {s r n' : ℕ} (p : Fin n' → MvPolynomial (Fin s) ℤ) (b : Fin s → special_subvariety_dynamical_conjectures.dual_algebraic_closure_Q)
    (u : Fin r → Fin s → special_subvariety_dynamical_conjectures.dual_algebraic_closure_Q) : has_rational_expansion p b u ↔ singular_system_condition p b u := Iff.rfl

structure hyperbolic_graph_data where
  (g n₀ n₁ A m s r M M' M₁ L L' L₁ : ℕ)
  σ : Fin (dim g (2 * n₀ + n₁ + 1)) → Fin M
  σ' : Fin (dim g m) → Fin M'
  σ₁ : Fin g → Fin M₁

variable (S : hyperbolic_graph_data)

variable (k) in
structure coefficient_bundle where
  q : k
  A : Matrix (Fin (dim S.g 2)) (Fin S.M) k
  (B B' : Matrix (Fin (dim S.g S.n₀)) (Fin S.M) k)
  C : Matrix (Fin (dim S.g S.n₁)) (Fin S.M) k
  D : Matrix (Fin (dim S.g (2 * S.n₀ + S.n₁ - 1))) (Fin S.M) k
  E : Matrix (Fin (dim S.g (2 * S.n₀ + S.n₁ + 1))) (Fin S.M) k
  p : Matrix (Fin S.r) (Fin (dim S.g 2)) k

abbrev span_structure : Type := (Fin (dim S.g S.n₀) × Fin (dim S.g S.n₀) × Fin (dim S.g S.n₁)) ⊕
  (Fin (dim S.g 2) × Fin (dim S.g (2 * S.n₀ + S.n₁ - 1))) ⊕ Fin (dim S.g (2 * S.n₀ + S.n₁ + 1))

abbrev extended_index_type_main_conjecture_and_valuation_frame : Type := Fin (dim S.g 2) ⊕ (Fin (dim S.g (2 * S.n₀ + S.n₁ - 1)) ×
  (Fin (dim S.g (2 * S.n₀ + S.n₁ + 1)) → span_structure S) × Fin (dim S.g (2 * S.n₀ + S.n₁ + 1)))

variable (k) in
structure solution_data_main_conjecture_and_valuation_frame where
  b : Fin S.s → k
  u : Fin S.r → Fin S.s → k
  ξ : Fin S.M → k
  index_map_2 : Fin S.M' → k
  ξ₁ : Fin S.M₁ → k
  V : Matrix (Fin (dim S.g S.m)) (Fin S.M') k
  V₁ : Matrix (Fin S.g) (Fin S.M₁) k
  c : Fin S.g → coefficient_bundle k S

variable (k K) in
structure geometric_setup_linear_recurrence_and_polynomial_bounds where
  X : Frame k K
  b : Fin S.s → k
  u : Fin S.r → Fin S.s → k
  q : Fin S.g → k
  G : Fin S.g → ∀ w, Fin (dim S.g w) → K
  f : Fin (dim S.g S.m) → K
  f₁ : Fin S.g → K
  Q : Fin S.M → valuation_subring_data_reduced_basis_valuation k K
  Q' : Fin S.M' → valuation_subring_data_reduced_basis_valuation k K
  Q₁ : Fin S.M₁ → valuation_subring_data_reduced_basis_valuation k K

variable {S}

namespace coefficient_bundle

variable (z : coefficient_bundle k S) (v : k → ℝ) (ν : ℕ)

def map (φ : k → k') : coefficient_bundle k' S :=
  ⟨φ z.q, z.A.map φ, z.B.map φ, z.B'.map φ, z.C.map φ, z.D.map φ, z.E.map φ, z.p.map φ⟩

def weight_predicate (T : Set k) : Prop := z.q ∈ T ∧ (∀ i j, z.A i j ∈ T) ∧ (∀ i j, z.B i j ∈ T ∧ z.B' i j ∈ T) ∧
  (∀ i j, z.C i j ∈ T) ∧ (∀ i j, z.D i j ∈ T) ∧ (∀ i j, z.E i j ∈ T) ∧ ∀ i j, z.p i j ∈ T

def eval_term : Matrix (Fin (dim S.g (2 * S.n₀ + S.n₁ + 1))) (span_structure S) k := .of fun j => Sum.elim
  (fun t => (z.B t.1 (S.σ j) * z.B' t.2.1 (S.σ j) - z.B t.2.1 (S.σ j) * z.B' t.1 (S.σ j)) * z.C t.2.2 (S.σ j))
  (Sum.elim (fun t => if ν ≤ t.1 then z.A t.1 (S.σ j) * z.D t.2 (S.σ j) else 0) fun t => z.q * z.E t (S.σ j))

def vanishing_step : Matrix (Fin (dim S.g 2)) (extended_index_type_main_conjecture_and_valuation_frame S) k := .of fun a => Sum.elim (fun j => if a = j then 1 else 0)
  fun t => (((z.eval_term ν).submatrix id t.2.1).updateCol t.2.2 fun j => z.A a (S.σ j) * z.D t.1 (S.σ j)).det

def weight_function_coefficient_bundle_construction_2 : extended_index_type_main_conjecture_and_valuation_frame S → ℝ := Sum.elim (fun _ => 1) fun _ => (top_determinant_sup v (z.eval_term ν) 1)⁻¹

def root_element : ℝ := Real.log (max 1 (⨆ a, column_update_ratio v (z.vanishing_step ν) (z.weight_function_coefficient_bundle_construction_2 v ν) (z.p a)))

def delta (ω : ℕ → Fin S.M → ℝ) : ℝ := Real.log (height_bound_valuation_norm_height_bounds v z.A (ω 2) * height_bound_valuation_norm_height_bounds v z.B (ω S.n₀) * height_bound_valuation_norm_height_bounds v z.C (ω S.n₁) *
  height_bound_valuation_norm_height_bounds v z.D (ω (2 * S.n₀ + S.n₁ - 1)) * height_bound_valuation_norm_height_bounds v z.E (ω (2 * S.n₀ + S.n₁ + 1)))

end coefficient_bundle

namespace solution_data_main_conjecture_and_valuation_frame

variable (z : solution_data_main_conjecture_and_valuation_frame k S) (v : k → ℝ)

def map (φ : k → k') : solution_data_main_conjecture_and_valuation_frame k' S := ⟨fun i => φ (z.b i), fun a i => φ (z.u a i), fun j => φ (z.ξ j), fun j => φ (z.index_map_2 j),
  fun j => φ (z.ξ₁ j), z.V.map φ, z.V₁.map φ, fun ν => (z.c ν).map φ⟩

def weight_predicate (T : Set k) : Prop := (∀ i, z.b i ∈ T) ∧ (∀ a i, z.u a i ∈ T) ∧ (∀ j, z.ξ j ∈ T) ∧ (∀ j, z.index_map_2 j ∈ T) ∧
  (∀ j, z.ξ₁ j ∈ T) ∧ (∀ i j, z.V i j ∈ T) ∧ (∀ i j, z.V₁ i j ∈ T) ∧ ∀ ν, (z.c ν).weight_predicate T

def pair_index_to_nat (ν : Fin S.g) : ℝ := (2 * S.g - 2) * ((z.c ν).root_element v ν + sup_det_log_bound v z.b z.u S.r - sup_det_log_bound v z.b z.u 1) +
  3 * ν * power_ring_hom v (z.c ν).q + S.A * (z.c ν).delta v (wt v z.b z.ξ)

def threshold_power : ℝ := min ((2 * S.g - 2) * sup_det_log_bound v z.b z.u S.r) (⨅ ν, z.pair_index_to_nat v ν)

def atom_2 : ℝ := Real.log (top_determinant_sup v z.V (wt v z.b z.index_map_2 S.m))

def log_matrix_V1_height : ℝ := Real.log (top_determinant_sup v z.V₁ (wt v z.b z.ξ₁ 1))

def modified_energy_functional : ℝ := S.m * (S.m - 1) / 2 * z.threshold_power v + z.atom_2 v - z.log_matrix_V1_height v

end solution_data_main_conjecture_and_valuation_frame

namespace geometric_setup_linear_recurrence_and_polynomial_bounds

variable (D : geometric_setup_linear_recurrence_and_polynomial_bounds k K S)

def stab_sup_pi (ν : Fin S.g) : coefficient_bundle k S := ⟨D.q ν, exponential_weight_set D.Q (D.G ν _), exponential_weight_set D.Q (D.G ν _),
  exponential_weight_set D.Q fun i => D.X.D (D.G ν _ i), exponential_weight_set D.Q (D.G ν _), exponential_weight_set D.Q (D.G ν _), exponential_weight_set D.Q (D.G ν _),
  .of fun a i => prod_mk_2 D.X D.b (D.u a) (D.G ν 2 i)⟩

def color_count : solution_data_main_conjecture_and_valuation_frame k S := ⟨D.b, D.u, fun j => (D.Q j).val D.X.x, fun j => (D.Q' j).val D.X.x,
  fun j => (D.Q₁ j).val D.X.x, exponential_weight_set D.Q' D.f, exponential_weight_set D.Q₁ D.f₁, D.stab_sup_pi⟩

def push (X : Frame k' K') (φ : k → k') (Φ : K → K') (sp : valuation_subring_data_reduced_basis_valuation k K → valuation_subring_data_reduced_basis_valuation k' K') : geometric_setup_linear_recurrence_and_polynomial_bounds k' K' S :=
  ⟨X, fun i => φ (D.b i), fun a i => φ (D.u a i), fun ν => φ (D.q ν), fun ν w i => Φ (D.G ν w i), fun i => Φ (D.f i),
    fun i => Φ (D.f₁ i), fun j => sp (D.Q j), fun j => sp (D.Q' j), fun j => sp (D.Q₁ j)⟩

structure frame_data_conditions : Prop where
  low : 2 ≤ S.g ∧ 2 ≤ S.n₀ ∧ 2 ≤ S.n₁ ∧ 2 ≤ S.m
  genus_2 : genus_2 k K = S.g
  branch : tower_solution D.X D.b
  clamped_quantized_step : Set.range D.Q = clamped_quantized_step D.X D.b S.L ∧ Set.range D.Q' = clamped_quantized_step D.X D.b S.L' ∧
    Set.range D.Q₁ = clamped_quantized_step D.X D.b S.L₁
  submodule_family_from_aux : approximation_conditions_one_point_action_gl_transform D.X S.s (2 * S.n₀ + S.n₁ + 1) S.L ∧ approximation_conditions_one_point_action_gl_transform D.X S.s S.m S.L' ∧ approximation_conditions_one_point_action_gl_transform D.X S.s 1 S.L₁
  cell : ∀ ν, D.q ν ≠ 0 ∧ ((D.stab_sup_pi ν).E.submatrix id S.σ).det ≠ 0 ∧ ∀ w ∈ weight_set S.n₀ S.n₁, dual_tangent_basis_schmidt_evertse_ferretti_toolkit_3 D.X w (D.G ν w)
  basis : dual_tangent_basis_schmidt_evertse_ferretti_toolkit_3 D.X S.m D.f ∧ dual_tangent_basis_schmidt_evertse_ferretti_toolkit_3 D.X 1 D.f₁
  unit : D.color_count.V.submatrix id S.σ' = 1 ∧ D.color_count.V₁.submatrix id S.σ₁ = 1

end geometric_setup_linear_recurrence_and_polynomial_bounds

structure frame_branch_basis_condition (g n₀ n₁ N L : ℕ) (z : Fin 2 → K) (X : Frame k K) {s : ℕ} (b : Fin s → k)
    (e : ∀ w, Fin (dim g w) → K) : Prop where
  low : 2 ≤ g ∧ 2 ≤ n₀ ∧ 2 ≤ n₁
  genus_2 : genus_2 k K = g
  x : ∃ (j : Fin 2) (l l' : ℕ), l ≤ N ∧ l' ≤ N ∧ X.x = l' + (z j - l)⁻¹
  branch : tower_solution X b
  ne : ∀ i, b i ≠ 0
  submodule_family_from_aux : approximation_conditions_one_point_action_gl_transform X s (2 * n₀ + n₁ + 1) L ∧ L ≤ N
  basis : ∀ w ∈ weight_set n₀ n₁, dual_tangent_basis_schmidt_evertse_ferretti_toolkit_3 X w (e w) ∧ ∃ J : Fin (dim g w) → ℕ × ℕ × ℕ,
    (∀ j, J j ≤ (N, N, N) ∧ ((J j).1 : k) ∉ Set.range b) ∧ ∀ i j, weighted_step_sum X z (J j) (e w i) = if i = j then 1 else 0

def main_property_statement (g n₀ n₁ A : ℕ) : Prop := uniform_statement_scheme_scheme_height_bounds fun L Ω F _ _ _ _ _ X β s b => genus_2 Ω F = g →
  ∀ (r ν : ℕ) (u : Fin r → Fin s → Ω) (ξ : Fin r → F →ₗ[Ω] Ω) (G : ∀ w, Fin (dim g w) → F) (q : Ω) (δ θ : ℝ),
    0 ≤ δ → 0 ≤ θ → (∀ a, ∀ η ∈ X.R 2 0, ξ a η = prod_mk_2 X b (u a) η) → step_case (fun a => β a) X b n₀ n₁ G q ν u δ θ →
      diophantine_approximation_main_results L X β ξ ((2 * g - 2) * (θ + sup_det_log_bound (fun a => β a) b u r - sup_det_log_bound (fun a => β a) b u 1) +
        3 * ν * power_ring_hom (fun a => β a) q + A * δ)

end bounded_height_framework.scheme_height_bounds.matrix_step_function_data_structure
