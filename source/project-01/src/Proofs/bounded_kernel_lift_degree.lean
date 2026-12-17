module
public import Proofs.algebraic_independence_bounding

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.bounded_integral_presentation
open MvPolynomial bounded_height_framework_2.V.primcodable_structure Fintype Matrix
open scoped Nat

def bounded_kernel_lift_property {k σ μ ι : Type} [Field k] [Fintype ι] (A : Matrix μ ι (MvPolynomial σ k)) (β : ℕ) : Prop :=
  (∀ x, A *ᵥ x = 0 → x ∈ Submodule.span (MvPolynomial σ k) {v | A *ᵥ v = 0 ∧ ∀ i, (v i).totalDegree ≤ β}) ∧
    ∀ (x : ι → MvPolynomial σ k) (e : ℕ), (∀ m, ((A *ᵥ x) m).totalDegree ≤ e) →
      ∃ x', A *ᵥ x' = A *ᵥ x ∧ ∀ i, (x' i).totalDegree ≤ e + β

def uniform_degree_bound_bounded_integral_presentation (n : ℕ) (β : ℕ → ℕ) : Prop := ∀ (g : ℕ) (k μ ι : Type) [Field k] [Infinite k] [Fintype μ] [Fintype ι]
  (A : Matrix μ ι (MvPolynomial (Fin n) k)), card μ + card ι ≤ g → (∀ m i, (A m i).totalDegree ≤ g) → bounded_kernel_lift_property A (β g)

def total_degree_bound_gaussian_theta_transformations_2 : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n + 1, g => total_degree_bound_gaussian_theta_transformations_2 n (10 * (g + 1) ^ 3) + 10 * (g + 1) ^ 3

def degree_preserving_coord_change : Prop := ∀ (k : Type) [Field k] [Infinite k] (n : ℕ) (P : MvPolynomial (Fin (n + 1)) k), P ≠ 0 →
  ∃ ψ : MvPolynomial (Fin (n + 1)) k ≃ₐ[k] MvPolynomial (Fin (n + 1)) k, (∀ Q, (ψ Q).totalDegree = Q.totalDegree) ∧
    (ψ P).coeff (Finsupp.single 0 P.totalDegree) ≠ 0

def mv_poly_division_remainder : Prop := ∀ (k : Type) [Field k] (n : ℕ) (P Q : MvPolynomial (Fin (n + 1)) k),
  P.coeff (Finsupp.single 0 P.totalDegree) ≠ 0 → ∃ q r, Q = P * q + r ∧ q.totalDegree ≤ Q.totalDegree ∧
    r.totalDegree ≤ Q.totalDegree ∧ (r = 0 ∨ r.degreeOf 0 < P.totalDegree)

def adjoint_diagonalization : Prop := ∀ (k σ μ ι : Type) [Field k] [Fintype μ] [Fintype ι] [DecidableEq ι] (g : ℕ)
  (A : Matrix μ ι (MvPolynomial σ k)), card ι ≤ g → (∀ m i, (A m i).totalDegree ≤ g) →
  ∃ (T : Finset ι) (Δ : MvPolynomial σ k) (a : Matrix T μ (MvPolynomial σ k)), Δ ≠ 0 ∧ Δ.totalDegree ≤ g ^ 2 ∧
    (∀ i m, (a i m).totalDegree ≤ g ^ 2) ∧ (∀ i j, ((a * A) i j).totalDegree ≤ g ^ 2) ∧
    (∀ i j : T, (a * A) i j = if i = j then Δ else 0) ∧ ∀ x, (a * A) *ᵥ x = 0 → A *ᵥ x = 0

def degree_bound_inductive_step : Prop := ∀ n β, uniform_degree_bound_bounded_integral_presentation n β → uniform_degree_bound_bounded_integral_presentation (n + 1) fun g => β (10 * (g + 1) ^ 3) + 10 * (g + 1) ^ 3

def field_matrix_nullstellensatz_bound : Prop := ∀ (g : ℕ) (k σ μ ι : Type) [Field k] [Fintype σ] [Fintype μ] [Fintype ι]
  (A : Matrix μ ι (MvPolynomial σ k)), card μ + card ι ≤ g → (∀ m i, (A m i).totalDegree ≤ g) →
    bounded_kernel_lift_property A (total_degree_bound_gaussian_theta_transformations_2 (card σ) g)

def choice_admissibility (g : ℕ) {σ μ ι : Type} [Fintype σ] [Fintype μ] [Fintype ι] (A : Matrix μ ι (MvPolynomial σ ℤ)) : Prop :=
  card σ + card μ + card ι ≤ g ∧ ∀ m i, bounded_height_number_field_conditions g (A m i)

abbrev int_to_ring_map (Λ : Type) [CommRing Λ] {σ : Type} : MvPolynomial σ ℤ →+* MvPolynomial σ Λ := map (Int.castRingHom Λ)

abbrev lifted_ideal (Λ : Type) [CommRing Λ] {σ κ : Type} (f : κ → MvPolynomial σ ℤ) : Ideal (MvPolynomial σ Λ) :=
  Ideal.span (Set.range fun j => int_to_ring_map Λ (f j))

variable (G : ℕ → ℕ)

def subst_degree_bounds : Prop := ∀ n g, n ≤ g → total_degree_bound_gaussian_theta_transformations_2 n g ≤ G g

def nullstellensatz_with_parametric_property (P : ∀ (Λ : Type) [CommRing Λ], Prop) : Prop := ∀ (g : ℕ) (σ μ ι : Type) [Fintype σ] [Fintype μ]
  [Fintype ι] (A : Matrix μ ι (MvPolynomial σ ℤ)), choice_admissibility g A → ∃ (m : ℕ) (B : Matrix ι (Fin m) (MvPolynomial σ ℤ)),
    choice_admissibility (G g) B ∧ A * B = 0 ∧ ∀ (Λ : Type) [CommRing Λ], P Λ → IsUnit ((G g)! : Λ) →
      ∀ x, A.map (int_to_ring_map Λ) *ᵥ x = 0 → ∃ z, B.map (int_to_ring_map Λ) *ᵥ z = x

def nullstellensatz_trivial_property : Prop := nullstellensatz_with_parametric_property G fun _ _ => True

def matrix_solvability_power_of_factorial : Prop := ∀ (g : ℕ) (σ μ ι : Type) [Fintype σ] [Fintype μ] [Fintype ι]
  (A : Matrix μ ι (MvPolynomial σ ℤ)), choice_admissibility g A → ∀ (n : ℕ) (b : μ → MvPolynomial σ ℤ), n ≠ 0 →
    (∃ x, A *ᵥ x = n • b) → ∃ (a : ℕ) (x : ι → MvPolynomial σ ℤ), A *ᵥ x = (G g)! ^ a • b

def rational_solvability_integral_bound : Prop := ∀ (g : ℕ) (σ μ ι : Type) [Fintype σ] [Fintype μ] [Fintype ι]
  (A : Matrix μ ι (MvPolynomial σ ℤ)) (b : μ → MvPolynomial σ ℤ), choice_admissibility g A → (∀ m, bounded_height_number_field_conditions g (b m)) →
  (∃ x, A.map (int_to_ring_map ℚ) *ᵥ x = int_to_ring_map ℚ ∘ b) →
    ∃ (N : ℕ) (x : ι → MvPolynomial σ ℤ), 0 < N ∧ N ≤ G g ∧ (∀ i, bounded_height_number_field_conditions (G g) (x i)) ∧ A *ᵥ x = N • b

def empty_specialization_lifting : Prop := ∀ (g : ℕ) (σ κ : Type) [Fintype σ] [Fintype κ] (f : κ → MvPolynomial σ ℤ),
  card σ + card κ ≤ g → (∀ j, bounded_height_number_field_conditions g (f j)) → (∀ x : σ → ℂ, ∃ j, aeval x (f j) ≠ 0) →
    (((G g)! : ℕ) : MvPolynomial σ ℤ) ∈ Ideal.span (Set.range f)

def bounded_ideal_membership_degree : Prop := ∀ (g : ℕ) (k σ κ : Type) [Field k] [Fintype σ] [Fintype κ] (f : κ → MvPolynomial σ k)
  (h F : MvPolynomial σ k), card σ + card κ ≤ g → (∀ j, (f j).totalDegree ≤ g) → h.totalDegree ≤ g →
  (∃ a, h ^ a * F ∈ Ideal.span (Set.range f)) → ∃ a ≤ F.totalDegree + G g, ∃ c : κ → MvPolynomial σ k,
    h ^ a * F = ∑ j, c j * f j ∧ ∀ j, (c j).totalDegree ≤ G g * (F.totalDegree + 1)

def matrix_ideal_membership_lifting : Prop := ∀ (g : ℕ) (σ μ ι κ : Type) [Fintype σ] [Fintype μ] [Fintype ι] [Fintype κ]
  (A : Matrix μ ι (MvPolynomial σ ℤ)) (f : κ → MvPolynomial σ ℤ), choice_admissibility g A → card κ ≤ g → (∀ j, bounded_height_number_field_conditions g (f j)) →
  ∃ (m : ℕ) (B : Matrix ι (Fin m) (MvPolynomial σ ℤ)), choice_admissibility (G g) B ∧
    (∀ i j, (A * B) i j ∈ Ideal.span (Set.range f)) ∧ ∀ (Λ : Type) [CommRing Λ], IsUnit ((G g)! : Λ) →
      ∀ x, (∀ i, (A.map (int_to_ring_map Λ) *ᵥ x) i ∈ lifted_ideal Λ f) → ∃ z, B.map (int_to_ring_map Λ) *ᵥ z = x

def analytic_extension_into_cone : Prop := ∀ (g : ℕ) (σ κ : Type) [Fintype σ] [Fintype κ] (f : κ → MvPolynomial σ ℤ)
  (h : MvPolynomial σ ℤ), card σ + card κ ≤ g → (∀ j, bounded_height_number_field_conditions g (f j)) → bounded_height_number_field_conditions g h →
  (∀ x, int_to_ring_map ℚ h * x ∈ lifted_ideal ℚ f → x ∈ lifted_ideal ℚ f) →
    ∀ (Λ : Type) [CommRing Λ], IsUnit ((G g)! : Λ) → ∀ x, int_to_ring_map Λ h * x ∈ lifted_ideal Λ f → x ∈ lifted_ideal Λ f

def bounded_integer_coefficient_reduction : Prop := ∀ (g : ℕ) (σ κ ν : Type) [Fintype σ] [Fintype κ] [Fintype ν]
  (f : κ → MvPolynomial σ ℚ) (h : ν → MvPolynomial σ ℚ) (n : ν → ℤ), card σ + card κ + card ν ≤ g →
  (∀ j, (f j).totalDegree ≤ g) → (∀ i, (h i).totalDegree ≤ g) →
  (∀ x, (∑ i, n i • h i) * x ∈ Ideal.span (Set.range f) → x ∈ Ideal.span (Set.range f)) → ∃ n' : ν → ℤ,
    (∀ i, (n' i).natAbs ≤ G g) ∧ ∀ x, (∑ i, n' i • h i) * x ∈ Ideal.span (Set.range f) → x ∈ Ideal.span (Set.range f)

def integral_closure_and_intersection_property {σ : Type} [DecidableEq σ] (I : Ideal (MvPolynomial σ ℤ)) (T : Finset σ) (e : T → MvPolynomial σ ℤ)
    (h : MvPolynomial σ ℤ) (x : σ → ℂ) : Prop := (∀ i, e i ∈ I) ∧ (∀ F ∈ I, h * F ∈ Ideal.span (Set.range e)) ∧
  aeval x (h * (Matrix.of fun i j : T => pderiv (j : σ) (e i)).det) ≠ 0

def affine_cover_data_matrix_quadratic_forms : Prop := ∀ (g : ℕ) (σ κ : Type) [Fintype σ] [DecidableEq σ] [Fintype κ] (f : κ → MvPolynomial σ ℤ)
  (T : Finset σ) (x : σ → ℂ), card σ + card κ ≤ g → (∀ j, bounded_height_number_field_conditions g (f j)) → (∀ j, aeval x (f j) = 0) →
  (∃ e h, integral_closure_and_intersection_property (Ideal.span (Set.range f)) T e h x) →
    ∃ (s : T → κ) (h : MvPolynomial σ ℤ), bounded_height_number_field_conditions (G g) h ∧ integral_closure_and_intersection_property (Ideal.span (Set.range f)) T (f ∘ s) h x

def theta_algebraicity_bound_property : Prop := nullstellensatz_trivial_property G ∧ matrix_solvability_power_of_factorial G ∧ rational_solvability_integral_bound G ∧ empty_specialization_lifting G ∧ bounded_ideal_membership_degree G ∧ matrix_ideal_membership_lifting G ∧
  analytic_extension_into_cone G ∧ bounded_integer_coefficient_reduction G ∧ affine_cover_data_matrix_quadratic_forms G

def four_hypotheses_imply_degree_bound_step : Prop := degree_preserving_coord_change → mv_poly_division_remainder → adjoint_diagonalization → degree_bound_inductive_step
def degree_step_implies_field_nullstellensatz : Prop := degree_bound_inductive_step → field_matrix_nullstellensatz_bound
def level_relation_implies_bound_monotonicity : Prop := ∀ G G', level_relation 1 G G' → subst_degree_bounds G'
def nullstellensatz_lift_preserves_field_property : Prop := field_matrix_nullstellensatz_bound → ∀ G G', Lift G G' → subst_degree_bounds G → nullstellensatz_with_parametric_property G' fun Λ _ => IsField Λ
def lift_preserves_field_to_opaque : Prop := ∀ G G', Lift G G' → nullstellensatz_with_parametric_property G (fun Λ _ => IsField Λ) → matrix_solvability_power_of_factorial G'
def lift_preserves_field_and_opaque_to : Prop := ∀ G G', Lift G G' → nullstellensatz_with_parametric_property G (fun Λ _ => IsField Λ) → matrix_solvability_power_of_factorial G → nullstellensatz_trivial_property G'
def lift_preserves_to_under_hypothesis_bounded_integral_presentation_2 : Prop := field_matrix_nullstellensatz_bound → ∀ G G', Lift G G' → subst_degree_bounds G → rational_solvability_integral_bound G'
def lift_preserves_to_bounded_integral_presentation_2 : Prop := ∀ G G', Lift G G' → rational_solvability_integral_bound G → empty_specialization_lifting G'
def implies_derivation_adjustment : Prop := field_matrix_nullstellensatz_bound → ∀ G G', Lift G G' → subst_degree_bounds G → bounded_ideal_membership_degree G'
def lift_preserves_to_bounded_integral_presentation_3 : Prop := ∀ G G', Lift G G' → nullstellensatz_trivial_property G → matrix_ideal_membership_lifting G'
def prop_h_cone_bound_implication_chain : Prop := ∀ G G', Lift G G' → matrix_ideal_membership_lifting G → rational_solvability_integral_bound G → analytic_extension_into_cone G'
def lift_preserves_to_under_hypothesis_bounded_integral_presentation_4 : Prop := field_matrix_nullstellensatz_bound → ∀ G G', Lift G G' → subst_degree_bounds G → bounded_integer_coefficient_reduction G'
def height_bound_to_roth : Prop := ∀ G G', Lift G G' → matrix_ideal_membership_lifting G → affine_cover_data_matrix_quadratic_forms G'

end bounded_height_framework_2.bounded_integral_presentation
