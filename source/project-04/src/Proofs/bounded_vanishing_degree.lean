import Proofs.admissible_height_measure
import Proofs.prime_variety_dimension

set_option autoImplicit false
noncomputable section
namespace bounded_degree_ideal_bounds.bounded_vanishing_limit
open MvPolynomial MeasureTheory Filter Topology special_subvariety_dynamical_conjectures analytic_box_measure_dynamics.A
open scoped ENNReal
section
variable {k ι κ α : Type} [Field k]
def variety_closure_bounded_vanishing_limit (T : Set (ι → k)) : Set (ι → k) := {x | ∀ P : MvPolynomial ι k, (∀ y ∈ T, eval y P = 0) → eval x P = 0}
def variety_of_ideal (q : α → MvPolynomial ι k) (w : MvPolynomial ι k) : Set (ι → k) := {x | (∀ a, eval x (q a) = 0) ∧ eval x w ≠ 0}
def frame_sum (s : κ → MvPolynomial ι k) (x : ι → k) : κ → k := fun j => eval x (s j)
def bounded_by_m (C : ℕ) (T : Set (ι → k)) : Prop := ∀ x, (∀ A : MvPolynomial ι k, A.totalDegree ≤ C → (∀ y ∈ T, eval y A = 0) → eval x A = 0) → x ∈ variety_closure_bounded_vanishing_limit T
def prime_set (T : Set (ι → k)) : Prop := T.Nonempty ∧ ∀ A B : MvPolynomial ι k, (∀ x ∈ T, eval x (A * B) = 0) → (∀ x ∈ T, eval x A = 0) ∨ ∀ x ∈ T, eval x B = 0
def all_homogeneous_bounded_vanishing_limit (q : α → MvPolynomial ι k) : Prop := ∀ a, ∃ e, (q a).IsHomogeneous e
end
def bounded_gr_bner_basis : Prop := ∀ (O k σ : Type) [CommRing O] [IsNoetherianRing O] [Field k] [Finite σ] (m : MonomialOrder.{0, 0} σ) (J : Ideal (MvPolynomial σ O)), ∃ G : Finset (MvPolynomial σ O),
  ∀ (φ : O →+* k), ∀ p ∈ J, map φ p ≠ 0 → ∃ g ∈ G, g ∈ J ∧ map φ g ≠ 0 ∧ m.degree (map φ g) ≤ m.degree (map φ p)
def uniform_bounded_vanishing : Prop := ∀ (k ι κ : Type) [Field k] [IsAlgClosed k] [Fintype ι] [Fintype κ] (D : ℕ), ∃ C, ∀ (α : Type) (π : κ → ι) (q : α → MvPolynomial ι k) w,
  (∀ a, (q a).totalDegree ≤ D) → w.totalDegree ≤ D → bounded_by_m C ((· ∘ π) '' variety_of_ideal q w)
def ultrafilter_fatou : Prop := ∀ (X : Type) [MeasurableSpace X] (P : Measure X) [IsProbabilityMeasure P] (U : Ultrafilter ℕ), ↑U ≤ (atTop : Filter ℕ) →
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (τ : Ω → ℕ → X), IsProbabilityMeasure μ ∧ ∀ f : ℕ → X → ℝ≥0∞, (∀ i, Measurable (f i)) →
    Measurable (fun ω => liminf (fun i => f i (τ ω i)) U) ∧ ∫⁻ ω, liminf (fun i => f i (τ ω i)) U ∂μ ≤ liminf (fun i => ∫⁻ x, f i x ∂P) U
def group_assignment_family : Prop := ∀ (A : admissible_data_complex_height_admissible_measure) n (c : Fin (n + 1) → ℂ) (a : ℂ), c ≠ 0 → ∑ j, c j * a ^ (j : ℕ) = 0 → A.h ![1, a] ≤ A.h c + Real.log (n + 1)
def height_via_embedding : Prop := ∃ (A : admissible_data_complex_height_admissible_measure) (j : dual_algebraic_closure_Q →+* ℂ), ∀ (κ : Type) [Fintype κ] (x : κ → dual_algebraic_closure_Q), x ≠ 0 → log_height_with_one x = A.h (j ∘ x)
structure approximate_ring_hom_structure where
  U : Ultrafilter ℕ
  r : ℕ → ℂ → dual_algebraic_closure_Q
  top : ↑U ≤ (atTop : Filter ℕ)
  hom : (∀ i, r i 0 = 0 ∧ r i 1 = 1) ∧ ∀ a b, ∀ᶠ i in U, r i (a + b) = r i a + r i b ∧ r i (a * b) = r i a * r i b
structure bounded_height_hom_structure extends approximate_ring_hom_structure where
  surjective_cover : ∀ y : ℕ → dual_algebraic_closure_Q, (∃ B, ∀ᶠ i in U, log_height_with_one ![1, y i] ≤ B) ↔ ∃ a, ∀ᶠ i in U, r i a = y i
structure structure_good_function extends bounded_height_hom_structure where
  A : admissible_data_complex_height_admissible_measure
  ht : ∀ (κ : Type) [Fintype κ] (x : κ → ℂ), x ≠ 0 → Tendsto (fun i => log_height_with_one (r i ∘ x)) U (𝓝 (A.h x))
def approximate_ring_hom_structure.conditional_on_K_parameters (L : approximate_ring_hom_structure) (i : ℕ) {ι : Type} (P : place_type_measure_minkowski_constructions ι) : MvPolynomial ι dual_algebraic_closure_Q := ∑ m ∈ P.support, monomial m (L.r i (P.coeff m))
def bounded_set_finiteness : Prop := Nonempty bounded_height_hom_structure
def exists_convergent_height_hom : Prop := Nonempty structure_good_function
def limit_lifting_implication_chain : Prop := height_via_embedding → height_axiom_system_complex_height_admissible_measure → pushforward_measure_on_galois_exists → ultrafilter_fatou → bounded_set_finiteness → exists_convergent_height_hom
def limit_system_def : Prop := ∀ L : approximate_ring_hom_structure, (∀ a ≠ 0, ∀ᶠ i in L.U, L.r i a ≠ 0) ∧ ∀ (ι : Type) (P : place_type_measure_minkowski_constructions ι), (∀ i, (∀ m, (L.conditional_on_K_parameters i P).coeff m = L.r i (P.coeff m)) ∧ (L.conditional_on_K_parameters i P).totalDegree ≤ P.totalDegree ∧
    (∀ e, P.IsHomogeneous e → (L.conditional_on_K_parameters i P).IsHomogeneous e) ∧ (∀ a, L.conditional_on_K_parameters i (C a : place_type_measure_minkowski_constructions ι) = C (L.r i a)) ∧ ∀ j, L.conditional_on_K_parameters i (X j : place_type_measure_minkowski_constructions ι) = X j) ∧
  (∀ Q, ∀ᶠ i in L.U, L.conditional_on_K_parameters i (P + Q) = L.conditional_on_K_parameters i P + L.conditional_on_K_parameters i Q ∧ L.conditional_on_K_parameters i (P - Q) = L.conditional_on_K_parameters i P - L.conditional_on_K_parameters i Q ∧ L.conditional_on_K_parameters i (P * Q) = L.conditional_on_K_parameters i P * L.conditional_on_K_parameters i Q) ∧
  (∀ x, ∀ᶠ i in L.U, eval (L.r i ∘ x) (L.conditional_on_K_parameters i P) = L.r i (eval x P)) ∧ ∀ (κ : Type) (s : ι → place_type_measure_minkowski_constructions κ), ∀ᶠ i in L.U, L.conditional_on_K_parameters i (bind₁ s P) = bind₁ (L.conditional_on_K_parameters i ∘ s) (L.conditional_on_K_parameters i P)
def isolated_zero_encard_bound : Prop := ∀ (L : approximate_ring_hom_structure) (c : Finset ℂ), ∃ e : ℂ ≃+* Germ (L.U : Filter ℕ) dual_algebraic_closure_Q, ∀ a ∈ c, e a = (↑fun i => L.r i a : Germ (L.U : Filter ℕ) dual_algebraic_closure_Q)
def zero_set_containment_preserved : Prop := ∀ (L : approximate_ring_hom_structure) (ι α γ : Type) (κ β : γ → Type) [Finite ι] [Finite α] [Finite γ] [∀ c, Finite (κ c)] [∀ c, Finite (β c)] (P : α → place_type_measure_minkowski_constructions ι) w (π : ∀ c, ι → κ c)
  (Q : ∀ c, β c → place_type_measure_minkowski_constructions (κ c)) (v : ∀ c, place_type_measure_minkowski_constructions (κ c)), variety_of_ideal P w ⊆ ⋃ c, (· ∘ π c) '' variety_of_ideal (Q c) (v c) →
    ∀ᶠ i in L.U, variety_of_ideal (L.conditional_on_K_parameters i ∘ P) (L.conditional_on_K_parameters i w) ⊆ ⋃ c, (· ∘ π c) '' variety_of_ideal (L.conditional_on_K_parameters i ∘ Q c) (L.conditional_on_K_parameters i (v c))
def fiber_containment_preserved : Prop := ∀ (L : approximate_ring_hom_structure) (ι κ α β μ ν : Type) [Fintype ι] [Fintype κ] [Finite α] [Finite β] [Fintype μ] [Finite ν] (P : α → place_type_measure_minkowski_constructions ι) w (Q : β → place_type_measure_minkowski_constructions κ) v
  (a : μ → ι) (b : ν → ι) (a' : μ → κ) (b' : ν → κ), (∀ x ∈ variety_of_ideal P w, x ∘ a ∈ variety_closure_bounded_vanishing_limit ((· ∘ a') '' {z ∈ variety_of_ideal Q v | z ∘ b' = x ∘ b})) →
    ∀ᶠ i in L.U, ∀ x ∈ variety_of_ideal (L.conditional_on_K_parameters i ∘ P) (L.conditional_on_K_parameters i w), x ∘ a ∈ variety_closure_bounded_vanishing_limit ((· ∘ a') '' {z ∈ variety_of_ideal (L.conditional_on_K_parameters i ∘ Q) (L.conditional_on_K_parameters i v) | z ∘ b' = x ∘ b})
def prime_divisor_transfer : Prop := ∀ (L : approximate_ring_hom_structure) (ι α : Type) [Fintype ι] [Finite α] (q : α → place_type_measure_minkowski_constructions ι) w, prime_set (variety_of_ideal q w) → ∀ᶠ i in L.U, prime_set (variety_of_ideal (L.conditional_on_K_parameters i ∘ q) (L.conditional_on_K_parameters i w))
def zero_set_dimension_preserved : Prop := ∀ (L : approximate_ring_hom_structure) (ι α : Type) [Fintype ι] [Finite α] (q : α → place_type_measure_minkowski_constructions ι) w, ∀ᶠ i in L.U, dim (variety_of_ideal (L.conditional_on_K_parameters i ∘ q) (L.conditional_on_K_parameters i w)) = dim (variety_of_ideal q w)
def finite_zero_set_witness : Prop := ∀ (L : approximate_ring_hom_structure) (ι α : Type) [Fintype ι] [Finite α] (q : α → place_type_measure_minkowski_constructions ι) w (T : Set (ι → ℂ)) D, variety_of_ideal q w ⊆ variety_closure_bounded_vanishing_limit T → ∃ S : Finset (ι → ℂ), ↑S ⊆ T ∧
  ∀ᶠ i in L.U, ∀ A : MvPolynomial ι dual_algebraic_closure_Q, A.totalDegree ≤ D → (∀ y ∈ S, eval (L.r i ∘ y) A = 0) → ∀ x ∈ variety_of_ideal (L.conditional_on_K_parameters i ∘ q) (L.conditional_on_K_parameters i w), eval x A = 0
def ultrametric_germ_davenport : Prop := ∀ (L : bounded_height_hom_structure) (ι κ α : Type) [Fintype ι] [Fintype κ] [Finite α] (q : α → place_type_measure_minkowski_constructions ι) (s : κ → place_type_measure_minkowski_constructions ι) (e : ℕ), (∀ j, (s j).IsHomogeneous e) → ∃ c : ℝ, ∀ᶠ i in L.U,
  ∀ x : ι → dual_algebraic_closure_Q, x ≠ 0 → (frame_sum (L.conditional_on_K_parameters i ∘ s) x ≠ 0 → log_height_with_one (frame_sum (L.conditional_on_K_parameters i ∘ s) x) ≤ e * log_height_with_one x + c) ∧ (all_homogeneous_bounded_vanishing_limit q → (∀ y ∈ variety_of_ideal q 1, frame_sum s y = 0 → y = 0) → x ∈ variety_of_ideal (L.conditional_on_K_parameters i ∘ q) 1 →
    frame_sum (L.conditional_on_K_parameters i ∘ s) x ≠ 0 ∧ e * log_height_with_one x ≤ log_height_with_one (frame_sum (L.conditional_on_K_parameters i ∘ s) x) + c)
def kigami_limit_function {κ : Type} [Finite κ] (F : κ → MvPolynomial κ dual_algebraic_closure_Q) (d : ℕ) (x : κ → dual_algebraic_closure_Q) : ℝ := limUnder atTop fun l : ℕ => log_height_with_one ((frame_sum F)^[l] x) / (d : ℝ) ^ l
def kigami_limit_properties_bounded_vanishing_limit : Prop := ∀ (L : bounded_height_hom_structure) (κ α : Type) [Fintype κ] [Finite α] d (q : α → place_type_measure_minkowski_constructions κ) (F : κ → place_type_measure_minkowski_constructions κ), 2 ≤ d → (∀ j, (F j).IsHomogeneous d) → all_homogeneous_bounded_vanishing_limit q →
  (∀ y ∈ variety_of_ideal q 1, frame_sum F y ∈ variety_of_ideal q 1 ∧ (frame_sum F y = 0 → y = 0)) → ∃ c : ℝ, ∀ᶠ i in L.U, let G := L.conditional_on_K_parameters i ∘ F; ∀ x ∈ variety_of_ideal (L.conditional_on_K_parameters i ∘ q) 1, x ≠ 0 → frame_sum G x ∈ variety_of_ideal (L.conditional_on_K_parameters i ∘ q) 1 ∧ frame_sum G x ≠ 0 ∧
    Tendsto (fun l : ℕ => log_height_with_one ((frame_sum G)^[l] x) / (d : ℝ) ^ l) atTop (𝓝 (kigami_limit_function G d x)) ∧ |log_height_with_one x - kigami_limit_function G d x| ≤ c ∧ 0 ≤ kigami_limit_function G d x ∧ kigami_limit_function G d (frame_sum G x) = d * kigami_limit_function G d x ∧
      ∀ t : dual_algebraic_closure_Q, t ≠ 0 → kigami_limit_function G d (t • x) = kigami_limit_function G d x
def norm_bounds_eventual_version : Prop := ∀ (L : approximate_ring_hom_structure) (ι κ α : Type) [Fintype ι] [Fintype κ] [Finite α] (q : α → place_type_measure_minkowski_constructions ι) (s : κ → place_type_measure_minkowski_constructions ι) (e : ℕ), (∀ j, (s j).IsHomogeneous e) → ∀ᶠ i in L.U, ∃ c : ℝ,
  ∀ x : ι → dual_algebraic_closure_Q, x ≠ 0 → (frame_sum (L.conditional_on_K_parameters i ∘ s) x ≠ 0 → log_height_with_one (frame_sum (L.conditional_on_K_parameters i ∘ s) x) ≤ e * log_height_with_one x + c) ∧ (all_homogeneous_bounded_vanishing_limit q → (∀ y ∈ variety_of_ideal q 1, frame_sum s y = 0 → y = 0) → x ∈ variety_of_ideal (L.conditional_on_K_parameters i ∘ q) 1 →
    frame_sum (L.conditional_on_K_parameters i ∘ s) x ≠ 0 ∧ e * log_height_with_one x ≤ log_height_with_one (frame_sum (L.conditional_on_K_parameters i ∘ s) x) + c)
def kigami_limit_eventual_version : Prop := ∀ (L : approximate_ring_hom_structure) (κ α : Type) [Fintype κ] [Finite α] d (q : α → place_type_measure_minkowski_constructions κ) (F : κ → place_type_measure_minkowski_constructions κ), 2 ≤ d → (∀ j, (F j).IsHomogeneous d) → all_homogeneous_bounded_vanishing_limit q →
  (∀ y ∈ variety_of_ideal q 1, frame_sum F y ∈ variety_of_ideal q 1 ∧ (frame_sum F y = 0 → y = 0)) → ∀ᶠ i in L.U, ∃ c : ℝ, let G := L.conditional_on_K_parameters i ∘ F; ∀ x ∈ variety_of_ideal (L.conditional_on_K_parameters i ∘ q) 1, x ≠ 0 → frame_sum G x ∈ variety_of_ideal (L.conditional_on_K_parameters i ∘ q) 1 ∧ frame_sum G x ≠ 0 ∧
    Tendsto (fun l : ℕ => log_height_with_one ((frame_sum G)^[l] x) / (d : ℝ) ^ l) atTop (𝓝 (kigami_limit_function G d x)) ∧ |log_height_with_one x - kigami_limit_function G d x| ≤ c ∧ 0 ≤ kigami_limit_function G d x ∧ kigami_limit_function G d (frame_sum G x) = d * kigami_limit_function G d x ∧
      ∀ t : dual_algebraic_closure_Q, t ≠ 0 → kigami_limit_function G d (t • x) = kigami_limit_function G d x
def cost_structure (A : admissible_data_complex_height_admissible_measure) {N d : ℕ} (f : homogeneous_triple_with_trivial_zero ℂ N d) (Z : Set (Fin (N + 1) → ℂ)) : Prop := ∀ ε > (0 : ℝ), is_dense_in {x | ∀ᶠ l in atTop, A.h (f.ack_le_add_iter^[l] x) ≤ ε * d ^ l} Z
def attractor_norm_comparison : Prop := ∀ (L : approximate_ring_hom_structure) (A : admissible_data_complex_height_admissible_measure) N d (f : homogeneous_triple_with_trivial_zero ℂ N d) n (q : Fin n → place_type_measure_minkowski_constructions (Fin (N + 1))), 2 ≤ d → all_homogeneous_bounded_vanishing_limit q → smooth_proper_scheme_over_field (variety_of_ideal q 1 \ {0}) →
  cost_structure A f (variety_of_ideal q 1 \ {0}) → ∃ (w : _) (e : ℕ), 0 < e ∧ w.IsHomogeneous e ∧ (variety_of_ideal q w).Nonempty ∧ ∀ y ∈ variety_of_ideal q w, ∃ C : ℝ,
    ∀ᶠ i in L.U, ∀ δ > 0, variety_of_ideal (L.conditional_on_K_parameters i ∘ q) (L.conditional_on_K_parameters i w) ⊆ variety_closure_bounded_vanishing_limit {z ∈ variety_of_ideal (L.conditional_on_K_parameters i ∘ q) (L.conditional_on_K_parameters i w) | kigami_limit_function (L.conditional_on_K_parameters i ∘ f.F) d z ≤ C * kigami_limit_function (L.conditional_on_K_parameters i ∘ f.F) d (L.r i ∘ y) + δ}
end bounded_degree_ideal_bounds.bounded_vanishing_limit
