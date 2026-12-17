import Proofs.algebraic_independence_transfer_3

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.H
open Matrix Complex MvPolynomial almost_complex_lattice_automorphic.data_bundle_almost_complex_lattice_automorphic Filter Topology Metric
open matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds (over_element_in_subring integral_closure_with_rationals kernel_sub val eval_ring_hom_transcendence_valuation_bounds_3 lattice_reindexing_linear_maps integer_matrix_properties IC presentation_data_descent_data_frobenius_lifting good_element_structure_valuation_integral_closure_convergence truncation_cone_approximation)
open matrix_quadratic_form_bounds.number_theoretic_transfer (size_bound_class int_to_complex_polynomial bounded_rational_point zero_t fraction_ring_embedding lift_zmod_equidistribution_approximation bounded_prime_ideal matrix_to_complex rename_polynomial_with_factor valuation_ring_contraction)
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (bounded_coefficient_condition_bounded_growth_radical)
open matrix_quadratic_form_bounds.F (proportional_entries_from)
open almost_complex_lattice_automorphic.group_action_analytic_solution (main_structure_unitary_approximation_setup chart_data_structure full_point approximation_structure_probabilistic_independence_bounds good_set_conditions fiber_action_on_point extend_action multiplicative_submultiplicative upper_triangle_function)
variable (D : data_bundle_almost_complex_lattice_automorphic)
def Eqv (κ : ℝ) (y y' : vec_2 D.n ℝ) : Prop := ∀ x, x ⬝ᵥ D.real_quadratic_operator y' *ᵥ x ≤ κ * (x ⬝ᵥ D.real_quadratic_operator y *ᵥ x) ∧ x ⬝ᵥ D.real_quadratic_operator y *ᵥ x ≤ κ * (x ⬝ᵥ D.real_quadratic_operator y' *ᵥ x)
def unimodular_closure_property (U : nat_le_mul_class D.n) (y : vec_2 D.n ℝ) : Prop := D.good_sequence_properties U y ∧ ∀ x ∈ U, ∀ x' ∈ U, ad D.L ℚ x *ᵥ x' ∈ D.minimal_sub_object y
def choice_admissibility (y : vec_2 D.n ℝ) (Y : ℝ) : Prop := ∃ (U : nat_le_mul_class D.n) (X : ℕ), U ≠ ⊥ ∧ D.stewart_theorem_identity U y ∧ U ≤ D.minimal_sub_object y ∧ D.valuation_divisibility_property_bounded_integer_matrix_constructions U X ∧ (X : ℝ) ≤ Y
def structure_good_function (β : ℂ → vec_2 D.n ℝ) (b : vec_2 D.n ℝ) : Prop := b ∈ D.X ∧ Tendsto (fun y : ℝ => β (y * I)) atTop (𝓝 b)
def strong_valuation_condition (β : ℂ → vec_2 D.n ℝ) : Prop := ∃ B : ℝ, ∃ᶠ y : ℝ in atTop, ∃ γ ∈ D.tag_of 3, ‖multiplicative_action_instance γ (β (y * I))‖ ≤ B
structure e7_structure (g : main_structure_unitary_approximation_setup) where
  pt : Bool → upper_triangle_function g → vec_2 D.n ℝ
  ρ : Bool → multiplicative_submultiplicative g →* D.tag_of 3
  mem : ∀ j, ∀ v ∈ g.X, pt j v ∈ D.X ∧ ∀ γ, pt j (extend_action γ v) = multiplicative_action_instance (ρ j γ).1 (pt j v)
  analytic : ∀ j, AnalyticOnNhd ℂ (fun v => D.co D.y₀ (pt j v)) g.X
variable {D} {g : main_structure_unitary_approximation_setup}
def finite_covering_number {d e : Type} (X : ℝ) (S : Set (full_point g d e)) (Γ : Subgroup (multiplicative_submultiplicative g)) : Prop :=
  ∀ w, ∃ T : Finset (approximation_structure_probabilistic_independence_bounds g e), (T.card : ℝ) ≤ X ∧ (∀ q ∈ T, (w, q) ∈ S) ∧ ∀ q, (w, q) ∈ S → ∃ γ ∈ Γ, fiber_action_on_point γ q ∈ T
def analytic_section_into_set {d e : Type} [Fintype e] (S : Set (full_point g (Option d) e)) (r : ℝ) (y : d → ℂ) (β : ℂ → approximation_structure_probabilistic_independence_bounds g e) : Prop :=
  AnalyticOnNhd ℂ β bounded_coefficient_condition_bounded_growth_radical ∧ ∀ u ∈ bounded_coefficient_condition_bounded_growth_radical, (zero_t r y u, β u) ∈ S
def growth_and_diophantine_condition {d e : Type} (R : e7_structure D g) (c₀ : ℕ) (X : ℝ) (S : Set (full_point g d e)) : Prop := ∀ Z : ℝ, 0 ≤ Z → ∀ p ∈ S, bounded_rational_point Z p.1 →
  (∃ N, D.bound_predicate (R.pt false p.2.1) N ∧ (N : ℝ) ≤ (X + Z) ^ c₀) ∧ ∃ γ ∈ D.tag_of 3, ‖multiplicative_action_instance γ (R.pt false p.2.1)‖ ≤ Real.exp ((X + Z) ^ c₀)
structure hypothesis_data {d e : Type} [Fintype e] (R : e7_structure D g) (h : MvPolynomial (Option d) ℂ) (S : Set (full_point g (Option d) e))
    (Γ : Subgroup (multiplicative_submultiplicative g)) (X r : ℝ) (y : d → ℂ) (n : ℕ) (β : Fin n → ℂ → approximation_structure_probabilistic_independence_bounds g e) (affine_transform : Fin n → ℕ) (T : Fin n → Γ) : Prop where
  ind : AlgebraicIndependent ℚ y
  pos : 0 < r
  ne : ∀ u ∈ bounded_coefficient_condition_bounded_growth_radical, eval (zero_t r y u) h ≠ 0
  card : (n : ℝ) ≤ X
  commutator_x : ∀ i, analytic_section_into_set S r y (β i)
  all : ∀ β', analytic_section_into_set S r y β' → ∃ i, ∃ γ ∈ Γ, ∀ u ∈ bounded_coefficient_condition_bounded_growth_radical, β' u = fiber_action_on_point γ (β i u)
  bounded_iff_threshold : ∀ u ∈ bounded_coefficient_condition_bounded_growth_radical, ∀ q, (zero_t r y u, q) ∈ S → ∃ β', analytic_section_into_set S r y β' ∧ β' u = q
  affine_transform : ∀ i, 0 < affine_transform i ∧ (affine_transform i : ℝ) ≤ X ∧ ∀ u ∈ bounded_coefficient_condition_bounded_growth_radical, β i (u + affine_transform i) = fiber_action_on_point (T i).1 (β i u)
  teichm_ller_lift : ∀ i j, IsNilpotent ((R.ρ j (T i)).1.1 - 1)
  lim : ∀ i j, R.ρ j (T i) = 1 → ∃ b, structure_good_function D (fun u => R.pt j (β i u).1) b
  one_point_determinant_nonzero : ∀ i j, strong_valuation_condition D (fun u => R.pt j (β i u).1) → R.ρ j (T i) = 1
def lam (R : e7_structure D g) (l : ℕ) (v v' : sq_matrix D.n (ZMod l)) (κ : D.tag_of 3) (T γ : multiplicative_submultiplicative g) : Bool → Prop
  | true => gamma_existence_2 l (R.ρ true γ * κ * (R.ρ false γ)⁻¹).1.1 * v = v' * gamma_existence_2 l (R.ρ true γ * κ * (R.ρ false γ)⁻¹).1.1
  | false => Commute (gamma_existence_2 l (R.ρ false (γ * T * γ⁻¹)).1.1) v
def finite_chart_decomposition : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) (c₀ : ℕ) (d : Type) [Fintype d], ∃ c : ℕ, ∀ (g : main_structure_unitary_approximation_setup) (R : e7_structure D g) (e : Type) [Fintype e] (X : ℝ)
  (h : MvPolynomial (Option d) ℤ) (S : Set (full_point g (Option d) e)) (Γ : Subgroup (multiplicative_submultiplicative g)), 2 ≤ X → size_bound_class X h →
  MvPolynomial.X none ∣ h → good_set_conditions (int_to_complex_polynomial h) S Γ → IsConnected S → (∀ γ ∈ Γ, ∀ j, congruent_mod_n 4 (R.ρ j γ).1.1 1) → finite_covering_number X S Γ →
  growth_and_diophantine_condition R c₀ X S → ∃ r y n β affine_transform T, hypothesis_data R (int_to_complex_polynomial h) S Γ X r y n β affine_transform T ∧
    ∀ s ∈ S, ∀ U (N : ℕ) v (K : ℕ) (κ : Fin n → D.tag_of 3), unimodular_closure_property D U (R.pt false s.2.1) → D.projection_structure_step_filtration_projection U N v → (N : ℝ) ≤ Real.exp X →
      choice_admissibility D (R.pt false s.2.1) (X ^ c) ∨ ∃ sc_reaches_class : ℕ, 0 < sc_reaches_class ∧ (sc_reaches_class : ℝ) ≤ Real.exp ((X + K) ^ c) ∧
        ∀ l : ℕ, l.Prime → ¬ l ∣ sc_reaches_class → ∀ i v',
          ((∃ b, structure_good_function D (fun u => R.pt false (β i u).1) b ∧ structure_good_function D (fun u => R.pt true (β i u).1) (multiplicative_action_instance (κ i).1 b)) →
            R.pt true s.2.1 ≠ multiplicative_action_instance (κ i).1 (R.pt false s.2.1) → fraction_ring_embedding K c fun γ : Γ => lam R l (gamma_existence_2 l v) v' (κ i) (T i) γ true) ∧
          (R.ρ false (T i) ≠ 1 → fraction_ring_embedding K c fun γ : Γ => lam R l (gamma_existence_2 l v) v' (κ i) (T i) γ false)

variable (C : D.galois_descent_data_approximation_admissibility) {m n : ℕ}
structure index_data_structure (m : ℕ) where
  (z ζ : Fin m)
  χ : Bool → Fin m
  u : Bool → Fin (C.r 3) → Fin m
  ρ : Fin (C.r 3) → Fin m
  μ : Finset (Fin (C.r 3)) → Fin m
  c₀ : Fin (C.r 3)
  t : Bool
variable {C} (I : index_data_structure C m)
def Is {F : Type} [CommRing F] (X : ℕ) (ξ : Fin m → F) : Prop :=
  (∃ T ∈ C.𝒯 3, ∃ A ≤ X, (I.t → A = 0) ∧ ∀ j, ξ (I.χ j) * ∏ c ∈ T, ξ (I.u j c) = ξ I.z ^ A) ∧
  (I.t → (∃ c, ξ I.z = ξ (I.u false c) - ξ (I.u true c)) ∧ ∀ c, ξ (I.u false c) - ξ (I.u true c) = ξ I.z * ξ (I.ρ c)) ∧
  (¬ I.t → ∀ T ∈ C.𝒯 3, ∏ c ∈ T, ξ (I.u false c) = ξ I.z * ξ (I.μ T))
def shift_le_x (ζ : ℂ) (x : Bool → vec_2 D.n ℝ) (ξ : Fin m → ℂ) : Prop := ξ I.ζ = ζ ∧
  ∀ j, x j ∈ D.X ∧ C.θ 3 (x j) I.c₀ ≠ 0 ∧ ∀ c, ξ (I.u j c) = proportional_entries_from (C.θ 3) I.c₀ (x j) c
section
variable {ζ : ℂ} {m₀ l Y : ℕ} (Λ : AuxiliaryDataStructure C ζ m₀ l Y) (v v' : sq_matrix D.n (ZMod l)) {F : Type} [Field F]
abbrev AuxiliaryDataStructure.A := Fin m₀ × Fin Λ.k
def projection_pair_data (U : Bool → Λ.A → F) (O : ValuationSubring F) (g : Λ.G) : Prop := ∀ a, O.valuation (U false a - Λ.iterated_power_tower_bounded_height_finiteness g (U true) a) < 1
def main_structure_valuation_subgroup_factorization (g : Λ.G) : Prop := ∃ E, ¬ l ∣ E ∧ Commute (Λ.red g ^ E) v
def valuation_approximation_transcendence_main_hypotheses {A : Type} (ξ : Fin m → F) (U U' : A → F) (O : ValuationSubring F) : Prop := ∀ P Q : MvPolynomial (Fin m ⊕ A) ℤ,
  (aeval (Sum.elim ξ U) P = 0 ↔ aeval (Sum.elim ξ U') P = 0) ∧ (aeval (Sum.elim ξ U) P / aeval (Sum.elim ξ U) Q ∈ O →
    O.valuation (aeval (Sum.elim ξ U') P / aeval (Sum.elim ξ U') Q - aeval (Sum.elim ξ U) P / aeval (Sum.elim ξ U) Q) < 1)
def matroid_structure_entropy_decomposition_determinant_4 (ξ : Fin m → F) (U : Bool → Λ.A → F) (O : ValuationSubring F) : Bool → Prop
  | true => ∃ g, projection_pair_data Λ U O g ∧ Λ.red g * v = v' * Λ.red g
  | false => ∀ g, valuation_approximation_transcendence_main_hypotheses ξ (U false) (Λ.iterated_power_tower_bounded_height_finiteness g (U false)) O → main_structure_valuation_subgroup_factorization Λ v g
structure TransferData (L : Type) [Field L] where
  U : Bool → Λ.A → L
  j : L →+* ℂ
  x : Bool → vec_2 D.n ℝ
variable {Λ} {L : Type} [Field L] [CharZero L]
def TransferData.compat_2 (G : TransferData Λ L) (φ : L → ℂ) (x : Bool → vec_2 D.n ℝ) : Prop := ∀ j a, φ (G.U j a) = Λ.U I.c₀ (x j) a
def TransferData.base_change_data (G : TransferData Λ L) (ξ : Fin m → L) : Prop := shift_le_x I ζ G.x (fun i => G.j (ξ i)) ∧ G.compat_2 I G.j G.x
def TransferData.K (G : TransferData Λ L) (T : Fin (n + 1) → L) (ξ : Fin m → L) : IntermediateField (kernel_sub T) L :=
  IntermediateField.adjoin (kernel_sub T) (Set.range ξ ∪ Set.range (G.U false) ∪ Set.range (G.U true))
variable (Λ)
def symplectic_family_condition (P : ℕ) (x : Bool → vec_2 D.n ℝ) (S : Fin m → ℂ) (w : ValuationSubring ℂ) : Bool → Prop
  | true => ∀ g, projection_pair_data Λ (fun j => Λ.U I.c₀ (x j)) w g → Λ.red g * v = v' * Λ.red g
  | false => ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (ξ : Fin m → L) (G : TransferData Λ L) (ev : IC (Set.range ξ) →+* ℂ),
      G.base_change_data I ξ → G.compat_2 I (val ev) x → (∀ i, val ev (ξ i) = S i) →
      (∀ f : MvPolynomial (Fin m) ℤ, integer_matrix_properties f P (2 ^ P) → aeval S f = 0 → aeval ξ f = 0) → ∃ s : Finset (IC (Set.range ξ)),
        ∀ (τ : L ≃+* L) g, (∀ i, τ (ξ i) = ξ i) → (∀ a ∈ s, w.valuation (val ev (τ a - a)) < 1) →
          (∀ a, τ (G.U false a) = Λ.iterated_power_tower_bounded_height_finiteness g (G.U false) a) → main_structure_valuation_subgroup_factorization Λ v g
structure quaternion_structure (ζ : ℂ) (x : Bool → vec_2 D.n ℝ) (S : Fin m → ℂ) (X Z : ℕ) (T : Fin (n + 1) → L) (ξ : Fin m → L)
    (ev : integral_closure_with_rationals T →+* ℂ) (N : ℕ) : Prop where
  two : 2 ≤ X
  mod : presentation_data_descent_data_frobenius_lifting S X Z T ξ ev N
  div : ∃ Q : MvPolynomial (Fin m) ℤ, integer_matrix_properties Q X (2 ^ X) ∧ T 0 = ξ I.z * aeval ξ Q
  loc : shift_le_x I ζ x S
  ty : Is I X ξ
end
def bounded_truncation_existence (C : D.galois_descent_data_approximation_admissibility) : Prop := ∃ c : ℕ, ∀ y k η, C.monotone_predicate_le k y → C.bounded_growth_embeddings k y η →
  ∃ N, D.bound_predicate y N ∧ (N : ℝ) ≤ (Module.finrank ℚ k + η + 2) ^ c
def theta_abelian_variety_heights : Prop := uniform_predicate_hypothesis fun D C ζ => ∀ m n, bounded_truncation_existence C → ∃ c : ℕ, ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L]
  (I : index_data_structure C m) x S X Z (T : Fin (n + 1) → L) ξ ev N U N₀ v (K : ℕ), quaternion_structure I ζ x S X Z T ξ ev N → X ^ c ≤ Z →
  unimodular_closure_property D U (x false) → D.projection_structure_step_filtration_projection U N₀ v → N₀ ≤ 2 ^ X →
  choice_admissibility D (x false) (X ^ c) ∨ ∃ (J : MvPolynomial (Fin (n + 1)) ℤ) (sc_reaches_class : ℕ), ¬ MvPolynomial.X 0 ∣ J ∧ J.totalDegree ≤ X ^ c ∧
    0 < sc_reaches_class ∧ sc_reaches_class ≤ 2 ^ (X + K) ^ c ∧ ∀ m₀ l Y (Λ : AuxiliaryDataStructure C ζ m₀ l Y), l.Prime → ¬ l ∣ sc_reaches_class → 2 ≤ Y →
    ∃ (G : TransferData Λ L) (eval2_vanishing_specialized : integral_closure_with_rationals T →+* ℂ) (O : ValuationSubring L), quaternion_structure I ζ x S X Z T ξ eval2_vanishing_specialized N ∧ G.base_change_data I ξ ∧ G.compat_2 I (val eval2_vanishing_specialized) x ∧
      good_element_structure_valuation_integral_closure_convergence T (G.K T ξ) (T 0 * aeval T J) ∧ matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds.Over (eval_ring_hom_transcendence_valuation_bounds_3 T) (MvPolynomial.X 0) O ∧
      (I.t → ∀ σ : L ≃ₐ[kernel_sub T] L, O.valuation (σ (ξ I.z)) < 1 → ∃ g, projection_pair_data Λ G.U (matrix_quadratic_form_bounds.number_theoretic_transfer.filter_add_step O σ) g) ∧
      ∀ v', ∃ B : Finset (G.K T ξ →ₐ[kernel_sub T] L), B.card * K ≤ c * Module.finrank (kernel_sub T) (G.K T ξ) ∧ truncation_cone_approximation O B ∧
        ∀ σ : L ≃ₐ[kernel_sub T] L, O.valuation (σ (ξ I.z)) < 1 → matroid_structure_entropy_decomposition_determinant_4 Λ (gamma_existence_2 l v) v' ξ G.U (matrix_quadratic_form_bounds.number_theoretic_transfer.filter_add_step O σ) I.t → lift_zmod_equidistribution_approximation (G.K T ξ) σ ∈ B
def prime_set_valuation_condition (ζ : ℂ) (m₀ c₁ P : ℕ) (x : Bool → vec_2 D.n ℝ) {k : vector_field_and_frame_conditions} (y : Fin m → k) (v : sq_matrix D.n ℤ) (𝒬 : Finset ℕ)
    (w : ℕ → ValuationSubring k) : Prop :=
  (∀ p ∈ 𝒬, p.Prime ∧ (w p).valuation (p : k) < 1 ∧ (∀ i, y i ∈ w p) ∧ (w p).valuation (y I.z) < 1) ∧
  ∀ l Y (Λ : AuxiliaryDataStructure C ζ m₀ l Y), l.Prime → P < l → 2 ≤ Y → ∃ (N₁ : ℕ) (v' : _), 0 < N₁ ∧ N₁ ≤ 2 ^ (P + Y) ^ c₁ ∧ ∀ p ∈ 𝒬, ¬ p ∣ N₁ →
    ∀ O : ValuationSubring ℂ, O.comap (algebraMap k ℂ) = w p → symplectic_family_condition I Λ (gamma_existence_2 l v) v' P x (fun i => y i) O I.t
def list_extension_existence : Prop := uniform_predicate_hypothesis fun D C ζ => ∀ m₀ m c₁, bounded_truncation_existence C → existence_of_zeta_m_c C ζ m₀ → ∃ c : ℕ, ∀ (I : index_data_structure C m) x (k : vector_field_and_frame_conditions) [NumberField k]
  (y : Fin m → k) U (N P : ℕ) v 𝒬 w, shift_le_x I ζ x (fun i => y i) → Is I P y → y I.z ≠ 0 → unimodular_closure_property D U (x false) → D.projection_structure_step_filtration_projection U N v →
  2 ≤ P → Module.finrank ℚ k ≤ P → N ≤ 2 ^ P → prime_set_valuation_condition I ζ m₀ c₁ P x y v 𝒬 w →
  choice_admissibility D (x false) (P ^ c) ∨ ∑ p ∈ 𝒬, Real.log p ≤ Height.logHeight (fun o : Option (Fin m) => o.elim 1 y) / P + P ^ c
end almost_complex_lattice_automorphic.H
