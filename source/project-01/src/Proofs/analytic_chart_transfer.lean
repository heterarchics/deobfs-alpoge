import Proofs.period_matrix_transforms
import Proofs.analytic_growth_lattice
set_option autoImplicit false
noncomputable section
namespace matrix_quadratic_form_bounds.number_theoretic_transfer
open Matrix Complex Filter Topology Metric
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (dimension_type upper_triangle_function sym main_result_3_2 transcendence_flatness_framework extend_action upper_to_real_block gamma_matrix_over_ring conjugate_by_gamma_group_action_analytic_solution approximation_structure_probabilistic_independence_bounds product_formula_admissible fiber_action_on_point good_set_conditions upper_half_plane_abc_analytic_foundation sum_lo_sq_times sub_equiv_mapped_inductive)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

def bounded_by_m {m n R : Type} [Norm R] (B : ℝ) (A : Matrix m n R) : Prop := ∀ i j, ‖A i j‖ ≤ B
def Eqv (κ : ℝ) (τ τ' : valuation_ring_structure g) : Prop := ∀ x : fin_g_coproduct g → ℝ,
  x ⬝ᵥ neg_j_times_tau τ' *ᵥ x ≤ κ * (x ⬝ᵥ neg_j_times_tau τ *ᵥ x) ∧ x ⬝ᵥ neg_j_times_tau τ *ᵥ x ≤ κ * (x ⬝ᵥ neg_j_times_tau τ' *ᵥ x)

structure analytic_chart_data_structure (g : ℕ) where
  c : ℂ
  R : ℝ
  β : ℂ → upper_triangle_function g
def analytic_chart_data_structure.domain_membership (a : analytic_chart_data_structure g) : Prop :=
  0 < a.R ∧ AnalyticOnNhd ℂ a.β (ball a.c a.R) ∧ Set.MapsTo a.β (ball a.c a.R) (transcendence_flatness_framework g)
def analytic_chart_data_structure.map {g' : ℕ} (f : upper_triangle_function g → upper_triangle_function g') (a : analytic_chart_data_structure g) : analytic_chart_data_structure g' := ⟨a.c, a.R, f ∘ a.β⟩
def auxiliary_data_transcendence_bounded_freeness (a b : analytic_chart_data_structure g) : Prop := a.domain_membership ∧ b.domain_membership ∧ ‖a.c - b.c‖ ≤ min a.R b.R / 10 ∧ |a.R - b.R| ≤ ‖a.c - b.c‖ ∧
  Set.EqOn a.β b.β (ball a.c a.R ∩ ball b.c b.R)
def relation_path_of_length {X : Type} (r : X → X → Prop) (k : ℕ) (a b : X) : Prop :=
  ∃ x : ℕ → X, x 0 = a ∧ x k = b ∧ ∀ i < k, r (x i) (x (i + 1))
def close_to_complement (P : Set ℂ) (s t : ℂ) : Prop := s ∉ P ∧ t ∉ P ∧ ‖s - t‖ ≤ min (infDist s P) (infDist t P) / 10
def perturbed_point (P : Set ℂ) (ρ : ℝ) : Set ℂ := {t | ‖t‖ ≤ 2 / ρ ∧ ∀ p ∈ P, ρ / 4 ≤ ‖t - p‖}
def well_separated_set (P : Set ℂ) (ρ : ℝ) : Prop := 0 < ρ ∧ ρ ≤ 1 ∧ (∀ p ∈ P, ρ ≤ ‖p‖ ∧ ‖p‖ ≤ 1 / ρ) ∧
  ∀ p ∈ P, ∀ p' ∈ P, p ≠ p' → ρ ≤ ‖p - p'‖
section
variable {d Φ : Type}
def R_zero_function (h : MvPolynomial d ℂ) (b o : d → ℂ) : Set ℂ := {t | MvPolynomial.eval (b + t • o) h = 0}
def fiber_over_set (S : Set ((d → ℂ) × Φ)) (b o : d → ℂ) (A : Set ℂ) : Set (ℂ × Φ) :=
  {x | x.1 ∈ A ∧ (b + x.1 • o, x.2) ∈ S}
def almost_every_def (h : MvPolynomial d ℂ) (b o : d → ℂ) : Prop := ∀ o', (R_zero_function h b o').ncard ≤ (R_zero_function h b o).ncard
def iteration_data [TopologicalSpace Φ] (h : MvPolynomial d ℂ) (S : Set ((d → ℂ) × Φ)) : Prop :=
  (∀ p ∈ S, MvPolynomial.eval p.1 h ≠ 0) ∧
    IsCoveringMapOn (fun p : S => p.1.1) {w | MvPolynomial.eval w h ≠ 0}
def size_bound_class (X : ℝ) (h : MvPolynomial d ℤ) : Prop :=
  (h.totalDegree : ℝ) ≤ X ∧ ∑ m ∈ h.support, |(h.coeff m : ℝ)| ≤ Real.exp X
def int_to_complex_polynomial (h : MvPolynomial d ℤ) : MvPolynomial d ℂ := MvPolynomial.map (Int.castRingHom ℂ) h
def bounded_rational_point (Z : ℝ) (w : d → ℂ) : Prop := ∃ (q : ℕ) (a : d → ℤ), 0 < q ∧ (q : ℝ) ≤ Real.exp Z ∧
  ∀ i, |(a i : ℝ)| ≤ Real.exp Z ∧ w i = (a i : ℂ) / q
def upper_set (r : ℝ) (y : d → ℂ) (u : ℂ) : Option d → ℂ := fun i => i.elim (r * ex u) y
end
abbrev all_second_components_in_set {d e : Type} (S : Set (product_formula_admissible g d e)) : Prop := ∀ p ∈ S, p.2.1 ∈ transcendence_flatness_framework g
def bounded_finite_cover_by_subgroup {d e : Type} (X : ℝ) (S : Set (product_formula_admissible g d e)) (Γ : Subgroup (multiplicative_submultiplicative g)) : Prop :=
  ∀ w, ∃ T : Finset (approximation_structure_probabilistic_independence_bounds g e), (T.card : ℝ) ≤ X ∧ (∀ q ∈ T, (w, q) ∈ S) ∧
    ∀ q, (w, q) ∈ S → ∃ γ ∈ Γ, fiber_action_on_point γ q ∈ T
def analytic_section_into_set {d e : Type} [Fintype e] (S : Set (product_formula_admissible g (Option d) e)) (r : ℝ) (y : d → ℂ) (β : ℂ → approximation_structure_probabilistic_independence_bounds g e) : Prop :=
  AnalyticOnNhd ℂ β upper_half_plane_abc_analytic_foundation ∧ ∀ u ∈ upper_half_plane_abc_analytic_foundation, (upper_set r y u, β u) ∈ S
def structure_good_function (β : ℂ → upper_triangle_function g) (b : upper_triangle_function g) : Prop := b ∈ transcendence_flatness_framework g ∧ Tendsto (fun y : ℝ => β (y * I)) atTop (𝓝 b)
def grid_or_option_type (β : ℂ → upper_triangle_function g) : Prop := ∃ B : ℝ, ∃ᶠ y : ℝ in atTop, ∃ γ : multiplicative_submultiplicative g, bounded_by_m B (upper_to_real_block (extend_action γ (β (y * I))))

def e2 (g : ℕ) : dimension_type (g + g) ≃ dimension_type g ⊕ dimension_type g :=
  (Equiv.sumCongr finSumFinEquiv.symm finSumFinEquiv.symm).trans (Equiv.sumSumSumComm _ _ _ _)
def block_matrix_from_bool {R : Type} [Zero R] (a : Bool → real_matrix g R) : real_matrix (g + g) R :=
  (fromBlocks (a false) 0 0 (a true)).submatrix (e2 g) (e2 g)
def symmetric_block_matrix (v : Bool → upper_triangle_function g) : upper_triangle_function (g + g) :=
  main_result_3_2 ((fromBlocks (sym (v false)) 0 0 (sym (v true))).submatrix finSumFinEquiv.symm finSumFinEquiv.symm)
def pair_shift (j : Bool) (i : Fin g) : Fin (g + g) := finSumFinEquiv (cond j (Sum.inr i) (Sum.inl i))
def extract_bool_block (j : Bool) (v : upper_triangle_function (g + g)) : upper_triangle_function g := main_result_3_2 ((sym v).submatrix (pair_shift j) (pair_shift j))
def partition_block {d e : Type} (S : Set (product_formula_admissible (g + g) d e)) (Γ : Subgroup (multiplicative_submultiplicative (g + g))) (ρ : Bool → Γ →* multiplicative_submultiplicative g) : Prop :=
  (∀ p ∈ S, ∃ v, p.2.1 = symmetric_block_matrix v) ∧ ∀ γ : Γ, γ.1.1 = block_matrix_from_bool fun j => (ρ j γ).1

def kronecker_conjugation_matrix (γ : multiplicative_submultiplicative g) : indexed_function g ℤ := kroneckerMap (· * ·) γ.1 (γ⁻¹).1ᵀ
def commutator_kronecker {R : Type} [CommRing R] (a : real_matrix g R) : indexed_function g R :=
  kroneckerMap (· * ·) a 1 - kroneckerMap (· * ·) 1 aᵀ
def int_to_real_matrix (y : indexed_function g ℤ) : indexed_function g ℝ := y.map (Int.cast : ℤ → ℝ)
def real_span_of_integer_set (Λ : Set (indexed_function g ℤ)) : Submodule ℝ (indexed_function g ℝ) := Submodule.span ℝ (int_to_real_matrix '' Λ)
def left_minus_right_mul {R : Type} [CommRing R] (a b : real_matrix g R) : Module.End R (indexed_function g R) :=
  LinearMap.mulLeft R (commutator_kronecker a) - LinearMap.mulRight R (commutator_kronecker b)
def Stab (D : Module.End ℝ (indexed_function g ℝ)) (Λ : Set (indexed_function g ℤ)) : Prop := ∀ y ∈ real_span_of_integer_set Λ, D y ∈ real_span_of_integer_set Λ
def derivation_structure_standard_etale_charts {m n : Type} (l : ℕ) (y : Matrix m n ℤ) : Prop := ∀ a b, (l : ℤ) ∣ y a b

structure smooth_nonvanishing_theta_structure {G : Type} [Group G] (ρ : Bool → G →* multiplicative_submultiplicative g) (𝒯 : Set (Bool → valuation_ring_structure g)) : Prop where
  mem : ∀ τ ∈ 𝒯, ∀ j, τ j ∈ symm_implies g
  stab_u : ∀ γ, ∀ τ ∈ 𝒯, (fun j => H_det_one (ρ j γ).1 (τ j)) ∈ 𝒯
  conn : IsPreconnected 𝒯
  four : ∀ j γ, approx_mod_integer 4 (ρ j γ).1 1
  key : ∀ i j (Λ : Set (indexed_function g ℤ)), (∀ γ, ∀ y ∈ Λ, kronecker_conjugation_matrix (ρ j γ) * y * kronecker_conjugation_matrix (ρ i γ)⁻¹ ∈ Λ) →
    ∀ τ ∈ 𝒯, ∀ τ' ∈ 𝒯, Stab (left_minus_right_mul (cast_to_complex (τ j) - cast_to_complex (τ' j)) (cast_to_complex (τ i) - cast_to_complex (τ' i))) Λ
  split : ∀ j, ∃ Z : real_matrix g ℝ, (∀ γ, conjugate_by_gamma_group_action_analytic_solution ℝ (ρ j γ) Z = Z) ∧ ∀ U : Submodule ℝ (real_matrix g ℝ),
    (∀ γ, ∀ x ∈ U, conjugate_by_gamma_group_action_analytic_solution ℝ (ρ j γ) x ∈ U) → ∀ τ ∈ 𝒯, sub_equiv_mapped_inductive (cast_to_complex (τ j) - Z) U
def conjugated_representation {G : Type} [Group G] (α : multiplicative_submultiplicative g) (ρ : G →* multiplicative_submultiplicative g) : G →* multiplicative_submultiplicative g := (MulAut.conj α).toMonoidHom.comp ρ
def sub_module_closure_inductive {G : Type} [Group G] (A : Set G) (k : ℕ) (γ : G) : Prop :=
  ∃ L : List G, L.length ≤ k ∧ (∀ a ∈ L, a ∈ A) ∧ L.prod = γ
def fraction_ring_embedding {G : Type} [Group G] (K c : ℕ) (lam : G → Prop) : Prop :=
  ∃ w : Fin K → G, ∀ γ, {j | lam (γ * w j)}.ncard ≤ c
def lie_ideal_commutator_condition (𝔥 : Lie g) (τ : valuation_ring_structure g) : Prop := good_sequence_properties 𝔥 τ ∧ ∀ A ∈ 𝔥, ∀ B ∈ 𝔥, A * B - B * A ∈ minimal_sub_object τ
def choice_admissibility (τ : valuation_ring_structure g) (Y : ℝ) : Prop :=
  ∃ (𝔫 : Lie g) (N : ℕ), 𝔫 ≠ ⊥ ∧ stewart_theorem_identity 𝔫 τ ∧ 𝔫 ≤ minimal_sub_object τ ∧ is_dense_orbit_condition (𝔫 : Set (real_matrix g ℚ)) N ∧ (N : ℝ) ≤ Y
def growth_and_diophantine_condition {d e : Type} (c₀ : ℕ) (X : ℝ) (S : Set (product_formula_admissible (g + g) d e)) : Prop := ∀ Z : ℝ, 0 ≤ Z → ∀ p ∈ S, bounded_rational_point Z p.1 →
  (∃ (𝔥 : Lie g) (N : ℕ), lie_ideal_commutator_condition 𝔥 (sym (extract_bool_block false p.2.1)) ∧ is_dense_orbit_condition (𝔥 : Set (real_matrix g ℚ)) N ∧ (N : ℝ) ≤ (X + Z) ^ c₀) ∧
  ∃ α : multiplicative_submultiplicative g, bounded_by_m (Real.exp ((X + Z) ^ c₀)) (upper_to_real_block (extend_action α (extract_bool_block false p.2.1)))

structure main_hypothesis_bundle_number_theoretic_transfer_3 {d e : Type} [Fintype e] (h : MvPolynomial (Option d) ℂ) (S : Set (product_formula_admissible (g + g) (Option d) e))
    (Γ : Subgroup (multiplicative_submultiplicative (g + g))) (ρ : Bool → Γ →* multiplicative_submultiplicative g) (X r : ℝ) (y : d → ℂ) (n : ℕ)
    (β : Fin n → ℂ → approximation_structure_probabilistic_independence_bounds (g + g) e) (affine_transform : Fin n → ℕ) (T : Fin n → Γ) : Prop where
  ind : AlgebraicIndependent ℚ y
  pos : 0 < r
  ne : ∀ u ∈ upper_half_plane_abc_analytic_foundation, MvPolynomial.eval (upper_set r y u) h ≠ 0
  card : (n : ℝ) ≤ X
  single_element : ∀ i, analytic_section_into_set S r y (β i)
  all : ∀ β', analytic_section_into_set S r y β' → ∃ i, ∃ γ ∈ Γ, ∀ u ∈ upper_half_plane_abc_analytic_foundation, β' u = fiber_action_on_point γ (β i u)
  geometric_bound_sequence : ∀ u ∈ upper_half_plane_abc_analytic_foundation, ∀ q, (upper_set r y u, q) ∈ S → ∃ β', analytic_section_into_set S r y β' ∧ β' u = q
  affine_transform : ∀ i, 0 < affine_transform i ∧ (affine_transform i : ℝ) ≤ X ∧ ∀ u ∈ upper_half_plane_abc_analytic_foundation, β i (u + affine_transform i) = fiber_action_on_point (T i).1 (β i u)
  teichm_ller_lift : ∀ i j, ((ρ j (T i)).1 - 1) * ((ρ j (T i)).1 - 1) = 0 ∧ subring_second_projection_condition ((ρ j (T i)).1 - 1)
  lim : ∀ i j, ρ j (T i) = 1 → ∃ b, structure_good_function (fun u => extract_bool_block j (β i u).1) b
  one_point_determinant_nonzero : ∀ i j, grid_or_option_type (fun u => extract_bool_block j (β i u).1) → ρ j (T i) = 1

def prime_ideal_existence_main : Prop := ∀ (g c₀ : ℕ) (d : Type) [Fintype d], ∃ c : ℕ, ∀ (e : Type) [Fintype e] (X : ℝ)
  (h : MvPolynomial (Option d) ℤ) (S : Set (product_formula_admissible (g + g) (Option d) e)) (Γ : Subgroup (multiplicative_submultiplicative (g + g)))
  (ρ : Bool → Γ →* multiplicative_submultiplicative g), 2 ≤ X → size_bound_class X h → MvPolynomial.X none ∣ h → good_set_conditions (int_to_complex_polynomial h) S Γ → all_second_components_in_set S → IsConnected S →
  partition_block S Γ ρ → (∀ γ ∈ Γ, approx_mod_integer 4 γ.1 1) → bounded_finite_cover_by_subgroup X S Γ → growth_and_diophantine_condition c₀ X S →
  ∃ r y n β affine_transform T, main_hypothesis_bundle_number_theoretic_transfer_3 (int_to_complex_polynomial h) S Γ ρ X r y n β affine_transform T ∧
    ∀ s ∈ S, ∀ (𝔥 : Lie g) (N : ℕ) (v : indexed_function g ℤ) (K : ℕ) (κ : Fin n → multiplicative_submultiplicative g),
      lie_ideal_commutator_condition 𝔥 (sym (extract_bool_block false s.2.1)) → projection_structure_step_filtration_projection 𝔥 N v → (N : ℝ) ≤ Real.exp X →
      choice_admissibility (sym (extract_bool_block false s.2.1)) (X ^ c) ∨ ∃ sc_reaches_class : ℕ, 0 < sc_reaches_class ∧ (sc_reaches_class : ℝ) ≤ Real.exp ((X + K) ^ c) ∧
        ∀ l : ℕ, l.Prime → ¬ l ∣ sc_reaches_class → ∀ i,
          ((∃ b, structure_good_function (fun u => extract_bool_block false (β i u).1) b ∧ structure_good_function (fun u => extract_bool_block true (β i u).1) (extend_action (κ i) b)) →
            extract_bool_block true s.2.1 ≠ extend_action (κ i) (extract_bool_block false s.2.1) → ∀ v' : indexed_function g ℤ, fraction_ring_embedding K c fun γ : Γ =>
              derivation_structure_standard_etale_charts l (kronecker_conjugation_matrix (ρ true γ * κ i * (ρ false γ)⁻¹) * v - v' * kronecker_conjugation_matrix (ρ true γ * κ i * (ρ false γ)⁻¹))) ∧
          (ρ false (T i) ≠ 1 → fraction_ring_embedding K c fun γ : Γ =>
            derivation_structure_standard_etale_charts l (commutator_kronecker ((ρ false (γ * T i * γ⁻¹)).1 - 1) * v - v * commutator_kronecker ((ρ false (γ * T i * γ⁻¹)).1 - 1)))
end matrix_quadratic_form_bounds.number_theoretic_transfer
