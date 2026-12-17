import Proofs.automorphic_form_conditions
import Proofs.automorphic_form_data
import Proofs.bounded_homogeneous_matrix_bounds

set_option autoImplicit false
noncomputable section
namespace automorphic_forms.quaternion_lie_algebra_lift
open Matrix Complex matrix_quadratic_form_bounds
open automorphic_forms.sl2_triple_structure_analytic_structural_axioms (bilinear_deriv_lift span_membership_set map_submodule_by_linear preserves_Q_and_set is_eigenvector_with_kernel_condition signature_condition small_leading_coefficient)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {m g : ℕ} {Q : Matrix (Fin m) (Fin m) ℤ}

abbrev neighborhood_structure (m : ℕ) (R : Type) := Matrix (Fin m) (Fin m) R
structure quaternion_structure (Q : neighborhood_structure m ℤ) (g : ℕ) where
  c : Fin m → matrix_over g ℚ
  sp : ∀ i, anti_commutes_with_J (c i)
  cl : ∀ i j, c i * c j + c j * c i = (-2 * Q i j : ℚ) • 1
  pos : 0 < g
  sig : signature_condition Q
section
variable (R : Type) [Field R] (K : quaternion_structure Q g)
def imag_det_def (Q : neighborhood_structure m ℤ) : neighborhood_structure m R := Q.map (Int.cast : ℤ → R)
def is_anti_commute_with_Q {R : Type} [Field R] (Q : neighborhood_structure m ℤ) (A : neighborhood_structure m R) : Prop := Aᵀ * imag_det_def R Q + imag_det_def R Q * A = 0
def quaternion_structure.matrix_map_subtype : (Fin m → R) →ₗ[R] matrix_over g R := Fintype.linearCombination R fun i => (K.c i).map (Rat.cast : ℚ → R)
def quaternion_structure.t_pow_r_eq (A : neighborhood_structure m R) : matrix_over g R := (-4 : R)⁻¹ • ∑ j, K.matrix_map_subtype R ((A * (imag_det_def R Q)⁻¹)ᵀ j) * K.matrix_map_subtype R (Pi.single j 1)
def quaternion_structure.h_lift_zmod : Lie g := LieSubalgebra.lieSpan ℚ _ {Y | ∃ A, is_anti_commute_with_Q Q A ∧ Y = K.t_pow_r_eq ℚ A}
def quaternion_structure.eval2_hom_from_subring (z : Fin m → ℂ) : matrix_over g ℝ :=
  (-2 / (bilinear_deriv_lift Q z (star z)).re) • (K.matrix_map_subtype ℝ (fun i => (z i).re) * K.matrix_map_subtype ℝ fun i => (z i).im)
def quaternion_structure.lo (z : Fin m → ℂ) : triplet_structure g := (K.matrix_map_subtype ℂ z).toBlocks₂₁
def quaternion_structure.global_lift_condition (z : Fin m → ℂ) : triplet_structure g := (K.matrix_map_subtype ℂ z).toBlocks₁₁ * (K.lo z)⁻¹
def quaternion_structure.transcendence_setup_transcendence_approximation_main : Set (Fin m → ℂ) := {z ∈ span_membership_set Q | ∃ τ ∈ symm_implies g, cast_to_complex τ = K.eval2_hom_from_subring z}
def quaternion_structure.Lift (x : matrix_over g ℚ) (h : neighborhood_structure m ℤ) (ε : ℚ) : Prop :=
  ∀ v, x * K.matrix_map_subtype ℚ v = ε • K.matrix_map_subtype ℚ (imag_det_def ℚ h *ᵥ v) * x
def quaternion_structure.poly_degree_bound_structure (σ : triplet_structure g → Fin m → ℂ) : Prop := (∀ i, automorphic_forms.smooth_decay_condition (symm_implies g) fun τ => σ τ i) ∧
  ∀ z ∈ K.transcendence_setup_transcendence_approximation_main, ∃ t : ℂ, t ≠ 0 ∧ σ (K.global_lift_condition z) = t • z
def quaternion_structure.twisted_section (σ : triplet_structure g → Fin m → ℂ) (G : Subgroup (GL (Fin m) ℤ)) (γ : G) (τ : triplet_structure g) : triplet_structure g := K.global_lift_condition (map_submodule_by_linear γ.1 (σ τ))
def quaternion_structure.pair_element (σ : triplet_structure g → Fin m → ℂ) (G : Subgroup (GL (Fin m) ℤ)) (γ : G) (τ : triplet_structure g) : ℂ :=
  (K.lo (map_submodule_by_linear γ.1 (σ τ))).det / (K.lo (σ τ)).det
end

def master_axioms : Prop := ∀ m g (Q : neighborhood_structure m ℤ) (K : quaternion_structure Q g), Q.IsSymm ∧ Q.det ≠ 0 ∧ (∀ (R : Type) [Field R] [CharZero R],
    Function.Injective (K.matrix_map_subtype R) ∧ (∀ v, anti_commutes_with_J (K.matrix_map_subtype R v) ∧ ∀ w,
      K.matrix_map_subtype R v * K.matrix_map_subtype R w + K.matrix_map_subtype R w * K.matrix_map_subtype R v = (-2 * v ⬝ᵥ imag_det_def R Q *ᵥ w) • 1 ∧
      (K.matrix_map_subtype R v * K.matrix_map_subtype R w).trace = -2 * g * v ⬝ᵥ imag_det_def R Q *ᵥ w ∧ is_anti_commute_with_Q Q ((vecMulVec v w - vecMulVec w v) * imag_det_def R Q) ∧
      K.matrix_map_subtype R v * K.matrix_map_subtype R w - K.matrix_map_subtype R w * K.matrix_map_subtype R v = (-4 : R) • K.t_pow_r_eq R ((vecMulVec v w - vecMulVec w v) * imag_det_def R Q)) ∧
    IsLinearMap R (K.t_pow_r_eq R) ∧ ∀ A, is_anti_commute_with_Q Q A → anti_commutes_with_J (K.t_pow_r_eq R A) ∧
      (∀ v, K.t_pow_r_eq R A * K.matrix_map_subtype R v - K.matrix_map_subtype R v * K.t_pow_r_eq R A = K.matrix_map_subtype R (A *ᵥ v)) ∧
      K.t_pow_r_eq R A ∈ Submodule.span R {Y | ∃ v w, Y = K.matrix_map_subtype R v * K.matrix_map_subtype R w - K.matrix_map_subtype R w * K.matrix_map_subtype R v} ∧
      ∀ B, is_anti_commute_with_Q Q B → is_anti_commute_with_Q Q (A * B - B * A) ∧
        K.t_pow_r_eq R (A * B - B * A) = K.t_pow_r_eq R A * K.t_pow_r_eq R B - K.t_pow_r_eq R B * K.t_pow_r_eq R A) ∧
  (∀ Y, Y ∈ K.h_lift_zmod ↔ ∃ A, is_anti_commute_with_Q Q A ∧ Y = K.t_pow_r_eq ℚ A) ∧ (∀ Y, Y ∈ real_span_lie K.h_lift_zmod ↔ ∃ A, is_anti_commute_with_Q Q A ∧ Y = K.t_pow_r_eq ℝ A) ∧
  ∀ (𝔨 : LieSubalgebra ℚ (neighborhood_structure m ℚ)) (𝔩 : Lie g), (∀ A, is_anti_commute_with_Q Q A → (A ∈ 𝔨 ↔ K.t_pow_r_eq ℚ A ∈ 𝔩)) → ∀ A : neighborhood_structure m ℝ, is_anti_commute_with_Q Q A →
    (A ∈ Submodule.span ℝ ((fun A : neighborhood_structure m ℚ => A.map (Rat.cast : ℚ → ℝ)) '' (𝔨 : Set (neighborhood_structure m ℚ))) ↔ K.t_pow_r_eq ℝ A ∈ real_span_lie 𝔩)
def connected_component_existence : Prop := ∀ n (Q : neighborhood_structure (n + 2) ℤ), signature_condition Q → ∀ z₀ ∈ span_membership_set Q, ∃ (g : ℕ) (K : quaternion_structure Q g),
  ∃ z₁ ∈ connectedComponentIn (span_membership_set Q) z₀, ∃ τ ∈ symm_implies g, cast_to_complex τ = K.eval2_hom_from_subring z₁ ∧ product_height K.h_lift_zmod τ = n
def klz_full_conditions : Prop := ∀ m g (Q : neighborhood_structure m ℤ) (K : quaternion_structure Q g),
  (∀ z ∈ span_membership_set Q, K.eval2_hom_from_subring z * K.eval2_hom_from_subring z = -1 ∧ anti_commutes_with_J (K.eval2_hom_from_subring z) ∧ (∀ t : ℂ, t ≠ 0 → t • z ∈ span_membership_set Q ∧ K.eval2_hom_from_subring (t • z) = K.eval2_hom_from_subring z) ∧
    ∃ A, is_anti_commute_with_Q Q A ∧ K.eval2_hom_from_subring z = (2 : ℝ) • K.t_pow_r_eq ℝ A ∧ (∀ B, is_eigenvector_with_kernel_condition Q z B ↔ B = A) ∧
      ∀ v, K.eval2_hom_from_subring z * K.matrix_map_subtype ℝ v * K.eval2_hom_from_subring z = -K.matrix_map_subtype ℝ (v + (2 : ℝ) • A *ᵥ A *ᵥ v)) ∧
  (∀ z ∈ K.transcendence_setup_transcendence_approximation_main, K.global_lift_condition z ∈ symm_implies g ∧ cast_to_complex (K.global_lift_condition z) = K.eval2_hom_from_subring z ∧ (K.lo z).det ≠ 0 ∧
    2 ^ g * (‖(K.lo z).det‖ * ((K.global_lift_condition z).map im).det) ^ 2 = (-(bilinear_deriv_lift Q z (star z)).re) ^ g ∧
    ∀ (δ : multiplicative_submultiplicative g) (h : GL (Fin m) ℤ), K.Lift (omega_is_good δ.1) h.1 1 → map_submodule_by_linear h z ∈ K.transcendence_setup_transcendence_approximation_main ∧ K.global_lift_condition (map_submodule_by_linear h z) = multiplicative_action_instance δ.1 (K.global_lift_condition z) ∧
      (K.lo (map_submodule_by_linear h z)).det = (den δ.1 (K.global_lift_condition z)).det ^ 2 * (K.lo z).det) ∧ ∃ σ, K.poly_degree_bound_structure σ
def norm_trace_bound : Prop := ∀ m g (Q : neighborhood_structure m ℤ) (K : quaternion_structure Q g), ∃ C : ℝ, ∀ z ∈ span_membership_set Q, bilinear_deriv_lift Q z (star z) = -1 →
  1 + ((K.eval2_hom_from_subring z)ᵀ * K.eval2_hom_from_subring z).trace ≤ C * ‖z‖ ^ 4 ∧ ‖z‖ ^ 2 ≤ C * (1 + ((K.eval2_hom_from_subring z)ᵀ * K.eval2_hom_from_subring z).trace)
def orbit_image_is_connected_component : Prop := ∀ m g (Q : neighborhood_structure m ℤ) (K : quaternion_structure Q g), K.global_lift_condition '' K.transcendence_setup_transcendence_approximation_main = h_omega_set K.h_lift_zmod ∧
  ∀ z ∈ K.transcendence_setup_transcendence_approximation_main, connectedComponentIn (span_membership_set Q) z = K.transcendence_setup_transcendence_approximation_main
def complex_valued_graded : Prop := ∀ m g (Q : neighborhood_structure m ℤ) (K : quaternion_structure Q g) (h : GL (Fin m) ℤ), h.1ᵀ * Q * h.1 = Q →
  ∃ (x : matrix_over g ℚ) (ε ν : ℚ), ν ≠ 0 ∧ xᵀ * J (Fin g) ℚ * x = ν • J (Fin g) ℚ ∧ (ε = 1 ∨ ε = -1) ∧ K.Lift x h.1 ε ∧
    (∀ z, K.eval2_hom_from_subring (map_submodule_by_linear h z) = toR x * K.eval2_hom_from_subring z * (toR x)⁻¹) ∧ ∃ φ : K.h_lift_zmod ≃ₗ⁅ℚ⁆ K.h_lift_zmod, ∀ A, (φ A).1 = x * A.1 * x⁻¹
def ultrafilter_limit_structure_probabilistic_independence_bounds_3 : Prop := ∀ m g (Q : neighborhood_structure m ℤ) (K : quaternion_structure Q g), K.transcendence_setup_transcendence_approximation_main.Nonempty → ∃ F : Finset (GL (Fin m) ℤ), ∀ h, preserves_Q_and_set Q K.transcendence_setup_transcendence_approximation_main h →
  ∃ h' ∈ F, preserves_Q_and_set Q K.transcendence_setup_transcendence_approximation_main h' ∧ ∃ δ : multiplicative_submultiplicative g, K.Lift (omega_is_good δ.1) (h * h'⁻¹).1 1
def congruence_lift_existence : Prop := ∀ m g (Q : neighborhood_structure m ℤ) (K : quaternion_structure Q g) (N : ℕ), 0 < N → ∀ z ∈ K.transcendence_setup_transcendence_approximation_main, ∃ N' : ℕ, 0 < N' ∧ ∀ δ : multiplicative_submultiplicative g,
  approx_mod_integer N' δ.1 1 → multiplicative_action_instance δ.1 (K.global_lift_condition z) ∈ K.global_lift_condition '' K.transcendence_setup_transcendence_approximation_main → ∃ h : GL (Fin m) ℤ, preserves_Q_and_set Q K.transcendence_setup_transcendence_approximation_main h ∧
    (∀ i j, (N : ℤ) ∣ (h.1 - 1) i j) ∧ K.Lift (omega_is_good δ.1) h.1 1
def degree_bound_or_galois : Prop := ∀ m g (Q : neighborhood_structure m ℤ) (K : quaternion_structure Q g) G, sl2_triple_structure_analytic_structural_axioms.bilinear_bound_holds Q K.transcendence_setup_transcendence_approximation_main G → ∀ z ∈ K.transcendence_setup_transcendence_approximation_main,
  ∃ (G₀ : Subgroup G) (N : ℕ), G₀.Normal ∧ G₀.FiniteIndex ∧ 0 < N ∧ (∀ γ ∈ G₀, ∃ δ : multiplicative_submultiplicative g, K.Lift (omega_is_good δ.1) γ.1.1 1) ∧
    ∀ δ : multiplicative_submultiplicative g, approx_mod_integer N δ.1 1 → multiplicative_action_instance δ.1 (K.global_lift_condition z) ∈ K.global_lift_condition '' K.transcendence_setup_transcendence_approximation_main → ∃ γ ∈ G₀, K.Lift (omega_is_good δ.1) γ.1.1 1
def existence_of_period_map : Prop := ∀ m g (Q : neighborhood_structure m ℤ) (K : quaternion_structure Q g) G σ, sl2_triple_structure_analytic_structural_axioms.bilinear_bound_holds Q K.transcendence_setup_transcendence_approximation_main G → K.transcendence_setup_transcendence_approximation_main.Nonempty → K.poly_degree_bound_structure σ →
  theta_structure_torus_fourier_theta_series K.h_lift_zmod (K.twisted_section σ G) (K.pair_element σ G) 2
def transfer_bounded_covering : Prop := ∀ m g (Q : neighborhood_structure m ℤ) (K : quaternion_structure Q g) (G : Subgroup (GL (Fin m) ℤ)) σ (Λ : Subgroup G) (n : ℕ), (∀ γ ∈ G, preserves_Q_and_set Q K.transcendence_setup_transcendence_approximation_main γ) → K.poly_degree_bound_structure σ →
  small_leading_coefficient (h_omega_set K.h_lift_zmod) (automorphic_forms.eval_family_on_support K.h_lift_zmod (K.twisted_section σ G) (K.pair_element σ G) 2 Λ) (automorphic_forms.schneider_transcendence_height K.h_lift_zmod (K.twisted_section σ G) Λ)
    (fun τ τ' => ∃ γ ∈ Λ, τ' = K.twisted_section σ G γ τ) n →
  small_leading_coefficient K.transcendence_setup_transcendence_approximation_main (sl2_triple_structure_analytic_structural_axioms.eval_family_on_support Q K.transcendence_setup_transcendence_approximation_main (Λ.map G.subtype)) (sl2_triple_structure_analytic_structural_axioms.schneider_transcendence_height Q K.transcendence_setup_transcendence_approximation_main (Λ.map G.subtype)) (sl2_triple_structure_analytic_structural_axioms.Eqv (Λ.map G.subtype)) n
def real_periodicity_property : Prop := ∀ (A B : Type) (X : Set A) (Y : Set B) (φ : A → B) 𝓕 𝓖 (S : Set A → Prop) (T : Set B → Prop)
  (R : A → A → Prop) (R' : B → B → Prop) (n : ℕ), φ '' X = Y →
  (∀ f ∈ 𝓕, ∃ f' ∈ 𝓖, ∀ p ∈ X, f p = 0 ↔ f' (φ p) = 0) → (∀ f' ∈ 𝓖, ∃ f ∈ 𝓕, ∀ p ∈ X, f p = 0 ↔ f' (φ p) = 0) →
  (∀ W, S W ↔ ∃ W', T W' ∧ W = X ∩ φ ⁻¹' W') → (∀ p ∈ X, ∀ q, R p q ↔ q ∈ X ∧ R' (φ p) (φ q)) →
  small_leading_coefficient Y 𝓖 T R' n → small_leading_coefficient X 𝓕 S R n

end automorphic_forms.quaternion_lie_algebra_lift
