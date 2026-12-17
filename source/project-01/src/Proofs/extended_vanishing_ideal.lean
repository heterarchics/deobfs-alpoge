module
public import Proofs.theta_series_shift_2
public import Proofs.integral_closure_weighted

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations.integral_closure_weighted_homogeneous

open MvPolynomial

variable {g M : ℕ} {ε : Type}

def evaluation_kernel_ideal_extended_evaluation_vanishing_ideal {σ : Type} (F : σ → Matrix (Fin g) (Fin g) ℂ → ℂ) :
    Ideal (MvPolynomial σ ℚ) :=
  RingHom.ker (aeval (R := ℚ) fun s (τ : {τ : Matrix (Fin g) (Fin g) ℂ // symmetric_positive_definite_complex_matrix τ}) => F s τ.1)

def extended_evaluation_map_extended_evaluation_vanishing_ideal (M : ℕ) (E : ε → Matrix (Fin g) (Fin g) ℂ → ℂ) :
    derivation_rank_kernel_structure g M ⊕ (Frame g M ⊕ ε) → Matrix (Fin g) (Fin g) ℂ → ℂ :=
  Sum.elim (fun c τ => theta_series_zero_linear_term M τ c) (Sum.elim (fun f τ => extended_frame_determinant M τ f) E)

def extended_weight_function_extended_evaluation_vanishing_ideal (g M : ℕ) (epsilon_fn : ε → ℕ) : derivation_rank_kernel_structure g M ⊕ (Frame g M ⊕ ε) → ℕ :=
  Sum.elim (fun _ => 1) (Sum.elim (fun _ => dimension_formula_g g) epsilon_fn)

abbrev extended_vanishing_ideal (M : ℕ) (E : ε → Matrix (Fin g) (Fin g) ℂ → ℂ) :
    Ideal (MvPolynomial (derivation_rank_kernel_structure g M ⊕ (Frame g M ⊕ ε)) ℚ) :=
  evaluation_kernel_ideal_extended_evaluation_vanishing_ideal (extended_evaluation_map_extended_evaluation_vanishing_ideal M E)

abbrev extended_coordinate_ring (M : ℕ) (E : ε → Matrix (Fin g) (Fin g) ℂ → ℂ) : Type :=
  MvPolynomial (derivation_rank_kernel_structure g M ⊕ (Frame g M ⊕ ε)) ℚ ⧸ extended_vanishing_ideal M E

def extended_ideal_properties (g M : ℕ) (E : ε → Matrix (Fin g) (Fin g) ℂ → ℂ) (epsilon_fn : ε → ℕ) : Prop :=
  ∃ _ : (extended_vanishing_ideal M E).IsPrime,
    (∀ P ∈ extended_vanishing_ideal M E, ∀ m,
      weightedHomogeneousComponent (extended_weight_function_extended_evaluation_vanishing_ideal g M epsilon_fn) m P ∈ extended_vanishing_ideal M E) ∧
    (∀ y, ∃ q : Polynomial (MvPolynomial (derivation_rank_kernel_structure g M) ℚ), q.Monic ∧
      q.eval₂ (rename Sum.inl).toRingHom (X (Sum.inr y)) ∈ extended_vanishing_ideal M E) ∧
    (∀ s, ContinuousOn (extended_evaluation_map_extended_evaluation_vanishing_ideal M E s) {τ | symmetric_positive_definite_complex_matrix τ}) ∧
    (∀ Q ∉ extended_vanishing_ideal M E, ∀ τ, symmetric_positive_definite_complex_matrix τ →
      τ ∈ closure {τ' | symmetric_positive_definite_complex_matrix τ' ∧ aeval (fun s => extended_evaluation_map_extended_evaluation_vanishing_ideal M E s τ') Q ≠ 0}) ∧
    ∀ P Q : MvPolynomial (derivation_rank_kernel_structure g M ⊕ (Frame g M ⊕ ε)) ℚ,
      Q ∉ extended_vanishing_ideal M E →
      IsIntegral (extended_coordinate_ring M E)
        (algebraMap (extended_coordinate_ring M E) (FractionRing (extended_coordinate_ring M E))
            (Ideal.Quotient.mk _ P) /
          algebraMap (extended_coordinate_ring M E) (FractionRing (extended_coordinate_ring M E))
            (Ideal.Quotient.mk _ Q)) →
      ∃ v : Matrix (Fin g) (Fin g) ℂ → ℂ, ContinuousOn v {τ | symmetric_positive_definite_complex_matrix τ} ∧ ∀ τ, symmetric_positive_definite_complex_matrix τ →
        aeval (fun s => extended_evaluation_map_extended_evaluation_vanishing_ideal M E s τ) Q * v τ =
          aeval (fun s => extended_evaluation_map_extended_evaluation_vanishing_ideal M E s τ) P

def prime_ideal_extension_exists (g M : ℕ) : Prop :=
  ∃ (η : Type) (_ : Fintype η) (_ : DecidableEq η) (wt : η → ℕ)
    (I : Ideal (MvPolynomial (derivation_rank_kernel_structure g M ⊕ η) ℤ))
    (W : Frame g M → MvPolynomial (derivation_rank_kernel_structure g M ⊕ η) ℤ)
    (value : η → Matrix (Fin g) (Fin g) ℂ → ℂ) (c : ℂ), c ≠ 0 ∧ I.IsPrime ∧
    (∀ G ∈ I, ∀ m, weightedHomogeneousComponent (Sum.elim (fun _ => 1) wt) m G ∈ I) ∧
    (∀ y, ∃ q : Polynomial (MvPolynomial (derivation_rank_kernel_structure g M) ℤ), q.Monic ∧
      q.eval₂ (rename Sum.inl).toRingHom (X (Sum.inr y)) ∈ I) ∧
    (∀ f, (W f).IsWeightedHomogeneous (Sum.elim (fun _ => 1) wt) (dimension_formula_g g)) ∧
    (∀ G, G ∈ I ↔ ∀ τ, symmetric_positive_definite_complex_matrix τ →
      aeval (Sum.elim (fun a => theta_series_zero_linear_term M τ a) fun y => value y τ) G = 0) ∧
    (∀ τ, symmetric_positive_definite_complex_matrix τ → ∀ f,
      aeval (Sum.elim (fun a => theta_series_zero_linear_term M τ a) fun y => value y τ) (W f) =
        c * extended_frame_determinant M τ f) ∧
    IsIntegrallyClosed
      (MvPolynomial (derivation_rank_kernel_structure g M ⊕ η) ℚ ⧸ Ideal.map (map (Int.castRingHom ℚ)) I)

def rational_prime_ideal_extension_exists (g M : ℕ) : Prop :=
  ∃ (η : Type) (_ : Fintype η) (_ : DecidableEq η) (wt : η → ℕ)
    (J : Ideal (MvPolynomial (derivation_rank_kernel_structure g M ⊕ η) ℚ)) (root_map_phi : Frame g M → η)
    (value : η → Matrix (Fin g) (Fin g) ℂ → ℂ), J.IsPrime ∧
    (∀ G ∈ J, ∀ m, weightedHomogeneousComponent (Sum.elim (fun _ => 1) wt) m G ∈ J) ∧
    (∀ y, ∃ q : Polynomial (MvPolynomial (derivation_rank_kernel_structure g M) ℚ), q.Monic ∧
      q.eval₂ (rename Sum.inl).toRingHom (X (Sum.inr y)) ∈ J) ∧
    (∀ f, wt (root_map_phi f) = dimension_formula_g g) ∧
    (∀ G, G ∈ J ↔ ∀ τ, symmetric_positive_definite_complex_matrix τ →
      aeval (Sum.elim (fun a => theta_series_zero_linear_term M τ a) fun y => value y τ) G = 0) ∧
    (∀ τ, symmetric_positive_definite_complex_matrix τ → ∀ f, value (root_map_phi f) τ = extended_frame_determinant M τ f) ∧
    IsIntegrallyClosed (MvPolynomial (derivation_rank_kernel_structure g M ⊕ η) ℚ ⧸ J)

def rational_extension_implies_integral : Prop :=
  integrally_closed_extension → ∀ (g M : ℕ) (ε : Type) [Finite ε]
    (E : ε → Matrix (Fin g) (Fin g) ℂ → ℂ) (epsilon_fn : ε → ℕ), extended_ideal_properties g M E epsilon_fn →
    rational_prime_ideal_extension_exists g M

def rational_implies_integral_extension : Prop :=
  ∀ g M : ℕ, rational_prime_ideal_extension_exists g M → prime_ideal_extension_exists g M

theorem integral_extension_from_conditions (h₁ : rational_extension_implies_integral) (h₂ : rational_implies_integral_extension)
    (hN : integrally_closed_extension) (g M : ℕ) (ε : Type) [Finite ε]
    (E : ε → Matrix (Fin g) (Fin g) ℂ → ℂ) (epsilon_fn : ε → ℕ) (hA : extended_ideal_properties g M E epsilon_fn) :
    prime_ideal_extension_exists g M :=
  h₂ g M (h₁ hN g M ε E epsilon_fn hA)

end bounded_height_framework_2.gaussian_theta_transformations.integral_closure_weighted_homogeneous
