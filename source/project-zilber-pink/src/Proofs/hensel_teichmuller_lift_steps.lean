import Proofs.frobenius_lift_solutions
import Proofs.bounded_field_degree_2
import Proofs.tower_positive_condition_2
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [fast_growing_bounds_algebraic.bounded_field_degree_framework.sc_extended_class]
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2
open Matrix MvPowerSeries
open frobenius_lift_framework (graded_structure)
def inductive_step_property_p_adic_valuation_galois_2 (term_lkhxgh : ℕ) (Sₜ : fast_growing_bounds_algebraic.Y.bound_predicate) (Q : ∀ (_ : ℕ) {n l m : ℕ} (_ : graded_structure n l) (_ : Fin l → ℤ) (_ : algebraic_group_decomposition.lie_algebra_basis_structure l) {R : Type} [CommRing R] (_ : matrix_inverse_data n m R)
    (A : Type) [CommRing A], Prop) : Prop :=
  prime_bounded_dot_product_condition (term_lkhxgh := term_lkhxgh) (Sₜ := Sₜ) fun p _ _ H μ Λ _ => ∀ m (R : Type) [CommRing R] (a : matrix_inverse_data _ m R), a.base_change_data p H μ Λ → ∀ (A : Type) [CommRing A], Q p H μ Λ a A
theorem inductive_step_property_p_adic_valuation_galois_2.up {pad_dim term_lkhxgh shift_le_out_inst : ℕ} {Sₜ s_t_2 : fast_growing_bounds_algebraic.Y.bound_predicate} {Q} (shift_le_inst : inductive_step_property_p_adic_valuation_galois_2 (term_lkhxgh := pad_dim) (Sₜ := s_t_2) Q) [h_eq_10 : fast_growing_bounds_algebraic.Y.shift_le_out Sₜ s_t_2 shift_le_out_inst]
    [fast_growing_bounds_algebraic.Y.Le (Nat.add pad_dim shift_le_out_inst) term_lkhxgh] : inductive_step_property_p_adic_valuation_galois_2 (term_lkhxgh := term_lkhxgh) (Sₜ := Sₜ) Q := almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.prime_bounded_dot_product_condition.up shift_le_inst
variable {n l m m' : ℕ} (H : graded_structure n l) {R R' A : Type} [CommRing R] [CommRing R'] [CommRing A]
def hensel_lift_step2 : Prop := inductive_step_property_p_adic_valuation_galois_2 (term_lkhxgh := (fast_growing_bounds_algebraic.Y.tower_10_pow_100 2)) (Sₜ := fast_growing_bounds_algebraic.Y.bound_predicate.top) fun p _ _ _ H μ Λ _ _ a A _ => ∀ I (π : A) x x', subspace_data_structure p I π → cell_lifting_data (Ideal.span {π}) x x' →
  (∃! Y, weight_decomposition_data H a I x x' Y) ∧ ∀ Y, weight_decomposition_data H a I x x' Y → weight_condition_and_lattice_diff H Λ Y ∧ algebraic_group_decomposition.comparison_condition (Ideal.span {π}) Y 1 ∧
    (π = p → ∃ Y', weight_condition_and_lattice_diff H Λ Y' ∧ Y * weight_condition_commute_frobenius p H μ A = weight_condition_commute_frobenius p H μ A * Y') ∧
    ∀ x'' Y', cell_lifting_data (Ideal.span {π}) x' x'' → weight_decomposition_data H a I x' x'' Y' → weight_decomposition_data H a I x x'' (Y' * Y)
def hensel_lift_step1 : Prop := inductive_step_property_p_adic_valuation_galois_2 (term_lkhxgh := (fast_growing_bounds_algebraic.Y.tower_10_pow_100 1)) (Sₜ := fast_growing_bounds_algebraic.Y.bound_predicate.top) fun p _ _ _ H μ _ R _ a A _ => ∀ m' (R' : Type) [CommRing R'] (a' : matrix_inverse_data _ m' R') Λ' (η : R' →+* R) Γ,
  a'.base_change_data p H μ Λ' → (∀ i, derivation_compatibility_condition_p_adic_valuation_galois_2 H a a' (a.d i) (RingHom.id R) η Γ) → ∀ I (π : A) x x' Y Y', subspace_data_structure p I π →
    cell_lifting_data (Ideal.span {π}) x x' → weight_decomposition_data H a I x x' Y → weight_decomposition_data H a' I (x.comp η) (x'.comp η) Y' → Y' * Γ.map x = Γ.map x' * Y
def teichmuller_lift_step2 : Prop := inductive_step_property_p_adic_valuation_galois_2 (term_lkhxgh := (fast_growing_bounds_algebraic.Y.tower_10_pow_100 2)) (Sₜ := fast_growing_bounds_algebraic.Y.bound_predicate.top) fun p _ _ _ H μ Λ _ _ a A _ => ∀ (φ : A →+* A) x, p_adic_complete_regular p A → Lift p φ → (∃! G, is_eisenstein_conjugate p H a φ x G) ∧
  ∀ G, is_eisenstein_conjugate p H a φ x G → index_type_third_coproduct p H μ Λ G ∧ (∀ d : Derivation ℤ A A, derivation_compatibility_condition_p_adic_valuation_galois_2 H a a d x (φ.comp x) G) ∧
    ∀ x' G' Y, is_eisenstein_conjugate p H a φ x' G' → weight_decomposition_data H a (Ideal.span {(p : A)}) x x' Y → commutes_with_all_tovs φ G G' Y
def matrix_factorization_step2 : Prop := inductive_step_property_p_adic_valuation_galois_2 (term_lkhxgh := (fast_growing_bounds_algebraic.Y.tower_10_pow_100 2)) (Sₜ := fast_growing_bounds_algebraic.Y.bound_predicate.top) fun p _ _ _ H μ Λ _ _ a A _ => ∀ I (π : A) x, subspace_data_structure p I π →
  (∀ Z, main_arithmetic_geometry_results H μ Λ Z → ∃! x', cell_lifting_data (Ideal.span {π}) x x' ∧ ∃ Y, weight_decomposition_data H a I x x' Y ∧ strict_weight_vanishing H μ (Y * ex H (π • Z))) ∧
  ∀ g : sq_matrix _ A, weight_condition_and_lattice_diff H Λ g → (∀ i j, H.wt i ⬝ᵥ μ < H.wt j ⬝ᵥ μ → π ∣ g i j) →
    ∃! Z, main_arithmetic_geometry_results H μ Λ Z ∧ strict_weight_vanishing H μ (g * ex H (π • Z))
def power_series_lift_step4 : Prop := inductive_step_property_p_adic_valuation_galois_2 (term_lkhxgh := (fast_growing_bounds_algebraic.Y.tower_10_pow_100 4)) (Sₜ := fast_growing_bounds_algebraic.Y.bound_predicate.top) fun p _ _ _ H μ Λ R _ a A _ => ∀ m' φ₀ (φ : MvPowerSeries (Fin m') A →+* _) x₀ G₀ G k₀, frobenius_lift_condition_p_adic_valuation_galois_2 p φ₀ φ →
  IsReduced (A ⧸ Ideal.span {(p : A)}) → is_eisenstein_conjugate p H a φ₀ x₀ G₀ → index_type_third_coproduct p H μ Λ G → weight_condition_and_lattice_diff H Λ k₀ →
  commutes_with_all_tovs φ₀ G₀ (G.map constantCoeff) k₀ → ∃! z : (R →+* MvPowerSeries (Fin m') A) × sq_matrix _ _, weight_condition_and_lattice_diff H Λ z.2 ∧ strict_weight_vanishing H μ z.2 ∧
    (∃ G₁, is_eisenstein_conjugate p H a φ z.1 G₁ ∧ commutes_with_all_tovs φ G₁ G z.2) ∧
    ∃ Y, weight_decomposition_data H a (Ideal.span {(p : A)}) x₀ (constantCoeff.comp z.1) Y ∧ z.2.map constantCoeff * Y = k₀
def derivation_extension_step3 : Prop := inductive_step_property_p_adic_valuation_galois_2 (term_lkhxgh := (fast_growing_bounds_algebraic.Y.tower_10_pow_100 3)) (Sₜ := fast_growing_bounds_algebraic.Y.bound_predicate.top) fun p _ _ _ H μ _ _ _ a A _ => ∀ m' (R' : Type) [CommRing R'] (a' : matrix_inverse_data _ m' R') Λ' m'' φ₀
  (φ : MvPowerSeries (Fin m'') A →+* _) x x' G G' Γ, a'.base_change_data p H μ Λ' → frobenius_lift_condition_p_adic_valuation_galois_2 p φ₀ φ → is_eisenstein_conjugate p H a φ x G → is_eisenstein_conjugate p H a' φ x' G' →
    commutes_with_all_tovs φ G G' Γ → ∀ d : jacobian_criterion_structure (MvPowerSeries (Fin m'') A), (∀ c, d (C c) = 0) → derivation_compatibility_condition_p_adic_valuation_galois_2 H a a' d x x' Γ
def teichmuller_realization_step2_p_adic_valuation_galois_2 : Prop := prime_bounded_dot_product_condition (term_lkhxgh := (fast_growing_bounds_algebraic.Y.tower_10_pow_100 2)) (Sₜ := fast_growing_bounds_algebraic.Y.bound_predicate.top) fun p _ _ H μ Λ _ => ∀ (A : Type) [CommRing A] (φ₀ : A →+* A) (G₀ : sq_matrix _ A), p_adic_complete_regular p A → Lift p φ₀ →
  Function.Bijective φ₀ → index_type_third_coproduct p H μ Λ G₀ → ∃ (m : ℕ) (a : matrix_inverse_data _ m (MvPowerSeries (Fin m) A)), a.base_change_data p H μ Λ ∧ frobenius_lift_condition_p_adic_valuation_galois_2 p φ₀ a.φ ∧
    (∀ i, a.t i = X i ∧ ∀ c, a.d i (C c) = 0) ∧ a.G.map constantCoeff = G₀
def local_condition_lift (term_lkhxgh : ℕ) (Sₜ : fast_growing_bounds_algebraic.Y.bound_predicate) (Q : ∀ {p : ℕ}, Loc p → ℕ → Prop) : Prop := ∀ s : approx_condition_A, fast_growing_bounds_algebraic.Y.root_system_parameters ((fast_growing_bounds_algebraic.Y.theta_function_properties_trace_identities_and_valuation_bounds s).tower_le_prod (Sₜ)) term_lkhxgh fast_growing_bounds_algebraic.Y.theta_function_properties_trace_identities_and_valuation_bounds fun c => 0 < c ∧ ∀ p (e : Loc p), e.toapprox_condition_A = s → c < p → Q e c
theorem local_condition_lift.up {pad_dim term_lkhxgh shift_le_out_inst : ℕ} {Sₜ s_t_2 : fast_growing_bounds_algebraic.Y.bound_predicate} {Q} (shift_le_inst : local_condition_lift (term_lkhxgh := pad_dim) (Sₜ := s_t_2) Q) [h_eq_10 : fast_growing_bounds_algebraic.Y.shift_le_out Sₜ s_t_2 shift_le_out_inst]
    [fast_growing_bounds_algebraic.Y.Le (Nat.add pad_dim shift_le_out_inst) term_lkhxgh] : local_condition_lift (term_lkhxgh := term_lkhxgh) (Sₜ := Sₜ) Q := @fun x0 => (@shift_le_inst x0).lift h_eq_10
variable {p : ℕ} (e : Loc p)
def main_p_adic_condition : Prop := local_condition_lift (term_lkhxgh := (fast_growing_bounds_algebraic.Y.tower_10_pow_100 3)) (Sₜ := fast_growing_bounds_algebraic.Y.bound_predicate.top) fun {p} e c => ∀ Λ b ϱ (B : ℕ), e.full_theorem_hypotheses_bundle Λ e.μ b 1 → e.toroidal_decomposition_data Λ ϱ → e.is_toroidal_homomorphism ϱ b →
  (∀ i j, e.v.ν (ϱ i j) ≤ p ^ B) → ∃ h₁, e.full_theorem_hypotheses_bundle Λ e.μ b h₁ ∧ e.spectral_gap_data (c * (B + 1)) h₁ ∧
    (∀ j, e.is_toroidal_homomorphism ϱ j → (∀ i, e.v.ν ((ϱ⁻¹ * e.C j * ϱ) i i - 1) < 1) → e.equivalence_mod_G h₁ (j * h₁)) ∧
    (∃ f, 0 < f ∧ f ≤ p ^ c ∧ f ∣ frobenius_lift_framework.dvd_map c p ∧ e.equivalence_mod_G h₁ (h₁.map (e.σ ^ f : e.K ≃+* e.K))) ∧
    ϱ⁻¹ * ϱ.map (e.v.σ ^ c : ℂ ≃+* ℂ) ∈ algebraic_group_decomposition.T e.H ⊤ ∧ ∀ N, ∃ w ∈ algebraic_group_decomposition.N e.H Λ (⊤ : Subring ℂ), ∀ h ∈ algebraic_group_decomposition.G e.H Λ ⊤,
      e.equivalence_mod_G (e.iterated_twist b N h₁) h → (∃ k ∈ algebraic_group_decomposition.G e.H ⊤ e.W.toSubring, h⁻¹ * b * h.map e.σ = k * e.H.nat_poly_bound_growth_bound_predicates e.μ e.ϖ) →
      ∃ Z, main_arithmetic_geometry_results e.H e.μ Λ Z ∧ (∀ i, e.v.ν (Z i) ^ c ≤ (p : ℝ)⁻¹) ∧ strict_weight_vanishing e.H e.μ ((ϱ * w)⁻¹ * e.C h * ex e.H Z)
end almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2
