import Proofs.weight_lattice_factorization

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2
open Matrix MvPowerSeries
open frobenius_lift_framework (graded_structure)

abbrev jacobian_criterion_structure (A : Type) [CommRing A] := Derivation ℤ A A
def strong_induction_scheme (Q : ∀ (_ : ℕ) {n l m : ℕ} (_ : graded_structure n l) (_ : Fin l → ℤ) (_ : algebraic_group_decomposition.lie_algebra_basis_structure l) {R : Type} [CommRing R] (_ : matrix_inverse_data n m R)
    (A : Type) [CommRing A], Prop) : Prop :=
  uniform_predicate_for_all_primes fun p _ _ H μ Λ _ => ∀ m (R : Type) [CommRing R] (a : matrix_inverse_data _ m R), a.base_change_data p H μ Λ → ∀ (A : Type) [CommRing A], Q p H μ Λ a A
variable {n l m m' : ℕ} (H : graded_structure n l) {R R' A : Type} [CommRing R] [CommRing R'] [CommRing A]
def derivation_compatibility_condition_p_adic_valuation_galois_2 (a : matrix_inverse_data n m R) (a' : matrix_inverse_data n m' R') (d : Derivation ℤ A A) (x : R →+* A) (x' : R' →+* A) (Γ : sq_matrix n A) : Prop :=
  Γ.map d + Γ * ad H.L A (∑ j, d (x (a.t j)) • fun c => x (a.A j c)) =
    ad H.L A (∑ j, d (x' (a'.t j)) • fun c => x' (a'.A j c)) * Γ
def frobenius_lift_condition_p_adic_valuation_galois_2 (p : ℕ) (φ₀ : A →+* A) (φ : MvPowerSeries (Fin m) A →+* MvPowerSeries (Fin m) A) : Prop :=
  p_adic_complete_regular p A ∧ Lift p φ₀ ∧ (∀ i, φ (X i) = X i ^ p) ∧ ∀ x, φ (C x) = C (φ₀ x)
def existence_uniqueness_of_solutions : Prop := strong_induction_scheme fun p _ _ _ H μ Λ _ _ a A _ => ∀ I (π : A) x x', subspace_data_structure p I π → cell_lifting_data (Ideal.span {π}) x x' →
  (∃! Y, weight_decomposition_data H a I x x' Y) ∧ ∀ Y, weight_decomposition_data H a I x x' Y → weight_condition_and_lattice_diff H Λ Y ∧ algebraic_group_decomposition.comparison_condition (Ideal.span {π}) Y 1 ∧
    (π = p → ∃ Y', weight_condition_and_lattice_diff H Λ Y' ∧ Y * weight_condition_commute_frobenius p H μ A = weight_condition_commute_frobenius p H μ A * Y') ∧
    ∀ x'' Y', cell_lifting_data (Ideal.span {π}) x' x'' → weight_decomposition_data H a I x' x'' Y' → weight_decomposition_data H a I x x'' (Y' * Y)
def intertwiner_compatibility : Prop := strong_induction_scheme fun p _ _ _ H μ _ R _ a A _ => ∀ m' (R' : Type) [CommRing R'] (a' : matrix_inverse_data _ m' R') Λ' (η : R' →+* R) Γ,
  a'.base_change_data p H μ Λ' → (∀ i, derivation_compatibility_condition_p_adic_valuation_galois_2 H a a' (a.d i) (RingHom.id R) η Γ) → ∀ I (π : A) x x' Y Y', subspace_data_structure p I π →
    cell_lifting_data (Ideal.span {π}) x x' → weight_decomposition_data H a I x x' Y → weight_decomposition_data H a' I (x.comp η) (x'.comp η) Y' → Y' * Γ.map x = Γ.map x' * Y
def frobenius_lift_theta_axioms_bundle : Prop := strong_induction_scheme fun p _ _ _ H μ Λ _ _ a A _ => ∀ (φ : A →+* A) x, p_adic_complete_regular p A → Lift p φ → (∃! G, is_eisenstein_conjugate p H a φ x G) ∧
  ∀ G, is_eisenstein_conjugate p H a φ x G → index_type_third_coproduct p H μ Λ G ∧ (∀ d : Derivation ℤ A A, derivation_compatibility_condition_p_adic_valuation_galois_2 H a a d x (φ.comp x) G) ∧
    ∀ x' G' Y, is_eisenstein_conjugate p H a φ x' G' → weight_decomposition_data H a (Ideal.span {(p : A)}) x x' Y → commutes_with_all_tovs φ G G' Y
def parametric_solver_property : Prop := strong_induction_scheme fun p _ _ _ H μ Λ _ _ a A _ => ∀ I (π : A) x, subspace_data_structure p I π →
  (∀ Z, main_arithmetic_geometry_results H μ Λ Z → ∃! x', cell_lifting_data (Ideal.span {π}) x x' ∧ ∃ Y, weight_decomposition_data H a I x x' Y ∧ strict_weight_vanishing H μ (Y * ex H (π • Z))) ∧
  ∀ g : sq_matrix _ A, weight_condition_and_lattice_diff H Λ g → (∀ i j, H.wt i ⬝ᵥ μ < H.wt j ⬝ᵥ μ → π ∣ g i j) →
    ∃! Z, main_arithmetic_geometry_results H μ Λ Z ∧ strict_weight_vanishing H μ (g * ex H (π • Z))
def p_adic_implicit_function_existence : Prop := strong_induction_scheme fun p _ _ _ H μ Λ R _ a A _ => ∀ m' φ₀ (φ : MvPowerSeries (Fin m') A →+* _) x₀ G₀ G k₀, frobenius_lift_condition_p_adic_valuation_galois_2 p φ₀ φ →
  IsReduced (A ⧸ Ideal.span {(p : A)}) → is_eisenstein_conjugate p H a φ₀ x₀ G₀ → index_type_third_coproduct p H μ Λ G → weight_condition_and_lattice_diff H Λ k₀ →
  commutes_with_all_tovs φ₀ G₀ (G.map constantCoeff) k₀ → ∃! z : (R →+* MvPowerSeries (Fin m') A) × sq_matrix _ _, weight_condition_and_lattice_diff H Λ z.2 ∧ strict_weight_vanishing H μ z.2 ∧
    (∃ G₁, is_eisenstein_conjugate p H a φ z.1 G₁ ∧ commutes_with_all_tovs φ G₁ G z.2) ∧
    ∃ Y, weight_decomposition_data H a (Ideal.span {(p : A)}) x₀ (constantCoeff.comp z.1) Y ∧ z.2.map constantCoeff * Y = k₀
def p_adic_solution_uniqueness : Prop := strong_induction_scheme fun p _ _ _ H μ _ _ _ a A _ => ∀ m' (R' : Type) [CommRing R'] (a' : matrix_inverse_data _ m' R') Λ' m'' φ₀
  (φ : MvPowerSeries (Fin m'') A →+* _) x x' G G' Γ, a'.base_change_data p H μ Λ' → frobenius_lift_condition_p_adic_valuation_galois_2 p φ₀ φ → is_eisenstein_conjugate p H a φ x G → is_eisenstein_conjugate p H a' φ x' G' →
    commutes_with_all_tovs φ G G' Γ → ∀ d : jacobian_criterion_structure (MvPowerSeries (Fin m'') A), (∀ c, d (C c) = 0) → derivation_compatibility_condition_p_adic_valuation_galois_2 H a a' d x x' Γ
def p_adic_lift_to_power_series : Prop := uniform_predicate_for_all_primes fun p _ _ H μ Λ _ => ∀ (A : Type) [CommRing A] (φ₀ : A →+* A) (G₀ : sq_matrix _ A), p_adic_complete_regular p A → Lift p φ₀ →
  Function.Bijective φ₀ → index_type_third_coproduct p H μ Λ G₀ → ∃ (m : ℕ) (a : matrix_inverse_data _ m (MvPowerSeries (Fin m) A)), a.base_change_data p H μ Λ ∧ frobenius_lift_condition_p_adic_valuation_galois_2 p φ₀ a.φ ∧
    (∀ i, a.t i = X i ∧ ∀ c, a.d i (C c) = 0) ∧ a.G.map constantCoeff = G₀

def universal_property_over_primes (Q : ∀ {p : ℕ}, Loc p → ℕ → Prop) : Prop := ∀ s : approx_condition_A, ∃ c, 0 < c ∧ ∀ p (e : Loc p), e.toapprox_condition_A = s → c < p → Q e c
variable {p : ℕ} (e : Loc p)
def Loc.C (g : sq_matrix e.s.N e.K) : sq_matrix e.s.N ℂ := g.map e.K.subtype
def Loc.toroidal_decomposition_data (Λ : algebraic_group_decomposition.lie_algebra_basis_structure e.l) (ϱ : sq_matrix e.s.N ℂ) : Prop := ϱ ∈ algebraic_group_decomposition.G e.H Λ ⊤ ∧ (∀ i j, IsAlgebraic ↥(e.K ⊓ RingHom.eqLocusField
  e.v.σ.toRingHom (RingHom.id ℂ)) (ϱ i j)) ∧ ∀ τ : ℂ ≃+* ℂ, (∀ a, e.v.ν (τ a) = e.v.ν a) → ϱ⁻¹ * ϱ.map τ ∈ algebraic_group_decomposition.N e.H Λ ⊤
def Loc.is_toroidal_homomorphism (ϱ : sq_matrix e.s.N ℂ) (g : sq_matrix e.s.N e.K) : Prop := g.map e.σ = g ∧ ϱ⁻¹ * e.C g * ϱ ∈ algebraic_group_decomposition.T e.H ⊤
def loc_global_hypotheses : Prop := (∀ p (v : frobenius_lift_framework.rule_entry p) (s : approx_condition_A), diophantine_valuation_approximation.has_relatively_compact_range v → ∃ e : Loc p, e.v = v ∧ e.toapprox_condition_A = s) ∧ ∀ p (e : Loc p),
  algebraic_group_decomposition.discrete_valuation_ring_with_uniformizer e.W e.ϖ ∧ p_adic_complete_regular p e.W ∧ p_adic_complete_regular p e.w.V ∧ Lift p e.sigma_on_W ∧ Function.Bijective e.sigma_on_W ∧
    IsAlgClosed (IsLocalRing.ResidueField e.W) ∧ (∀ x : e.w.V, ∃ a, e.v.ν (x - e.ι a).1 < 1) ∧
    ∀ a : e.K, e.σ a = a ↔ ∀ ε : ℝ, 0 < ε → ∃ q : ℚ, e.v.ν (a - q) < ε
def base_data_existence_prop : Prop := universal_property_over_primes fun {p} e c => ∀ Λ b ϱ (B : ℕ), e.full_theorem_hypotheses_bundle Λ e.μ b 1 → e.toroidal_decomposition_data Λ ϱ → e.is_toroidal_homomorphism ϱ b →
  (∀ i j, e.v.ν (ϱ i j) ≤ p ^ B) → ∃ h₁, e.full_theorem_hypotheses_bundle Λ e.μ b h₁ ∧ e.spectral_gap_data (c * (B + 1)) h₁ ∧
    (∀ j, e.is_toroidal_homomorphism ϱ j → (∀ i, e.v.ν ((ϱ⁻¹ * e.C j * ϱ) i i - 1) < 1) → e.equivalence_mod_G h₁ (j * h₁)) ∧
    (∃ f, 0 < f ∧ f ≤ p ^ c ∧ f ∣ frobenius_lift_framework.dvd_map c p ∧ e.equivalence_mod_G h₁ (h₁.map (e.σ ^ f : e.K ≃+* e.K))) ∧
    ϱ⁻¹ * ϱ.map (e.v.σ ^ c : ℂ ≃+* ℂ) ∈ algebraic_group_decomposition.T e.H ⊤ ∧ ∀ N, ∃ w ∈ algebraic_group_decomposition.N e.H Λ (⊤ : Subring ℂ), ∀ h ∈ algebraic_group_decomposition.G e.H Λ ⊤,
      e.equivalence_mod_G (e.iterated_twist b N h₁) h → (∃ k ∈ algebraic_group_decomposition.G e.H ⊤ e.W.toSubring, h⁻¹ * b * h.map e.σ = k * e.H.nat_poly_bound_growth_bound_predicates e.μ e.ϖ) →
      ∃ Z, main_arithmetic_geometry_results e.H e.μ Λ Z ∧ (∀ i, e.v.ν (Z i) ^ c ≤ (p : ℝ)⁻¹) ∧ strict_weight_vanishing e.H e.μ ((ϱ * w)⁻¹ * e.C h * ex e.H Z)

end almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2
