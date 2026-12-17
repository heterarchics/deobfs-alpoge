import Proofs.pade_approx_presentation
import Proofs.bounded_field_degree_2
import Proofs.p_adic_frobenius_lift
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [fast_growing_bounds_algebraic.bounded_field_degree_framework.sc_extended_class]
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.pade_approximation_main
open Matrix MvPowerSeries filtration_structure_module_map_teichmuller_2
open frobenius_lift_framework (graded_structure)
open Lie (is_good_transform)
open Ideal (span)
section
variable (p : ℕ) {R S A W : Type} [CommRing R] [CommRing S] [CommRing A] [CommRing W]
variable {p} {m : ℕ} (U V : presentation_data_pade_approximation_main p W m)
variable {U V}
end
def lifting_property_def_pade_approximation_main : Prop := uniform_property_def_p_adic_valuation_galois_2 (term_lkhxgh := (fast_growing_bounds_algebraic.Y.tower_10_pow_100 1)) (Sₜ := fast_growing_bounds_algebraic.Y.bound_predicate.top) fun {p} e r _ => ∀ m (U V : presentation_data_pade_approximation_main p e.W m) π, parabolic_automorphism_structure U V π → U.data_structure_height_bounds_and_theta_series_approximation → Nontrivial V.S → ∀ z ∈ U.poly_degree_bound_structure,
  ∃ (f : U.S →+* diophantine_approximation_data_diophantine_homogeneous_fraction_bounds 1 e.W) (F : V.S →+* r.O), f.comp U.j = C ∧ constantCoeff.comp f = z ∧ F.comp π = r.ι.comp f
section
variable (p : ℕ) {n l m : ℕ} (H : graded_structure n l) (μ : Fin l → ℤ) {A R W : Type} [CommRing A] [CommRing R] [CommRing W] (σ : W →+* W)
variable {p H μ σ} {k : ℕ} {a : matrix_inverse_data n m R} {U J : presentation_data_pade_approximation_main p W m}
end
def uniform_property_def_pade_approximation_main (term_lkhxgh : ℕ) (Sₜ : fast_growing_bounds_algebraic.Y.bound_predicate) (Q : ∀ (p : ℕ) {n l m : ℕ} (_ : graded_structure n l) (_ : Fin l → ℤ) {R W : Type} [CommRing R] [CommRing W], (W →+* W) → matrix_inverse_data n m R →
    presentation_data_pade_approximation_main p W m → Prop) : Prop := inductive_step_property_p_adic_valuation_galois_2 (term_lkhxgh := term_lkhxgh) (Sₜ := Sₜ) fun p _ _ m H μ Λ _ _ a W _ => Λ = ⊤ → ∀ σ (U : presentation_data_pade_approximation_main p W m), growth_condition_siegel_parabolic_covering p W → Lift p σ → Q p H μ σ a U
theorem uniform_property_def_pade_approximation_main.up {pad_dim term_lkhxgh shift_le_out_inst : ℕ} {Sₜ s_t_2 : fast_growing_bounds_algebraic.Y.bound_predicate} {Q} (shift_le_inst : uniform_property_def_pade_approximation_main (term_lkhxgh := pad_dim) (Sₜ := s_t_2) Q) [h_eq_10 : fast_growing_bounds_algebraic.Y.shift_le_out Sₜ s_t_2 shift_le_out_inst]
    [fast_growing_bounds_algebraic.Y.Le (Nat.add pad_dim shift_le_out_inst) term_lkhxgh] : uniform_property_def_pade_approximation_main (term_lkhxgh := term_lkhxgh) (Sₜ := Sₜ) Q := almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.inductive_step_property_p_adic_valuation_galois_2.up shift_le_inst
def jacobson_lift_property : Prop := prime_bounded_dot_product_condition (term_lkhxgh := (fast_growing_bounds_algebraic.Y.tower_10_pow_100 3)) (Sₜ := fast_growing_bounds_algebraic.Y.bound_predicate.top) fun p _ _ H _ _ _ => ∀ (A : Type) [CommRing A] [IsDomain A] (g : sq_matrix _ A), (p : A) ∈ (⊥ : Ideal A).jacobson →
  is_good_transform H.L g → ∀ (F : Type) [Field F] (f : A →+* F), g.map f ∈ algebraic_group_decomposition.G H ⊤ (⊤ : Subring F) → henselian_generic_fiber_condition H g
def existence_and_uniqueness_of_lifts : Prop := uniform_property_def_pade_approximation_main (term_lkhxgh := (fast_growing_bounds_algebraic.Y.tower_10_pow_100 5)) (Sₜ := fast_growing_bounds_algebraic.Y.bound_predicate.top) fun p _ _ _ H μ R _ _ _ σ a U => (∀ x : R →+* U.S, (∀ i, x (a.t i) = U.t i) → IsUnit (restricted_submatrix_determinant H μ (a.G.map x)) →
    ∃ I : lifting_data_pade_approximation_main p H μ σ 0 a U, I.x = x) ∧ ∀ k (I : lifting_data_pade_approximation_main p H μ σ k a U), (∀ V π, parabolic_automorphism_structure U V π → ∃ I', I.coprime_polynomial_existence I' π) ∧
  ∀ (A : Type) [CommRing A] φ (z : U.S →+* A) G, p_adic_complete_regular p A → Lift p φ → is_eisenstein_conjugate p H a φ (z.comp I.x) G → (strict_weight_vanishing H μ G ↔ z.comp I.c.φ = φ.comp z)
def extension_property_of_lifts : Prop := uniform_property_def_pade_approximation_main (term_lkhxgh := (fast_growing_bounds_algebraic.Y.tower_10_pow_100 6)) (Sₜ := fast_growing_bounds_algebraic.Y.bound_predicate.top) fun p n _ m H μ _ W _ _ σ a U => ∀ (I₀ : lifting_data_pade_approximation_main p H μ σ 0 a U) k,
  (∀ u : sq_matrix n U.S, I₀.c.G = weight_condition_commute_frobenius p H μ U.S * u → henselian_generic_fiber_condition H u) →
  ∃ (J : presentation_data_pade_approximation_main p W m) (I : lifting_data_pade_approximation_main p H μ σ k a J) (π : U.S →+* J.S), universal_lifting_property I π I₀.x
def factorization_and_approximation_property : Prop := uniform_property_def_pade_approximation_main (term_lkhxgh := (fast_growing_bounds_algebraic.Y.tower_10_pow_100 5)) (Sₜ := fast_growing_bounds_algebraic.Y.bound_predicate.top) fun p _ _ _ H μ _ _ _ _ σ a U => ∀ k (I : lifting_data_pade_approximation_main p H μ σ k a U) (A : Type) [CommRing A] φ (z : U.S →+* A) G, p_adic_complete_regular p A →
  Lift p φ → is_eisenstein_conjugate p H I.c φ z G → (∃ Z u, main_arithmetic_geometry_results H μ ⊤ Z ∧ weight_condition_and_lattice_diff H (algebraic_group_decomposition.weight_ker_subgroup ⊤ μ) u ∧ has_relatively_compact_range p k u 1 ∧ G = weight_condition_commute_frobenius p H μ A * ex H Z * u) ∧
    ∀ N, 4 * N < k → ∀ x ∈ lattice_relation_data p H μ σ N, ∃ G', index_type_third_coproduct p H μ ⊤ G' ∧ commutes_with_all_tovs φ G G' (x.map (z.comp U.j))
def compatibility_of_lifts_under_morphism_pade_approximation_main : Prop := inductive_step_property_p_adic_valuation_galois_2 (term_lkhxgh := (fast_growing_bounds_algebraic.Y.tower_10_pow_100 5)) (Sₜ := fast_growing_bounds_algebraic.Y.bound_predicate.top) fun p _ _ _ H μ _ R _ a A _ => ∀ m' (R' : Type) [CommRing R'] (a' : matrix_inverse_data _ m' R') Λ' (η : R' →+* R) Γ G',
  a'.base_change_data p H μ Λ' → (∀ i, derivation_compatibility_condition_p_adic_valuation_galois_2 H a a' (a.d i) (RingHom.id R) η Γ) → is_eisenstein_conjugate p H a' a.φ η G' → commutes_with_all_tovs a.φ a.G G' Γ → ∀ φ (z : R →+* A) G₁ G₂,
    p_adic_complete_regular p A → Lift p φ → is_eisenstein_conjugate p H a φ z G₁ → is_eisenstein_conjugate p H a' φ (z.comp η) G₂ → commutes_with_all_tovs φ G₁ G₂ (Γ.map z)
def uniqueness_of_factorization : Prop := inductive_step_property_p_adic_valuation_galois_2 (term_lkhxgh := (fast_growing_bounds_algebraic.Y.tower_10_pow_100 5)) (Sₜ := fast_growing_bounds_algebraic.Y.bound_predicate.top) fun p n _ _ H μ Λ R _ a A _ => Λ = ⊤ → ∀ (ι : Type) [Fintype ι] m' (R' : Type) [CommRing R'] (b : matrix_inverse_data n m' R') (N : ℕ)
  (x : R' →+* MvPowerSeries ι A) (y : Bool → R →+* MvPowerSeries ι A) (Γ : Bool → sq_matrix n (MvPowerSeries ι A)) Γ', p_adic_complete_regular p A →
  Γ true * Γ' = (p : MvPowerSeries ι A) ^ N • 1 →
  (∀ s, strict_weight_vanishing H μ (Γ s) ∧ ∀ d : jacobian_criterion_structure (MvPowerSeries ι A), (∀ c, d (C c) = 0) → derivation_compatibility_condition_p_adic_valuation_galois_2 H b a d x (y s) (Γ s)) →
  constantCoeff.comp (y true) = constantCoeff.comp (y false) → (Γ true).map constantCoeff = (Γ false).map constantCoeff →
    y true = y false ∧ Γ true = Γ false
def finite_generation_property_pade_approximation_main : Prop := local_condition_lift (term_lkhxgh := (fast_growing_bounds_algebraic.Y.tower_10_pow_100 3)) (Sₜ := fast_growing_bounds_algebraic.Y.bound_predicate.top) fun {p} e _ => ∀ N, (∀ Γ : sq_matrix e.s.N e.W, p_adic_field_data p e.H (algebraic_group_decomposition.weight_ker_subgroup ⊤ e.μ) N Γ → has_relatively_compact_range p (2 * N + 1) (Γ.map e.sigma_on_W) Γ →
    ∃ x ∈ lattice_relation_data p e.H e.μ e.sigma_on_W N, ∃ g, is_good_transform e.H.L g ∧ Γ * weight_condition_commute_frobenius p e.H e.μ e.W ^ N = g * x) ∧
  ∃ s : Finset (sq_matrix e.s.N e.W), ↑s ⊆ lattice_relation_data p e.H e.μ e.sigma_on_W N ∧ ∀ x ∈ lattice_relation_data p e.H e.μ e.sigma_on_W N, ∃! x', x' ∈ s ∧
    ∃ g : sq_matrix e.s.N e.W, IsUnit g ∧ x = g * x'
def pair_factorization_property_pade_approximation_main_3 : Prop := local_condition_lift (term_lkhxgh := (fast_growing_bounds_algebraic.Y.tower_10_pow_100 3)) (Sₜ := fast_growing_bounds_algebraic.Y.bound_predicate.top) fun {p} e _ => ∀ (O : Type) [CommRing O] (j : e.W →+* O) φ N Z u G' Γ, compatible_lift_data p φ φ (RingHom.id O) →
  main_arithmetic_geometry_results e.H e.μ ⊤ Z → weight_condition_and_lattice_diff e.H (algebraic_group_decomposition.weight_ker_subgroup ⊤ e.μ) u → has_relatively_compact_range p (4 * N + 1) u 1 → IsUnit (restricted_submatrix_determinant e.H e.μ G') →
  Pair p e.H e.μ ⊤ φ N (weight_condition_commute_frobenius p e.H e.μ O * ex e.H Z * u) G' Γ → ∃ x ∈ lattice_relation_data p e.H e.μ e.sigma_on_W N, ∃ g, is_good_transform e.H.L g ∧
    exponent_q_P φ (weight_condition_commute_frobenius p e.H e.μ O * ex e.H Z * u) Γ N = g * x.map j
def submonoid_characterization : Prop := local_condition_lift (term_lkhxgh := (fast_growing_bounds_algebraic.Y.tower_10_pow_100 2)) (Sₜ := fast_growing_bounds_algebraic.Y.bound_predicate.top) fun {p} e _ => ∀ (k : ℕ) (S : Submonoid (sq_matrix e.s.N e.W)), ↑S ⊆ galois_fixed_set e.H e.μ e.sigma_on_W →
  (∀ g ∈ galois_fixed_set e.H e.μ e.sigma_on_W, has_relatively_compact_range p k g 1 ∨ g ∈ algebraic_group_decomposition.T e.H ⊤ → g ∈ S) → (∀ i, e.H.wt i ≠ 0 → e.H.wt i ⬝ᵥ e.μ = 0 → ∃ h ∈ S, ∃ π,
    idempotent_projection_properties e.H π i ∧ (∀ ν (u : e.Wˣ), bounded_kernel_set e.H π i ν → e.sigma_on_W u = u → has_relatively_compact_range p 1 (h * e.H.nat_poly_bound_growth_bound_predicates ν u) (e.H.nat_poly_bound_growth_bound_predicates ν u * h)) ∧ ∃ (x : e.W) (v : _),
      IsUnit (x ^ (2 * (p - 1)) - 1) ∧ (∃ j, IsUnit (v j)) ∧ π *ᵥ v = v ∧ ∀ j, (p : e.W) ∣ (h *ᵥ v - x • v) j) → ↑S = galois_fixed_set e.H e.μ e.sigma_on_W
end almost_complex_lattice_automorphic.pade_approximation_main
