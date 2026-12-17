import Proofs.p_adic_valuation_galois_2

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.pade_approximation_main
open Matrix MvPowerSeries filtration_structure_module_map_teichmuller_2
open frobenius_lift_framework (graded_structure)
open Lie (is_good_transform)
open Ideal (span)

section
variable (p : ℕ) {R S A W : Type} [CommRing R] [CommRing S] [CommRing A] [CommRing W]
abbrev project_onto_lie_g (A : Type) [CommRing A] : Ideal A := span {(p : A)}
def induces_etale_map_mod_p (η : R →+* S) : Prop := ∃ f : R ⧸ project_onto_lie_g p R →+* S ⧸ project_onto_lie_g p S, f.Etale ∧ f.comp (Ideal.Quotient.mk _) = (Ideal.Quotient.mk _).comp η
def growth_condition_siegel_parabolic_covering (W : Type) [CommRing W] : Prop := p.Prime ∧ p_adic_complete_regular p W ∧ (project_onto_lie_g p W).IsMaximal ∧
  ∀ f : Polynomial W, f.Monic → 0 < f.degree → ∃ a, (p : W) ∣ f.eval a
def compatible_lift_data (φ : R →+* R) (φ' : S →+* S) (i : R →+* S) : Prop :=
  p_adic_complete_regular p S ∧ (project_onto_lie_g p S).IsMaximal ∧ Lift p φ' ∧ φ'.comp i = i.comp φ ∧ induces_etale_map_mod_p p i
structure presentation_data_pade_approximation_main (W : Type) [CommRing W] (m : ℕ) where
  S : Type
  [ring : CommRing S]
  j : W →+* S
  t : Fin m → S
  pad : p_adic_complete_regular p S
  etale_and_subring : induces_etale_map_mod_p p (MvPolynomial.eval₂Hom j t)
attribute [instance] presentation_data_pade_approximation_main.ring
variable {p} {m : ℕ} (U V : presentation_data_pade_approximation_main p W m)
def parabolic_automorphism_structure (π : U.S →+* V.S) : Prop := π.comp U.j = V.j ∧ ∀ i, π (U.t i) = V.t i
def presentation_data_pade_approximation_main.poly_degree_bound_structure : Set (U.S →+* W) := {z | z.comp U.j = RingHom.id W}
def presentation_data_pade_approximation_main.is_clearable_by_scaling (𝒪 : Set (U.S →+* W)) : Prop := ∀ f, (∀ z ∈ U.poly_degree_bound_structure, z ∈ 𝒪 → (p : W) ∣ z f) → (p : U.S) ∣ f
abbrev presentation_data_pade_approximation_main.data_structure_height_bounds_and_theta_series_approximation : Prop := (project_onto_lie_g p U.S).IsPrime
def presentation_data_pade_approximation_main.root_system_parameters (z : U.S →+* W) (θ : U.S →+* diophantine_approximation_data_diophantine_homogeneous_fraction_bounds m W) : Prop :=
  θ.comp U.j = C ∧ constantCoeff.comp θ = z ∧ ∀ i, θ (U.t i) = C (z (U.t i)) + X i
variable {U V}
def product_dimension_structure (π : U.S →+* V.S) (z : U.S →+* W) (s : Set V.S) : Prop := ∃ (B Q : Type) (_ : CommRing B) (_ : CommRing Q) (θ : U.S →+* B)
  (r : B →+* diophantine_approximation_data_diophantine_homogeneous_fraction_bounds m W) (β : B →+* Q) (F : V.S →+* Q), U.root_system_parameters z (r.comp θ) ∧ truncation_cone_approximation p β ∧ IsRegular (p : Q) ∧ F.comp π = β.comp θ ∧
    ∀ u ∈ s, F u ∈ β.range
end
def forall_prime_instances (Q : ∀ (p : ℕ) {W : Type} [CommRing W] {m : ℕ}, presentation_data_pade_approximation_main p W m → Prop) : Prop :=
  ∀ p (W : Type) [CommRing W] m (U : presentation_data_pade_approximation_main p W m), growth_condition_siegel_parabolic_covering p W → Q p U
def inductive_property_on_etale_maps (Q : ∀ (_ : ℕ) {R S : Type} [CommRing R] [CommRing S], (R →+* S) → ∀ (A : Type) [CommRing A], Prop) : Prop :=
  ∀ (p : ℕ) (R S A : Type) [CommRing R] [CommRing S] [CommRing A] (η : R →+* S), p.Prime → p_adic_complete_regular p S → induces_etale_map_mod_p p η → Q p η A

def formal_etale_algebraic_uniqueness : Prop := inductive_property_on_etale_maps fun p R S _ _ η B _ => ∀ I : Ideal B, IsAdicComplete I B → (p : B) ∈ I → ∀ (x : R →+* B) (y : S →+* B ⧸ I),
  y.comp η = (Ideal.Quotient.mk I).comp x → ∃! y' : S →+* B, (Ideal.Quotient.mk I).comp y' = y ∧ y'.comp η = x
def etale_mod_p_lifting : Prop := ∀ (p : ℕ) (A T : Type) [CommRing A] [CommRing T] (f : A ⧸ project_onto_lie_g p A →+* T), IsRegular (p : A) → f.Etale →
  ∃ (B : Type) (_ : CommRing B) (i : A →+* B) (q : B →+* T), p_adic_complete_regular p B ∧ Function.Surjective q ∧ RingHom.ker q = project_onto_lie_g p B ∧
    q.comp i = f.comp (Ideal.Quotient.mk _)
def theta_functoriality : Prop := inductive_property_on_etale_maps fun p R S _ _ η A _ => ∀ x : R →+* A, IsRegular (p : A) → ∃ (B : Type) (_ : CommRing B) (i : A →+* B)
  (y : S →+* B), p_adic_complete_regular p B ∧ induces_etale_map_mod_p p i ∧ y.comp η = i.comp x ∧ ∀ (T : Type) [CommRing T] (u : A →+* T) (v : S →+* T),
    IsAdicComplete (project_onto_lie_g p T) T → v.comp η = u.comp x → ∃! w : B →+* T, w.comp i = u ∧ w.comp y = v
def etale_standard_property : Prop := ∀ (R S : Type) [CommRing R] [CommRing S] (f : R →+* S), f.Etale → ∃ (n : ℕ) (a b : Fin n → S), ∑ l, a l * b l = 1 ∧
  ∀ (T : Type) [CommRing T] (x y : S →+* T), x.comp f = y.comp f → ∀ s, (∑ l, x (a l) * y (b l)) * (x s - y s) = 0
def p_henselian_ring_conditions : Prop := forall_prime_instances fun p W _ m U => IsNoetherianRing U.S ∧ (project_onto_lie_g p U.S).IsRadical ∧
  (∀ 𝔪 : Ideal U.S, 𝔪.IsMaximal → ∃ z ∈ U.poly_degree_bound_structure, 𝔪 = (project_onto_lie_g p W).comap z) ∧ U.is_clearable_by_scaling Set.univ ∧
  (∀ h, ∃ (V : presentation_data_pade_approximation_main p W m) (π : U.S →+* V.S), parabolic_automorphism_structure U V π ∧ IsUnit (π h) ∧ (∀ b, ∃ a k, (p : V.S) ∣ π h ^ k * b - π a) ∧
    (∀ a, (p : V.S) ∣ π a → ∃ k, (p : U.S) ∣ h ^ k * a) ∧
    ∀ (T : Type) [CommRing T] (u : U.S →+* T), IsAdicComplete (project_onto_lie_g p T) T → IsUnit (u h) → ∃! w : V.S →+* T, w.comp π = u) ∧
  ∃ (n : ℕ) (ε : Fin n → U.S), CompleteOrthogonalIdempotents ε ∧ ∀ i, (span {(p : U.S), 1 - ε i}).IsPrime
def p_henselian_separation_property : Prop := forall_prime_instances fun p _ _ _ U => ∀ z ∈ U.poly_degree_bound_structure, (∃! θ, U.root_system_parameters z θ) ∧ ∀ θ, U.root_system_parameters z θ → ∀ r h,
  θ r ∈ span {(p : diophantine_approximation_data_diophantine_homogeneous_fraction_bounds _ _), θ h} → ∃ s, IsUnit (z s) ∧ s * r ∈ span {(p : U.S), h}
def p_henselian_dual_basis : Prop := forall_prime_instances fun p _ _ m U => (∀ V π, parabolic_automorphism_structure U V π → induces_etale_map_mod_p p π) ∧ ∃ d : Fin m → jacobian_criterion_structure U.S,
  (∀ i, (∀ w, d i (U.j w) = 0) ∧ ∀ l, d i (U.t l) = if i = l then 1 else 0) ∧
  (∀ (T : Type) [CommRing T] (u : U.S →+* T) (δ : jacobian_criterion_structure T), IsHausdorff (project_onto_lie_g p T) T → ∀ f, δ (u f) = ∑ i, u (d i f) * δ (u (U.t i))) ∧
  ∀ τ : Fin m → U.S, IsUnit (of fun i l => d i (τ l)).det → induces_etale_map_mod_p p (MvPolynomial.eval₂Hom U.j τ)
def p_henselian_extension_completeness : Prop := forall_prime_instances fun p W _ _ U => (∀ 𝒪, U.is_clearable_by_scaling 𝒪 → ∀ (i : ℕ) f, (∀ z ∈ U.poly_degree_bound_structure, z ∈ 𝒪 → (p : W) ^ i ∣ z f) → (p : U.S) ^ i ∣ f) ∧
  ∀ V π, parabolic_automorphism_structure U V π → (∀ 𝒪, U.is_clearable_by_scaling 𝒪 → V.is_clearable_by_scaling {z | z.comp π ∈ 𝒪}) ∧ (∀ 𝒪, V.data_structure_height_bounds_and_theta_series_approximation → U.is_clearable_by_scaling ((·.comp π) '' 𝒪) → V.is_clearable_by_scaling 𝒪) ∧
    (U.data_structure_height_bounds_and_theta_series_approximation → Nontrivial V.S → truncation_cone_approximation p π ∧ ∃ h, ¬ (p : U.S) ∣ h ∧ ∀ z ∈ U.poly_degree_bound_structure, IsUnit (z h) → ∃ z' : V.S →+* W, z'.comp π = z) ∧
    ∀ (P : Ideal U.S) (Q : Ideal V.S), P.IsPrime → Q.IsPrime → (p : U.S) ∈ P → P ≤ Q.comap π →
      ∃ Q' ≤ Q, Q'.IsPrime ∧ Q'.comap π = P
def p_henselian_polynomial_root_lifting : Prop := forall_prime_instances fun p W _ m U => U.data_structure_height_bounds_and_theta_series_approximation → ∀ P : Polynomial U.S, P ≠ 0 → ∃ (h : U.S) (V : presentation_data_pade_approximation_main p W m) (π : U.S →+* V.S) (y : V.S),
  ¬ (p : U.S) ∣ h ∧ parabolic_automorphism_structure U V π ∧ ∀ z ∈ U.poly_degree_bound_structure, IsUnit (z h) → ∀ θ u, U.root_system_parameters z θ → P.eval₂ θ u = 0 →
    ∃ θ' : V.S →+* diophantine_approximation_data_diophantine_homogeneous_fraction_bounds m W, θ'.comp π = θ ∧ θ' y = u
def subfield_integral_element : Prop := forall_prime_instances fun p W _ _ U => ∀ V π u, parabolic_automorphism_structure U V π → U.data_structure_height_bounds_and_theta_series_approximation → Nontrivial V.S →
  ((∀ z ∈ V.poly_degree_bound_structure, ∀ z' : V.S →+* W, z.comp π = z'.comp π → (p : W) ∣ z u - z' u) → ∀ z ∈ U.poly_degree_bound_structure, product_dimension_structure π z {u} →
    ∃ s r, IsUnit (z s) ∧ (p : V.S) ∣ π s * u - π r) ∧
  ((∀ z ∈ V.poly_degree_bound_structure, ∀ z' : V.S →+* W, z.comp π = z'.comp π → z u = z' u) → (∀ z ∈ U.poly_degree_bound_structure, product_dimension_structure π z {u}) → u ∈ π.range)
def auxiliary_condition_c : Prop := forall_prime_instances fun p W _ m U => ∀ (κ O : Type) [CommRing O] (y : U.S →+* O) (w : κ → O) (𝒪 : Set ((Fin m → W) × (κ → W))) (i : ℕ),
  (project_onto_lie_g p O).IsMaximal → (∀ f : MvPolynomial (Fin m ⊕ κ) W, (∀ o ∈ 𝒪, (p : W) ^ i ∣ MvPolynomial.eval (Sum.elim o.1 o.2) f) →
    (p : O) ^ i ∣ f.eval₂ (y.comp U.j) (Sum.elim (y ∘ U.t) w)) → ∀ F : MvPolynomial κ U.S,
      (∀ o ∈ 𝒪, ∀ z ∈ U.poly_degree_bound_structure, z ∘ U.t = o.1 → (p : W) ^ i ∣ F.eval₂ z o.2) → (p : O) ^ i ∣ F.eval₂ y w
def valuation_power_of_prime : Prop := (inductive_property_on_etale_maps fun p R S _ _ η O _ => ∀ φ (x : R →+* O) (Q : Ideal S), compatible_lift_data p φ φ (RingHom.id O) → Q.IsPrime →
    Q.comap η = (project_onto_lie_g p O).comap x → ∃ (T : Type) (_ : CommRing T) (ψ : T →+* T) (i : O →+* T) (y : S →+* T), compatible_lift_data p φ ψ i ∧
      y.comp η = i.comp x ∧ Q = (project_onto_lie_g p T).comap y) ∧
  ∀ (p : ℕ) (O S : Type) [CommRing O] [CommRing S] φ ψ (i : O →+* S) u, p.Prime → compatible_lift_data p φ φ (RingHom.id O) → compatible_lift_data p φ ψ i →
    (∀ (T : Type) [CommRing T] χ (γ γ' : S →+* T), compatible_lift_data p ψ χ γ → compatible_lift_data p ψ χ γ' → γ.comp i = γ'.comp i → γ u = γ' u) → u ∈ i.range
abbrev embed_to_r_vector (k : Type) [Field k] := algebraMap (PowerSeries k) (LaurentSeries k)
def alg_closed_laurent_series_integral_property : Prop := ∀ (k K : Type) [Field k] [IsAlgClosed k] [Field K] [Algebra (LaurentSeries k) K]
  [FiniteDimensional (LaurentSeries k) K] [Algebra.IsSeparable (LaurentSeries k) K], ∃ ρ : K ≃+* LaurentSeries k,
    (∀ c, ρ (algebraMap _ K (embed_to_r_vector k (.C c))) = embed_to_r_vector k (.C c)) ∧
    ∀ u, ρ u ∈ (embed_to_r_vector k).range ↔ ((algebraMap _ K).comp (embed_to_r_vector k)).IsIntegralElem u
def p_henselian_constant_coefficient_lifting : Prop := uniform_property_across_locals fun {p} e r _ => ∀ m (U V : presentation_data_pade_approximation_main p e.W m) π, parabolic_automorphism_structure U V π → U.data_structure_height_bounds_and_theta_series_approximation → Nontrivial V.S → ∀ z ∈ U.poly_degree_bound_structure,
  ∃ (f : U.S →+* diophantine_approximation_data_diophantine_homogeneous_fraction_bounds 1 e.W) (F : V.S →+* r.O), f.comp U.j = C ∧ constantCoeff.comp f = z ∧ F.comp π = r.ι.comp f

section
variable (p : ℕ) {n l m : ℕ} (H : graded_structure n l) (μ : Fin l → ℤ) {A R W : Type} [CommRing A] [CommRing R] [CommRing W] (σ : W →+* W)
def henselian_generic_fiber_condition (g : sq_matrix n A) : Prop := is_good_transform H.L g ∧ ∀ (F : Type) [Field F] (f : A →+* F), g.map f ∈ algebraic_group_decomposition.G H ⊤ (⊤ : Subring F)
abbrev has_relatively_compact_range (k : ℕ) : sq_matrix n A → sq_matrix n A → Prop := algebraic_group_decomposition.comparison_condition (span {(p : A) ^ k})
def galois_fixed_set : Set (sq_matrix n W) := {g | g ∈ algebraic_group_decomposition.G H (algebraic_group_decomposition.weight_ker_subgroup ⊤ μ) ⊤ ∧ g.map σ = g}
def diagonal_twist (N : ℕ) (ν : Fin l → ℤ) (A : Type) [CommRing A] : sq_matrix n A := diagonal fun i => (p : A) ^ (2 * N - H.wt i ⬝ᵥ (ν + (N : ℤ) • μ)).toNat
def lattice_relation_data (N : ℕ) : Set (sq_matrix n W) := {x | ∃ ν, ∃ g ∈ galois_fixed_set H μ σ, (∀ i, |H.wt i ⬝ᵥ ν| ≤ N) ∧ x = diagonal_twist p H μ N ν W * g}
def idempotent_projection_properties (π : sq_matrix n A) (i : Fin n) : Prop := π * π = π ∧ (∀ y, Commute π (ad H.L A y)) ∧ π *ᵥ Pi.single i 1 = Pi.single i 1
def bounded_kernel_set (π : sq_matrix n A) (i : Fin n) (ν : Fin l → ℤ) : Prop := H.wt i ⬝ᵥ ν = 0 ∧ ∀ j, π *ᵥ Pi.single j 1 = 0 → H.wt j ⬝ᵥ ν = 0
def weight_data_structure_analytic_structural_axioms (k : ℕ) (G : sq_matrix n A) : Prop := ∃ u, weight_condition_and_lattice_diff H (algebraic_group_decomposition.weight_ker_subgroup ⊤ μ) u ∧ has_relatively_compact_range p k u 1 ∧ G = weight_condition_commute_frobenius p H μ A * u
structure lifting_data_pade_approximation_main (k : ℕ) (a : matrix_inverse_data n m R) (U : presentation_data_pade_approximation_main p W m) where
  x : R →+* U.S
  c : matrix_inverse_data n m U.S
  e : sq_matrix n U.S
  block_embed : ∀ i, x (a.t i) = U.t i ∧ c.t i = U.t i
  ok : c.base_change_data p H μ ⊤ ∧ c.φ.comp U.j = U.j.comp σ ∧ weight_data_structure_analytic_structural_axioms p H μ k c.G
  fr : henselian_generic_fiber_condition H e ∧ strict_weight_vanishing H μ e ∧ (∀ d, derivation_compatibility_condition_p_adic_valuation_galois_2 H a c d x (RingHom.id _) e) ∧ ∃ G, is_eisenstein_conjugate p H a c.φ x G ∧ commutes_with_all_tovs c.φ G c.G e
variable {p H μ σ} {k : ℕ} {a : matrix_inverse_data n m R} {U J : presentation_data_pade_approximation_main p W m}
structure universal_lifting_property (I : lifting_data_pade_approximation_main p H μ σ k a J) (π : U.S →+* J.S) (x : R →+* U.S) : Prop where
  hm : parabolic_automorphism_structure U J π ∧ I.x = π.comp x ∧ π.Finite ∧ truncation_cone_approximation p π
  un : ∀ (A : Type) [CommRing A] φ (y : U.S →+* A) G G' ε, p_adic_complete_regular p A → Lift p φ → is_eisenstein_conjugate p H a φ (y.comp x) G → henselian_generic_fiber_condition H ε → strict_weight_vanishing H μ ε →
    weight_data_structure_analytic_structural_axioms p H μ k G' → commutes_with_all_tovs φ G G' ε → ∃! z : J.S →+* A, z.comp π = y ∧ has_relatively_compact_range p k (I.e.map z) ε
  tr : ∀ (A : Type) [CommRing A] (z z' : J.S →+* A), p_adic_complete_regular p A → (project_onto_lie_g p A).IsPrime → z.comp π = z'.comp π →
    ∃ g ∈ galois_fixed_set H μ σ, has_relatively_compact_range p k (I.e.map z') (g.map (z.comp J.j) * I.e.map z)
def lifting_data_pade_approximation_main.coprime_polynomial_existence (I : lifting_data_pade_approximation_main p H μ σ k a U) (I' : lifting_data_pade_approximation_main p H μ σ k a J) (π : U.S →+* J.S) : Prop := parabolic_automorphism_structure U J π ∧ I'.x = π.comp I.x ∧
  I'.e = I.e.map π ∧ I'.c.φ.comp π = π.comp I.c.φ ∧ I'.c.G = I.c.G.map π ∧ ∀ i, I'.c.A i = π ∘ I.c.A i
end
def induction_hypothesis_scheme (Q : ∀ (p : ℕ) {n l m : ℕ} (_ : graded_structure n l) (_ : Fin l → ℤ) {R W : Type} [CommRing R] [CommRing W], (W →+* W) → matrix_inverse_data n m R →
    presentation_data_pade_approximation_main p W m → Prop) : Prop := strong_induction_scheme fun p _ _ m H μ Λ _ _ a W _ => Λ = ⊤ → ∀ σ (U : presentation_data_pade_approximation_main p W m), growth_condition_siegel_parabolic_covering p W → Lift p σ → Q p H μ σ a U
def jacobson_radical_condition : Prop := uniform_predicate_for_all_primes fun p _ _ H _ _ _ => ∀ (A : Type) [CommRing A] [IsDomain A] (g : sq_matrix _ A), (p : A) ∈ (⊥ : Ideal A).jacobson →
  is_good_transform H.L g → ∀ (F : Type) [Field F] (f : A →+* F), g.map f ∈ algebraic_group_decomposition.G H ⊤ (⊤ : Subring F) → henselian_generic_fiber_condition H g
def congruence_lifting_property : Prop := uniform_predicate_for_all_primes fun p _ _ H _ Λ _ => ∀ (A : Type) [CommRing A] (g : sq_matrix _ A) (k : ℕ), p_adic_complete_regular p A → 0 < k →
  weight_condition_and_lattice_diff H Λ (g.map (Ideal.Quotient.mk (span {(p : A) ^ k}))) → ∃ g', weight_condition_and_lattice_diff H Λ g' ∧ has_relatively_compact_range p k g' g
def main_inductive_statement_pade_approximation_main : Prop := induction_hypothesis_scheme fun p _ _ _ H μ R _ _ _ σ a U => (∀ x : R →+* U.S, (∀ i, x (a.t i) = U.t i) → IsUnit (restricted_submatrix_determinant H μ (a.G.map x)) →
    ∃ I : lifting_data_pade_approximation_main p H μ σ 0 a U, I.x = x) ∧ ∀ k (I : lifting_data_pade_approximation_main p H μ σ k a U), (∀ V π, parabolic_automorphism_structure U V π → ∃ I', I.coprime_polynomial_existence I' π) ∧
  ∀ (A : Type) [CommRing A] φ (z : U.S →+* A) G, p_adic_complete_regular p A → Lift p φ → is_eisenstein_conjugate p H a φ (z.comp I.x) G → (strict_weight_vanishing H μ G ↔ z.comp I.c.φ = φ.comp z)
def base_change_lifting : Prop := uniform_predicate_for_all_primes fun p n _ H μ _ _ => ∀ (A : Type) [CommRing A] (φ : A →+* A) (u : sq_matrix n A) (k : ℕ), p_adic_complete_regular p A → Lift p φ →
  weight_condition_and_lattice_diff H (algebraic_group_decomposition.weight_ker_subgroup ⊤ μ) u → henselian_generic_fiber_condition H u → ∃ (B : Type) (_ : CommRing B) (i : A →+* B) (ψ : B →+* B) (h : sq_matrix n B), p_adic_complete_regular p B ∧ induces_etale_map_mod_p p i ∧
    i.Finite ∧ (∀ P : Ideal A, P.IsPrime → (p : A) ∈ P → ∃ Q : Ideal B, Q.IsPrime ∧ Q.comap i = P) ∧ Lift p ψ ∧
    ψ.comp i = i.comp φ ∧ weight_condition_and_lattice_diff H (algebraic_group_decomposition.weight_ker_subgroup ⊤ μ) h ∧ has_relatively_compact_range p k (h.map ψ * u.map i) h ∧ ∀ (T : Type) [CommRing T] χ (y : A →+* T) ε,
      p_adic_complete_regular p T → Lift p χ → χ.comp y = y.comp φ → weight_condition_and_lattice_diff H (algebraic_group_decomposition.weight_ker_subgroup ⊤ μ) ε → has_relatively_compact_range p k (ε.map χ * u.map y) ε →
        ∃! z : B →+* T, z.comp i = y ∧ has_relatively_compact_range p k (h.map z) ε
def inductive_step_statement_pade_approximation_main : Prop := induction_hypothesis_scheme fun p n _ m H μ _ W _ _ σ a U => ∀ (I₀ : lifting_data_pade_approximation_main p H μ σ 0 a U) k,
  (∀ u : sq_matrix n U.S, I₀.c.G = weight_condition_commute_frobenius p H μ U.S * u → henselian_generic_fiber_condition H u) →
  ∃ (J : presentation_data_pade_approximation_main p W m) (I : lifting_data_pade_approximation_main p H μ σ k a J) (π : U.S →+* J.S), universal_lifting_property I π I₀.x
def existence_of_factorization_and_lifting : Prop := induction_hypothesis_scheme fun p _ _ _ H μ _ _ _ _ σ a U => ∀ k (I : lifting_data_pade_approximation_main p H μ σ k a U) (A : Type) [CommRing A] φ (z : U.S →+* A) G, p_adic_complete_regular p A →
  Lift p φ → is_eisenstein_conjugate p H I.c φ z G → (∃ Z u, main_arithmetic_geometry_results H μ ⊤ Z ∧ weight_condition_and_lattice_diff H (algebraic_group_decomposition.weight_ker_subgroup ⊤ μ) u ∧ has_relatively_compact_range p k u 1 ∧ G = weight_condition_commute_frobenius p H μ A * ex H Z * u) ∧
    ∀ N, 4 * N < k → ∀ x ∈ lattice_relation_data p H μ σ N, ∃ G', index_type_third_coproduct p H μ ⊤ G' ∧ commutes_with_all_tovs φ G G' (x.map (z.comp U.j))
def congruence_compatibility : Prop := strong_induction_scheme fun p _ _ _ H μ _ R _ a A _ => ∀ m' (R' : Type) [CommRing R'] (a' : matrix_inverse_data _ m' R') Λ' (η : R' →+* R) Γ G',
  a'.base_change_data p H μ Λ' → (∀ i, derivation_compatibility_condition_p_adic_valuation_galois_2 H a a' (a.d i) (RingHom.id R) η Γ) → is_eisenstein_conjugate p H a' a.φ η G' → commutes_with_all_tovs a.φ a.G G' Γ → ∀ φ (z : R →+* A) G₁ G₂,
    p_adic_complete_regular p A → Lift p φ → is_eisenstein_conjugate p H a φ z G₁ → is_eisenstein_conjugate p H a' φ (z.comp η) G₂ → commutes_with_all_tovs φ G₁ G₂ (Γ.map z)
def idempotent_existence_proposition : Prop := strong_induction_scheme fun p n _ _ H μ Λ R _ a A _ => Λ = ⊤ → ∀ (ι : Type) [Fintype ι] m' (R' : Type) [CommRing R'] (b : matrix_inverse_data n m' R') (N : ℕ)
  (x : R' →+* MvPowerSeries ι A) (y : Bool → R →+* MvPowerSeries ι A) (Γ : Bool → sq_matrix n (MvPowerSeries ι A)) Γ', p_adic_complete_regular p A →
  Γ true * Γ' = (p : MvPowerSeries ι A) ^ N • 1 →
  (∀ s, strict_weight_vanishing H μ (Γ s) ∧ ∀ d : jacobian_criterion_structure (MvPowerSeries ι A), (∀ c, d (C c) = 0) → derivation_compatibility_condition_p_adic_valuation_galois_2 H b a d x (y s) (Γ s)) →
  constantCoeff.comp (y true) = constantCoeff.comp (y false) → (Γ true).map constantCoeff = (Γ false).map constantCoeff →
    y true = y false ∧ Γ true = Γ false
def idempotent_transfer_lemma : Prop := universal_property_over_primes fun {p} e _ => ∀ N, (∀ Γ : sq_matrix e.s.N e.W, p_adic_field_data p e.H (algebraic_group_decomposition.weight_ker_subgroup ⊤ e.μ) N Γ → has_relatively_compact_range p (2 * N + 1) (Γ.map e.sigma_on_W) Γ →
    ∃ x ∈ lattice_relation_data p e.H e.μ e.sigma_on_W N, ∃ g, is_good_transform e.H.L g ∧ Γ * weight_condition_commute_frobenius p e.H e.μ e.W ^ N = g * x) ∧
  ∃ s : Finset (sq_matrix e.s.N e.W), ↑s ⊆ lattice_relation_data p e.H e.μ e.sigma_on_W N ∧ ∀ x ∈ lattice_relation_data p e.H e.μ e.sigma_on_W N, ∃! x', x' ∈ s ∧
    ∃ g : sq_matrix e.s.N e.W, IsUnit g ∧ x = g * x'
def diagonal_matrix_factorization : Prop := universal_property_over_primes fun {p} e _ => ∀ (O : Type) [CommRing O] (j : e.W →+* O) φ N Z u G' Γ, compatible_lift_data p φ φ (RingHom.id O) →
  main_arithmetic_geometry_results e.H e.μ ⊤ Z → weight_condition_and_lattice_diff e.H (algebraic_group_decomposition.weight_ker_subgroup ⊤ e.μ) u → has_relatively_compact_range p (4 * N + 1) u 1 → IsUnit (restricted_submatrix_determinant e.H e.μ G') →
  Pair p e.H e.μ ⊤ φ N (weight_condition_commute_frobenius p e.H e.μ O * ex e.H Z * u) G' Γ → ∃ x ∈ lattice_relation_data p e.H e.μ e.sigma_on_W N, ∃ g, is_good_transform e.H.L g ∧
    exponent_q_P φ (weight_condition_commute_frobenius p e.H e.μ O * ex e.H Z * u) Γ N = g * x.map j
def cone_pullback_descent : Prop := uniform_property_across_locals fun {p} e r _ => ∀ m (R R' : Type) [CommRing R] [CommRing R'] (a : matrix_inverse_data _ m R) (a' : matrix_inverse_data _ m R') (U V : presentation_data_pade_approximation_main p e.W m) N
  (I : lifting_data_pade_approximation_main p e.H e.μ e.sigma_on_W (4 * N + 1) a U) (I' : lifting_data_pade_approximation_main p e.H e.μ e.sigma_on_W (4 * N + 1) a V) π, ∀ x ∈ lattice_relation_data p e.H e.μ e.sigma_on_W N,
  ∀ (y : R' →+* V.S) g G' (f : U.S →+* diophantine_approximation_data_diophantine_homogeneous_fraction_bounds 1 e.W) (F : V.S →+* r.O), a.base_change_data p e.H e.μ ⊤ → a'.base_change_data p e.H e.μ ⊤ → I.coprime_polynomial_existence I' π →
    is_good_transform e.H.L g → strict_weight_vanishing e.H e.μ g → (∀ d, derivation_compatibility_condition_p_adic_valuation_galois_2 e.H I'.c a' d (RingHom.id _) y (g * x.map V.j)) → is_eisenstein_conjugate p e.H a' I'.c.φ y G' →
    commutes_with_all_tovs I'.c.φ I'.c.G G' (g * x.map V.j) → f.comp U.j = C → F.comp π = r.ι.comp f → fixes_low_vectors r.ρ (F.comp y) →
    (∀ i, IsAlgebraic r.ι.range (F (y (a'.t i)))) → (∀ i j, IsAlgebraic r.ι.range (F (g i j))) →
      product_dimension_structure π (constantCoeff.comp f) (Set.range y ∪ {u | ∃ i j, u = g i j})
def submonoid_equality_criterion_pade_approximation_main : Prop := universal_property_over_primes fun {p} e _ => ∀ (k : ℕ) (S : Submonoid (sq_matrix e.s.N e.W)), ↑S ⊆ galois_fixed_set e.H e.μ e.sigma_on_W →
  (∀ g ∈ galois_fixed_set e.H e.μ e.sigma_on_W, has_relatively_compact_range p k g 1 ∨ g ∈ algebraic_group_decomposition.T e.H ⊤ → g ∈ S) → (∀ i, e.H.wt i ≠ 0 → e.H.wt i ⬝ᵥ e.μ = 0 → ∃ h ∈ S, ∃ π,
    idempotent_projection_properties e.H π i ∧ (∀ ν (u : e.Wˣ), bounded_kernel_set e.H π i ν → e.sigma_on_W u = u → has_relatively_compact_range p 1 (h * e.H.nat_poly_bound_growth_bound_predicates ν u) (e.H.nat_poly_bound_growth_bound_predicates ν u * h)) ∧ ∃ (x : e.W) (v : _),
      IsUnit (x ^ (2 * (p - 1)) - 1) ∧ (∃ j, IsUnit (v j)) ∧ π *ᵥ v = v ∧ ∀ j, (p : e.W) ∣ (h *ᵥ v - x • v) j) → ↑S = galois_fixed_set e.H e.μ e.sigma_on_W
def teichmuller_existence_uniqueness : Prop := uniform_predicate_for_all_primes fun p _ _ H μ Λ _ => ∀ (W : Type) [CommRing W] (σ : W →+* W) m (c : matrix_inverse_data _ m (diophantine_approximation_data_diophantine_homogeneous_fraction_bounds m W)), p_adic_complete_regular p W → c.base_change_data p H μ Λ →
  (∀ i, c.t i = X i ∧ constantCoeff (c.φ (X i)) = 0 ∧ ∀ w, c.d i (C w) = 0) → c.φ.comp C = C.comp σ → c.G = weight_condition_commute_frobenius p H μ _ →
  (∀ i, main_arithmetic_geometry_results H μ Λ (c.A i)) ∧ ∀ b, ∃! q, constantCoeff q = 1 ∧ c.φ q = q ^ p ∧ ∀ i, c.d i q = q * c.A i b

end almost_complex_lattice_automorphic.pade_approximation_main
