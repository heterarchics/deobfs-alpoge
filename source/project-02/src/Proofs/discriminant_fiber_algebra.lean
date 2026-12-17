import Proofs.analytic_curve_integral_closure
import Proofs.good_behavior_existence
import Proofs.fiberwise_integral_finiteness

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.discriminant_fiber_algebra
open integral_covering_and_lifting

section
variable {k d : ℕ}

def denominator_2 {R S : Type} [CommRing R] [CommRing S] [Algebra R S] (c : configuration_type_transcendence_size_parameter_2 k → R) (φ f : S) : S :=
  f ^ k - φ ^ (k + 1) + ∑ p : configuration_type_transcendence_size_parameter_2 k, c p • (φ ^ (p.1.1 : ℕ) * f ^ (p.1.2 : ℕ))

def order_gap_property (A : Subalgebra ℂ ℂ⸨X⸩) (γ : ℕ) : Prop :=
  (∀ y ∈ A, y.order ≤ 0) ∧ {j : ℕ | ∀ y ∈ A, y.order ≠ -j}.encard = γ

def proper_flat_cover_structure (A B : Subalgebra ℂ ℂ⸨X⸩) : Prop := ∀ y, y ∈ B ↔ IsIntegral A y ∧ ∃ a ∈ A, a ≠ 0 ∧ a * y ∈ A

variable {A : Subalgebra ℂ ℂ⸨X⸩}

def dual_tangent_basis_schmidt_evertse_ferretti_toolkit_3 (φ : A) (b : Fin k → A) : Prop := ∀ y, ∃! q : Fin k → ℂ[X], y = ∑ a, aeval φ (q a) * b a

def adjoin_element_of_sequence (φ : A) (T : ℂ) : Set (A →ₐ[ℂ] ℂ) := {x | x φ = T}

def vandermonde_moment_matrix (φ : A) (h : Fin k → A) (T : ℂ) : ℂ := (Matrix.of fun a a' => ∑ᶠ x ∈ adjoin_element_of_sequence φ T, x (h a) * x (h a')).det

def discriminant_divisibility_discriminant_fiber_algebra (k : ℕ) (φ : A) (D : ℂ[X]) : Prop := ∃ (b : Fin k → A) (c : ℂ), dual_tangent_basis_schmidt_evertse_ferretti_toolkit_3 φ b ∧ c ≠ 0 ∧
  ∀ᶠ T in cofinite, vandermonde_moment_matrix φ b T = c * D.eval T

def quadratic_extension_data (φ f : A) (u : integral_data k d) : Prop :=
  leading_term_at_k k φ.1 ∧ leading_term_at_k (k + 1) f.1 ∧ denominator_2 u.1 φ f = 0 ∧ discriminant_divisibility_discriminant_fiber_algebra k φ (pad_with_N u.2)

def shift {R : Type} [CommRing R] {g : ℕ} (C : step_function_structure_matrix_step_filtration_foundations R g) (k : ℕ) (a : Fin k → R) : R⸨X⸩ := C.f k + ∑ j, a j • C.f j

end

def conjecture_bundle_reduced_basis_valuation : Prop := ∀ (g : ℕ) (R : Type) [CommRing R] (C : step_function_structure_matrix_step_filtration_foundations R g), C.good_hypotheses →
  (∀ y, y ∈ C.ring ↔ y ∈ Submodule.span R (range C.f)) ∧
  (∀ y ∈ C.ring, ∀ m : ℕ, (∀ n < -(m : ℤ), y.coeff n = 0) → y = ∑ j ∈ Finset.range (m + 1), y.coeff (-(j : ℤ)) • C.f j) ∧
  (∀ (j : ℕ) (n : ℤ), n < -(j : ℤ) → n ≤ -(2 * g : ℕ) → (C.f j).coeff n = 0) ∧
  (∀ k ≥ 2 * g, ∀ y, (y ∈ C.ring ∧ leading_term_at_k k y) ↔ ∃ a, y = shift C k a) ∧
  ∀ (R' : Type) [CommRing R'] (ρ : R →+* R'), (C.map ρ).good_hypotheses ∧ ∀ y ∈ C.ring, y.map ρ ∈ (C.map ρ).ring

def subalgebra_genus_properties : Prop := (∀ (g : ℕ) (C : step_function_structure_matrix_step_filtration_foundations ℂ g), C.good_hypotheses → order_gap_property C.ring g) ∧ ∀ (A : Subalgebra ℂ ℂ⸨X⸩) (γ : ℕ),
  order_gap_property A γ → (∀ j ≥ 2 * γ, ∃ y ∈ A, leading_term_at_k j y) ∧
  (γ = 0 → ∃ T, leading_term_at_k 1 T ∧ A = Algebra.adjoin ℂ {T}) ∧
  (∀ A' ≤ A, ∀ δ : ℕ, Module.rank ℂ (A ⧸ Subalgebra.toSubmodule (A'.comap A.val)) = δ →
    order_gap_property A' (γ + δ) ∧ ∀ y ∈ A, ∃ y' ∈ A', ∀ n : ℤ, n ≤ -(2 * (γ + δ) : ℕ) → (y - y').coeff n = 0) ∧
  ∃ B γ', proper_flat_cover_structure A B ∧ A ≤ B ∧ order_gap_property B γ' ∧ IsIntegrallyClosed B ∧ (IsIntegrallyClosed A ↔ B = A)

def discriminant_and_separability : Prop := ∀ (A : Subalgebra ℂ ℂ⸨X⸩) (γ k : ℕ) (φ f : A), order_gap_property A γ → 0 < k → leading_term_at_k k φ.1 →
  leading_term_at_k (k + 1) f.1 → (∃ b : Fin k → A, dual_tangent_basis_schmidt_evertse_ferretti_toolkit_3 φ b) ∧ (∃! c : configuration_type_transcendence_size_parameter_2 k → ℂ, denominator_2 c φ f = 0) ∧
  (∀ T, (adjoin_element_of_sequence φ T).Finite) ∧ ∀ (d : ℕ) (u : integral_data k d), denominator_2 u.1 φ f = 0 → (∀ᶠ T in cofinite, (u.F T).Separable) ∧
    ∀ T, (u.F T).Monic ∧ (u.F T).natDegree = k ∧ ((u.F T).Separable → BijOn (fun x => x f) (adjoin_element_of_sequence φ T) ((u.F T).rootSet ℂ))

def monic_discriminant_and_inclusion : Prop := ∀ (A : Subalgebra ℂ ℂ⸨X⸩) (γ k : ℕ) (φ f : A), order_gap_property A γ → 0 < k → leading_term_at_k k φ.1 →
  leading_term_at_k (k + 1) f.1 → (∃! D : ℂ[X], D.Monic ∧ discriminant_divisibility_discriminant_fiber_algebra k φ D) ∧
  (∀ (b h : Fin k → A) (M : Matrix (Fin k) (Fin k) ℂ[X]) (T : ℂ), (∀ a, h a = ∑ a', aeval φ (M a a') * b a') →
    vandermonde_moment_matrix φ h T = M.det.eval T ^ 2 * vandermonde_moment_matrix φ b T) ∧
  (∀ D (b : Fin k → A), discriminant_divisibility_discriminant_fiber_algebra k φ D → dual_tangent_basis_schmidt_evertse_ferretti_toolkit_3 φ b → ∃ c ≠ (0 : ℂ), ∀ T, (adjoin_element_of_sequence φ T).ncard = k → vandermonde_moment_matrix φ b T = c * D.eval T) ∧
  ∀ (B : Subalgebra ℂ ℂ⸨X⸩) (γ' : ℕ) (i : A ≤ B) (D D' : ℂ[X]), order_gap_property B γ' → D.Monic → D'.Monic → discriminant_divisibility_discriminant_fiber_algebra k φ D →
    discriminant_divisibility_discriminant_fiber_algebra k (Subalgebra.inclusion i φ) D' → ∃ η : ℂ[X], η.Monic ∧ D = D' * η ^ 2 ∧ γ' + η.natDegree = γ ∧
      ∀ y ∈ B, aeval φ.1 η * y ∈ A

def padic_integrality : Prop := ∀ (g k : ℕ) (R : Type) [CommRing R] (C : step_function_structure_matrix_step_filtration_foundations R g) (φ : R⸨X⸩), C.good_hypotheses → 0 < k → φ ∈ C.ring →
  leading_term_at_k k φ → ∃ χ : R[X], χ.Monic ∧ (∀ y ∈ C.ring, ∃ q : Fin k → R[X],
    aeval φ χ * y = ∑ a, aeval φ (q a) * C.f (2 * g + a)) ∧ ∀ (ρ : R →+* ℂ) (φ' : (C.map ρ).ring)
      (b : Fin k → (C.map ρ).ring) (M : Matrix (Fin k) (Fin k) ℂ[X]), φ'.1 = φ.map ρ → dual_tangent_basis_schmidt_evertse_ferretti_toolkit_3 φ' b →
      (∀ a : Fin k, (C.map ρ).f (2 * g + a) = ∑ a', aeval φ'.1 (M a a') * (b a').1) →
        (χ.map ρ).natDegree = g ∧ ∃ c ≠ (0 : ℂ), M.det = Polynomial.C c * χ.map ρ

def weight_below_after_subtracting_monomial : Prop := ∀ k m : ℕ, 0 < k → ∃ c ≠ (0 : ℤ), ∀ (A : Subalgebra ℂ ℂ⸨X⸩) (γ : ℕ) (φ f : A) (h : Fin k → A),
  order_gap_property A γ → leading_term_at_k k φ.1 → leading_term_at_k (k + 1) f.1 → (∀ a : Fin k, leading_term_at_k (m + a) (h a).1) → ∃ D : ℂ[X], D.Monic ∧
    D.natDegree + 1 = 2 * m + k ∧ ∀ T, (adjoin_element_of_sequence φ T).ncard = k → vandermonde_moment_matrix φ h T = c * D.eval T

def discriminant_universal_over_ring : Prop := ∀ g k d : ℕ, 0 < k → d + 1 = 2 * g + k → ∃ c ≠ (0 : ℤ), ∀ (R : Type) [CommRing R] (C : step_function_structure_matrix_step_filtration_foundations R g)
  (φ f : R⸨X⸩), C.good_hypotheses → φ ∈ C.ring → f ∈ C.ring → leading_term_at_k k φ → leading_term_at_k (k + 1) f → ∃ (e : configuration_type_transcendence_size_parameter_2 k → R) (D : R[X]),
    ∀ (ρ : R →+* ℂ) (φ' f' : (C.map ρ).ring), φ'.1 = φ.map ρ → f'.1 = f.map ρ → ∃ u : integral_data k d, quadratic_extension_data φ' f' u ∧
      u.1 = ρ ∘ e ∧ D.map ρ = Polynomial.C (c : ℂ) * pad_with_N u.2

def resultant_factorization_over_complex : Prop := ∀ g k d : ℕ, 0 < k → ∃ c ≠ (0 : ℂ), ∀ (R : Type) [CommRing R] (C : step_function_structure_matrix_step_filtration_foundations R g) (φ f : R⸨X⸩)
  (h : Fin k → R⸨X⸩), C.good_hypotheses → φ ∈ C.ring → f ∈ C.ring → leading_term_at_k k φ → leading_term_at_k (k + 1) f → (∀ a, h a ∈ C.ring) →
  ∃ (I E : R[X]) (P : Fin k → Fin k → R[X]), ∀ (ρ : R →+* ℂ) (φ' f' : (C.map ρ).ring) (h' : Fin k → (C.map ρ).ring)
    (u : integral_data k d), φ'.1 = φ.map ρ → f'.1 = f.map ρ → (∀ a, (h' a).1 = (h a).map ρ) → quadratic_extension_data φ' f' u → ∀ T,
      (u.F T).Separable → vandermonde_moment_matrix φ' h' T = (pad_with_N u.2).eval T * (c * I.eval₂ ρ T) ^ 2 ∧ E.eval₂ ρ T ≠ 0 ∧
        ∀ x ∈ adjoin_element_of_sequence φ' T, ∀ a, E.eval₂ ρ T * x (h' a) = ∑ i, (P a i).eval₂ ρ T * x f' ^ (i : ℕ)

def derivation_interpolation_data : Prop := ∀ (g : ℕ) (P : Type) [Nonempty P] (S : Subalgebra ℂ (P → ℂ)) (G : Finset ℕ) (C : P → step_function_structure_matrix_step_filtration_foundations ℂ g),
  (∀ p, (C p).good_hypotheses ∧ (C p).cardinality_delta_norm_bounds = G) → (∀ j w, (fun p => (C p).c j w) ∈ S) → ∃ C₀ : step_function_structure_matrix_step_filtration_foundations S g, C₀.good_hypotheses ∧
    ∀ p, C₀.map ((Pi.evalRingHom (fun _ => ℂ) p).comp S.val.toRingHom) = C p

def uniform_discriminant_family : Prop := ∀ (g k d : ℕ) (P : Type) (S : Subalgebra ℂ (P → ℂ)) (G : Finset ℕ) (C : P → step_function_structure_matrix_step_filtration_foundations ℂ g)
  (a : P → Fin k → ℂ) (a' : P → Fin (k + 1) → ℂ), 0 < k → 2 * g ≤ k → d + 1 = 2 * g + k →
  (∀ p, (C p).good_hypotheses ∧ (C p).cardinality_delta_norm_bounds = G) → (∀ j w, (fun p => (C p).c j w) ∈ S) → (∀ j, (fun p => a p j) ∈ S) →
  (∀ j, (fun p => a' p j) ∈ S) → ∃ u : P → integral_data k d, (∀ i, (fun p => (u p).1 i) ∈ S) ∧ (∀ i, (fun p => (u p).2 i) ∈ S) ∧
    (fun p => (pad_with_N (u p).2).discr) ∈ S ∧ ∀ p (φ f : (C p).ring), φ.1 = shift (C p) k (a p) →
      f.1 = shift (C p) (k + 1) (a' p) → ∀ v, quadratic_extension_data φ f v ↔ v = u p

def laurent_series_twist : Prop := ∀ (k d : ℕ) (κ : ℂ) (u : integral_data k d), κ ≠ 0 → 0 < k →
  ((pad_with_N (u.loc_scale κ).2).Separable ↔ (pad_with_N u.2).Separable) ∧ ((u.loc_scale κ).sub_equiv_mapped_inductive ↔ u.sub_equiv_mapped_inductive) ∧
  ∀ (A A' : Subalgebra ℂ ℂ⸨X⸩) (Φ : A ≃ₐ[ℂ] A') (φ f : A) (φ' f' : A'), leading_term_at_k k φ.1 → leading_term_at_k (k + 1) f.1 →
    Φ φ = κ ^ k • φ' → Φ f = κ ^ (k + 1) • f' → quadratic_extension_data φ' f' u → quadratic_extension_data φ f (u.loc_scale κ)

def convex_hull_of_map {k d : ℕ} (u : integral_data k d) (Δ : MvPolynomial (Fin 1) ℂ) : structure_with_polynomial_data (ℂ × ℂ) 1 := ⟨u.def_X univ, fun z _ => z.1, Δ⟩

def analytic_characterization_of_fibers : Prop := ∀ (B : Subalgebra ℂ ℂ⸨X⸩) (γ k d : ℕ) (φ f : B) (u : integral_data k d), order_gap_property B γ → 0 < k →
  leading_term_at_k k φ.1 → leading_term_at_k (k + 1) f.1 → denominator_2 u.1 φ f = 0 → IsIntegrallyClosed B →
  ∃ (Δ : MvPolynomial (Fin 1) ℂ) (x : ℂ × ℂ → B →ₐ[ℂ] ℂ), (convex_hull_of_map u Δ).valid_branch_chart ∧ (convex_hull_of_map u Δ).degree_2 = k ∧
    (∀ z ∈ u.def_X univ, x z φ = z.1 ∧ x z f = z.2) ∧ (∀ y, (∀ z ∈ u.def_X univ, x z y = 0) → y = 0) ∧
    ∀ h : ℂ × ℂ → ℂ, (∃ y, ∀ z ∈ u.def_X univ, h z = x z y) ↔
      (convex_hull_of_map u Δ).polynomial_growth_holomorphic h ∧ ∀ β : ℂ, ∃ r > 0, ∃ M, ∀ z ∈ u.def_X (ball β r), ‖h z‖ ≤ M

def special_element_transfer : Prop := ∀ (B : Subalgebra ℂ ℂ⸨X⸩) (γ k d : ℕ) (φ f : B) (u : integral_data k d) (D : ℂ[X]) (β : ℂ), order_gap_property B γ →
  0 < k → leading_term_at_k k φ.1 → leading_term_at_k (k + 1) f.1 → denominator_2 u.1 φ f = 0 → IsIntegrallyClosed B → discriminant_divisibility_discriminant_fiber_algebra k φ D →
  u.local_component_count β (adjoin_element_of_sequence φ β).ncard ∧ D.rootMultiplicity β + (adjoin_element_of_sequence φ β).ncard = k ∧ ∀ x ∈ adjoin_element_of_sequence φ β, ∀ x' ∈ adjoin_element_of_sequence φ β, x ≠ x' →
    ∀ (h : Fin k → B), ∀ ε > (0 : ℝ), ∀ᶠ r in 𝓝[>] (0 : ℝ), ∃ w w' : B →ₐ[ℂ] ℂ, w' φ = w φ ∧
      (w φ, w f) ∈ u.def_X (ball β r \ {β}) ∧ (w' φ, w' f) ∈ u.def_X (ball β r \ {β}) ∧
      (w' φ, w' f) ∉ connectedComponentIn (u.def_X (ball β r \ {β})) (w φ, w f) ∧
      ∀ a, ‖w (h a) - x (h a)‖ < ε ∧ ‖w' (h a) - x' (h a)‖ < ε

def integrally_closed_characterization : Prop := ∀ (A : Subalgebra ℂ ℂ⸨X⸩) (γ k d : ℕ) (φ f : A) (u : integral_data k d), order_gap_property A γ → 0 < k →
  quadratic_extension_data φ f u → (u.sub_equiv_mapped_inductive ↔ IsIntegrallyClosed A) ∧ ((pad_with_N u.2).Separable → u.good_function_structure_probabilistic_independence_bounds) ∧
    (IsIntegrallyClosed A → (∀ β, k ≤ (adjoin_element_of_sequence φ β).ncard + 1) → u.good_function_structure_probabilistic_independence_bounds)

def basis_element_not_in_span : Prop := ∀ (ι V : Type) [AddCommGroup V] [Module ℂ V] (e : Module.Basis ι ℂ V) (K₀ : Subfield ℂ)
  (K₁ : IntermediateField K₀ ℂ) (W : Set V) (s : Finset ι) (i₀ : ι) (a : s → ℂ) (c : ℕ), AlgebraicIndependent K₀ a →
  (∀ w ∈ W, ∀ i, e.repr w i ∈ K₁) → Algebra.trdeg K₀ K₁ < c → c ≤ Module.rank ℂ (V ⧸ Submodule.span ℂ W) →
  Submodule.span ℂ W ⊔ Submodule.span ℂ (e '' s) = ⊤ → e i₀ + ∑ i : s, a i • e i ∉ Submodule.span ℂ W

def sphere_quadruple_bounds : Prop := ∀ (A : Subalgebra ℂ ℂ⸨X⸩) (k : ℕ) (φ : A) (b : Fin k → A) (β : ℂ), dual_tangent_basis_schmidt_evertse_ferretti_toolkit_3 φ b →
  IsIntegrallyClosed A → (∀ x x' : A →ₐ[ℂ] ℂ, Module.rank ℂ (A ⧸ RingHom.ker x ^ 3) = 3 ∧
    Module.rank ℂ (A ⧸ RingHom.ker x ^ 2 * RingHom.ker x' ^ 2) = 4) ∧ ((adjoin_element_of_sequence φ β).ncard + 1 < k → ∃ x x' : A →ₐ[ℂ] ℂ,
      φ - algebraMap ℂ A β ∈ RingHom.ker x ^ 3 ∨ φ - algebraMap ℂ A β ∈ RingHom.ker x ^ 2 * RingHom.ker x' ^ 2)

def existence_large_cardinality_element : Prop := ∀ (g k : ℕ) (C : step_function_structure_matrix_step_filtration_foundations ℂ g), C.good_hypotheses → IsIntegrallyClosed C.ring → 2 * g + 6 ≤ k →
  ∃ φ : C.ring, leading_term_at_k k φ.1 ∧ ∀ β, k ≤ (adjoin_element_of_sequence φ β).ncard + 1

def high_power_of_linear_factor_in_subalgebra : Prop := ∀ (g : ℕ) (A : Subalgebra ℂ ℂ[X]), Module.rank ℂ (ℂ[X] ⧸ Subalgebra.toSubmodule A) = g →
  {t : ℂ | ∀ y : ℂ[X], (∀ z, y * z ∈ A) → y.eval t = 0}.Subsingleton → ∃ t : ℂ, ∀ j ≥ 2 * g, (X - C t) ^ j ∈ A

def vanishing_hom_set (A B : Subalgebra ℂ ℂ⸨X⸩) : Set (A →ₐ[ℂ] ℂ) := {x | ∀ y : A, (∀ z ∈ B, y.1 * z ∈ A) → x y = 0}

def conjecture_main_properties : Prop := ∀ (g k : ℕ) (C : step_function_structure_matrix_step_filtration_foundations ℂ g) (B : Subalgebra ℂ ℂ⸨X⸩), C.good_hypotheses → proper_flat_cover_structure C.ring B →
  2 * g + 2 ≤ k → ∃ Q ≠ (0 : MvPolynomial (Fin k) ℂ), ∀ (a : Fin k → ℂ) (φ : C.ring), MvPolynomial.eval a Q ≠ 0 →
    φ.1 = shift C k a → InjOn (fun x => x φ) (vanishing_hom_set C.ring B)

def second_order_expansion {g k d : ℕ} (C : ℂ → step_function_structure_matrix_step_filtration_foundations ℂ g) (a : Fin k → ℂ) (u : ℂ → integral_data k d) : Prop := ∃ r > (0 : ℝ),
  (∀ j w, DifferentiableOn ℂ (fun s => (C s).c j w) (ball 0 r)) ∧ ∀ s ∈ ball (0 : ℂ) r, (C s).cardinality_delta_norm_bounds = (C 0).cardinality_delta_norm_bounds ∧
    (C s).good_hypotheses ∧ ∀ φ f : (C s).ring, φ.1 = shift (C s) k a → f.1 = (C s).f (k + 1) → quadratic_extension_data φ f (u s)

def regularity_lift_condition : Prop := ∀ (g k d : ℕ) (C : ℂ → step_function_structure_matrix_step_filtration_foundations ℂ g) (a : Fin k → ℂ) (u : ℂ → integral_data k d) (β : ℂ) (φ f : (C 0).ring),
  0 < k → 2 * g ≤ k → second_order_expansion C a u → φ.1 = shift (C 0) k a → f.1 = (C 0).f (k + 1) →
  ∃ (b : ℂ × ℂ × ℂ → Fin k → ℂ) (h : Fin k → (C 0).ring), integral_data.base_change_fiber_data u β b ∧
    ∀ w : (C 0).ring →ₐ[ℂ] ℂ, ((u 0).F (w φ)).Separable → ∀ i, b (0, w φ, w f) i = w (h i)

def normal_form_local : Prop := ∀ (g k d : ℕ) (C : ℂ → step_function_structure_matrix_step_filtration_foundations ℂ g) (a : Fin k → ℂ) (u : ℂ → integral_data k d) (B : Subalgebra ℂ ℂ⸨X⸩), 0 < k →
  2 * g ≤ k → d + 1 = 2 * g + k → second_order_expansion C a u → proper_flat_cover_structure (C 0).ring B →
  (∀ φ : (C 0).ring, φ.1 = shift (C 0) k a → InjOn (fun x => x φ) (vanishing_hom_set (C 0).ring B)) → integral_data.separation_condition_fiber_polynomial_separation u → (C 0).axiomatic_witness_structure

def duality_integral_closure_equivalence : Prop := ∀ (g k d N : ℕ) (e : ℤ) (C C' : ℂ → step_function_structure_matrix_step_filtration_foundations ℂ g) (a : Fin k → ℂ) (y : ℂ → integral_data k d),
  2 * g + 2 ≤ k → d + 1 = 2 * g + k → full_reduction_structure_axioms C N e C' → ¬ (C' 0).axiomatic_witness_structure → (∀ s, (C s).good_hypotheses ∧ (y s).good_function_structure_probabilistic_independence_bounds ∧
    ∀ φ f : (C s).ring, φ.1 = shift (C s) k a → f.1 = (C s).f (k + 1) → quadratic_extension_data φ f (y s)) →
  ∃ u, integral_data.full_reduction_structure_axioms y N (-e) u ∧ ¬ integral_data.separation_condition_fiber_polynomial_separation u ∧ ((u 0).sub_equiv_mapped_inductive ↔ IsIntegrallyClosed (C' 0).ring)

def arithmetic_transfer_property : Prop := ∀ (g k d : ℕ) (R : Type) [CommRing R] [IsDomain R] [CharZero R] [Countable R] (C : step_function_structure_matrix_step_filtration_foundations R g),
  C.good_hypotheses → C.smooth_homogeneous → 2 * g + 6 ≤ k → d + 1 = 2 * g + k → ∃ (a : Fin k → ℤ) (h : R), h ≠ 0 ∧ ∀ (ρ : R →+* ℂ)
    (φ f : (C.map ρ).ring) (u : integral_data k d), ρ h ≠ 0 → φ.1 = shift (C.map ρ) k (fun j => a j) → quadratic_extension_data φ f u → u.good_function_structure_probabilistic_independence_bounds

structure core_hypotheses_bundle : Prop where
  basis_existence : bounded_depth_valuation_condition.basis_existence_and_independence
  det_limit_noetherian : bounded_depth_valuation_condition.determinant_limit_existence_noetherian_fiberwise_analysis_2

def implication_to_discriminant_fiber_algebra_2 : Prop := conjecture_bundle_reduced_basis_valuation → subalgebra_genus_properties

def implication_chain_to_discriminant_fiber_algebra : Prop := subalgebra_genus_properties → discriminant_and_separability → monic_discriminant_and_inclusion

def prop_a1_implication_chain : Prop := conjecture_bundle_reduced_basis_valuation → padic_integrality

def prop_a_implies_prop_d : Prop := discriminant_and_separability → monic_discriminant_and_inclusion → weight_below_after_subtracting_monomial

def conclusion_a_genus_discriminant_chain : Prop := conjecture_bundle_reduced_basis_valuation → subalgebra_genus_properties → discriminant_and_separability → monic_discriminant_and_inclusion → padic_integrality → weight_below_after_subtracting_monomial → discriminant_universal_over_ring

def conclusion_b_genus_resultant_chain : Prop := conjecture_bundle_reduced_basis_valuation → subalgebra_genus_properties → discriminant_and_separability → monic_discriminant_and_inclusion → padic_integrality → weight_below_after_subtracting_monomial → resultant_factorization_over_complex

def family_prop : Prop := conjecture_bundle_reduced_basis_valuation → derivation_interpolation_data

def conclusion_c_uniform_discriminant_chain : Prop := conjecture_bundle_reduced_basis_valuation → subalgebra_genus_properties → discriminant_and_separability → monic_discriminant_and_inclusion → discriminant_universal_over_ring → derivation_interpolation_data → uniform_discriminant_family

def conclusion_d : Prop := entropy_admissibility → discriminant_and_separability → analytic_characterization_of_fibers

def lattice_reduction_implication_chain_a : Prop := entropy_admissibility → core_hypotheses_bundle → fiber_count_bound_height_bound_conjectures_3 → discriminant_and_separability → monic_discriminant_and_inclusion → analytic_characterization_of_fibers → special_element_transfer

def conclusion_f : Prop := subalgebra_genus_properties → monic_discriminant_and_inclusion → special_element_transfer → integrally_closed_characterization

def conclusion_g : Prop := conjecture_bundle_reduced_basis_valuation → subalgebra_genus_properties → discriminant_and_separability → basis_element_not_in_span → sphere_quadruple_bounds → existence_large_cardinality_element

def conclusion_h : Prop := conjecture_bundle_reduced_basis_valuation → subalgebra_genus_properties → discriminant_and_separability → monic_discriminant_and_inclusion → conjecture_main_properties

def prop_alias_c : Prop := conjecture_bundle_reduced_basis_valuation → subalgebra_genus_properties → discriminant_and_separability → monic_discriminant_and_inclusion → resultant_factorization_over_complex → derivation_interpolation_data → regularity_lift_condition

def conclusion_i : Prop := conjecture_bundle_reduced_basis_valuation → subalgebra_genus_properties → monic_discriminant_and_inclusion → special_element_transfer → high_power_of_linear_factor_in_subalgebra → regularity_lift_condition → normal_form_local

def aux_prop_duality_transfer : Prop := conjecture_bundle_reduced_basis_valuation → subalgebra_genus_properties → uniform_discriminant_family → laurent_series_twist → integrally_closed_characterization → conjecture_main_properties → normal_form_local → duality_integral_closure_equivalence

def aux_prop : Prop := conjecture_bundle_reduced_basis_valuation → subalgebra_genus_properties → monic_discriminant_and_inclusion → discriminant_universal_over_ring → uniform_discriminant_family → integrally_closed_characterization →
    existence_large_cardinality_element → arithmetic_transfer_property

def aux_prop_2 : Prop := conjecture_bundle_reduced_basis_valuation → subalgebra_genus_properties → uniform_discriminant_family → duality_integral_closure_equivalence → arithmetic_transfer_property → main_good_behavior_statement →
    main_conjecture

structure valuation_subring_axioms : Prop where
  lattice_reduction_axioms : conjecture_bundle_reduced_basis_valuation
  disc_and_sep : discriminant_and_separability
  graded_unit_scaling_alg_hom : laurent_series_twist
  avoid : basis_element_not_in_span
  degenerate : sphere_quadruple_bounds
  high_power_in_subalgebra : high_power_of_linear_factor_in_subalgebra
  subalgebra_genus_properties_2 : implication_to_discriminant_fiber_algebra_2
  monic_discriminant : implication_chain_to_discriminant_fiber_algebra
  lattice : prop_a1_implication_chain
  leading : prop_a_implies_prop_d
  disc_universal_over_ring : conclusion_a_genus_discriminant_chain
  resultant_chain_conclusion : conclusion_b_genus_resultant_chain
  family : family_prop
  uniform_discriminant : conclusion_c_uniform_discriminant_chain
  section_space_on_open : conclusion_d
  conn_near_roots : lattice_reduction_implication_chain_a
  conclusion_f_2 : conclusion_f
  conclusion_g_2 : conclusion_g
  separating_polynomial_def : conclusion_h
  frames : prop_alias_c
  derivation_existence_weierstrass : conclusion_i
  discriminant_fiber_aux : aux_prop_duality_transfer
  aux_prop_3 : aux_prop
  bogomolov_main_from_period : aux_prop_2

theorem valuation_subring_axioms.top (s : valuation_subring_axioms) (l : entropy_admissibility) (e : core_hypotheses_bundle) (b : fiber_count_bound_height_bound_conjectures_3) (t : main_good_behavior_statement) :
    main_conjecture := by
  have subalgebra_genus_properties_2 := s.subalgebra_genus_properties_2 s.lattice_reduction_axioms
  have monic_discriminant := s.monic_discriminant subalgebra_genus_properties_2 s.disc_and_sep
  have lattice := s.lattice s.lattice_reduction_axioms
  have leading := s.leading s.disc_and_sep monic_discriminant
  have disc_universal_over_ring := s.disc_universal_over_ring s.lattice_reduction_axioms subalgebra_genus_properties_2 s.disc_and_sep monic_discriminant lattice leading
  have resultant_chain_conclusion := s.resultant_chain_conclusion s.lattice_reduction_axioms subalgebra_genus_properties_2 s.disc_and_sep monic_discriminant lattice leading
  have family := s.family s.lattice_reduction_axioms
  have uniform_discriminant := s.uniform_discriminant s.lattice_reduction_axioms subalgebra_genus_properties_2 s.disc_and_sep monic_discriminant disc_universal_over_ring family
  have section_space_on_open := s.section_space_on_open l s.disc_and_sep
  have conn_near_roots := s.conn_near_roots l e b s.disc_and_sep monic_discriminant section_space_on_open
  have conclusion_f_2 := s.conclusion_f_2 subalgebra_genus_properties_2 monic_discriminant conn_near_roots
  have conclusion_g_2 := s.conclusion_g_2 s.lattice_reduction_axioms subalgebra_genus_properties_2 s.disc_and_sep s.avoid s.degenerate
  have separating_polynomial_def := s.separating_polynomial_def s.lattice_reduction_axioms subalgebra_genus_properties_2 s.disc_and_sep monic_discriminant
  have frames := s.frames s.lattice_reduction_axioms subalgebra_genus_properties_2 s.disc_and_sep monic_discriminant resultant_chain_conclusion family
  have derivation_existence_weierstrass := s.derivation_existence_weierstrass s.lattice_reduction_axioms subalgebra_genus_properties_2 monic_discriminant conn_near_roots s.high_power_in_subalgebra frames
  have discriminant_fiber_aux := s.discriminant_fiber_aux s.lattice_reduction_axioms subalgebra_genus_properties_2 uniform_discriminant s.graded_unit_scaling_alg_hom conclusion_f_2 separating_polynomial_def derivation_existence_weierstrass
  have aux_prop_3 := s.aux_prop_3 s.lattice_reduction_axioms subalgebra_genus_properties_2 monic_discriminant disc_universal_over_ring uniform_discriminant conclusion_f_2 conclusion_g_2
  have bogomolov_main_from_period := s.bogomolov_main_from_period s.lattice_reduction_axioms subalgebra_genus_properties_2 uniform_discriminant discriminant_fiber_aux aux_prop_3 t
  exact bogomolov_main_from_period

end bounded_height_framework.height_bound_conjectures_2.discriminant_fiber_algebra
