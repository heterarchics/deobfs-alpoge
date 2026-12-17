import Proofs.chart_cover_morphism
import Proofs.affine_morphism_lift
import Proofs.schmidt_evertse_height_bound

open multivariate_polynomial_homogeneous.galois_scheme_definitions multivariate_polynomial_homogeneous.gaussian_sum_identities
namespace matrix_quadratic_forms

open NumberField CategoryTheory AlgebraicGeometry MvPolynomial Matrix TensorProduct

def has_proper_smooth_model_matrix_quadratic_forms_3 {K : intermediate_field_Q_galois_scheme_definitions} [NumberField K] (A : proper_integral_group_obj K) (w : height_one_spectrum_of_ring_of_integers K) :
    Prop :=
  ∃ G : Grp (Over (Spec (.of (stalk_image_subring w)))), IsProper G.X.hom ∧ Smooth G.X.hom ∧
    Nonempty (Grp.mk A.X ≅ (Over.pullback (spec_map_of_ring_hom_galois_scheme_definitions (stalk_image_subring w).subtype)).mapGrp.obj G)

def implies_proper_smooth (S : ℕ → Prop) : Prop :=
  ∀ (K : intermediate_field_Q_galois_scheme_definitions) [NumberField K] (A : proper_integral_group_obj K) (w : height_one_spectrum_of_ring_of_integers K) (E : prime_above_structure w),
  S E.p → torsion_fixed_by_automorphism A w → has_proper_smooth_model_matrix_quadratic_forms_3 A w

def is_denominator {F ι : Type} [Field F] (R : Subring F) (x : ι → F) (ν : F) : Prop :=
  ν ≠ 0 ∧ (∀ i, x i / ν ∈ R) ∧ ∃ j, x j ≠ 0 ∧ ν / x j ∈ R

structure local_ring_condition {K : intermediate_field_Q_galois_scheme_definitions} {A : proper_integral_group_obj K} {ι F : Type} [Field F]
    (c : chart_data_matrix_quadratic_forms A.X ι) (O : Subring K) (π : O)
    (i : K →+* F) (R : Subring F) : Prop where
  sub : ∀ (P Q : points_over_algebra A i) x y, c.lifts_to_affine P.to_left_component x →
    c.lifts_to_affine Q.to_left_component y → is_denominator R x 1 →
    is_denominator R y 1 → ∃ z, c.lifts_to_affine (P - Q).to_left_component z ∧ is_denominator R z 1
  reduced : ∀ (Φ Ψ : MvPolynomial ι O) n m, Φ.IsHomogeneous n → Ψ.IsHomogeneous (n * m) →
    (∀ (P : admissible_prime_spectrum A) y, c.lifts_to_affine P.to_left_component y →
      aeval y (map O.subtype (Φ ^ m - C π * Ψ)) = 0) →
    ∀ (P : points_over_algebra A i) x, c.lifts_to_affine P.to_left_component x → is_denominator R x 1 →
      eval₂ (i.comp O.subtype) x Φ / i π ∈ R

def uniform_local_condition {K : intermediate_field_Q_galois_scheme_definitions} {A : proper_integral_group_obj K} {ι : Type} (c : chart_data_matrix_quadratic_forms A.X ι)
    (O : Subring K) (π : O) : Prop :=
  ∀ (F : Type) [Field F] [Algebra K F] [Countable F] [IsDomain (F ⊗[K] algebraic_closure_Q_galois_scheme_definitions)] (R : Subring F)
    [IsLocalRing R],
    R.comap (algebraMap K F) = O → local_ring_condition c O π (algebraMap K F) R

def irreducible_implies_proper_smooth : Prop :=
  ∀ (K : intermediate_field_Q_galois_scheme_definitions) [NumberField K] (A : proper_integral_group_obj K) (w : height_one_spectrum_of_ring_of_integers K) (ι : Type)
  [Fintype ι]
  (c : chart_data_matrix_quadratic_forms A.X ι) π, Irreducible π → uniform_local_condition c (stalk_image_subring w).toSubring π → has_proper_smooth_model_matrix_quadratic_forms_3 A w

def complex_reduction_implies_uniform : Prop :=
  ∀ (K : intermediate_field_Q_galois_scheme_definitions) [NumberField K] (A : proper_integral_group_obj K) (w : height_one_spectrum_of_ring_of_integers K) (E : prime_above_structure w)
  (e : algebraic_closure_Q_galois_scheme_definitions →+* ℂ)
  (ι : Type) (c : chart_data_matrix_quadratic_forms A.X ι) π, (∀ (R : Subring ℂ) [IsLocalRing R],
    R.comap e = (padic_valuation_subring E.e).toSubring →
    local_ring_condition c (stalk_image_subring w).toSubring π (e.comp (algebraMap K algebraic_closure_Q_galois_scheme_definitions)) R) →
      uniform_local_condition c (stalk_image_subring w).toSubring π

def isogeny_transfer : Prop :=
  ∀ (K : intermediate_field_Q_galois_scheme_definitions) [NumberField K] (A B : proper_integral_group_obj K) (w : height_one_spectrum_of_ring_of_integers K), isomorphic_modules_with_compatible_map A B →
  has_proper_smooth_model_matrix_quadratic_forms_3 B w → has_proper_smooth_model_matrix_quadratic_forms_3 A w

section
variable {g h k : ℕ} {Γ : Subgroup (RingAut ℂ)}

def is_intertwining_map (Ω : Matrix (Fin g) (Fin g) ℂ) (W : Matrix (Fin h) (Fin h) ℂ)
    (T : phase_space_pair (Fin g) →ₗ[ℝ] phase_space_pair (Fin h)) :
    Prop := (∃ M : Matrix _ _ ℂ, ∀ a, shifted_momentum W (T a) = M *ᵥ shifted_momentum Ω a) ∧ ∀ a, ∃ b,
      T (cast_rat_to_real_pair a) = cast_rat_to_real_pair b

structure abelian_scheme_data.polarization_data_matrix_quadratic_forms (X : abelian_scheme_data g k Γ) (W : Matrix (Fin h) (Fin h) ℂ)
    (N Q' : phase_space_pair (Fin g) →ₗ[ℝ] phase_space_pair (Fin h)) (Q : phase_space_pair (Fin h) →ₗ[ℝ] phase_space_pair
      (Fin g)) (q n : ℕ) : Prop where
  symmetric_implies : valid_kahler_potential W
  bounded_degree_polynomial_representation_height_integrality_etale_results : is_intertwining_map X.Ω W N ∧ is_intertwining_map X.Ω W Q' ∧ is_intertwining_map W X.Ω Q
  retract : ∀ a, Q (N a) = a
  valuation_submodule_valuation_counting_bounds_2 : ∀ l ∈ X.lattice, ∃ m, N (cast_rat_to_real_pair l) = cast_integer_to_real_pair m
  surjective_cover : ∀ m, ∃ l ∈ X.lattice, Q (cast_integer_to_real_pair m) = cast_rat_to_real_pair l
  ne_zero : q ≠ 0
  pullback : ∀ a b, symplectic_form_gaussian_sum_identities (N a) (N b) = q * symplectic_form_gaussian_sum_identities a b
  adjoint : ∀ a b, symplectic_form_gaussian_sum_identities (Q' a) b = q * symplectic_form_gaussian_sum_identities a (Q b)
  square : ∀ a, Q (Q' a) = n • a

def integrality_condition_matrix_quadratic_forms_3 (r : ℕ) (W : Matrix (Fin h) (Fin h) ℂ) (κ : ℂ) (R : Subring ℂ) : Prop :=
  (r : ℂ)⁻¹ ∈ R ∧ (∀ t : ℚ, complex_exponential_factor t ∈ R) ∧ ∀ a : rational_pair_type (Fin h),
    is_denominator R (fun b : pair_of_fin_functions (Fin h) r =>
      κ * gauss_sum_shifted W (cast_rat_to_real_pair (a + scale_lattice_point_rat b))) 1

def abelian_scheme_data.minimal_at_v (X : abelian_scheme_data g k Γ) (r : ℕ) (R : Subring ℂ) (F : phase_space_pair (Fin g) →
    ℂ) : Prop :=
  ∀ (j : ℕ) a, r ^ j • a ∈ X.lattice → F (cast_rat_to_real_pair a) ∈ R

structure abelian_scheme_data.modular_form_basis (X : abelian_scheme_data g k Γ) (r d : ℕ) (R : Subring ℂ) {ι : Type}
    [Fintype ι]
    (ψ : ι → phase_space_pair (Fin g) → ℂ) : Prop where
  form : ∀ i, is_modular_form_condition X.Ω X.lattice d (ψ i)
  integral : ∀ i, X.minimal_at_v r R (ψ i)
  y_bound_implies_integral : ∀ F, is_modular_form_condition X.Ω X.lattice d F → ∃ c : ι → ℂ, F = ∑ i, c i • ψ i ∧
    (X.minimal_at_v r R F → ∀ i, c i ∈ R)

def abelian_scheme_data.derivation_integral_closure (X : abelian_scheme_data g k Γ) (r : ℕ) (e : algebraic_closure_Q_galois_scheme_definitions →+* ℂ) {p : ℕ} [Fact p.Prime]
    (ι : algebraic_closure_Q_galois_scheme_definitions →+* PadicAlgCl p) : Prop :=
      ∀ (σ : Γ) (s : RingAut algebraic_closure_Q_galois_scheme_definitions), (∀ z, σ.1 (e z) = e (s z)) → padic_power_compatibility ι 1 s →
      ∀ (j : ℕ) y, r ^ j • y = 0 → X.action σ y = y

def abelian_scheme_data.torsion_galois_fixed (X : abelian_scheme_data g k Γ) (e : algebraic_closure_Q_galois_scheme_definitions →+* ℂ) : Prop :=
  ∀ n : ℕ, n ≠ 0 → ∃ S : Finset algebraic_closure_Q_galois_scheme_definitions, ∀ σ : Γ,
  (∀ z ∈ S, σ.1 (e z) = e z) → ∀ y, n • y = 0 → X.action σ y = y

end

def integrality_main_property (r : ℕ) : Prop :=
  ∀ g h k Γ (X : abelian_scheme_data g k Γ) (W : Matrix (Fin h) (Fin h) ℂ) N Q' Q q n κ
  (R₀ R : Subring ℂ) [IsLocalRing R] (m : ℕ) (ψ : Fin m → phase_space_pair (Fin g) → ℂ),
    X.polarization_data_matrix_quadratic_forms W N Q' Q q n →
  integrality_condition_matrix_quadratic_forms_3 r W κ R₀ → R₀ ≤ R → X.modular_form_basis r ((16 * r ^ 2 * q) ^ 2) R₀ ψ → ∀ a μ,
    is_denominator R (ψ · a) μ →
    (∀ b ν, is_denominator R (ψ · b) ν → ∃ ξ, is_denominator R (ψ · (a - b)) ξ) ∧ ∀ d F,
      is_modular_form_condition X.Ω X.lattice (d * (16 * r ^ 2 * q) ^ 2) F → X.minimal_at_v r R₀ F → F a / μ ^ d ∈ R

def existence_polarization_integrality (r : ℕ) : Prop := ∀ (K : intermediate_field_Q_galois_scheme_definitions) [NumberField K] (e : algebraic_closure_Q_galois_scheme_definitions →+* ℂ) g k
  (X : abelian_scheme_data g k (fixing_subgroup_galois_scheme_definitions (e '' K))) (p : ℕ) [Fact p.Prime] (ι : algebraic_closure_Q_galois_scheme_definitions →+* PadicAlgCl p),
    ¬ p ∣ r →
  X.derivation_integral_closure r e ι → X.torsion_galois_fixed e →
  ∃ (W : Matrix (Fin (8 * g)) _ ℂ) (N Q' Q q n κ : _), X.polarization_data_matrix_quadratic_forms W N Q' Q q n ∧
    integrality_condition_matrix_quadratic_forms_3 r W κ ((padic_valuation_subring ι).toSubring.map e)

def p_adic_integrality_result : Prop :=
  ∀ (K : intermediate_field_Q_galois_scheme_definitions) [NumberField K] (e : algebraic_closure_Q_galois_scheme_definitions →+* ℂ) g k
  (X : abelian_scheme_data g k (fixing_subgroup_galois_scheme_definitions (e '' K)))
  (w : height_one_spectrum_of_ring_of_integers K) (E : prime_above_structure w) (r s : ℕ) (π : (stalk_image_subring w).toSubring), 2 ≤ r → s ≠ 0 →
    Even s → Irreducible π →
  X.derivation_integral_closure r e E.e → X.torsion_galois_fixed e →
  (∃ κ ≠ 0, ∀ a, κ * gauss_sum_shifted X.Ω (cast_rat_to_real_pair a) ∈ (padic_valuation_subring E.e).toSubring.map e) →
  (∃ (m : ℕ) (ψ : Fin m → phase_space_pair (Fin g) → ℂ),
    X.modular_form_basis r (s ^ 2) ((padic_valuation_subring E.e).toSubring.map e) ψ ∧
    ∀ σ i, equivariant_function_pair_matrix_quadratic_forms σ.1 (X.action σ) (ψ i) (ψ i)) ∧ ∀ d F, Even d →
      is_modular_form_condition X.Ω X.lattice d F →
      (∀ σ, equivariant_function_pair_matrix_quadratic_forms σ.1 (X.action σ) F F) → ∀ (j : ℕ) a, r ^ j • a ∈ X.lattice → ∀ z,
        F (cast_rat_to_real_pair a) = e z →
        ‖E.e z‖ < 1 → F (cast_rat_to_real_pair a) / e (π : K) ∈ (padic_valuation_subring E.e).toSubring.map e

def existence_intertwining_scalar (r : ℕ) : Prop := ∀ (K : intermediate_field_Q_galois_scheme_definitions) [NumberField K] (e : algebraic_closure_Q_galois_scheme_definitions →+* ℂ) g k
  (X : abelian_scheme_data g k (fixing_subgroup_galois_scheme_definitions (e '' K))) (p : ℕ) [Fact p.Prime] (ι : algebraic_closure_Q_galois_scheme_definitions →+* PadicAlgCl p),
    ¬ p ∣ r →
  X.derivation_integral_closure r e ι → X.torsion_galois_fixed e → ∃ κ, integrality_condition_matrix_quadratic_forms_3 r X.Ω κ ((padic_valuation_subring ι).toSubring.map e)

def modular_form_spanning_result : Prop :=
  ∀ (K : intermediate_field_Q_galois_scheme_definitions) [NumberField K] (A : proper_integral_group_obj K) (e : algebraic_closure_Q_galois_scheme_definitions →+* ℂ),
  ∃ (k : ℕ) (X : abelian_scheme_data (topological_krull_dim A) k (fixing_subgroup_galois_scheme_definitions (e '' K))), X.torsion_galois_fixed e ∧
    (∀ (w : height_one_spectrum_of_ring_of_integers K) (E : prime_above_structure w) (r : ℕ), r.Prime → r ≠ E.p → torsion_fixed_by_automorphism A w →
      X.derivation_integral_closure r e E.e) ∧
    ∀ (s m : ℕ) (ψ : Fin m → phase_space_pair (Fin (topological_krull_dim A)) → ℂ), s ≠ 0 → 16 ∣ s →
      (∀ i, is_modular_form_condition X.Ω X.lattice (s ^ 2) (ψ i)) →
      (∀ F, is_modular_form_condition X.Ω X.lattice (s ^ 2) F → F ∈ Submodule.span ℂ (Set.range ψ)) →
      (∀ σ i, equivariant_function_pair_matrix_quadratic_forms σ.1 (X.action σ) (ψ i) (ψ i)) →
      ∃ (B : proper_integral_group_obj K) (c : chart_data_matrix_quadratic_forms B.X (Fin m))
        (u : phase_space_pair (Fin (topological_krull_dim A)) →+ points_over_algebra B (e.comp (algebraMap K algebraic_closure_Q_galois_scheme_definitions))),
        isomorphic_modules_with_compatible_map A B ∧ Function.Surjective u ∧ ∀ a, c.lifts_to_affine (u a).to_left_component (ψ · a)

end matrix_quadratic_forms
