import Proofs.abelian_variety_realizability
import Proofs.affine_cover_height_bounds
import Proofs.modular_polarization_data
import Proofs.theta_series_modular_space

namespace matrix_quadratic_forms

open galois_stabilizer_spec NumberField CategoryTheory AlgebraicGeometry MvPolynomial ring_automorphism_lifting.K vanishing_ideal_cone_geometry Matrix TensorProduct

def has_proper_smooth_model_matrix_quadratic_forms_2 {K : intermediate_field_Q_galois_stabilizer_arithmetic} [NumberField K] (A : proper_integral_group_object_galois_stabilizer_arithmetic K) (w : rule_entry K) : Prop :=
  ∃ G : Grp (Over (Spec (.of (germ_image_set w)))), IsProper G.X.hom ∧ Smooth G.X.hom ∧
    Nonempty (Grp.mk A.X ≅ (Over.pullback (spec_map_of_ring_hom_galois_stabilizer_spec (germ_image_set w).subtype)).mapGrp.obj G)

def implies_proper_smooth_model (S : ℕ → Prop) : Prop := ∀ (K : intermediate_field_Q_galois_stabilizer_arithmetic) [NumberField K] (A : proper_integral_group_object_galois_stabilizer_arithmetic K) (w : rule_entry K) (E : padic_data w),
  S E.p → valuation_derivative_bound_linear_recurrence_and_polynomial_bounds A w → has_proper_smooth_model_matrix_quadratic_forms_2 A w

def is_denominator {F ι : Type} [Field F] (R : Subring F) (x : ι → F) (ν : F) : Prop :=
  ν ≠ 0 ∧ (∀ i, x i / ν ∈ R) ∧ ∃ j, x j ≠ 0 ∧ ν / x j ∈ R

structure local_ring_divisibility_condition {K : intermediate_field_Q_galois_stabilizer_arithmetic} {A : proper_integral_group_object_galois_stabilizer_arithmetic K} {ι F : Type} [Field F] (c : affine_cover_data_matrix_quadratic_forms A.X ι) (O : Subring K) (π : O)
    (i : K →+* F) (R : Subring F) : Prop where
  sub : ∀ (P Q : tree_truncation_data A i) x y, c.lifts_to P.additive_spec_hom_left_component x → c.lifts_to Q.additive_spec_hom_left_component y → is_denominator R x 1 →
    is_denominator R y 1 → ∃ z, c.lifts_to (P - Q).additive_spec_hom_left_component z ∧ is_denominator R z 1
  reduced : ∀ (Φ Ψ : MvPolynomial ι O) n m, Φ.IsHomogeneous n → Ψ.IsHomogeneous (n * m) →
    (∀ (P : main_structure_unitary_approximation_setup A) y, c.lifts_to P.additive_spec_hom_left_component y → aeval y (map O.subtype (Φ ^ m - C π * Ψ)) = 0) →
    ∀ (P : tree_truncation_data A i) x, c.lifts_to P.additive_spec_hom_left_component x → is_denominator R x 1 → eval₂ (i.comp O.subtype) x Φ / i π ∈ R

def curve_local_ring_property {K : intermediate_field_Q_galois_stabilizer_arithmetic} {A : proper_integral_group_object_galois_stabilizer_arithmetic K} {ι : Type} (c : affine_cover_data_matrix_quadratic_forms A.X ι) (O : Subring K) (π : O) : Prop :=
  ∀ (F : Type) [Field F] [Algebra K F] [Countable F] [IsDomain (F ⊗[K] algebraic_closure_Q_galois_stabilizer_arithmetic)] (R : Subring F) [IsLocalRing R],
    R.comap (algebraMap K F) = O → local_ring_divisibility_condition c O π (algebraMap K F) R

def main_conjecture_statement_matrix_quadratic_forms_2 : Prop := ∀ (K : intermediate_field_Q_galois_stabilizer_arithmetic) [NumberField K] (A : proper_integral_group_object_galois_stabilizer_arithmetic K) (w : rule_entry K) (ι : Type) [Fintype ι]
  (c : affine_cover_data_matrix_quadratic_forms A.X ι) π, Irreducible π → curve_local_ring_property c (germ_image_set w).toSubring π → has_proper_smooth_model_matrix_quadratic_forms_2 A w

def local_ring_reduction_to_complex : Prop := ∀ (K : intermediate_field_Q_galois_stabilizer_arithmetic) [NumberField K] (A : proper_integral_group_object_galois_stabilizer_arithmetic K) (w : rule_entry K) (E : padic_data w) (e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ)
  (ι : Type) (c : affine_cover_data_matrix_quadratic_forms A.X ι) π, (∀ (R : Subring ℂ) [IsLocalRing R], R.comap e = (padic_integral_closure E.e).toSubring →
    local_ring_divisibility_condition c (germ_image_set w).toSubring π (e.comp (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic)) R) → curve_local_ring_property c (germ_image_set w).toSubring π

def diophantine_transfer_property : Prop := ∀ (K : intermediate_field_Q_galois_stabilizer_arithmetic) [NumberField K] (A B : proper_integral_group_object_galois_stabilizer_arithmetic K) (w : rule_entry K), isomorphic_divisor_classes A B →
  has_proper_smooth_model_matrix_quadratic_forms_2 B w → has_proper_smooth_model_matrix_quadratic_forms_2 A w

section
variable {g h k : ℕ} {Γ : Subgroup (RingAut ℂ)}

def matrix_intertwining_condition_matrix_quadratic_forms (Ω : Matrix (Fin g) (Fin g) ℂ) (W : Matrix (Fin h) (Fin h) ℂ) (T : V (Fin g) →ₗ[ℝ] V (Fin h)) :
    Prop := (∃ M : Matrix _ _ ℂ, ∀ a, affine_transform W (T a) = M *ᵥ affine_transform Ω a) ∧ ∀ a, ∃ b, T (replace_form a) = replace_form b

structure shimura_data_matrix_quadratic_forms.isogeny_data_structure_matrix_quadratic_forms (X : shimura_data_matrix_quadratic_forms g k Γ) (W : Matrix (Fin h) (Fin h) ℂ)
    (N Q' : V (Fin g) →ₗ[ℝ] V (Fin h)) (Q : V (Fin h) →ₗ[ℝ] V (Fin g)) (q n : ℕ) : Prop where
  symm_implies : symmetric_positive_definite_imaginary W
  bounded_degree_polynomial_representation_height_integrality_etal : matrix_intertwining_condition_matrix_quadratic_forms X.Ω W N ∧ matrix_intertwining_condition_matrix_quadratic_forms X.Ω W Q' ∧ matrix_intertwining_condition_matrix_quadratic_forms W X.Ω Q
  retract : ∀ a, Q (N a) = a
  valuation_submodule_valuation_counting_bounds_2 : ∀ l ∈ X.lattice, ∃ m, N (replace_form l) = energy_vector m
  surjective_cover : ∀ m, ∃ l ∈ X.lattice, Q (energy_vector m) = replace_form l
  ne_zero : q ≠ 0
  pullback : ∀ a b, sym (N a) (N b) = q * sym a b
  adjoint : ∀ a b, sym (Q' a) b = q * sym a (Q b)
  square : ∀ a, Q (Q' a) = n • a

def ring_integrality_and_unit_existence (r : ℕ) (W : Matrix (Fin h) (Fin h) ℂ) (κ : ℂ) (R : Subring ℂ) : Prop :=
  (r : ℂ)⁻¹ ∈ R ∧ (∀ t : ℚ, ex t ∈ R) ∧ ∀ a : pair_of_rational_vectors (Fin h),
    is_denominator R (fun b : connected_decomposition_group_action (Fin h) r => κ * gaussian_lattice_product W (replace_form (a + scaled_rational_vector_pair b))) 1

def shimura_data_matrix_quadratic_forms.r_integral_function_condition (X : shimura_data_matrix_quadratic_forms g k Γ) (r : ℕ) (R : Subring ℂ) (F : V (Fin g) → ℂ) : Prop :=
  ∀ (j : ℕ) a, r ^ j • a ∈ X.lattice → F (replace_form a) ∈ R

structure shimura_data_matrix_quadratic_forms.integral_basis_structure_integral_closure_valuation_2 (X : shimura_data_matrix_quadratic_forms g k Γ) (r d : ℕ) (R : Subring ℂ) {ι : Type} [Fintype ι]
    (ψ : ι → V (Fin g) → ℂ) : Prop where
  form : ∀ i, is_periodic_function_matrix_quadratic_forms X.Ω X.lattice d (ψ i)
  integral : ∀ i, X.r_integral_function_condition r R (ψ i)
  y_bound_implies_integral : ∀ F, is_periodic_function_matrix_quadratic_forms X.Ω X.lattice d F → ∃ c : ι → ℂ, F = ∑ i, c i • ψ i ∧ (X.r_integral_function_condition r R F → ∀ i, c i ∈ R)

def shimura_data_matrix_quadratic_forms.discriminant_real_arithmetic (X : shimura_data_matrix_quadratic_forms g k Γ) (r : ℕ) (e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ) {p : ℕ} [Fact p.Prime]
    (ι : algebraic_closure_Q_galois_stabilizer_arithmetic →+* PadicAlgCl p) : Prop := ∀ (σ : Γ) (s : RingAut algebraic_closure_Q_galois_stabilizer_arithmetic), (∀ z, σ.1 (e z) = e (s z)) → p_adic_power_condition ι 1 s →
      ∀ (j : ℕ) y, r ^ j • y = 0 → X.action σ y = y

def shimura_data_matrix_quadratic_forms.n_torsion_finiteness_condition (X : shimura_data_matrix_quadratic_forms g k Γ) (e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ) : Prop := ∀ n : ℕ, n ≠ 0 → ∃ S : Finset algebraic_closure_Q_galois_stabilizer_arithmetic, ∀ σ : Γ,
  (∀ z ∈ S, σ.1 (e z) = e z) → ∀ y, n • y = 0 → X.action σ y = y

end

def main_divisibility_theorem_matrix_quadratic_forms (r : ℕ) : Prop := ∀ g h k Γ (X : shimura_data_matrix_quadratic_forms g k Γ) (W : Matrix (Fin h) (Fin h) ℂ) N Q' Q q n κ
  (R₀ R : Subring ℂ) [IsLocalRing R] (m : ℕ) (ψ : Fin m → V (Fin g) → ℂ), X.isogeny_data_structure_matrix_quadratic_forms W N Q' Q q n →
  ring_integrality_and_unit_existence r W κ R₀ → R₀ ≤ R → X.integral_basis_structure_integral_closure_valuation_2 r ((16 * r ^ 2 * q) ^ 2) R₀ ψ → ∀ a μ, is_denominator R (ψ · a) μ →
    (∀ b ν, is_denominator R (ψ · b) ν → ∃ ξ, is_denominator R (ψ · (a - b)) ξ) ∧ ∀ d F,
      is_periodic_function_matrix_quadratic_forms X.Ω X.lattice (d * (16 * r ^ 2 * q) ^ 2) F → X.r_integral_function_condition r R₀ F → F a / μ ^ d ∈ R

def existence_of_isogeny_data (r : ℕ) : Prop := ∀ (K : intermediate_field_Q_galois_stabilizer_arithmetic) [NumberField K] (e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ) g k
  (X : shimura_data_matrix_quadratic_forms g k (stabilizer_of_fixed_point (e '' K))) (p : ℕ) [Fact p.Prime] (ι : algebraic_closure_Q_galois_stabilizer_arithmetic →+* PadicAlgCl p), ¬ p ∣ r →
  X.discriminant_real_arithmetic r e ι → X.n_torsion_finiteness_condition e →
  ∃ (W : Matrix (Fin (8 * g)) _ ℂ) (N Q' Q q n κ : _), X.isogeny_data_structure_matrix_quadratic_forms W N Q' Q q n ∧
    ring_integrality_and_unit_existence r W κ ((padic_integral_closure ι).toSubring.map e)

def p_adic_divisibility_theorem : Prop := ∀ (K : intermediate_field_Q_galois_stabilizer_arithmetic) [NumberField K] (e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ) g k (X : shimura_data_matrix_quadratic_forms g k (stabilizer_of_fixed_point (e '' K)))
  (w : rule_entry K) (E : padic_data w) (r s : ℕ) (π : (germ_image_set w).toSubring), 2 ≤ r → s ≠ 0 → Even s → Irreducible π →
  X.discriminant_real_arithmetic r e E.e → X.n_torsion_finiteness_condition e →
  (∃ κ ≠ 0, ∀ a, κ * gaussian_lattice_product X.Ω (replace_form a) ∈ (padic_integral_closure E.e).toSubring.map e) →
  (∃ (m : ℕ) (ψ : Fin m → V (Fin g) → ℂ), X.integral_basis_structure_integral_closure_valuation_2 r (s ^ 2) ((padic_integral_closure E.e).toSubring.map e) ψ ∧
    ∀ σ i, conjugation_compatibility_matrix_quadratic_forms σ.1 (X.action σ) (ψ i) (ψ i)) ∧ ∀ d F, Even d → is_periodic_function_matrix_quadratic_forms X.Ω X.lattice d F →
      (∀ σ, conjugation_compatibility_matrix_quadratic_forms σ.1 (X.action σ) F F) → ∀ (j : ℕ) a, r ^ j • a ∈ X.lattice → ∀ z, F (replace_form a) = e z →
        ‖E.e z‖ < 1 → F (replace_form a) / e (π : K) ∈ (padic_integral_closure E.e).toSubring.map e

def existence_of_integrality_multiplier (r : ℕ) : Prop := ∀ (K : intermediate_field_Q_galois_stabilizer_arithmetic) [NumberField K] (e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ) g k
  (X : shimura_data_matrix_quadratic_forms g k (stabilizer_of_fixed_point (e '' K))) (p : ℕ) [Fact p.Prime] (ι : algebraic_closure_Q_galois_stabilizer_arithmetic →+* PadicAlgCl p), ¬ p ∣ r →
  X.discriminant_real_arithmetic r e ι → X.n_torsion_finiteness_condition e → ∃ κ, ring_integrality_and_unit_existence r X.Ω κ ((padic_integral_closure ι).toSubring.map e)

def abelian_variety_moduli_existence_matrix_quadratic_forms_3 : Prop := ∀ (K : intermediate_field_Q_galois_stabilizer_arithmetic) [NumberField K] (A : proper_integral_group_object_galois_stabilizer_arithmetic K) (e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ),
  ∃ (k : ℕ) (X : shimura_data_matrix_quadratic_forms (dim A) k (stabilizer_of_fixed_point (e '' K))), X.n_torsion_finiteness_condition e ∧
    (∀ (w : rule_entry K) (E : padic_data w) (r : ℕ), r.Prime → r ≠ E.p → valuation_derivative_bound_linear_recurrence_and_polynomial_bounds A w → X.discriminant_real_arithmetic r e E.e) ∧
    ∀ (s m : ℕ) (ψ : Fin m → V (Fin (dim A)) → ℂ), s ≠ 0 → 16 ∣ s → (∀ i, is_periodic_function_matrix_quadratic_forms X.Ω X.lattice (s ^ 2) (ψ i)) →
      (∀ F, is_periodic_function_matrix_quadratic_forms X.Ω X.lattice (s ^ 2) F → F ∈ Submodule.span ℂ (Set.range ψ)) →
      (∀ σ i, conjugation_compatibility_matrix_quadratic_forms σ.1 (X.action σ) (ψ i) (ψ i)) →
      ∃ (B : proper_integral_group_object_galois_stabilizer_arithmetic K) (c : affine_cover_data_matrix_quadratic_forms B.X (Fin m)) (u : V (Fin (dim A)) →+ tree_truncation_data B (e.comp (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic))),
        isomorphic_divisor_classes A B ∧ Function.Surjective u ∧ ∀ a, c.lifts_to (u a).additive_spec_hom_left_component (ψ · a)

end matrix_quadratic_forms
