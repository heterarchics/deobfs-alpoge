import Proofs.polarization_integrality

section

open multivariate_polynomial_homogeneous.galois_scheme_definitions
namespace matrix_quadratic_forms

open Matrix NumberField CategoryTheory AlgebraicGeometry

abbrev modular_ring_type : Type := ∀ N : ℕ+, ZMod N

abbrev frobenius_energy_measure (g : ℕ) : Type := Fin g ⊕ Fin g

section
variable {κ : Type} [Fintype κ] [DecidableEq κ] {G : Type} [Group G]

structure polarization_condition_matrix_quadratic_forms_2 (j : Matrix κ κ ℝ) (E : Matrix κ κ ℤ) (k : ℕ) : Prop where
  alternating : Eᵀ = -E
  positive : (jᵀ * E.map ((↑) : ℤ → ℝ)).PosDef
  exponent : ∃ E' : Matrix κ κ ℤ, E' * E = k • 1

def trace_pairing_representative (j : Matrix κ κ ℝ) (d : ℕ) : Prop :=
  ∀ φ : integer_centralizer_subring j →+ ℤ, ∃ b : integer_centralizer_subring j, ∀ a : integer_centralizer_subring j, (a * b : Matrix κ κ ℤ).trace = d * φ a

def intertwining_matrix (j j' : Matrix κ κ ℝ) (a : Matrix κ κ ℤ) : Prop := a.map (↑) * j = j' * a.map (↑)

def conjugation_compatibility_theta_galois_modular (r r' : Matrix κ κ modular_ring_type) (a a' : Matrix κ κ ℤ) : Prop :=
  r' * a.map (↑) = a'.map (↑) * r

def modular_polarization_relation (r : Matrix κ κ modular_ring_type) (c : modular_ring_type) (E E' : Matrix κ κ ℤ) : Prop :=
  rᵀ * E'.map (↑) * r = c • E.map (↑)

def polarization_condition_matrix_quadratic_forms_3 (j : Matrix κ κ ℝ) (ρ : G →* Matrix κ κ modular_ring_type) (χ : G →* modular_ring_type)
    (E : Matrix κ κ ℤ) : Prop :=
  (∀ s, ∃ E' : Matrix κ κ ℤ, E'ᵀ = -E' ∧ (jᵀ * E'.map ((↑) : ℤ → ℝ)).PosDef ∧
    modular_polarization_relation (ρ s) (χ s) E E') ∧
    ∀ s, (ρ s).map (· 16) = 1 → χ s 16 = 1 → modular_polarization_relation (ρ s) (χ s) E E

end

def is_Hecke_character {K : intermediate_field_Q_galois_scheme_definitions} (χ : intermediate_field_degree_as_set_function K →* modular_ring_type) : Prop :=
  ∀ (s : intermediate_field_degree_as_set_function K) (N : ℕ+) (ζ : algebraic_closure_Q_galois_scheme_definitions), ζ ^ (N : ℕ) = 1 → s.1 ζ = ζ ^ (χ s N).val

structure abelian_var_structure {K : intermediate_field_Q_galois_scheme_definitions} (A : proper_integral_group_obj K) (e : algebraic_closure_Q_galois_scheme_definitions →+* ℂ) (g : ℕ) where
  base_change_index : A.X.left.Opens
  parameter : Fin g → Γ(A.X.left, base_change_index)
  exp : (Fin g → ℂ) →+ points_over_algebra A (e.comp (algebraMap K algebraic_closure_Q_galois_scheme_definitions))
  period : Matrix (Fin g) (frobenius_energy_measure g) ℂ
  complex : Matrix (frobenius_energy_measure g) (frobenius_energy_measure g) ℝ
  torsion : (frobenius_energy_measure g → ℚ) →+ admissible_prime_spectrum A
  law : intermediate_field_degree_as_set_function K →* Matrix (frobenius_energy_measure g) (frobenius_energy_measure g) modular_ring_type
  dim_eq : topological_krull_dim A = g
  schematization_data : coordinate_chart_differentiability_structure parameter exp
  period_complex : complex_structure_property period complex
  kernel : ∀ z, exp z = 0 ↔ ∃ m : frobenius_energy_measure g → ℤ, z = period *ᵥ fun i => (m i : ℂ)
  map_torsion : ∀ q, points_over_algebra.points_map_galois_scheme_definitions A e rfl (torsion q) = exp (period *ᵥ fun i => (q i : ℂ))
  frobenius_action : ∀ (s : intermediate_field_degree_as_set_function K) (N : ℕ+) (m m' : frobenius_energy_measure g → ℤ),
    s • torsion (fun i => m i / N) = torsion (fun i => m' i / N) ↔
      (law s).map (· N) *ᵥ (fun i => (m i : ZMod N)) = fun i => (m' i : ZMod N)

def main_conjecture_statement_matrix_quadratic_forms_6 : Prop :=
  ∀ (K : intermediate_field_Q_galois_scheme_definitions) [NumberField K], (∃ χ : intermediate_field_degree_as_set_function K →* modular_ring_type, is_Hecke_character χ) ∧
  ∀ (A : proper_integral_group_obj K) (e : algebraic_closure_Q_galois_scheme_definitions →+* ℂ), Nonempty (abelian_var_structure A e (topological_krull_dim A)) ∧
    ∀ g (F : abelian_var_structure A e g) (N : ℕ+),
    ∃ Z : Finset algebraic_closure_Q_galois_scheme_definitions, ∀ s : intermediate_field_degree_as_set_function K, (∀ z ∈ Z, s.1 z = z) → (F.law s).map (· N) = 1

def isomorphism_criterion : Prop :=
  ∀ (K : intermediate_field_Q_galois_scheme_definitions) [NumberField K] (A B : proper_integral_group_obj K) (e : algebraic_closure_Q_galois_scheme_definitions →+* ℂ) (g : ℕ)
  (F : abelian_var_structure A e g)
  (F' : abelian_var_structure B e g) (a : Matrix (frobenius_energy_measure g) (frobenius_energy_measure g) ℤ), intertwining_matrix F.complex F'.complex a →
    (∀ s, ∃ a', intertwining_matrix F.complex F'.complex a' ∧ conjugation_compatibility_theta_galois_modular (F.law s) (F'.law s) a a') ∧
      (IsUnit a → (∀ s, conjugation_compatibility_theta_galois_modular (F.law s) (F'.law s) a a) →
        ∃ (f : A.X ≅ B.X) (φ : admissible_prime_spectrum A →+ admissible_prime_spectrum B),
        (∀ P, (φ P).to_monoid_hom = P.to_monoid_hom ≫ f.hom) ∧ ∀ q,
          φ (F.torsion q) = F'.torsion (a.map (↑) *ᵥ q))

def polarization_transfer_matrix_quadratic_forms_2 : Prop :=
  ∀ (K : intermediate_field_Q_galois_scheme_definitions) [NumberField K] (A : proper_integral_group_obj K) (e : algebraic_closure_Q_galois_scheme_definitions →+* ℂ) (g : ℕ)
  (F : abelian_var_structure A e g) χ,
  is_Hecke_character χ → ∀ E k, polarization_condition_matrix_quadratic_forms_2 F.complex E k → polarization_condition_matrix_quadratic_forms_3 F.complex F.law χ E

def computable_reduction_statement : Prop :=
  ∃ H : ℕ → ℕ, Computable H ∧ ∀ (κ G : Type) [Fintype κ] [DecidableEq κ] [Group G]
  [Fintype G] (j : Matrix κ κ ℝ) (α : G →* RingAut (integer_centralizer_subring j)) (E : G → Matrix κ κ ℤ) (t : ℕ),
    Fintype.card κ ≤ t →
  Fintype.card G ≤ t → trace_pairing_representative j t.factorial → (∀ s, polarization_condition_matrix_quadratic_forms_2 j (E s) t.factorial) →
  (∀ s a, (α s a : Matrix κ κ ℤ).trace = (a : Matrix κ κ ℤ).trace) →
  (∀ γ s u (a b : integer_centralizer_subring j), E u * b = (a : Matrix κ κ ℤ)ᵀ * E s →
    E (γ * u) * α γ b = (α γ a : Matrix κ κ ℤ)ᵀ * E (γ * s)) →
  ∃ (r : ℕ) (y : Fin r → integer_centralizer_subring j),
    polarization_condition_matrix_quadratic_forms_2 j (∑ k, ∑ s, (α s (y k) : Matrix κ κ ℤ)ᵀ * E s * α s (y k)) (H t).factorial

def polarization_reduction_statement : Prop :=
  ∃ H : ℕ → ℕ, Computable H ∧ ∀ (κ G : Type) [Fintype κ] [DecidableEq κ] [Group G]
  (j : Matrix κ κ ℝ) (ρ : G →* Matrix κ κ modular_ring_type) (χ : G →* modular_ring_type) (E : Matrix κ κ ℤ) (t : ℕ),
  Fintype.card κ ≤ t → trace_pairing_representative j t.factorial → polarization_condition_matrix_quadratic_forms_2 j E t.factorial →
    polarization_condition_matrix_quadratic_forms_3 j ρ χ E →
  (∀ s a, intertwining_matrix j j a → ∃ a', intertwining_matrix j j a' ∧ conjugation_compatibility_theta_galois_modular (ρ s) (ρ s) a a') →
  ∃ E', polarization_condition_matrix_quadratic_forms_2 j E' (H t).factorial ∧ ∀ s, modular_polarization_relation (ρ s) (χ s) E' E'

end matrix_quadratic_forms

end

section

open multivariate_polynomial_homogeneous.galois_scheme_definitions multivariate_polynomial_homogeneous.gaussian_sum_identities
namespace matrix_quadratic_forms

open Matrix NumberField

def bounded_implication_scheme (b n : ℕ) (P : ∀ {K : intermediate_field_Q_galois_scheme_definitions} {A : proper_integral_group_obj K} {e g},
    abelian_var_structure A e g → Prop) : Prop :=
  ∀ (K : intermediate_field_Q_galois_scheme_definitions) [NumberField K] (A : proper_integral_group_obj K) (e : algebraic_closure_Q_galois_scheme_definitions →+* ℂ) (g : ℕ)
    (F : abelian_var_structure A e g),
    Module.finrank ℚ K ≤ b → g ≤ b → Module.finrank ℚ K ≤ n ∧ (discr K).natAbs ≤ n →
    (∀ (w : height_one_spectrum_of_ring_of_integers K) (E : prime_above_structure w), n < E.p → torsion_fixed_by_automorphism A w) → P F

def lattice_omega_condition {g : ℕ} (Λ : AddSubgroup (Fin g → ℂ)) (Ω : Matrix (Fin g) (Fin g) ℂ) (k : ℕ) : Prop :=
  valid_kahler_potential Ω ∧
  ∃ N : Matrix (Fin g) (Fin g) ℂ, N.det ≠ 0 ∧ (∀ z, N *ᵥ z ∈ Λ → z ∈ lattice_from_matrix_cols Ω) ∧ ∀ z ∈ lattice_from_matrix_cols Ω,
    k • N *ᵥ z ∈ Λ

end matrix_quadratic_forms

end

section

open multivariate_polynomial_homogeneous.proper_integral_group_scheme multivariate_polynomial_homogeneous.galois_automorphisms_alg_closure multivariate_polynomial_homogeneous.gaussian_sum_identities
namespace matrix_quadratic_forms

open Matrix CategoryTheory

section
open AlgebraicGeometry

variable {K : intermediate_field_Q_galois_automorphisms_alg_closure} {A B : proper_integral_group_object_etale_derivations_galois_spectrum K} {e : alg_closure_Q →+* ℂ} {U : A.X.left.Opens}
    {U' : B.X.left.Opens}
  {t : Fin (topological_krull_dim_nat_etale_derivations_galois_spectrum A) → Γ(A.X.left, U)} {t' : Fin (topological_krull_dim_nat_etale_derivations_galois_spectrum B) → Γ(B.X.left, U')}
  {u : (Fin (topological_krull_dim_nat_etale_derivations_galois_spectrum A) → ℂ) →+ hensel_lift_transcendence.abelian_variety_eval A e} {u' : (Fin (topological_krull_dim_nat_etale_derivations_galois_spectrum B) →
    ℂ) →+ hensel_lift_transcendence.abelian_variety_eval B e}

theorem exists_transition_matrix {φ : height_one_spectrum_adic A →+ height_one_spectrum_adic B} (h : compatible_morphism_def φ)
    (x : uniformizable_at_zero (U := U) t u)
    (x' : uniformizable_at_zero (U := U') t' u') :
      ∃ T : Matrix _ _ ℂ, ∀ z, base_change_add_monoid_hom h e rfl rfl (u z) = u' (T *ᵥ z) :=
  let ⟨_, k⟩ := hensel_lift_transcendence.exists_matrix_intertwining_periods h ⟨U, t, fun σ =>
    analytic_continuation_property_etale_derivations_galois_spectrum_2 _ _ _ _ _ σ _ x⟩
    ⟨U', t', fun σ => analytic_continuation_property_etale_derivations_galois_spectrum_2 _ _ _ _ _ σ _ x'⟩
  ⟨_, k e _ _ rfl rfl u u' x x'⟩

theorem exists_matrix_intertwining_exp {V} {s : Fin (topological_krull_dim_nat_etale_derivations_galois_spectrum A) →
    _} {v : _ →+ hensel_lift_transcendence.abelian_variety_eval A e} (x : uniformizable_at_zero (U := U) t u)
    (y : uniformizable_at_zero (U := V) s v) : ∃ T : Matrix _ _ ℂ, ∀ z, u z = v (T *ᵥ z) := by
  refine (exists_transition_matrix (identity_satisfies_property_etale_derivations_galois_spectrum A) x y).imp fun T h z =>
    Eq.trans (additive_monoid_hom_to_obj.ext ?_) (h z)
  have : choose_morphism_from_embedding (identity_satisfies_property_etale_derivations_galois_spectrum A) = Limits.pullback.fst _ _ := morphism_equality_on_fiber_points
    ((base_change_morphism_commutes _).trans Limits.pullback.condition.symm) fun P =>
      (base_change_identity_is_phi _ P).trans (lift_fst_projection _ _ _).symm
  change _ = lift_to_geometric_fiber e rfl (u z) ≫ choose_morphism_from_embedding (identity_satisfies_property_etale_derivations_galois_spectrum A)
  rw [this, lift_fst_projection]

theorem morphism_from_zero_preserving_matrix [NumberField K] (x : uniformizable_at_zero (U := U) t u)
    (x' : uniformizable_at_zero (U := U') t' u')
    {T : Matrix (Fin (topological_krull_dim_nat_etale_derivations_galois_spectrum B)) (Fin (topological_krull_dim_nat_etale_derivations_galois_spectrum A)) ℂ} (k : ∀ z, u z = 0 →
      u' (T *ᵥ z) = 0) : ∃ φ : height_one_spectrum_adic A →+ height_one_spectrum_adic B,
      compatible_morphism_def φ ∧ ∀ P z, additive_monoid_hom_to_obj.points_map_galois_scheme_definitions A e rfl P = u z →
        additive_monoid_hom_to_obj.points_map_galois_scheme_definitions B e rfl (φ P) = u' (T *ᵥ z) := by
  obtain ⟨ε, hε⟩ := multivariate_ideal_membership.exists_rational_section e
  obtain ⟨_, _, X, _, b⟩ := hensel_lift_transcendence.existence_of_shimura_datum A hε rfl
  obtain ⟨_, _, Y, _, b'⟩ := hensel_lift_transcendence.existence_of_shimura_datum B hε rfl
  obtain ⟨j, r, -⟩ := b.and_of_pred
  obtain ⟨j', r', -⟩ := b'.and_of_pred
  obtain ⟨_, _, v, N, y, -, hj⟩ := r.exp
  obtain ⟨_, _, v', N', y', N₀, hj'⟩ := r'.exp
  obtain ⟨J, left_kernel_of_one_minus_eps⟩ := exists_matrix_intertwining_exp y x
  obtain ⟨J', hJ'⟩ := exists_matrix_intertwining_exp x' y'
  obtain ⟨f, hf⟩ : ∃ f : hensel_lift_transcendence.abelian_variety_eval A e →+ hensel_lift_transcendence.abelian_variety_eval B e, ∀ z,
    f (u z) = u' (T *ᵥ z) :=
    ⟨_, u.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv x.surj)
      ⟨u'.comp T.mulVecLin.toAddMonoidHom, k⟩⟩
  obtain ⟨φ, a, c⟩ :=
    hensel_lift_transcendence.equivariant_map_lift_to_torsor_hom f fun σ s =>
    r.ring_aut_action_commutes_with_morphism r' Y.half_dim_intersection (N := N'⁻¹ * (J' * (T * (J * N)))) (fun a a' q => by
    rw [hj, left_kernel_of_one_minus_eps, hf, hJ', hj', q, mulVec_mulVec, mulVec_mulVec, mulVec_mulVec, mulVec_mulVec,
      mul_nonsing_inv_cancel_left _ _ (Ne.isUnit N₀), Matrix.mul_assoc, Matrix.mul_assoc]) s
  exact ⟨φ, a, fun P z h => by rw [c, h, hf]⟩

theorem homomorphism_unique_on_finite_order {φ ψ : height_one_spectrum_adic A →+ height_one_spectrum_adic B} (h : compatible_morphism_def φ)
    (k : compatible_morphism_def ψ)
    (z : ∀ P, IsOfFinAddOrder P → φ P = ψ P) : φ = ψ :=
  add_neg_eq_zero.1 (hensel_lift_transcendence.torsor_hom_vanishing_on_finite_order (h.add k.tag_negate) fun P p =>
    add_neg_eq_zero.2 (z P p))

end

variable {g : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ] {P P' : Matrix (Fin g) κ ℂ}
    {j j' : Matrix κ κ ℝ}

omit [DecidableEq κ] in
private theorem real_matrix_vector_mul_commutes_with_coe (M : Matrix κ κ ℝ) (x : κ → ℝ) :
    (M.map ((↑) : ℝ → ℂ) *ᵥ fun i => (x i : ℂ)) = fun i => ((M *ᵥ x) i : ℂ) := by
  funext i
  simp [mulVec, dotProduct]

theorem equivalence_via_complex_matrix (p : complex_structure_property P j) (p' : complex_structure_property P' j') {a : Matrix κ κ ℤ} :
    intertwining_matrix j j' a ↔ ∃ T : Matrix (Fin g) (Fin g) ℂ, T * P = P' * a.map ((↑) : ℤ → ℂ) := by
  have cast : a.map ((↑) : ℤ → ℂ) = (a.map ((↑) : ℤ → ℝ)).map Complex.ofReal := by
    ext
    simp
  have mul : ∀ M N : Matrix κ κ ℝ, (M * N).map ((↑) : ℝ →
    ℂ) = M.map Complex.ofReal * N.map Complex.ofReal := fun M N =>
    Matrix.map_mul (f := Complex.ofRealHom)
  rw [intertwining_matrix, cast]
  generalize a.map ((↑) : ℤ → ℝ) = c
  refine ⟨fun h => ?_, fun ⟨T, h⟩ => Matrix.ext_iff_mulVec.2 fun x => p'.2.1 ?_⟩
  · have key : ∀ x : κ → ℂ, P *ᵥ x = 0 → (P' * c.map Complex.ofReal) *ᵥ x = 0 := fun x hx => by
      have split : ∀ Q : Matrix (Fin g) κ ℂ, Q * j.map Complex.ofReal = Complex.I • Q →
          Q *ᵥ x = Q *ᵥ fun i => (((fun i => (x i).re) + j *ᵥ fun i => (x i).im) i : ℝ) :=
            fun Q q => by
        have : (fun i => (((fun i => (x i).re) + j *ᵥ fun i => (x i).im) i : ℝ) : κ → ℂ) =
            (fun i => ((x i).re : ℂ)) + j.map Complex.ofReal *ᵥ fun i => ((x i).im : ℂ) := by
          rw [real_matrix_vector_mul_commutes_with_coe]
          funext i
          simp
        rw [this, mulVec_add, mulVec_mulVec, q, smul_mulVec, ← mulVec_smul, ← mulVec_add]
        congr 1
        funext i
        simp [mul_comm Complex.I]
      rw [split _ (by
        rw [Matrix.mul_assoc, ← mul, h, mul, ← Matrix.mul_assoc, p'.1, Matrix.smul_mul]),
        p.2.1 (a₂ := 0) (((split P p.1).symm.trans hx).trans (mulVec_zero P).symm)]
      exact mulVec_zero _
    choose R hR using fun k : Fin g => p.2.2 (Pi.single k 1)
    have right : P * (of fun i k => (R k i : ℂ)) = 1 := by
      ext i k
      exact (congrFun (hR k) i).trans (by simp [Pi.single_apply, one_apply])
    refine ⟨P' * c.map Complex.ofReal * of fun i k => (R k i : ℂ), Matrix.ext_iff_mulVec.2 fun x =>
      sub_eq_zero.1 ?_⟩
    rw [← mulVec_mulVec, ← mulVec_mulVec _ (P' * _), ← mulVec_sub]
    exact key _ (by rw [mulVec_sub, mulVec_mulVec, right, one_mulVec, sub_self])
  · simp only [← real_matrix_vector_mul_commutes_with_coe, mulVec_mulVec]
    rw [← mulVec_mulVec, ← mulVec_mulVec, mulVec_mulVec, mulVec_mulVec, mul, mul,
      ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, ← h, p'.1, Matrix.smul_mul, ← h, Matrix.mul_assoc, p.1, Matrix.mul_smul]

end matrix_quadratic_forms

end

section

open multivariate_polynomial_homogeneous.proper_integral_group_scheme multivariate_polynomial_homogeneous.galois_scheme_definitions
namespace matrix_quadratic_forms

open Matrix CategoryTheory

variable {K : intermediate_field_Q_galois_scheme_definitions} {A B : proper_integral_group_obj K} {e : algebraic_closure_Q_galois_scheme_definitions →+* ℂ} {g g' : ℕ}

abbrev is_morphism_compat (φ : admissible_prime_spectrum A →+ admissible_prime_spectrum B) : Prop :=
  compatible_morphism_def (A := hensel_lift_transcendence.extract_abelian_variety_from_morphism A) (B := hensel_lift_transcendence.extract_abelian_variety_from_morphism B) φ

private theorem exp_map_injective :
    Function.Injective (points_over_algebra.points_map_galois_scheme_definitions A e rfl : admissible_prime_spectrum A →+ _) :=
    base_change_map_injective (hensel_lift_transcendence.extract_abelian_variety_from_morphism A) e rfl

namespace abelian_var_structure

private theorem equiv_between_generators (F : abelian_var_structure A e g) (F' : abelian_var_structure B e g')
    {φ : admissible_prime_spectrum A →+ admissible_prime_spectrum B}
    (h : is_morphism_compat φ) : ∃ T : Matrix _ _ ℂ, ∀ P z, points_over_algebra.points_map_galois_scheme_definitions A e rfl P = F.exp z →
      points_over_algebra.points_map_galois_scheme_definitions B e rfl (φ P) = F'.exp (T *ᵥ z) := by
  have d := F.dim_eq
  have d' := F'.dim_eq
  subst d d'
  obtain ⟨T, k⟩ :=
    exists_transition_matrix (A := hensel_lift_transcendence.extract_abelian_variety_from_morphism A) (B := hensel_lift_transcendence.extract_abelian_variety_from_morphism B) (e := e)
    (t := F.parameter) (t' := F'.parameter)
    (u := F.exp) (u' := F'.exp) h ⟨F.schematization_data.1, F.schematization_data.2, F.schematization_data.3, F.schematization_data.4⟩
    ⟨F'.schematization_data.1, F'.schematization_data.2, F'.schematization_data.3, F'.schematization_data.4⟩
  exact ⟨T, fun P z p => (base_change_commutes_with_phi h rfl rfl P).symm.trans ((congrArg _ p).trans (k z))⟩

private theorem exists_map_indexed [NumberField K] (F : abelian_var_structure A e g) (F' : abelian_var_structure B e g')
    {T : Matrix _ _ ℂ}
    (k : ∀ z, F.exp z = 0 → F'.exp (T *ᵥ z) = 0) :
      ∃ φ : admissible_prime_spectrum A →+ admissible_prime_spectrum B, is_morphism_compat φ ∧
      ∀ P z, points_over_algebra.points_map_galois_scheme_definitions A e rfl P = F.exp z →
        points_over_algebra.points_map_galois_scheme_definitions B e rfl (φ P) = F'.exp (T *ᵥ z) := by
  have d := F.dim_eq
  have d' := F'.dim_eq
  subst d d'
  exact morphism_from_zero_preserving_matrix (A := hensel_lift_transcendence.extract_abelian_variety_from_morphism A) (B := hensel_lift_transcendence.extract_abelian_variety_from_morphism B) (u := F.exp) (u' :=
    F'.exp)
    ⟨F.schematization_data.1, F.schematization_data.2, F.schematization_data.3, F.schematization_data.4⟩ ⟨F'.schematization_data.1, F'.schematization_data.2, F'.schematization_data.3, F'.schematization_data.4⟩ k

variable (F : abelian_var_structure A e g) (F' : abelian_var_structure B e g) {a a' : Matrix (frobenius_energy_measure g) (frobenius_energy_measure g) ℤ}
    {φ φ' : admissible_prime_spectrum A →+ admissible_prime_spectrum B}

def torsion_compat_with_matrix (φ : admissible_prime_spectrum A →+ admissible_prime_spectrum B) (a : Matrix (frobenius_energy_measure g) (frobenius_energy_measure g) ℤ) : Prop :=
  ∀ q, φ (F.torsion q) = F'.torsion (a.map (↑) *ᵥ q)

private theorem period_relation_implies_torsion_compat_torsion_compatibility_morphisms_3 {T : Matrix _ _ ℂ} (h : T * F.period = F'.period * a.map ((↑) : ℤ → ℂ))
    (k : ∀ P z, points_over_algebra.points_map_galois_scheme_definitions A e rfl P = F.exp z →
      points_over_algebra.points_map_galois_scheme_definitions B e rfl (φ P) = F'.exp (T *ᵥ z)) : torsion_compat_with_matrix F F' φ a :=
  fun q => exp_map_injective (e := e) (by
    rw [k _ _ (F.map_torsion q), F'.map_torsion, mulVec_mulVec, h, ← mulVec_mulVec]
    congr 2
    funext i
    simp [mulVec, dotProduct])

theorem torsion_relation_gives_compatible_map [NumberField K] (h : intertwining_matrix F.complex F'.complex a) :
    ∃ φ, is_morphism_compat φ ∧ torsion_compat_with_matrix F F' φ a := by
  obtain ⟨T, hT⟩ := (equivalence_via_complex_matrix F.period_complex F'.period_complex).1 h
  obtain ⟨φ, p, k⟩ := exists_map_indexed F F' (T := T) fun z hz => by
    obtain ⟨m, rfl⟩ := (F.kernel z).1 hz
    refine (F'.kernel _).2 ⟨a *ᵥ m, ?_⟩
    rw [mulVec_mulVec, hT, ← mulVec_mulVec]
    congr 1
    funext i
    simp [mulVec, dotProduct]
  exact ⟨φ, p, period_relation_implies_torsion_compat_torsion_compatibility_morphisms_3 F F' hT k⟩

theorem exists_torsion_compat_matrix (h : is_morphism_compat φ) :
    ∃ a, intertwining_matrix F.complex F'.complex a ∧ torsion_compat_with_matrix F F' φ a := by
  obtain ⟨T, k⟩ := equiv_between_generators F F' h
  choose c hc using fun l : frobenius_energy_measure g => (F'.kernel _).1 ((k 0 _ ((map_zero _).trans
    ((F.kernel _).2 ⟨Pi.single l 1, rfl⟩).symm)).symm.trans (by rw [map_zero, map_zero]))
  have hT : T * F.period = F'.period * (of fun i l => c l i).map ((↑) : ℤ → ℂ) := by
    ext i l
    simpa [mulVec, dotProduct, Pi.single_apply, mul_apply] using congrFun (hc l) i
  exact ⟨_, (equivalence_via_complex_matrix F.period_complex F'.period_complex).2 ⟨T, hT⟩, period_relation_implies_torsion_compat_torsion_compatibility_morphisms_3 F F' hT k⟩

theorem torsion_point_rational_parameterization {P : admissible_prime_spectrum A} (h : IsOfFinAddOrder P) :
    ∃ (N : ℕ+) (m : frobenius_energy_measure g → ℤ), F.torsion (fun i => m i / N) = P := by
  obtain ⟨n, n₀, hn⟩ := h.exists_nsmul_eq_zero
  obtain ⟨z, hz⟩ := F.schematization_data.surj (points_over_algebra.points_map_galois_scheme_definitions A e rfl P)
  obtain ⟨m, hm⟩ := (F.kernel (n • z)).1 (by rw [map_nsmul, hz, ← map_nsmul, hn, map_zero])
  refine ⟨⟨n, n₀⟩, m,
    exp_map_injective (e := e) ((F.map_torsion _).trans ((congrArg F.exp ?_).trans hz))⟩
  refine nsmul_right_injective n₀.ne' (Eq.trans ?_ hm.symm)
  beta_reduce
  rw [← mulVec_smul]
  congr 1
  funext i
  simp [mul_div_cancel₀ _ (Nat.cast_ne_zero.2 n₀.ne' : (n : ℂ) ≠ 0)]

variable {F F'}

theorem law_equivalence_via_torsion_action (h : torsion_compat_with_matrix F F' φ a) (h' : torsion_compat_with_matrix F F' φ' a') (s : intermediate_field_degree_as_set_function K) :
    conjugation_compatibility_theta_galois_modular (F.law s) (F'.law s) a a' ↔ ∀ (N : ℕ+) (m : frobenius_energy_measure g → ℤ),
      s • φ (F.torsion fun i => m i / N) = φ' (s • F.torsion fun i => m i / N) := by
  have div : ∀ (c : Matrix (frobenius_energy_measure g) (frobenius_energy_measure g) ℤ) (N : ℚ) (m : frobenius_energy_measure g → ℤ),
      (c.map ((↑) : ℤ → ℚ) *ᵥ fun i => (m i : ℚ) / N) = fun i => ((c *ᵥ m) i : ℚ) / N :=
        fun c N m => by
    funext i
    simp [mulVec, dotProduct, add_div, Finset.sum_div, mul_div_assoc]
  have cast : ∀ (c : Matrix (frobenius_energy_measure g) (frobenius_energy_measure g) ℤ) (N : ℕ+) (m : frobenius_energy_measure g → ℤ),
    (fun i => ((c *ᵥ m) i : ZMod N)) =
      (c.map ((↑) : ℤ → modular_ring_type)).map (· N) *ᵥ fun i => (m i : ZMod N) := fun c N m => by
    funext i
    simp [mulVec, dotProduct]
  have mul : ∀ (N : ℕ+) (x y : Matrix (frobenius_energy_measure g) (frobenius_energy_measure g) modular_ring_type),
    (x * y).map (· N) = x.map (· N) * y.map (· N) :=
    fun N x y => Matrix.map_mul (f := Pi.evalRingHom (fun N : ℕ+ => ZMod N) N)
  have key : ∀ (N : ℕ+) (m : frobenius_energy_measure g → ℤ), s • φ (F.torsion fun i =>
    m i / N) = φ' (s • F.torsion fun i => m i / N) ↔
      (F'.law s * a.map ((↑) : ℤ → modular_ring_type)).map (· N) *ᵥ (fun i => (m i : ZMod N)) =
        (a'.map ((↑) : ℤ → modular_ring_type) * F.law s).map (· N) *ᵥ fun i => (m i : ZMod N) :=
          fun N m => by
    choose n hn using fun i => ZMod.intCast_surjective (((F.law s).map (· N) *ᵥ fun i =>
      (m i : ZMod N)) i)
    rw [(F.frobenius_action s N m n).2 (funext hn).symm, h, h', div, div, F'.frobenius_action, cast, cast,
      funext hn, mul,
      mul, mulVec_mulVec, ← mulVec_mulVec _ _ ((F.law s).map _)]
  simp only [key]
  refine ⟨fun k N m => by rw [show _ = _ from k], fun k => Matrix.ext fun i l => funext fun N => ?_⟩
  simpa [mulVec, dotProduct, Pi.single_apply] using congrFun (k N (Pi.single l 1)) i

private theorem inverse_morphism_roundtrip {b : Matrix (frobenius_energy_measure g) (frobenius_energy_measure g) ℤ} {ψ : admissible_prime_spectrum B →+ admissible_prime_spectrum A}
    (p : is_morphism_compat φ)
    (q : is_morphism_compat ψ) (h : torsion_compat_with_matrix F F' φ a) (k : torsion_compat_with_matrix F' F ψ b) (one : b * a = 1)
      (P : admissible_prime_spectrum A) :
    ψ (φ P) = P :=
  DFunLike.congr_fun (homomorphism_unique_on_finite_order (q.comp p) (identity_satisfies_property_etale_derivations_galois_spectrum _) fun P t => by
    obtain ⟨N, m, rfl⟩ := F.torsion_point_rational_parameterization t
    change ψ (φ _) = _
    rw [h, k, mulVec_mulVec, show b.map ((↑) : ℤ → ℚ) * a.map (↑) = (b * a).map (↑) from
      (Matrix.map_mul (f := Int.castRingHom ℚ)).symm, one,
        Matrix.map_one _ Int.cast_zero Int.cast_one, one_mulVec]
    rfl) P

end abelian_var_structure

open abelian_var_structure in
theorem abelian_variety_isomorphism_criterion : isomorphism_criterion := by
  intro K _ A B e g F F' a linear
  obtain ⟨φ, p, h⟩ := F.torsion_relation_gives_compatible_map F' linear
  refine ⟨fun s => ?_, fun unit fixed => ?_⟩
  · obtain ⟨a', l', h'⟩ := F.exists_torsion_compat_matrix F' (galois_equivariant_point_map p s)
    exact ⟨a', l', (law_equivalence_via_torsion_action h h' s).2 fun N m =>
      congrArg (s • φ ·) (inv_smul_smul s _).symm⟩
  obtain ⟨b, right, left⟩ := isUnit_iff_exists.1 unit
  have mul : ∀ x y : Matrix (frobenius_energy_measure g) (frobenius_energy_measure g) ℤ, x * y = 1 → x.map ((↑) : ℤ → ℝ) * y.map (↑) = 1 :=
    fun x y k =>
    (Matrix.map_mul (f := Int.castRingHom ℝ)).symm.trans
      (k ▸ Matrix.map_one _ Int.cast_zero Int.cast_one)
  obtain ⟨ψ, q, k⟩ := F'.torsion_relation_gives_compatible_map F (a := b) (by
    rw [intertwining_matrix, ← Matrix.mul_one (_ * F'.complex), ← mul a b right, ← Matrix.mul_assoc,
      Matrix.mul_assoc _ F'.complex, ← show _ = _ from linear, ← Matrix.mul_assoc, mul b a left,
        Matrix.one_mul])
  have smul : ∀ (s : intermediate_field_degree_as_set_function K) P, φ (s • P) = s • φ P := fun s P => by
    have := homomorphism_unique_on_finite_order (galois_equivariant_point_map p s⁻¹) p fun P t => by
      obtain ⟨N, m, rfl⟩ := F.torsion_point_rational_parameterization t
      change s⁻¹ • φ (s⁻¹⁻¹ • _) = φ _
      rw [inv_inv, ← (law_equivalence_via_torsion_action h h s).1 (fixed s), inv_smul_smul]
    have : s⁻¹ • φ (s⁻¹⁻¹ • P) = φ P := DFunLike.congr_fun this P
    rw [← this, inv_inv, smul_inv_smul]
  have one := inverse_morphism_roundtrip p q h k left
  have two := inverse_morphism_roundtrip q p k h right
  have isRat_smul : ∀ (s : intermediate_field_degree_as_set_function K) P, ψ (s • P) = s • ψ P :=
    fun s P => by rw [← two P, ← smul, one, one]
  obtain ⟨f, hf⟩ :=
    exists_morphism_from_point_map (A := hensel_lift_transcendence.extract_abelian_variety_from_morphism A) (B := hensel_lift_transcendence.extract_abelian_variety_from_morphism B) (φ := φ) ⟨p, smul⟩
  obtain ⟨f', hf'⟩ :=
    exists_morphism_from_point_map (A := hensel_lift_transcendence.extract_abelian_variety_from_morphism B) (B := hensel_lift_transcendence.extract_abelian_variety_from_morphism A) (φ := ψ) ⟨q, isRat_smul⟩
  refine ⟨⟨f, f', morphism_extensionality_on_points (A := hensel_lift_transcendence.extract_abelian_variety_from_morphism A) (B := hensel_lift_transcendence.extract_abelian_variety_from_morphism A) fun P =>
    ?_,
    morphism_extensionality_on_points (A := hensel_lift_transcendence.extract_abelian_variety_from_morphism B) (B := hensel_lift_transcendence.extract_abelian_variety_from_morphism B) fun P => ?_⟩, φ, hf,
      h⟩
  · rw [← Category.assoc, ← hf, ← hf', Category.comp_id]
    exact congrArg _ (one P)
  · rw [← Category.assoc, ← hf', ← hf, Category.comp_id]
    exact congrArg _ (two P)

end matrix_quadratic_forms

end
