import Proofs.periodic_analytic_lattice
import Proofs.digit_extraction_identity
import Proofs.height_bound_encoding

section

open multivariate_polynomial_homogeneous.galois_scheme_definitions multivariate_polynomial_homogeneous.gaussian_sum_identities
namespace matrix_quadratic_forms

open Matrix NumberField MvPolynomial

def table_represents (ζ : algebraic_closure_Q_galois_scheme_definitions) {g N M s : ℕ} (w : pair_of_fin_functions (Fin g) s → pair_of_fin_functions (Fin g) N → algebraic_closure_Q_galois_scheme_definitions) :
    Prop := ∃ (e : algebraic_closure_Q_galois_scheme_definitions →+* ℂ) (Ω : _) (κ : ℂ),
  e ζ = complex_exponential_factor (1 / M ^ 2) ∧ valid_kahler_potential Ω ∧ κ ≠ 0 ∧ ∀ l b,
    lift_to_away_den N Ω (scaled_lattice_vector_matrix_quadratic_forms_3 M (pair_nat_to_int_cast l)) b = κ * e (w l b)

namespace construction_data_structure_matrix_quadratic_forms

variable {g k m m' : ℕ} (c : construction_data_structure_matrix_quadratic_forms g k m) (c' : construction_data_structure_matrix_quadratic_forms g k m')

structure approximation_conditions_one_point_action_gl_transform (ζ : algebraic_closure_Q_galois_scheme_definitions) (q R : ℕ) : Prop where
  dvd : q * q * R.factorial ∣ k
  exponent : ∀ a, (∃ t, pair_nat_to_int_cast a = q • t) → a ∈ c.classes
  table : table_represents ζ (M := scaled_tower_exponent_bound g k) c.table

def pair_separation_condition (q d : ℕ) (S : Set (indexed_function_space g k × indexed_function_space g k)) : Prop :=
  (∀ l, (∃ t, pair_nat_to_int_cast l = q • t) → ∃ l', (l, l') ∈ S) ∧ ∃ G : Fin m' → (Fin d → Fin m) → algebraic_closure_Q_galois_scheme_definitions,
    (∃ i, ∑ μ, G i μ * ∏ t, c.origin (μ t) ≠ 0) ∧ ∀ p ∈ S, ∀ i j,
      (∑ μ, G i μ * ∏ t, c.value (μ t) p.1) * c'.value j p.2 = (∑ μ, G j μ * ∏ t,
        c.value (μ t) p.1) * c'.value i p.2

def perm_preserves_agreement_sets (s : RingAut algebraic_closure_Q_galois_scheme_definitions) (l l' : indexed_function_space g k) : Prop :=
  ∀ i j, s (c.value i l) * c.value j l' = s (c.value j l) * c.value i l'

structure paired_set_structure (K : intermediate_field_Q_galois_scheme_definitions) (q d : ℕ) (S : Set (indexed_function_space g k × indexed_function_space g k)) :
    Prop where
  zero : ∃ p ∈ S, pair_nat_to_int_cast p.1 = 0 ∧ pair_nat_to_int_cast p.2 = 0
  double : ∀ p ∈ S, ∃ p' ∈ S,
    (∃ t, pair_nat_to_int_cast p'.1 = 2 • (pair_nat_to_int_cast p.1 + (8 * k * scaled_tower_exponent_bound g k) • t)) ∧
    ∃ t, pair_nat_to_int_cast p'.2 = 2 • (pair_nat_to_int_cast p.2 + (8 * k * scaled_tower_exponent_bound g k) • t)
  upper_range_set_is_closed : ∀ s : intermediate_field_degree_as_set_function K, ∀ p ∈ S, ∃ p' ∈ S, c.perm_preserves_agreement_sets s.1 p.1 p'.1 ∧
    c'.perm_preserves_agreement_sets s.1 p.2 p'.2
  forward : c.pair_separation_condition c' q d S
  backward : c'.pair_separation_condition c q d (Prod.swap ⁻¹' S)

def exists_paired_set (K : intermediate_field_Q_galois_scheme_definitions) (q d : ℕ) : Prop := ∃ S, c.paired_set_structure c' K q d S

end construction_data_structure_matrix_quadratic_forms

def main_implication_statement_matrix_quadratic_forms : Prop :=
  ∀ (K : intermediate_field_Q_galois_scheme_definitions) [NumberField K] n n' g k m m' q d ζ (c : construction_data_structure_matrix_quadratic_forms g k m)
  (c' : construction_data_structure_matrix_quadratic_forms g k m') (A B : proper_integral_group_obj K), c.good_hypotheses K n → c'.good_hypotheses K n' →
    c.approximation_conditions_one_point_action_gl_transform ζ q (degree_bound_formula_matrix_quadratic_forms_3 g q d) →
    c'.approximation_conditions_one_point_action_gl_transform ζ q (degree_bound_formula_matrix_quadratic_forms_3 g q d) → c.character_origin_condition A → c'.character_origin_condition B → c.exists_paired_set c' K q d →
      isomorphic_modules_with_compatible_map A B

variable (β : ℕ → ℕ)

def bounded_comparison_property (H : ℕ → ℕ → ℕ) : Prop := ∀ n k, bounded_implication_scheme (β n) n fun {K A e g} F =>
  ∀ (B : proper_integral_group_obj K) (F' : abelian_var_structure B e g) χ E E', is_Hecke_character χ →
    polarization_condition_matrix_quadratic_forms_2 F.complex E k.factorial →
    polarization_condition_matrix_quadratic_forms_2 F'.complex E' k.factorial → (∀ s, modular_polarization_relation (F.law s) (χ s) E E) →
    (∀ s, modular_polarization_relation (F'.law s) (χ s) E' E') → isomorphic_modules_with_compatible_map A B →
      ∃ a : Matrix (frobenius_energy_measure g) (frobenius_energy_measure g) ℤ, IsUnit a ∧
      intertwining_matrix F.complex F'.complex a ∧ (∀ s, conjugation_compatibility_theta_galois_modular (F.law s) (F'.law s) a a) ∧
        (F.complexᵀ * (H n k • E - aᵀ * E' * a).map ((↑) : ℤ → ℝ)).PosSemidef ∧
          (F.complexᵀ * (H n k • (aᵀ * E' * a) - E).map ((↑) : ℤ → ℝ)).PosSemidef

def conditional_paired_set_existence (D : ℕ → ℕ → ℕ) : Prop :=
  ∀ (K : intermediate_field_Q_galois_scheme_definitions) [NumberField K] n r r' g k m m' q R ζ (c : construction_data_structure_matrix_quadratic_forms g k m)
  (c' : construction_data_structure_matrix_quadratic_forms g k m') (A B : proper_integral_group_obj K), Module.finrank ℚ K ≤ min (β n) n →
    (discr K).natAbs ≤ n → g ≤ β n →
    bounded_degree_property_matrix_quadratic_forms (β n) n A → c.good_hypotheses K r → c'.good_hypotheses K r' → c.approximation_conditions_one_point_action_gl_transform ζ q R → c'.approximation_conditions_one_point_action_gl_transform ζ q R →
      c.character_origin_condition A → c'.character_origin_condition B →
      isomorphic_modules_with_compatible_map A B → c.exists_paired_set c' K q (D n q)

def existence_with_height_bound_matrix_quadratic_forms (q : ℕ → ℕ) (H : ℕ → ℕ → ℕ) : Prop :=
  ∀ (K : intermediate_field_Q_galois_scheme_definitions) [NumberField K] n (A : proper_integral_group_obj K) k R ζ, 2 ≤ n →
  Module.finrank ℚ K ≤ min (β n) n → (discr K).natAbs ≤ n → bounded_degree_property_matrix_quadratic_forms (β n) n A → k ≠ 0 →
    q n * q n * R.factorial ∣ k → IsPrimitiveRoot ζ (2 * scaled_tower_exponent_bound (topological_krull_dim A) k ^ 2) →
      ∃ m, ∃ c : construction_data_structure_matrix_quadratic_forms (topological_krull_dim A) k m, c.good_hypotheses K n ∧ c.choice_admissibility (H n k) ∧ c.character_origin_condition A ∧
        c.approximation_conditions_one_point_action_gl_transform ζ (q n) R

structure covering_data_structure_matrix_quadratic_forms (g q m : ℕ) (C : Type) [AddCommGroup C] (Γ : Subgroup (RingAut ℂ)) where
  cover : abelian_data g q C ⊥
  ψ : Fin m → phase_space_pair (Fin g) → ℂ
  action : Γ →* Module.End ℤ C
  span_implies_invariant : cover.theta_system ψ
  conjugate : ∀ σ a a', action σ (cover.map a) = cover.map a' →
    ∃ c : ℂ, ∀ i, σ.1 (ψ i (16 • a)) = c * ψ i (16 • a')

namespace covering_data_structure_matrix_quadratic_forms

variable {g q k m m' : ℕ} {C C' : Type} [AddCommGroup C] [AddCommGroup C']
    {Γ : Subgroup (RingAut ℂ)}
  (Y : covering_data_structure_matrix_quadratic_forms g q m C Γ) (Y' : covering_data_structure_matrix_quadratic_forms g q m' C' Γ)

def psi_eval_dense_set_cover_map (a : phase_space_pair (Fin g)) (i : Fin m) : ℂ := Y.ψ i (16 • a)

def embedding_compatibility_dense_set_cover_map (e : algebraic_closure_Q_galois_scheme_definitions →+* ℂ) (c : construction_data_structure_matrix_quadratic_forms g k m) : Prop :=
  ∀ i l, Y.ψ i (scaled_lattice_vector_matrix_quadratic_forms_3 (scaled_tower_exponent_bound g k) (pair_nat_to_int_cast l)) = e (c.value i l)

structure linear_map_compatibility_structure (U : phase_space_pair (Fin g) →ₗ[ℝ] phase_space_pair (Fin g)) : Prop where
  linear : ∃ T : Matrix (Fin g) (Fin g) ℂ, ∀ a,
    shifted_momentum Y'.cover.Ω (U a) = T *ᵥ shifted_momentum Y.cover.Ω a
  kernel : ∀ a, Y.cover.map a = 0 → Y'.cover.map (U a) = 0
  action : ∀ σ (n : ℕ) a a', n ≠ 0 → Y.cover.map (n • a) = 0 →
    Y.action σ (Y.cover.map a) = Y.cover.map a' →
    Y'.action σ (Y'.cover.map (U a)) = Y'.cover.map (U a')

def homogeneous_polynomial_relation (d : ℕ) (S : Set (C × C')) (G : Fin m' → MvPolynomial (Fin m) ℂ) : Prop :=
  (∀ i, (G i).IsHomogeneous d) ∧ (∃ i, eval (Y.psi_eval_dense_set_cover_map 0) (G i) ≠ 0) ∧
    ∀ a a', (Y.cover.map a, Y'.cover.map a') ∈ S → ∃ c : ℂ, ∀ i,
      eval (Y.psi_eval_dense_set_cover_map a) (G i) = c * Y'.psi_eval_dense_set_cover_map a' i

def IsDense (R : ℕ) (S : Set C) : Prop := ∀ r ≤ R, ∀ Q : MvPolynomial (Fin m) ℂ, Q.IsHomogeneous r →
  (∀ a, Y.cover.map a ∈ S → eval (Y.psi_eval_dense_set_cover_map a) Q = 0) → ∀ a, eval (Y.psi_eval_dense_set_cover_map a) Q = 0

structure good_set_structure_dense_set_cover_map (d : ℕ) (S : Set (C × C')) : Prop where
  zero : 0 ∈ S
  double : ∀ p ∈ S, 2 • p ∈ S
  upper_range_set_is_closed : ∀ σ, ∀ p ∈ S, (Y.action σ p.1, Y'.action σ p.2) ∈ S
  dense : Y.IsDense (degree_bound_formula_matrix_quadratic_forms_3 g q d) (Prod.fst '' S)
  decomposition_mono : ∃ G, Y.homogeneous_polynomial_relation Y' d S G

def unit_graph_submodule (U : phase_space_pair (Fin g) →ₗ[ℝ] phase_space_pair (Fin g)) : Set (C × C') :=
  Set.range fun a => (Y.cover.map a, Y'.cover.map (U a))

end covering_data_structure_matrix_quadratic_forms

variable {K : intermediate_field_Q_galois_scheme_definitions} {A : proper_integral_group_obj K} {e : algebraic_closure_Q_galois_scheme_definitions →+* ℂ} {g q m : ℕ}
    (F : abelian_var_structure A e g)

def abelian_var_structure.theta_system (Y : covering_data_structure_matrix_quadratic_forms g q m (points_over_algebra A (e.comp (algebraMap K algebraic_closure_Q_galois_scheme_definitions)))
    (fixing_subgroup_galois_scheme_definitions (e '' K))) : Prop :=
  (∃ N : Matrix (Fin g) (Fin g) ℂ, N.det ≠ 0 ∧ ∀ a,
    Y.cover.map a = F.exp (N *ᵥ shifted_momentum Y.cover.Ω a)) ∧
    ∀ σ P, (Y.action σ P).to_left_component = CategoryTheory.CategoryStruct.comp
      (spec_map_of_ring_hom_galois_scheme_definitions (σ.1 : ℂ →+* ℂ)) P.to_left_component

structure abelian_var_structure.period_matrix_structure (Ω N : Matrix (Fin g) (Fin g) ℂ) (T : (frobenius_energy_measure g →
    ℝ) ≃ₗ[ℝ] phase_space_pair (Fin g))
    (E : Matrix (frobenius_energy_measure g) (frobenius_energy_measure g) ℤ) : Prop where
  linear : ∀ x, N *ᵥ shifted_momentum Ω (T x) = F.period *ᵥ fun i => (x i : ℂ)
  integral : ∀ x : frobenius_energy_measure g → ℤ, ∃ l, T (fun i => x i) = cast_integer_to_real_pair l
  form : ∀ x y, symplectic_form_gaussian_sum_identities (T x) (T y) = x ⬝ᵥ E.map (↑) *ᵥ y

end matrix_quadratic_forms

end

section

open multivariate_polynomial_homogeneous.galois_scheme_definitions multivariate_polynomial_homogeneous.gaussian_sum_identities
namespace matrix_quadratic_forms

open Matrix

variable {K : intermediate_field_Q_galois_scheme_definitions} {A : proper_integral_group_obj K} {e : algebraic_closure_Q_galois_scheme_definitions →+* ℂ} {g q : ℕ} (F : abelian_var_structure A e g)

private theorem complex_structure_property.left_cancellation_matrix_matrix_quadratic_forms_3 {P : Matrix (Fin g) (frobenius_energy_measure g) ℂ} {j B C : Matrix (frobenius_energy_measure g)
    (frobenius_energy_measure g) ℝ} (h : complex_structure_property P j)
    (e : P * B.map ((↑) : ℝ → ℂ) = P * C.map ((↑) : ℝ → ℂ)) : B = C := by
  ext u v
  exact congrFun (h.2.1 (a₁ := fun u => B u v) (a₂ := fun u => C u v) (funext fun i =>
    congrFun₂ e i v)) u

private theorem real_matrix_mul_map_to_complex_matrix_quadratic_forms_3 (B C : Matrix (frobenius_energy_measure g) (frobenius_energy_measure g) ℝ) :
    (B * C).map ((↑) : ℝ → ℂ) = B.map ((↑) : ℝ → ℂ) * C.map ((↑) : ℝ → ℂ) :=
      Matrix.map_mul (f := Complex.ofRealHom)

private theorem int_matrix_mul_map_to_real_matrix_quadratic_forms_3 (B C : Matrix (frobenius_energy_measure g) (frobenius_energy_measure g) ℤ) :
    (B * C).map ((↑) : ℤ → ℝ) = B.map ((↑) : ℤ → ℝ) * C.map ((↑) : ℤ → ℝ) :=
      Matrix.map_mul (f := Int.castRingHom ℝ)

private theorem int_to_complex_via_real (C : Matrix (frobenius_energy_measure g) (frobenius_energy_measure g) ℤ) :
    (C.map ((↑) : ℤ → ℝ)).map ((↑) : ℝ → ℂ) = C.map ((↑) : ℤ → ℂ) := by
  ext
  simp

private theorem kaehler_differential_linear_map_expansion (C : Matrix (frobenius_energy_measure g) (frobenius_energy_measure g) ℤ) :
    (Cᵀ * -J (Fin g) ℤ * C).map ((↑) : ℤ → ℝ) =
    (C.map ((↑) : ℤ → ℝ))ᵀ * (-J (Fin g) ℤ).map ((↑) : ℤ → ℝ) * C.map ((↑) : ℤ → ℝ) := by
  rw [int_matrix_mul_map_to_real_matrix_quadratic_forms_3, int_matrix_mul_map_to_real_matrix_quadratic_forms_3, transpose_map]

private theorem int_matrix_mulVec_injective {Ω N : Matrix (Fin g) (Fin g) ℂ} {C : Matrix (frobenius_energy_measure g)
    (frobenius_energy_measure g) ℤ}
    (hP : N * (extend_matrix_with_unit_column Ω * C.map ((↑) : ℤ → ℂ)) = F.period) :
    Function.Injective (C.map ((↑) : ℤ → ℝ)).mulVec := fun x y h => F.period_complex.2.1 (by
  have cast (x : frobenius_energy_measure g → ℝ) : (C.map ((↑) : ℤ → ℂ) *ᵥ fun i => (x i : ℂ)) =
      fun i => ((C.map ((↑) : ℤ → ℝ) *ᵥ x) i : ℂ) := funext fun i => by simp [mulVec, dotProduct]
  simp only [← hP, ← mulVec_mulVec, cast, h])

private theorem exists_T_E_from_period_condition {Ω N : Matrix (Fin g) (Fin g) ℂ} {C : Matrix (frobenius_energy_measure g)
    (frobenius_energy_measure g) ℤ}
    (hP : N * (extend_matrix_with_unit_column Ω * C.map ((↑) : ℤ → ℂ)) = F.period) :
    ∃ T, F.period_matrix_structure Ω N T (Cᵀ * -J (Fin g) ℤ * C) := by
  let T : (frobenius_energy_measure g → ℝ) ≃ₗ[ℝ] phase_space_pair (Fin g) :=
    (LinearEquiv.ofInjectiveEndo (C.map ((↑) : ℤ → ℝ)).mulVecLin
    (int_matrix_mulVec_injective F hP)).trans (LinearEquiv.sumArrowLequivProdArrow _ _ ℝ ℝ)
  have hT (x) :
    T x = ((C.map ((↑) : ℤ → ℝ) *ᵥ x) ∘ Sum.inl, (C.map ((↑) : ℤ → ℝ) *ᵥ x) ∘ Sum.inr) := rfl
  refine ⟨T, fun x => ?_, fun m => ⟨((C *ᵥ m) ∘ Sum.inl, (C *ᵥ m) ∘ Sum.inr), ?_⟩, fun x y => ?_⟩
  · rw [← hP, ← mulVec_mulVec, ← mulVec_mulVec, fromCols_mulVec, one_mulVec, shifted_momentum]
    congr 3 <;> exact funext fun i => by simp [hT, embed_real_to_complex_gaussian_sum_identities, mulVec, dotProduct]
  · ext <;> simp [hT, cast_integer_to_real_pair, mulVec, dotProduct]
  · rw [kaehler_differential_linear_map_expansion, Matrix.map_neg _ Int.cast_neg, show (J (Fin g) ℤ).map ((↑) : ℤ →
      ℝ) = J (Fin g) ℝ from
      map_J _ (Int.castRingHom ℝ), ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
        vecMul_transpose, neg_mulVec, J,
      fromBlocks_mulVec]
    simp [hT, symplectic_form_gaussian_sum_identities, dotProduct, neg_mulVec, sub_eq_add_neg, add_comm]

private theorem eq_mulVec_sum_elim (Ω : Matrix (Fin g) (Fin g) ℂ) (l : (Fin g → ℤ) × (Fin g →
    ℤ)) :
    shifted_momentum Ω (cast_integer_to_real_pair l) = extend_matrix_with_unit_column Ω *ᵥ fun i =>
      ((Sum.elim l.1 l.2 i : ℤ) : ℂ) := by
  rw [fromCols_mulVec, one_mulVec, shifted_momentum]
  congr 2

theorem abelian_var_structure.exp_map_implies_T_E_existence {Γ} (X : abelian_data g q (points_over_algebra A (e.comp (algebraMap K algebraic_closure_Q_galois_scheme_definitions)))
    Γ) {N : Matrix (Fin g) (Fin g) ℂ}
    (hN : N.det ≠ 0) (map : ∀ a, X.map a = F.exp (N *ᵥ shifted_momentum X.Ω a)) :
    ∃ T E, F.period_matrix_structure X.Ω N T E ∧ polarization_condition_matrix_quadratic_forms_2 F.complex E (q * q).factorial := by
  obtain ⟨P, hper⟩ := X.symmetric_implies.hermitian_positive_definite_diagonalization
  obtain ⟨j, hj, minimal_polynomial_exists_ultraproduct_transcendence_basis_valua⟩ := exists_polarization_decomposition X.symmetric_implies
  have first (u : frobenius_energy_measure g) :
    ∃ c : frobenius_energy_measure g → ℤ, N *ᵥ (extend_matrix_with_unit_column X.Ω *ᵥ fun i => (c i : ℂ)) = F.period.col u := by
    obtain ⟨a, ha⟩ := P.surjective (N⁻¹ *ᵥ F.period.col u)
    have e : N *ᵥ shifted_momentum X.Ω a = F.period.col u := by
      rw [← hper, ha, mulVec_mulVec, mul_nonsing_inv _ hN.isUnit, one_mulVec]
    obtain ⟨l, rfl⟩ := X.integral a (by
      rw [map, e]
      exact (F.kernel _).2 ⟨Pi.single u 1, by ext i; simp [mulVec, dotProduct, Pi.single_apply]⟩)
    exact ⟨_, eq_mulVec_sum_elim X.Ω l ▸ e⟩
  have second (u : frobenius_energy_measure g) : ∃ d : frobenius_energy_measure g → ℤ,
      (F.period *ᵥ fun i => (d i : ℂ)) = (q • (N * extend_matrix_with_unit_column X.Ω)).col u := by
    have := X.exponent ((Pi.single u 1 : frobenius_energy_measure g → ℤ) ∘ Sum.inl, (Pi.single u 1 : frobenius_energy_measure g →
      ℤ) ∘ Sum.inr)
    rw [map_nsmul, map, ← map_nsmul, eq_mulVec_sum_elim, Sum.elim_comp_inl_inr] at this
    refine ((F.kernel _).1 this).imp fun d hd => hd.symm.trans ?_
    rw [mulVec_mulVec]
    generalize N * extend_matrix_with_unit_column X.Ω = B
    ext i
    simp [mulVec, dotProduct, Pi.single_apply]
  choose c hc using first
  choose d hd using second
  obtain ⟨C, hC⟩ :
    ∃ C : Matrix (frobenius_energy_measure g) (frobenius_energy_measure g) ℤ, N * (extend_matrix_with_unit_column X.Ω * C.map ((↑) : ℤ → ℂ)) = F.period :=
    ⟨(of c)ᵀ, Matrix.ext fun i u => congrFun (hc u) i⟩
  obtain ⟨D, hD⟩ :
    ∃ D : Matrix (frobenius_energy_measure g) (frobenius_energy_measure g) ℤ, F.period * D.map ((↑) : ℤ → ℂ) = q • (N * extend_matrix_with_unit_column X.Ω) :=
    ⟨(of d)ᵀ, Matrix.ext fun i u => congrFun (hd u) i⟩
  have cancel {B B' : Matrix (frobenius_energy_measure g) (frobenius_energy_measure g) ℝ} (h : N * (extend_matrix_with_unit_column X.Ω * B.map ((↑) : ℝ →
    ℂ)) =
      N * (extend_matrix_with_unit_column X.Ω * B'.map ((↑) : ℝ → ℂ))) : B = B' := hj.left_cancellation_matrix_matrix_quadratic_forms_3 (by
    simpa only [nonsing_inv_mul_cancel_left _ _ hN.isUnit] using congrArg (N⁻¹ * ·) h)
  have scalar : ((q • 1 : Matrix (frobenius_energy_measure g) (frobenius_energy_measure g) ℤ).map ((↑) : ℤ → ℝ)).map ((↑) : ℝ →
    ℂ) = q • 1 := by
    ext u v
    simp only [map_apply, Matrix.smul_apply, one_apply]
    split_ifs <;> simp
  have complex_valued_graded : C * D = q • 1 := Matrix.map_injective (Int.cast_injective (α := ℝ)) (cancel (by
    dsimp only
    rw [scalar, int_matrix_mul_map_to_real_matrix_quadratic_forms_3, real_matrix_mul_map_to_complex_matrix_quadratic_forms_3, int_to_complex_via_real, int_to_complex_via_real,
      ← Matrix.mul_assoc (extend_matrix_with_unit_column _),
      ← Matrix.mul_assoc, hC, hD, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one]))
  have complex_invariance : D * C = q • 1 :=
    Matrix.map_injective (Int.cast_injective (α := ℝ)) (F.period_complex.left_cancellation_matrix_matrix_quadratic_forms_3 (by
    dsimp only
    rw [scalar, int_matrix_mul_map_to_real_matrix_quadratic_forms_3, real_matrix_mul_map_to_complex_matrix_quadratic_forms_3, int_to_complex_via_real, int_to_complex_via_real, ← Matrix.mul_assoc, hD,
      Matrix.smul_mul,
      Matrix.mul_assoc, hC, Matrix.mul_smul, Matrix.mul_one]))
  have comm : C.map ((↑) : ℤ → ℝ) * F.complex = j * C.map ((↑) : ℤ → ℝ) := cancel (by
    rw [real_matrix_mul_map_to_complex_matrix_quadratic_forms_3, real_matrix_mul_map_to_complex_matrix_quadratic_forms_3, int_to_complex_via_real, ← Matrix.mul_assoc (extend_matrix_with_unit_column _),
      ← Matrix.mul_assoc, hC,
      F.period_complex.1, ← Matrix.mul_assoc (extend_matrix_with_unit_column _), hj.1, Matrix.smul_mul, Matrix.mul_smul,
        hC])
  obtain ⟨T, hT⟩ := exists_T_E_from_period_condition F hC
  obtain ⟨m, hm⟩ :=
    Nat.dvd_factorial (Nat.mul_pos (Nat.pos_of_ne_zero X.ne_zero) (Nat.pos_of_ne_zero X.ne_zero))
    le_rfl
  refine ⟨T, _, hT, ?_, ?_, m • (D * J (Fin g) ℤ * Dᵀ), ?_⟩
  · rw [transpose_mul, transpose_mul, minimal_polynomial_exists_ultraproduct_transcendence_basis_valua.alternating, transpose_transpose, Matrix.neg_mul,
      Matrix.mul_neg, mul_assoc]
  · have := minimal_polynomial_exists_ultraproduct_transcendence_basis_valua.positive.conjTranspose_mul_mul_same (int_matrix_mulVec_injective F hC)
    rwa [conjTranspose_eq_transpose_of_trivial, ← mul_assoc, ← transpose_mul, ← comm, transpose_mul,
      mul_assoc,
      mul_assoc, ← mul_assoc (C.map _)ᵀ, ← kaehler_differential_linear_map_expansion] at this
  · rw [smul_mul_assoc, ← mul_assoc, ← mul_assoc, mul_assoc _ Dᵀ, ← transpose_mul, complex_valued_graded,
      transpose_smul, transpose_one,
      mul_smul_comm, mul_one, smul_mul_assoc, smul_mul_assoc, mul_assoc D, mul_neg, J_squared,
        neg_neg, mul_one, complex_invariance,
      smul_smul, smul_smul, hm, mul_assoc, mul_comm]

theorem abelian_var_structure.antisym_posdef_implies {E : Matrix (frobenius_energy_measure g) (frobenius_energy_measure g) ℤ} (alt : Eᵀ = -E)
    (pos : (F.complexᵀ * E.map ((↑) : ℤ → ℝ)).PosDef) :
      ∃ Ω N T, valid_kahler_potential Ω ∧ N.det ≠ 0 ∧ F.period_matrix_structure Ω N T E := by
  obtain ⟨Ω, N, C, sym_implies, hN, hP, rfl⟩ := decompose_matrix_via_polarization F.period_complex alt pos
  obtain ⟨T, hT⟩ := exists_T_E_from_period_condition F hP
  exact ⟨Ω, N, T, sym_implies, hN, hT⟩

end matrix_quadratic_forms

end

section

open multivariate_polynomial_homogeneous.analytic_divisibility_contour
namespace matrix_quadratic_forms

open Filter Topology

variable {g : ℕ} {ι : Type} [Fintype ι] {f Φ : (Fin g → ℂ) → ι → ℂ} {Λ : AddSubgroup (Fin g → ℂ)}

private theorem homogeneous_fderiv_implies_linear_matrix_quadratic_forms_3 {P : (Fin g → ℂ) → Fin g → ℂ} {T : (Fin g → ℂ) →L[ℂ] Fin g →
    ℂ}
    (d : HasFDerivAt P T 0) (P₀ : P 0 = 0) (k : ∀ᶠ z in 𝓝 0, P (2 • z) = 2 • P z) :
      ∀ᶠ z in 𝓝 0, P z = T z := by
  obtain ⟨r, r₀, hr⟩ := Metric.eventually_nhds_iff_ball.1 k
  filter_upwards [Metric.ball_mem_nhds 0 r₀] with z hz
  have e (n : ℕ) : (2 : ℂ) ^ n • (P (0 + ((2 : ℂ) ^ n)⁻¹ • z) - P 0) = P z := by
    rw [P₀, sub_zero, zero_add]
    induction n with
    | zero => simp
    | succ n ih =>
      have m : ((2 : ℂ) ^ (n + 1))⁻¹ • z ∈ Metric.ball (0 : Fin g → ℂ) r := by
        rw [mem_ball_zero_iff] at hz ⊢
        rw [norm_smul]
        refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans_lt hz
        rw [norm_inv, norm_pow, Complex.norm_two]
        exact inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)
      have s : 2 • ((2 : ℂ) ^ (n + 1))⁻¹ • z = ((2 : ℂ) ^ n)⁻¹ • z := by
        rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
        congr 1
        push_cast
        field_simp
        ring
      rw [← ih, ← s, hr _ m, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, pow_succ, Nat.cast_ofNat]
  have t := d.lim z (c := fun n : ℕ => (2 : ℂ) ^ n) (l := atTop) (by
    simpa using tendsto_pow_atTop_atTop_of_one_lt (one_lt_two (α := ℝ)))
  simp only [e] at t
  exact tendsto_nhds_unique tendsto_const_nhds t

theorem theta_structure_matrix_quadratic_forms.proportional_differentiable_implies_linear_factorization (h : theta_structure_matrix_quadratic_forms f Λ) (hΦ : Differentiable ℂ Φ)
    (cone : ∀ z, ∃ w, ∃ c : ℂ, Φ z = c • f w) (ne : Φ 0 ≠ 0) (zero : ∃ c : ℂ, Φ 0 = c • f 0)
    (double : ∀ z w (c : ℂ), c ≠ 0 → Φ z = c • f w → ∃ c' : ℂ, Φ (2 • z) = c' • f (2 • w)) :
    ∃ T : (Fin g → ℂ) →ₗ[ℂ] Fin g → ℂ, ∀ z, ∃ c : ℂ, Φ z = c • f (T z) := by
  obtain ⟨c, e⟩ := zero
  obtain ⟨p, q, ap, -, p₀, hx⟩ := h.elim_2 0 (c := c) fun o => ne (by rw [e, o, zero_smul])
  rw [← e] at ap p₀ hx
  have phi_is_analytic : AnalyticOnNhd ℂ Φ Set.univ :=
    differentiable_on_implies_analytic_on_nhd_analytic_divisibility_contour isOpen_univ hΦ.differentiableOn
  have ratio_sequence : AnalyticOnNhd ℂ f Set.univ :=
    differentiable_on_implies_analytic_on_nhd_analytic_divisibility_contour isOpen_univ h.differentiable.differentiableOn
  have coefficient_with_base : AnalyticAt ℂ (fun z => p (Φ z)) 0 := ap.comp (phi_is_analytic 0 trivial)
  have of_target : ∀ᶠ z in 𝓝 0, Φ z ≠ 0 ∧ Φ z = q (Φ z) • f (p (Φ z)) :=
    (hΦ.continuous.continuousAt.eventually_ne ne).and
      ((hΦ.continuous.continuousAt.eventually hx).mono fun z hz => hz (cone z))
  have two : Tendsto (fun z : Fin g → ℂ => 2 • z) (𝓝 0) (𝓝 0) :=
    Continuous.tendsto' (by fun_prop) _ _ (smul_zero _)
  have eval_zero_iff : Tendsto (fun z => p (Φ z)) (𝓝 0) (𝓝 0) := by
    simpa only [ContinuousAt, p₀] using coefficient_with_base.continuousAt
  have small : Tendsto (fun z => p (Φ (2 • z)) - 2 • p (Φ z)) (𝓝 0) (𝓝 0) := by
    simpa using (eval_zero_iff.comp two).sub (two.comp eval_zero_iff)
  have lin := homogeneous_fderiv_implies_linear_matrix_quadratic_forms_3 coefficient_with_base.differentiableAt.hasFDerivAt p₀ (by
    filter_upwards [of_target, two.eventually of_target,
      small.eventually (theta_structure_matrix_quadratic_forms.lattice_isolated_at_zero h)] with z z₁ z₂ z₃
    obtain ⟨c', e'⟩ := double z _ _ (fun o => z₁.1 (by rw [z₁.2, o, zero_smul])) z₁.2
    have q₀ : q (Φ (2 • z)) ≠ 0 := fun o => z₂.1 (by rw [z₂.2, o, zero_smul])
    exact sub_eq_zero.1 (z₃ ((h.fibre _ _).1 ⟨(q (Φ (2 • z)))⁻¹ * c', by
      rw [mul_smul, ← e', eq_inv_smul_iff₀ q₀, ← z₂.2]⟩)))
  generalize fderiv ℂ (fun z => p (Φ z)) 0 = T at lin
  refine ⟨T.toLinearMap, fun z => ?_⟩
  obtain ⟨j, hj⟩ := Function.ne_iff.1 (h.ne_zero (T z))
  have sum_selected_in_T : AnalyticOnNhd ℂ (fun z => f (T z)) Set.univ :=
    fun z _ => (ratio_sequence _ trivial).comp (T.analyticAt z)
  have minor := AnalyticOnNhd.eq_of_eventuallyEq (𝕜 := ℂ) (f := fun z => f (T z) j • Φ z)
    (g := fun z => Φ z j • f (T z)) (z₀ := 0)
    (fun z _ => (analyticAt_pi_iff.1 (sum_selected_in_T z trivial) j).smul (phi_is_analytic z trivial))
    (fun z _ => (analyticAt_pi_iff.1 (phi_is_analytic z trivial) j).smul (sum_selected_in_T z trivial)) (by
      filter_upwards [of_target, lin] with z z₁ z₂
      have := z₁.2
      rw [z₂] at this
      generalize q (Φ z) = a at this
      rw [this, smul_smul, Pi.smul_apply, smul_eq_mul, mul_comm])
  exact ⟨(f (T z) j)⁻¹ * Φ z j, by
    rw [mul_smul, eq_inv_smul_iff₀ hj]
    exact congrFun minor z⟩

theorem addHom_eq_of_eventually_eq {E C : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [AddCommGroup C]
    {u v : E →+ C} (k : ∀ᶠ a in 𝓝 0, u a = v a) : u = v := by
  ext a
  have t : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • a) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const a
  obtain ⟨n, e, n₀⟩ := ((t.eventually k).and (eventually_ne_atTop 0)).exists
  have : a = n • (n : ℝ)⁻¹ • a := by
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_inv_smul₀ (Nat.cast_ne_zero.2 n₀)]
  rw [this, map_nsmul, map_nsmul, e]

end matrix_quadratic_forms

end

section

open multivariate_polynomial_homogeneous.galois_scheme_definitions multivariate_polynomial_homogeneous.gaussian_sum_identities
namespace matrix_quadratic_forms

open Matrix

theorem computable_reduction_main :
    ∃ D T : ℕ → ℕ, Computable D ∧ Computable T ∧ ∀ (g N M : ℕ) (W : ℕ → ℕ → algebraic_closure_Q_galois_scheme_definitions) (y : ℕ → algebraic_closure_Q_galois_scheme_definitions)
    (ζ : algebraic_closure_Q_galois_scheme_definitions) (e : algebraic_closure_Q_galois_scheme_definitions →+* ℂ), M ≠ 0 → 8 ∣ N → N ∣ M → e ζ = complex_exponential_factor (1 / M ^ 2) →
    (∀ j < M ^ g * M ^ g, y j = W (weighted_sum_combination (N * M) g (digit_extraction_high M g j) (digit_extraction_low M g j)) 0) →
    ((∃ (Ω : _) (κ : ℂ), valid_kahler_potential Ω ∧ κ ≠ 0 ∧
      ∀ (l : pair_of_fin_functions (Fin g) (N * M)) (b : pair_of_fin_functions (Fin g) N),
        lift_to_away_den N Ω (scaled_lattice_vector_matrix_quadratic_forms_3 M (pair_nat_to_int_cast l)) b = κ * e (W (pair_to_nat_via_fin_equiv l)
          (pair_to_nat_via_fin_equiv b))) ↔
      ((multivariate_ideal_membership.quadradic_density_property fun b => y (multivariate_ideal_membership.fin_fun_equiv_fin_pow g M b) ≠ 0) ∧
        multivariate_ideal_membership.vanishing_implies_product_vanishing ζ (D (g + M)) (T (g + M)) fun b => y (multivariate_ideal_membership.fin_fun_equiv_fin_pow g M b)) ∧
        ∀ L < (N * M) ^ g * (N * M) ^ g, ∀ B < N ^ g * N ^ g, root_of_unity_identity g N M ζ W L B) := by
  obtain ⟨D, hD, null⟩ := multivariate_ideal_membership.computable_degree_bound_for_cone_to_algebraic_v2
  obtain ⟨A, hA, -, group_action_fixed_point_bound⟩ := multivariate_ideal_membership.Cone.cone_integer_matrix_vanishing
  refine ⟨D, fun n => A n * (D n + 1), hD,
    Primrec.nat_mul.to_comp.comp hA (Computable.succ.comp hD),
    fun g N M W y ζ e M₀ z_sub_x_ne_zero hM z hy => ?_⟩
  have := NeZero.mk M₀
  have : NeZero N := ⟨ne_zero_of_dvd_ne_zero M₀ hM⟩
  have val (Ω) (c : pair_of_fin_functions (Fin g) M) :
    gauss_sum_shifted Ω (cast_rat_to_real_pair (scale_lattice_point_rat c)) = eval_quadratic_form_on_lattice M Ω c :=
    congrArg _ (by ext <;> simp [scale_lattice_point, cast_rat_to_real_pair, scale_lattice_point_rat])
  have rule {κ} (infinite_place_coefficient_data : κ ≠ 0) (L B) :
      root_of_unity_identity g N M (e ζ) (fun L B => κ * e (W L B)) L B ↔ root_of_unity_identity g N M ζ W L B := by
    simp only [root_of_unity_identity]
    rw [mul_assoc, mul_left_comm _ κ, mul_right_inj' infinite_place_coefficient_data, ← map_pow, ← map_pow, ← map_mul, ← map_mul,
      e.injective.eq_iff]
  refine ⟨fun ⟨Ω, κ, h, infinite_place_coefficient_data, w⟩ => ?_, fun ⟨⟨conditional_select, primitive_element_with_valuation_control⟩, w⟩ => ?_⟩
  · have col (r : pair_of_fin_functions (Fin g) M) :
      eval_quadratic_form_on_lattice M Ω r = κ * e (W (weighted_sum_combination (N * M) g (digit_extraction_high M g (pair_to_nat_via_fin_equiv r))
        (digit_extraction_low M g (pair_to_nat_via_fin_equiv r))) 0) := by
      have le := Nat.le_mul_of_pos_left M (NeZero.pos N)
      have := w (fun i => (r.1 i).castLE le, fun i => (r.2 i).castLE le) 0
      beta_reduce at this
      rw [equals_matrix_quadratic_forms h, gauss_kernel_twist,
        show scale_lattice_point (0 : pair_of_fin_functions (Fin g) N) = 0 by
          ext <;> simp [scale_lattice_point], ← pair_encoding_uniqueness (s := N * M)
        (fun i => (r.1 i).castLE le, fun i => (r.2 i).castLE le) (pair_component_recovery r),
        ← pair_encoding_uniqueness (f := 0) (f' := 0) 0 (by simp)] at this
      refine (congrArg (gauss_sum_shifted Ω) (canonical_rep_formula r)).trans
        (.trans (b := gauss_sum_shifted Ω (scaled_lattice_vector_matrix_quadratic_forms_3 M (pair_nat_to_int_cast (m := N * M)
        (fun i => (r.1 i).castLE le, fun i => (r.2 i).castLE le)))) rfl ?_)
      simpa [symplectic_form_gaussian_sum_identities, weighted_sum_combination, complex_exponential_factor] using this
    have v (r : pair_of_fin_functions (Fin g) M) :
      gauss_sum_shifted Ω (cast_rat_to_real_pair (scale_lattice_point_rat r)) = κ * e (y (multivariate_ideal_membership.fin_fun_equiv_fin_pow g M r)) := by
      rw [val, hy _ (multivariate_ideal_membership.fin_fun_equiv_fin_pow g M r).2]
      exact col r
    refine ⟨⟨fun b => (multivariate_ideal_membership.Cone.nonvanishing_of_matrix_evaluation (z_sub_x_ne_zero.trans hM) M₀ h b).imp fun c o =>
      ⟨o.1, fun q => o.2 (by rw [v, q, map_zero, mul_zero])⟩, fun l le x hx => ?_⟩, fun L hL B hB =>
        ?_⟩
    · have := group_action_fixed_point_bound g M l (.trans (by decide) (z_sub_x_ne_zero.trans hM)) M₀ (fun m => e (x m)) (fun P lt => by
        simpa only [← z, multivariate_ideal_membership.theta_sum_with_matrix, map_zpow₀, map_sum, map_mul, map_zero] using congrArg e
          (hx P (Nat.cast_le.2
          (lt.le.trans (Nat.mul_le_mul_left _ (Nat.succ_le_succ le)))))) Ω h
      simp only [multivariate_ideal_membership.Cone.cone_gaussian_eval, v, Finset.prod_mul_distrib, mul_left_comm _ (∏ _ : Fin l, κ),
        ← Finset.mul_sum, ← map_prod,
        ← map_mul, ← map_sum] at this
      exact (map_eq_zero e).1 ((mul_eq_zero.1 this).resolve_left
        (Finset.prod_ne_zero_iff.2 fun _ _ => infinite_place_coefficient_data))
    · obtain ⟨l, hl⟩ := (multivariate_ideal_membership.fin_fun_equiv_fin_pow g (N * M)).surjective ⟨L, hL⟩
      obtain ⟨b, hb⟩ := (multivariate_ideal_membership.fin_fun_equiv_fin_pow g N).surjective ⟨B, hB⟩
      obtain rfl : pair_to_nat_via_fin_equiv l = L := congrArg Fin.val hl
      obtain rfl : pair_to_nat_via_fin_equiv b = B := congrArg Fin.val hb
      exact (rule infinite_place_coefficient_data _ _).1 (z ▸ (matrix_sum_equivalence hM h col l b).2 (w l b))
  obtain ⟨κ, Ω, infinite_place_coefficient_data, h, v⟩ :=
    null g M algebraic_closure_Q_galois_scheme_definitions e ζ z (z_sub_x_ne_zero.trans hM) M₀ _ conditional_select fun l le x hx => primitive_element_with_valuation_control l le x fun P _ => hx P le_top
  exact ⟨Ω, κ, h, infinite_place_coefficient_data, fun l b => (matrix_sum_equivalence (W := fun L B => κ * e (W L B)) hM h (fun r =>
    (val Ω r).symm.trans
    ((v r).trans (congrArg (κ * e ·) (hy _ (multivariate_ideal_membership.fin_fun_equiv_fin_pow g M r).2)))) l b).1 (z ▸ (rule infinite_place_coefficient_data _ _).2
      (w _ (multivariate_ideal_membership.fin_fun_equiv_fin_pow g _ l).2 _ (multivariate_ideal_membership.fin_fun_equiv_fin_pow g _ b).2))⟩

theorem table_represents.lattice_basis_decomposition {ζ : algebraic_closure_Q_galois_scheme_definitions} {g N M : ℕ} {w : pair_of_fin_functions (Fin g) (N * M) →
    pair_of_fin_functions (Fin g) N → algebraic_closure_Q_galois_scheme_definitions}
    (h : table_represents ζ (M := M) w) (M₀ : M ≠ 0) (z_sub_x_ne_zero : 8 ∣ N) (hM : N ∣ M) {e : algebraic_closure_Q_galois_scheme_definitions →+* ℂ}
      (he : e ζ = complex_exponential_factor (1 / M ^ 2)) :
    ∃ (Ω : _) (κ : ℂ), valid_kahler_potential Ω ∧ κ ≠ 0 ∧ ∀ l b,
      lift_to_away_den N Ω (scaled_lattice_vector_matrix_quadratic_forms_3 M (pair_nat_to_int_cast l)) b = κ * e (w l b) := by
  obtain ⟨D, T, -, -, key⟩ := computable_reduction_main
  obtain ⟨e', Ω, κ, coroot_commutes_with_other_e, k⟩ := h
  have inj (s : ℕ) : Function.Injective (pair_to_nat_via_fin_equiv : pair_of_fin_functions (Fin g) s → ℕ) :=
    Fin.val_injective.comp (multivariate_ideal_membership.fin_fun_equiv_fin_pow g s).injective
  obtain ⟨W, hW⟩ :
    ∃ W : ℕ → ℕ → algebraic_closure_Q_galois_scheme_definitions, ∀ l b, w l b = W (pair_to_nat_via_fin_equiv l) (pair_to_nat_via_fin_equiv b) :=
    ⟨Function.extend pair_to_nat_via_fin_equiv (fun l => Function.extend pair_to_nat_via_fin_equiv (w l) 0) 0,
      fun l b => by
      rw [(inj _).extend_apply, (inj _).extend_apply]⟩
  simp only [hW] at k ⊢
  exact (key g N M W _ ζ e M₀ z_sub_x_ne_zero hM he fun _ _ =>
    rfl).2 ((key g N M W _ ζ e' M₀ z_sub_x_ne_zero hM coroot_commutes_with_other_e fun _ _ => rfl).1 ⟨Ω, κ, k⟩)

end matrix_quadratic_forms

end
