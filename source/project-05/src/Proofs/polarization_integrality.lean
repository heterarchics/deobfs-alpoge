import Proofs.abelian_galois_lift
import Proofs.block_diag_submatrix_construction
import Proofs.theta_lattice_fderiv

section

open multivariate_polynomial_homogeneous.galois_scheme_definitions multivariate_polynomial_homogeneous.gaussian_sum_identities
namespace matrix_quadratic_forms

open Matrix

variable {κ : Type} [Fintype κ] [DecidableEq κ] {j : Matrix κ κ ℝ} {E e : Matrix κ κ ℤ}
    {N t k g : ℕ}

def integer_centralizer_subring (j : Matrix κ κ ℝ) : Subring (Matrix κ κ ℤ) :=
  (Subring.centralizer {j}).comap (Int.castRingHom ℝ).mapMatrix

structure valid_polarization_structure (j : Matrix κ κ ℝ) (E : Matrix κ κ ℤ) : Prop where
  square : j * j = -1
  alternating : Eᵀ = -E
  positive : (jᵀ * E.map ((↑) : ℤ → ℝ)).PosDef
  det_is_unit : IsUnit E.det

noncomputable def twisted_trace_form (E T : Matrix κ κ ℤ) : ℤ := (T * (E⁻¹ * Tᵀ * E)).trace

def congruence_diagonalization_property (j : Matrix κ κ ℝ) (N : ℕ) : Prop :=
  ∀ F : Fin (N + 1) → Matrix κ κ ℤ, (∀ i, valid_polarization_structure j (F i)) →
  ∃ a b, a ≠ b ∧ ∃ U ∈ integer_centralizer_subring j, Uᵀ * F a * U = F b

def additive_closure_bound_property (j : Matrix κ κ ℝ) (E : Matrix κ κ ℤ) (t : ℕ) : Prop :=
  ∀ T ∈ integer_centralizer_subring j, ∃ n : ℕ, n ≠ 0 ∧
  n • T ∈ AddSubgroup.closure {S | S ∈ integer_centralizer_subring j ∧ twisted_trace_form E S ≤ t}

def skew_symmetric_integrality_property (j : Matrix κ κ ℝ) (e : Matrix κ κ ℤ) (k : ℕ) : Prop :=
  ∃ G : Matrix κ κ ℤ, Gᵀ = -G ∧ G * e = G ∧
  (jᵀ * G.map ((↑) : ℤ → ℝ)).PosSemidef ∧ ∀ (x : κ → ℝ) (y : κ → ℤ), G.map (↑) *ᵥ x = (↑) ∘ y →
    ∃ z : κ → ℤ, k • e.map (↑) *ᵥ x = (↑) ∘ z

def box_substitution_identities : Prop :=
  ∃ H : ℕ → ℕ, Computable H ∧ ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (j : Matrix κ κ ℝ) E t,
  Fintype.card κ ≤ t → valid_polarization_structure j E → additive_closure_bound_property j E t → ∀ e ∈ integer_centralizer_subring j, e * e = e →
    skew_symmetric_integrality_property j e (H t).factorial

abbrev extend_matrix_with_unit_column (Ω : Matrix (Fin g) (Fin g) ℂ) : Matrix (Fin g) (Fin g ⊕ Fin g) ℂ :=
  fromCols Ω 1

def complex_structure_property (P : Matrix (Fin g) κ ℂ) (j : Matrix κ κ ℝ) : Prop :=
  P * j.map ((↑) : ℝ → ℂ) = Complex.I • P ∧ Function.Bijective fun x : κ → ℝ => P *ᵥ fun i =>
    (x i : ℂ)

def lattice_scaling_property (Λ : AddSubgroup (Fin g → ℂ)) (k : ℕ) : Prop :=
  ∃ Ω N : Matrix (Fin g) (Fin g) ℂ, valid_kahler_potential Ω ∧
  N.det ≠ 0 ∧ (∀ z, N *ᵥ z ∈ Λ → z ∈ lattice_from_matrix_cols Ω) ∧ ∀ z ∈ lattice_from_matrix_cols Ω, k • N *ᵥ z ∈ Λ

def lattice_bijection_property {h : ℕ} (Λ : AddSubgroup (Fin g → ℂ)) (Ω : Matrix (Fin h) (Fin h) ℂ) : Prop :=
  valid_kahler_potential Ω ∧
  ∃ (N : Matrix (Fin h) (Fin g) ℂ) (Q : Matrix (Fin g) (Fin h) ℂ), Q * N = 1 ∧
    (∀ z ∈ lattice_from_matrix_cols Ω, Q *ᵥ z ∈ Λ) ∧ ∀ z, z ∈ Λ ↔ N *ᵥ z ∈ lattice_from_matrix_cols Ω

end matrix_quadratic_forms

end

section

open multivariate_polynomial_homogeneous multivariate_polynomial_homogeneous.proper_integral_group_scheme multivariate_polynomial_homogeneous.galois_scheme_definitions multivariate_polynomial_homogeneous.galois_automorphisms_alg_closure multivariate_polynomial_homogeneous.gaussian_sum_identities multivariate_polynomial_homogeneous.discriminant_bound_number_field
namespace matrix_quadratic_forms

open Matrix Module NumberField

theorem exists_extended_witness_with_invariant {K M : intermediate_field_Q_galois_automorphisms_alg_closure} [NumberField K] [NumberField M] {A : proper_integral_group_object_etale_derivations_galois_spectrum K}
    {e ε g l h}
    {X : shimura_data_gaussian_sum_identities M e ε (Fin g)} {π : rational_pair_type (Fin g) →+ height_one_spectrum_adic A}
      {W : Matrix (Fin h) (Fin h) ℂ} {φ : Fin 8 → _}
    (z : hensel_lift_transcendence.abelian_lift_structure X π W φ l) :
      ∃ ψ : Fin 4 × Fin 8 → _, hensel_lift_transcendence.abelian_lift_structure X π (block_diagonal_submatrix_matrix_quadratic_forms_2 W) ψ l ∧ ∀ γ,
      hensel_lift_transcendence.galois_compatibility_condition_abelian_variety_period_torsor ε π φ γ → hensel_lift_transcendence.galois_compatibility_condition_abelian_variety_period_torsor ε π ψ γ := by
  let q := fin_mul_four_equiv_sigma h
  have rr : ∀ a, restrict_linear_map q.symm (restrict_linear_map q a) = a := restrict_linear_map_section q.symm
  have l₁ : is_linear_period_map (block_diagonal_submatrix_matrix_quadratic_forms_2 W) (blockDiagonal' fun _ : Fin 4 =>
    W) (restrict_linear_map q.symm) := by
    simpa [block_diagonal_submatrix_matrix_quadratic_forms_2, q] using hensel_lift_transcendence.submatrix_equiv_preserves_property_abelian_variety_period_torsor q.symm (block_diagonal_submatrix_matrix_quadratic_forms_2 W)
  have mem : ∀ a ∈ integer_lattice_subgroup _, ∀ k,
    sigma_component_linear_map_gaussian_sum_identities k (restrict_linear_map q.symm a) ∈ integer_lattice_subgroup _ :=
    fun a o => mem_block_subgroup_iff.1 (restrict_preserves_lattice q.symm o)
  refine ⟨fun x => φ x.2 ∘ₗ sigma_component_linear_map_gaussian_sum_identities x.1 ∘ₗ restrict_linear_map q.symm,
    ⟨z.sc_iterate_predicate, submatrix_preserves_property_gaussian_sum_identities_2 q (block_diagonal_orthogonal fun _ => z.sg),
    ⟨fun x => omega_intertwining_composition
    (omega_intertwining_composition l₁ (block_diagonal_intertwines_projection x.1)) (z.iso.lin x.2), fun a b => ?_,
      z.iso.3, fun x a o => z.iso.4 _ _ (mem a o _)⟩,
    fun x => ?_, fun a o => ?_, fun a o x => z.up _ (mem a o _) _⟩, fun γ ⟨f, c, c0, k⟩ =>
      ⟨f, c, c0, fun N U d u => ?_⟩⟩
  · rw [Fintype.sum_prod_type, ← restrict_preserves_bilinear_form q.symm a b,
      inner_product_sigma_decomp]
    exact Finset.sum_congr rfl fun k _ => z.iso.2 _ _
  · choose a ha using fun k => z.surjective_cover fun i => x (k, i)
    exact ⟨restrict_linear_map q (sigma_component_pair_construction a), fun y =>
      (congrArg (fun b => φ y.2 (sigma_component_linear_map_gaussian_sum_identities y.1 b)) (rr _)).trans (ha y.1 y.2)⟩
  · simpa only [restrict_linear_map_section] using restrict_preserves_lattice q
      (mem_block_subgroup_iff.2 fun k =>
      z.low (sigma_component_linear_map_gaussian_sum_identities k (restrict_linear_map q.symm a)) fun i => o (k, i))
  obtain ⟨U', u₁, sum_problem_instance_parameters⟩ := k N U d u
  refine ⟨restrict_linear_map q ∘ₗ block_linear_map_gaussian_sum_identities (fun _ => U') ∘ₗ restrict_linear_map q.symm, fun x a => ?_,
    fun a o => ?_⟩
  · simp only [LinearMap.comp_apply, rr, linear_map_commutes_with_projection_gaussian_sum_identities, u₁]
  · have := restrict_preserves_lattice q ((mem_block_subgroup_iff (a := block_linear_map_gaussian_sum_identities (fun _ =>
      U') (restrict_linear_map q.symm a) - restrict_linear_map q.symm a)).2 fun k => by
      rw [map_sub, linear_map_commutes_with_projection_gaussian_sum_identities]
      exact sum_problem_instance_parameters _ (by simpa only [map_nsmul] using mem _ o k))
    rwa [map_sub, restrict_linear_map_section] at this

theorem bound_integer_abs_via_log_inequality {a b : ℤ} {d n τ : ℕ} {s : ℝ} (h : d ≤ n ∧
    a.natAbs ≤ n) (hs : s ≤ d * n.factorial)
    (k : Real.log |(b : ℝ)| ≤ τ * (s + Real.log |(a : ℝ)| + 1)) :
      b.natAbs ≤ 3 ^ (τ * (n * n.factorial + n + 1)) := by
  have d₁ : Real.log |(a : ℝ)| ≤ n := (Real.log_le_self (abs_nonneg _)).trans (by
    rw [← Int.cast_abs, ← Nat.cast_natAbs]
    exact_mod_cast h.2)
  have d₂ : (d : ℝ) ≤ n := Nat.cast_le.2 h.1
  have := Real.le_exp_of_log_le (k.trans (show _ ≤ ((τ * (n * n.factorial + n + 1) : ℕ) : ℝ) by
    push_cast
    gcongr
    exact hs.trans (by gcongr)))
  rw [← Real.exp_one_pow, ← Int.cast_abs, ← Nat.cast_natAbs] at this
  exact_mod_cast this.trans (pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le _)

end matrix_quadratic_forms

end
