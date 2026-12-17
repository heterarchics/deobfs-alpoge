import Proofs.almost_complex_structure

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic
open almost_complex_lattice_automorphic MvPolynomial

def iterated_power_tower_bounded_height_finiteness : ℕ → ℕ → ℕ
  | 0, x => x
  | k + 1, x => 2 ^ iterated_power_tower_bounded_height_finiteness k x

variable {n : ℕ} (L : structure_alt_jac n) (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ))

def choice_admissibility (s : ℕ) : Prop := n ≤ s ∧ ∀ i j k, |L.c i j k| ≤ s

def witt_eval2_map_commute (s : ℕ) : Prop := (∀ γ ∈ Γ, preserves_structure L J₀ γ) ∧
  ∃ T : Finset (GL (Fin n) ℤ), T.card ≤ s ∧ ∀ γ, preserves_structure L J₀ γ → ∃ t ∈ T, t⁻¹ * γ ∈ Γ

def supported_on_finset (W Z : Set (Fin n → ℝ)) : Prop := Maximal (fun Y => is_irreducible_component_irreducible_component_dimension_3 L J₀ Γ Y ∧ Y ⊆ Z) W

def main_sieve_estimate (δ : ℕ) (V : Set (Fin n → ℝ)) : Prop :=
  ∃ T : Set (dual_basis_structure_galois_valuation_descent L J₀ → ℂ), (∀ f ∈ T, ∃ k ≤ δ, periodicity_data L J₀ Γ k f) ∧
    V = {J ∈ affine_set L J₀ | ∀ f ∈ T, ∀ B, matrix_submodule_retraction L J₀ J B → f B = 0}

def bounded_finiteness_property_approximation_growth_bounds (C : ℕ → ℕ) : Prop := ∀ V, ring_like_structure_on_relation L J₀ Γ V → (∃ δ, main_sieve_estimate L J₀ Γ δ V) ∧ ∀ δ, main_sieve_estimate L J₀ Γ δ V →
  {W | is_maximal_irreducible_in L J₀ Γ V W}.Finite ∧ {W | is_maximal_irreducible_in L J₀ Γ V W}.ncard ≤ C δ ∧
    ∀ W, is_maximal_irreducible_in L J₀ Γ V W → ∃ Z, main_sieve_estimate L J₀ Γ (C δ) Z ∧ supported_on_finset L J₀ Γ W Z

def tag_of (M : ℕ) : Subgroup (GL (Fin n) ℤ) :=
  Subgroup.closure {γ | preserves_structure L J₀ γ ∧ ∀ i j, (M : ℤ) ∣ (γ.1 - 1) i j}

def poly_bound_inductive {κ : Type} (R : ℕ) (P : MvPolynomial κ ℤ) : Prop := P.totalDegree ≤ R ∧ ∀ m, |P.coeff m| ≤ R

variable {r : ℕ} (θ : Fin r → dual_basis_structure_galois_valuation_descent L J₀ → ℂ)

def span_set (W : Set (Fin n → ℝ)) : Set (Fin r → ℂ) :=
  {x | ∃ J ∈ W, ∃ B, matrix_submodule_retraction L J₀ J B ∧ ∃ s : ℂ, s ≠ 0 ∧ x = fun i => s * θ i B}

structure cone_data_transcendence_cone_existence (M R : ℕ) (ζ : ℂ) : Prop where
  card : r ≤ R
  form : ∃ k, 0 < k ∧ k ≤ R ∧ (∀ i, periodicity_data L J₀ (tag_of L J₀ M) k (θ i)) ∧
    ∀ j f, periodicity_data L J₀ (tag_of L J₀ M) (k * j) f → ∀ x ∈ span_set L J₀ θ (affine_set L J₀), ∃ (e : ℕ) (P Q : MvPolynomial (Fin r) ℂ),
      P.IsHomogeneous (e + j) ∧ Q.IsHomogeneous e ∧ eval x Q ≠ 0 ∧
        ∀ J B, matrix_submodule_retraction L J₀ J B → f B * eval (θ · B) Q = eval (θ · B) P
  ne : 0 ∉ span_set L J₀ θ (affine_set L J₀)
  sep : ∀ J ∈ affine_set L J₀, ∀ J' ∈ affine_set L J₀, span_set L J₀ θ {J} = span_set L J₀ θ {J'} → ∃ γ ∈ tag_of L J₀ M, J' = H_det_one γ J
  alg : ∃ P : MvPolynomial Unit ℤ, P ≠ 0 ∧ poly_bound_inductive R P ∧ aeval (fun _ => ζ) P = 0
  eqn : ∃ 𝓔 𝓧 : Set (MvPolynomial (Option (Fin r)) ℤ), (∀ P ∈ 𝓔 ∪ 𝓧, poly_bound_inductive R P) ∧ span_set L J₀ θ (affine_set L J₀) =
    {x | (∀ P ∈ 𝓔, aeval (fun o => o.elim ζ x) P = 0) ∧ ∃ P ∈ 𝓧, aeval (fun o => o.elim ζ x) P ≠ 0}

def polynomially_defined_subset (K : Set ℂ) (δ : ℝ) (V : Set (Fin n → ℝ)) : Prop :=
  ∃ 𝒢 : Set (MvPolynomial (Fin r) ℂ), (∀ P ∈ 𝒢, (P.totalDegree : ℝ) ≤ δ ∧ ∀ m, P.coeff m ∈ K) ∧
    V = {J ∈ affine_set L J₀ | ∀ P ∈ 𝒢, ∀ x ∈ span_set L J₀ θ {J}, eval x P = 0}

def graded_finite_generation (D : ℕ) (K : IntermediateField ℚ ℂ) : Prop :=
  ∃ (m : ℕ) (t : Fin m → ℂ) (K₀ : IntermediateField (IntermediateField.adjoin ℚ (Set.range t)) ℂ),
    AlgebraicIndependent ℚ t ∧ FiniteDimensional (IntermediateField.adjoin ℚ (Set.range t)) K₀ ∧
      Module.finrank (IntermediateField.adjoin ℚ (Set.range t)) K₀ ≤ D ∧ K₀.restrictScalars ℚ = K

def lattice_invariant_set (ω : ℝ) (S : Set (Fin n → ℝ)) : Prop :=
  ∃ A : Set (Fin n → ℤ), (∀ a ∈ A, ∀ i, (|a i| : ℝ) ≤ ω) ∧
    let U := Submodule.span ℚ ((fun (a : Fin n → ℤ) i => (a i : ℚ)) '' A)
    (∀ x ∈ U, ∀ y ∈ U, Matrix.mulVec (ad L ℚ x) y ∈ U) ∧ S = {J | ∃ γ ∈ Γ, ∃ J' ∈ h_omega_set L J₀ U, J = H_det_one γ J'}

def minimal_prime_property (K : Set ℂ) (ω ω' : ℝ) (V : Set (Fin n → ℝ)) : Prop :=
  {W | is_maximal_irreducible_in L J₀ Γ V W}.Finite ∧ ({W | is_maximal_irreducible_in L J₀ Γ V W}.ncard : ℝ) ≤ ω ∧
    ∀ W, is_maximal_irreducible_in L J₀ Γ V W → (∃ Z, polynomially_defined_subset L J₀ θ K ω Z ∧ supported_on_finset L J₀ Γ W Z) ∧
      ∃ S, IsLeast {S | schneider_transcendence_height L J₀ Γ S ∧ W ⊆ S} S ∧ lattice_invariant_set L J₀ Γ ω' S

def height_bounded_by (M : ℕ) (ζ : ℂ) (C : ℕ → ℕ → ℕ) (κ : ℕ) : Prop :=
  ∀ Γ : Subgroup (GL (Fin n) ℤ), tag_of L J₀ M ≤ Γ → Γ ≤ tag_of L J₀ 1 → ∀ V, ring_like_structure_on_relation L J₀ Γ V →
    (∃ (δ D : ℕ) (K : IntermediateField ℚ ℂ), graded_finite_generation D K ∧ ζ ∈ K ∧ polynomially_defined_subset L J₀ θ K δ V) ∧
    ∀ (δ D e : ℕ) (K : IntermediateField ℚ ℂ), 0 < e → graded_finite_generation D K → ζ ∈ K → polynomially_defined_subset L J₀ θ K δ V →
      minimal_prime_property L J₀ Γ θ K (C δ e * (D : ℝ) ^ (1 / (e : ℝ))) ((C δ 1 * D : ℝ) ^ κ) V

def sum_lo_sq_times (s : ℕ) : ℕ := ack 20 (s + 9)
def product_finite_type (n κ δ e : ℕ) : ℕ := iterated_power_tower_bounded_height_finiteness (n ^ 2 + 99) (δ + e + κ)

def holds_free_lattice_evaluation (P : ∀ {n : ℕ} (_ : structure_alt_jac n) (_ : Fin n → ℝ) (_ _ : ℕ), Prop) : Prop :=
  ∀ (n : ℕ) (L : structure_alt_jac n) (J₀ : Fin n → ℝ) (M s : ℕ), J₀ ∈ matrix_factorization_consequence L → choice_admissibility L s → 0 < M → 3 ∣ M → M ≤ s → P L J₀ M s

def separating_polynomial_property_bounded_degree_variety_conjectures : Prop := holds_free_lattice_evaluation fun L J₀ M _ => ∃ (R r : ℕ) (θ : Fin r → dual_basis_structure_galois_valuation_descent L J₀ → ℂ), ∃ ζ C κ,
  cone_data_transcendence_cone_existence L J₀ θ M R ζ ∧ height_bounded_by L J₀ θ M ζ C κ
def solution_encoding_type : Prop := holds_free_lattice_evaluation fun {n} L J₀ M _ => ∃ (κ r : ℕ) (θ : Fin r → dual_basis_structure_galois_valuation_descent L J₀ → ℂ), ∃ ζ,
  cone_data_transcendence_cone_existence L J₀ θ M κ ζ ∧ height_bounded_by L J₀ θ M ζ (product_finite_type n κ) κ
def field_jacobian_criterion_main : Prop := holds_free_lattice_evaluation fun {n} L J₀ M s => ∀ (r : ℕ) (θ : Fin r → dual_basis_structure_galois_valuation_descent L J₀ → ℂ) ζ,
  cone_data_transcendence_cone_existence L J₀ θ M s ζ → height_bounded_by L J₀ θ M ζ (product_finite_type n (sum_lo_sq_times s)) (sum_lo_sq_times s)
def existence_of_good_parameters_fast_growing_bounds_algebraic : Prop := holds_free_lattice_evaluation fun L J₀ M s => ∃ (r : ℕ) (θ : Fin r → dual_basis_structure_galois_valuation_descent L J₀ → ℂ), ∃ ζ, cone_data_transcendence_cone_existence L J₀ θ M (sum_lo_sq_times s) ζ
def reduction_axioms : Prop := holds_free_lattice_evaluation fun {n} L J₀ M s => ∃ (r : ℕ) (θ : Fin r → dual_basis_structure_galois_valuation_descent L J₀ → ℂ), ∃ ζ,
  cone_data_transcendence_cone_existence L J₀ θ M (sum_lo_sq_times s) ζ ∧ height_bounded_by L J₀ θ M ζ (product_finite_type n (sum_lo_sq_times (sum_lo_sq_times s))) (sum_lo_sq_times (sum_lo_sq_times s))
def uniform_bounded_finiteness : Prop := ∀ (n : ℕ) (L : structure_alt_jac n) (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ)) (s : ℕ),
  J₀ ∈ matrix_factorization_consequence L → choice_admissibility L s → witt_eval2_map_commute L J₀ Γ s → bounded_finiteness_property_approximation_growth_bounds L J₀ Γ fun δ => ack 22 (δ + s + 1)
def existence_of_bound_fast_growing_bounds_algebraic_3 : Prop := ∀ (n : ℕ) (L : structure_alt_jac n) (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ)),
  J₀ ∈ matrix_factorization_consequence L → galois_scheme_definitions L J₀ Γ → ∃ C, bounded_finiteness_property_approximation_growth_bounds L J₀ Γ C

theorem s_leq_bound_function (s : ℕ) : s ≤ sum_lo_sq_times s := (Nat.le_add_right s 9).trans (lt_ack_right 20 _).le

theorem property_from_good (a : field_jacobian_criterion_main) (b : existence_of_good_parameters_fast_growing_bounds_algebraic) : reduction_axioms := fun n L J₀ M s h₀ h₁ h₂ h₃ h₄ => by
  obtain ⟨r, θ, ζ, h⟩ := b n L J₀ M s h₀ h₁ h₂ h₃ h₄
  exact ⟨r, θ, ζ, h, a n L J₀ M (sum_lo_sq_times s) h₀ ⟨h₁.1.trans (s_leq_bound_function s), fun i j k => (h₁.2 i j k).trans (by exact_mod_cast s_leq_bound_function s)⟩
    h₂ h₃ (h₄.trans (s_leq_bound_function s)) r θ ζ h⟩

end fast_growing_bounds_algebraic
