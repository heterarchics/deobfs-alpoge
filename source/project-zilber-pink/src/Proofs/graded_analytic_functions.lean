import Proofs.integral_closure_analytic
import Proofs.galois_vanishing_transfer
import Proofs.lie_adjugation_intertwining_2

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.analytic_functions_and_graded_rings
open Matrix MvPolynomial Classical
open frobenius_lift_framework (integrated map_int_to_rat is_clearable_by_scaling Eqv)
open W (integrality_conditions_main theta_functoriality irreducibility_and_nonzero embedding_data_automorphic_transfer_framework definable_by_bounded_degree_polynomials refined_local_solution_data cartan_matrix_condition taylor_determinant prime_span_is_prime derivation_as_end nonvanishing_up_to_scalar structure_ambient_group_axioms)
open lie_adjugation_intertwining (compatible_embedding_structure modular_form_transforms filtration_pair support_function_maximizer_membership covering_by_dependence)

section
variable (D : data_bundle_almost_complex_lattice_automorphic) (M w : ℕ)
abbrev var_index_type := Fin (derivation_as_end D + 1)
def special_element_condition_special_element_closure_congruence (s : vec_2 D.n ℝ → var_index_type D → ℂ) (𝔇 : MvPolynomial (var_index_type D) ℂ) (β : Fin (derivation_as_end D) → vec_2 D.n ℂ) (h : vec_2 D.n ℝ → ℂ) : Prop := cartan_matrix_condition D β ∧
  (∃ m, D.symplectic_change_of_basis M m h ∧ m + (w * (derivation_as_end D + 1) + 1) = w * 𝔇.totalDegree) ∧ ∀ y ∈ D.X, eval (s y) 𝔇 = h y * taylor_determinant D β s y
def hat (k : ℕ) (f : vec_2 D.n ℝ → ℂ) : D.X × ℂ → ℂ := fun p => p.2 ^ k * f p.1
def PerfectoidData : Subalgebra ℂ (D.X × ℂ → ℂ) := Algebra.adjoin ℂ {g | ∃ k f, D.symplectic_change_of_basis M (w * k) f ∧ g = hat D k f}
variable {D}
def upper_triangle_function (Γ : Subgroup (gl_int D.n)) (k : ℕ) : Submodule ℂ (PerfectoidData D M w) := .span ℂ {r | ∃ f, modular_form_transforms D Γ (w * k) f ∧ r.1 = hat D k f}
variable {M w}
def evaluation_equivariance (y : D.X) (t : ℂ) : PerfectoidData D M w →ₐ[ℂ] ℂ := (Pi.evalAlgHom ℂ _ (y, t)).comp (PerfectoidData D M w).val
def of_Over_pair (r : PerfectoidData D M w) (y : vec_2 D.n ℝ) : ℂ := if h : y ∈ D.X then r.1 (⟨y, h⟩, 1) else 0
def subring_def (y : D.X) (j : ℕ) : Ideal (PerfectoidData D M w) := .span {r | integrated D (of_Over_pair r) y j}
def commutator_x (β : Fin (derivation_as_end D) → vec_2 D.n ℂ) (s : vec_2 D.n ℝ → var_index_type D → ℂ) (i : var_index_type D) (k : ℕ) (f : vec_2 D.n ℝ → ℂ) (y : vec_2 D.n ℝ) : ℂ :=
  ((Matrix.of fun j => (Fin.cons (s y j) fun a => prime_span_is_prime D (β a) (s · j) y : var_index_type D → ℂ)).updateRow i
    (Fin.cons (k * f y) fun a => prime_span_is_prime D (β a) f y)).det
end
variable (S : zeta_measure_structure)
structure matrix_inverse_data (D : data_bundle_almost_complex_lattice_automorphic) (Γ : Subgroup (gl_int D.n)) (M w : ℕ) (Ξ : Finset (vec_2 D.n ℝ)) (Y : ℝ) (s : vec_2 D.n ℝ → var_index_type D → ℂ)
    (𝔇 : MvPolynomial (var_index_type D) ℂ) (β : Fin (derivation_as_end D) → vec_2 D.n ℂ) (h : vec_2 D.n ℝ → ℂ) : Prop where
  emb : ∃ (r Δ : ℕ) (z : _ → Fin r → ℂ), Δ ≤ Y ∧ embedding_data_automorphic_transfer_framework D 3 w z Δ ∧ definable_by_bounded_degree_polynomials D 3 w ((S.C D).θ 3) z ∧ refined_local_solution_data D z Ξ Y s 𝔇
  growth_rate_existence : special_element_condition_special_element_closure_congruence D 3 w s 𝔇 β h
  tag_of : filtration_pair D Γ M ∧ Real.log M ≤ Y ∧ 2 ≤ Y ∧ ↑Ξ ⊆ D.X ∧ ∃ b ∈ Ξ, nonvanishing_up_to_scalar Y (s b)
def schmidt_subspace_conditions {D : data_bundle_almost_complex_lattice_automorphic} {M w : ℕ} (s : vec_2 D.n ℝ → var_index_type D → ℂ) (β : Fin (derivation_as_end D) → vec_2 D.n ℂ) (h : vec_2 D.n ℝ → ℂ) (x : var_index_type D → PerfectoidData D M w)
    (δ : var_index_type D → Derivation ℂ (PerfectoidData D M w) (PerfectoidData D M w)) : Prop := ∀ i, (x i).1 = hat D 1 (s · i) ∧
  ∀ k, ∀ r ∈ upper_triangle_function M w (D.tag_of M) k, ∀ y ∈ D.X, of_Over_pair (δ i r) y = h y * commutator_x β s i k (of_Over_pair r) y
def inductive_statement (P : ℕ → ∀ (D : data_bundle_almost_complex_lattice_automorphic) (_ : Subgroup (gl_int D.n)) (M w : ℕ), ℝ → MvPolynomial (var_index_type D) ℂ → (var_index_type D → PerfectoidData D M w) →
    (var_index_type D → Derivation ℂ (PerfectoidData D M w) (PerfectoidData D M w)) → Prop) : Prop := ∀ n, ∃ c, ∀ (D : data_bundle_almost_complex_lattice_automorphic) Γ M w Ξ Y s 𝔇 β h x δ, D.n ≤ n →
  matrix_inverse_data S D Γ M w Ξ Y s 𝔇 β h → schmidt_subspace_conditions s β h x δ → auxiliary_structure_analytic_functions_and_graded_rings (upper_triangle_function M w Γ) x δ 𝔇 (𝔇.totalDegree - 1) → P c D Γ M w Y 𝔇 x δ

def algebraic_properties : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) M w, IsDomain (PerfectoidData D M w) ∧ (∀ r : PerfectoidData D M w, of_Over_pair r ∈ D.tempered_analytic_functions) ∧ ⨆ k, upper_triangle_function M w (D.tag_of M) k = ⊤ ∧
  (∀ (s : Finset ℕ) (v : ℕ → PerfectoidData D M w), (∀ k, v k ∈ upper_triangle_function M w (D.tag_of M) k) → ∑ k ∈ s, v k = 0 → ∀ k ∈ s, v k = 0) ∧
  ∀ Γ ≤ D.tag_of 3, ∀ k r, r ∈ upper_triangle_function M w Γ k ↔ modular_form_transforms D Γ (w * k) (of_Over_pair r) ∧ r.1 = hat D k (of_Over_pair r)
def derivative_properties : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) β, cartan_matrix_condition D β → (∀ a f g (c : ℂ), D.smooth_decay_condition f → D.smooth_decay_condition g → D.smooth_decay_condition (prime_span_is_prime D (β a) f) ∧ ∀ y ∈ D.X,
    prime_span_is_prime D (β a) (f * g) y = f y * prime_span_is_prime D (β a) g y + g y * prime_span_is_prime D (β a) f y ∧ ∀ u, Set.EqOn u (c • f + g) D.X →
      prime_span_is_prime D (β a) u y = c * prime_span_is_prime D (β a) f y + prime_span_is_prime D (β a) g y) ∧ ∀ Γ ≤ D.tag_of 3, ∀ w k s f i, (∀ j, modular_form_transforms D Γ w (s · j)) →
    modular_form_transforms D Γ (w * k) f → modular_form_transforms D Γ (w * (k + derivation_as_end D) + 1) (commutator_x β s i k f)
def existence_claim : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) Γ M w Ξ Y s 𝔇 β h, matrix_inverse_data S D Γ M w Ξ Y s 𝔇 β h →
  ∃ x δ, schmidt_subspace_conditions s β h x δ ∧ auxiliary_structure_analytic_functions_and_graded_rings (upper_triangle_function M w Γ) x δ 𝔇 (𝔇.totalDegree - 1)
def vanishing_characterization_analytic_functions_and_graded_rings : Prop := ∀ D : data_bundle_almost_complex_lattice_automorphic, (∀ β f, cartan_matrix_condition D β → D.smooth_decay_condition f → ∀ y ∈ D.X, integrated D f y 0 ∧ ∀ j,
    integrated D f y (j + 1) ↔ f y = 0 ∧ ∀ a, integrated D (prime_span_is_prime D (β a) f) y j) ∧ (∀ f, D.smooth_decay_condition f → ∀ y ∈ D.X, (∀ j, integrated D f y j) → ∀ x ∈ D.X, f x = 0) ∧
  ∀ Γ ≤ D.tag_of 3, ∀ k f, modular_form_transforms D Γ k f → ∀ γ ∈ Γ, ∀ y ∈ D.X, ∀ j, integrated D f (multiplicative_action_instance γ y) j ↔ integrated D f y j
def auxiliary_condition_a : Prop := inductive_statement S fun _ D Γ M w _ 𝔇 x δ => valuation_order_structure (upper_triangle_function M w Γ) x δ 𝔇 evaluation_equivariance subring_def ∧ ∀ (r : PerfectoidData D M w) y j, r ∈ subring_def y j ↔ integrated D (of_Over_pair r) y j
def auxiliary_condition_b : Prop := inductive_statement S fun _ D Γ M w _ 𝔇 x δ => ∀ U y₀, D.compatible_tau_lie U y₀ → (∃ y ∈ D.shifted_set U y₀, of_Over_pair (aeval x 𝔇) y ≠ 0) →
  ∃ J : Finset (var_index_type D), J.card + D.product_height U y₀ ≤ derivation_as_end D ∧ ∀ k, ∀ g ∈ upper_triangle_function M w Γ k, (∀ y ∈ D.shifted_set U y₀, of_Over_pair g y = 0 ∧ ∀ i ∈ J, of_Over_pair (δ i g) y = 0) →
    ∀ i, ∀ y ∈ D.shifted_set U y₀, of_Over_pair (δ i g) y = 0
def auxiliary_condition_c : Prop := inductive_statement S fun c D Γ M w Y _ x _ => ∃ Δ : ℕ, Δ ≤ Y ^ c ∧ delta_nu_condition (upper_triangle_function M w Γ) x Δ (Δ * M ^ D.n ^ 2)
def hypothesis_pairwise : Prop := inductive_statement S fun _ _ Γ M w _ _ x _ => ∃ q, 0 < q ∧ ∀ k, q ∣ k →
  upper_triangle_function M w Γ k ≤ Submodule.span ℂ {r ∈ upper_triangle_function M w Γ k | integral_matrix x bounded_degree_at_power r}
def auxiliary_condition_e : Prop := ∀ n, ∃ c : ℕ, ∀ (D : data_bundle_almost_complex_lattice_automorphic) Γ M w Ξ Y s 𝔇 β h, D.n ≤ n → matrix_inverse_data S D Γ M w Ξ Y s 𝔇 β h → ∀ orthogonal_pair_4 ⊆ Ξ, ∀ d : ℕ, covering_by_dependence D Γ orthogonal_pair_4 d →
  ∀ k j : ℕ, ∃ (ρ : ℕ) (Λ : PerfectoidData D M w →ₗ[ℂ] Fin ρ → ℂ), (ρ : ℝ) ≤ d * (k + j + 1) ^ derivation_as_end D * Y ^ c ∧
    ∀ r ∈ upper_triangle_function M w Γ k, Λ r = 0 → ∀ b ∈ orthogonal_pair_4, integrated D (of_Over_pair r) b j

def auxiliary_condition_f : Prop := ∀ n, ∃ c : ℕ, ∀ (D : data_bundle_almost_complex_lattice_automorphic) Γ M w Ξ Y s 𝔇 β h, D.n ≤ n → matrix_inverse_data S D Γ M w Ξ Y s 𝔇 β h → ∀ orthogonal_pair_4 ⊆ Ξ,
  ∀ (h_function : Finset (vec_2 D.n ℝ)) (d Z R m k₀ : ℕ), (∀ b ∈ orthogonal_pair_4, nonvanishing_up_to_scalar Y (s b)) → covering_by_dependence D Γ orthogonal_pair_4 d → d * (Y + Z + m) ^ c < R → ∃ k : ℕ, k₀ < k ∧ ∃ F,
    modular_form_transforms D Γ (w * k) F ∧ (∀ b ∈ orthogonal_pair_4, integrated D F b (m * k)) ∧
    (∀ h_dense_subspace : Finset _, ↑h_dense_subspace ⊆ jet_universe_contains_special_set Γ h_function → R ≤ h_dense_subspace.card → support_function_maximizer_membership D Γ Z h_dense_subspace → ∃ b ∈ h_dense_subspace, ¬ integrated D F b (w * k)) ∧
    (∀ j : ℕ, ∀ T ⊆ Ξ, (∀ b ∈ T, ¬ integrated D F b j) → ∃ (k' : ℕ) (G : _), k' ≤ (k + j) * Y ∧ modular_form_transforms D Γ (w * k') G ∧
      structure_ambient_group_axioms D.X ((k + j) * Y ^ c) k' G s ∧ (∀ b ∈ T, G b ≠ 0) ∧ ∀ y ∈ D.X, ∀ i, integrated D F y (i + j) → integrated D G y i) ∧
    ((∃ y ∈ D.X, F y ≠ 0) → ∃ (j : ℕ) (G : _), j ≤ (Y * M) ^ c ∧ D.symplectic_change_of_basis 3 j G ∧ (∃ y ∈ D.X, G y ≠ 0) ∧
      ∀ b ∈ Ξ, integrated D F b k → G b = 0)
def main_hypothesis_bundle_analytic_functions_and_graded_rings : Prop := sc_algebraic_structure_property → transcendence_and_height_property → existence_of_growth_bound_data_analytic_functions_and_graded_rings → congruence_entry_bound → fourier_decomposition_existence → homogeneous_vanishing_condition → algebraic_properties → existence_claim S → vanishing_characterization_analytic_functions_and_graded_rings → auxiliary_condition_a S → auxiliary_condition_c S → hypothesis_pairwise S → auxiliary_condition_e S → schwarz_vanishing_approximation.dimension_bound_statement → auxiliary_condition_f S
def compatibility_condition_analytic_functions_and_graded_rings : Prop := ∀ (D₀ D : data_bundle_almost_complex_lattice_automorphic) n X Γ M (A : Finset (compatible_embedding_structure D₀ D)), irreducibility_and_nonzero D₀ → lie_adjugation_intertwining.auxiliary_large_condition Γ M A n X → ∀ α ∈ A,
  (∀ γ₀ ∈ D₀.tag_of (M ^ 3), ∃ γ ∈ D.tag_of M, α * map_int_to_rat γ₀.1 = map_int_to_rat γ.1 * α) ∧
    ∀ p E, p.Prime → M.Coprime p → ∀ g₀ ∈ schwarz_vanishing_approximation.compatible_subring_structure D₀ p E (M ^ 3), ∃ g ∈ schwarz_vanishing_approximation.compatible_subring_structure D p E M, α * g₀ = g * α
def construction_condition : Prop := ∀ D₀, matrix_determinant_diophantine_approximation.exists_good_decomposition_basis_existence_decomposition D₀ → schwarz_vanishing_approximation.polynomial_data_structure (S.C D₀) → ∀ n, ∃ c : ℕ, ∀ D ι (X : ℕ), irreducibility_and_nonzero D → D.n ≤ n → theta_functoriality D₀ D ι X X →
  ∃ (r w : ℕ) (z : vec_2 D.n ℝ → Fin r → ℂ), embedding_data_automorphic_transfer_framework D 3 w z ((X + 2) ^ c) ∧ definable_by_bounded_degree_polynomials D 3 w ((S.C D).θ 3) z ∧
    (∀ Ξ : Finset _, ↑Ξ ⊆ D.X → ∃ s 𝔇 β h, refined_local_solution_data D z Ξ ((X + Real.log (1 + Ξ.card) + 2) ^ c) s 𝔇 ∧ special_element_condition_special_element_closure_congruence D 3 w s 𝔇 β h) ∧
    ∃ w₁ w₂ : ℕ, w₁ + w₂ ≤ (X + 2) ^ c ∧ ∀ (N : ℕ) α, theta_functoriality D₀ D α N X → (∀ i k, (α i k).den ∣ N) → 0 < N →
      schwarz_vanishing_approximation.rho_structure ((S.C D₀).θ 3) z α w₁ w₂ ((X + Real.log N + 2) ^ c)
def main_hypothesis_bundle_2_analytic_functions_and_graded_rings : Prop := construction_condition S → auxiliary_condition_f S → compatibility_condition_analytic_functions_and_graded_rings → vanishing_characterization_analytic_functions_and_graded_rings → schwarz_vanishing_approximation.rational_pullback_bounds_axioms → schwarz_vanishing_approximation.main_vanishing_bound_prop S → schwarz_vanishing_approximation.list_extension_existence → matrix_determinant_diophantine_approximation.algebraic_closure → lie_adjugation_intertwining.prop_step_bound_20_to_40 S
def main_hypothesis_bundle_3_analytic_functions_and_graded_rings : Prop := construction_condition S → auxiliary_condition_f S → compatibility_condition_analytic_functions_and_graded_rings → vanishing_characterization_analytic_functions_and_graded_rings → schwarz_vanishing_approximation.rational_pullback_bounds_axioms → schwarz_vanishing_approximation.main_vanishing_bound_prop S → schwarz_vanishing_approximation.list_extension_existence → matrix_determinant_diophantine_approximation.algebraic_closure → lie_adjugation_intertwining.modular_forms_axiom → lie_adjugation_intertwining.main_counting_bound_lie_adjugation_intertwining S

end almost_complex_lattice_automorphic.analytic_functions_and_graded_rings
