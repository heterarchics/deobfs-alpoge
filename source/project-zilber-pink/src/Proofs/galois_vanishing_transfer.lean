import Proofs.modular_forms_vanishing

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.schwarz_vanishing_approximation
open Matrix Complex Filter Topology Asymptotics
open frobenius_lift_framework (rule_entry map_int_to_rat is_clearable_by_scaling Eqv OpSubgroupStructure integrated matrix_reduction_relation)
open W (integrality_conditions_main theta_functoriality irreducibility_and_nonzero structure_ambient_group_axioms bounded_integral_element_conjecture_hypothesis_coercions nonvanishing_up_to_scalar Le paired_relation_structure embedding_data_automorphic_transfer_framework definable_by_bounded_degree_polynomials refined_local_solution_data)
open matrix_determinant_diophantine_approximation (exists_good_decomposition_basis_existence_decomposition)
open E (vector_field_and_frame_conditions rep_pair_admissibility)
open lie_adjugation_intertwining (compatible_embedding_structure modular_form_transforms filtration_pair support_function_maximizer_membership valuation_log_growth)
open matrix_quadratic_form_bounds (valid_params_probabilistic_independence_bounds)
open matrix_quadratic_form_bounds.F (algebraic_closure_Q_in_C)

def is_bounded_degree_poly_eval : Prop := ∀ p (v : rule_entry p) (k : vector_field_and_frame_conditions) (ι κ : Type) [Fintype κ] (s : Finset ι) (a : ι → ℂ) (b : ι → κ → ℂ) (w : ℕ)
  (B H T : ℝ), FiniteDimensional ℚ k → 0 ≤ B → 0 ≤ H → (∀ i ∈ s, a i ≠ 0 ∧ Le B w (a i) (b i) ∧ nonvanishing_up_to_scalar H (b i)) →
  (∀ σ : ℂ ≃+* ℂ, (∀ z ∈ k, σ z = z) → ∃ i ∈ s, v.ν (σ (a i)) ≤ (⨆ j, v.ν (σ (b i j))) ^ w * (p : ℝ) ^ (-T)) →
    T ≤ 2 * Module.finrank ℚ k * s.card * (B + w * H)
def Galois_orbit_height_prop : Prop := ∀ (A κ : Type) [Fintype κ] (X : Set A) (k : ℕ) (a : A → ℂ) (b : A → κ → ℂ), W.Int X Set.univ k a b →
  (∀ σ : ℂ ≃+* ℂ, (∀ z ∈ algebraic_closure_Q_in_C, σ z = z) → ∀ x ∈ X, ∃ x' ∈ X, ∃ s : ℂ, σ ∘ b x = s • b x' ∧ σ (a x) = s ^ k * a x') →
    ∃ (d : ℕ) (B : ℝ), 0 < d ∧ structure_ambient_group_axioms X B k (fun x => d * a x) b
def analytic_vanishing_characterization : Prop := (∀ (D : data_bundle_almost_complex_lattice_automorphic) (c : group_action_analytic_solution.chart_data_structure D) f, ∀ v ∈ c.Ω, ∀ m,
    integrated D f (c.pt v) m ↔ (fun w => f (c.pt w)) =O[𝓝 v] fun w => ‖w - v‖ ^ m) ∧
  ∀ N (φ : (Fin N → ℂ) → ℂ) v m, AnalyticAt ℂ φ v → (φ =O[𝓝 v] (fun w => ‖w - v‖ ^ (m + 1)) ↔
    φ v = 0 ∧ ∀ a, (fun w => fderiv ℂ φ w (Pi.single a 1)) =O[𝓝 v] fun w => ‖w - v‖ ^ m)

def forall_D_t_T_o_m_x_R : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) (C : D.galois_descent_data_approximation_admissibility) σ y y' u (N m w : ℕ) (ι : Type) (F F' : ι → vec_2 D.n ℝ → ℂ), 0 < N → 3 ∣ N →
  σ (C.ζ 3) = C.ζ 3 → C.is_Galois_equivariant_pair σ y y' u → (∀ i, D.symplectic_change_of_basis N w (F i) ∧ D.symplectic_change_of_basis N w (F' i)) → (∀ x ∈ D.X, ∃ i, F i x ≠ 0) →
  (∀ x x', C.transfer_relation_at_N σ u N x x' → valid_params_probabilistic_independence_bounds (fun i => σ (F i x)) fun i => F' i x') → ∀ i, integrated D (F i) y m → integrated D (F' i) y' m
def theta_scaling_existence_prop : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) (C : D.galois_descent_data_approximation_admissibility) N k, 0 < N → 3 ∣ N → good_tuple_structure_polynomial_representation_and_determinant_solvers.p_adic_condition D 3 (C.θ 3) k → ∃ r, 0 < r ∧ ∀ σ y y' u κ B f,
  σ (C.ζ 3) = C.ζ 3 → C.is_Galois_equivariant_pair σ y y' u → D.symplectic_change_of_basis N (k * (r * κ)) f → (∀ x ∈ D.X, Le B (r * κ) (f x) (C.θ 3 x)) →
    ∃ f', D.symplectic_change_of_basis N (k * (r * κ)) f' ∧ ∀ x x', C.transfer_relation_at_N σ u N x x' →
      ∃ s : ℂ, s ≠ 0 ∧ C.θ 3 x' = s • σ ∘ C.θ 3 x ∧ f' x' = s ^ (r * κ) * σ (f x)
def homogeneous_reduction_mod_p : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) (κ : Type) [Fintype κ] (θ : vec_2 D.n ℝ → κ → ℂ) N k w n B (ψ : Fin n → vec_2 D.n ℝ → ℂ),
  (∀ i, D.symplectic_change_of_basis N k fun x => θ x i) → (∀ i, D.smooth_decay_condition (ψ i) ∧ structure_ambient_group_axioms D.X B w (ψ i) θ) → ∀ r, 0 < r → ∃ (e : ℕ) (f : vec_2 D.n ℝ → ℂ), 0 < e ∧
    D.symplectic_change_of_basis N (k * (r * (e * n * w))) f ∧ ∀ x ∈ D.X, Le (r * (e * n * B)) (r * (e * n * w)) (f x) (θ x) ∧
      (f x = 0 → ∃ γ ∈ D.tag_of N, ∃ i, ψ i (multiplicative_action_instance γ x) = 0) ∧
      ∀ m, (∀ γ ∈ D.tag_of N, ∃ i, integrated D (ψ i) (multiplicative_action_instance γ x) m) → integrated D f x (r * (e * m))
def compatible_subring_structure (D : data_bundle_almost_complex_lattice_automorphic) (p E N : ℕ) : Set (sq_matrix D.n ℚ) := {g | D.Hom D g ∧ (∃ j, p ^ j ≤ E ∧ is_clearable_by_scaling (p ^ j) g) ∧ Eqv p N g 1}
def list_extension_existence : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) (p E N : ℕ), p.Prime → N.Coprime p →
  (∀ g ∈ compatible_subring_structure D p E N, ∀ γ ∈ D.tag_of 3, map_int_to_rat γ.1 * g * map_int_to_rat γ⁻¹.1 ∈ compatible_subring_structure D p E N ∧ (γ ∈ D.tag_of N → map_int_to_rat γ.1 * g ∈ compatible_subring_structure D p E N)) ∧
  ∃ s : Finset (sq_matrix D.n ℚ), s.card ≤ E ^ (2 * D.n ^ 2) ∧ ↑s ⊆ compatible_subring_structure D p E N ∧
    ∀ g ∈ compatible_subring_structure D p E N, ∃ γ ∈ D.tag_of N, ∃ g₀ ∈ s, g = map_int_to_rat γ.1 * g₀
def period_axiom : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) (C : D.galois_descent_data_approximation_admissibility) σ y u (p E N : ℕ), p.Prime → OpSubgroupStructure p N → C.is_Galois_equivariant_pair σ y y u →
  ∀ g' ∈ compatible_subring_structure D p E N, ∃ g ∈ compatible_subring_structure D p E N, C.transfer_relation_at_N σ u N (integrality_conditions_main g y) (integrality_conditions_main g' y)

variable (S : zeta_measure_structure)
def main_vanishing_bound_prop : Prop := ∀ D, exists_good_decomposition_basis_existence_decomposition D → ∃ c : ℕ, ∀ (X B : ℝ) N k x y p (v : rule_entry p) (E n w m : ℕ) (ψ : Fin n → vec_2 D.n ℝ → ℂ), OpSubgroupStructure p N →
  (S.C D).monotone_predicate_le k x → (S.C D).monotone_predicate_le k y → (S.C D).bounded_growth_embeddings k y X → (Module.finrank ℚ k + E : ℝ) ≤ X → 0 ≤ B →
  matrix_reduction_relation (S.C D) v E N x y → (∀ i, D.smooth_decay_condition (ψ i) ∧ structure_ambient_group_axioms D.X B w (ψ i) ((S.C D).θ 3)) →
  (∀ γ ∈ D.tag_of 3, ∀ u u₀, rep_pair_admissibility (S.C D) k y u → rep_pair_admissibility (S.C D) k x u₀ → congruent_mod_n N (u N * γ.1) (u₀ N) →
    ∃ i, integrated D (ψ i) (multiplicative_action_instance γ x) m) → n * (w + B) * (X + 2) ^ c < m → ∃ g ∈ compatible_subring_structure D p E N, ∃ i, ψ i (integrality_conditions_main g y) = 0
def main_hypothesis_bundle : Prop := is_bounded_degree_poly_eval → forall_D_t_T_o_m_x_R → theta_scaling_existence_prop → homogeneous_reduction_mod_p → list_extension_existence → period_axiom → valuation_log_growth S → main_vanishing_bound_prop S

def rho_structure {D₀ D : data_bundle_almost_complex_lattice_automorphic} {infinite_place_coefficient_data κ : Type} [Fintype infinite_place_coefficient_data] (θ : vec_2 D₀.n ℝ → infinite_place_coefficient_data → ℂ) (z : vec_2 D.n ℝ → κ → ℂ) (α : compatible_embedding_structure D₀ D) (w w' : ℕ)
    (B : ℝ) : Prop := D₀.Hom D α ∧ 0 < w ∧ 0 < w' ∧ 0 ≤ B ∧ ∃ j, D₀.smooth_decay_condition j ∧ (∀ x ∈ D₀.X, j x ≠ 0) ∧
  ∀ i, structure_ambient_group_axioms D₀.X B w' (fun x => j x * z (integrality_conditions_main α x) i ^ w) θ
def rational_pullback_bounds_axioms : Prop := ∀ (D₀ D : data_bundle_almost_complex_lattice_automorphic) (infinite_place_coefficient_data κ : Type) [Fintype infinite_place_coefficient_data] [Fintype κ] (θ : _ → infinite_place_coefficient_data → ℂ) (z : _ → κ → ℂ) (α : compatible_embedding_structure D₀ D) w w' B,
  rho_structure θ z α w w' B → (∀ x ∈ D₀.X, ∀ η, 0 ≤ η → z (integrality_conditions_main α x) ≠ 0 → nonvanishing_up_to_scalar η (θ x) → nonvanishing_up_to_scalar (B + w' * η) (z (integrality_conditions_main α x))) ∧
    ∀ k B' F, D.smooth_decay_condition F → structure_ambient_group_axioms D.X B' k F z → ∃ ψ, D₀.smooth_decay_condition ψ ∧ structure_ambient_group_axioms D₀.X (w * B' + k * B) (k * w') ψ θ ∧
      ∀ x ∈ D₀.X, (ψ x = 0 → F (integrality_conditions_main α x) = 0) ∧ ∀ m, integrated D F (integrality_conditions_main α x) m → integrated D₀ ψ x m
def polynomial_data_structure {D : data_bundle_almost_complex_lattice_automorphic} (C : D.galois_descent_data_approximation_admissibility) : Prop := ∃ y ∈ D.X, ∃ η, nonvanishing_up_to_scalar η (C.θ 3 y)
def prop_step_bound_20_to_9 : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) (C : D.galois_descent_data_approximation_admissibility) r w (z : vec_2 D.n ℝ → Fin r → ℂ) Δ, polynomial_data_structure C → embedding_data_automorphic_transfer_framework D 3 w z Δ → definable_by_bounded_degree_polynomials D 3 w (C.θ 3) z →
  ∃ (ρ : ℂ) (d k : ℕ) (B : ℝ), ρ ≠ 0 ∧ 0 < d ∧ 0 < k ∧ paired_relation_structure D.X B d k w (fun x => ρ • z x) (C.θ 3)
def construction_condition : Prop := ∀ D₀, exists_good_decomposition_basis_existence_decomposition D₀ → polynomial_data_structure (S.C D₀) → ∀ n, ∃ c : ℕ, ∀ D ι (X : ℕ), irreducibility_and_nonzero D → D.n ≤ n → theta_functoriality D₀ D ι X X →
  ∃ (r w : ℕ) (z : vec_2 D.n ℝ → Fin r → ℂ), embedding_data_automorphic_transfer_framework D 3 w z ((X + 2) ^ c) ∧ definable_by_bounded_degree_polynomials D 3 w ((S.C D).θ 3) z ∧
    (∀ Ξ : Finset _, ↑Ξ ⊆ D.X → ∃ s 𝔇, refined_local_solution_data D z Ξ ((X + Real.log (1 + Ξ.card) + 2) ^ c) s 𝔇) ∧
    ∃ w₁ w₂ : ℕ, w₁ + w₂ ≤ (X + 2) ^ c ∧ ∀ (N : ℕ) α, theta_functoriality D₀ D α N X → (∀ i k, (α i k).den ∣ N) → 0 < N →
      rho_structure ((S.C D₀).θ 3) z α w₁ w₂ ((X + Real.log N + 2) ^ c)
def main_conclusion : Prop := matrix_determinant_diophantine_approximation.algebraic_closure → prop_step_bound_20_to_9 → rational_pullback_bounds_axioms → matrix_determinant_diophantine_approximation.parametric_transfer_property S → construction_condition S ∧ valuation_log_growth S

def dimension_bound_statement : Prop := ∀ n, ∃ c : ℕ, ∀ (D : data_bundle_almost_complex_lattice_automorphic) Γ M Z Ξ, D.n ≤ n → filtration_pair D Γ M → support_function_maximizer_membership D Γ Z Ξ → ∀ j k : ℕ, (Z + 2) ^ c * (j + 1) ≤ k →
  ∃ f : Fin (Ξ.card * j ^ good_dim D.L D.y₀) → vec_2 D.n ℝ → ℂ, (∀ i, modular_form_transforms D Γ k (f i)) ∧
    ∀ a : _ → ℂ, (∀ y ∈ Ξ, integrated D (fun x => ∑ i, a i * f i x) y k) → a = 0

end almost_complex_lattice_automorphic.schwarz_vanishing_approximation
