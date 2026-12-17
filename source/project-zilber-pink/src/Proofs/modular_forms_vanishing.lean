import Proofs.lie_adjugation_padic_approx
import Proofs.graded_ring_dependence

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.lie_adjugation_intertwining
open Matrix Complex MvPolynomial
open frobenius_lift_framework (map_int_to_rat is_clearable_by_scaling Eqv)
open W (integrality_conditions_main theta_functoriality irreducibility_and_nonzero embedding_data_automorphic_transfer_framework bounded_integral_element_conjecture_hypothesis_coercions nonvanishing_up_to_scalar)
open matrix_determinant_diophantine_approximation (exists_good_decomposition_basis_existence_decomposition map_ofReal_formula)
open E (vector_field_and_frame_conditions transfer_relation_at_N root_data_structure domain_transfer_to)
open transfer_structure_congruence (bounded_rational_submodule)
variable (S : zeta_measure_structure)
def F_S_inverse (D : data_bundle_almost_complex_lattice_automorphic) (Γ : Subgroup (gl_int D.n)) (k : ℕ) : Set (vec_2 D.n ℝ → ℂ) := {f | modular_form_transforms D Γ k f}
def schmidt_subspace_conditions (D : data_bundle_almost_complex_lattice_automorphic) (Γ : Subgroup (gl_int D.n)) (U : nat_le_mul_class D.n) (x : vec_2 D.n ℝ) (d : ℕ) : Prop := cyclic_vector_property_cartan_subalgebra_spectral (F_S_inverse D Γ) (D.shifted_set U x) (D.product_height U x) d
def fixed_point_subgroup {n : ℕ} {ι : Type} (δ : ι → sq_matrix n ℚ) : nat_le_mul_class n := ⨅ j, LinearMap.ker (δ j - 1).mulVecLin

def modular_forms_axiom : Prop := ∀ D : data_bundle_almost_complex_lattice_automorphic, (∀ Γ, fast_growing_structure (F_S_inverse D Γ)) ∧ (∀ M (κ : Type) [Fintype κ] θ 𝒯, D.Base M (κ := κ) θ 𝒯 →
    ∃ k₀, homogeneous_eval_condition D.X θ 𝒯 (F_S_inverse D (D.tag_of M)) k₀) ∧ ∀ α Γ Γ' k f, D.matroid_isomorphism D α → Γ ≤ D.tag_of 1 → Γ' ≤ D.tag_of 1 →
    (∀ γ ∈ Γ', ∃ γ' ∈ Γ, map_int_to_rat γ'.1 * α = α * map_int_to_rat γ.1) → f ∈ F_S_inverse D Γ k → (fun x => f (integrality_conditions_main α x) / D.twisted_determinant (map_ofReal_formula α) x ^ k) ∈ F_S_inverse D Γ' k
def level_raising_bound : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) Γ Γ' M B Z y₀ (s : Finset (gl_int D.n)), filtration_pair D Γ M → filtration_pair D Γ' M → Γ ≤ Γ' → B ⊆ D.X → integral_domain_on_Z (F_S_inverse D (D.tag_of M)) B →
  y₀ ∈ B → transfer_structure_congruence.compatible_subring_structure D M Z → jet_universe_contains_special_set Γ Z = Z → (∀ a ∈ s, a ∈ Γ' ∧ multiplicative_action_instance a y₀ ∉ Z) → y₀ ∉ Z →
  (∀ γ ∈ Γ', multiplicative_action_instance γ '' B ⊆ Z ∨ ∃ a ∈ s, γ * a⁻¹ ∈ Γ) → ∃ C, ∀ k m, dependent_on_Z (F_S_inverse D Γ' (k + C)) B m → dependent_on_Z (F_S_inverse D Γ k) B (s.card * m)
def interpolation_property : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) M w r (z : _ → Fin r → ℂ) Δ U x, embedding_data_automorphic_transfer_framework D M w z Δ → D.compatible_tau_lie U x →
  ∃ I : Fin (D.product_height U x + 1) → Fin r, algebraically_independent_homogeneous (D.shifted_set U x) fun y => z y ∘ I
def vanishing_order_growth : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) w r (z : _ → Fin r → ℂ) Δ Γ M U x d (s : Finset (gl_int D.n)), embedding_data_automorphic_transfer_framework D 3 w z Δ → filtration_pair D Γ M → D.compatible_tau_lie U x →
  schmidt_subspace_conditions D (D.tag_of 3) U x d → (∀ γ ∈ D.tag_of 3, multiplicative_action_instance γ '' D.shifted_set U x = D.shifted_set U x → ∃ a ∈ s, γ * a⁻¹ ∈ Γ) →
  schmidt_subspace_conditions D Γ U x ((Δ + D.n) ^ (2 * D.n) * s.card * d)
def T_property_with_injective_weight_bound : Prop := ∀ n s, ∃ c : ℕ, ∀ (D : data_bundle_almost_complex_lattice_automorphic) w r (z : _ → Fin r → ℂ) (Δ N M m : ℕ) (x : Fin m → _) (δ : Fin m → Fin s → sq_matrix D.n ℚ),
  D.n ≤ n → embedding_data_automorphic_transfer_framework D 3 w z Δ → 0 < M → 3 * N ^ 2 ∣ M → (∀ i, x i ∈ D.X ∧ ∀ j, D.Hom D (δ i j) ∧ is_clearable_by_scaling N (δ i j) ∧ integrality_conditions_main (δ i j) (x i) = x i) →
  (Function.Injective fun i => jet_universe_contains_special_set (D.tag_of M) (D.shifted_set (fixed_point_subgroup (δ i)) (x i))) →
  ∃ d : Fin m → ℕ, ∑ i, d i ≤ (Δ + M + 2) ^ c ∧ ∀ i, D.good_sequence_properties (fixed_point_subgroup (δ i)) (x i) ∧ schmidt_subspace_conditions D (D.tag_of M) (fixed_point_subgroup (δ i)) (x i) (d i)
def local_contractibility : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) w r (z : _ → Fin r → ℂ) Δ M V y y₁ d, embedding_data_automorphic_transfer_framework D 3 w z Δ → 0 < M → 3 ∣ M → D.compatible_tau_lie V y →
  y₁ ∈ D.shifted_set (D.exists_commute V) y → schmidt_subspace_conditions D (D.tag_of M) V y₁ d → schmidt_subspace_conditions D (D.tag_of M) V y ((Δ + D.n) ^ (4 * D.n) * d)
def root_separation_bound_lie_adjugation_intertwining : Prop := ∀ n, ∃ c : ℕ, ∀ (f : Polynomial ℤ) (B : ℕ), f.Monic → f.natDegree ≤ n → (∀ a ∈ f.rootSet ℂ, ‖a‖ ≤ B) →
  ∃ (P : MvPolynomial (Fin 2) ℤ) (q : Polynomial ℤ) (m z₀ : ℕ), P.totalDegree ≤ c ∧ q.natDegree ≤ c ∧
    (∀ μ, |P.coeff μ| ≤ (B + 2) ^ c) ∧ (∀ i, |q.coeff i| ≤ (B + 2) ^ c) ∧ 0 < m ∧ m + z₀ ≤ (B + 2) ^ c ∧ q.eval 0 ≠ 0 ∧ q.eval (z₀ : ℤ) ≠ 0 ∧
    Set.InjOn (fun a => aeval ![(z₀ : ℂ), a] P) (f.rootSet ℂ) ∧ ∀ a ∈ f.rootSet ℂ,
      HasDerivAt (fun z : ℂ => aeval ![z, a] P / Polynomial.aeval z q) (m * a) 0 ∧ ∀ z : ℂ,
        (a = 0 ∨ z = 0 → aeval ![z, a] P = Polynomial.aeval z q) ∧ ∀ b ∈ f.rootSet ℂ, a + b ∈ f.rootSet ℂ →
          aeval ![z, a + b] P * Polynomial.aeval z q = aeval ![z, a] P * aeval ![z, b] P
structure adjoin_element_structure (D : data_bundle_almost_complex_lattice_automorphic) (a : vec_2 D.n ℤ) (Y : ℕ) (G : sq_matrix D.n (Polynomial ℤ)) (q : Polynomial ℤ) (m : ℕ) : Prop where
  sz : 0 < m ∧ q.eval 0 ≠ 0 ∧ ∀ p ∈ insert q (Set.range fun i : _ × _ => G i.1 i.2), p.natDegree ≤ Y ∧ ∀ i, |p.coeff i| ≤ Y
  cons_vector : G.map (·.coeff 0) = q.coeff 0 • 1 ∧ G.map (·.coeff 1) = q.coeff 1 • 1 + (m * q.coeff 0) • ad D.L ℤ a
  aut : ∀ z : ℚ, Polynomial.aeval z q ≠ 0 → let α := (Polynomial.aeval z q)⁻¹ • G.map (Polynomial.aeval z)
    D.matroid_isomorphism D α ∧ α ∈ Algebra.adjoin ℚ {ad D.L ℚ (cast_vec_int_to_rat a)} ∧ ∀ b, ad D.L ℚ (cast_vec_int_to_rat a) *ᵥ b = 0 → α *ᵥ b = b
def main_claim_30 : Prop := ∀ D : data_bundle_almost_complex_lattice_automorphic, ∃ c : ℕ, ∀ x ∈ D.X, ∀ (a : vec_2 D.n ℤ) (B : ℕ), transfer_structure_congruence.spectral_sl2_analytic D x (cast_vec_int_to_rat a) →
  ((∀ i, |a i| ≤ B) → ∃ G q m, adjoin_element_structure D a ((B + 2) ^ c) G q m) ∧ (|a ⬝ᵥ transpose_relation D.L ℤ *ᵥ a| ≤ B → ∃ δ N, N ≤ (B + 2) ^ c ∧ D.Hom D δ ∧ is_clearable_by_scaling N δ ∧
    δ ∈ Algebra.adjoin ℚ {ad D.L ℚ (cast_vec_int_to_rat a)} ∧ ∀ b, δ *ᵥ b = b ↔ ad D.L ℚ (cast_vec_int_to_rat a) *ᵥ b = 0)
def nonvanishing_integer_point : Prop := ∀ D : data_bundle_almost_complex_lattice_automorphic, ∃ c : ℕ, ∀ V y (B κ : ℕ) (P : MvPolynomial (Fin D.n) ℚ), D.compatible_tau_lie V y → bounded_rational_submodule V B → P.totalDegree ≤ κ →
  (∃ a ∈ V, eval a P ≠ 0) → ∃ t : vec_2 D.n ℤ, ∃ x ∈ D.shifted_set V y, root_data_structure D V t x ∧ eval (cast_vec_int_to_rat t) P ≠ 0 ∧ ∀ i, |t i| ≤ (B + κ + 2) ^ c
def main_claim_40_from : Prop := ∀ D, exists_good_decomposition_basis_existence_decomposition D → ∃ c : ℕ, ∀ y U (B M : ℕ), D.compatible_tau_lie U y → D.valuation_divisibility_property_bounded_integer_matrix_constructions U B → transfer_relation_at_N D U → 0 < M → 3 ∣ M →
  schmidt_subspace_conditions D (D.tag_of M) (D.exists_commute U) y ((B + M + 2) ^ c)
def prop_step_bound_10_to_30 : Prop := ∀ D, exists_good_decomposition_basis_existence_decomposition D → ∃ c : ℕ, ∀ y U (B M : ℕ), D.good_sequence_properties U y → D.valuation_divisibility_property_bounded_integer_matrix_constructions U B → (∃ a ∈ U, ∀ b, ad D.L ℚ a *ᵥ b = 0 → b ∈ U) →
  0 < M → 3 ∣ M → schmidt_subspace_conditions D (D.tag_of M) U y ((B + M + 2) ^ c)
def valuation_log_growth : Prop := ∀ D, exists_good_decomposition_basis_existence_decomposition D → ∃ c : ℕ, ∀ y ∈ D.X, ∀ (η : ℝ) α (N : ℕ), 0 ≤ η → nonvanishing_up_to_scalar η ((S.C D).θ 3 y) → D.Hom D α → is_clearable_by_scaling N α →
  nonvanishing_up_to_scalar ((η + Real.log N + 2) ^ c) ((S.C D).θ 3 (integrality_conditions_main α y))
def norm_and_theta_exp_bound : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) P (c₀ : ℝ), 0 < c₀ → ∃ c : ℕ, ∀ y k η, D.approximable_by_witness P c₀ y → (S.C D).monotone_predicate_le k y → (S.C D).bounded_growth_embeddings k y η →
  ‖y‖ ≤ (Module.finrank ℚ k + η + 2) ^ c ∧ Real.exp (-(Module.finrank ℚ k + η + 2) ^ c) ≤ ‖(S.C D).θ 3 y‖
def complex_differentiable_chart_bound : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) (ch : group_action_analytic_solution.chart_data_structure D) P (c₀ : ℝ), 0 < c₀ → ∃ c : ℕ, ∀ y k η, D.approximable_by_witness P c₀ y → (S.C D).monotone_predicate_le k y →
  (S.C D).bounded_growth_embeddings k y η → let ρ := Real.exp (-(Module.finrank ℚ k + η + 2) ^ c)
  ∃ i₀, let F := fun v => matrix_quadratic_form_bounds.F.proportional_entries_from ((S.C D).θ 3) i₀ (ch.pt v)
    Metric.ball (ch.cd y) ρ ⊆ ch.Ω ∧ DifferentiableOn ℂ F (Metric.ball (ch.cd y) ρ) ∧ (∀ v ∈ Metric.ball (ch.cd y) ρ,
      (S.C D).θ 3 (ch.pt v) i₀ ≠ 0 ∧ ρ * ‖F v‖ ≤ 1) ∧ ∀ v, ρ * ‖v‖ ≤ ‖fderiv ℂ F (ch.cd y) v‖
def subgroup_construction_prop : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) (ch : group_action_analytic_solution.chart_data_structure D), ∃ c : ℕ, ∀ V y (B : ℕ), D.compatible_tau_lie V y → bounded_rational_submodule V B → ‖y‖ ≤ B →
  let ρ := Real.exp (-(B + 2) ^ c)
  ∃ (T : Matrix (Fin ch.N) (Fin (D.product_height V y)) ℂ), (∀ v, ρ * ‖v‖ ≤ ‖T *ᵥ v‖ ∧ ρ * ‖T *ᵥ v‖ ≤ ‖v‖) ∧
    ∀ (ν : Fin (D.product_height V y) → ℤ) (Q : ℕ), ‖ν‖ < ρ * Q → ∃ α N, D.Hom D α ∧ is_clearable_by_scaling N α ∧ Real.log N ≤ (B + Real.log Q + 2) ^ c ∧
      integrality_conditions_main α y ∈ D.shifted_set V y ∧ ρ * ‖ch.cd (integrality_conditions_main α y) - ch.cd y - T *ᵥ fun i => (ν i : ℂ) / Q‖ ≤ (‖ν‖ / Q) ^ 2
def homogeneous_polynomial_vanishing_lie_adjugation_intertwining : Prop := ∀ D : data_bundle_almost_complex_lattice_automorphic, ∃ c : ℕ, ∀ y k η V (B : ℕ), (S.C D).monotone_predicate_le k y → (S.C D).bounded_growth_embeddings k y η → D.compatible_tau_lie V y → D.valuation_divisibility_property_bounded_integer_matrix_constructions V B →
  ∃ I : Fin (D.product_height V y + 1) → _, ∀ j (Φ : MvPolynomial _ ℂ), Φ.IsHomogeneous j → (∀ α N, D.Hom D α → is_clearable_by_scaling N α →
    Real.log N ≤ (Module.finrank ℚ k + η + B + j + 2) ^ c → integrality_conditions_main α y ∈ D.shifted_set V y → eval ((S.C D).θ 3 (integrality_conditions_main α y) ∘ I) Φ = 0) → Φ = 0
def main_claim_60_from : Prop := ∀ D, exists_good_decomposition_basis_existence_decomposition D → ∃ c : ℕ, ∀ y k η V δ (B B' N d : ℕ) i₀ i₁
  (q : Fin (D.product_height V y + 1) → MvPolynomial (Fin ((S.C D).r 3) ⊕ Fin ((S.C D).r 3)) ℤ), (S.C D).monotone_predicate_le k y → (S.C D).bounded_growth_embeddings k y η →
  D.compatible_tau_lie V y → D.valuation_divisibility_property_bounded_integer_matrix_constructions V B' → D.Hom D δ → is_clearable_by_scaling N δ → schmidt_subspace_conditions D (D.tag_of (3 * N ^ 2)) V y d → B' + N + d ≤ B →
  (∀ i, (q i).totalDegree ≤ B ∧ ∀ μ, |(q i).coeff μ| ≤ B) → let X : ℝ := (Module.finrank ℚ k + η + B + 2) ^ c
  ∃ P : MvPolynomial _ ℂ, P ≠ 0 ∧ (P.totalDegree : ℝ) ≤ X ∧ (∀ μ, bounded_integral_element_conjecture_hypothesis_coercions X (P.coeff μ)) ∧ ∀ x ∈ D.shifted_set V y,
    (S.C D).θ 3 x i₀ ≠ 0 → (S.C D).θ 3 (integrality_conditions_main δ x) i₁ ≠ 0 → eval (fun i => aeval (Sum.elim (matrix_quadratic_form_bounds.F.proportional_entries_from ((S.C D).θ 3) i₀ x)
      (matrix_quadratic_form_bounds.F.proportional_entries_from ((S.C D).θ 3) i₁ (integrality_conditions_main δ x))) (q i)) P = 0
def hensel_lifting_etale : Prop := def_inductive_property_over_bases fun D _ _ _ θ => ∀ V x δ i₀, D.compatible_tau_lie V x → D.matroid_isomorphism D δ → integrality_conditions_main δ x = x → V.map δ.mulVecLin = V →
  (∀ a ∈ V, δ *ᵥ a = a → transfer_structure_congruence.spectral_sl2_analytic D x a) → θ x i₀ ≠ 0 → ∃ I : Fin (D.product_height V x) → _, nhds 0 ≤ (nhdsWithin x (D.shifted_set V x)).map
    fun y i => matrix_quadratic_form_bounds.F.proportional_entries_from θ i₀ y (I i) - matrix_quadratic_form_bounds.F.proportional_entries_from θ i₀ (integrality_conditions_main δ y) (I i)
def field_extension_congruence : Prop := ∀ D : data_bundle_almost_complex_lattice_automorphic, ∃ c : ℕ, ∀ y k U t x (B : ℕ), (S.C D).monotone_predicate_le k y → D.stewart_theorem_identity U y → D.valuation_divisibility_property_bounded_integer_matrix_constructions U B → x ∈ D.shifted_set (D.exists_commute U) y →
  root_data_structure D (D.exists_commute U) t x → |t ⬝ᵥ transpose_relation D.L ℤ *ᵥ t| ≤ B → ∃ k', k ≤ k' ∧ Module.finrank ℚ k' ≤ (Module.finrank ℚ k + B + 2) ^ c ∧
    (S.C D).monotone_predicate_le k' x ∧ ∀ σ u u', (∀ a ∈ k', σ a = a) → (S.C D).is_Galois_equivariant_pair σ y y u → (S.C D).is_Galois_equivariant_pair σ x x u' →
      ∀ N : ℕ, 0 < N → ∀ a, cast_vec_int_to_rat a ∈ U → ∀ i, (N : ℤ) ∣ ((u N - u' N) *ᵥ a) i
def main_hypothesis_bundle_1 : Prop := matrix_determinant_diophantine_approximation.parametric_transfer_property S → nonvanishing_integer_point → main_claim_30 → T_property_with_injective_weight_bound → local_contractibility → main_claim_40_from
def main_hypothesis_bundle_2_lie_adjugation_intertwining : Prop := matrix_determinant_diophantine_approximation.parametric_transfer_property S → matrix_determinant_diophantine_approximation.transfer_property_matrix_determinant_diophantine_approximation → domain_transfer_to → nonvanishing_integer_point → modular_forms_axiom → base_case_zero_polys → prop_step_bound_10_to_30
def main_hypothesis_bundle_3_lie_adjugation_intertwining : Prop := matrix_determinant_diophantine_approximation.parametric_transfer_property S → matrix_determinant_diophantine_approximation.algebraic_closure → valuation_log_growth S
def main_hypothesis_bundle_4 : Prop := homogeneous_polynomial_vanishing_lie_adjugation_intertwining S → polynomial_vanishing_bound_lie_adjugation_intertwining → valuation_log_growth S → W.null_space_span_bound_patching_and_fixed_points → modular_forms_axiom → main_claim_60_from S
def main_hypothesis_bundle_5 : Prop := main_claim_40_from → main_claim_30 → main_claim_60_from S → hensel_lifting_etale → lub_bound_property → common_denominator_bound_lie_adjugation_intertwining → field_extension_congruence S → real_field_extension_bound S
end almost_complex_lattice_automorphic.lie_adjugation_intertwining
