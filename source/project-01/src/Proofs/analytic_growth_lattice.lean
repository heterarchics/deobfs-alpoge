import Mathlib
import Proofs.analytic_matrix_cocycle
set_option autoImplicit false
noncomputable section
namespace matrix_quadratic_form_bounds.good_uniformization_hypotheses
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def local_diffeomorphism_consequences : Prop := ∀ (p : Type) [Fintype p] [DecidableEq p] (Λ : Submodule ℤ (p → ℤ)),
  ∃ (r : ℕ) (B : Matrix p (Fin r) ℤ), (∀ b, b ∈ Λ ↔ ∃ c, b = B *ᵥ c) ∧
    Function.Injective (B.map (Int.cast : ℤ → ℝ)).mulVec ∧
    ∀ M M' : Matrix p p ℤ, M * M' = 1 → (∀ b ∈ Λ, M *ᵥ b ∈ Λ ∧ M' *ᵥ b ∈ Λ) →
      ∃ C : Matrix (Fin r) (Fin r) ℤ, M * B = B * C ∧ C.det ^ 2 = 1
structure analytic_growth_condition {g : ℕ} (φ : upper_triangle_function g → ℝ) : Prop where
  and_of_pred : AnalyticOnNhd ℝ φ (transcendence_flatness_framework g)
  sub : ∀ (τ : ℂ → upper_triangle_function g) (u : ℂ), AnalyticAt ℂ τ u → τ u ∈ transcendence_flatness_framework g → 0 ≤ real_laplacian_complex (fun z => φ (τ z)) u
  grow_function : ∃ C : ℝ, 0 ≤ C ∧ ∀ v ∈ transcendence_flatness_framework g, ∀ X : ℝ, 2 ≤ X → (∀ i j, |upper_to_real_block v i j| ≤ X) → φ v ≤ C * Real.log X
def lift_extension_with_barrier : Prop := ∀ (g : ℕ) (p r : Type) [Fintype p] [DecidableEq p] [Fintype r] [DecidableEq r]
  (R : positive_definite_rep_data g p) (B : Matrix p r ℝ), Function.Injective B.mulVec →
    analytic_growth_condition (fun v => log_det_of_gram_matrix (eval_polynomial_at_jacobian R.Hp (upper_to_real_block v)) B) ∧
    ∀ (τ : ℂ → upper_triangle_function g) (u : ℂ), AnalyticAt ℂ τ u → τ u ∈ transcendence_flatness_framework g →
      real_laplacian_complex (fun z => log_det_of_gram_matrix (eval_polynomial_at_jacobian R.Hp (upper_to_real_block (τ z))) B) u = 0 →
      ∃ C : Matrix r r ℝ, R.to_matrix_map (matrix_fderiv ℝ (fun z => upper_to_real_block (τ z)) u 1) * B = B * C
def lift_implies_path_lift : Prop := subfield_containment_prop → strip_domain_existence → threshold_at_least_one_diophantine_approximation → lift_extension_with_barrier
def logarithmic_bound_property : Prop := ∀ (g : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ)
  (S : Set (product_formula_admissible g d e)) (Γ : Subgroup (multiplicative_submultiplicative g)), good_set_conditions h S Γ → ∀ (g' : ℕ) (X : equivariant_projection S Γ g'), ∀ φ : upper_triangle_function g' → ℝ, analytic_growth_condition φ →
    (∀ γ : Γ, ∀ v ∈ transcendence_flatness_framework g', φ (extend_action (X.π γ) v) = φ v) → ∀ f : ℂ → d → ℂ, AnalyticOnNhd ℂ f upper_half_plane_abc_analytic_foundation →
    (∀ u ∈ upper_half_plane_abc_analytic_foundation, MvPolynomial.eval (f u) h ≠ 0) → ∃ C : ℝ, ∀ u : ℂ, |u.re| ≤ 1 → 1 ≤ u.im →
      ∀ q, (f u, q) ∈ S → φ (X.pr q.1) ≤ C + C * Real.log u.im
def analytic_section_implies_log_bound : Prop := group_action_analytic_cocycle → analytic_lift_along_path → base_case_prop → logarithmic_bound_property
def constant_function_on_invariant_set : Prop := ∀ (g : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ)
  (S : Set (product_formula_admissible g d e)) (Γ : Subgroup (multiplicative_submultiplicative g)), good_set_conditions h S Γ → S.Nonempty →
    ∀ (g' : ℕ) (X : equivariant_projection S Γ g'), ∀ φ : upper_triangle_function g' → ℝ, analytic_growth_condition φ →
    (∀ γ : Γ, ∀ v ∈ transcendence_flatness_framework g', φ (extend_action (X.π γ) v) = φ v) →
    ∃ c : ℝ, ∀ w, MvPolynomial.eval w h ≠ 0 → ∃ q, (w, q) ∈ S ∧ φ (X.pr q.1) = c
def main_implication_chain_one_symmetric_matrix_foundation_3 : Prop := galois_module_decomposition → subharmonic_constancy → logarithmic_bound_property → constant_function_on_invariant_set
def analytic_extension_of_constant : Prop := ∀ (g : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ)
  (S : Set (product_formula_admissible g d e)) (Γ : Subgroup (multiplicative_submultiplicative g)), good_set_conditions h S Γ →
    ∀ (g' : ℕ) (X : equivariant_projection S Γ g'), ∀ (φ : upper_triangle_function g' → ℝ) (c : ℝ), ContinuousOn φ (transcendence_flatness_framework g') →
    (∀ γ : Γ, ∀ v ∈ transcendence_flatness_framework g', φ (extend_action (X.π γ) v) = φ v) →
    (∀ w, MvPolynomial.eval w h ≠ 0 → ∃ q, (w, q) ∈ S ∧ φ (X.pr q.1) = c) →
    ∃ kronecker_delta_index σ, AnalyticAt ℂ σ kronecker_delta_index ∧ ∀ᶠ w in 𝓝 kronecker_delta_index, (w, σ w) ∈ S ∧ φ (X.pr (σ w).1) = c
def submodule_containment_on_connected_set : Prop := ∀ (g : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ)
  (S : Set (product_formula_admissible g d e)) (Γ : Subgroup (multiplicative_submultiplicative g)), good_set_conditions h S Γ → IsPreconnected S →
    ∀ (g' : ℕ) (X : equivariant_projection S Γ g'), ∀ L : Submodule ℝ (real_matrix g' ℝ),
    (∃ kronecker_delta_index σ, AnalyticAt ℂ σ kronecker_delta_index ∧ ∀ᶠ w in 𝓝 kronecker_delta_index, (w, σ w) ∈ S ∧
      ∀ z : d → ℂ, matrix_fderiv ℝ (fun y => upper_to_real_block (X.pr (σ y).1)) w z ∈ L) →
    ∀ p ∈ S, ∀ p' ∈ S, upper_to_real_block (X.pr p.2.1) - upper_to_real_block (X.pr p'.2.1) ∈ L
def main_implication_chain_two_symmetric_matrix_foundation : Prop := strip_domain_existence → lattice_fundamental_domain_bound → submodule_containment_on_connected_set
def residue_ring_homomorphism : Prop := ∀ (g : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ)
  (S : Set (product_formula_admissible g d e)) (Γ : Subgroup (multiplicative_submultiplicative g)), good_set_conditions h S Γ → IsConnected S →
    ∀ (g' : ℕ) (X : equivariant_projection S Γ g'), ∀ (p : Type) [Fintype p] [DecidableEq p] (R : positive_definite_rep_data g' p) (Λ : Submodule ℤ (p → ℤ)),
    (∀ γ : Γ, ∀ b ∈ Λ, R.ρ (X.π γ) *ᵥ b ∈ Λ) → ∀ q ∈ S, ∀ q' ∈ S, ∀ b ∈ Λ,
      R.to_matrix_map (upper_to_real_block (X.pr q.2.1) - upper_to_real_block (X.pr q'.2.1)) *ᵥ (fun i => (b i : ℝ)) ∈
        Submodule.span ℝ ((fun (b : p → ℤ) i => (b i : ℝ)) '' (Λ : Set (p → ℤ)))
def inductive_dimension_bound_fraction_ring_meromorphic : Prop := strip_domain_existence → local_diffeomorphism_consequences → lift_extension_with_barrier → constant_function_on_invariant_set → analytic_extension_of_constant → submodule_containment_on_connected_set → residue_ring_homomorphism
def inner_derivation_property {g : ℕ} (Γ : Subgroup (multiplicative_submultiplicative g)) (a : real_matrix g ℝ) : Prop :=
  ∃ (s : Finset (multiplicative_submultiplicative g)) (c : multiplicative_submultiplicative g → ℝ), (∀ γ ∈ s, γ ∈ Γ) ∧
    ∀ b : real_matrix g ℝ, a * b - b * a = ∑ γ ∈ s, c γ • conjugate_by_gamma_group_action_analytic_solution ℝ γ b
def analytic_prop_bundle : Prop := ∀ (g : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ)
  (S : Set (product_formula_admissible g d e)) (Γ : Subgroup (multiplicative_submultiplicative g)), good_set_conditions h S Γ → IsConnected S →
    ∀ (g' : ℕ) (X : equivariant_projection S Γ g'), ∀ q ∈ S, ∀ q' ∈ S,
      inner_derivation_property X.π.range (upper_to_real_block (X.pr q.2.1) - upper_to_real_block (X.pr q'.2.1))
def lift_main_composition : Prop := exists_representations_on_product → block_diagonal_representation_extension → residue_ring_homomorphism → analytic_prop_bundle

def uniform_nonvanishing_bound_abc_approximation_bounds_2 : Prop := ∀ (g : ℕ) (U : Set (real_matrix g ℚ)) (a : real_matrix g ℝ),
  a ∈ real_span_of_rational_set U ↔ ∀ l : ℝ →ₗ[ℚ] ℚ, a.map l ∈ Submodule.span ℚ U
def linear_map_preserves_structures : Prop := ∀ (g : ℕ) (Γ : Subgroup (multiplicative_submultiplicative g)) (a : real_matrix g ℝ) (l : ℝ →ₗ[ℚ] ℚ),
  (inner_derivation_property Γ a → rational_commutator_condition ℚ Γ (a.map l)) ∧ (anti_commuting_with_J a → anti_commuting_with_J (a.map l))
def lie_subalgebra_existence_and_scalar_extension_symmetric_matrix_foundation_3 : Prop := ∀ (g : ℕ) (Γ : Subgroup (multiplicative_submultiplicative g)),
  (∃ L : LieSubalgebra ℚ (real_matrix g ℚ), ∀ a, a ∈ L ↔ anti_commuting_with_J a ∧ rational_commutator_condition ℚ Γ a) ∧
  ∀ a, rational_commutator_condition ℚ Γ a → rational_commutator_condition ℝ Γ a ∧ rational_commutator_condition ℂ Γ a
def lie_subalgebra_closure_and_nilpotency_transfer_symmetric_matrix_foundation_2 : Prop := ∀ (g : ℕ) (𝔫 : LieSubalgebra ℚ (real_matrix g ℚ)),
  (∀ a ∈ real_span_of_rational_set (𝔫 : Set (real_matrix g ℚ)), ∀ b ∈ real_span_of_rational_set (𝔫 : Set (real_matrix g ℚ)),
    a * b - b * a ∈ real_span_of_rational_set (𝔫 : Set (real_matrix g ℚ))) ∧
  ((∀ a ∈ 𝔫, anti_commuting_with_J a) → ∀ a ∈ real_span_of_rational_set (𝔫 : Set (real_matrix g ℚ)), anti_commuting_with_J a)
def analytic_continuation_implies_height_additivity : Prop := galois_sum_bound → strip_domain_existence → analytic_prop_bundle → uniform_nonvanishing_bound_abc_approximation_bounds_2 → linear_map_preserves_structures → lie_subalgebra_existence_and_scalar_extension_symmetric_matrix_foundation_3 → height_bound_period
def coeff_map_ideal_image : Prop := ∀ (g : ℕ) (J : real_matrix g ℝ) (L : Submodule ℝ (real_matrix g ℝ)), complex_structure_condition_symmetric_matrix_foundation J → (∀ a ∈ L, anti_commuting_with_J a) →
  (∀ a ∈ L, ∀ b ∈ L, a * b - b * a ∈ L) → sub_equiv_mapped_inductive J L → L ⊓ pp J ≤ commutator_span (L : Set (real_matrix g ℝ))
def constant_prime_factor_dim_on_preconnected_set : Prop := ∀ (g : ℕ) (X : Type) [TopologicalSpace X] (s : Set X) (J : X → real_matrix g ℝ)
  (L : Submodule ℝ (real_matrix g ℝ)), IsPreconnected s → ContinuousOn J s →
    (∀ x ∈ s, J x * J x = -1 ∧ sub_equiv_mapped_inductive (J x) L) → ∀ x ∈ s, ∀ y ∈ s,
      Module.finrank ℝ ↥(L ⊓ pp (J x)) = Module.finrank ℝ ↥(L ⊓ pp (J y))
def real_submodule_complex_dim_bound : Prop := ∀ (g : ℕ), ∀ τ ∈ symm_implies g, ∀ (L : Submodule ℝ (real_matrix g ℝ)) (E : Submodule ℂ (valuation_ring_structure g)),
  L ≤ pp (complex_structure_I τ) → (∀ a ∈ L, ev τ (a.map ofReal) ∈ E) → Module.finrank ℝ L ≤ 2 * Module.finrank ℂ E
def dim_bound_implication : Prop := galois_sum_bound → real_submodule_complex_dim_bound
def etale_subring_valuation : Prop := ∀ (g : ℕ) (J : real_matrix g ℝ) (L : Submodule ℝ (real_matrix g ℝ)), J * J = -1 →
  (∀ a ∈ L, ∀ b ∈ L, a * b - b * a ∈ L) → sub_equiv_mapped_inductive J L →
    sub_equiv_mapped_inductive J ((L ⊓ pp J) ⊔ commutator_span ((L ⊓ pp J : Submodule ℝ _) : Set (real_matrix g ℝ))) ∧
    ∀ b ∈ L, sub_equiv_mapped_inductive b ((L ⊓ pp J) ⊔ commutator_span ((L ⊓ pp J : Submodule ℝ _) : Set (real_matrix g ℝ)))
def lie_subalgebra_prime_chain : Prop := ∀ (g : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ)
  (S : Set (product_formula_admissible g d e)) (Γ : Subgroup (multiplicative_submultiplicative g)), good_set_conditions h S Γ → IsConnected S →
    ∀ (g' : ℕ) (X : equivariant_projection S Γ g'), ∀ 𝔫, minimal_lie_subalgebra_condition ((fun p => X.pr p.2.1) '' S) X.π.range 𝔫 →
    ∀ p ∈ S, ∀ 𝔪 : LieSubalgebra ℚ (real_matrix g' ℚ),
      real_span_of_rational_set (𝔫 : Set (real_matrix g' ℚ)) ⊓ pp (upper_to_real_block (X.pr p.2.1)) ≤ real_span_of_rational_set (𝔪 : Set (real_matrix g' ℚ)) → 𝔫 ≤ 𝔪
def main_implication_chain_symmetric_matrix_foundation : Prop := galois_sum_bound → strip_domain_existence → conjecture_main → submodule_containment_on_connected_set → lie_subalgebra_closure_and_nilpotency_transfer_symmetric_matrix_foundation_2 → constant_prime_factor_dim_on_preconnected_set → etale_subring_valuation → lie_subalgebra_prime_chain

theorem main_theorem_application (u1 : subfield_containment_prop) (primrec_snd_unpair : analytic_implies_inverse_det_formula) (aeval_ring_hom_transcendence_composite_result : galois_sum_bound) (j_cusp_form_discriminant_decay : s_unit_equation_bound) (prove_group_action_analyticity : analytic_implies_group_action_cocycle) (h_main_implication : main_implication_chain_lift_frame_transfer_2) (commutator_prop_imp : commutator_prop_implication) (matrix_det_norm_lower_bound : product_representation_implication)
    (hs : block_diagonal_representation_extension) (main_norm_inequality_via_transport : trace_nonneg_with_commutator_condition_symmetric_matrix_foundation_3) (nat_index_eq : main_result_transcendence) (zero_bound_transfer_2 : zero_bound_transfer) (pair_two_eq_add : laplacian_implies_constancy) (analytic_image_bound_2 : analytic_image_bound) (pair_three_eq_mul : image_bound_implies_coefficient_bound) (nonvanishing_foundation : nonvanishing_set_connected_symmetric_matrix_foundation)
    (fiber_nonempty_under_nonvanishing : fiber_nonempty_from_hypothesis_group_action_analytic_solution) (main_implies_analytic : main_hypothesis_implies_covering_group_action_analytic_solution) (covering_map_on_nonzero_locus_lemma : hypothesis_implies_covering_group_action_analytic_solution) (analytic_section_extension_lemma : hypotheses_implies_analytic_extension) (local_diffeo_consequences : local_diffeomorphism_consequences) (lift_implies_lift : lift_implies_path_lift) (analytic_section_implies_log_bound_2 : analytic_section_implies_log_bound)
    (symmetric_matrix : main_implication_chain_one_symmetric_matrix_foundation_3) (analytic_extension_2 : analytic_extension_of_constant) (main_implication_16 : main_implication_chain_two_symmetric_matrix_foundation) (pair_four_eq_neg : inductive_dimension_bound_fraction_ring_meromorphic) (pair_five_eq_inv : lift_main_composition) (nonvanishing_bound_abc : uniform_nonvanishing_bound_abc_approximation_bounds_2) (preserves_structure_2 : linear_map_preserves_structures)
    (lie_subalg_existence : lie_subalgebra_existence_and_scalar_extension_symmetric_matrix_foundation_3) (mon : analytic_continuation_implies_height_additivity) : height_bound_period :=
  have h_discriminant_decay := h_main_implication u1 aeval_ring_hom_transcendence_composite_result j_cusp_form_discriminant_decay
  mon aeval_ring_hom_transcendence_composite_result h_discriminant_decay (pair_five_eq_inv (matrix_det_norm_lower_bound u1 aeval_ring_hom_transcendence_composite_result j_cusp_form_discriminant_decay h_discriminant_decay (commutator_prop_imp u1 aeval_ring_hom_transcendence_composite_result h_discriminant_decay)) hs
    (pair_four_eq_neg h_discriminant_decay local_diffeo_consequences (lift_implies_lift u1 h_discriminant_decay (nat_index_eq u1 (primrec_snd_unpair u1) main_norm_inequality_via_transport))
      (symmetric_matrix (fiber_nonempty_under_nonvanishing nonvanishing_foundation) (pair_two_eq_add zero_bound_transfer_2) (analytic_section_implies_log_bound_2 (prove_group_action_analyticity u1) (analytic_section_extension_lemma (prove_group_action_analyticity u1) (covering_map_on_nonzero_locus_lemma (prove_group_action_analyticity u1))) (pair_three_eq_mul analytic_image_bound_2))) analytic_extension_2
      (main_implication_16 h_discriminant_decay (main_implies_analytic (prove_group_action_analyticity u1))))) nonvanishing_bound_abc preserves_structure_2 lie_subalg_existence
end matrix_quadratic_form_bounds.good_uniformization_hypotheses
