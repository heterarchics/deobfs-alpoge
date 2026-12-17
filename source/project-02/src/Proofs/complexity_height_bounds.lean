import Proofs.schmidt_frame_properties
import Proofs.kappa_component_bounds

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.matrix_step_function_data_structure

open Module reduced_basis_valuation IntermediateField binary_tree ultraproduct_transfer_framework Filter special_subvariety_dynamical_conjectures Val
open scoped Classical NNReal

set_option linter.unusedVariables false

variable {k K : Type} [Field k] [Field K] [Algebra k K] {S : hyperbolic_graph_data}

namespace coefficient_bundle

variable (z : coefficient_bundle k S) (v : k → ℝ) (ν : ℕ) (m : ℕ → ℕ)

def mv_polynomial_var_image (t : span_structure S) (j : Fin (dim S.g (2 * S.n₀ + S.n₁ + 1))) : k :=
  ((z.E.submatrix id S.σ).updateRow j fun l => z.eval_term ν l t).det / (z.E.submatrix id S.σ).det

def lemma_nat_inequality (j : ℕ) : span_structure S → ℝ := Sum.elim (fun _ => (v z.q ^ m j)⁻¹) (Sum.elim (fun _ => (v z.q)⁻¹) fun _ => 0)

def perturbed_point : ℝ := Real.log (max 1 (⨆ x : span_structure S × {j : Fin (dim S.g (2 * S.n₀ + S.n₁ + 1)) // j.1 < ν},
  v (z.mv_polynomial_var_image ν x.1 x.2) * z.lemma_nat_inequality v m x.2.1 x.1))

end coefficient_bundle

namespace solution_data_main_conjecture_and_valuation_frame

variable (z : solution_data_main_conjecture_and_valuation_frame k S) (J : ℕ) (v : k → ℝ)

def complexity_expression_complexity_and_height_bounds_3 (x : Fin S.g × has_int_sieve_bilinear_intersection_axioms_2 S.g J) : ℝ :=
  (2 * S.g - 2) * (max ((z.c x.1).root_element v x.2.ν) (sup_det_log_bound v z.b z.u 1 - x.2.α * power_ring_hom v (z.c x.1).q) +
    sup_det_log_bound v z.b z.u S.r - sup_det_log_bound v z.b z.u 1) + 3 * x.2.z * power_ring_hom v (z.c x.1).q +
      S.A * ((z.c x.1).delta v (wt v z.b z.ξ) + (z.c x.1).perturbed_point v x.2.ν x.2.m)

def minimum_complexity_bound : ℝ := min ((2 * S.g - 2) * sup_det_log_bound v z.b z.u S.r) (⨅ x, z.complexity_expression_complexity_and_height_bounds_3 J v x)

def final_bound_expression : ℝ := S.m * (S.m - 1) / 2 * z.minimum_complexity_bound J v + z.atom_2 v - z.log_matrix_V1_height v

end solution_data_main_conjecture_and_valuation_frame

def geometric_setup_linear_recurrence_and_polynomial_bounds.gen (D : geometric_setup_linear_recurrence_and_polynomial_bounds k K S) (ν : Fin S.g) (n : ℕ) : span_structure S → K :=
  Sum.elim (fun t => (D.G ν _ t.1 * D.X.D (D.G ν _ t.2.1) - D.G ν _ t.2.1 * D.X.D (D.G ν _ t.1)) * D.G ν _ t.2.2)
    (Sum.elim (fun t => if n ≤ t.1.1 then D.G ν _ t.1 * D.G ν _ t.2 else 0) fun t => D.q ν • D.G ν _ t)

namespace field_setup

def integrality_condition_height_bound_main_theorems {K : Type} [Field K] (A : Subfield K) (f : valuation_data_valuation_norm_height_bounds K → ℝ) : Prop := ∃ n : ℕ, n ≠ 0 ∧ is_log_ratio_of_suprema A fun τ => n * f τ

def main_property_statement (g n₀ n₁ A : ℕ) : Prop := uniform_statement_scheme_scheme_height_bounds fun L Ω F _ _ _ _ _ X β s b => genus_2 Ω F = g →
  ∀ (r J : ℕ) (κ : has_int_sieve_bilinear_intersection_axioms_2 g J) (u : Fin r → Fin s → Ω) (ξ : Fin r → F →ₗ[Ω] Ω) (G : ∀ w, Fin (dim g w) → F) (q : Ω)
    (δ θ : ℝ), 0 ≤ δ → 0 ≤ θ → (∀ a, ∀ η ∈ X.R 2 0, ξ a η = prod_mk_2 X b (u a) η) →
    step_case (fun a => β a) X b n₀ n₁ G q κ.ν u δ θ → section_data (fun a => β a) X n₀ n₁ G q κ.ν κ.m δ →
      approximability_condition L X β ξ ((2 * g - 2) * (max θ (sup_det_log_bound (fun a => β a) b u 1 - κ.α * power_ring_hom (fun a => β a) q) +
        sup_det_log_bound (fun a => β a) b u r - sup_det_log_bound (fun a => β a) b u 1) + 3 * κ.z * power_ring_hom (fun a => β a) q + A * δ)

def local_multiplication_closure_localization_main_results : Prop := descent_theorem_universal_quantifier fun S k K _ _ _ D => ∀ v : AbsoluteValue k ℝ, IsNonarchimedean v → ∀ (ν : Fin S.g) (n : ℕ),
  (∀ t, ∃ c, (D.stab_sup_pi ν).weight_function_coefficient_bundle_construction_2 v n t = v c) ∧ 0 < top_determinant_sup v ((D.stab_sup_pi ν).vanishing_step n) ((D.stab_sup_pi ν).weight_function_coefficient_bundle_construction_2 v n) ∧
    ∀ η, η ∈ special_element_set_scheme_height_bounds_2 v D.X S.n₀ S.n₁ (D.G ν) (D.q ν) n ↔
      ∃ a, norm_from_origin v ((D.stab_sup_pi ν).vanishing_step n) ((D.stab_sup_pi ν).weight_function_coefficient_bundle_construction_2 v n) a ≤ 1 ∧ η = ∑ i, a i • D.G ν 2 i

def delta_bound_property : Prop := descent_theorem_universal_quantifier fun S k K _ _ _ D => ∀ v : AbsoluteValue k ℝ, IsNonarchimedean v →
  v (S.L.factorial : k) = 1 → ∀ (ν : Fin S.g) (n : ℕ), 0 ≤ (D.stab_sup_pi ν).delta v (wt v D.b D.color_count.ξ) ∧
    0 ≤ (D.stab_sup_pi ν).root_element v n ∧ (∀ δ, (D.stab_sup_pi ν).delta v (wt v D.b D.color_count.ξ) ≤ δ →
      step_case v D.X D.b S.n₀ S.n₁ (D.G ν) (D.q ν) n D.u δ ((D.stab_sup_pi ν).root_element v n)) ∧
    ∀ θ, 0 ≤ θ → step_case v D.X D.b S.n₀ S.n₁ (D.G ν) (D.q ν) n D.u 0 θ →
      (D.stab_sup_pi ν).delta v (wt v D.b D.color_count.ξ) = 0 ∧ (D.stab_sup_pi ν).root_element v n ≤ θ

def equivalence_property_height_bound_main_theorems_3 : Prop := descent_theorem_universal_quantifier fun S k K _ _ _ D => ∀ (v : AbsoluteValue k ℝ) (ν : Fin S.g) (n : ℕ) (m : ℕ → ℕ),
  0 ≤ (D.stab_sup_pi ν).perturbed_point v n m ∧ ∀ δ, 0 ≤ δ → ((D.stab_sup_pi ν).perturbed_point v n m ≤ δ ↔ section_data v D.X S.n₀ S.n₁ (D.G ν) (D.q ν) n m δ)

def integral_coefficient_property : Prop := ∀ (K : Type) [Field K] (A : Subfield K) (S : hyperbolic_graph_data) (z : solution_data_main_conjecture_and_valuation_frame K S) (J : ℕ), z.weight_predicate A →
  integrality_condition_height_bound_main_theorems A (fun τ => (z.map τ.φ).minimum_complexity_bound J τ.v) ∧ integrality_condition_height_bound_main_theorems A fun τ => (z.map τ.φ).final_bound_expression J τ.v

def main_structure_unitary_approximation_setup : Prop := descent_theorem_universal_quantifier fun S Ω F _ _ _ D => ∀ (L : Type) [Field L] [Algebra L Ω] (t : Ω) (J n' : ℕ)
  (p : Fin n' → MvPolynomial (Fin S.s) ℤ), transcendental_extension_setup L t → main_property_statement S.g S.n₀ S.n₁ S.A → singular_system_condition p D.b D.u →
    finite_dg_structure (fun β : ring_hom_data L t => D.color_count.minimum_complexity_bound J (valuation_to_absolute_value_valuation_norm_height_bounds β.1)) → 0 ≤ step_mean fun β : ring_hom_data L t => D.color_count.final_bound_expression J (valuation_to_absolute_value_valuation_norm_height_bounds β.1)

def bounded_to_subring : Prop := generic_limit_property_scheme fun I U K _ φ κ _ a => ∀ (S : hyperbolic_graph_data) (F : Type) [Field F] [Algebra K F] [alg_closed_char_zero_with_transcendental_ext K F]
  (D : geometric_setup_linear_recurrence_and_polynomial_bounds K F S) (J n' : ℕ) (p : Fin n' → MvPolynomial (Fin S.s) ℤ) (A : Subfield K), D.frame_data_conditions →
  main_property_statement S.g S.n₀ S.n₁ S.A → singular_system_condition p D.b D.u → D.color_count.weight_predicate A → ∀ ε > (0 : ℝ), ∃ (C : ℝ) (Z : Finset K), (Z : Set K) ⊆ A ∧
    ∀ᶠ i in U, main_approximation_theorem.universally_over_number_fields fun E _ _ _ => ∀ T : Ext E, (∀ c ∈ Z, is_rational_over E (φ i c)) →
      finite_support_adelic_weight T (fun v => (D.color_count.map (φ i)).final_bound_expression J v) ∧
        -(finrank ℚ E * (ε * ht (fun t => φ i (a t)) + C)) ≤ T.sum_phi fun v => (D.color_count.map (φ i)).final_bound_expression J v

structure ext_height_bound_structure {E K : Type} [Field E] [NumberField E] [Algebra E dual_algebraic_closure_Q] [Field K] [Algebra dual_algebraic_closure_Q K] (T : Ext E)
    {S : hyperbolic_graph_data} (D : geometric_setup_linear_recurrence_and_polynomial_bounds dual_algebraic_closure_Q K S) (N J : ℕ) (f : Fin (dim S.g S.m) → K) (y l : AbsoluteValue dual_algebraic_closure_Q ℝ → ℝ) : Prop where
  fs : finite_support_adelic_weight T y ∧ finite_support_adelic_weight T l
  atom_2 : ∀ v ∈ Set.range T.inf ∪ Set.range T.fin, ∀ Q : Fin (dim S.g S.m) → valuation_subring_data_reduced_basis_valuation dual_algebraic_closure_Q K, (∀ j, (Q j).upper_tail_sup 0 D.X.x) →
    Real.exp (l v) * local_weight_scheme_height_bounds v D.X D.b S.m f Q ≤ 1
  inf : ∀ v, (2 * S.g - 2) * sup_det_log_bound (T.inf v) D.b D.u S.r ≤ y (T.inf v)
  fin : ∀ v, (2 * S.g - 2) * sup_det_log_bound (T.fin v) D.b D.u S.r ≤ y (T.fin v) ∨ T.fin v (N.factorial : dual_algebraic_closure_Q) = 1 ∧
    ∃ ν : Fin S.g, exists_kappa_theta_inequality (T.fin v) D.X D.b S.n₀ S.n₁ (D.G ν) (D.q ν) J D.u (y (T.fin v))

def high_rank_index_type : Prop := main_approximation_theorem.universally_over_number_fields fun E _ _ _ => ∀ (T : Ext E) (S : hyperbolic_graph_data) (K : Type) [Field K] [Algebra dual_algebraic_closure_Q K]
  [alg_closed_char_zero_with_transcendental_ext dual_algebraic_closure_Q K] (D : geometric_setup_linear_recurrence_and_polynomial_bounds dual_algebraic_closure_Q K S) (N J : ℕ) (f : Fin (dim S.g S.m) → K) (f₁ : Fin S.g → K) Z V y l, D.frame_data_conditions →
  S.L ≤ N → dual_tangent_basis_schmidt_evertse_ferretti_toolkit_3 D.X S.m f → good_frame_existence_condition D.X D.b S.L₁ f₁ Z V → (∀ a ∈ Z, is_rational_over E a) → (∀ i j, is_rational_over E (exponential_weight_set D.Q' f i j)) →
  (∀ i j, is_rational_over E (exponential_weight_set D.Q₁ f₁ i j)) → ext_height_bound_structure T D N J f y l → finite_support_adelic_weight T (fun v => D.color_count.final_bound_expression J v) →
    T.sum_phi (fun v => D.color_count.final_bound_expression J v) + T.sum_phi l ≤ S.m * (S.m - 1) / 2 * T.sum_phi y + finrank ℚ E * V

def existence_of_constant_A2 : Prop := ∀ (g n n₀ n₁ A N L₁ J m s n' : ℕ) (A₀ ε : ℝ) (p : Fin n' → MvPolynomial (Fin s) ℤ), 0 ≤ A₀ →
  main_property_statement g n₀ n₁ A → 2 ≤ m → 0 < ε → ∃ A₂ : ℝ, induction_on_degree n fun F K _ _ _ _ _ C => ∀ (L : ℕ) (X : Frame dual_algebraic_closure_Q K)
    (b : Fin s → dual_algebraic_closure_Q) (e : ∀ w, Fin (dim g w) → K) (r : ℕ) (u : Fin r → Fin s → dual_algebraic_closure_Q) (f₁ : Fin g → K) Z V,
      frame_branch_basis_condition g n₀ n₁ N L C.z X b e → (N + 1) ^ 2 ≤ L₁ → good_frame_existence_condition X b L₁ f₁ Z V → ht b ≤ A₀ * (C.H + 1) → has_rational_expansion p b u →
        main_height_bound_property_scheme_height_bounds g n₀ n₁ N J m X b e u ε (V + ε * (C.H + 1) + A₂)

end field_setup

end bounded_height_framework.scheme_height_bounds.matrix_step_function_data_structure
