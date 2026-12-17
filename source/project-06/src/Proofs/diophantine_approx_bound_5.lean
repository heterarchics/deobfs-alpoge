module
public import Proofs.manin_height_bound_2
public import Proofs.iterated_power_growth_bound

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_height_bounds_3
open diophantine_approximation_height_bounds AlgebraicGeometry NumberField Module TopologicalSpace bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.distance_completeness bounded_height_framework.distance_completeness.geometric_height_bound_statements smooth_proper_scheme_over_field

def error_bound_a_j (a j : ℕ) : ℕ := sub_fin_succ 3 ((j + 2) ^ sub_fin_succ 2 (10 ^ 11 * (a + 1) ^ 2))

def error_bound_g (g : ℕ) : ℕ := sub_fin_succ 6 (10 ^ 12 * (g + 1) ^ 2)

def diophantine_approximation_bound_height_bound_roth_theorem (e : ℕ → ℕ → ℕ → ℕ) (err : ℕ → ℕ → ℕ → ℝ → ℝ) : Prop :=
  ∀ (g n : ℕ) (k : Type) [Field k] [NumberField k] (V : smooth_proper_scheme_over_field k) (q s : ℕ) (𝒜 : V.covering_data_divisor_valuation_covering_data q s) (K A : V.divisor_data)
    (φ : V.K) (κ a : Fin (q + 1) → V.K) (m : ℕ) (σ : Fin (V.dim + 1) → V.K), 𝒜.size_bound_class g →
    K.good_kahler_form (φ • max_minors_matrix 𝒜.τ) → bounded_dependence_with_constant g 𝒜.τ φ → (∀ i, 𝒜.divisor_condition_divisor_valuation_covering_data g K i (κ i)) →
    A.auxiliary_sequence_condition m σ → m ≤ g → (∀ l, bounded_dependence_with_constant g 𝒜.τ (σ l)) → (∀ i, 𝒜.divisor_condition_divisor_valuation_covering_data g A i (a i)) →
  ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.pointed_stalk_hom F), (∀ i, P.pt ∈ (𝒜.U i).1) →
    has_small_degree_annihilator (e g n (finrank ℚ F)) (P.extend_eval_to_K ∘ 𝒜.τ) ∨
    ∀ (b : theory_with_continuous_lub F → Fin (q + 1)) (T : Finset (theory_with_continuous_lub F)) (Y W : T → V.X.IdealSheafData) (c : T → ℚ≥0)
      (h j : T → Fin g → V.K), (∀ w, 𝒜.norm_dominance P w (b w)) → (∀ w, manin_condition_with_exponent (Y w) (c w) (W w) ∧
        (c w).num + (c w).den ≤ g ∧ generates_ideal_on_affine_open (Y w) (𝒜.U (b w)) (h w) ∧ generates_ideal_on_affine_open (W w) (𝒜.U (b w)) (j w) ∧
        ∀ i, bounded_dependence_with_constant g 𝒜.τ (h w i) ∧ bounded_dependence_with_constant g 𝒜.τ (j w i)) →
      (∑ᶠ w : theory_with_continuous_lub F, -Real.log (w.norm (P.extend_eval_to_K (κ (b w))))) +
          ∑ w : T, (-(c w : ℝ) * Real.log (⨆ i, w.1.norm (P.extend_eval_to_K (h w i))) +
            Real.log (⨆ i, w.1.norm (P.extend_eval_to_K (j w i))) - w.1.local_height_weight) ≤
        1 / (n + 1) * (∑ᶠ w : theory_with_continuous_lub F, -Real.log (w.norm (P.extend_eval_to_K (a (b w))))) +
          err g n (finrank ℚ F) (Real.log |(discr F : ℝ)|)

def concrete_approximation_statement : Prop := diophantine_approximation_bound_height_bound_roth_theorem (fun g n d => error_bound_a_j (g + d) n) fun g n d L => L + error_bound_a_j (g + d) n

def diophantine_approximation_height_bound_expression : Prop := diophantine_approximation_bound_height_bound_roth_theorem (fun g n _ => error_bound_a_j g n) fun g n d L =>
  error_bound_a_j g n * (d * (1 + Real.log d) ^ error_bound_a_j g n + L)

def main_inequality_statement_diophantine_height_bounds_5 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : smooth_proper_scheme_over_field k) (K A : V.divisor_data) (p : ℕ) (Y W : Fin p → V.X.IdealSheafData)
    (c : Fin p → ℚ≥0), K.exists_good_kahler_form → A.polynomial_growth_condition_kahler_form_growth_conditions → (∀ i, manin_condition_with_exponent (Y i) (c i) (W i)) → ∀ ε : ℝ, 0 < ε →
  ∃ (B : ℕ) (Z : Closeds V.X), Z ≠ ⊤ ∧ ∀ (def_index_map lambda_slope : V.real_valued_invariant) (box_nat lift_p_exists : Fin p → V.real_valued_invariant),
    K.bounded_height_function def_index_map → A.bounded_height_function lambda_slope → (∀ i, bounded_height_function (Y i) (box_nat i)) →
    (∀ i, bounded_height_function (W i) (lift_p_exists i)) →
  ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.pointed_stalk_hom F), P.pt ∉ Z →
    ∀ (T : Finset (theory_with_continuous_lub F)) (j : T → Fin p),
      def_index_map.conductor_sum P + (∑ w : T, ((c (j w) : ℝ) * box_nat (j w) F P w - lift_p_exists (j w) F P w - w.1.local_height_weight)) / finrank k F ≤
        ε * lambda_slope.conductor_sum P + C * ((1 + Real.log (finrank ℚ F)) ^ B + Real.log |(discr F : ℝ)| / finrank ℚ F)

end bounded_height_framework.diophantine_height_bounds_3
