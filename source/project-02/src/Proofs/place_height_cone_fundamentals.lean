import Proofs.cone_valuation_height_bounds
import Proofs.dixon_abc_height_bounds

noncomputable section

namespace bounded_height_framework.height_bound_conjectures_2.Cone
open MvPolynomial NumberField Height Module Real bounded_height_framework.V.algebraic_independence_bounding reduction_axioms adelic_structure

abbrev valuation_subring_data_reduced_basis_valuation (F : Type) [Field F] [NumberField F] : Type := InfinitePlace F ⊕ FinitePlace F

namespace valuation_subring_data_reduced_basis_valuation
variable {F : Type} [Field F] [NumberField F]

def norm : valuation_subring_data_reduced_basis_valuation F → F → ℝ
  | .inl v, x => v x ^ v.mult
  | .inr v, x => v x

def cone_height : valuation_subring_data_reduced_basis_valuation F → ℝ
  | .inl _ => 0
  | .inr v => log (Ideal.absNorm v.maximalIdeal.asIdeal)

def bound (w : valuation_subring_data_reduced_basis_valuation F) (N : ℕ+) : ℝ := max (w.norm ((N : ℕ) : F)) (w.norm ((N : ℕ) : F))⁻¹

open Classical in
def cone_relative_height {ι : Type} (w : valuation_subring_data_reduced_basis_valuation F) (u : ι → F) : ℝ := if ∃ i, w.norm (u i) ≠ 1 then w.cone_height else 0
end valuation_subring_data_reduced_basis_valuation

def nat_factorial (g : ℕ) : ℕ+ := ⟨g.factorial, g.factorial_pos⟩

structure ring_hom_data (K F : Type) [Field K] [Field F] where
  A : Subring K
  φ : A →+* F

open Classical in
def ring_hom_data.val {K F : Type} [Field K] [Field F] (z : ring_hom_data K F) (y : K) : F := if h : y ∈ z.A then z.φ ⟨y, h⟩ else 0

section
variable (F : Type) {E : Type} [Field F] [Field E] [Algebra F E]

def place_factors_through_base (v : E → ℝ) (T : Set E) : Prop := ∀ a ∈ IntermediateField.adjoin F T, ∃ b : F, v a = v (algebraMap F E b)

def ext_height_bound_structure [NumberField E] (v : FinitePlace E) (c : ℝ) : Prop :=
  ∃ a ≠ (0 : F), v (algebraMap F E a) < 1 ∧ c ≤ valuation_subring_data_reduced_basis_valuation.cone_height (.inr v) + log (v (algebraMap F E a))
end

namespace transcendence_cone_data
variable {n : ℕ} (X : transcendence_cone_data n) {E : Type} [Field E] (z : ring_hom_data X.K E)

def good_hypothesis (e : ℕ) : Prop := ∀ f, bounded_dependence_with_constant e X.τ f → f ∈ z.A
def base_change_fiber_data (s : ℕ) (u : Fin n → X.K) : Prop := (∀ l, bounded_dependence_with_constant s X.τ (u l)) ∧ log_sum_over_places X.D u ≠ 0
def Over (F : Type) [Field F] [Algebra F E] (s : ℕ) : Prop := n ≤ s ∧ (∀ l, z.val (X.τ l) ∈ (algebraMap F E).range) ∧
  ∃ (r : ℕ) (w : Fin r → X.K), X.good_tuple_structure_truncated_gauge_approximation s w ∧ gen w = ⊤ ∧ IntermediateField.adjoin F (Set.range (z.val ∘ w)) = ⊤

variable [NumberField E]

def log_height_with_one : ℝ := logHeight (Fin.cons 1 (z.val ∘ X.τ) : Fin (n + 1) → E)
def place_weight_cone_valuation_height_bounds (w : valuation_subring_data_reduced_basis_valuation E) (u : Fin n → X.K) : ℝ := log (w.norm (z.val (log_sum_over_places X.D u))) - w.cone_relative_height (z.val ∘ u)
def norm_bound_term (w : valuation_subring_data_reduced_basis_valuation E) (m : ℕ) (b : X.K) : ℝ := log⁺ (w.norm (z.val b)) + 2 * m * ∑ l, log⁺ (w.norm (z.val (X.τ l)))
def solution_point_data (P : ∀ {r : ℕ}, (Fin r → X.K) → ℕ → X.K → Prop) (val : X.K → E) (w : valuation_subring_data_reduced_basis_valuation E) (s m : ℕ) (b : X.K) : Prop :=
  b ≠ 0 ∧ bounded_dependence_with_constant s X.τ b ∧ ∃ (r : ℕ) (t : Fin r → X.K), X.good_tuple_structure_truncated_gauge_approximation s t ∧ (∀ j, w.norm (val (t j)) ≤ 1) ∧ P t m b
def regular_at_point (F : Type) [Field F] [Algebra F E] (v : FinitePlace E) (s m : ℕ) (b : X.K) : Prop :=
  ∃ (Y : transcendence_cone_data n) (ι : Y.K →+* X.K) (r : ℕ) (w : Fin r → Y.K) (b' : Y.K), ι ∘ Y.τ = X.τ ∧ Y.good_tuple_structure_truncated_gauge_approximation s w ∧ gen w = ⊤ ∧
    place_factors_through_base F v (Set.range (z.val ∘ ι ∘ w)) ∧ ι b' = b ∧ Y.solution_point_data Y.is_rational_function_at_c (z.val ∘ ι) (.inr v) s m b'
end transcendence_cone_data

def main_hypotheses_bundle_main_approximation_theorem : Prop := ∀ (F : Type) [Field F] [NumberField F],
  (∀ (w : valuation_subring_data_reduced_basis_valuation F) (x y : F), w.norm (x * y) = w.norm x * w.norm y ∧ w.norm x⁻¹ = (w.norm x)⁻¹ ∧ 0 ≤ w.norm x ∧
    (w.norm x = 0 ↔ x = 0) ∧ w.norm (x + y) ≤ w.bound 2 * max (w.norm x) (w.norm y)) ∧
  (∀ (w : valuation_subring_data_reduced_basis_valuation F) (N N' : ℕ+), 1 ≤ w.bound N ∧ w.bound (N * N') = w.bound N * w.bound N' ∧ 0 ≤ w.cone_height ∧
    (w.bound N ≠ 1 → w.cone_height ≤ log (w.bound N))) ∧
  (∀ x : F, x ≠ 0 → {w : valuation_subring_data_reduced_basis_valuation F | w.norm x ≠ 1}.Finite ∧ ∑ᶠ w : valuation_subring_data_reduced_basis_valuation F, log (w.norm x) = 0) ∧
  (∀ N : ℕ+, ∑ᶠ w : valuation_subring_data_reduced_basis_valuation F, log (w.bound N) = 2 * finrank ℚ F * log (N : ℕ)) ∧
  ∀ (ι : Type) [Fintype ι] (x : ι → F), x ≠ 0 → logHeight x = ∑ᶠ w : valuation_subring_data_reduced_basis_valuation F, log (⨆ i, w.norm (x i))

def iterative_approximation_estimates : Prop := ∀ (E : Type) [Field E] [NumberField E] (v : FinitePlace E),
  (∃ ϖ ≠ (0 : E), v ϖ < 1 ∧ log (v ϖ) = -valuation_subring_data_reduced_basis_valuation.cone_height (.inr v) ∧ ∀ x, v x < 1 → v x ≤ v ϖ) ∧
  ∀ (F : Type) [Field F] [NumberField F] [Algebra F E], ∃ (w : FinitePlace F) (k : ℕ), 0 < k ∧ v ∈ gen_set_at_j E {w} ∧
    ∀ x, v (algebraMap F E x) = w x ^ k

def hensel_lift_condition_cone_fundamental_theory : Prop := ∀ (F E : Type) [Field F] [Field E] [NumberField E] [Algebra F E] (v : FinitePlace E)
  (T : Set E) (θ : E) (P : Polynomial E), place_factors_through_base F v T → P.Monic →
  (∀ i, P.coeff i ∈ IntermediateField.adjoin F T ∧ v (P.coeff i) ≤ 1) → P.eval θ = 0 → v (P.derivative.eval θ) = 1 →
    place_factors_through_base F v (insert θ T)

def counting_estimate_sieve : Prop := ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] [IsGalois F E]
  (S : Set (FinitePlace F)) (N : ℕ), S.Finite → 0 < N → ∃ c : FinitePlace E → ℝ, c.support.Finite ∧
    (∀ v, (v ∈ gen_set_at_j E S ∨ v (N : E) ≠ 1 → c v = valuation_subring_data_reduced_basis_valuation.cone_height (.inr v)) ∧ (place_factors_through_base F v Set.univ → 0 ≤ c v) ∧
      ∀ c', ext_height_bound_structure F v c' → c' ≤ c v) ∧
    ∑ᶠ v, c v + log |(discr E : ℝ)| ≤
      finrank F E * (sum_log_abs_norm_places S + log |(discr F : ℝ)|) + finrank ℚ E * (log N + log (finrank F E))

variable (G : ℕ → ℕ)

def main_height_inequality_cone_fundamental_theory : Prop := ∀ (s n r : ℕ) (X : transcendence_cone_data n) (x : Fin (r + 1) → X.K), x 0 = 1 → (∀ b, x b ≠ 0) → gen x = ⊤ →
  (∀ l, ∃ b, x b = X.τ l) → X.good_tuple_structure_truncated_gauge_approximation s x → ∀ (E : Type) [Field E] [NumberField E] (z : ring_hom_data X.K E),
  X.good_hypothesis z (G (s + finrank ℚ E)) → bounded_algebraic_dependence (G (s + finrank ℚ E)) (z.val ∘ X.τ) ∨ ∀ ℓ : valuation_subring_data_reduced_basis_valuation E → ℝ,
    ℓ.support.Finite → (∀ w, ∃ u, X.base_change_fiber_data s u ∧ ℓ w ≤ X.place_weight_cone_valuation_height_bounds z w u + log (w.bound (nat_factorial s))) →
      ∑ᶠ w, ℓ w ≤ 1 / (s + 1) * logHeight (z.val ∘ x) + (log |(discr E : ℝ)| + G (s + finrank ℚ E))

def cone_global_height_bound_cone_fundamental_theory_2 : Prop := ∀ (s n m : ℕ) (X : transcendence_cone_data n) (b : X.K) (E : Type) [Field E] [NumberField E] (z : ring_hom_data X.K E)
  (w : valuation_subring_data_reduced_basis_valuation E), has_rational_expansion s X.τ → m ≤ s → X.good_hypothesis z (G s) →
  (X.solution_point_data X.has_bounded_lift z.val w s m b → ∃ u, X.base_change_fiber_data (G s) u ∧
    log (w.norm (z.val b)) ≤ m * (X.place_weight_cone_valuation_height_bounds z w u + w.cone_height) + log (w.bound (nat_factorial (G s)))) ∧
  (X.solution_point_data X.is_rational_function_at_c z.val w s m b → ∃ u, X.base_change_fiber_data (G s) u ∧
    log (w.norm (z.val b)) ≤ m * X.place_weight_cone_valuation_height_bounds z w u + log (w.bound (nat_factorial (G s))) + X.norm_bound_term z w m b / (s + 1))

def evaluation_at_maximal_ideal : Prop := ∀ (s n : ℕ) (X : transcendence_cone_data n) (E : Type) [Field E] (z : ring_hom_data X.K E), n ≤ s → X.good_hypothesis z (G s) →
  ¬ bounded_algebraic_dependence s (z.val ∘ X.τ) ∧ (∀ x ≠ (0 : X.K), bounded_dependence_with_constant s X.τ x → z.val x ≠ 0 ∧ z.val x⁻¹ = (z.val x)⁻¹) ∧
  ∀ (ι : Type) [Fintype ι] (w : ι → X.K), (∀ i, bounded_dependence_with_constant s X.τ (w i)) →
    (∀ p : MvPolynomial ι ℤ, z.val (aeval w p) = aeval (z.val ∘ w) p ∧
      (bounded_height_number_field_structure s p → aeval (z.val ∘ w) p = 0 → aeval w p = 0)) ∧
    (Fintype.card ι ≤ s → ∀ x ∈ gen w, bounded_dependence_with_constant s X.τ x → z.val x ∈ Subfield.closure (Set.range (z.val ∘ w)))

def cone_finite_weight_bound : Prop := ∀ (s n : ℕ) (X : transcendence_cone_data n) (E : Type) [Field E] [NumberField E] (z : ring_hom_data X.K E), n ≤ s →
  X.good_hypothesis z (G s) → ∃ c : valuation_subring_data_reduced_basis_valuation E → ℝ, c.support.Finite ∧ ∑ᶠ w, c w ≤ G s * (finrank ℚ E + X.log_height_with_one z) ∧
    ∀ w, 0 ≤ c w ∧ ∀ x, bounded_dependence_with_constant s X.τ x → log (w.norm (z.val x)) ≤ c w

def cone_val_unit_reduction : Prop := ∀ (s n : ℕ) (X : transcendence_cone_data n) (E : Type) [Field E] [NumberField E] (z : ring_hom_data X.K E) (v : FinitePlace E)
  (u : Fin n → X.K) (x : X.K), has_rational_expansion s X.τ → X.good_hypothesis z (G s) → v ((G s).factorial : E) = 1 → X.base_change_fiber_data s u →
  (∀ l, v (z.val (u l)) = 1) → bounded_dependence_with_constant s X.τ x → 1 < v (z.val x) → ∃ u' c, X.base_change_fiber_data (G s) u' ∧ c ∈ gen u ∧
    bounded_dependence_with_constant (G s) X.τ c ∧ log_sum_over_places X.D u = c * log_sum_over_places X.D u' ∧ v (z.val c) < 1

def cone_over_field_trivial_valuation : Prop := ∀ (s n : ℕ) (X : transcendence_cone_data n) (F E : Type) [Field F] [Field E] [NumberField E] [Algebra F E]
  (z : ring_hom_data X.K E) (v : FinitePlace E), X.Over z F s → X.good_hypothesis z (G s) →
  (∀ x, bounded_dependence_with_constant (G s) X.τ x → v (z.val x) ≤ 1) → place_factors_through_base F v Set.univ

def cone_local_height_bound_cone_fundamental_theory_2 : Prop := ∀ (s n m : ℕ) (X : transcendence_cone_data n) (b : X.K) (F E : Type) [Field F] [Field E] [NumberField E]
  [Algebra F E] (z : ring_hom_data X.K E) (v : FinitePlace E), n ≤ s → m ≤ s → X.good_hypothesis z (G s) →
  v ((G s).factorial : E) = 1 → X.regular_at_point z F v s m b → ∃ u c, X.base_change_fiber_data (G s) u ∧
    place_factors_through_base F v (Set.range (z.val ∘ u)) ∧ (c = 0 ∧ (∀ l, v (z.val (u l)) = 1) ∨ ext_height_bound_structure F v c) ∧
      log (v (z.val b)) ≤ m * (X.place_weight_cone_valuation_height_bounds z (.inr v) u + c) + X.norm_bound_term z (.inr v) m b / (s + 1)

def reduction_data_structure_linear_recurrence_and_polynomial_bounds : Prop := ∀ (s n m : ℕ) (X : transcendence_cone_data n) (b : X.K) (F E : Type) [Field F] [Field E] [NumberField E]
  [Algebra F E] (z : ring_hom_data X.K E) (v : FinitePlace E), X.Over z F s → m ≤ s → X.good_hypothesis z (G s) →
  v ((G s).factorial : E) = 1 → X.regular_at_point z F v s m b → ∃ u c, X.base_change_fiber_data (G s) u ∧
    (c = 0 ∧ place_factors_through_base F v Set.univ ∨ ext_height_bound_structure F v c) ∧
      log (v (z.val b)) ≤ m * (X.place_weight_cone_valuation_height_bounds z (.inr v) u + c) + X.norm_bound_term z (.inr v) m b / (s + 1)

def cone_sum_of_place_bounds : Prop := ∀ (s n : ℕ) (X : transcendence_cone_data n) (E : Type) [Field E] [NumberField E] (z : ring_hom_data X.K E), has_rational_expansion s X.τ →
  finrank ℚ E ≤ s → X.good_hypothesis z (G s) → ∀ ℓ : valuation_subring_data_reduced_basis_valuation E → ℝ, ℓ.support.Finite →
    (∀ w, ∃ u, X.base_change_fiber_data s u ∧ ℓ w ≤ X.place_weight_cone_valuation_height_bounds z w u + log (w.bound (nat_factorial s))) →
      ∑ᶠ w, ℓ w ≤ X.log_height_with_one z / (s + 1) + log |(discr E : ℝ)| + G s

def cone_galois_summation_bound : Prop := ∀ s : ℕ, ∃ N : ℕ, s.factorial ∣ N ∧ ∀ (n m : ℕ) (X : transcendence_cone_data n) (F E : Type) [Field F]
  [NumberField F] [Field E] [NumberField E] [Algebra F E] [IsGalois F E] (z : ring_hom_data X.K E) (S : Set (FinitePlace F))
  (b : valuation_subring_data_reduced_basis_valuation E → X.K), X.Over z F s → 0 < m → m ≤ s → finrank ℚ E ≤ s → X.good_hypothesis z (G s) → S.Finite →
  {w : valuation_subring_data_reduced_basis_valuation E | w.norm (z.val (b w)) ≠ 1}.Finite → (∀ v, X.solution_point_data X.has_bounded_lift z.val (.inl v) s m (b (.inl v))) →
  (∀ v : FinitePlace E, (v ∈ gen_set_at_j E S ∨ v (N : E) ≠ 1 → X.solution_point_data X.has_bounded_lift z.val (.inr v) s m (b (.inr v))) ∧
    (v ∉ gen_set_at_j E S → v (N : E) = 1 → X.regular_at_point z F v s m (b (.inr v)))) →
    ∑ᶠ w : valuation_subring_data_reduced_basis_valuation E, log (w.norm (z.val (b w))) ≤
      m * (finrank F E * (sum_log_abs_norm_places S + log |(discr F : ℝ)|)) + X.log_height_with_one z + G s

def cone_main_implication_cone_fundamental_theory_3 : Prop := conductor_properties_conjecture → discriminant_conductor_inequality → composite_algebraic_properties_structure.sum_log_bound_dixon_abc_height_bounds → iterative_approximation_estimates → counting_estimate_sieve
def nonarchimedean_place_implies_hensel_lift : Prop := iterative_approximation_estimates → hensel_lift_condition_cone_fundamental_theory
def cone_lift_preserves_embedding : Prop := ∀ G G', Lift G G' → has_nat_size.entropy_admissibility G → evaluation_at_maximal_ideal G'
def cone_lift_preserves_weight_bound : Prop := main_hypotheses_bundle_main_approximation_theorem → ∀ G G', Lift G G' → nonarchimedean_log_bound G → evaluation_at_maximal_ideal G → cone_finite_weight_bound G'
def cone_lift_preserves_val_reduction : Prop := jacobian_factorization_lift_preservation_main_theorems → ∀ G G', Lift G G' → has_nat_size.entropy_admissibility G → evaluation_at_maximal_ideal G → cone_val_unit_reduction G'
def cone_lift_preserves_over_triviality : Prop := hensel_lift_condition_cone_fundamental_theory → ∀ G G', Lift G G' → has_nat_size.entropy_admissibility G → existence_monic_witness G → evaluation_at_maximal_ideal G →
  cone_over_field_trivial_valuation G'
def cone_lift_preserves_local_height_cone_fundamental_theory_2 : Prop := cone_universality_property → iterative_approximation_estimates → ∀ G G', Lift G G' → has_nat_size.entropy_admissibility G → evaluation_at_maximal_ideal G → cone_global_height_bound_cone_fundamental_theory_2 G →
  cone_local_height_bound_cone_fundamental_theory_2 G'
def cone_lift_preserves_house_bound_cone_fundamental_theory_3 : Prop := main_hypotheses_bundle_main_approximation_theorem → ∀ G G', Lift G G' → has_nat_size.entropy_admissibility G → evaluation_at_maximal_ideal G → cone_val_unit_reduction G → cone_over_field_trivial_valuation G →
  cone_local_height_bound_cone_fundamental_theory_2 G → reduction_data_structure_linear_recurrence_and_polynomial_bounds G'
def cone_lift_preserves_another_property_cone_fundamental_theory_2 : Prop := main_hypotheses_bundle_main_approximation_theorem → cone_generating_tuple_property → ∀ G G', Lift G G' → evaluation_at_maximal_ideal G → cone_finite_weight_bound G → main_height_inequality_cone_fundamental_theory G →
  cone_sum_of_place_bounds G'
def cone_lift_preserves_combined_property_cone_fundamental_theory_2 : Prop := main_hypotheses_bundle_main_approximation_theorem → cone_universality_property → counting_estimate_sieve → ∀ G G', Lift G G' → cone_finite_weight_bound G → cone_global_height_bound_cone_fundamental_theory_2 G →
  reduction_data_structure_linear_recurrence_and_polynomial_bounds G → cone_sum_of_place_bounds G → cone_galois_summation_bound G'

end bounded_height_framework.height_bound_conjectures_2.Cone
