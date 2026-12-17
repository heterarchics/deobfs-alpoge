import Proofs.sieve_height_bounds
import Proofs.q_power_monotonicity_3
import Proofs.axiom_conjunction_holds

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions
open bounded_height_framework.E (integer_valued_function realizes_L bounded_prime_predicate transformed_process good_polynomial_condition_approximation_framework approximation_data_structure_inner_product_convergence entropy_bound_with_query_costs local_implies_encoding_exists approximation_update_dependent_function_approximation_framework composition_of_relations_via_group_element)
open bounded_height_framework.E.sieve_parameter_context (primrec_fst_of_tuple)

namespace carry_property

variable {𝒜 : Type}

def update_field_def [DecidableEq 𝒜] (f : (𝒜 → ℤ) → 𝒜 → ℤ) (Z : 𝒜 → integer_valued_function) (t : Finset 𝒜) : 𝒜 → integer_valued_function :=
  fun α ω => Z α ω + if α ∈ t then f (fun β => Z β ω) α else 0

theorem update_empty_is_identity [DecidableEq 𝒜] (f : (𝒜 → ℤ) → 𝒜 → ℤ) (Z : 𝒜 → integer_valued_function) : update_field_def f Z ∅ = Z := by
  funext α ω
  simp [update_field_def]

theorem update_univ_equals_shift [Fintype 𝒜] [DecidableEq 𝒜] (f : (𝒜 → ℤ) → 𝒜 → ℤ) (Z : 𝒜 → integer_valued_function) :
    update_field_def f Z Finset.univ = primrec_fst_of_tuple (fun v => v + f v) Z := by
  funext α ω
  simp [update_field_def, primrec_fst_of_tuple]

theorem update_preserves_outside_set [DecidableEq 𝒜] {s : Set 𝒜} {f : (𝒜 → ℤ) → 𝒜 → ℤ}
    (rational_in_zmultiples_implies_zero : ∀ v, ∀ α ∉ s, f v α = 0)
    (Z : 𝒜 → integer_valued_function) (t : Finset 𝒜) (ω : saturation_set) {β : 𝒜} (hβ : β ∉ s) : update_field_def f Z t β ω = Z β ω := by
  simp [update_field_def, rational_in_zmultiples_implies_zero _ β hβ]

theorem update_insert_step [DecidableEq 𝒜] {s : Set 𝒜} {f : (𝒜 → ℤ) → 𝒜 → ℤ}
    (bilinear_form_sub_left : ∀ α, DependsOn (fun v => f v α) sᶜ) (rational_in_zmultiples_implies_zero : ∀ v, ∀ α ∉ s, f v α = 0)
    (Z : 𝒜 → integer_valued_function) {a : 𝒜} {t : Finset 𝒜} (ha : a ∉ t) :
    update_field_def f Z (insert a t) = Function.update (update_field_def f Z t) a
      (fun ω => update_field_def f Z t a ω + f (fun β => update_field_def f Z t β ω) a) := by
  funext α ω
  have key : f (fun β => update_field_def f Z t β ω) a = f (fun β => Z β ω) a :=
    bilinear_form_sub_left a fun β hβ => update_preserves_outside_set rational_in_zmultiples_implies_zero Z t ω hβ
  by_cases h : α = a
  · subst h
    simp only [Function.update_self]
    rw [key]
    simp [update_field_def, ha]
  · simp [update_field_def, h]

theorem depends_on_complement {s : Set 𝒜} {f : (𝒜 → ℤ) → 𝒜 → ℤ}
    (bilinear_form_sub_left : ∀ α, DependsOn (fun v => f v α) sᶜ) (rational_in_zmultiples_implies_zero : ∀ v, ∀ α ∉ s, f v α = 0) (a : 𝒜) :
    DependsOn (fun v => f v a) ({a}ᶜ : Set 𝒜) := by
  by_cases ha : a ∈ s
  · refine (bilinear_form_sub_left a).mono fun β hβ => ?_
    rintro rfl
    exact hβ ha
  · intro v w _
    simp only [rational_in_zmultiples_implies_zero v a ha, rational_in_zmultiples_implies_zero w a ha]

theorem update_discrepancy_bound [Fintype 𝒜] [DecidableEq 𝒜] (hAdd : approximation_update_dependent_function_approximation_framework) {Z : 𝒜 → integer_valued_function} {z : 𝒜 → ℝ} {x : ℝ}
    (one_point_weighted_sum_probabilistic_independence_bounds : realizes_L Z z 0)
    {s : Set 𝒜} {f : (𝒜 → ℤ) → 𝒜 → ℤ}
    (bilinear_form_sub_left : ∀ α, DependsOn (fun v => f v α) sᶜ) (rational_in_zmultiples_implies_zero : ∀ v, ∀ α ∉ s, f v α = 0)
    (height_product_bound_height_invariance_and_dependence : ∀ v : 𝒜 → ℤ, (∀ β, |(v β : ℝ)| ≤ Real.exp (z β)) →
      ∀ α, |(f v α : ℝ)| ≤ Real.exp (z α - x))
    (t : Finset 𝒜) : realizes_L (update_field_def f Z t) z (t.card * (2 * Real.exp (-x))) := by
  induction t using Finset.induction_on with
  | empty => simpa [update_empty_is_identity] using one_point_weighted_sum_probabilistic_independence_bounds
  | insert a t ha ih =>
    have h := hAdd (update_field_def f Z t) z _ ih a (fun v => f v a)
      (depends_on_complement bilinear_form_sub_left rational_in_zmultiples_implies_zero a) (Real.exp (z a - x)) fun v boolean_component_weight => height_product_bound_height_invariance_and_dependence v boolean_component_weight a
    rw [← update_insert_step bilinear_form_sub_left rational_in_zmultiples_implies_zero Z ha] at h
    have e : 2 * Real.exp (z a - x) / Real.exp (z a) = 2 * Real.exp (-x) := by
      rw [mul_div_assoc, ← Real.exp_sub]
      congr 2
      ring
    refine ⟨h.1, h.2.trans (le_of_eq ?_)⟩
    rw [e, Finset.card_insert_of_notMem ha]
    push_cast
    ring

theorem pow_le_exp_mul {p : ℕ} (hp : 0 < p) {linear_poly_t : ℝ} (h : Real.log p ≤ linear_poly_t) (n : ℕ) :
    ((p ^ n : ℕ) : ℝ) ≤ Real.exp (n * linear_poly_t) := by
  have h1 : (p : ℝ) ≤ Real.exp linear_poly_t := (Real.log_le_iff_le_exp (by exact_mod_cast hp)).1 h
  rw [Real.exp_nat_mul]
  push_cast
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) h1 n

theorem sum_exp_bound [Fintype 𝒜] {z : 𝒜 → ℝ} {x L : ℝ} (hx : ∀ α, x ≤ z α) {q : ℕ}
    (hq : (q : ℝ) ≤ Real.exp L) :
    ∑ α : 𝒜, (if q = 1 then 0 else 2 * (q : ℝ) / Real.exp (z α)) ≤
      2 * Fintype.card 𝒜 * Real.exp (L - x) := by
  have term : ∀ α : 𝒜, (if q = 1 then 0 else 2 * (q : ℝ) / Real.exp (z α)) ≤
      2 * Real.exp (L - x) := by
    intro α
    split_ifs
    · positivity
    · calc 2 * (q : ℝ) / Real.exp (z α) ≤ 2 * (q : ℝ) / Real.exp x :=
            div_le_div_of_nonneg_left (by positivity) (Real.exp_pos x)
              (Real.exp_le_exp.2 (hx α))
        _ ≤ 2 * Real.exp L / Real.exp x := by gcongr
        _ = 2 * Real.exp (L - x) := by rw [Real.exp_sub]; ring
  calc ∑ α : 𝒜, (if q = 1 then 0 else 2 * (q : ℝ) / Real.exp (z α))
      ≤ ∑ _α : 𝒜, 2 * Real.exp (L - x) := Finset.sum_le_sum fun α _ => term α
    _ = 2 * Fintype.card 𝒜 * Real.exp (L - x) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring

end carry_property

open carry_property in
theorem is_sieve_bilinear_intersection_axioms : carry_property_alias := by
  obtain ⟨-, -, -, -, -, -, hAdd, -, -, -, -, -, -, -, h_prop_4, obtain_destructured, -, -, -, -, -, -, -, -, -, -, -,
    -, -, h_all_axioms_hold⟩ := bounded_height_framework.E.all_axioms_conjunction_holds
  intro 𝒜 _ _ Z z x one_point_weighted_sum_probabilistic_independence_bounds
  refine ⟨fun {A} {n} S hx => ?_, fun s f bilinear_form_sub_left rational_in_zmultiples_implies_zero height_product_bound_height_invariance_and_dependence => ?_⟩
  · intro P hP
    have hp : 0 < (P.1 : ℕ) := P.1.2.pos
    have hR := h_prop_4 Z z 0 one_point_weighted_sum_probabilistic_independence_bounds (fun _ => (P.1 : ℕ) ^ n) fun _ => Nat.one_le_pow _ _ hp
    have hR' : approximation_data_structure_inner_product_convergence Z (fun _ => (P.1 : ℕ) ^ n) (2 * Fintype.card 𝒜 * Real.exp (n * S.linear_poly_t - x)) := by
      unfold approximation_data_structure_inner_product_convergence at hR ⊢
      refine hR.trans ?_
      rw [zero_add]
      exact sum_exp_bound hx (pow_le_exp_mul hp (S.hP P hP).2 n)
    exact obtain_destructured _ Z _ one_point_weighted_sum_probabilistic_independence_bounds.1 hR'
  · obtain ⟨g, hg⟩ := h_all_axioms_hold Z _ z 0 _ one_point_weighted_sum_probabilistic_independence_bounds (update_discrepancy_bound hAdd one_point_weighted_sum_probabilistic_independence_bounds bilinear_form_sub_left rational_in_zmultiples_implies_zero height_product_bound_height_invariance_and_dependence Finset.univ)
    refine ⟨g, ?_⟩
    rw [update_univ_equals_shift] at hg
    unfold bounded_prime_predicate at hg ⊢
    refine hg.trans (le_of_eq ?_)
    rw [Finset.card_univ]
    ring

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms
