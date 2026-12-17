import Proofs.transcendence_degree_bounds_2
import Proofs.degree_bound_growth_iterate

noncomputable section
namespace bounded_height_framework.transcendence_degree_height_bounds
open diophantine_approximation_height_bounds NumberField MvPolynomial bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.height_bound_roth_theorem bounded_height_framework.height_bound_counting_lift bounded_height_framework.height_bound_valuation_framework
open bounded_height_framework.height_bound_counting_lift.error_bound_with_log_factor (property_monotone_degree_transcendence_basis_existence_3_3)

private theorem height_nonneg_height_reduction_main_theorem {E : Type} [Field E] [NumberField E] (x : E) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem growth_condition_monotone_transcendence_degree_height_bounds {G G' : ℕ → ℕ} (h : ∀ g, G g ≤ G' g) (hG : size_bound_class.inverse_and_integer_relation_preservation G) : size_bound_class.inverse_and_integer_relation_preservation G' := by
  intro E g x y hx hy
  obtain ⟨h1, h2, h3, h4, h5, reduction_coordinate_height_dichotomy⟩ := hG E g x y hx hy
  exact ⟨property_monotone_degree_transcendence_basis_existence_3_3 (h g) h1, property_monotone_degree_transcendence_basis_existence_3_3 (h g) h2, property_monotone_degree_transcendence_basis_existence_3_3 (h g) h3, property_monotone_degree_transcendence_basis_existence_3_3 (h g) h4,
    fun i => property_monotone_degree_transcendence_basis_existence_3_3 (h g) (h5 i), fun m hm => property_monotone_degree_transcendence_basis_existence_3_3 (h g) (reduction_coordinate_height_dichotomy m hm)⟩

private theorem diophantine_approx_growth_monotone {a : ℕ} {G G' : ℕ → ℕ} (h : ∀ g, G g ≤ G' g) {K : Type} [Field K] [CharZero K] {n : ℕ}
    {z : Fin n → K} (hG : closure_properties_transcendence_degree_height_bounds a G z) : closure_properties_transcendence_degree_height_bounds a G' z where
  quot := by
    intro g ι _ w x h1 h2 h3
    exact property_monotone_degree_transcendence_basis_existence_3_3 (h g) (hG.quot g ι w x h1 h2 h3)
  base := by
    intro g ι _ y x h1 h2 h3 h4
    exact property_monotone_degree_transcendence_basis_existence_3_3 (h g) (hG.base g ι y x h1 h2 h3 h4)
  det := by
    intro g M hM
    exact property_monotone_degree_transcendence_basis_existence_3_3 (h g) (hG.det g M hM)
  deriv := by
    intro g D x h1 h2
    exact property_monotone_degree_transcendence_basis_existence_3_3 (h g) (hG.deriv g D x h1 h2)

private theorem property_monotone_transcendence_degree_height_bounds_2 {G G' : ℕ → ℕ} (h : ∀ g, G g ≤ G' g) (hG : parametrized_height_bounds.log_height_bounds_2 G) :
    parametrized_height_bounds.log_height_bounds_2 G' := by
  intro g F τ _ _ _ w x R hR hk hx
  refine (hG g F τ w x R hR hk hx).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast h g) ?_)
  exact add_nonneg zero_le_one (Finset.sum_nonneg fun l _ => height_nonneg_height_reduction_main_theorem (w l))

private theorem property_monotone_transcendence_degree_height_bounds_3 {G G' : ℕ → ℕ} (h : ∀ g, G g ≤ G' g) (hG : height_bound_from_witness G) : height_bound_from_witness G' := by
  intro g F ι _ _ _ w x hx
  refine (hG g F ι w x hx).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast h g) ?_)
  exact add_nonneg zero_le_one (Finset.sum_nonneg fun l _ => height_nonneg_height_reduction_main_theorem (w l))

private theorem tower_function_monotone_transcendence_degree_height_bounds (a : ℕ) : Monotone (function_growth_bounds a) := fun b b' h => by
  unfold function_growth_bounds
  exact Nat.pow_le_pow_left (by omega) _

private theorem tower_lower_bound_exp (a b : ℕ) {k : ℕ} (hk : k ≤ 2 ^ (10 ^ 5 * (a + 1))) : (b + 2) ^ k ≤ function_growth_bounds a b := by
  unfold function_growth_bounds
  exact Nat.pow_le_pow_right (by omega) hk

private theorem bound_power_of_two (a : ℕ) {m : ℕ} (hm : m ≤ 100 * (a + 1)) : 2 ^ m ≤ 2 ^ (10 ^ 5 * (a + 1)) :=
  Nat.pow_le_pow_right (by norm_num) (hm.trans (Nat.mul_le_mul_right _ (by norm_num)))

private theorem tower_self_lower_bound (a b : ℕ) : b ≤ function_growth_bounds a b :=
  (Nat.le_add_right b 2).trans (by simpa using tower_lower_bound_exp a b (k := 1) Nat.one_le_two_pow)

private theorem tower_iterate_lower_bound (a : ℕ) {i : ℕ} (hi : 0 < i) (b : ℕ) : function_growth_bounds a b ≤ (function_growth_bounds a)^[i] b := by
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  rw [Function.iterate_succ_apply]
  exact Function.id_le_iterate_of_id_le (fun x => tower_self_lower_bound a x) j (function_growth_bounds a b)

private theorem tower_quartic_lower_bound (a b : ℕ) : (a + b + 2) ^ 4 ≤ function_growth_bounds a b := by
  have e0 : a + b + 2 ≤ (a + 1) * (b + 2) := by nlinarith
  have e1 : (a + 1) * (b + 2) ≤ 2 ^ a * (b + 2) := Nat.mul_le_mul_right _ Nat.lt_two_pow_self
  have e2 : 2 ^ a * (b + 2) ≤ (b + 2) ^ (a + 1) := by
    rw [pow_succ]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) a)
  have eval_rename_sum_inr_eq_aeval_map : (a + 1) * 4 ≤ 2 ^ (10 ^ 5 * (a + 1)) := by
    have f1 : (a + 1) * 4 ≤ 2 ^ (a + 1) * 4 := Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
    have f2 : 2 ^ (a + 1) * 4 = 2 ^ (a + 3) := by ring
    exact f1.trans (f2.le.trans (bound_power_of_two a (by omega)))
  calc (a + b + 2) ^ 4 ≤ ((b + 2) ^ (a + 1)) ^ 4 := Nat.pow_le_pow_left (e0.trans (e1.trans e2)) 4
    _ = (b + 2) ^ ((a + 1) * 4) := by rw [← pow_mul]
    _ ≤ function_growth_bounds a b := tower_lower_bound_exp a b eval_rename_sum_inr_eq_aeval_map

private theorem tower_power200_lower_bound (a b : ℕ) : (b + 2) ^ 200 ≤ function_growth_bounds a b :=
  tower_lower_bound_exp a b ((by norm_num : 200 ≤ 2 ^ 8).trans (bound_power_of_two a (by omega)))

private theorem iterate_nine_le_growth_bounds (hF : four_distinct_indices.growth_hierarchy_axioms_number_field_approximation_and_witt_vectors) (a b : ℕ) : (four_distinct_indices.tower_growth_function_number_field_approximation_and_witt_vectors 0)^[9] b ≤ function_growth_bounds a b := by
  have h := (hF 0).2.1 9 b
  rw [Nat.zero_add, Nat.zero_add] at h
  refine h.trans (tower_lower_bound_exp a b ?_)
  calc 11 ^ (2 * 9) ≤ (2 ^ 4) ^ (2 * 9) := Nat.pow_le_pow_left (by norm_num) _
    _ = 2 ^ (4 * (2 * 9)) := by rw [← pow_mul]
    _ ≤ 2 ^ (10 ^ 5 * (a + 1)) := bound_power_of_two a (by omega)

theorem main_result_via_chain_three : transcendence_degree_height_bounds.main_theorem_chain_3_transcendence_degree_height_bounds := by
  intro hF h_extra_19 bound_result hR hQ a i hi
  have hle := tower_iterate_lower_bound a hi
  refine ⟨(tower_function_monotone_transcendence_degree_height_bounds a).iterate i, fun b => (tower_quartic_lower_bound a b).trans (hle b),
    growth_condition_monotone_transcendence_degree_height_bounds (fun g => (tower_power200_lower_bound a g).trans (hle g)) h_extra_19, ?_,
    property_monotone_transcendence_degree_height_bounds_2 (fun g => (iterate_nine_le_growth_bounds hF a g).trans (hle g)) hR,
    property_monotone_transcendence_degree_height_bounds_3 (fun g => (iterate_nine_le_growth_bounds hF a g).trans (hle g)) hQ⟩
  intro K _ _ n z hz hn
  exact diophantine_approx_growth_monotone hle (bound_result a K n z hz hn)

end bounded_height_framework.transcendence_degree_height_bounds
