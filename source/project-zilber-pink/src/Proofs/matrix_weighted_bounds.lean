import Proofs.symmetric_matrix_weighted_bounds

set_option autoImplicit false
noncomputable section
namespace approximation_growth_bounds.P
open matrix_quadratic_form_bounds Matrix Complex
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (upper_triangle_function finset_inr_univ sym restrict_upper transcendence_flatness_framework)
variable {g M : ℕ} {w w' : upper_triangle_function g → ℝ} {f f' : upper_triangle_function g → ℂ} {n n' a b c : ℤ} {F F' : upper_triangle_function g → triplet_structure g} {v : upper_triangle_function g}

namespace grid_pair

def algebraic_structure_data_centralizer_adjoin_approximation (n a b : ℤ) (F : upper_triangle_function g → triplet_structure g) : Prop :=
  ∀ i j, bounded_degree_condition_witness_weighted_valuation (fun v => (q_nonneg g : ℝ) ^ n * ((tail_2 v i i ^ 2) ^ a * (tail_2 v j j ^ 2) ^ b)) fun v => F v i j

theorem algebraic_structure_data_centralizer_adjoin_approximation.T (h : algebraic_structure_data_centralizer_adjoin_approximation n a b F) : algebraic_structure_data_centralizer_adjoin_approximation n b a fun v => (F v)ᵀ := fun i j => by
  simpa only [transpose_apply, mul_comm (_ ^ a)] using h j i

variable (tm : TM)
include tm

theorem mono (h : bounded_degree_condition_witness_weighted_valuation w f) (l : ∀ v ∈ divisibility_structure g, w v ≤ w' v) : bounded_degree_condition_witness_weighted_valuation w' f := ((tm g w w' f f).2.2.1 h).1 l
theorem congr (h : bounded_degree_condition_witness_weighted_valuation w f) (e : ∀ v ∈ divisibility_structure g, f v = f' v) : bounded_degree_condition_witness_weighted_valuation w f' := ((tm g w w f f').2.2.1 h).2.1 e
theorem add (h : bounded_degree_condition_witness_weighted_valuation w f) (h' : bounded_degree_condition_witness_weighted_valuation w' f') : bounded_degree_condition_witness_weighted_valuation (fun v => w v + w' v) fun v => f v + f' v :=
  (((tm g w w' f f').2.2.1 h).2.2.1 h').1
theorem mul (h : bounded_degree_condition_witness_weighted_valuation w f) (h' : bounded_degree_condition_witness_weighted_valuation w' f') : bounded_degree_condition_witness_weighted_valuation (fun v => 2 * (w v * w' v)) fun v => f v * f' v :=
  (((tm g w w' f f').2.2.1 h).2.2.1 h').2
theorem const (z : ℂ) : bounded_degree_condition_witness_weighted_valuation (fun _ : upper_triangle_function g => ‖z‖) fun _ => z := (tm g 0 0 0 0).1 z
omit tm in
theorem neg_2 (h : bounded_degree_condition_witness_weighted_valuation w f) : bounded_degree_condition_witness_weighted_valuation w fun v => -f v := fun v boolean_component_weight =>
  ⟨(h v boolean_component_weight).1.neg, (norm_neg _).trans_le (h v boolean_component_weight).2.1, fun Δ => by simpa [fderiv_fun_neg] using (h v boolean_component_weight).2.2 Δ⟩
theorem height_sum_le_bounded_arithmetic_instances_3 {ι : Type} (s : Finset ι) {G : ι → upper_triangle_function g → ℂ} (h : ∀ i, bounded_degree_condition_witness_weighted_valuation w (G i)) :
    bounded_degree_condition_witness_weighted_valuation (fun v => s.card * w v) fun v => ∑ i ∈ s, G i v := by
  induction s using Finset.cons_induction_on with
  | empty => simpa using const (g := g) tm 0
  | cons i s hi ih => exact congr tm (mono tm (add tm (h i) ih) fun v _ => by
      rw [Finset.card_cons]; push_cast; linarith) fun v _ => by rw [Finset.sum_cons]

theorem algebraic_structure_data_centralizer_adjoin_approximation.approximate_function {κ : ℝ} (hκ : κ ≤ q_nonneg g) (h : ∀ i j, bounded_degree_condition_witness_weighted_valuation (fun v => κ * ((q_nonneg g : ℝ) ^ n * ((tail_2 v i i ^ 2) ^ a *
    (tail_2 v j j ^ 2) ^ b))) fun v => F v i j) (l : n + 1 ≤ n' := by norm_num) : algebraic_structure_data_centralizer_adjoin_approximation n' a b F := fun i j =>
  mono tm (h i j) fun v _ => by
    have := (o_real_lower_bounds g).2
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right (le_trans ?_ (zpow_le_zpow_right₀ (by linarith) l)) (by positivity)
    rw [zpow_add_one₀ (by positivity), mul_comm]
    exact mul_le_mul_of_nonneg_left hκ (by positivity)
theorem algebraic_structure_data_centralizer_adjoin_approximation.le (h : algebraic_structure_data_centralizer_adjoin_approximation n a b F) (l : n + 1 ≤ n' := by norm_num) : algebraic_structure_data_centralizer_adjoin_approximation n' a b F :=
  .approximate_function tm (κ := 1) (by linarith [(o_real_lower_bounds g).2]) (fun i j => by simpa only [one_mul] using h i j) l
theorem algebraic_structure_data_centralizer_adjoin_approximation.add (h : algebraic_structure_data_centralizer_adjoin_approximation n a b F) (h' : algebraic_structure_data_centralizer_adjoin_approximation n a b F') (l : n + 1 ≤ n' := by norm_num) : algebraic_structure_data_centralizer_adjoin_approximation n' a b fun v => F v + F' v :=
  .approximate_function tm (κ := 2) (by linarith [(o_real_lower_bounds g).2]) (fun i j => mono tm (grid_pair.add tm (h i j) (h' i j)) fun _ _ =>
    (two_mul _).ge) l
theorem algebraic_structure_data_centralizer_adjoin_approximation.sub_2 (h : algebraic_structure_data_centralizer_adjoin_approximation n a b F) (h' : algebraic_structure_data_centralizer_adjoin_approximation n a b F') (l : n + 1 ≤ n' := by norm_num) : algebraic_structure_data_centralizer_adjoin_approximation n' a b fun v => F v - F' v := by
  simpa only [sub_eq_add_neg] using h.add tm (F' := fun v => -F' v) (fun i j => neg_2 (h' i j)) l
theorem algebraic_structure_data_centralizer_adjoin_approximation.mul {b' m : ℤ} (h : algebraic_structure_data_centralizer_adjoin_approximation n a b F) (h' : algebraic_structure_data_centralizer_adjoin_approximation n' b' c F') (l : n + n' + 1 ≤ m := by norm_num)
    (e : b + b' = 0 := by norm_num) : algebraic_structure_data_centralizer_adjoin_approximation m a c fun v => F v * F' v :=
  .approximate_function tm (o_real_lower_bounds g).1 (fun i j => mono tm (height_sum_le_bounded_arithmetic_instances_3 tm Finset.univ fun k => mono tm (grid_pair.mul tm (h i k) (h' k j))
    (w' := fun v => 2 * ((q_nonneg g : ℝ) ^ (n + n') * ((tail_2 v i i ^ 2) ^ a * (tail_2 v j j ^ 2) ^ c))) fun v boolean_component_weight => by
      have := (o_real_lower_bounds g).2
      rw [mul_mul_mul_comm, ← zpow_add₀ (by positivity), mul_assoc, ← mul_assoc (_ ^ b),
        ← zpow_add₀ (pow_pos (diagonal_entry_positive_lower_bound boolean_component_weight k).1 2).ne', e, zpow_zero, one_mul]) fun v _ => by
      rw [Finset.card_fin, ← mul_assoc, mul_comm _ (2 : ℝ)]) l
theorem algebraic_structure_data_centralizer_adjoin_approximation.up (h : algebraic_structure_data_centralizer_adjoin_approximation n a b F) : algebraic_structure_data_centralizer_adjoin_approximation (n + 2) a (b + 1) F := fun i j => mono tm (h i j) fun v boolean_component_weight => by
  have := (o_real_lower_bounds g).2
  rw [zpow_add₀ (by positivity), zpow_add_one₀ (pow_pos (diagonal_entry_positive_lower_bound boolean_component_weight j).1 2).ne', ← mul_assoc (_ ^ a), mul_mul_mul_comm]
  exact le_mul_of_one_le_right (by positivity) (diagonal_entry_positive_lower_bound boolean_component_weight j).2
theorem algebraic_structure_data_centralizer_adjoin_approximation.up' (h : algebraic_structure_data_centralizer_adjoin_approximation n a b F) : algebraic_structure_data_centralizer_adjoin_approximation (n + 2) (a + 1) b F := (h.T.up tm).T

end grid_pair
end approximation_growth_bounds.P
