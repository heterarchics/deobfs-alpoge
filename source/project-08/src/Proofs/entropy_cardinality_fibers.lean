module

public import Proofs.finite_probability_entropy

@[expose] public section

open scoped BigOperators
noncomputable section
namespace entropy_decomposition_determinant.gl_index_type
variable {Ω α β : Type*} [Fintype Ω]

private theorem prob_congr_modular_update_probability_2 {p q : Ω → Prop} (h : ∀ ω, p ω ↔ q ω) : probability_x p = probability_x q :=
  congrArg probability_x (funext fun ω => propext (h ω))

private theorem card_pos_of_mem {p : Ω → Prop} {ω : Ω} (h : p ω) : 0 < probability_x p :=
  div_pos (Nat.cast_pos.2 (Finset.card_pos.2 ⟨ω, by simpa using h⟩))
    (Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨ω⟩))

private theorem card_zero_of_unsatisfiable {p : Ω → Prop} (h : ∀ ω, ¬p ω) : probability_x p = 0 := by
  simp [probability_x, h]

private theorem expectation_via_fibers (Y : Ω → α) (g : α → ℝ) {s : Finset α} (hs : ∀ ω, Y ω ∈ s) :
    (∑ ω, g (Y ω)) / Fintype.card Ω = ∑ a ∈ s, probability_x (fun ω => Y ω = a) * g a := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (g := Y) (t := s) fun ω _ => hs ω, Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_congr rfl (g := fun _ => g a) fun ω hω => by rw [(Finset.mem_filter.1 hω).2],
    Finset.sum_const, nsmul_eq_mul, probability_x, div_mul_eq_mul_div]

private theorem card_sum_equals_one [Nonempty Ω] (Y : Ω → α) {s : Finset α} (hs : ∀ ω, Y ω ∈ s) :
    ∑ a ∈ s, probability_x (fun ω => Y ω = a) = 1 := by
  simpa using (expectation_via_fibers Y (fun _ => 1) hs).symm

private theorem log_inequality_bound_finite_probability_entropy {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (h : 0 < p → 0 < q) :
    p * (Real.log q - Real.log p) ≤ q - p ∧ (p * (Real.log q - Real.log p) = q - p → p = q) := by
  rcases hp.eq_or_lt with rfl | hp
  · exact ⟨by simpa using hq, fun e => by simpa using e⟩
  have ratio := div_pos (h hp) hp
  have e : q - p = p * (q / p - 1) := by field_simp
  rw [← Real.log_div (h hp).ne' hp.ne', e]
  refine ⟨mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos ratio) hp.le, fun eq => ?_⟩
  by_contra ne
  have ne' : q / p ≠ 1 := fun one => ne ((div_eq_one_iff_eq hp.ne').1 one).symm
  exact (Real.log_lt_sub_one_of_pos ratio ne').ne (mul_left_cancel₀ hp.ne' eq)

theorem entropy_determines_cardinality [Nonempty Ω] (Y : Ω → α) (q : α → ℝ) (hq : ∀ ω, 0 < q (Y ω)) (s : Finset α)
    (hs : ∀ ω, Y ω ∈ s) (h0 : ∀ a ∈ s, 0 ≤ q a) (h1 : ∑ a ∈ s, q a = 1)
    (e : H Y = (∑ ω, -Real.log (q (Y ω))) / Fintype.card Ω) : ∀ a ∈ s, probability_x (fun ω => Y ω = a) = q a := by
  have pos : ∀ a, 0 < probability_x (fun ω => Y ω = a) → 0 < q a := fun a ha => by
    by_contra h
    exact ha.ne' (card_zero_of_unsatisfiable fun ω e => h (e ▸ hq ω))
  have term := fun a ha => log_inequality_bound_finite_probability_entropy (density_nonneg_equidistribution_zeta_properties_2 fun ω => Y ω = a) (h0 a ha) (pos a)
  rw [entropy_as_expected_log_probability, expectation_via_fibers Y (fun a => -Real.log (probability_x fun ω => Y ω = a)) hs,
    expectation_via_fibers Y (fun a => -Real.log (q a)) hs] at e
  have total : ∑ a ∈ s, probability_x (fun ω => Y ω = a) * (Real.log (q a) - Real.log (probability_x fun ω => Y ω = a)) =
      ∑ a ∈ s, (q a - probability_x fun ω => Y ω = a) := by
    simp only [mul_neg, Finset.sum_neg_distrib, neg_inj] at e
    simp only [mul_sub, Finset.sum_sub_distrib, e, h1, card_sum_equals_one Y hs, sub_self]
  exact fun a ha => (term a ha).2 ((Finset.sum_eq_sum_iff_of_le fun a ha => (term a ha).1).1 total a ha)

theorem card_product_of_independent_entropy {Y : Ω → α} {Z : Ω → β} (h : H (fun ω => (Y ω, Z ω)) = H Y + H Z) (a : α) (b : β) :
    probability_x (fun ω => Y ω = a ∧ Z ω = b) = probability_x (fun ω => Y ω = a) * probability_x fun ω => Z ω = b := by
  classical
  rcases isEmpty_or_nonempty Ω with sym_implies | sym_implies
  · simp [probability_x]
  have hY : ∀ ω, Y ω ∈ insert a (Finset.univ.image Y) := fun ω => by simp
  have morphism_evaluation_at_points : ∀ ω, Z ω ∈ insert b (Finset.univ.image Z) := fun ω => by simp
  have prob_positive : ∀ ω, 0 < probability_x fun ω' => Y ω' = Y ω := fun ω => card_pos_of_mem (ω := ω) rfl
  have h_card_pos_4 : ∀ ω, 0 < probability_x fun ω' => Z ω' = Z ω := fun ω => card_pos_of_mem (ω := ω) rfl
  rw [prob_congr_modular_update_probability_2 (q := fun ω => (Y ω, Z ω) = (a, b)) fun _ => Prod.mk_inj.symm]
  refine entropy_determines_cardinality (fun ω => (Y ω, Z ω)) (fun c => probability_x (fun ω => Y ω = c.1) * probability_x fun ω => Z ω = c.2)
    (fun ω => mul_pos (prob_positive ω) (h_card_pos_4 ω)) _ (fun ω => Finset.mk_mem_product (hY ω) (morphism_evaluation_at_points ω))
    (fun _ _ => mul_nonneg (density_nonneg_equidistribution_zeta_properties_2 _) (density_nonneg_equidistribution_zeta_properties_2 _)) ?_ ?_ (a, b) (by simp)
  · rw [Finset.sum_product' (f := fun a b => probability_x (fun ω => Y ω = a) * probability_x fun ω => Z ω = b), ← Finset.sum_mul_sum,
      card_sum_equals_one Y hY, card_sum_equals_one Z morphism_evaluation_at_points, one_mul]
  · simp only [fun ω => Real.log_mul (prob_positive ω).ne' (h_card_pos_4 ω).ne', neg_add, Finset.sum_add_distrib, add_div]
    rw [h, entropy_as_expected_log_probability Y, entropy_as_expected_log_probability Z]

end entropy_decomposition_determinant.gl_index_type
