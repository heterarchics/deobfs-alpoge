module
public import Proofs.stalk_definedness_generic_point
public import Proofs.valuation_wronskian_properties

@[expose] public section
namespace bounded_height_framework.distance_completeness.implication_single_b
open proper_integral_group_object_etale_derivations_galois_spectrum bounded_height_framework.V.extended_scheme_height_properties

variable {F : Type} [Field F] [NumberField F]

theorem weight_norm_one (hL : main_hypotheses_bundle_main_approximation_theorem) (w : valuation_subring_data_reduced_basis_valuation F) : w.norm 1 = 1 := by
  obtain ⟨hmul, -, -, house_zero_eq_zero_house_function_and_theta_polynomials, -⟩ := (hL F).1 w 1 1
  have h0 : w.norm 1 ≠ 0 := fun h => one_ne_zero (house_zero_eq_zero_house_function_and_theta_polynomials.1 h)
  rw [mul_one] at hmul
  exact mul_left_cancel₀ h0 (hmul.symm.trans (mul_one _).symm)

theorem bound_pow_mul (hL : main_hypotheses_bundle_main_approximation_theorem) (w : valuation_subring_data_reduced_basis_valuation F) (N : ℕ+) (e : ℕ) : w.bound (N ^ e) = w.bound N ^ e := by
  induction e with
  | zero => simp [valuation_subring_data_reduced_basis_valuation.bound, weight_norm_one hL w]
  | succ e ih => rw [pow_succ, pow_succ, ((hL F).2.1 w (N ^ e) N).2.1, ih]

theorem weight_bound_le_product (hL : main_hypotheses_bundle_main_approximation_theorem) (w : valuation_subring_data_reduced_basis_valuation F) {ι : Type} [Fintype ι] (N : ι → ℕ+) (i : ι) :
    w.bound (N i) ≤ w.bound (∏ j, N j) := by
  classical
  rw [← Finset.mul_prod_erase Finset.univ N (Finset.mem_univ i), ((hL F).2.1 w _ _).2.1]
  exact le_mul_of_one_le_right (zero_le_one.trans ((hL F).2.1 w (N i) 1).1) ((hL F).2.1 w _ 1).1

private theorem weight_norm_sum_bound (hL : main_hypotheses_bundle_main_approximation_theorem) (w : valuation_subring_data_reduced_basis_valuation F) : ∀ {n : ℕ} (x : Fin n → F) (c : ℝ), 0 ≤ c →
    (∀ a, w.norm (x a) ≤ c) → w.norm (∑ a, x a) ≤ w.bound 2 ^ n * c := by
  intro n
  induction n with
  | zero =>
    intro x c hc _
    have h0 : w.norm 0 = 0 := ((hL F).1 w 0 0).2.2.2.1.2 rfl
    simpa [h0] using hc
  | succ n ih =>
    intro x c hc hx
    have h2 : 1 ≤ w.bound 2 := ((hL F).2.1 w 2 1).1
    have house_pow_le_pow_house : 1 ≤ w.bound 2 ^ n := one_le_pow₀ h2
    rw [Fin.sum_univ_succ]
    refine (((hL F).1 w (x 0) (∑ a : Fin n, x a.succ)).2.2.2.2).trans ?_
    rw [pow_succ', mul_assoc]
    refine mul_le_mul_of_nonneg_left (max_le ?_ (ih _ c hc fun a => hx a.succ)) (zero_le_one.trans h2)
    exact (hx 0).trans (le_mul_of_one_le_left hc house_pow_le_pow_house)

theorem weight_norm_sum_one_nonzero (hL : main_hypotheses_bundle_main_approximation_theorem) (w : valuation_subring_data_reduced_basis_valuation F) {n : ℕ} (x : Fin n → F)
    (hx : ∑ a, x a = 1) : ∃ a, 1 ≤ w.bound (2 ^ n) * w.norm (x a) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp at hx
  obtain ⟨a, -, ha⟩ := Finset.exists_max_image Finset.univ (fun a => w.norm (x a)) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  refine ⟨a, ?_⟩
  have h := weight_norm_sum_bound hL w x (w.norm (x a)) ((hL F).1 w (x a) 0).2.2.1 fun b => ha b (Finset.mem_univ b)
  rwa [hx, weight_norm_one hL w, ← bound_pow_mul hL w 2 n] at h

omit [NumberField F]
variable {k : Type} [Field k] {V : proper_integral_group_object_etale_derivations_galois_spectrum k} [Algebra k F]

theorem place_evaluation_power (P : V.pointed_stalk_hom F) {f : V.K} (hf : formally_rational_at_point P.pt f) (e : ℕ) :
    P.gen_element_of_index_schanuel_main_existence (f ^ e) = P.gen_element_of_index_schanuel_main_existence f ^ e := by
  induction e with
  | zero => rw [pow_zero, pow_zero, ← map_one (algebraMap k V.K), P.evaluation_on_constants, map_one]
  | succ e ih => rw [pow_succ, pow_succ, P.place_evaluation_multiplicative ((stalk_image_subring P.pt).pow_mem hf e) hf, ih]

theorem valuation_additive_on_ideal (P : V.pointed_stalk_hom F) {n : ℕ} (f : Fin n → V.K) (hf : ∀ a, formally_rational_at_point P.pt (f a)) :
    P.gen_element_of_index_schanuel_main_existence (∑ a, f a) = ∑ a, P.gen_element_of_index_schanuel_main_existence (f a) := by
  induction n with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    rw [← map_zero (algebraMap k V.K), P.evaluation_on_constants, map_zero]
  | succ n ih =>
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, P.eval_neg_add (hf 0) ((stalk_image_subring P.pt).sum_mem fun a _ => hf a.succ),
      ih _ fun a => hf a.succ]

end bounded_height_framework.distance_completeness.implication_single_b
