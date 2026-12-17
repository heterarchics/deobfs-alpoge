module
public import Proofs.number_field_p_adic

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.number_field_p_adic_transfer.p_adic_valuation_height_identities
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial NumberField Module bounded_height_framework.height_bound_implications.shift_invariance_bounds
open bounded_height_framework.height_bound_monomial_system (log_house discr_log_bound_height_bound_monomial_system)

section Integers

theorem valuation_nonneg_witt_vector_weight_filtration (a : ℤ) : 0 ≤ negation_vector a := Real.log_nonneg (le_max_left _ _)

theorem p_adic_mul_le_add (a b : ℤ) : negation_vector (a * b) ≤ negation_vector a + negation_vector b := by
  unfold negation_vector
  rw [← Real.log_mul (by positivity) (by positivity)]
  apply Real.log_le_log (by positivity)
  push_cast
  rw [abs_mul]
  exact max_le (one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _))
    (mul_le_mul (le_max_right _ _) (le_max_right _ _) (abs_nonneg _) (by positivity))

theorem p_adic_val_eq_log_abs {a : ℤ} (ha : a ≠ 0) : negation_vector a = Real.log |(a : ℝ)| := by
  unfold negation_vector
  rw [max_eq_right]
  have := Int.one_le_abs ha
  rw [← Int.cast_abs]
  exact_mod_cast this

theorem p_adic_val_mul {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) : negation_vector (a * b) = negation_vector a + negation_vector b := by
  rw [p_adic_val_eq_log_abs ha, p_adic_val_eq_log_abs hb, p_adic_val_eq_log_abs (mul_ne_zero ha hb)]
  push_cast
  rw [abs_mul, Real.log_mul (by positivity) (by positivity)]

theorem p_adic_val_pow {a : ℤ} (ha : a ≠ 0) (m : ℕ) : negation_vector (a ^ m) = m * negation_vector a := by
  induction m with
  | zero => simp [negation_vector]
  | succ m ih =>
    rw [pow_succ, p_adic_val_mul (pow_ne_zero _ ha) ha, ih]
    push_cast
    ring

end Integers

section section_name_13
variable (f_is_additive : height_function_axioms_number_field_p_adic_transfer_2) {F : Type} [Field F] [NumberField F]
include f_is_additive

theorem height_mul_le_add_height_bounds_and_polynomial_evaluation (x y : 𝓞 F) : log_house (x * y) ≤ log_house x + log_house y := ((f_is_additive F).2 x y).1

theorem height_add_le_max_add_one_height_bounds_and_polynomial_evaluation (x y : 𝓞 F) : log_house (x + y) ≤ max (log_house x) (log_house y) + 1 := ((f_is_additive F).2 x y).2.1

theorem height_neg_eq_height_bounds_and_polynomial_evaluation (x : 𝓞 F) : log_house (-x) = log_house x := ((f_is_additive F).2 x x).2.2.1

theorem height_nonneg_height_bounds_and_polynomial_evaluation (x : 𝓞 F) : 0 ≤ log_house x := ((f_is_additive F).2 x x).2.2.2.1

theorem height_mul_lower_bound_p_adic_valuation_height_identities (x y : 𝓞 F) (hy : y ≠ 0) : log_house x ≤ log_house (x * y) + ((finrank ℚ F : ℝ) - 1) * log_house y :=
  ((f_is_additive F).2 x y).2.2.2.2.1 hy

theorem norm_le_finrank_mul_height (x : 𝓞 F) : negation_vector (Algebra.norm ℤ x) ≤ finrank ℚ F * log_house x := ((f_is_additive F).2 x x).2.2.2.2.2.2.1

theorem norm_val_sum_places (x : 𝓞 F) (hx : x ≠ 0) :
    negation_vector (Algebra.norm ℤ x) = ∑ w : InfinitePlace F, w.mult * Real.log (w (x : F)) :=
  ((f_is_additive F).2 x x).2.2.2.2.2.2.2.1 hx

theorem height_le_iff_all_places_exp (x : 𝓞 F) (L : ℝ) (hL : 0 ≤ L) : log_house x ≤ L ↔ ∀ w : InfinitePlace F, w (x : F) ≤ Real.exp L :=
  ((f_is_additive F).2 x x).2.2.2.2.2.2.2.2.1 L hL

theorem height_int_eq_abs (m : ℤ) : log_house (m : 𝓞 F) = negation_vector m := ((f_is_additive F).2 0 0).2.2.2.2.2.2.2.2.2 m

theorem height_one_height_bounds_and_polynomial_evaluation : log_house (1 : 𝓞 F) = 0 := by
  have := height_int_eq_abs f_is_additive (F := F) 1
  simp only [Int.cast_one] at this
  rw [this]; simp [negation_vector]

theorem height_zero_eq_zero_number_field_p_adic_transfer : log_house (0 : 𝓞 F) = 0 := by
  have := height_int_eq_abs f_is_additive (F := F) 0
  simp only [Int.cast_zero] at this
  rw [this]; simp [negation_vector]

theorem height_pow_le_mul_height_bounds_and_polynomial_evaluation (x : 𝓞 F) (m : ℕ) : log_house (x ^ m) ≤ m * log_house x := by
  induction m with
  | zero => simp [height_one_height_bounds_and_polynomial_evaluation f_is_additive]
  | succ m ih =>
    rw [pow_succ]
    have := height_mul_le_add_height_bounds_and_polynomial_evaluation f_is_additive (x ^ m) x
    push_cast
    linarith

theorem height_prod_submultiplicative_p_adic_valuation_height_identities_2 {ι : Type} (s : Finset ι) (f : ι → 𝓞 F) : log_house (∏ i ∈ s, f i) ≤ ∑ i ∈ s, log_house (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [height_one_height_bounds_and_polynomial_evaluation f_is_additive]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have := height_mul_le_add_height_bounds_and_polynomial_evaluation f_is_additive (f a) (∏ i ∈ s, f i)
    linarith

theorem height_sum_bound_p_adic_valuation_height_identities_2 {ι : Type} (s : Finset ι) (f : ι → 𝓞 F) (B : ℝ) (hB : 0 ≤ B) (h : ∀ i ∈ s, log_house (f i) ≤ B) :
    log_house (∑ i ∈ s, f i) ≤ B + s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [height_zero_eq_zero_number_field_p_adic_transfer f_is_additive, hB]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    have h1 := height_add_le_max_add_one_height_bounds_and_polynomial_evaluation f_is_additive (f a) (∑ i ∈ s, f i)
    have h2 := h a (Finset.mem_insert_self a s)
    have h3 := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    have h4 : max (log_house (f a)) (log_house (∑ i ∈ s, f i)) ≤ B + s.card :=
      max_le (by have : (0 : ℝ) ≤ s.card := by positivity
                 linarith) h3
    push_cast
    linarith

theorem height_det_bound_p_adic_valuation_height_identities_2 {μ : Type} [Fintype μ] [DecidableEq μ] (A : Matrix μ μ (𝓞 F)) (B : ℝ) (hB : 0 ≤ B)
    (h : ∀ b i, log_house (A b i) ≤ B) : log_house A.det ≤ Fintype.card μ * B + (Fintype.card μ).factorial := by
  rw [Matrix.det_apply]
  have log_height_bound : ∀ π : Equiv.Perm μ, log_house (Equiv.Perm.sign π • ∏ i, A (π i) i) ≤ Fintype.card μ * B := by
    intro π
    have H_product_rule : log_house (∏ i, A (π i) i) ≤ Fintype.card μ * B := by
      refine (height_prod_submultiplicative_p_adic_valuation_height_identities_2 f_is_additive _ _).trans ?_
      calc ∑ i, log_house (A (π i) i) ≤ ∑ _i : μ, B := Finset.sum_le_sum fun i _ => h _ _
        _ = Fintype.card μ * B := by simp
    rcases Int.units_eq_one_or (Equiv.Perm.sign π) with hs | hs
    · rw [hs, one_smul]; exact H_product_rule
    · rw [hs, Units.neg_smul, one_smul, height_neg_eq_height_bounds_and_polynomial_evaluation f_is_additive]; exact H_product_rule
  have := height_sum_bound_p_adic_valuation_height_identities_2 f_is_additive Finset.univ _ (Fintype.card μ * B) (by positivity) fun π _ => log_height_bound π
  simpa [Fintype.card_perm] using this

theorem height_eval_monomial_bound_p_adic_valuation_height_identities {σ : Type} [Fintype σ] (b : σ →₀ ℕ) (f : σ → 𝓞 F) (Y : ℝ) (hY : ∀ s, log_house (f s) ≤ Y) :
    log_house (eval f (monomial b 1)) ≤ b.degree * Y := by
  rw [eval_monomial, one_mul, Finsupp.prod_fintype _ _ (fun i => pow_zero _), Finsupp.degree_eq_sum]
  refine (height_prod_submultiplicative_p_adic_valuation_height_identities_2 f_is_additive _ _).trans ?_
  push_cast
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun s _ => (height_pow_le_mul_height_bounds_and_polynomial_evaluation f_is_additive _ _).trans ?_
  exact mul_le_mul_of_nonneg_left (hY s) (by positivity)

theorem linear_independence_height_criterion {σ : Type} [Fintype σ] (κ : ℕ) (R : ℝ) (hR : 0 ≤ R) (y : σ → 𝓞 F)
    (h : ¬ homogeneous_polynomial_vanishing_number_field_p_adic_transfer κ R y) [Fintype {b : σ →₀ ℕ // b.degree = κ}] (c : {b : σ →₀ ℕ // b.degree = κ} → 𝓞 F)
    (hc : ∀ i, log_house (c i) ≤ R) (hsum : ∑ i, c i * eval y (monomial i.1 1) = 0) : c = 0 := by
  classical
  by_contra kernel_nonzero_3
  apply h
  refine ⟨∑ b, monomial b.1 (c b), ?_, ?_, ?_, ?_⟩
  · obtain ⟨b₀, hb₀⟩ := Function.ne_iff.mp kernel_nonzero_3
    intro H
    have := congrArg (fun P : MvPolynomial σ (𝓞 F) => P.coeff b₀.1) H
    rw [coeff_sum] at this
    simp only [coeff_monomial] at this
    rw [Finset.sum_eq_single b₀ (fun b _ hb => if_neg fun h' => hb (Subtype.ext h'))
      (fun h' => absurd (Finset.mem_univ _) h'), if_pos rfl] at this
    exact hb₀ (by simpa using this)
  · exact IsHomogeneous.sum _ _ _ fun b _ => isHomogeneous_monomial _ b.2
  · intro a
    rw [coeff_sum]
    simp only [coeff_monomial]
    by_cases ha : a.degree = κ
    · rw [Finset.sum_eq_single ⟨a, ha⟩ (fun b _ hb => if_neg fun h' => hb (Subtype.ext h'))
        (fun h' => absurd (Finset.mem_univ _) h'), if_pos rfl]
      exact hc _
    · rw [Finset.sum_eq_zero fun b _ => if_neg fun (h' : b.1 = a) => ha (h' ▸ b.2), height_zero_eq_zero_number_field_p_adic_transfer f_is_additive]
      exact hR
  · rw [map_sum]
    convert hsum using 2 with b
    simp [eval_monomial]

end section_name_13

section section_scope_2
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ} {α β S : Type} [CommRing S] [Algebra K S]

theorem eval_witt_poly_coeff_identity (hn : 0 < n) (den : MvPolynomial α (WittVector p K)) (x : main_hypothesis_structure_valuation_geometric_conditions_2 p (α ⊕ β) S) :
    ev K (fun _ : α ⊕ β => n) x (witt_denominator_power p K n (β := β) den) = (witt_eval_hom_witt_vector_polynomial_idioms p K (x ∘ Sum.inl) den).coeff 0 ^ p ^ (n - 1) := by
  simp only [witt_denominator_power, map_pow]
  congr 1
  have key : ∀ W : WittVector p (witt_mv_polynomial K n (α ⊕ β)),
      ev K (fun _ : α ⊕ β => n) x (W.coeff 0) = WittVector.constantCoeff (WittVector.map (ev K _ x).toRingHom W) :=
    fun W => by simp [WittVector.map_coeff]
  rw [key]
  change WittVector.constantCoeff (WittVector.map (ev K _ x).toRingHom
      (eval₂ (WittVector.map (algebraMap K (witt_mv_polynomial K n (α ⊕ β)))) (fun a => teichm_ller_lift p _ K (Sum.inl a)) den)) =
    WittVector.constantCoeff (eval₂ (WittVector.map (algebraMap K S)) (x ∘ Sum.inl) den)
  rw [eval₂_comp_left, eval₂_comp_left, eval₂_comp_left]
  congr 1
  · ext w
    simp [WittVector.map_coeff]
  · funext a
    simp [WittVector.map_coeff, teichm_ller_lift, ev, hn]
    exact aeval_X _ _

end section_scope_2

end bounded_height_framework.V.number_field_p_adic_transfer.p_adic_valuation_height_identities
