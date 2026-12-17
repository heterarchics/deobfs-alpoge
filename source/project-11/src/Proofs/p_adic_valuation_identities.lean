import Proofs.absolute_logarithm_bounds

section

noncomputable section
namespace bounded_height_framework.V.number_field_p_adic_transfer.p_adic_valuation_height_identities
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial NumberField Module

section Integers

theorem floor_nonneg_2 (a : ℤ) : 0 ≤ bounded_height_framework.negation_vector a := Real.log_nonneg (le_max_left _ _)

theorem abs_log_mul_le_add (a b : ℤ) : bounded_height_framework.negation_vector (a * b) ≤ bounded_height_framework.negation_vector a + bounded_height_framework.negation_vector b := by
  unfold bounded_height_framework.negation_vector
  rw [← Real.log_mul (by positivity) (by positivity)]
  apply Real.log_le_log (by positivity)
  push_cast
  rw [abs_mul]
  exact max_le (one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _))
    (mul_le_mul (le_max_right _ _) (le_max_right _ _) (abs_nonneg _) (by positivity))

theorem valuation_eq_log_abs_p_adic_valuation_height_identities {a : ℤ} (ha : a ≠ 0) : bounded_height_framework.negation_vector a = Real.log |(a : ℝ)| := by
  unfold bounded_height_framework.negation_vector
  rw [max_eq_right]
  have := Int.one_le_abs ha
  rw [← Int.cast_abs]
  exact_mod_cast this

theorem valuation_mul_eq_add_p_adic_valuation_height_identities {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) : bounded_height_framework.negation_vector (a * b) = bounded_height_framework.negation_vector a + bounded_height_framework.negation_vector b := by
  rw [valuation_eq_log_abs_p_adic_valuation_height_identities ha, valuation_eq_log_abs_p_adic_valuation_height_identities hb, valuation_eq_log_abs_p_adic_valuation_height_identities (mul_ne_zero ha hb)]
  push_cast
  rw [abs_mul, Real.log_mul (by positivity) (by positivity)]

theorem valuation_pow_eq_mul_p_adic_valuation_height_identities {a : ℤ} (ha : a ≠ 0) (m : ℕ) : bounded_height_framework.negation_vector (a ^ m) = m * bounded_height_framework.negation_vector a := by
  induction m with
  | zero => simp [bounded_height_framework.negation_vector]
  | succ m ih =>
    rw [pow_succ, valuation_mul_eq_add_p_adic_valuation_height_identities (pow_ne_zero _ ha) ha, ih]
    push_cast
    ring

end Integers

section section_name_17
variable (f_is_additive : multivariate_polynomial_homogeneous.approximation_teichmuller.number_field_p_adic_transfer.height_function_properties) {F : Type} [Field F] [NumberField F]
include f_is_additive

theorem log_house_mul_le (x y : 𝓞 F) : height_bound_monomial_system.log_house (x * y) ≤ height_bound_monomial_system.log_house x + height_bound_monomial_system.log_house y := ((f_is_additive F).2 x y).1

theorem valuation_add_ultrametric (x y : 𝓞 F) : height_bound_monomial_system.log_house (x + y) ≤ max (height_bound_monomial_system.log_house x) (height_bound_monomial_system.log_house y) + 1 := ((f_is_additive F).2 x y).2.1

theorem valuation_neg_symmetric_weil_height_bounds (x : 𝓞 F) : height_bound_monomial_system.log_house (-x) = height_bound_monomial_system.log_house x := ((f_is_additive F).2 x x).2.2.1

theorem log_house_nonneg (x : 𝓞 F) : 0 ≤ height_bound_monomial_system.log_house x := ((f_is_additive F).2 x x).2.2.2.1

theorem height_mul_upper_bound (x y : 𝓞 F) (hy : y ≠ 0) : height_bound_monomial_system.log_house x ≤ height_bound_monomial_system.log_house (x * y) + ((finrank ℚ F : ℝ) - 1) * height_bound_monomial_system.log_house y :=
  ((f_is_additive F).2 x y).2.2.2.2.1 hy

theorem height_norm_bound (x : 𝓞 F) : bounded_height_framework.negation_vector (Algebra.norm ℤ x) ≤ finrank ℚ F * height_bound_monomial_system.log_house x := ((f_is_additive F).2 x x).2.2.2.2.2.2.1

theorem height_norm_formula (x : 𝓞 F) (hx : x ≠ 0) :
    bounded_height_framework.negation_vector (Algebra.norm ℤ x) = ∑ w : InfinitePlace F, w.mult * Real.log (w (x : F)) :=
  ((f_is_additive F).2 x x).2.2.2.2.2.2.2.1 hx

theorem max_abs_log_le_iff (x : 𝓞 F) (L : ℝ) (hL : 0 ≤ L) : height_bound_monomial_system.log_house x ≤ L ↔ ∀ w : InfinitePlace F, w (x : F) ≤ Real.exp L :=
  ((f_is_additive F).2 x x).2.2.2.2.2.2.2.2.1 L hL

theorem height_int_coe (m : ℤ) : height_bound_monomial_system.log_house (m : 𝓞 F) = bounded_height_framework.negation_vector m := ((f_is_additive F).2 0 0).2.2.2.2.2.2.2.2.2 m

theorem height_one_eq_zero_weil_height_bounds : height_bound_monomial_system.log_house (1 : 𝓞 F) = 0 := by
  have := height_int_coe f_is_additive (F := F) 1
  simp only [Int.cast_one] at this
  rw [this]; simp [bounded_height_framework.negation_vector]

theorem log_house_zero : height_bound_monomial_system.log_house (0 : 𝓞 F) = 0 := by
  have := height_int_coe f_is_additive (F := F) 0
  simp only [Int.cast_zero] at this
  rw [this]; simp [bounded_height_framework.negation_vector]

theorem log_house_pow_le (x : 𝓞 F) (m : ℕ) : height_bound_monomial_system.log_house (x ^ m) ≤ m * height_bound_monomial_system.log_house x := by
  induction m with
  | zero => simp [height_one_eq_zero_weil_height_bounds f_is_additive]
  | succ m ih =>
    rw [pow_succ]
    have := log_house_mul_le f_is_additive (x ^ m) x
    push_cast
    linarith

theorem valuation_of_product_le_sum {ι : Type} (s : Finset ι) (f : ι → 𝓞 F) : height_bound_monomial_system.log_house (∏ i ∈ s, f i) ≤ ∑ i ∈ s, height_bound_monomial_system.log_house (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [height_one_eq_zero_weil_height_bounds f_is_additive]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have := log_house_mul_le f_is_additive (f a) (∏ i ∈ s, f i)
    linarith

theorem max_abs_log_sum_le {ι : Type} (s : Finset ι) (f : ι → 𝓞 F) (B : ℝ) (hB : 0 ≤ B) (h : ∀ i ∈ s, height_bound_monomial_system.log_house (f i) ≤ B) :
    height_bound_monomial_system.log_house (∑ i ∈ s, f i) ≤ B + s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [log_house_zero f_is_additive, hB]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    have h1 := valuation_add_ultrametric f_is_additive (f a) (∑ i ∈ s, f i)
    have h2 := h a (Finset.mem_insert_self a s)
    have h3 := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    have h4 : max (height_bound_monomial_system.log_house (f a)) (height_bound_monomial_system.log_house (∑ i ∈ s, f i)) ≤ B + s.card :=
      max_le (by have : (0 : ℝ) ≤ s.card := by positivity
                 linarith) h3
    push_cast
    linarith

theorem det_bound_by_log_of_norm {μ : Type} [Fintype μ] [DecidableEq μ] (A : Matrix μ μ (𝓞 F)) (B : ℝ) (hB : 0 ≤ B)
    (h : ∀ b i, height_bound_monomial_system.log_house (A b i) ≤ B) : height_bound_monomial_system.log_house A.det ≤ Fintype.card μ * B + (Fintype.card μ).factorial := by
  rw [Matrix.det_apply]
  have log_height_bound : ∀ π : Equiv.Perm μ, height_bound_monomial_system.log_house (Equiv.Perm.sign π • ∏ i, A (π i) i) ≤ Fintype.card μ * B := by
    intro π
    have H_product_rule : height_bound_monomial_system.log_house (∏ i, A (π i) i) ≤ Fintype.card μ * B := by
      refine (valuation_of_product_le_sum f_is_additive _ _).trans ?_
      calc ∑ i, height_bound_monomial_system.log_house (A (π i) i) ≤ ∑ _i : μ, B := Finset.sum_le_sum fun i _ => h _ _
        _ = Fintype.card μ * B := by simp
    rcases Int.units_eq_one_or (Equiv.Perm.sign π) with hs | hs
    · rw [hs, one_smul]; exact H_product_rule
    · rw [hs, Units.neg_smul, one_smul, valuation_neg_symmetric_weil_height_bounds f_is_additive]; exact H_product_rule
  have := max_abs_log_sum_le f_is_additive Finset.univ _ (Fintype.card μ * B) (by positivity) fun π _ => log_height_bound π
  simpa [Fintype.card_perm] using this

theorem height_monomial_eval_bound {σ : Type} [Fintype σ] (b : σ →₀ ℕ) (f : σ → 𝓞 F) (Y : ℝ) (hY : ∀ s, height_bound_monomial_system.log_house (f s) ≤ Y) :
    height_bound_monomial_system.log_house (eval f (monomial b 1)) ≤ b.degree * Y := by
  rw [eval_monomial, one_mul, Finsupp.prod_fintype _ _ (fun i => pow_zero _), Finsupp.degree_eq_sum]
  refine (valuation_of_product_le_sum f_is_additive _ _).trans ?_
  push_cast
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun s _ => (log_house_pow_le f_is_additive _ _).trans ?_
  exact mul_le_mul_of_nonneg_left (hY s) (by positivity)

theorem height_linear_independence {σ : Type} [Fintype σ] (κ : ℕ) (R : ℝ) (hR : 0 ≤ R) (y : σ → 𝓞 F)
    (h : ¬ multivariate_polynomial_homogeneous.approximation_teichmuller.number_field_p_adic_transfer.homogeneous_vanishing_with_coefficient_bound κ R y) [Fintype {b : σ →₀ ℕ // b.degree = κ}] (c : {b : σ →₀ ℕ // b.degree = κ} → 𝓞 F)
    (hc : ∀ i, height_bound_monomial_system.log_house (c i) ≤ R) (hsum : ∑ i, c i * eval y (monomial i.1 1) = 0) : c = 0 := by
  classical
  by_contra kernel_nonzero
  apply h
  refine ⟨∑ b, monomial b.1 (c b), ?_, ?_, ?_, ?_⟩
  · obtain ⟨b₀, hb₀⟩ := Function.ne_iff.mp kernel_nonzero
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
    · rw [Finset.sum_eq_zero fun b _ => if_neg fun (h' : b.1 = a) => ha (h' ▸ b.2), log_house_zero f_is_additive]
      exact hR
  · rw [map_sum]
    convert hsum using 2 with b
    simp [eval_monomial]

end section_name_17

section section_scope_3
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ} {α β S : Type} [CommRing S] [Algebra K S]

theorem witt_vector_eval_coeff_p_adic_valuation_height_identities (hn : 0 < n) (den : MvPolynomial α (WittVector p K)) (x : witt_vector_family p (α ⊕ β) S) :
    ev K (fun _ : α ⊕ β => n) x (multivariate_polynomial_homogeneous.number_field_height_closure.witt_poly_invertibility_element p K n (β := β) den) = (multivariate_polynomial_homogeneous.number_field_height_closure.witt_eval_hom_number_field_height_closure p K (x ∘ Sum.inl) den).coeff 0 ^ p ^ (n - 1) := by
  simp only [multivariate_polynomial_homogeneous.number_field_height_closure.witt_poly_invertibility_element, map_pow]
  congr 1
  have key : ∀ W : WittVector p (multivariate_polynomial_homogeneous.number_field_height_closure.witt_polynomial_ring K n (α ⊕ β)),
      ev K (fun _ : α ⊕ β => n) x (W.coeff 0) = WittVector.constantCoeff (WittVector.map (ev K _ x).toRingHom W) :=
    fun W => by simp [WittVector.map_coeff]
  rw [key]
  change WittVector.constantCoeff (WittVector.map (ev K _ x).toRingHom
      (eval₂ (WittVector.map (algebraMap K (multivariate_polynomial_homogeneous.number_field_height_closure.witt_polynomial_ring K n (α ⊕ β)))) (fun a => teichm_ller_lift p _ K (Sum.inl a)) den)) =
    WittVector.constantCoeff (eval₂ (WittVector.map (algebraMap K S)) (x ∘ Sum.inl) den)
  rw [eval₂_comp_left, eval₂_comp_left, eval₂_comp_left]
  congr 1
  · ext w
    simp [WittVector.map_coeff]
  · funext a
    simp [WittVector.map_coeff, teichm_ller_lift, ev, hn]
    exact aeval_X _ _

end section_scope_3

end bounded_height_framework.V.number_field_p_adic_transfer.p_adic_valuation_height_identities
