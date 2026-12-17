import Proofs.number_field_approximation

section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds.approximation_teichmuller.birational_geometry_bundle_main_estimates_and_descent
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial NumberField Module diophantine_approximation_height_bounds bounded_height_framework.height_bound_implications.shift_invariance_bounds
  bounded_height_framework.V.number_field_p_adic_transfer
open bounded_height_framework.height_bound_monomial_system (log_house discr_log_bound_height_bound_monomial_system)

def monomial_sum_coefficients : Prop := ∀ (σ μ : Type) [Fintype μ] (κ : ℕ) (mon : μ → σ →₀ ℕ),
    Function.Injective mon →
  (∀ b, Finsupp.degree (mon b) = κ) → ∀ (F : Type) [Field F] [NumberField F] (y : σ → 𝓞 F) (L : ℝ)
      (c : μ → 𝓞 F),
    0 ≤ L → (∀ b, log_house (c b) ≤ L) → c ≠ 0 → ∑ b, c b * (mon b).prod (fun j m => y j ^ m) = 0 →
        homogeneous_polynomial_vanishing_number_field_p_adic_transfer κ L y

end bounded_height_framework.diophantine_approximation_bounds.approximation_teichmuller.birational_geometry_bundle_main_estimates_and_descent

end

end

section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds.approximation_teichmuller.birational_geometry_bundle_main_estimates_and_descent
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial NumberField Module diophantine_approximation_height_bounds bounded_height_framework.height_bound_implications.shift_invariance_bounds
  bounded_height_framework.V.number_field_p_adic_transfer
open bounded_height_framework.height_bound_monomial_system (log_house discr_log_bound_height_bound_monomial_system)
open bounded_height_framework.V (eval_split_vars_hom)

def ring_hom_eval_commutes : Prop := ∀ (γ α R S : Type) [CommRing R] [CommRing S] (f : R →+* S) (c : γ → R)
    (x : α → R)
  (g : MvPolynomial (γ ⊕ α) ℤ), eval (f ∘ x) (specialize (f ∘ c) g) = f (eval_split_vars_hom c x g)

def witt_eval_coeff_zero_commute : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) (α β : Type)
  (den : MvPolynomial α (WittVector p K)) (x : α → WittVector p K), 0 < n →
      (eval x den).coeff 0 ≠ 0 →
    denominator_power_element p K n (β := β) den ≠ 0

end bounded_height_framework.diophantine_approximation_bounds.approximation_teichmuller.birational_geometry_bundle_main_estimates_and_descent

end

end

section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds.approximation_teichmuller.birational_geometry_bundle_main_estimates_and_descent
open MvPolynomial NumberField Module bounded_height_framework.V.number_field_p_adic_transfer
open bounded_height_framework.height_bound_monomial_system (log_house discr_log_bound_height_bound_monomial_system)
open bounded_height_framework.V (eval_split_vars_hom)

namespace valuation_coefficient_bounds_3

variable {F : Type} [Field F] [NumberField F]

theorem log_house_zero_is_zero : log_house (0 : 𝓞 F) = 0 := by
  simp [log_house, NumberField.house]

theorem valuation_nat_cast (f_is_additive : house_bound_and_subadditive_height) (n : ℕ) : log_house (n : 𝓞 F) = negation_vector n := by
  simpa using ((f_is_additive F).2 0 0).2.2.2.2.2.2.2.2.2 n

theorem valuation_one_valuation_coefficient_bounds_2 (f_is_additive : house_bound_and_subadditive_height) : log_house (1 : 𝓞 F) = 0 := by
  simpa [negation_vector] using valuation_nat_cast (F := F) f_is_additive 1

theorem height_prod_le_mul (f_is_additive : house_bound_and_subadditive_height) {ι : Type} (s : Finset ι) (g : ι → 𝓞 F) :
    log_house (∏ i ∈ s, g i) ≤ ∑ i ∈ s, log_house (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [valuation_one_valuation_coefficient_bounds_2 f_is_additive]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    linarith [((f_is_additive F).2 (g a) (∏ i ∈ s, g i)).1]

theorem integral_height_pow_le_mul (f_is_additive : house_bound_and_subadditive_height) (x : 𝓞 F) (n : ℕ) : log_house (x ^ n) ≤ n * log_house x := by
  simpa using height_prod_le_mul f_is_additive (Finset.range n) (fun _ => x)

theorem valuation_finsupp_prod_bound (f_is_additive : house_bound_and_subadditive_height) {σ : Type} (s : σ →₀ ℕ) (y : σ → 𝓞 F) {B : ℝ}
    (hB : ∀ j, log_house (y j) ≤ B) : log_house (s.prod fun j m => y j ^ m) ≤ Finsupp.degree s * B := by
  rw [Finsupp.prod, Finsupp.degree_apply, Nat.cast_sum, Finset.sum_mul]
  exact (height_prod_le_mul f_is_additive _ _).trans (Finset.sum_le_sum fun j _ =>
    (integral_height_pow_le_mul f_is_additive _ _).trans (mul_le_mul_of_nonneg_left (hB j) (Nat.cast_nonneg _)))

theorem sum_val_bound (f_is_additive : house_bound_and_subadditive_height) {ι : Type} (s : Finset ι) (g : ι → 𝓞 F) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ i ∈ s, log_house (g i) ≤ B) : log_house (∑ i ∈ s, g i) ≤ B + s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [log_house_zero_is_zero, hB]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, Nat.cast_succ]
    have h1 := h a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    have h3 := ((f_is_additive F).2 (g a) (∑ i ∈ s, g i)).2.1
    have h4 : max (log_house (g a)) (log_house (∑ i ∈ s, g i)) ≤ B + s.card :=
      max_le (by linarith [(Nat.cast_nonneg s.card : (0 : ℝ) ≤ s.card)]) h2
    linarith

theorem det_bound_by_entry_max (f_is_additive : house_bound_and_subadditive_height) {μ : Type} [Fintype μ] [DecidableEq μ]
    (A : Matrix μ μ (𝓞 F)) {B : ℝ}
    (hB : 0 ≤ B) (h : ∀ i j, log_house (A i j) ≤ B) :
    log_house A.det ≤ Fintype.card μ * B + (Fintype.card μ).factorial := by
  rw [Matrix.det_apply]
  have log_height_bound : ∀ π : Equiv.Perm μ, log_house (Equiv.Perm.sign π • ∏ i, A (π i) i) ≤
      Fintype.card μ * B := by
    intro π
    have hp : log_house (∏ i, A (π i) i) ≤ Fintype.card μ * B :=
      (height_prod_le_mul f_is_additive _ _).trans ((Finset.sum_le_sum fun i _ => h (π i) i).trans (by simp))
    rcases Int.units_eq_one_or (Equiv.Perm.sign π) with hs | hs
    · rwa [hs, one_smul]
    · rwa [hs, Units.neg_smul, one_smul, ((f_is_additive F).2 _ 0).2.2.1]
  refine (sum_val_bound f_is_additive _ _ (by positivity) fun π _ => log_height_bound π).trans (le_of_eq ?_)
  rw [Finset.card_univ, Fintype.card_perm]

end valuation_coefficient_bounds_3

end bounded_height_framework.diophantine_approximation_bounds.approximation_teichmuller.birational_geometry_bundle_main_estimates_and_descent

end

end

section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds.approximation_teichmuller.birational_geometry_bundle_main_estimates_and_descent
open MvPolynomial NumberField
open bounded_height_framework.height_bound_monomial_system (log_house)

namespace monomial_sum_coefficients

theorem log_house_zero_is_zero {F : Type} [Field F] [NumberField F] : log_house (0 : 𝓞 F) = 0 := by
  simp [log_house, NumberField.house]

theorem monomial_sum_coeff_at_injective_index {σ μ R : Type} [Fintype μ] [CommSemiring R] (mon : μ → σ →₀ ℕ)
    (h_nat_degree_bound : Function.Injective mon) (c : μ → R) (b : μ) :
    (∑ i, monomial (mon i) (c i)).coeff (mon b) = c b := by
  classical
  rw [coeff_sum, Finset.sum_eq_single b]
  · simp
  · intro i _ hi
    simp [coeff_monomial, h_nat_degree_bound.ne hi]
  · simp

theorem sum_monomial_coeff_zero {σ μ R : Type} [Fintype μ] [CommSemiring R] (mon : μ → σ →₀ ℕ)
    (c : μ → R)
    (a : σ →₀ ℕ) (ha : ∀ b, mon b ≠ a) : (∑ i, monomial (mon i) (c i)).coeff a = 0 := by
  classical
  rw [coeff_sum]
  exact Finset.sum_eq_zero fun i _ => by simp [coeff_monomial, ha i]

end monomial_sum_coefficients

open monomial_sum_coefficients in
theorem bounded_linear_independence_of_monomials_diophantine_approximation_main_4_2 : monomial_sum_coefficients := by
  intro σ μ _ κ mon h_nat_degree_bound total_coeff_degree F _ _ y L c hL hc hc0 hrel
  refine ⟨∑ b, monomial (mon b) (c b), ?_, ?_, ?_, ?_⟩
  · obtain ⟨b, hb⟩ := Function.ne_iff.mp hc0
    intro h
    exact hb (by rw [← monomial_sum_coeff_at_injective_index mon h_nat_degree_bound c b, h]; simp)
  · exact IsHomogeneous.sum _ _ _ fun b _ => isHomogeneous_monomial (c b) (total_coeff_degree b)
  · intro a
    by_cases ha : ∃ b, mon b = a
    · obtain ⟨b, rfl⟩ := ha
      rw [monomial_sum_coeff_at_injective_index mon h_nat_degree_bound c b]
      exact hc b
    · push Not at ha
      rw [sum_monomial_coeff_zero mon c a ha, log_house_zero_is_zero]
      exact hL
  · simpa [map_sum, eval_monomial] using hrel

end bounded_height_framework.diophantine_approximation_bounds.approximation_teichmuller.birational_geometry_bundle_main_estimates_and_descent

end

end

section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds.approximation_teichmuller.birational_geometry_bundle_main_estimates_and_descent
open MvPolynomial bounded_height_framework.V.number_field_p_adic_transfer
open bounded_height_framework.V (eval_split_vars_hom)

theorem eval_specialize_eq_map_eval_trivial : ring_hom_eval_commutes := by
  intro γ α R S _ _ f c x g
  induction g using MvPolynomial.induction_on with
  | C a => simp [specialize, eval_split_vars_hom]
  | add p q hp hq => simp only [specialize, eval_split_vars_hom, map_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p v hp =>
    simp only [specialize, eval_split_vars_hom, map_mul] at hp ⊢
    rw [hp]
    cases v <;> simp

end bounded_height_framework.diophantine_approximation_bounds.approximation_teichmuller.birational_geometry_bundle_main_estimates_and_descent

end

end

section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds.approximation_teichmuller.birational_geometry_bundle_main_estimates_and_descent
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework.height_bound_implications.shift_invariance_bounds

namespace witt_eval_coeff_zero_commute

theorem witt_vector_eval2_coeff_zero_witt_eval_coeff_zero_commute {R S σ : Type} [CommRing R] [CommRing S] {p : ℕ} [Fact p.Prime]
    (f : R →+* WittVector p S) (z : σ → WittVector p S) (P : MvPolynomial σ R) :
    (eval₂ f z P).coeff 0 = eval₂ (WittVector.constantCoeff.comp f) (fun a => (z a).coeff 0) P := by
  have h := hom_eval₂ P f WittVector.constantCoeff z
  simpa [WittVector.constantCoeff_apply] using h

theorem witt_vector_eval_coeff_zero_commutes_witt_eval_coeff_zero_commute (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) {α β : Type} (hn : 0 < n)
    (den : MvPolynomial α (WittVector p K)) (y : α ⊕ β → WittVector p K) :
    ev K (fun _ : α ⊕ β => n) y ((witt_vector_eval_hom p K (fun a => teichm_ller_lift p _ K (.inl a)) den).coeff 0) =
      (eval (y ∘ Sum.inl) den).coeff 0 := by
  rw [witt_vector_eval_hom, coe_eval₂Hom, witt_vector_eval2_coeff_zero_witt_eval_coeff_zero_commute, ← AlgHom.coe_toRingHom, hom_eval₂,
      MvPolynomial.eval,
    coe_eval₂Hom, witt_vector_eval2_coeff_zero_witt_eval_coeff_zero_commute]
  congr 1
  · ext c
    simp [WittVector.constantCoeff_apply, WittVector.map_coeff]
  · funext a
    simp only [teichm_ller_lift, WittVector.coeff_mk, hn, dite_true, ev, Function.comp_apply,
        AlgHom.coe_toRingHom]
    exact aeval_X _ _

end witt_eval_coeff_zero_commute

open witt_eval_coeff_zero_commute in
theorem witt_vector_nonvanishing_denominator : witt_eval_coeff_zero_commute := by
  intro p _ K _ n α β den x hn hx scaled_eval_bound
  have key := congrArg (ev K (fun _ : α ⊕ β => n) (Sum.elim x 0)) scaled_eval_bound
  rw [denominator_power_element, map_pow, witt_vector_eval_coeff_zero_commutes_witt_eval_coeff_zero_commute p K n hn, map_zero] at key
  exact pow_ne_zero _ hx key

end bounded_height_framework.diophantine_approximation_bounds.approximation_teichmuller.birational_geometry_bundle_main_estimates_and_descent

end

end
