import Proofs.witt_vector_approximation

section

noncomputable section
namespace multivariate_polynomial_homogeneous.witt_vector_height_assembly.step_finite_decomposition
open bounded_height_framework bounded_height_framework.V MvPolynomial NumberField
open bounded_height_framework.height_bound_monomial_system (log_house)
open bounded_height_framework.V.algebraic_independence_bounding (main_estimates_and_descent)

section Monomial
variable {γ α : Type}

private lemma specialize_mul_X_pow_witt_vector_approximation_2_3 {R : Type} [CommRing R] (c : γ → R) (i : γ ⊕ α) (e : ℕ)
    (p : MvPolynomial (γ ⊕ α) ℤ) :
    approximation_teichmuller.number_field_p_adic_transfer.specialize c (X i ^ e * p) = Sum.elim
        (fun j => C (c j)) X i ^ e * approximation_teichmuller.number_field_p_adic_transfer.specialize c p := by
  simp [approximation_teichmuller.number_field_p_adic_transfer.specialize]

private lemma specialize_sum_witt_vector_approximation_2 {R ι : Type} [CommRing R] (c : γ → R) (s : Finset ι)
    (p : ι → MvPolynomial (γ ⊕ α) ℤ) : approximation_teichmuller.number_field_p_adic_transfer.specialize c (∑ i ∈ s, p i) = ∑ i ∈ s,
        approximation_teichmuller.number_field_p_adic_transfer.specialize c (p i) :=
  map_sum _ _ _

private lemma specialize_monomial_totalDegree_le {R : Type} [CommRing R] (c : γ → R)
    (s : γ ⊕ α →₀ ℕ) (k : ℤ) : (approximation_teichmuller.number_field_p_adic_transfer.specialize c (monomial s k)).totalDegree ≤
        s.degree := by
  induction s using Finsupp.induction with
  | zero =>
    rw [monomial_zero', approximation_teichmuller.number_field_p_adic_transfer.specialize, aeval_C, MvPolynomial.algebraMap_apply,
        totalDegree_C]
    exact Nat.zero_le _
  | single_add i e s _ _ ih =>
    rw [monomial_single_add, specialize_mul_X_pow_witt_vector_approximation_2_3, map_add, Finsupp.degree_single]
    refine (totalDegree_mul _ _).trans (add_le_add ?_ ih)
    rcases i with j | l
    · rw [Sum.elim_inl, ← map_pow, totalDegree_C]
      exact Nat.zero_le _
    · rw [Sum.elim_inr, X_pow_eq_monomial]
      exact (totalDegree_monomial_le _ _).trans (by simp)

variable {F : Type} [Field F] [NumberField F]

private lemma house_coeff_bound_specialized_monomial (c : γ → 𝓞 F) {H : ℝ} (hH : 1 ≤ H)
    (hc : ∀ j, house (c j : F) ≤ H) (s : γ ⊕ α →₀ ℕ) (k : ℤ) (a : α →₀ ℕ) :
    house ((approximation_teichmuller.number_field_p_adic_transfer.specialize c (monomial s k)).coeff a : F) ≤ |(k : ℝ)| * H ^ s.degree :=
        by
  classical
  induction s using Finsupp.induction generalizing a with
  | zero =>
    rw [monomial_zero', approximation_teichmuller.number_field_p_adic_transfer.specialize, aeval_C, MvPolynomial.algebraMap_apply, coeff_C]
    split_ifs
    · simp
    · simp [house]
  | single_add i e s _ _ ih =>
    rw [monomial_single_add, specialize_mul_X_pow_witt_vector_approximation_2_3, map_add, Finsupp.degree_single, pow_add]
    have hk : 0 ≤ |(k : ℝ)| * H ^ s.degree := by positivity
    rcases i with j | l
    · rw [Sum.elim_inl, ← map_pow, coeff_C_mul]
      push_cast
      calc _ ≤ house (c j : F) ^ e * house ((approximation_teichmuller.number_field_p_adic_transfer.specialize c (monomial s k)).coeff a :
            F) :=
            (house_mul_le _ _).trans
              (mul_le_mul_of_nonneg_right (house_pow _ _).le (house_nonneg _))
        _ ≤ H ^ e * (|(k : ℝ)| * H ^ s.degree) :=
            mul_le_mul (pow_le_pow_left₀ (house_nonneg _) (hc j) e) (ih a) (house_nonneg _)
              (by positivity)
        _ = _ := by ring
    · rw [Sum.elim_inr, X_pow_eq_monomial, coeff_monomial_mul']
      have h_nonneg_7 : 1 ≤ H ^ e := one_le_pow₀ hH
      split_ifs
      · rw [one_mul]
        nlinarith [ih (a - Finsupp.single l e)]
      · simpa [house] using by positivity

private lemma house_bound_combined_specialization (c : γ → 𝓞 F) (x : α → 𝓞 F) {H : ℝ}
    (boolean_component_weight : ∀ i, house ((Sum.elim c x i : 𝓞 F) : F) ≤ H) (s : γ ⊕ α →₀ ℕ) (k : ℤ) :
    house (mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c x (monomial s k) : F) ≤ |(k : ℝ)| * H ^ s.degree := by
  induction s using Finsupp.induction with
  | zero => simp [mv_polynomial_eval_hom_multivariate_polynomial_homogeneous]
  | single_add i e s _ _ ih =>
    have hX : mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c x (X i) = Sum.elim c x i := by simp [mv_polynomial_eval_hom_multivariate_polynomial_homogeneous]
    rw [monomial_single_add, map_mul, map_pow, hX, map_add, Finsupp.degree_single, pow_add]
    push_cast
    calc _ ≤ house ((Sum.elim c x i : 𝓞 F) : F) ^ e *
          house (mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c x (monomial s k) : F) :=
          (house_mul_le _ _).trans (mul_le_mul_of_nonneg_right (house_pow _ _).le (house_nonneg _))
      _ ≤ H ^ e * (|(k : ℝ)| * H ^ s.degree) :=
          mul_le_mul (pow_le_pow_left₀ (house_nonneg _) (boolean_component_weight i) e) ih (house_nonneg _)
            (pow_nonneg ((house_nonneg _).trans (boolean_component_weight i)) e)
      _ = _ := by ring

end Monomial

private lemma support_sum_bound {σ : Type} {f : MvPolynomial σ ℤ} {g : ℕ} (hf : main_estimates_and_descent g f)
    {H : ℝ} (hH : 1 ≤ H) (t : (σ →₀ ℕ) → ℝ)
    (ht : ∀ s ∈ f.support, t s ≤ |(f.coeff s : ℝ)| * H ^ s.degree) :
    ∑ s ∈ f.support, t s ≤ 2 ^ g * H ^ g := by
  calc ∑ s ∈ f.support, t s ≤ ∑ s ∈ f.support, |(f.coeff s : ℝ)| * H ^ g :=
        Finset.sum_le_sum fun s hs => (ht s hs).trans <| mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ hH ((le_totalDegree hs).trans hf.1)) (abs_nonneg _)
    _ = ((∑ s ∈ f.support, (f.coeff s).natAbs : ℕ) : ℝ) * H ^ g := by
        rw [← Finset.sum_mul]
        push_cast
        simp [Nat.cast_natAbs]
    _ ≤ 2 ^ g * H ^ g := by
        gcongr
        exact_mod_cast hf.2

variable {F : Type} [Field F] [NumberField F]

private lemma house_le_exp_of_log_bound {y : 𝓞 F} {L : ℝ} (h : log_house y ≤ L) :
    house (y : F) ≤ Real.exp L := by
  have hpos : 0 < max 1 (house (y : F)) := lt_max_of_lt_left one_pos
  calc house (y : F) ≤ max 1 (house (y : F)) := le_max_right _ _
    _ = Real.exp (log_house y) := (Real.exp_log hpos).symm
    _ ≤ Real.exp L := Real.exp_le_exp.mpr h

private lemma G_prime_lower_bound_number_field_approximation_and_witt_vectors_3 {a : ℕ} {G G' : ℕ → ℕ} (hGG' : field_lifting_and_implicit_function a G G') (g : ℕ) :
    2 * g ≤ G' g := by
  have h_growth_axioms : ∀ b, (b + 2) ^ 2 ≤ G b := fun b =>
    (Nat.pow_le_pow_left (by omega) 2).trans ((Nat.pow_le_pow_right (by omega)
      (by nlinarith [Nat.zero_le a] : 2 ≤ (a + 10) ^ 2)).trans (hGG'.1.2 b))
  have hlt : ∀ b, b ≤ G b := fun b => (by nlinarith : b ≤ (b + 2) ^ 2).trans (h_growth_axioms b)
  have fiber_product_construction : ∀ n b, b ≤ G^[n] b := by
    intro n
    induction n with
    | zero => exact fun b => le_rfl
    | succ n ih =>
      intro b
      rw [Function.iterate_succ_apply']
      exact (ih b).trans (hlt _)
  calc 2 * g ≤ (g + 2) ^ 2 := by nlinarith
    _ ≤ G g := h_growth_axioms g
    _ ≤ G (G^[8] g) := hGG'.1.1 (fiber_product_construction 8 g)
    _ = G^[9] g := (Function.iterate_succ_apply' G 8 g).symm
    _ ≤ G' g := hGG'.2 g

private lemma valuation_le_log_house {a : ℕ} {G G' : ℕ → ℕ} (hGG' : field_lifting_and_implicit_function a G G') {g : ℕ} {L : ℝ}
    (hL : 1 ≤ L)
    {y : 𝓞 F} (h : house (y : F) ≤ 2 ^ g * Real.exp L ^ g) : log_house y ≤ G' g * L := by
  have hB : 1 ≤ (2 : ℝ) ^ g * Real.exp L ^ g :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two)
      (one_le_pow₀ (Real.one_le_exp (by linarith)))
  have nonvanishing_log_representation : Real.log ((2 : ℝ) ^ g * Real.exp L ^ g) = g * Real.log 2 + g * L := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_exp]
  have h2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (x := 2) two_pos
    linarith
  have hG : (2 * g : ℝ) ≤ G' g := by exact_mod_cast G_prime_lower_bound_number_field_approximation_and_witt_vectors_3 hGG' g
  calc log_house y ≤ Real.log ((2 : ℝ) ^ g * Real.exp L ^ g) :=
        Real.log_le_log (lt_max_of_lt_left one_pos) (max_le hB h)
    _ = g * Real.log 2 + g * L := nonvanishing_log_representation
    _ ≤ 2 * g * L := by nlinarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)]
    _ ≤ G' g * L := mul_le_mul_of_nonneg_right hG (by linarith)

theorem algorithm_requirements_bundle.irreducible_divisibility_extension : induction_scheme_wrapper_number_field_approximation_and_witt_vectors height_bound_main.polynomial_specialization_bound := by
  classical
  intro a G G' hGG' γ α f g hf
  refine ⟨fun R _ c => ?_, fun F _ _ c L hL hc => ?_⟩
  · rw [f.as_sum, specialize_sum_witt_vector_approximation_2]
    refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun s hs => ?_)
    exact (specialize_monomial_totalDegree_le c s _).trans ((le_totalDegree hs).trans hf.1)
  have hH : 1 ≤ Real.exp L := Real.one_le_exp (by linarith)
  refine ⟨fun a => valuation_le_log_house hGG' hL ?_, fun x hx => valuation_le_log_house hGG' hL ?_⟩
  · rw [f.as_sum, specialize_sum_witt_vector_approximation_2, coeff_sum]
    push_cast
    exact (house_sum_le_sum_house _ _).trans (support_sum_bound hf hH _ fun s _ =>
      house_coeff_bound_specialized_monomial c hH (fun j => house_le_exp_of_log_bound (hc j)) s _ a)
  · rw [f.as_sum, map_sum]
    push_cast
    have boolean_component_weight : ∀ i, house ((Sum.elim c x i : 𝓞 F) : F) ≤ Real.exp L := fun i =>
      house_le_exp_of_log_bound (by cases i <;> simp [hc, hx])
    exact (house_sum_le_sum_house _ _).trans (support_sum_bound hf hH _ fun s _ =>
      house_bound_combined_specialization c x boolean_component_weight s _)

end multivariate_polynomial_homogeneous.witt_vector_height_assembly.step_finite_decomposition
