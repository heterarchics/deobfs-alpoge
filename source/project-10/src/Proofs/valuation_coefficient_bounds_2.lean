module
public import Proofs.diophantine_approximation_main_2

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds.approximation_teichmuller.birational_geometry_bundle_main_implication_chain_2
open MvPolynomial NumberField Module bounded_height_framework.V.number_field_p_adic_transfer
open bounded_height_framework.height_bound_monomial_system (log_house discr_log_bound_height_bound_monomial_system)
open bounded_height_framework.V (ring_hom_from_pq)

namespace valuation_coefficient_bounds_3

variable {F : Type} [Field F] [NumberField F]

theorem map_zero_is_zero_monomial_sum_coefficients : log_house (0 : 𝓞 F) = 0 := by
  simp [log_house, NumberField.house]

theorem valuation_nat_cast (f_is_additive : height_function_axioms_number_field_p_adic_transfer_2) (n : ℕ) : log_house (n : 𝓞 F) = negation_vector n := by
  simpa using ((f_is_additive F).2 0 0).2.2.2.2.2.2.2.2.2 n

theorem valuation_one_valuation_coefficient_bounds_2 (f_is_additive : height_function_axioms_number_field_p_adic_transfer_2) : log_house (1 : 𝓞 F) = 0 := by
  simpa [negation_vector] using valuation_nat_cast (F := F) f_is_additive 1

theorem valuation_product_le_sum_valuation_coefficient_bounds_2 (f_is_additive : height_function_axioms_number_field_p_adic_transfer_2) {ι : Type} (s : Finset ι) (g : ι → 𝓞 F) :
    log_house (∏ i ∈ s, g i) ≤ ∑ i ∈ s, log_house (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [valuation_one_valuation_coefficient_bounds_2 f_is_additive]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    linarith [((f_is_additive F).2 (g a) (∏ i ∈ s, g i)).1]

theorem valuation_pow_le_mul_valuation_coefficient_bounds_2 (f_is_additive : height_function_axioms_number_field_p_adic_transfer_2) (x : 𝓞 F) (n : ℕ) : log_house (x ^ n) ≤ n * log_house x := by
  simpa using valuation_product_le_sum_valuation_coefficient_bounds_2 f_is_additive (Finset.range n) (fun _ => x)

theorem valuation_finsupp_prod_bound (f_is_additive : height_function_axioms_number_field_p_adic_transfer_2) {σ : Type} (s : σ →₀ ℕ) (y : σ → 𝓞 F) {B : ℝ}
    (hB : ∀ j, log_house (y j) ≤ B) : log_house (s.prod fun j m => y j ^ m) ≤ Finsupp.degree s * B := by
  rw [Finsupp.prod, Finsupp.degree_apply, Nat.cast_sum, Finset.sum_mul]
  exact (valuation_product_le_sum_valuation_coefficient_bounds_2 f_is_additive _ _).trans (Finset.sum_le_sum fun j _ =>
    (valuation_pow_le_mul_valuation_coefficient_bounds_2 f_is_additive _ _).trans (mul_le_mul_of_nonneg_left (hB j) (Nat.cast_nonneg _)))

theorem sum_bounded_by_bound_plus_cardinality (f_is_additive : height_function_axioms_number_field_p_adic_transfer_2) {ι : Type} (s : Finset ι) (g : ι → 𝓞 F) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ i ∈ s, log_house (g i) ≤ B) : log_house (∑ i ∈ s, g i) ≤ B + s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [map_zero_is_zero_monomial_sum_coefficients, hB]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, Nat.cast_succ]
    have h1 := h a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    have h3 := ((f_is_additive F).2 (g a) (∑ i ∈ s, g i)).2.1
    have h4 : max (log_house (g a)) (log_house (∑ i ∈ s, g i)) ≤ B + s.card :=
      max_le (by linarith [(Nat.cast_nonneg s.card : (0 : ℝ) ≤ s.card)]) h2
    linarith

theorem det_coeff_bound (f_is_additive : height_function_axioms_number_field_p_adic_transfer_2) {μ : Type} [Fintype μ] [DecidableEq μ] (A : Matrix μ μ (𝓞 F)) {B : ℝ}
    (hB : 0 ≤ B) (h : ∀ i j, log_house (A i j) ≤ B) :
    log_house A.det ≤ Fintype.card μ * B + (Fintype.card μ).factorial := by
  rw [Matrix.det_apply]
  have log_height_bound : ∀ π : Equiv.Perm μ, log_house (Equiv.Perm.sign π • ∏ i, A (π i) i) ≤ Fintype.card μ * B := by
    intro π
    have hp : log_house (∏ i, A (π i) i) ≤ Fintype.card μ * B :=
      (valuation_product_le_sum_valuation_coefficient_bounds_2 f_is_additive _ _).trans ((Finset.sum_le_sum fun i _ => h (π i) i).trans (by simp))
    rcases Int.units_eq_one_or (Equiv.Perm.sign π) with hs | hs
    · rwa [hs, one_smul]
    · rwa [hs, Units.neg_smul, one_smul, ((f_is_additive F).2 _ 0).2.2.1]
  refine (sum_bounded_by_bound_plus_cardinality f_is_additive _ _ (by positivity) fun π _ => log_height_bound π).trans (le_of_eq ?_)
  rw [Finset.card_univ, Fintype.card_perm]

theorem sub_coeff_bound (f_is_additive : height_function_axioms_number_field_p_adic_transfer_2) {ι : Type} {P Q : MvPolynomial ι (𝓞 F)} {A B : ℝ}
    (hP : ∀ m, log_house (P.coeff m) ≤ A) (hQ : ∀ m, log_house (Q.coeff m) ≤ B) (m : ι →₀ ℕ) :
    log_house ((P - Q).coeff m) ≤ max A B + 1 := by
  rw [coeff_sub, sub_eq_add_neg]
  have h := ((f_is_additive F).2 (P.coeff m) (-Q.coeff m)).2.1
  rw [((f_is_additive F).2 (Q.coeff m) 0).2.2.1] at h
  linarith [max_le_max (hP m) (hQ m)]

theorem add_coeff_bound (f_is_additive : height_function_axioms_number_field_p_adic_transfer_2) {ι : Type} {P Q : MvPolynomial ι (𝓞 F)} {A B : ℝ}
    (hP : ∀ m, log_house (P.coeff m) ≤ A) (hQ : ∀ m, log_house (Q.coeff m) ≤ B) (m : ι →₀ ℕ) :
    log_house ((P + Q).coeff m) ≤ max A B + 1 := by
  rw [show (P + Q).coeff m = P.coeff m + Q.coeff m by simp]
  linarith [((f_is_additive F).2 (P.coeff m) (Q.coeff m)).2.1, max_le_max (hP m) (hQ m)]

theorem mul_X_coeff_bound {ι : Type} {P : MvPolynomial ι (𝓞 F)} {A : ℝ} (hA : 0 ≤ A)
    (hP : ∀ m, log_house (P.coeff m) ≤ A) (s : ι) (m : ι →₀ ℕ) : log_house ((X s * P).coeff m) ≤ A := by
  classical
  rw [coeff_X_mul']
  split_ifs
  · exact hP _
  · rwa [map_zero_is_zero_monomial_sum_coefficients]

theorem rename_coeff_bound {ι κ : Type} {f : ι → κ} (hf : Function.Injective f) {P : MvPolynomial ι (𝓞 F)} {A : ℝ}
    (hA : 0 ≤ A) (hP : ∀ m, log_house (P.coeff m) ≤ A) (m : κ →₀ ℕ) : log_house ((rename f P).coeff m) ≤ A := by
  by_cases h : ∃ u, Finsupp.mapDomain f u = m
  · obtain ⟨u, rfl⟩ := h
    rw [coeff_rename_mapDomain f hf]
    exact hP u
  · rw [coeff_rename_eq_zero f P m fun u hu => (h ⟨u, hu⟩).elim, map_zero_is_zero_monomial_sum_coefficients]
    exact hA

theorem monomial_coeff_bound_valuation_coefficient_bounds_2 (f_is_additive : height_function_axioms_number_field_p_adic_transfer_2) {ι : Type} (s m : ι →₀ ℕ) :
    log_house ((monomial s (1 : 𝓞 F)).coeff m) ≤ 0 := by
  classical
  rw [coeff_monomial]
  split_ifs
  · rw [valuation_one_valuation_coefficient_bounds_2 f_is_additive]
  · rw [map_zero_is_zero_monomial_sum_coefficients]

theorem X_coeff_bound (f_is_additive : height_function_axioms_number_field_p_adic_transfer_2) {ι : Type} (s : ι) (m : ι →₀ ℕ) : log_house ((X s : MvPolynomial ι (𝓞 F)).coeff m) ≤ 0 := by
  have h := X_pow_eq_monomial (R := 𝓞 F) (n := s) (e := 1)
  rw [pow_one] at h
  rw [h]
  exact monomial_coeff_bound_valuation_coefficient_bounds_2 f_is_additive _ m


theorem rational_expression_coeff_bound (f_is_additive : height_function_axioms_number_field_p_adic_transfer_2) {α β σ μ : Type} (den : MvPolynomial α (𝓞 F))
    (num : β → MvPolynomial α (𝓞 F)) (e : σ → α) (u : α) (a E : ℕ) (mon : μ → σ →₀ ℕ) {B : ℝ} (hB : 0 ≤ B)
    (hden : ∀ m, log_house (den.coeff m) ≤ B) (hnum : ∀ l m, log_house ((num l).coeff m) ≤ B) (q : β ⊕ Bool ⊕ μ × μ)
    (m : variable_index_type_number_field_p_adic_transfer α β μ →₀ ℕ) : log_house ((constraint_polynomial_system_number_field_p_adic_transfer den num e u a E mon q).coeff m) ≤ B + 2 := by
  have hinj : Function.Injective (Sum.inl ∘ Sum.inl : α → variable_index_type_number_field_p_adic_transfer α β μ) :=
    Sum.inl_injective.comp Sum.inl_injective
  rcases q with l | s | ⟨b, i⟩
  · have h := sub_coeff_bound f_is_additive (P := rename (Sum.inl ∘ Sum.inl) den * X (Sum.inl (Sum.inr l)))
      (fun m => by rw [mul_comm]; exact mul_X_coeff_bound hB (rename_coeff_bound hinj hB hden) _ m)
      (rename_coeff_bound hinj hB (hnum l)) m
    rw [max_self] at h
    simp only [constraint_polynomial_system_number_field_p_adic_transfer]
    linarith
  · cases s
    · have h := sub_coeff_bound f_is_additive (X_coeff_bound (F := F) f_is_additive (Sum.inr (Sum.inl 1)))
        (mul_X_coeff_bound hB (rename_coeff_bound hinj hB hden) (Sum.inr (Sum.inl 0))) m
      rw [max_eq_right hB] at h
      simp only [constraint_polynomial_system_number_field_p_adic_transfer]
      linarith
    · have h := sub_coeff_bound f_is_additive (X_coeff_bound (F := F) f_is_additive (Sum.inr (Sum.inl 2)))
        (monomial_coeff_bound_valuation_coefficient_bounds_2 (F := F) f_is_additive
          ((Finsupp.single (Sum.inl (Sum.inl u)) a) + Finsupp.single (Sum.inr (Sum.inl 1)) E)) m
      rw [max_self] at h
      simp only [constraint_polynomial_system_number_field_p_adic_transfer, X_pow_eq_monomial, monomial_mul_monomial, one_mul]
      linarith
  · have h := sub_coeff_bound f_is_additive (X_coeff_bound (F := F) f_is_additive (Sum.inr (Sum.inr (Sum.inr (b, i, true)))))
      (add_coeff_bound f_is_additive (mul_X_coeff_bound le_rfl (monomial_coeff_bound_valuation_coefficient_bounds_2 (F := F) f_is_additive
          (Finsupp.mapDomain (Sum.inl ∘ Sum.inl ∘ e) (mon i))) (Sum.inr (Sum.inr (Sum.inl b))))
        (mul_X_coeff_bound le_rfl (X_coeff_bound (F := F) f_is_additive (Sum.inr (Sum.inr (Sum.inr (b, i, false)))))
          (Sum.inr (Sum.inl 3)))) m
    simp only [constraint_polynomial_system_number_field_p_adic_transfer, rename_monomial]
    refine h.trans ?_
    have : max (0 : ℝ) (max 0 0 + 1) + 1 = 2 := by norm_num
    linarith

theorem rational_expression_total_degree_bound {α β σ μ R : Type} [CommRing R] [Nontrivial R] (den : MvPolynomial α R)
    (num : β → MvPolynomial α R) (e : σ → α) (u : α) (a E : ℕ) (mon : μ → σ →₀ ℕ) {N D : ℕ}
    (hden : den.totalDegree ≤ N) (hnum : ∀ l, (num l).totalDegree ≤ N) (h_nat_degree_bound : ∀ i, Finsupp.degree (mon i) ≤ D)
    (q : β ⊕ Bool ⊕ μ × μ) : (constraint_polynomial_system_number_field_p_adic_transfer den num e u a E mon q).totalDegree ≤ N + a + E + D + 2 := by
  rcases q with l | s | ⟨b, i⟩
  · simp only [constraint_polynomial_system_number_field_p_adic_transfer]
    refine (totalDegree_sub _ _).trans (max_le ((totalDegree_mul _ _).trans ?_) ?_)
    · rw [totalDegree_X]
      have := (totalDegree_rename_le (Sum.inl ∘ Sum.inl : α → variable_index_type_number_field_p_adic_transfer α β μ) den).trans hden
      omega
    · have := (totalDegree_rename_le (Sum.inl ∘ Sum.inl : α → variable_index_type_number_field_p_adic_transfer α β μ) (num l)).trans (hnum l)
      omega
  · cases s
    · simp only [constraint_polynomial_system_number_field_p_adic_transfer]
      refine (totalDegree_sub _ _).trans (max_le (by rw [totalDegree_X]; omega) ((totalDegree_mul _ _).trans ?_))
      rw [totalDegree_X]
      have := (totalDegree_rename_le (Sum.inl ∘ Sum.inl : α → variable_index_type_number_field_p_adic_transfer α β μ) den).trans hden
      omega
    · simp only [constraint_polynomial_system_number_field_p_adic_transfer]
      refine (totalDegree_sub _ _).trans (max_le (by rw [totalDegree_X]; omega) ((totalDegree_mul _ _).trans ?_))
      rw [totalDegree_X_pow, totalDegree_X_pow]
      omega
  · simp only [constraint_polynomial_system_number_field_p_adic_transfer]
    refine (totalDegree_sub _ _).trans (max_le (by rw [totalDegree_X]; omega) ((totalDegree_add _ _).trans
      (max_le ((totalDegree_mul _ _).trans ?_) ((totalDegree_mul _ _).trans ?_))))
    · rw [totalDegree_X]
      have h1 := (totalDegree_rename_le (Sum.inl ∘ Sum.inl ∘ e : σ → variable_index_type_number_field_p_adic_transfer α β μ) (monomial (mon i) (1 : R))).trans
        (totalDegree_monomial_le (mon i) 1)
      have h2 : ((mon i).sum fun _ => id) = Finsupp.degree (mon i) := by
        rw [Finsupp.degree_apply]
        rfl
      have := h_nat_degree_bound i
      omega
    · rw [totalDegree_X, totalDegree_X]
      omega

end valuation_coefficient_bounds_3

open valuation_coefficient_bounds_3 in
theorem instance_diophantine_approximation_main_4 : pointwise_hypotheses_implies_main := by
  intro f_is_additive short bound sorted_perm_weighted_bound hcoeff_2 γ α β σ _ _ _ den num e u k d a E μ _ _ mon r hr
  obtain ⟨algebraic_height_bounds_3, hCs⟩ := short d μ
  obtain ⟨box_bound_combined, hCB⟩ := sorted_perm_weighted_bound d
  obtain ⟨state_type_bounded_approximation_arrays, h_det_nonzero⟩ := bound γ α den
  choose ceiling_of_N h_n_inl using fun l => bound γ α (num l)
  set N : ℕ := state_type_bounded_approximation_arrays + ∑ l, ceiling_of_N l
  have approx_le_n : state_type_bounded_approximation_arrays ≤ N := Nat.le_add_right _ _
  have h_ceil_le_n : ∀ l, ceiling_of_N l ≤ N := fun l =>
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)).trans (Nat.le_add_left _ _)
  set hensel_lift_main : ℕ := ∑ i, Finsupp.degree (mon i)
  have h_degree_bound_25 : ∀ i, Finsupp.degree (mon i) ≤ hensel_lift_main := fun i =>
    Finset.single_le_sum (f := fun i => Finsupp.degree (mon i)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  set K : ℝ := k + 1 with hK
  set W : ℝ := r + hensel_lift_main * k + |algebraic_height_bounds_3| + 1 with hW
  set cG : ℝ := N * K + |box_bound_combined| with power_series_homogenized_eval
  set cm : ℝ := W + |algebraic_height_bounds_3| with preservation
  set continuous_at_det_re_of_matrix : ℝ := Fintype.card μ * cm + (Fintype.card μ).factorial with hc_left
  set C : ℝ := k + N * K + (d * (N * K) + |box_bound_combined|) + cG + (a * k + E * cG) + 2 * W + cm + continuous_at_det_re_of_matrix + (d + 1) * |box_bound_combined| +
    (N + 2) + ((N + a + E + hensel_lift_main + 2 : ℕ) : ℝ) + |algebraic_height_bounds_3| with hC
  have h_abs_nonneg := abs_nonneg box_bound_combined
  have term_cdaqpe := abs_nonneg algebraic_height_bounds_3
  have n1 : 0 ≤ (k : ℝ) := by positivity
  have shift_two : 0 ≤ (N : ℝ) * K := by positivity
  have degree_triple : 0 ≤ (d : ℝ) * (N * K) := by positivity
  have square_cubic_bound : 0 ≤ cG := by rw [power_series_homogenized_eval]; positivity
  have triple_product_cubic_bound : 0 ≤ (a : ℝ) * k + E * cG := by positivity
  have product_bound_cubic_analytic_iteration_bounds : 0 ≤ W := by
    have : 0 ≤ (hensel_lift_main : ℝ) * k := by positivity
    linarith
  have main_hypotheses_chain_one : 0 ≤ cm := by linarith
  have h_cubic_analytic_bound : 0 ≤ continuous_at_det_re_of_matrix := by rw [hc_left]; positivity
  have product_bound_cubic : 0 ≤ ((d : ℝ) + 1) * |box_bound_combined| := by positivity
  have h_bound : 0 ≤ ((N + a + E + hensel_lift_main + 2 : ℕ) : ℝ) := by positivity
  have valuation_compat_2 : 0 ≤ C := by linarith
  refine ⟨C, valuation_compat_2, ?_⟩
  intro F _ _ hd ρ J c z τ M hρ rho_cont_diff hP hrel
  have h_discr_bound : 1 ≤ discr_log_bound_height_bound_monomial_system F := (f_is_additive F).1
  have h_prod_le_j : 1 ≤ ρ * J := h_discr_bound.trans hP.discr
  have j_squared_eq_neg_one : 0 < J := pos_of_mul_pos_right (by linarith) hρ.le
  have rho_j_le_j_2 : ρ * J ≤ J := mul_le_of_le_one_left j_squared_eq_neg_one.le rho_cont_diff
  have hJ1 : 1 ≤ J := by linarith
  have h_discr_log_le_j : discr_log_bound_height_bound_monomial_system F ≤ J := hP.discr.trans rho_j_le_j_2
  have h_nonneg_prod_3 : ∀ c' : ℝ, c' ≤ C → c' * J ≤ C * J := fun c' h => mul_le_mul_of_nonneg_right h j_squared_eq_neg_one.le
  have h_inv_k_le_h_j : 0 ≤ (k : ℝ) * J := by positivity
  have k_j_eq_j : K * J = k * J + J := by rw [hK]; ring
  have hz : ∀ l, log_house (z l) ≤ k * J := fun l =>
    (hP.size l).1.trans (mul_le_mul_of_nonneg_right (hP.size l).2 j_squared_eq_neg_one.le)
  have h_alg_map_in_e : ∀ g, log_house (c g) ≤ K * J := fun g => by linarith [hP.small g]
  have z_in_closed_ball : ∀ l, log_house (z l) ≤ K * J := fun l => by linarith [hz l]
  have h_discr_bound_2 : box_bound_combined * discr_log_bound_height_bound_monomial_system F ≤ |box_bound_combined| * J :=
    (mul_le_mul_of_nonneg_right (le_abs_self box_bound_combined) (by linarith)).trans (mul_le_mul_of_nonneg_left h_discr_log_le_j h_abs_nonneg)
  have h_abs_mul_le : algebraic_height_bounds_3 * discr_log_bound_height_bound_monomial_system F ≤ |algebraic_height_bounds_3| * discr_log_bound_height_bound_monomial_system F := mul_le_mul_of_nonneg_right (le_abs_self algebraic_height_bounds_3) (by linarith)
  have discr_log_mul_le : |algebraic_height_bounds_3| * discr_log_bound_height_bound_monomial_system F ≤ |algebraic_height_bounds_3| * J := mul_le_mul_of_nonneg_left h_discr_log_le_j term_cdaqpe
  set D := ring_hom_from_pq c (z ∘ Sum.inl) den with hd_def
  have h_obtain_mid : log_house D ≤ N * K * J := by
    have h := (h_det_nonzero.2 F c (K * J) (by linarith) h_alg_map_in_e).2 (z ∘ Sum.inl) fun l => z_in_closed_ball _
    have : (state_type_bounded_approximation_arrays : ℝ) * (K * J) ≤ N * (K * J) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast approx_le_n) (by linarith)
    linarith
  obtain ⟨ζ, zeta_nonneg, hζ, hG, hnorm⟩ := hCB F hd D (log_house D) hP.positive_det_nonzero_entry le_rfl
  have h_dim_bound_4 : log_house (ζ * D) ≤ cG * J := by rw [power_series_homogenized_eval]; linarith
  have h_log_bound_2 : log_house ζ ≤ (d * (N * K) + |box_bound_combined|) * J := by
    have := mul_le_mul_of_nonneg_left h_obtain_mid (Nat.cast_nonneg d)
    linarith
  set y : μ → 𝓞 F := fun i => (mon i).prod fun j m => z (.inl (e j)) ^ m
  have hy : ∀ i, log_house (y i) ≤ hensel_lift_main * k * J := fun i =>
    (valuation_finsupp_prod_bound f_is_additive (mon i) (fun j => z (.inl (e j))) fun j => hz _).trans (by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast h_degree_bound_25 i) (by positivity))
  set total_bound_3 : ℝ := r * J + hensel_lift_main * k * J + |algebraic_height_bounds_3| * discr_log_bound_height_bound_monomial_system F with h_span_bound
  have r_in_j : 0 < r * J := mul_pos hr j_squared_eq_neg_one
  have h_nonneg_15 : 0 ≤ total_bound_3 := by
    have : 0 ≤ (hensel_lift_main : ℝ) * k * J := by positivity
    have : 0 ≤ |algebraic_height_bounds_3| * discr_log_bound_height_bound_monomial_system F := mul_nonneg term_cdaqpe (by linarith)
    linarith
  set w : ℕ := ⌈Real.exp total_bound_3⌉₊
  have h_poly_ineq_2 : 1 ≤ Real.exp total_bound_3 := Real.one_le_exp h_nonneg_15
  have h_exp_le_w : Real.exp total_bound_3 ≤ w := Nat.le_ceil _
  have hw1 : 1 ≤ w := by exact_mod_cast h_poly_ineq_2.trans h_exp_le_w
  have hw0 : 0 < w := hw1
  have h_ne_zero_x : (0 : ℝ) < w := by exact_mod_cast hw0
  have h_log_bound_5 : total_bound_3 ≤ Real.log w := (Real.log_exp total_bound_3).symm.le.trans (Real.log_le_log (Real.exp_pos _) h_exp_le_w)
  have h_log_bound_25 : Real.log w ≤ total_bound_3 + 1 := by
    have h_w_lt_ceil_add_one : (w : ℝ) < Real.exp total_bound_3 + 1 := Nat.ceil_lt_add_one (Real.exp_pos _).le
    have h2 : (w : ℝ) ≤ Real.exp (total_bound_3 + 1) := by
      rw [Real.exp_add]
      have := mul_le_mul_of_nonneg_left (Real.add_one_le_exp 1) (Real.exp_pos total_bound_3).le
      linarith
    exact (Real.log_le_log h_ne_zero_x h2).trans (Real.log_exp _).le
  have h_log_bound_6 : Real.log w ≤ W * J := by
    rw [hW]
    linarith
  have log_eq_real : log_house (w : 𝓞 F) = Real.log w := by
    rw [valuation_nat_cast f_is_additive]
    unfold negation_vector
    rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _), max_eq_right (by exact_mod_cast hw1)]
  obtain ⟨t, v, det_bound_divisibility, homogeneous_poly_eval_bound_galois_valuation_analytic_structure⟩ := hCs F hd y w (r * J) (hensel_lift_main * k * J) r_in_j.le hy (by linarith) hrel
  have remainder_bound : ∀ b i, log_house (t b * y i + (w : 𝓞 F) * v b i) ≤ cm * J := fun b i => by
    rw [preservation]
    linarith [(homogeneous_poly_eval_bound_galois_valuation_analytic_structure b i).1]
  have h_div_le_self_2 : ∀ b, log_house (t b) ≤ 2 * W * J := fun b => by linarith [(homogeneous_poly_eval_bound_galois_valuation_analytic_structure b b).2.1]
  have moller_remainder : ∀ b i, log_house (v b i) ≤ 2 * W * J := fun b i => by linarith [(homogeneous_poly_eval_bound_galois_valuation_analytic_structure b i).2.2]
  set x : variable_index_type_number_field_p_adic_transfer α β μ → 𝓞 F := Sum.elim z (Sum.elim ![ζ, ζ * D, z (.inl u) ^ a * (ζ * D) ^ E, (w : 𝓞 F)]
    (Sum.elim t fun p => if p.2.2 then t p.1 * y p.2.1 + (w : 𝓞 F) * v p.1 p.2.1 else v p.1 p.2.1))
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ g, eval (z ∘ Sum.inl) (specialize c g) = ring_hom_from_pq c (z ∘ Sum.inl) g := fun g =>
    hcoeff_2 γ α _ _ (RingHom.id _) c (z ∘ Sum.inl) g
  have hden : ∀ m, log_house ((specialize c den).coeff m) ≤ N * (ρ * J) := fun m =>
    ((h_det_nonzero.2 F c (ρ * J) h_prod_le_j hP.small).1 m).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast approx_le_n) (by linarith))
  have hnum : ∀ l m, log_house ((specialize c (num l)).coeff m) ≤ N * (ρ * J) := fun l m =>
    (((h_n_inl l).2 F c (ρ * J) h_prod_le_j hP.small).1 m).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast h_ceil_le_n l) (by linarith))
  refine ⟨x, w, fun l => rfl, ?_, rfl, rfl, rfl, hw0, zeta_nonneg, det_bound_divisibility, ?_, ?_, ?_, ?_, ?_, ?_⟩
  ·
    rintro (l | s | ⟨b, i⟩)
    · show eval x (rename (Sum.inl ∘ Sum.inl) (specialize c den) * X (Sum.inl (Sum.inr l)) -
        rename (Sum.inl ∘ Sum.inl) (specialize c (num l))) = 0
      rw [map_sub, map_mul, eval_rename, eval_rename, eval_X]
      show eval (z ∘ Sum.inl) (specialize c den) * z (.inr l) - eval (z ∘ Sum.inl) (specialize c (num l)) = 0
      rw [homogeneous_form_eval_diophantine_approximation_main_2, homogeneous_form_eval_diophantine_approximation_main_2, hP.rel l, sub_self]
    · cases s
      · show eval x (X (Sum.inr (Sum.inl 1)) - X (Sum.inr (Sum.inl 0)) * rename (Sum.inl ∘ Sum.inl)
          (specialize c den)) = 0
        rw [map_sub, map_mul, eval_X, eval_X, eval_rename]
        show ζ * D - ζ * eval (z ∘ Sum.inl) (specialize c den) = 0
        rw [homogeneous_form_eval_diophantine_approximation_main_2, ← hd_def, sub_self]
      · show eval x (X (Sum.inr (Sum.inl 2)) - X (Sum.inl (Sum.inl u)) ^ a * X (Sum.inr (Sum.inl 1)) ^ E) = 0
        rw [map_sub, map_mul, map_pow, map_pow, eval_X, eval_X, eval_X]
        exact sub_self _
    · show eval x (X (Sum.inr (Sum.inr (Sum.inr (b, i, true)))) - (X (Sum.inr (Sum.inr (Sum.inl b))) *
        rename (Sum.inl ∘ Sum.inl ∘ e) (monomial (mon i) 1) + X (Sum.inr (Sum.inl 3)) *
          X (Sum.inr (Sum.inr (Sum.inr (b, i, false)))))) = 0
      rw [map_sub, map_add, map_mul, map_mul, eval_X, eval_X, eval_X, eval_X, eval_rename, eval_monomial, one_mul]
      exact sub_self (t b * y i + (w : 𝓞 F) * v b i)
  ·
    rintro (l | i | b | ⟨b, i, s⟩)
    · exact (hz l).trans (h_nonneg_prod_3 _ (by linarith))
    · fin_cases i
      · exact h_log_bound_2.trans (h_nonneg_prod_3 _ (by linarith))
      · exact h_dim_bound_4.trans (h_nonneg_prod_3 _ (by linarith))
      · show log_house (z (.inl u) ^ a * (ζ * D) ^ E) ≤ C * J
        have h1 := ((f_is_additive F).2 (z (.inl u) ^ a) ((ζ * D) ^ E)).1
        have h2 := (valuation_pow_le_mul_valuation_coefficient_bounds_2 f_is_additive (z (.inl u)) a).trans (mul_le_mul_of_nonneg_left (hz (.inl u)) (Nat.cast_nonneg a))
        have h3 := (valuation_pow_le_mul_valuation_coefficient_bounds_2 f_is_additive (ζ * D) E).trans (mul_le_mul_of_nonneg_left h_dim_bound_4 (Nat.cast_nonneg E))
        have h4 := h_nonneg_prod_3 (a * k + E * cG) (by linarith)
        linarith
      · show log_house (w : 𝓞 F) ≤ C * J
        have := h_nonneg_prod_3 (2 * W) (by linarith)
        linarith
    · show log_house (t b) ≤ C * J
      have := h_nonneg_prod_3 (2 * W) (by linarith)
      linarith [h_div_le_self_2 b]
    · cases s
      · show log_house (v b i) ≤ C * J
        have := h_nonneg_prod_3 (2 * W) (by linarith)
        linarith [moller_remainder b i]
      · exact (remainder_bound b i).trans (h_nonneg_prod_3 _ (by linarith))
  ·
    have := h_nonneg_prod_3 W (by linarith)
    linarith
  ·
    intro b j
    show log_house (t b * y j + (w : 𝓞 F) * v b j) ≤ Real.log w - r * J / 2 + C * discr_log_bound_height_bound_monomial_system F
    have := mul_le_mul_of_nonneg_right (show |algebraic_height_bounds_3| ≤ C by linarith) (show 0 ≤ discr_log_bound_height_bound_monomial_system F by linarith)
    linarith [(homogeneous_poly_eval_bound_galois_valuation_analytic_structure b j).1]
  ·
    show (d : ℝ) * log_house (ζ * D) ≤ negation_vector (Algebra.norm ℤ (ζ * D)) + C * discr_log_bound_height_bound_monomial_system F
    have h1 := mul_le_mul_of_nonneg_left hG (Nat.cast_nonneg d)
    have h2 : ((d : ℝ) + 1) * box_bound_combined * discr_log_bound_height_bound_monomial_system F ≤ ((d : ℝ) + 1) * |box_bound_combined| * discr_log_bound_height_bound_monomial_system F :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_abs_self box_bound_combined) (by positivity)) (by linarith)
    have h3 := mul_le_mul_of_nonneg_right (show ((d : ℝ) + 1) * |box_bound_combined| ≤ C by linarith) (show 0 ≤ discr_log_bound_height_bound_monomial_system F by linarith)
    linarith
  ·
    show log_house (ζ * D * D * (w : 𝓞 F) * (Matrix.of fun b j => t b * y j + (w : 𝓞 F) * v b j).det) ≤ C * J
    have h1 := ((f_is_additive F).2 (ζ * D * D * (w : 𝓞 F)) (Matrix.of fun b j => t b * y j + (w : 𝓞 F) * v b j).det).1
    have h2 := ((f_is_additive F).2 (ζ * D * D) (w : 𝓞 F)).1
    have h3 := ((f_is_additive F).2 (ζ * D) D).1
    have h4 := det_coeff_bound f_is_additive (Matrix.of fun b j => t b * y j + (w : 𝓞 F) * v b j)
      (mul_nonneg main_hypotheses_chain_one j_squared_eq_neg_one.le) fun b j => remainder_bound b j
    have h5 : (Fintype.card μ : ℝ) * (cm * J) + (Fintype.card μ).factorial ≤ continuous_at_det_re_of_matrix * J := by
      have : ((Fintype.card μ).factorial : ℝ) * 1 ≤ (Fintype.card μ).factorial * J :=
        mul_le_mul_of_nonneg_left hJ1 (Nat.cast_nonneg _)
      rw [hc_left]
      linarith
    have reduction_coordinate_height_dichotomy := h_nonneg_prod_3 (cG + N * K + W + continuous_at_det_re_of_matrix) (by linarith)
    linarith
  ·
    intro q
    refine ⟨?_, fun m => ?_⟩
    · have h := rational_expression_total_degree_bound (specialize c den) (fun l => specialize c (num l)) e u a E mon
        ((h_det_nonzero.1 _ c).trans approx_le_n) (fun l => ((h_n_inl l).1 _ c).trans (h_ceil_le_n l)) h_degree_bound_25 q
      have h' : ((constraint_polynomial_system_number_field_p_adic_transfer (specialize c den) (fun l => specialize c (num l)) e u a E mon q).totalDegree : ℝ) ≤
          ((N + a + E + hensel_lift_main + 2 : ℕ) : ℝ) := by exact_mod_cast h
      linarith
    · have h := rational_expression_coeff_bound f_is_additive (specialize c den) (fun l => specialize c (num l)) e u a E mon
        (by positivity) hden hnum q m
      have h2 := mul_le_mul_of_nonneg_right (show (N : ℝ) + 2 ≤ C by linarith) (show 0 ≤ ρ * J by linarith)
      linarith

end bounded_height_framework.diophantine_approximation_bounds.approximation_teichmuller.birational_geometry_bundle_main_implication_chain_2
