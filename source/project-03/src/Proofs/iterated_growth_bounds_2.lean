module
public import Proofs.empty_module_21
public import Proofs.height_correction_terms

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.matrix_filtration_data
open NumberField Height MvPolynomial Module bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.height_bound_framework_2
open valuation_height_bounds_3.matrix_filtration_data.height_correction_terms

namespace iterated_growth_nonvanishing

theorem poly_degree_monotone_algebraic_independence_bounding {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : main_estimates_and_descent g P) (hg : g ≤ g') :
    main_estimates_and_descent g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

theorem variable_has_bounded_coeff {σ : Type} {g : ℕ} (hg : 1 ≤ g) (i : σ) : main_estimates_and_descent g (X i : MvPolynomial σ ℤ) := by
  classical
  refine ⟨by rw [totalDegree_X]; exact hg, ?_⟩
  rw [support_X, Finset.sum_singleton, coeff_X]
  simpa using Nat.one_le_two_pow

theorem nonvanishing_from_negation {σ K : Type} [CommRing K] {e : ℕ} (he : 1 ≤ e) {t : σ → K}
    (h : ¬ has_small_degree_annihilator e t) (i : σ) : t i ≠ 0 := fun h0 =>
  h ⟨X i, X_ne_zero i, variable_has_bounded_coeff he i, by simp [h0]⟩

theorem bounded_algebraic_dependence_degree_monotone {σ K : Type} [CommRing K] {e e' : ℕ} {t : σ → K} (h : has_small_degree_annihilator e t) (he : e ≤ e') :
    has_small_degree_annihilator e' t :=
  h.elim fun H hH => ⟨H, hH.1, poly_degree_monotone_algebraic_independence_bounding hH.2.1 he, hH.2.2⟩

theorem bounded_set_degree_monotone {σ ν K : Type} [Field K] {N N' : ℕ} {T : Set ((σ ⊕ ν → K) × (σ → σ ⊕ ν → K))} (h : hom_dense_approximation N T)
    (hN : N' ≤ N) : hom_dense_approximation N' T :=
  fun H hH total_coeff_degree => h H hH (total_coeff_degree.trans hN)

theorem zero_map_satisfies_property {Z K : Type} [Fintype Z] [Field K] (z : Z → K) :
    jacobian_nondegeneracy_algebraic_independence_bounding (Finset.univ : Finset Z) (0 : Z → MvPolynomial Z ℤ) z :=
  ⟨fun i hi => absurd (Finset.mem_univ i) hi, fun _ boolean_component_weight _ => funext fun l => boolean_component_weight l (Finset.mem_univ l)⟩

def iterated_growth_sequence (G : ℕ → ℕ) (g : ℕ) : ℕ → ℕ
  | 0 => g + 3 * (g + 1) * g
  | k + 1 => 2 ^ G (iterated_growth_sequence G g k) * G (iterated_growth_sequence G g k)

theorem iterated_growth_monotone_iterated_growth_nonvanishing {G : ℕ → ℕ} (hG : ∀ b, b < G b) (g : ℕ) : Monotone (iterated_growth_sequence G g) := by
  refine monotone_nat_of_le_succ fun k => ?_
  show iterated_growth_sequence G g k ≤ 2 ^ G (iterated_growth_sequence G g k) * G (iterated_growth_sequence G g k)
  exact (hG _).le.trans (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _))

section Bounds
variable {G G' : ℕ → ℕ}

theorem iterate_ninety_nine_bound_2 (f_is_additive : growth_hierarchy_axioms_algebraic_independence_bounding) (left_kernel_of_one_minus_eps : level_relation 1 G G') (g d : ℕ) :
    G^[99] (iterated_growth_sequence G g g + d) ≤ G' (g + d) := by
  obtain ⟨-, -, -, hmono, combined_real_ineq, h_sub_ne_zero, hrec, -⟩ := f_is_additive G left_kernel_of_one_minus_eps.1
  have bound_monotone_exponent : ∀ {b x i j : ℕ}, x ≤ G^[i] b → i ≤ j → x ≤ G^[j] b := fun hx hij =>
    hx.trans (hmono _ _ _ _ hij le_rfl)
  have homogeneous_component_id : ∀ {b x : ℕ} (j : ℕ), x ≤ b → x ≤ G^[j] b := fun j hx =>
    hx.trans (hmono 0 j _ _ (Nat.zero_le j) le_rfl)
  refine (hrec (g + d) g (fun k => iterated_growth_sequence G g k + d) (homogeneous_component_id 97 (Nat.le_add_right g d)) ?_ ?_).trans (left_kernel_of_one_minus_eps.2 _)
  · show g + 3 * (g + 1) * g + d ≤ G^[99] (g + d)
    have hg : g ≤ G^[3] (g + d) := homogeneous_component_id 3 (Nat.le_add_right g d)
    have hd : d ≤ G^[3] (g + d) := homogeneous_component_id 3 (Nat.le_add_left d g)
    have h1 : 1 ≤ G^[3] (g + d) := le_trans (by norm_num) (h_sub_ne_zero (g + d))
    have h3 : 3 ≤ G^[3] (g + d) := le_trans (by norm_num) (h_sub_ne_zero (g + d))
    have hg1 : g + 1 ≤ G^[4] (g + d) := (combined_real_ineq 3 _ _ _ hg h1).1
    have hm : 3 * (g + 1) ≤ G^[5] (g + d) := (combined_real_ineq 4 _ _ _ (bound_monotone_exponent h3 (by norm_num)) hg1).2.1
    have hm' : 3 * (g + 1) * g ≤ G^[6] (g + d) := (combined_real_ineq 5 _ _ _ hm (bound_monotone_exponent hg (by norm_num))).2.1
    have hs : g + 3 * (g + 1) * g ≤ G^[7] (g + d) := (combined_real_ineq 6 _ _ _ (bound_monotone_exponent hg (by norm_num)) hm').1
    exact bound_monotone_exponent (combined_real_ineq 7 _ _ _ hs (bound_monotone_exponent hd (by norm_num))).1 (by norm_num)
  · intro j _
    show 2 ^ G (iterated_growth_sequence G g j) * G (iterated_growth_sequence G g j) + d ≤ G^[99] (iterated_growth_sequence G g j + d)
    have hs : iterated_growth_sequence G g j ≤ G^[0] (iterated_growth_sequence G g j + d) := Nat.le_add_right _ d
    have wronskian_valuation_bounds_2 := (combined_real_ineq 0 _ _ _ hs hs).2.2.2.2.2
    have term_juztjx := (combined_real_ineq 1 _ _ _ wronskian_valuation_bounds_2 wronskian_valuation_bounds_2).2.2.2.1
    have hp := (combined_real_ineq 2 _ _ _ term_juztjx (bound_monotone_exponent wronskian_valuation_bounds_2 (by norm_num))).2.1
    have hd : d ≤ G^[3] (iterated_growth_sequence G g j + d) := homogeneous_component_id 3 (Nat.le_add_left d _)
    exact bound_monotone_exponent (combined_real_ineq 3 _ _ _ hp hd).1 (by norm_num)

theorem single_apply_growth_bound (f_is_additive : growth_hierarchy_axioms_algebraic_independence_bounding) (left_kernel_of_one_minus_eps : level_relation 1 G G') {g k : ℕ} (hk : k ≤ g) (d : ℕ) :
    G (iterated_growth_sequence G g k + d) ≤ G' (g + d) := by
  obtain ⟨hlt, -, -, hmono, combined_real_ineq, -⟩ := f_is_additive G left_kernel_of_one_minus_eps.1
  have hs : iterated_growth_sequence G g k + d ≤ G^[0] (iterated_growth_sequence G g g + d) := Nat.add_le_add_right (iterated_growth_monotone_iterated_growth_nonvanishing hlt g hk) d
  exact ((combined_real_ineq 0 _ _ _ hs hs).2.2.2.2.2.trans (hmono 1 99 _ _ (by norm_num) le_rfl)).trans
    (iterate_ninety_nine_bound_2 f_is_additive left_kernel_of_one_minus_eps g d)

theorem product_power_growth_bound (f_is_additive : growth_hierarchy_axioms_algebraic_independence_bounding) (left_kernel_of_one_minus_eps : level_relation 1 G G') {g k m : ℕ} (hk : k ≤ g)
    (hm : m ≤ iterated_growth_sequence G g k) :
    G (iterated_growth_sequence G g k) * (2 ^ (G (iterated_growth_sequence G g k) + 1) + 1) ^ (G (iterated_growth_sequence G g k) + 1) ^ m ≤ G' g := by
  obtain ⟨hlt, -, -, hmono, combined_real_ineq, h_sub_ne_zero, -⟩ := f_is_additive G left_kernel_of_one_minus_eps.1
  have bound_monotone_exponent : ∀ {b x i j : ℕ}, x ≤ G^[i] b → i ≤ j → x ≤ G^[j] b := fun hx hij =>
    hx.trans (hmono _ _ _ _ hij le_rfl)
  have hy : iterated_growth_sequence G g k ≤ iterated_growth_sequence G g g := iterated_growth_monotone_iterated_growth_nonvanishing hlt g hk
  have he : G (iterated_growth_sequence G g k) ≤ G^[1] (iterated_growth_sequence G g g) := left_kernel_of_one_minus_eps.1.1 hy
  have h1 : 1 ≤ G^[3] (iterated_growth_sequence G g g) := le_trans (by norm_num) (h_sub_ne_zero _)
  have he1 := (combined_real_ineq 3 _ _ _ (bound_monotone_exponent he (by norm_num)) h1).1
  have h2 := (combined_real_ineq 4 _ _ _ he1 he1).2.2.2.1
  have h21 := (combined_real_ineq 5 _ _ _ h2 (bound_monotone_exponent h1 (by norm_num))).1
  have hm' : m ≤ G^[6] (iterated_growth_sequence G g g) := (hm.trans hy).trans (hmono 0 6 _ _ (by norm_num) le_rfl)
  have house_pow_le_pow_house := (combined_real_ineq 6 _ _ _ (bound_monotone_exponent he1 (by norm_num)) hm').2.2.1
  have hpow2 := (combined_real_ineq 7 _ _ _ (bound_monotone_exponent h21 (by norm_num)) house_pow_le_pow_house).2.2.1
  have cubic_diophantine_bound_for_helper_fn := (combined_real_ineq 8 _ _ _ (bound_monotone_exponent he (by norm_num)) hpow2).2.1
  exact (cubic_diophantine_bound_for_helper_fn.trans (hmono 9 99 _ _ (by norm_num) le_rfl)).trans (iterate_ninety_nine_bound_2 f_is_additive left_kernel_of_one_minus_eps g 0)

end Bounds

theorem existence_polynomial_nonvanishing {G : ℕ → ℕ} (hnext : pderiv_bound_preservation) (hG : ∀ b, b < G b) {g : ℕ} {Z K : Type} [Fintype Z]
    [DecidableEq Z] [Field K] [CharZero K] (z : Z → K) (morphism_evaluation_at_points : Fintype.card Z ≤ g) :
    ∃ k ≤ g, ∃ (U : Finset Z) (H : Z → MvPolynomial Z ℤ), (∀ j, main_estimates_and_descent (iterated_growth_sequence G g k) (H j)) ∧ jacobian_nondegeneracy_algebraic_independence_bounding U H z ∧
      ¬ has_small_degree_annihilator (G (iterated_growth_sequence G g k)) fun j : U => z j := by
  have key : ∀ m k (U : Finset Z) (H : Z → MvPolynomial Z ℤ), U.card ≤ m → k + U.card ≤ g →
      (∀ j, main_estimates_and_descent (iterated_growth_sequence G g k) (H j)) → jacobian_nondegeneracy_algebraic_independence_bounding U H z →
      ∃ k ≤ g, ∃ (U : Finset Z) (H : Z → MvPolynomial Z ℤ), (∀ j, main_estimates_and_descent (iterated_growth_sequence G g k) (H j)) ∧
        jacobian_nondegeneracy_algebraic_independence_bounding U H z ∧ ¬ has_small_degree_annihilator (G (iterated_growth_sequence G g k)) fun j : U => z j := by
    intro m
    induction m with
    | zero =>
      intro k U H hU hk hH hE
      refine ⟨k, by omega, U, H, hH, hE, fun hx => ?_⟩
      obtain ⟨j, hj, -⟩ := hnext _ Z K U H z (fun j => poly_degree_monotone_algebraic_independence_bounding (hH j) (hG _).le) hE hx
      have := Finset.card_pos.2 ⟨j, hj⟩
      omega
    | succ m ih =>
      intro k U H hU hk hH hE
      by_cases hx : has_small_degree_annihilator (G (iterated_growth_sequence G g k)) fun j : U => z j
      · obtain ⟨j, hj, H', h_apply_10, h_k_exists_2⟩ := hnext _ Z K U H z (fun j => poly_degree_monotone_algebraic_independence_bounding (hH j) (hG _).le) hE hx
        have hcard := Finset.card_erase_of_mem hj
        have := Finset.card_pos.2 ⟨j, hj⟩
        exact ih (k + 1) (U.erase j) H' (by omega) (by omega) h_apply_10 h_k_exists_2
      · exact ⟨k, by omega, U, H, hH, hE, hx⟩
  exact key _ 0 Finset.univ 0 le_rfl (by simpa using morphism_evaluation_at_points) (fun _ => ⟨by simp, by simp⟩) (zero_map_satisfies_property z)

theorem main_height_bound_existence_iterated_growth_nonvanishing (f_is_additive : growth_hierarchy_axioms_algebraic_independence_bounding) (hnext : pderiv_bound_preservation) (hgen : multiple_solution_extension) (house_pow_le_pow_house : product_formula_combination)
    {G G' : ℕ → ℕ} (left_kernel_of_one_minus_eps : level_relation 1 G G') (g : ℕ) {Z σ ν : Type} [Fintype Z] [Fintype σ] [DecidableEq σ] [Fintype ν]
    [DecidableEq ν] (ρ : ν → MvPolynomial (Z ⊕ σ ⊕ ν) ℤ) (hcard : Fintype.card (Z ⊕ σ ⊕ ν) ≤ g)
    (hρ : ∀ i, main_estimates_and_descent g (ρ i)) {F : Type} [Field F] [NumberField F] (K : ℕ → ℝ) (err : ℝ)
    (hK : ∀ k ≤ g, K (iterated_growth_sequence G g k) ≤ 3 * (g + 1) * err)
    (hF : ∀ (n : ℕ) (σ' ν' : Type) [Fintype σ'] [DecidableEq σ'] [Fintype ν'] [DecidableEq ν']
      (ρ' : ν' → MvPolynomial (σ' ⊕ ν') ℤ), g ≤ n → Fintype.card (σ' ⊕ ν') ≤ n → (∀ i, main_estimates_and_descent n (ρ' i)) →
      ∀ (x : σ' ⊕ ν' → F) (v : σ' → σ' ⊕ ν' → F), trivial_square_zero_spec ρ' x v → has_small_degree_annihilator (G n) (x ∘ .inl) ∨
        ∀ (a : InfinitePlace F → σ' → σ' ⊕ ν') (b : FinitePlace F → σ' → σ' ⊕ ν'),
          (∀ w, cauchy_determinant x v (a w) ≠ 0) → (∀ w, cauchy_determinant x v (b w) ≠ 0) →
          height_sum_diophantine_approximation_framework_2_2 (cauchy_determinant x v) (fun I s => x (I s)) a b ≤ (1 / (n + 1) : ℝ) * ∑ l, logHeight₁ (x l) + K n)
    (z : Z → F) (T : Set ((σ ⊕ ν → F) × (σ → σ ⊕ ν → F))) (hT : ∀ p ∈ T, pair_relation_alg_closed ρ z p.1 p.2)
    (hD : hom_dense_approximation (G' g) T) :
    ∃ p ∈ T, height_bound_condition_implicit_height_bound_framework z p.1 p.2 ((1 / (g + 1) : ℝ) * (∑ j, logHeight₁ (z j) + ∑ l, logHeight₁ (p.1 l)) + err) := by
  classical
  have hlt := (f_is_additive G left_kernel_of_one_minus_eps.1).1
  have hc := hcard
  simp only [Fintype.card_sum] at hc
  have morphism_evaluation_at_points : Fintype.card Z ≤ g := by omega
  obtain ⟨k, hk, U, H, hH, hE, h_weighted_result⟩ := existence_polynomial_nonvanishing (G := G) hnext hlt z morphism_evaluation_at_points
  have quadratic_form_real_part_nonnegativity : g + 3 * (g + 1) * g ≤ iterated_growth_sequence G g k := iterated_growth_monotone_iterated_growth_nonvanishing hlt g (Nat.zero_le k)
  have hgn : g ≤ iterated_growth_sequence G g k := le_trans (Nat.le_add_right _ _) quadratic_form_real_part_nonnegativity
  have h_mem_u : ∀ j ∈ U, z j ≠ 0 := fun j hj =>
    nonvanishing_from_negation (lt_of_le_of_lt (Nat.zero_le _) (hlt _)) h_weighted_result ⟨j, hj⟩
  have card_u_le_card_z : Fintype.card U ≤ Fintype.card Z := by simpa using Finset.card_le_univ U
  have hUc : Fintype.card U + Fintype.card {j // j ∉ U} = Fintype.card Z := by
    rw [← Fintype.card_sum]
    exact Fintype.card_congr (Equiv.sumCompl _)
  have hσ : 3 * (g + 1) * Fintype.card σ ≤ 3 * (g + 1) * g := Nat.mul_le_mul_left _ (by omega)
  have card_bound_5 : 3 * (g + 1) * (Fintype.card σ + Fintype.card ν) ≤ 3 * (g + 1) * g := Nat.mul_le_mul_left _ (by omega)
  obtain ⟨p, hpT, gen_growth_bound⟩ := hgen (G (iterated_growth_sequence G g k)) (3 * (g + 1)) U σ ν F (fun j : U => z j) T h_weighted_result
    (bounded_set_degree_monotone hD (product_power_growth_bound f_is_additive left_kernel_of_one_minus_eps hk (by omega)))
  obtain ⟨R, V, hR, h_w_exists_2, h_extra_43⟩ := house_pow_le_pow_house (iterated_growth_sequence G g k) (3 * (g + 1)) Z σ ν F ρ U H z (fun i => (p i).1)
    (fun i => (p i).2) (fun i => poly_degree_monotone_algebraic_independence_bounding (hρ i) hgn) hH hE (fun i => hT _ (hpT i))
  have card_bound_7 : Fintype.card ((U ⊕ Fin (3 * (g + 1)) × σ) ⊕ {j // j ∉ U} ⊕ Fin (3 * (g + 1)) × ν) ≤
      iterated_growth_sequence G g k := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    rw [Nat.mul_add] at card_bound_5
    omega
  rcases hF (iterated_growth_sequence G g k) _ _ R hgn card_bound_7 hR _ V h_w_exists_2 with hex | hbound
  · exact absurd hex gen_growth_bound
  refine (existence_of_good_index_height_correction_terms (by omega : 0 < 3 * (g + 1)) z (fun i => (p i).1) (fun i => (p i).2)
    (fun i => (1 / (g + 1) : ℝ) * (∑ j, logHeight₁ (z j) + ∑ l, logHeight₁ ((p i).1 l)) + err) ?_).elim
    fun i hi => ⟨p i, hpT i, hi⟩
  intro a b ha hb
  have h1 := height_sum_bound_with_correction h_mem_u ?hX₁ ?hX₂ h_extra_43 a b ha hb
  case hX₁ => exact fun _ _ => rfl
  case hX₂ => exact fun I q => by rcases h : I q.1 q.2 with s | m <;> simp [h]
  have h2 := hbound _ _ (fun w => nonvanishing_under_map h_mem_u h_extra_43 fun i => ha i w)
    (fun w => nonvanishing_under_map h_mem_u h_extra_43 fun i => hb i w)
  have h3 : ∑ l, logHeight₁ (Sum.elim (Sum.elim (fun j : U => z j) fun q : Fin (3 * (g + 1)) × σ =>
      (p q.1).1 (.inl q.2)) (Sum.elim (fun j : {j // j ∉ U} => z j) fun q : Fin (3 * (g + 1)) × ν =>
        (p q.1).1 (.inr q.2)) l) = ∑ j, logHeight₁ (z j) + ∑ i, ∑ l, logHeight₁ ((p i).1 l) := by
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Fintype.sum_prod_type, Finset.sum_add_distrib]
    have hsplit : ∑ j : U, logHeight₁ (z j) + ∑ j : {j // j ∉ U}, logHeight₁ (z j) = ∑ j, logHeight₁ (z j) := by
      convert Fintype.sum_subtype_add_sum_subtype (fun j => j ∈ U) fun j => logHeight₁ (z j)
    linarith
  rw [h3] at h2
  have hK' := hK k hk
  have hA : 0 ≤ ∑ j, logHeight₁ (z j) := Finset.sum_nonneg fun j _ => zero_le_logHeight₁ _
  have hB : 0 ≤ ∑ i, ∑ l, logHeight₁ ((p i).1 l) :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun l _ => zero_le_logHeight₁ _
  have hg0 : (0 : ℝ) < g + 1 := by positivity
  have hng : (g : ℝ) + 1 ≤ iterated_growth_sequence G g k + 1 := by exact_mod_cast Nat.add_le_add_right hgn 1
  have integral_valued_implies_bounded_denominator : 1 / ((iterated_growth_sequence G g k : ℝ) + 1) ≤ 1 / ((g : ℝ) + 1) := one_div_le_one_div_of_le hg0 hng
  have norm_inv_two_rat_le_one : 1 / ((iterated_growth_sequence G g k : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg (iterated_growth_sequence G g k) : (0 : ℝ) ≤ _)]
  have h4 : 1 / ((iterated_growth_sequence G g k : ℝ) + 1) * (∑ j, logHeight₁ (z j) + ∑ i, ∑ l, logHeight₁ ((p i).1 l)) ≤
      ∑ j, logHeight₁ (z j) + 1 / ((g : ℝ) + 1) * ∑ i, ∑ l, logHeight₁ ((p i).1 l) := by
    rw [mul_add]
    nlinarith [mul_le_mul_of_nonneg_right integral_valued_implies_bounded_denominator hB, mul_le_mul_of_nonneg_right norm_inv_two_rat_le_one hA]
  have hsum : ∑ i : Fin (3 * (g + 1)), (1 / ((g : ℝ) + 1) * (∑ j, logHeight₁ (z j) + ∑ l, logHeight₁ ((p i).1 l)) +
      err) = 3 * ∑ j, logHeight₁ (z j) + 1 / ((g : ℝ) + 1) * ∑ i, ∑ l, logHeight₁ ((p i).1 l) +
        3 * (g + 1) * err := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul]
    push_cast
    field_simp
  rw [hsum]
  linarith

end iterated_growth_nonvanishing

open iterated_growth_nonvanishing in
theorem module_main_result_implicit_height_bound_framework : iterated_growth_nonvanishing := by
  intro f_is_additive hnext hgen house_pow_le_pow_house G G' left_kernel_of_one_minus_eps
  have hL : ∀ (F : Type) [Field F] [NumberField F], 0 ≤ Real.log |(discr F : ℝ)| := fun F _ _ =>
    Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))
  refine ⟨fun hF g Z σ ν _ _ _ _ _ ρ hcard hρ F _ _ _ z T hT hD => ?_,
    fun hF g Z σ ν _ _ _ _ _ ρ hcard hρ F _ _ hd z T hT hD => ?_⟩
  · refine main_height_bound_existence_iterated_growth_nonvanishing f_is_additive hnext hgen house_pow_le_pow_house left_kernel_of_one_minus_eps g ρ hcard hρ
      (fun n => (G (n + finrank ℚ F) : ℝ) * (1 + Real.log |(discr F : ℝ)|)) _ (fun k hk => ?_)
      (fun n σ' ν' _ _ _ _ ρ' _ hc hb x v ht => hF n σ' ν' ρ' hc hb F x v ht) z T hT hD
    have h1 : (G (iterated_growth_sequence G g k + finrank ℚ F) : ℝ) ≤ G' (g + finrank ℚ F) := by
      exact_mod_cast single_apply_growth_bound f_is_additive left_kernel_of_one_minus_eps hk (finrank ℚ F)
    have hl := hL F
    have h0 : (0 : ℝ) ≤ G' (g + finrank ℚ F) := Nat.cast_nonneg _
    show (G (iterated_growth_sequence G g k + finrank ℚ F) : ℝ) * (1 + Real.log |(discr F : ℝ)|) ≤
      3 * (g + 1) * ((G' (g + finrank ℚ F) : ℝ) * (1 + Real.log |(discr F : ℝ)|))
    have h2 := mul_le_mul_of_nonneg_right h1 (by linarith : (0 : ℝ) ≤ 1 + Real.log |(discr F : ℝ)|)
    have h3 : (0 : ℝ) ≤ (G' (g + finrank ℚ F) : ℝ) * (1 + Real.log |(discr F : ℝ)|) := by positivity
    have hg : (1 : ℝ) ≤ 3 * (g + 1) := by linarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)]
    nlinarith
  · refine main_height_bound_existence_iterated_growth_nonvanishing f_is_additive hnext hgen house_pow_le_pow_house left_kernel_of_one_minus_eps g ρ hcard hρ (fun n => Real.log |(discr F : ℝ)| + G n) _
      (fun k hk => ?_) (fun n σ' ν' _ _ _ _ ρ' hgn hc hb x v ht =>
        (hF n σ' ν' ρ' hc hb F (hd.trans hgn) x v ht).imp_right fun h a b ha hb =>
          (h a b ha hb).trans_eq (by ring)) z T hT hD
    have h1 : (G (iterated_growth_sequence G g k) : ℝ) ≤ G' g := by
      exact_mod_cast single_apply_growth_bound f_is_additive left_kernel_of_one_minus_eps hk 0
    have hl := hL F
    have hg : (0 : ℝ) < g + 1 := by positivity
    show Real.log |(discr F : ℝ)| + G (iterated_growth_sequence G g k) ≤
      3 * (g + 1) * (Real.log |(discr F : ℝ)| / (g + 1) + G' g)
    have h3 : 3 * ((g : ℝ) + 1) * (Real.log |(discr F : ℝ)| / (g + 1)) = 3 * Real.log |(discr F : ℝ)| := by
      field_simp
    have h4 : (G' g : ℝ) ≤ 3 * (g + 1) * G' g := by
      nlinarith [(Nat.cast_nonneg (G' g) : (0 : ℝ) ≤ _), (Nat.cast_nonneg g : (0 : ℝ) ≤ g)]
    rw [mul_add, h3]
    linarith

end valuation_height_bounds_3.matrix_filtration_data
