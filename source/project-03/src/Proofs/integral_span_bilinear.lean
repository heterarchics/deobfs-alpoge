module
public import Proofs.frac_ring_equiv_gen
public import Proofs.integral_closure_nullstellensatz

@[expose] public section

noncomputable section
namespace bounded_height_framework.bounded_integral_presentation.Order
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding

variable (E : alg_indep_data_algebraic_independence_bounding)

theorem mem_span_iff_finite_linear_comb {m : ℕ} (f : Fin m → E.K) {x : E.K} :
    x ∈ Submodule.span (adjoin_range_bounded_integral_presentation E.y) (Set.range f) ↔
      ∃ a : Fin m → E.K, (∀ k, a k ∈ adjoin_range_bounded_integral_presentation E.y) ∧ x = ∑ k, a k * f k := by
  rw [Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨fun k => c k, fun k => (c k).2, by rw [← hc]; simp [Subalgebra.smul_def]⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨fun k => ⟨a k, ha k⟩, by simp [Subalgebra.smul_def]⟩

theorem integral_element_power_divisibility_iff (hTR : trace_divisibility_criterion_bounded_integral_presentation_3) {θ : E.K} (hθ : IsIntegral (gen E.y) θ) {g : ℕ}
    {z : Fin g → E.K} {O : Subring E.K} (hO : (O : Set E.K) = Submodule.span (adjoin_range_bounded_integral_presentation E.y) (Set.range z))
    (z_not_in_lattice : ∀ l, z l ∈ IntermediateField.adjoin (gen E.y) ({θ} : Set E.K)) {D : MvPolynomial E.τ ℤ} (hD0 : D ≠ 0)
    (hint : ∀ x ∈ IntermediateField.adjoin (gen E.y) ({θ} : Set E.K), IsIntegral (adjoin_range_bounded_integral_presentation E.y) x →
      aeval E.y D * x ∈ O) (a : Fin g → E.K) (ha : ∀ k, a k ∈ adjoin_range_bounded_integral_presentation E.y) :
    (∃ n : ℕ, ∃ u ∈ O, (∑ k, a k * z k) ^ n = aeval E.y D * u) ↔
      ∀ l i, ∃ c ∈ adjoin_range_bounded_integral_presentation E.y,
        (∑ k, a k * trace_map_x E θ (z k * z l)) * aeval E.y (pderiv i D) = aeval E.y D * c := by
  have hx : ∑ k, a k * z k ∈ O := (span_membership_characterization_order_integral_closure hO).mpr ⟨a, ha, rfl⟩
  have h_xj_in_o : ∀ l, z l ∈ O := fun l => by
    rw [← SetLike.mem_coe, hO]; exact Submodule.subset_span ⟨l, rfl⟩
  have hxL : ∑ k, a k * z k ∈ IntermediateField.adjoin (gen E.y) ({θ} : Set E.K) :=
    sum_mem fun k _ => mul_mem (IntermediateField.algebraMap_mem _
      (⟨a k, ring_element_in_generated_set (ha k)⟩ : gen E.y)) (z_not_in_lattice k)
  have pred_trace : ∀ l, trace_map_x E θ ((∑ k, a k * z k) * z l) = ∑ k, a k * trace_map_x E θ (z k * z l) := fun l => by
    rw [Finset.sum_mul]
    simp_rw [mul_assoc]
    exact linear_order_integral_closure E θ a _ (fun k => ring_element_in_generated_set (ha k)) fun k => mul_mem (z_not_in_lattice k) (z_not_in_lattice l)
  rw [noetherian_denominator_criterion E hTR hθ hO z_not_in_lattice hD0 hint hx]
  constructor
  · intro h l i
    obtain ⟨c, hc, he⟩ := h (z l) (h_xj_in_o l) i
    exact ⟨c, hc, by rw [← pred_trace]; exact he⟩
  · intro h w hw i
    obtain ⟨b, hb, rfl⟩ := (span_membership_characterization_order_integral_closure hO).mp hw
    choose c hc he using fun l => h l i
    refine ⟨∑ l, b l * c l, sum_mem fun l _ => mul_mem (hb l) (hc l), ?_⟩
    have hsum : trace_map_x E θ ((∑ k, a k * z k) * ∑ l, b l * z l) =
        ∑ l, b l * trace_map_x E θ ((∑ k, a k * z k) * z l) := by
      rw [Finset.mul_sum]
      simp_rw [mul_left_comm _ (b _)]
      exact linear_order_integral_closure E θ b _ (fun l => ring_element_in_generated_set (hb l)) fun l => mul_mem hxL (z_not_in_lattice l)
    rw [hsum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [pred_trace, mul_assoc, he l]
    ring


section Span
variable {G : ℕ → ℕ}

open Classical in
def matrix_like_bilinear_form {g : ℕ} (t : Fin g → Fin g → E.K) (generator_difference : E.τ → E.K) (d : E.K) :
    (Fin g ⊕ (Fin g × E.τ)) × (Fin g × E.τ) → E.K :=
  fun q => Sum.elim (fun k => t k q.2.1 * generator_difference q.2.2) (fun p => if p = q.2 then -d else 0) q.1

theorem sum_elim_bilinear_identity {g : ℕ} (t : Fin g → Fin g → E.K) (generator_difference : E.τ → E.K) (d : E.K)
    (a : Fin g ⊕ (Fin g × E.τ) → E.K) (l : Fin g) (i : E.τ) :
    ∑ q, a q * matrix_like_bilinear_form E t generator_difference d (q, (l, i)) = (∑ k, a (Sum.inl k) * t k l) * generator_difference i - d * a (Sum.inr (l, i)) := by
  classical
  simp only [matrix_like_bilinear_form, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_mul, mul_assoc]
  ring

theorem double_sum_exchange_order_integral_closure {m g : ℕ} (e : Fin m → E.K) (β : Fin m → Fin g → E.K) (t : Fin g → E.K) :
    ∑ k, (∑ r, e r * β r k) * t k = ∑ r, e r * ∑ k, β r k * t k := by
  simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

theorem integral_span_characterization (hTR : trace_divisibility_criterion_bounded_integral_presentation_3) (hG : good_function_structure_probabilistic_independence_bounds G) (hS : approximation_condition_weighted_triple_approximation G) (hK : module_generation G) {g : ℕ}
    {z : Fin g → E.K} {D : MvPolynomial E.τ ℤ} {O : Subring E.K} (hz : E.good_tuple_structure_truncated_gauge_approximation g z) (hD : main_estimates_and_descent g D)
    (hD0 : D ≠ 0) (hO : (O : Set E.K) = Submodule.span (adjoin_range_bounded_integral_presentation E.y) (Set.range z))
    (hint : ∀ x ∈ gen (Sum.elim E.y z), IsIntegral (adjoin_range_bounded_integral_presentation E.y) x → aeval E.y D * x ∈ O) :
    ∃ j : Fin (G (G^[8] g)) → E.K, (∀ r, bounded_dependence_with_constant (G^[13] g) E.y (j r)) ∧
      ∀ x, (x ∈ O ∧ ∃ n : ℕ, ∃ u ∈ O, x ^ n = aeval E.y D * u) ↔
        x ∈ Submodule.span (adjoin_range_bounded_integral_presentation E.y) (Set.range j) := by
  classical
  have h_extra_28 := hS.1.1
  have hR := hS.1.2.1
  have h_denom_clearing := hS.1.2.2.2.2.2.2.2.2.2.2.2
  have hg : 0 < g := by
    rcases Nat.eq_zero_or_pos g with rfl | h
    · obtain ⟨a, -, h1⟩ := (span_membership_characterization_order_integral_closure hO).mp O.one_mem
      simp at h1
    · exact h
  have norm_nonneg_z := hz.2.2 ⟨0, hg⟩
  have h_y_property_3 : ∀ i, bounded_dependence_with_constant (G g) E.y (E.y i) := (h_extra_28 E g _ _ norm_nonneg_z norm_nonneg_z).2.2.2.2.1
  have hle : ∀ i j, i ≤ j → G^[i] g ≤ G^[j] g := fun i j hij => hG.lift_iterate_monotone hij le_rfl
  have hτ : Fintype.card E.τ ≤ g := hz.1
  have hy : ∀ n, 1 ≤ n → ∀ i, bounded_dependence_with_constant (G^[n] g) E.y (E.y i) := fun n hn i =>
    approx_bound_monotone_degree (h_y_property_3 i) (hle 1 n hn)
  have hzs : ∀ n l, bounded_dependence_with_constant (G^[n] g) E.y (z l) := fun n l => approx_bound_monotone_degree (hz.2.2 l) (hle 0 n (Nat.zero_le n))
  obtain ⟨θ, h_mu_property_2, hθs, h_theta_prop_2, h_theta_prop_4, h_theta_last⟩ := h_denom_clearing E (G g) E.τ (Fin g) E.y z
    ⟨hτ.trans (hle 0 1 (by norm_num)), hτ.trans (hle 0 1 (by norm_num)), h_y_property_3⟩
    ⟨hτ.trans (hle 0 1 (by norm_num)), (Fintype.card_fin g).le.trans (hle 0 1 (by norm_num)), hzs 1⟩
    fun l => alg_indep_dependent_elem_is_algebraic E (hz.2.2 l)
  have hθ : IsIntegral (gen E.y) θ := h_theta_prop_2.isIntegral
  have h_adjoin_subset : ∀ x ∈ IntermediateField.adjoin (gen E.y) ({θ} : Set E.K), x ∈ gen (Sum.elim E.y z) := by
    intro x hx
    have hx' : x ∈ (IntermediateField.adjoin (gen E.y) ({θ} : Set E.K)).restrictScalars ℚ := hx
    rw [IntermediateField.adjoin_adjoin_left] at hx'
    refine (IntermediateField.adjoin_le_iff.mpr ?_) hx'
    rintro _ (⟨i, rfl⟩ | h)
    · exact IntermediateField.subset_adjoin ℚ _ ⟨Sum.inl i, rfl⟩
    · rw [Set.mem_singleton_iff.mp h]
      exact IntermediateField.adjoin.mono ℚ _ _ (by rintro _ ⟨l, rfl⟩; exact ⟨Sum.inr l, rfl⟩) h_mu_property_2
  have h_is_integral_17 : ∀ x ∈ IntermediateField.adjoin (gen E.y) ({θ} : Set E.K), IsIntegral (adjoin_range_bounded_integral_presentation E.y) x →
      aeval E.y D * x ∈ O := fun x hx hxi => hint x (h_adjoin_subset x hx) hxi
  have main_approximation_existence_e7_padic_matrix_and_dense_action : ∀ k l, bounded_dependence_with_constant (G^[7] g) E.y (trace_map_x E θ (z k * z l)) := fun k l => by
    have h := height_bound_iteration_order_integral_closure E hG hS hθ (s := G^[2] g) (hg.trans_le (hle 0 2 (by norm_num)))
      (hτ.trans (hle 0 2 (by norm_num))) hθs h_theta_prop_4 (mul_mem (h_theta_last k) (h_theta_last l))
      (approx_bound_monotone_degree (h_extra_28 E g _ _ (hz.2.2 k) (hz.2.2 l)).2.1 (hle 1 2 (by norm_num)))
    rwa [← Function.iterate_add_apply] at h
  have h2g : 2 * g ≤ G g := by rw [two_mul]; exact hG.norm_add_le_of_le_padic_norm_bounds_and_embeddings (i := 0) le_rfl le_rfl
  have iterated_deriv_eq : ∀ i, bounded_dependence_with_constant (G^[2] g) E.y (aeval E.y (pderiv i D)) := fun i =>
    degree_bound_aeval_2 hR E h_y_property_3 (poly_degree_monotone_algebraic_independence_bounding (pderiv_height hD i) h2g)
  have hd : bounded_dependence_with_constant (G^[2] g) E.y (aeval E.y D) :=
    degree_bound_aeval_2 hR E h_y_property_3 (poly_degree_monotone_algebraic_independence_bounding hD (hle 0 1 (by norm_num)))
  have h_bounded_dep_4 : bounded_dependence_with_constant (G^[7] g) E.y (aeval E.y D) := approx_bound_monotone_degree hd (hle 2 7 (by norm_num))
  have z_sub_x_ne_zero : G (G^[7] g) = G^[8] g := (Function.iterate_succ_apply' G 7 g).symm
  have h_card_eq_degree : Fintype.card (Fin g ⊕ (Fin g × E.τ)) ≤ G^[8] g := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    have h1 : g * Fintype.card E.τ ≤ G^[1] g := hG.dual_scalar_mul_le (i := 0) le_rfl hτ
    have h2 : g + g * Fintype.card E.τ ≤ G^[2] g := hG.norm_add_le_of_le_padic_norm_bounds_and_embeddings (hle 0 1 (by norm_num)) h1
    exact h2.trans (hle 2 8 (by norm_num))
  have card_ge_two : Fintype.card ((Fin g ⊕ (Fin g × E.τ)) × (Fin g × E.τ)) ≤ G^[8] g := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    have h1 : g * Fintype.card E.τ ≤ G^[1] g := hG.dual_scalar_mul_le (i := 0) le_rfl hτ
    have h2 : g + g * Fintype.card E.τ ≤ G^[2] g := hG.norm_add_le_of_le_padic_norm_bounds_and_embeddings (hle 0 1 (by norm_num)) h1
    have h3 : (g + g * Fintype.card E.τ) * (g * Fintype.card E.τ) ≤ G^[3] g :=
      hG.dual_scalar_mul_le h2 (h1.trans (hle 1 2 (by norm_num)))
    exact h3.trans (hle 3 8 (by norm_num))
  have hfv : E.good_tuple_structure_truncated_gauge_approximation (G^[8] g) (matrix_like_bilinear_form E (fun k l => trace_map_x E θ (z k * z l))
      (fun i => aeval E.y (pderiv i D)) (aeval E.y D)) := by
    refine ⟨hτ.trans (hle 0 8 (by norm_num)), card_ge_two, ?_⟩
    rintro ⟨k | p, l, i⟩
    · rw [← z_sub_x_ne_zero]
      exact (h_extra_28 E (G^[7] g) _ _ (main_approximation_existence_e7_padic_matrix_and_dense_action k l) (approx_bound_monotone_degree (iterated_deriv_eq i) (hle 2 7 (by norm_num)))).2.1
    · simp only [matrix_like_bilinear_form, Sum.elim_inr]
      rw [← z_sub_x_ne_zero]
      split_ifs
      · exact (h_extra_28 E (G^[7] g) _ _ h_bounded_dep_4 h_bounded_dep_4).2.2.1
      · simpa using (h_extra_28 E (G^[7] g) _ _ h_bounded_dep_4 h_bounded_dep_4).2.2.2.2.2 0 (by simp)
  have hfy : E.good_tuple_structure_truncated_gauge_approximation (G^[8] g) E.y :=
    ⟨hτ.trans (hle 0 8 (by norm_num)), hτ.trans (hle 0 8 (by norm_num)), hy 8 (by norm_num)⟩
  obtain ⟨b, hb, h_solution_exists, cubic_diophantine_bound_for_helper_fn⟩ := hilbert_nullstellensatz_finitary hK E E.y _ hfy hfv h_card_eq_degree
  have hβ : ∀ r q, bounded_dependence_with_constant (G^[10] g) E.y (aeval E.y (b r q)) := fun r q => by
    have h := degree_bound_aeval_2 hR E (g := G^[9] g) (hy 9 (by norm_num))
      (by simpa [Function.iterate_succ_apply'] using hb r q)
    simpa [Function.iterate_succ_apply'] using h
  have hj : ∀ r, bounded_dependence_with_constant (G^[13] g) E.y (∑ k, aeval E.y (b r (Sum.inl k)) * z k) := fun r => by
    have h := approximation_finite_sum hR E (g := G^[11] g) (fun k => by
      have h' := (h_extra_28 E (G^[10] g) _ _ (hβ r (Sum.inl k)) (hzs 10 k)).2.1
      simpa [Function.iterate_succ_apply'] using h') (hg.trans_le (hle 0 11 (by norm_num)))
    refine approx_bound_monotone_degree h ?_
    rw [Fintype.card_fin, show G^[13] g = G (G^[12] g) from Function.iterate_succ_apply' G 12 g]
    exact hG.1 (hG.norm_add_le_of_le_padic_norm_bounds_and_embeddings le_rfl (hle 0 11 (by norm_num)))
  refine ⟨fun r => ∑ k, aeval E.y (b r (Sum.inl k)) * z k, hj, fun x => ?_⟩
  rw [mem_span_iff_finite_linear_comb]
  constructor
  · rintro ⟨h_x_ne_zero, delta_bound_hypothesis⟩
    obtain ⟨a, ha, rfl⟩ := (span_membership_characterization_order_integral_closure hO).mp h_x_ne_zero
    choose c hc hce using (integral_element_power_divisibility_iff E hTR hθ hO h_theta_last hD0 h_is_integral_17 a ha).mp delta_bound_hypothesis
    obtain ⟨e, he, hae⟩ := cubic_diophantine_bound_for_helper_fn (Sum.elim a fun p => c p.1 p.2) (by rintro (k | p) <;> simp [ha, hc])
      (by
        rintro ⟨l, i⟩
        rw [sum_elim_bilinear_identity]
        simp only [Sum.elim_inl, Sum.elim_inr]
        rw [hce l i]
        ring)
    refine ⟨e, he, ?_⟩
    rw [← double_sum_exchange_order_integral_closure]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h := hae (Sum.inl k)
    simp only [Sum.elim_inl] at h
    rw [h]
  · rintro ⟨e, he, rfl⟩
    rw [← double_sum_exchange_order_integral_closure]
    have ha : ∀ k, ∑ r, e r * aeval E.y (b r (Sum.inl k)) ∈ adjoin_range_bounded_integral_presentation E.y := fun k =>
      sum_mem fun r _ => mul_mem (he r) (aeval_int_polynomial_in_ring _)
    refine ⟨(span_membership_characterization_order_integral_closure hO).mpr ⟨_, ha, rfl⟩, (integral_element_power_divisibility_iff E hTR hθ hO h_theta_last hD0 h_is_integral_17 _ ha).mpr
      fun l i => ⟨∑ r, e r * aeval E.y (b r (Sum.inr (l, i))),
        sum_mem fun r _ => mul_mem (he r) (aeval_int_polynomial_in_ring _), ?_⟩⟩
    have hr : ∀ r, (∑ k, aeval E.y (b r (Sum.inl k)) * trace_map_x E θ (z k * z l)) * aeval E.y (pderiv i D) =
        aeval E.y D * aeval E.y (b r (Sum.inr (l, i))) := fun r => by
      have h := h_solution_exists r (l, i)
      rw [sum_elim_bilinear_identity] at h
      linear_combination h
    rw [double_sum_exchange_order_integral_closure, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [mul_assoc, hr r]
    ring

end Span

end bounded_height_framework.bounded_integral_presentation.Order
