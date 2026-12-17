module
public import Proofs.integral_span_bilinear

@[expose] public section

noncomputable section
namespace bounded_height_framework.bounded_integral_presentation.Order
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding

variable (E : alg_indep_data_algebraic_independence_bounding) {G : ℕ → ℕ}

def order_auxiliary_map {g m : ℕ} (z : Fin g → E.K) (j : Fin m → E.K) (d : E.K) :
    (Fin g ⊕ (Fin m × Fin m)) × Fin m → E.K :=
  fun q => Sum.elim (fun k => z k * j q.2) (fun p => if p.1 = q.2 then -d * j p.2 else 0) q.1

theorem order_auxiliary_sum_identity {g m : ℕ} (z : Fin g → E.K) (j : Fin m → E.K) (d : E.K)
    (a : Fin g ⊕ (Fin m × Fin m) → E.K) (i : Fin m) :
    ∑ q, a q * order_auxiliary_map E z j d (q, i) =
      (∑ k, a (Sum.inl k) * z k) * j i - d * ∑ n, a (Sum.inr (i, n)) * j n := by
  simp only [order_auxiliary_map, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, mul_ite, mul_zero,
    Fintype.sum_prod_type, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true]
  rw [Finset.sum_mul, Finset.mul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1 <;> exact Finset.sum_congr rfl fun _ _ => by ring

theorem frame_span_mul_closed {m : ℕ} {j : Fin m → E.K} {e w : E.K} (he : e ∈ adjoin_range_bounded_integral_presentation E.y)
    (hw : w ∈ Submodule.span (adjoin_range_bounded_integral_presentation E.y) (Set.range j)) : e * w ∈ Submodule.span (adjoin_range_bounded_integral_presentation E.y) (Set.range j) := by
  have h := Submodule.smul_mem _ (⟨e, he⟩ : adjoin_range_bounded_integral_presentation E.y) hw
  simpa [Subalgebra.smul_def] using h

theorem ideal_span_extension (hG : good_function_structure_probabilistic_independence_bounds G) (hS : approximation_condition_weighted_triple_approximation G) (hK : module_generation G) {g m s : ℕ} {z : Fin g → E.K}
    {j : Fin m → E.K} {O : Subring E.K} {d : E.K} {J : Set E.K}
    (hO : (O : Set E.K) = Submodule.span (adjoin_range_bounded_integral_presentation E.y) (Set.range z)) (moller_character_formula : d ≠ 0)
    (left_kernel_of_one_minus_eps : ∀ x, x ∈ J ↔ x ∈ Submodule.span (adjoin_range_bounded_integral_presentation E.y) (Set.range j)) (nonneg_product_2 : d ∈ J) (h_all_in_o : ∀ x ∈ J, x ∈ O)
    (hs1 : 1 ≤ s) (hτ : Fintype.card E.τ ≤ s) (hgs : g ≤ s) (hms : m ≤ s) (hzs : ∀ k, bounded_dependence_with_constant s E.y (z k))
    (hjs : ∀ i, bounded_dependence_with_constant s E.y (j i)) (hds : bounded_dependence_with_constant s E.y d) :
    ∃ z' : Fin (G (G^[3] s)) → E.K, (∀ r, bounded_dependence_with_constant (G^[10] s) E.y (z' r)) ∧
      (Submodule.span (adjoin_range_bounded_integral_presentation E.y) (Set.range z') : Set E.K) = coeff_submodule J := by
  classical
  have h_extra_28 := hS.1.1
  have hR := hS.1.2.1
  have hle : ∀ i k, i ≤ k → G^[i] s ≤ G^[k] s := fun i k hik => hG.lift_iterate_monotone hik le_rfl
  have h_y_property_3 : ∀ i, bounded_dependence_with_constant (G s) E.y (E.y i) := (h_extra_28 E s _ _ hds hds).2.2.2.2.1
  have hy : ∀ n, 1 ≤ n → ∀ i, bounded_dependence_with_constant (G^[n] s) E.y (E.y i) := fun n hn i =>
    approx_bound_monotone_degree (h_y_property_3 i) (hle 1 n hn)
  have hfv : E.good_tuple_structure_truncated_gauge_approximation (G^[3] s) (order_auxiliary_map E z j d) := by
    refine ⟨hτ.trans (hle 0 3 (by norm_num)), ?_, ?_⟩
    · simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
      have h1 : m * m ≤ G^[1] s := hG.dual_scalar_mul_le (i := 0) hms hms
      have h2 : g + m * m ≤ G^[2] s := hG.norm_add_le_of_le_padic_norm_bounds_and_embeddings (hgs.trans (hle 0 1 (by norm_num))) h1
      exact hG.dual_scalar_mul_le h2 (hms.trans (hle 0 2 (by norm_num)))
    · rintro ⟨k | ⟨i', n⟩, i⟩
      · exact approx_bound_monotone_degree (h_extra_28 E s _ _ (hzs k) (hjs i)).2.1 (hle 1 3 (by norm_num))
      · simp only [order_auxiliary_map, Sum.elim_inr]
        split_ifs
        · have hnd : bounded_dependence_with_constant (G s) E.y (-d) := (h_extra_28 E s _ _ hds hds).2.2.1
          have h := (h_extra_28 E (G s) _ _ hnd (approx_bound_monotone_degree (hjs n) (hle 0 1 (by norm_num)))).2.1
          exact approx_bound_monotone_degree h (hle 2 3 (by norm_num))
        · simpa using approx_bound_monotone_degree ((h_extra_28 E s _ _ hds hds).2.2.2.2.2 0 (by simp)) (hle 1 3 (by norm_num))
  have hκ : Fintype.card (Fin g ⊕ (Fin m × Fin m)) ≤ G^[3] s := by
    simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
    have h1 : m * m ≤ G^[1] s := hG.dual_scalar_mul_le (i := 0) hms hms
    exact (hG.norm_add_le_of_le_padic_norm_bounds_and_embeddings (hgs.trans (hle 0 1 (by norm_num))) h1).trans (hle 2 3 (by norm_num))
  have hfy : E.good_tuple_structure_truncated_gauge_approximation (G^[3] s) E.y :=
    ⟨hτ.trans (hle 0 3 (by norm_num)), hτ.trans (hle 0 3 (by norm_num)), hy 3 (by norm_num)⟩
  obtain ⟨b, hb, h_solution_exists, cubic_diophantine_bound_for_helper_fn⟩ := hilbert_nullstellensatz_finitary hK E E.y _ hfy hfv hκ
  have hrel : ∀ r i, (d⁻¹ * ∑ k, aeval E.y (b r (Sum.inl k)) * z k) * j i =
      ∑ n, aeval E.y (b r (Sum.inr (i, n))) * j n := fun r i => by
    have h := h_solution_exists r i
    rw [order_auxiliary_sum_identity] at h
    rw [mul_assoc, sub_eq_zero.mp h, ← mul_assoc, inv_mul_cancel₀ moller_character_formula, one_mul]
  have hz' : ∀ r, bounded_dependence_with_constant (G^[10] s) E.y (d⁻¹ * ∑ k, aeval E.y (b r (Sum.inl k)) * z k) := fun r => by
    have hβ : ∀ q, bounded_dependence_with_constant (G^[5] s) E.y (aeval E.y (b r q)) := fun q =>
      degree_bound_aeval_2 hR E (g := G^[4] s) (hy 4 (by norm_num)) (hb r q)
    have hsum := approximation_finite_sum hR E (g := G^[6] s) (fun k =>
      (h_extra_28 E (G^[5] s) _ _ (hβ (Sum.inl k)) (approx_bound_monotone_degree (hzs k) (hle 0 5 (by norm_num)))).2.1)
      (hs1.trans (hle 0 6 (by norm_num)))
    have z_sub_x_ne_zero : bounded_dependence_with_constant (G^[8] s) E.y (∑ k, aeval E.y (b r (Sum.inl k)) * z k) := by
      refine approx_bound_monotone_degree hsum ?_
      rw [Fintype.card_fin, show G^[8] s = G (G^[7] s) from Function.iterate_succ_apply' G 7 s]
      exact hG.1 (hG.norm_add_le_of_le_padic_norm_bounds_and_embeddings le_rfl (hgs.trans (hle 0 6 (by norm_num))))
    have hinv := (h_extra_28 E (G^[8] s) _ _ (approx_bound_monotone_degree hds (hle 0 8 (by norm_num))) z_sub_x_ne_zero).2.2.2.1
    exact (h_extra_28 E (G^[9] s) _ _ hinv (approx_bound_monotone_degree z_sub_x_ne_zero (hle 8 9 (by norm_num)))).2.1
  refine ⟨fun r => d⁻¹ * ∑ k, aeval E.y (b r (Sum.inl k)) * z k, hz', ?_⟩
  ext v
  simp only [SetLike.mem_coe, coeff_submodule, Set.mem_ofPred_eq]
  rw [mem_span_iff_finite_linear_comb]
  constructor
  · rintro ⟨e, he, rfl⟩ x hx
    obtain ⟨c, hc, rfl⟩ := (mem_span_iff_finite_linear_comb E j).mp ((left_kernel_of_one_minus_eps x).mp hx)
    rw [left_kernel_of_one_minus_eps, Finset.sum_mul]
    refine Submodule.sum_mem _ fun r _ => ?_
    rw [mul_assoc]
    refine frame_span_mul_closed E (he r) ?_
    rw [Finset.mul_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [mul_left_comm]
    refine frame_span_mul_closed E (hc i) ?_
    rw [hrel]
    exact (mem_span_iff_finite_linear_comb E j).mpr ⟨_, fun n => aeval_int_polynomial_in_ring _, rfl⟩
  · intro boolean_component_weight
    obtain ⟨a, ha, hva⟩ := (span_membership_characterization_order_integral_closure hO).mp (h_all_in_o _ (boolean_component_weight d nonneg_product_2))
    have witness_exists : ∀ i, j i ∈ J := fun i => (left_kernel_of_one_minus_eps _).mpr (Submodule.subset_span ⟨i, rfl⟩)
    choose e he h_valuation_bound_20 using fun i => (mem_span_iff_finite_linear_comb E j).mp ((left_kernel_of_one_minus_eps _).mp (boolean_component_weight (j i) (witness_exists i)))
    obtain ⟨f, hf, approximation_bound_transfer⟩ := cubic_diophantine_bound_for_helper_fn (Sum.elim a fun p => e p.1 p.2) (by rintro (k | p) <;> simp [ha, he])
      (fun i => by
        rw [order_auxiliary_sum_identity]
        simp only [Sum.elim_inl, Sum.elim_inr]
        rw [← hva, ← h_valuation_bound_20 i]
        ring)
    refine ⟨f, hf, ?_⟩
    have hv' : v = d⁻¹ * ∑ k, a k * z k := by rw [← hva]; field_simp
    rw [hv']
    have ha' : ∀ k, a k = ∑ r, f r * aeval E.y (b r (Sum.inl k)) := fun k => by
      have h := approximation_bound_transfer (Sum.inl k)
      simpa using h
    have hsum : ∑ k, a k * z k = ∑ r, f r * ∑ k, aeval E.y (b r (Sum.inl k)) * z k := by
      simp_rw [ha']
      exact double_sum_exchange_order_integral_closure E f _ z
    rw [hsum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    ring

end bounded_height_framework.bounded_integral_presentation.Order
