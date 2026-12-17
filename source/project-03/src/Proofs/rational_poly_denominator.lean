module
public import Proofs.ball_containment_valuation
public import Proofs.fast_growing_iterate_bounds

@[expose] public section

noncomputable section
namespace bounded_height_framework.bounded_integral_presentation
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding Fintype
open scoped Nat Matrix

private theorem mv_poly_height_mono {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : main_estimates_and_descent g P) :
    main_estimates_and_descent g' P :=
  (bounded_poly_closure_properties_holds σ σ g g' P P).1 h hP

private theorem coeff_bound_zero_coefficientwise_boundedness {σ : Type} {g : ℕ} : main_estimates_and_descent g (0 : MvPolynomial σ ℤ) := by
  obtain ⟨-, h, -⟩ := bounded_poly_closure_properties_holds σ σ g g 0 0
  exact h

private theorem rational_times_natural_is_integer {q : ℚ} {n : ℕ} (h : q.den ∣ n) : ∃ k : ℤ, (n : ℚ) * q = k := by
  obtain ⟨t, rfl⟩ := h
  refine ⟨t * q.num, ?_⟩
  push_cast
  rw [← Rat.mul_den_eq_num]
  ring

private theorem coeff_denom_clearing {σ : Type} (p : MvPolynomial σ ℚ) {n : ℕ} (h : ∀ c ∈ p.coeffs, c.den ∣ n) :
    n • p ∈ Set.range (map (Int.castRingHom ℚ)) := by
  rw [mem_range_map_iff_coeffs_subset]
  intro c hc
  obtain ⟨m, -, rfl⟩ := mem_coeffs_iff.mp hc
  rw [coeff_smul, nsmul_eq_mul]
  by_cases hm : p.coeff m = 0
  · exact ⟨0, by simp [hm]⟩
  · obtain ⟨k, hk⟩ := rational_times_natural_is_integer (h _ (coeff_mem_coeffs m hm))
    exact ⟨k, by simp [hk]⟩

private theorem common_denominator_finite_family {σ κ : Type} [Finite κ] (z : κ → MvPolynomial σ ℚ) :
    ∃ n : ℕ, n ≠ 0 ∧ ∃ z' : κ → MvPolynomial σ ℤ, ∀ j, int_to_ring_map ℚ (z' j) = n • z j := by
  classical
  have := Fintype.ofFinite κ
  set n := ∏ j, ∏ c ∈ (z j).coeffs, c.den
  refine ⟨n, ?_, ?_⟩
  · exact Finset.prod_ne_zero_iff.mpr fun j _ => Finset.prod_ne_zero_iff.mpr fun c _ => c.den_ne_zero
  · have h : ∀ j, n • z j ∈ Set.range (map (Int.castRingHom ℚ)) := fun j =>
      coeff_denom_clearing _ fun c hc =>
        (Finset.dvd_prod_of_mem _ hc).trans (Finset.dvd_prod_of_mem (fun j => ∏ c ∈ (z j).coeffs, c.den)
          (Finset.mem_univ j))
    exact ⟨fun j => (h j).choose, fun j => (h j).choose_spec⟩

theorem kernel_lifting_with_power {σ μ κ : Type} [Fintype κ] {m : ℕ} (A : Matrix μ κ (MvPolynomial σ ℤ))
    (B : Matrix κ (Fin m) (MvPolynomial σ ℤ)) (N : ℕ)
    (hB : ∀ x, A.map (int_to_ring_map ℚ) *ᵥ x = 0 → ∃ z, B.map (int_to_ring_map ℚ) *ᵥ z = x)
    (hT : ∀ (n : ℕ) (b : κ → MvPolynomial σ ℤ), n ≠ 0 → (∃ x, B *ᵥ x = n • b) →
      ∃ (a : ℕ) (x : Fin m → MvPolynomial σ ℤ), B *ᵥ x = N ^ a • b)
    (x : κ → MvPolynomial σ ℤ) (hx : A *ᵥ x = 0) :
    ∃ (a : ℕ) (z : Fin m → MvPolynomial σ ℤ), B *ᵥ z = N ^ a • x := by
  have h1 : A.map (int_to_ring_map ℚ) *ᵥ (int_to_ring_map ℚ ∘ x) = 0 := funext fun i => by
    rw [← RingHom.map_mulVec, hx, Pi.zero_apply, map_zero, Pi.zero_apply]
  obtain ⟨z, hz⟩ := hB _ h1
  obtain ⟨n, hn, z', hz'⟩ := common_denominator_finite_family z
  refine hT n x hn ⟨z', funext fun i => MvPolynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective ?_⟩
  have h2 : int_to_ring_map ℚ ∘ z' = n • z := funext hz'
  change int_to_ring_map ℚ ((B *ᵥ z') i) = int_to_ring_map ℚ ((n • x) i)
  rw [RingHom.map_mulVec, h2, Matrix.mulVec_smul, hz, Pi.smul_apply, Pi.smul_apply, map_nsmul]
  rfl

namespace auxiliary_polynomial_system_height_bound_transcendence
variable {K ι : Type} [Field K] [CharZero K] {g : ℕ} {w : ι → K} (M : auxiliary_polynomial_system_height_bound_transcendence g w) [Fintype ι] [DecidableEq ι]

theorem linear_map_scales_by_n (n : ℕ) (a : (ι → Fin (g + 1)) → MvPolynomial (Fin M.dim) ℤ) :
    M.dehomogenization (fun β => n • a β) = n • M.dehomogenization a := by
  simp only [dehomogenization, map_nsmul, smul_mul_assoc, Finset.smul_sum]

end auxiliary_polynomial_system_height_bound_transcendence

private theorem finite_family_embedding_into_fin {R α : Type} [Zero R] [Fintype α] (h : α → R) {n : ℕ} (hn : card α ≤ n) :
    ∃ f : Fin n → R, (∀ k, f k = 0 ∨ ∃ a, f k = h a) ∧ ∀ a, ∃ k, f k = h a := by
  classical
  refine ⟨fun k => if hk : (k : ℕ) < card α then h ((equivFin α).symm ⟨k, hk⟩) else 0, fun k => ?_, fun a => ?_⟩
  · dsimp only
    split_ifs with hk
    exacts [Or.inr ⟨_, rfl⟩, Or.inl rfl]
  · refine ⟨⟨equivFin α a, (equivFin α a).2.trans_le hn⟩, ?_⟩
    simp

section step_finite_decomposition
variable {G : ℕ → ℕ} (h : good_function_structure_probabilistic_independence_bounds G) {i j b x y : ℕ}
include h

private theorem sum_bound_iterated_map (hx : x ≤ G^[i] b) (hy : y ≤ G^[j] b) : x + y ≤ G^[max i j + 1] b :=
  h.norm_add_le_of_le_padic_norm_bounds_and_embeddings (h.up hx (le_max_left _ _)) (h.up hy (le_max_right _ _))

private theorem product_bound_iterated_map_bounded_integral_presentation (hx : x ≤ G^[i] b) (hy : y ≤ G^[j] b) : x * y ≤ G^[max i j + 1] b :=
  h.dual_scalar_mul_le (h.up hx (le_max_left _ _)) (h.up hy (le_max_right _ _))

private theorem power_bound_iterated_map (hx : x ≤ G^[i] b) (hy : y ≤ G^[j] b) : x ^ y ≤ G^[max i j + 1] b :=
  h.two_pow_q_le_C (h.up hx (le_max_left _ _)) (h.up hy (le_max_right _ _))

end step_finite_decomposition

theorem main_result_65 : lift_preserves_bounded_integral_presentation_2 := by
  intro G G' hL h_jacobian_comp h_one_le_max E g ι _ w hw
  classical
  obtain ⟨term_czcwjg, h_second_component_16, -⟩ := h_jacobian_comp
  have hG := hL.1
  obtain ⟨M⟩ := h_one_le_max E g ι w hw
  have solution_point_data : G g ≤ G^[1] g := le_rfl
  have local_chart_independence_structure : card ι ≤ G^[1] g := hw.2.1.trans (hG.lower_tail_sup g).le
  have A1 : 1 ≤ G^[1] g := by have := hG.g_lower_bound_linear g; simp only [Function.iterate_one]; omega
  have A2 : 2 ≤ G^[1] g := by have := hG.g_lower_bound_linear g; simp only [Function.iterate_one]; omega
  have bound_monotone_exponent : ∀ {x : ℕ}, x ≤ G^[99] g → x ≤ G' g := fun hx => hx.trans (hL.2 g)
  have hS : auxiliary_total_count (G g) (card ι) ≤ G^[30] g := by
    have tt := sum_bound_iterated_map hG (product_bound_iterated_map_bounded_integral_presentation hG A2 solution_point_data) A1
    exact hG.up (sum_bound_iterated_map hG (sum_bound_iterated_map hG (sum_bound_iterated_map hG solution_point_data (sum_bound_iterated_map hG (sum_bound_iterated_map hG (product_bound_iterated_map_bounded_integral_presentation hG
      (product_bound_iterated_map_bounded_integral_presentation hG local_chart_independence_structure solution_point_data) solution_point_data) solution_point_data) A1)) (sum_bound_iterated_map hG (power_bound_iterated_map hG (sum_bound_iterated_map hG solution_point_data A1) local_chart_independence_structure)
      (sum_bound_iterated_map hG (product_bound_iterated_map_bounded_integral_presentation hG (product_bound_iterated_map_bounded_integral_presentation hG local_chart_independence_structure solution_point_data) solution_point_data) A1))) (sum_bound_iterated_map hG solution_point_data (sum_bound_iterated_map hG
      (product_bound_iterated_map_bounded_integral_presentation hG (product_bound_iterated_map_bounded_integral_presentation hG local_chart_independence_structure solution_point_data) tt) (product_bound_iterated_map_bounded_integral_presentation hG local_chart_independence_structure (product_bound_iterated_map_bounded_integral_presentation hG solution_point_data (sum_bound_iterated_map hG tt tt))))))
      (by norm_num)
  set g1 := auxiliary_total_count (G g) (card ι)
  have hB1 : G g1 ≤ G^[31] g := hG.apply_G_le_next_iterate hS
  have etale_lifting_3 : G (G g1) ≤ G^[32] g := hG.apply_G_le_next_iterate hB1
  obtain ⟨m, B, hBs, hAB, h_w_eq⟩ := term_czcwjg g1 (Fin M.dim) _ _ M.build_covering_data M.combined_map_bounded_by
  have hT := h_second_component_16 (G g1) _ _ _ B hBs
  have existence_of_differentiable_determinant_function := kernel_lifting_with_power M.build_covering_data B (G (G g1))! (fun x hx => h_w_eq ℚ trivial
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)).isUnit x hx) hT
  have hcol : ∀ j, M.build_covering_data *ᵥ (fun r => B r j) = 0 := fun j => funext fun i => by
    have := congrFun (congrFun hAB i) j
    rw [Matrix.mul_apply] at this
    exact this
  let coeff_invert_map : ι ⊕ Fin m → MvPolynomial ι ℤ := Sum.elim M.eqn_eval_lead_var fun j => M.dehomogenization fun β => B (.inl β) j
  have hm : m ≤ G g1 := by have := hBs.1; simp only [Fintype.card_fin] at this; omega
  have h_factorization_10 : card (ι ⊕ Fin m) ≤ G' g := by
    rw [Fintype.card_sum, Fintype.card_fin]
    exact bound_monotone_exponent (hG.up (sum_bound_iterated_map hG local_chart_independence_structure (hB1.trans' hm)) (by norm_num))
  obtain ⟨f, rational_in_zmultiples_implies_zero, hf1⟩ := finite_family_embedding_into_fin coeff_invert_map h_factorization_10
  have h_subspace_bound : ∀ a, coeff_invert_map a ∈ Ideal.span (Set.range f) := fun a => by
    obtain ⟨k, hk⟩ := hf1 a
    exact Ideal.subset_span ⟨k, hk⟩
  refine ⟨f, fun k => ?_, fun F hF => ?_⟩
  · rcases rational_in_zmultiples_implies_zero k with h | ⟨a, h⟩
    · rw [h]
      exact ⟨zero_mem _, coeff_bound_zero_coefficientwise_boundedness⟩
    · rw [h]
      rcases a with l | j
      · refine ⟨M.eqn_eval_lead_var_mem l, mv_poly_height_mono (bound_monotone_exponent ?_) (M.indexed_element_ball_containment l)⟩
        exact hG.up (sum_bound_iterated_map hG (sum_bound_iterated_map hG (sum_bound_iterated_map hG solution_point_data (product_bound_iterated_map_bounded_integral_presentation hG solution_point_data solution_point_data))
          (product_bound_iterated_map_bounded_integral_presentation hG solution_point_data (sum_bound_iterated_map hG solution_point_data A1))) (sum_bound_iterated_map hG solution_point_data A1)) (by norm_num)
      · change M.dehomogenization (fun β => B (.inl β) j) ∈ kernel_eval_hom w ∧
          main_estimates_and_descent (G' g) (M.dehomogenization fun β => B (.inl β) j)
        refine ⟨M.nullspace_implies_variety_membership (fun r => B r j) (hcol j), mv_poly_height_mono (bound_monotone_exponent ?_)
          (M.predicate_preserved_under_multivariable_map (b := G g1) _ fun β => hBs.2 _ _)⟩
        exact hG.up (sum_bound_iterated_map hG (sum_bound_iterated_map hG (sum_bound_iterated_map hG hB1 (product_bound_iterated_map_bounded_integral_presentation hG hB1 solution_point_data))
          (product_bound_iterated_map_bounded_integral_presentation hG local_chart_independence_structure (product_bound_iterated_map_bounded_integral_presentation hG solution_point_data (sum_bound_iterated_map hG solution_point_data A1)))) (power_bound_iterated_map hG (sum_bound_iterated_map hG solution_point_data A1) local_chart_independence_structure))
          (by norm_num)
  ·
    obtain ⟨k, a, hk⟩ := M.exists_lead_mul_f_mod_ideal F
    have left_kernel_of_one_minus_eps : Ideal.span (Set.range M.eqn_eval_lead_var) ≤ Ideal.span (Set.range f) :=
      Ideal.span_le.mpr (by rintro _ ⟨l, rfl⟩; exact h_subspace_bound (.inl l))
    have hJ' : Ideal.span (Set.range M.eqn_eval_lead_var) ≤ kernel_eval_hom w :=
      Ideal.span_le.mpr (by rintro _ ⟨l, rfl⟩; exact M.eqn_eval_lead_var_mem l)
    have ha : M.dehomogenization a ∈ kernel_eval_hom w := by
      have := Ideal.sub_mem _ (Ideal.mul_mem_left _ ((M.lead : MvPolynomial ι ℤ) ^ k) hF) (hJ' hk)
      rwa [sub_sub_cancel] at this
    obtain ⟨s, hs⟩ := M.variety_membership_implies_nullspace_existence a ha
    obtain ⟨e, z, hz⟩ := existence_of_differentiable_determinant_function _ hs
    set N := (G (G g1))!
    have exp_nilpotent_intertiner : (N ^ e) • M.dehomogenization a ∈ Ideal.span (Set.range f) := by
      have h1 : M.dehomogenization (fun β => ∑ j, B (.inl β) j * z j) = (N ^ e) • M.dehomogenization a := by
        rw [← M.linear_map_scales_by_n]
        congr 1
        funext β
        have := congrFun hz (.inl β)
        simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, Sum.elim_inl] at this
        exact this
      rw [← h1, M.lift_eval_sum_mul]
      exact Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (h_subspace_bound (.inr j))
    have hF' : (N ^ e) • ((M.lead : MvPolynomial ι ℤ) ^ k * F) ∈ Ideal.span (Set.range f) := by
      have : (N ^ e) • ((M.lead : MvPolynomial ι ℤ) ^ k * F) =
          (N ^ e) • M.dehomogenization a + (N ^ e) • ((M.lead : MvPolynomial ι ℤ) ^ k * F - M.dehomogenization a) := by
        rw [← smul_add, add_sub_cancel]
      rw [this]
      refine add_mem exp_nilpotent_intertiner ?_
      rw [nsmul_eq_mul]
      exact Ideal.mul_mem_left _ _ (left_kernel_of_one_minus_eps hk)
    obtain ⟨r1, hr1⟩ := Nat.factorial_dvd_factorial (bound_monotone_exponent (hG.up etale_lifting_3 (by norm_num)))
    have hlead : M.lead ≤ G' g := bound_monotone_exponent (hG.up (M.size.2.1.trans solution_point_data) (by norm_num))
    obtain ⟨r2, norm_inv_two_real_le_one⟩ := Nat.dvd_factorial M.h_lead_pos hlead
    refine ⟨e + k, ?_⟩
    have key : (G' g)! ^ (e + k) • F =
        ((r1 ^ e * r2 ^ k : ℕ) : MvPolynomial ι ℤ) * ((N ^ e) • ((M.lead : MvPolynomial ι ℤ) ^ k * F)) := by
      have apply_single_index : (G' g)! ^ e = (N * r1) ^ e := by rw [← hr1]
      have E2 : (G' g)! ^ k = (M.lead * r2) ^ k := by rw [← norm_inv_two_real_le_one]
      rw [pow_add, apply_single_index, E2, nsmul_eq_mul, nsmul_eq_mul]
      push_cast
      ring
    rw [key]
    exact Ideal.mul_mem_left _ _ hF'

end bounded_height_framework.bounded_integral_presentation
