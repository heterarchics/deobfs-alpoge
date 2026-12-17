import Proofs.fast_growing_iterate_bounds
import Proofs.poly_coefficient_norms
import Proofs.monomial_adjoin_degree
import Proofs.trace_valuation_adjoin
import Proofs.algebraic_independence_inversion
import Proofs.transcendence_valuation_subring

noncomputable section

namespace bounded_height_framework.height_bound_conjectures_2.reduction_axioms

open MvPolynomial Module bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding
open MvPolynomial Module bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding

namespace main_genericity_theorem

theorem evaluation_divisibility_monotone {g g' : ℕ} {τ K : Type} [CommRing K] {y : τ → K} {x : K} (h : g ≤ g')
    (hx : bounded_dependence_with_constant g y x) : bounded_dependence_with_constant g' y x := by
  obtain ⟨H, hH, hb, he⟩ := hx
  exact ⟨H, hH, (bounded_poly_closure_properties_holds (Option τ) Empty g g' H 0).1 h hb, he⟩

theorem genericity_monotone_in_degree_field {K : Type} [Field K] [CharZero K] {n g g' : ℕ} {z : Fin n → K} (h : g ≤ g')
    (hz : has_rational_expansion g z) : has_rational_expansion g' z := by
  obtain ⟨hi, hn, s, hs, w, hw, hgen⟩ := hz
  exact ⟨hi, hn.trans h, s, hs.trans h, w, fun l => evaluation_divisibility_monotone h (hw l), hgen⟩

theorem genericity_from_witness {d s : ℕ} (X : transcendence_basis_structure d) (hy : X.good_tuple_structure_truncated_gauge_approximation s X.y) : has_rational_expansion s X.τ := by
  have hinj : Function.Injective X.T := fun i j h =>
    X.basis.1.injective (show X.y (X.T i) = X.y (X.T j) by rw [h])
  have hT := Fintype.card_le_of_injective X.T hinj
  simp only [Fintype.card_fin] at hT
  exact ⟨X.basis.1, hT.trans hy.1, d + 2, hy.1, X.y, hy.2, X.top⟩

theorem wronskian_as_determinant_over_product {K : Type} [Field K] [CharZero K] {n : ℕ} (D : Fin n → Derivation ℚ K K)
    (u : Fin n → K) :
    multiplicity_limsup D u = witness_determinant D u / ∏ i, u i := by
  unfold multiplicity_limsup witness_determinant
  have h : (Matrix.of fun a i => D a (u i) / u i) =
      Matrix.of fun a i => (u i)⁻¹ * Matrix.transpose (Matrix.of fun i j => D j (u i)) a i := by
    ext a i
    simp [div_eq_inv_mul]
  rw [h, Matrix.det_mul_row, Matrix.det_transpose, Finset.prod_inv_distrib, div_eq_mul_inv,
    mul_comm]

theorem valuation_wronskian_equals_determinant {K : Type} [Field K] [CharZero K] {n : ℕ} (O : ValuationSubring K)
    (D : Fin n → Derivation ℚ K K) {u : Fin n → K} (hu : ∀ i, O.valuation (u i) = 1) :
    O.valuation (multiplicity_limsup D u) = O.valuation (witness_determinant D u) := by
  rw [wronskian_as_determinant_over_product, map_div₀, map_prod]
  simp [hu]

theorem determinant_in_valuation_subring {K : Type} [Field K] [CharZero K] {n : ℕ} (O : ValuationSubring K)
    (D : Fin n → Derivation ℚ K K) {u : Fin n → K} (hD : ∀ j, ∀ x ∈ O, D j x ∈ O)
    (hu : ∀ l, u l ∈ O) : witness_determinant D u ∈ O := by
  let M : Matrix (Fin n) (Fin n) O := Matrix.of fun i j => ⟨D j (u i), hD j _ (hu i)⟩
  have h : witness_determinant D u = O.subtype M.det := by
    rw [RingHom.map_det]
    rfl
  rw [h]
  exact M.det.2

theorem unit_has_valuation_one_genericity_wronskian_valuation {K : Type} [Field K] (O : ValuationSubring K) {x : K} (hx : x ≠ 0)
    (h1 : x ∈ O) (h2 : x⁻¹ ∈ O) : O.valuation x = 1 := by
  have ha := (O.valuation_le_one_iff x).2 h1
  have hb := (O.valuation_le_one_iff x⁻¹).2 h2
  refine le_antisymm ha (not_lt.1 fun hlt => ?_)
  have h : O.valuation x * O.valuation x⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hx, map_one]
  have h' : O.valuation x * O.valuation x⁻¹ < 1 := lt_of_le_of_lt (mul_le_of_le_one_right' hb) hlt
  rw [h] at h'
  exact lt_irrefl _ h'

theorem monomial_genericity {σ : Type} (i : σ) {m g : ℕ} (h : m ≤ g) :
    main_estimates_and_descent g (MvPolynomial.X i ^ m : MvPolynomial σ ℤ) :=
  (bounded_poly_closure_properties_holds σ Empty (m * 1) g (MvPolynomial.X i ^ m) 0).1 (by omega)
    ((bounded_poly_closure_properties_holds σ Empty 1 1 (MvPolynomial.X i) 0).2.2.2.2.2.2.2.1
      ((bounded_poly_closure_properties_holds σ Empty 1 1 0 0).2.2.1 i) m)

theorem constant_one_genericity {σ : Type} (g : ℕ) : main_estimates_and_descent g (MvPolynomial.C 1 : MvPolynomial σ ℤ) :=
  (bounded_poly_closure_properties_holds σ Empty g g 0 0).2.2.2.1 1 (by simp [Nat.one_le_two_pow])

end main_genericity_theorem

open main_genericity_theorem in
theorem main_genericity_theorem : valuation_monomial_integrality := by
  intro h_finite_dim_2 hSC G G' hG hS hRb hSt s d m X b O u hy hm hb hO hu hunit hω
  have cone_satisfaction := hG.1
  have bound_monotone_exponent : ∀ k, s ≤ G^[k] s := fun k => cone_satisfaction.le_iterate_self k s
  have hn : X.n ≤ s := hu.1
  have hcard : ∀ k, Fintype.card (Fin X.n) ≤ G^[k] s := fun k => by
    rw [Fintype.card_fin]; exact hn.trans (bound_monotone_exponent k)
  have h_wronskian_ne_zero_3 : witness_determinant (⇑X.D) u ≠ 0 := fun h => hω (by rw [wronskian_as_determinant_over_product, h, zero_div])
  obtain ⟨hind, D, h_norm_bound_9, hchain⟩ := (h_finite_dim_2 X.K X.n (⇑X.D) u).2 h_wronskian_ne_zero_3
  have h_update_col := (h_finite_dim_2 X.K X.n D u).1 h_norm_bound_9
  obtain ⟨h_pred_trace, pred_trace⟩ := hRb s X.K X.n X.τ u (genericity_from_witness X hy) hind hu.2
  let E₀ : alg_indep_data_algebraic_independence_bounding := ⟨X.K, Fin X.n, X.τ, X.basis.1⟩
  have h_extra_32 := hS.1
  have h_main_apply := hS.2.1
  have h_sigma_eval_sub := hS.2.2.2.2.2.2.2.1
  have hτ : ∀ {k k' : ℕ} {x : X.K}, k ≤ k' → bounded_dependence_with_constant (G^[k] s) X.τ x →
      bounded_dependence_with_constant (G^[k'] s) X.τ x :=
    fun hk hx => evaluation_divisibility_monotone (cone_satisfaction.lift_iterate_monotone hk le_rfl) hx
  have hU : ∀ {k k' : ℕ} {x : X.K}, k ≤ k' → bounded_dependence_with_constant (G^[k] s) u x → bounded_dependence_with_constant (G^[k'] s) u x :=
    fun hk hx => evaluation_divisibility_monotone (cone_satisfaction.lift_iterate_monotone hk le_rfl) hx
  have bounded_dep_step : ∀ {k : ℕ} {x : X.K}, bounded_dependence_with_constant (G^[k] s) X.τ x → bounded_dependence_with_constant (G^[k + 1] s) u x := by
    intro k x hx; rw [Function.iterate_succ_apply']; exact (pred_trace _ (bound_monotone_exponent k) x).1 hx
  have toT : ∀ {k : ℕ} {x : X.K}, bounded_dependence_with_constant (G^[k] s) u x → bounded_dependence_with_constant (G^[k + 1] s) X.τ x := by
    intro k x hx; rw [Function.iterate_succ_apply']; exact (pred_trace _ (bound_monotone_exponent k) x).2 hx
  have h0 : ∀ {x : X.K}, bounded_dependence_with_constant s X.τ x → bounded_dependence_with_constant (G^[0] s) X.τ x := fun hx => hx
  have hconst : ∀ k : ℤ, k.natAbs ≤ 2 ^ s → bounded_dependence_with_constant (G^[1] s) X.τ (k : X.K) :=
    (h_extra_32 E₀ s (X.y 0) (X.y 0) (hy.2 0) (hy.2 0)).2.2.2.2.2
  have house_one_le_one_house_function_and_theta_polynomials : bounded_dependence_with_constant (G^[1] s) X.τ (1 : X.K) := by
    simpa using hconst 1 (by simp [Nat.one_le_two_pow])
  have h_dual_deriv_3 : ∀ a i, bounded_dependence_with_constant (G^[2] s) X.τ (X.D a (u i)) := by
    intro a i
    have weighted_monomial_function : E₀.good_tuple_structure_truncated_gauge_approximation (G^[1] s) fun l => X.D a (E₀.y l) := by
      refine ⟨hcard 1, hcard 1, fun l => ?_⟩
      change bounded_dependence_with_constant (G^[1] s) X.τ (X.D a (X.τ l))
      rw [show X.D a (X.τ l) = _ from X.dual a l]
      split_ifs
      · exact house_one_le_one_house_function_and_theta_polynomials
      · simpa using hconst 0 (by simp)
    rw [Function.iterate_succ_apply']
    exact h_sigma_eval_sub E₀ (G^[1] s) (X.D a) (u i) weighted_monomial_function (hτ (k := 0) (by norm_num) (hu.2 i))
  have u_inv_in_o : ∀ i, bounded_dependence_with_constant (G^[1] s) X.τ (u i)⁻¹ := fun i =>
    (h_extra_32 E₀ s (u i) (u i) (hu.2 i) (hu.2 i)).2.2.2.1
  have hentry : ∀ a i, bounded_dependence_with_constant (G^[3] s) X.τ (X.D a (u i) / u i) := by
    intro a i
    rw [div_eq_mul_inv, Function.iterate_succ_apply']
    exact (h_extra_32 E₀ _ _ _ (h_dual_deriv_3 a i) (hτ (by norm_num) (u_inv_in_o i))).2.1
  have h_bounded_dep_12 : bounded_dependence_with_constant (G^[4] s) X.τ (multiplicity_limsup (⇑X.D) u) := by
    rw [Function.iterate_succ_apply']
    exact (h_main_apply E₀ (G^[3] s) (Fin X.n)).2 (Matrix.of fun a i => X.D a (u i) / u i) (hcard 3)
      fun a i => hentry a i
  have h_element : ∀ a c, bounded_dependence_with_constant (G^[2] s) X.τ (X.y a - X.y c) := fun a c => by
    rw [sub_eq_add_neg, Function.iterate_succ_apply']
    exact (h_extra_32 E₀ (G^[1] s) _ _ (hτ (k := 0) (k' := 1) (by norm_num) (hy.2 a))
      (show bounded_dependence_with_constant (G^[1] s) X.τ (-X.y c) from
        (h_extra_32 E₀ s (X.y c) (X.y c) (hy.2 c) (hy.2 c)).2.2.1)).1
  have bounded_dependence_4 : ∀ a c, bounded_dependence_with_constant (G^[3] s) X.τ (X.y a - X.y c)⁻¹ := fun a c => by
    rw [Function.iterate_succ_apply']
    exact (h_extra_32 E₀ _ _ _ (h_element a c) (h_element a c)).2.2.2.1
  set ω := multiplicity_limsup (⇑X.D) u with h_omega_def_3
  have h_supported : s ≤ G' s := hG.le (i := 0) le_rfl (by norm_num)
  by_cases p_j_eq_two_false : ∃ x ∈ O, bounded_dependence_with_constant (G (G^[7] s)) u x ∧ ∃ j, D j x ∉ O
  ·
    obtain ⟨x, h_x_ne_zero, hxs, j, hxj⟩ := p_j_eq_two_false
    right; left
    rw [← Function.iterate_succ_apply' G 7 s] at hxs
    have h_prod_ne_zero : bounded_dependence_with_constant (G^[9] s) X.τ x := toT hxs
    obtain ⟨w, hw1, h_witness_60, hws⟩ : ∃ w, O.valuation w = 1 ∧ D j w = D j x ∧
        bounded_dependence_with_constant (G^[10] s) X.τ w := by
      by_cases hx1 : O.valuation x = 1
      · exact ⟨x, hx1, rfl, hτ (by norm_num) h_prod_ne_zero⟩
      · have h_lt_one : O.valuation x < 1 := lt_of_le_of_ne ((O.valuation_le_one_iff x).2 h_x_ne_zero) hx1
        refine ⟨1 + x, Valuation.map_one_add_of_lt _ h_lt_one, by simp, ?_⟩
        rw [Function.iterate_succ_apply']
        exact (h_extra_32 E₀ _ 1 x (hτ (k := 1) (by norm_num) house_one_le_one_house_function_and_theta_polynomials) h_prod_ne_zero).1
    have coeff_zero_nonzero : ∀ l, O.valuation (Function.update u j w l) = 1 := by
      intro l
      rcases eq_or_ne l j with rfl | hl
      · simpa using hw1
      · simpa [hl] using hunit l
    have h_wronskian_update : witness_determinant (⇑X.D) (Function.update u j w) = D j x * witness_determinant (⇑X.D) u := by
      rw [hchain (Function.update u j w), h_update_col j w, h_witness_60]
    have rep_zero_witness : 1 < O.valuation (D j x) := by
      rw [← not_le, O.valuation_le_one_iff]
      exact hxj
    have hlt : O.valuation ω < O.valuation (multiplicity_limsup (⇑X.D) (Function.update u j w)) := by
      rw [h_omega_def_3, valuation_wronskian_equals_determinant O _ hunit, valuation_wronskian_equals_determinant O _ coeff_zero_nonzero, h_wronskian_update, map_mul]
      have hpos : 0 < O.valuation (witness_determinant (⇑X.D) u) := by
        rw [zero_lt_iff]
        exact (Valuation.ne_zero_iff _).2 h_wronskian_ne_zero_3
      simpa using mul_lt_mul_of_pos_right rep_zero_witness hpos
    refine ⟨Function.update u j w, ⟨hn.trans h_supported, fun l => ?_⟩, coeff_zero_nonzero, hlt⟩
    rcases eq_or_ne l j with rfl | hl
    · simpa using evaluation_divisibility_monotone (hG.le le_rfl (by norm_num)) hws
    · simpa [hl] using evaluation_divisibility_monotone h_supported (hu.2 l)
  ·
    push Not at p_j_eq_two_false
    by_cases hle : X.Le O m b u
    · exact Or.inl hle
    right; right
    have hlt : O.valuation ω ^ m < O.valuation b := not_le.1 (by simpa [transcendence_basis_structure.Le] using hle)
    have corollary_Q : b ≠ 0 := by
      rintro rfl
      simp at hlt
    have h_ball_bound_3 : bounded_dependence_with_constant (G^[4] s) X.τ b := hτ (k := 0) (by norm_num) hb
    have h_iterate_ge_one : 1 ≤ G^[4] s := by have := cone_satisfaction.iterate_g_sum_bound 4 s; omega
    have hc : bounded_dependence_with_constant (G^[5] s) X.τ (ω ^ m * b⁻¹) := by
      rw [Function.iterate_succ_apply']
      refine (h_main_apply E₀ (G^[4] s) (Fin 2)).1 ![ω, b] _ (fun l => by fin_cases l; exacts [h_bounded_dep_12, h_ball_bound_3])
        ⟨MvPolynomial.X 0 ^ m, MvPolynomial.X 1 ^ 1, monomial_genericity 0 (hm.trans (bound_monotone_exponent 4)),
          monomial_genericity 1 h_iterate_ge_one, by simpa using corollary_Q, ?_⟩
      simp
      field_simp
    have hl : bounded_dependence_with_constant (G^[5] s) X.τ (ω ^ m)⁻¹ := by
      rw [Function.iterate_succ_apply']
      refine (h_main_apply E₀ (G^[4] s) (Fin 1)).1 ![ω] _ (fun l => by fin_cases l; exact h_bounded_dep_12)
        ⟨MvPolynomial.C 1, MvPolynomial.X 0 ^ m, constant_one_genericity _, monomial_genericity 0 (hm.trans (bound_monotone_exponent 4)),
          by simpa using pow_ne_zero m hω, ?_⟩
      simp [hω]
    have hcU : bounded_dependence_with_constant (G^[7] s) u (ω ^ m * b⁻¹) := hU (by norm_num) (bounded_dep_step hc)
    have hcb : ω ^ m * b⁻¹ * b = ω ^ m := inv_mul_cancel_right₀ corollary_Q _
    have hvc : O.valuation (ω ^ m * b⁻¹) < 1 := by
      by_contra independent_on_Z
      push Not at independent_on_Z
      have h' := mul_le_mul_left independent_on_Z (O.valuation b)
      rw [one_mul, ← map_mul, hcb, map_pow] at h'
      exact absurd hlt (not_lt.2 h')
    have hc0 : ω ^ m * b⁻¹ ≠ 0 := mul_ne_zero (pow_ne_zero _ hω) (inv_ne_zero corollary_Q)
    have hOu : rationals_and_elements_in_valuation_subring O u := ⟨hO.1.1, fun l => (O.valuation_le_one_iff _).1 (hunit l).le⟩
    obtain ⟨O', log_height_division_bound, h_kahler_in_span, hdom⟩ := hSt (G^[7] s) X.K O X.n u D (ω ^ m * b⁻¹)
      (genericity_monotone_in_degree_field (show G s ≤ G^[7] s from cone_satisfaction.lift_iterate_monotone (i := 1) (by norm_num) le_rfl) h_pred_trace)
      h_norm_bound_9 hOu hc0 hcU hvc p_j_eq_two_false
    have iterate_in_open_set : ∀ {k : ℕ} {x : X.K}, k ≤ 7 → bounded_dependence_with_constant (G^[k] s) u x → x ∈ O → x ∈ O' :=
      fun hk hx h_x_ne_zero => (hdom _ (hU hk hx)).1 h_x_ne_zero
    have h_bounded_dep_23 : ∀ {k : ℕ} {x : X.K}, k ≤ 7 → bounded_dependence_with_constant (G^[k] s) u x →
        bounded_dependence_with_constant (G^[k] s) u x⁻¹ → O.valuation x = 1 → O'.valuation x = 1 := by
      intro k x hk hx hxi h1
      have hx0 : x ≠ 0 := by rintro rfl; simp at h1
      refine unit_has_valuation_one_genericity_wronskian_valuation O' hx0 (iterate_in_open_set hk hx ((O.valuation_le_one_iff _).1 h1.le))
        (iterate_in_open_set hk hxi ((O.valuation_le_one_iff _).1 ?_))
      rw [map_inv₀, h1, inv_one]
    have hu' : ∀ i, O'.valuation (u i) = 1 := fun i =>
      h_bounded_dep_23 (k := 2) (by norm_num) (hU (by norm_num) (bounded_dep_step (h0 (hu.2 i)))) (bounded_dep_step (u_inv_in_o i))
        (hunit i)
    have h_independence_bounds_2 : X.good_function_structure_probabilistic_independence_bounds O' := by
      refine ⟨⟨fun q => by simpa using log_height_division_bound.1 q, fun a => ?_⟩, fun a c hac => ?_⟩
      · exact iterate_in_open_set (k := 1) (by norm_num) (bounded_dep_step (h0 (hy.2 a))) (hO.1.2 a)
      · exact h_bounded_dep_23 (k := 4) (by norm_num) (hU (by norm_num) (bounded_dep_step (h_element a c)))
          (bounded_dep_step (bounded_dependence_4 a c)) (hO.2 a c hac)
    have h_val_subring_4 : rationals_and_elements_in_valuation_subring O' u := ⟨h_independence_bounds_2.1.1, fun i => (O'.valuation_le_one_iff _).1 (hu' i).le⟩
    obtain ⟨I, hI⟩ := hSC X.K O' X.n u D hind h_norm_bound_9 h_val_subring_4 h_kahler_in_span
    refine ⟨O', (ω ^ m)⁻¹, ⟨u ∘ I, ⟨h_val_subring_4.1, fun i => h_val_subring_4.2 (I i)⟩,
      fun i => evaluation_divisibility_monotone h_supported (hu.2 (I i)), hI⟩,
      evaluation_divisibility_monotone (hG.le le_rfl (by norm_num)) hl, ?_, ?_⟩
    · intro hbl
      have hc' := (hdom _ hcU).2 hvc
      have h1 : ω ^ m * b⁻¹ * (b * (ω ^ m)⁻¹) = 1 := by field_simp
      have h' := mul_le_of_le_one_right' (a := O'.valuation (ω ^ m * b⁻¹))
        ((O'.valuation_le_one_iff _).2 hbl)
      rw [← map_mul, h1, map_one] at h'
      exact lt_irrefl _ (lt_of_le_of_lt h' hc')
    · intro f hf
      obtain ⟨u'', h_log_height_bound_6, h_erase_last_prop⟩ := hf O' log_height_division_bound
      have hu'' := h_log_height_bound_6 h_independence_bounds_2
      have scaled_result : O'.valuation (witness_determinant D u'') ≤ 1 := (O'.valuation_le_one_iff _).2
        (determinant_in_valuation_subring O' D h_kahler_in_span fun l => (O'.valuation_le_one_iff _).1 (hu'' l).le)
      have hvol : O'.valuation (multiplicity_limsup (⇑X.D) u'') ≤ O'.valuation ω := by
        rw [valuation_wronskian_equals_determinant O' _ hu'', hchain u'', map_mul, h_omega_def_3, valuation_wronskian_equals_determinant O' _ hu']
        exact mul_le_of_le_one_left' scaled_result
      have hf' : O'.valuation f ≤ O'.valuation ω ^ m :=
        le_trans (by simpa [transcendence_basis_structure.Le] using h_erase_last_prop) (pow_le_pow_left' hvol m)
      rw [← O'.valuation_le_one_iff]
      by_contra hgt
      push Not at hgt
      have hpos : 0 < O'.valuation (ω ^ m) := by
        rw [zero_lt_iff]
        exact (Valuation.ne_zero_iff _).2 (pow_ne_zero _ hω)
      have h' := mul_lt_mul_of_pos_right hgt hpos
      rw [one_mul, ← map_mul, mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hω), mul_one, map_pow] at h'
      exact absurd hf' (not_le.2 h')

end bounded_height_framework.height_bound_conjectures_2.reduction_axioms
