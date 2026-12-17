import Proofs.support_weight_truncation

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.E.diophantine_approximation_main_4
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

theorem ring_hom_commutes_with_aeval_adic_valuation_main_theorems {A B σ : Type*} [CommRing A] [CommRing B] (g : A →+* B) (x : σ → A)
    (P : MvPolynomial σ ℤ) : g (aeval x P) = aeval (g ∘ x) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp only [aeval_C, algebraMap_int_eq, eq_intCast, map_intCast]
  | add P Q hP hQ => simp only [map_add, hP, hQ]
  | mul_X P i hP => simp only [map_mul, aeval_X, hP, Function.comp_apply]

theorem binomial_alternating_identity (k i : ℕ) :
    (-1 : ℤ) ^ (i + 1) * ((k + 1 + (i + 1) - 1).choose (i + 1) : ℤ) + (-1) ^ i * ((k + 1 + i - 1).choose i : ℤ) =
      (-1) ^ (i + 1) * ((k + (i + 1) - 1).choose (i + 1) : ℤ) := by
  have h1 : k + 1 + (i + 1) - 1 = (k + i) + 1 := by omega
  have h2 : k + 1 + i - 1 = k + i := by omega
  have h3 : k + (i + 1) - 1 = k + i := by omega
  rw [h1, h2, h3, Nat.choose_succ_succ, pow_succ]
  push_cast
  ring

theorem nilpotent_poly_times_one_plus_x_identity {R : Type*} [CommRing R] (x : R) (m : ℕ) (hx : x ^ (m + 1) = 0)
    (a b : ℕ → ℤ) (h0 : a 0 = b 0) (h : ∀ i, a (i + 1) + a i = b (i + 1)) :
    (∑ i ∈ Finset.range (m + 1), (a i : R) * x ^ i) * (1 + x) =
      ∑ i ∈ Finset.range (m + 1), (b i : R) * x ^ i := by
  have e1 : (∑ i ∈ Finset.range (m + 1), (a i : R) * x ^ i) * x =
      ∑ i ∈ Finset.range m, (a i : R) * x ^ (i + 1) := by
    rw [Finset.sum_mul, Finset.sum_range_succ, mul_assoc, ← pow_succ, hx, mul_zero, add_zero]
    exact Finset.sum_congr rfl fun i _ => by rw [mul_assoc, ← pow_succ]
  rw [mul_add, mul_one, e1, Finset.sum_range_succ' (fun i => (a i : R) * x ^ i),
    Finset.sum_range_succ' (fun i => (b i : R) * x ^ i), ← h0]
  simp only [← h, Int.cast_add, add_mul, Finset.sum_add_distrib]
  ring

theorem witt_vector_power_coeff_vanishing {p : ℕ} [Fact p.Prime] {S : Type*} [CommRing S] [CharP S p] (x : WittVector p S)
    (hx : x.coeff 0 = 0) (m : ℕ) : ∀ j < m, (x ^ m).coeff j = 0 := by
  induction m with
  | zero => intro j hj; omega
  | succ m ih =>
    intro j hj
    set y := x ^ m with hy
    have e1 := WittVector.eq_iterate_verschiebung ih
    have e2 : x = (⇑(WittVector.verschiebung (p := p) (R := S)))^[1] (x.shift 1) :=
      WittVector.eq_iterate_verschiebung fun i hi => by
        obtain rfl : i = 0 := by omega
        exact hx
    rw [pow_succ, ← hy, e1, e2, WittVector.iterate_verschiebung_mul]
    exact WittVector.iterate_verschiebung_coeff_eq_zero _ hj

section
variable {ι φ : Type} {s : ℕ}

theorem witt_poly_agrees_on_inl (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) (l : ι) :
    modified_weight_function_witt_vector_weight_filtration (ι := ι) (φ := φ) (s := s) p K n (Sum.inl l) = teichm_ller_lift p (fun _ : index_type_v1 ι φ s => n) K (Sum.inl l) := rfl

theorem witt_poly_at_twisted_zeta_equals_one_plus_frobenius (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) :
    modified_weight_function_witt_vector_weight_filtration (ι := ι) (φ := φ) (s := s) p K n zero_label = 1 + witt_vector_indeterminate p K n := rfl

theorem witt_poly_agrees_on_inr_inr (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) (q : (Fin s × φ) × Fin 4) :
    modified_weight_function_witt_vector_weight_filtration (ι := ι) (φ := φ) (s := s) p K n (Sum.inr (Sum.inr q)) =
      teichm_ller_lift p (fun _ : index_type_v1 ι φ s => n) K (Sum.inr (Sum.inr q)) := rfl

theorem aeval_scaling_factorization {R : Type*} [CommRing R] (w : ι → ℕ) (U : MvPolynomial ι ℤ) (pt : index_type_v1 ι φ s → R)
    (b : ℕ → R) (hb : ∀ k, b k * pt zero_label ^ k = 1) :
    aeval (fun l => pt (Sum.inl l) * b (w l)) U = b (max_poly_weight w U) * aeval pt (hom (s := s) w (max_poly_weight w U) U) := by
  classical
  have h1 : pt zero_label * b 1 = 1 := by rw [mul_comm, ← pow_one (pt zero_label), hb]
  have hu : IsUnit (pt zero_label) := ⟨⟨pt zero_label, b 1, h1, by rw [mul_comm]; exact h1⟩, rfl⟩
  conv_lhs => rw [U.as_sum]
  rw [hom, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hle : Finsupp.weight w a ≤ max_poly_weight w U := Finset.le_sup (f := fun a => Finsupp.weight w a) ha
  have hm : ∀ i, b (w i) ^ (a i) * pt zero_label ^ (a i * w i) = 1 := fun i => by
    rw [mul_comm (a i), pow_mul, ← mul_pow, hb, one_pow]
  have hL : (a.prod fun i k => b (w i) ^ k) * pt zero_label ^ Finsupp.weight w a = 1 := by
    rw [Finsupp.weight_apply, Finsupp.sum]
    simp only [smul_eq_mul]
    rw [← Finset.prod_pow_eq_pow_sum, Finsupp.prod, ← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ => hm i
  have hR : b (max_poly_weight w U) * pt zero_label ^ (max_poly_weight w U - Finsupp.weight w a) * pt zero_label ^ Finsupp.weight w a = 1 := by
    rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hle, hb]
  have key : (a.prod fun i k => b (w i) ^ k) = b (max_poly_weight w U) * pt zero_label ^ (max_poly_weight w U - Finsupp.weight w a) :=
    (hu.pow _).mul_right_cancel (hL.trans hR.symm)
  rw [monomial_add_single, ← rename_monomial, map_mul, aeval_rename, map_pow, aeval_X, aeval_monomial,
    aeval_monomial]
  simp only [mul_pow, Function.comp_apply]
  rw [Finsupp.prod_mul, key]
  ring

theorem witt_poly_at_constant_bound_variable_is_one (K : Type) [Field K] (n : ℕ) (hn : 0 < n) :
    specialized_aeval (ι := ι) (φ := φ) (s := s) K n hn (X (constant_degree_element n hn)) = 1 := by
  rw [specialized_aeval]
  refine (aeval_X _ _).trans ?_
  exact if_pos rfl

theorem witt_poly_at_other_variable_is_identity (K : Type) [Field K] (n : ℕ) (hn : 0 < n) (v : tree_node_tree_pullback_submodule (fun _ : index_type_v1 ι φ s => n))
    (frame_derivative_formula : v ≠ constant_degree_element n hn) : specialized_aeval K n hn (X v) = X v := by
  rw [specialized_aeval]
  refine (aeval_X _ _).trans ?_
  exact if_neg frame_derivative_formula

theorem witt_frobenius_zeroth_coeff_zero (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K] (n : ℕ) :
    (witt_vector_indeterminate (ι := ι) (φ := φ) (s := s) p K n).coeff 0 = 0 := by
  simp [witt_vector_indeterminate]

theorem witt_truncate_product_power_identity (p : ℕ) [Fact p.Prime] (n : ℕ) (hn : 0 < n) (ceil_t_pow : ℕ) :
    WittVector.truncate n (witt_frobenius_correction_poly (ι := ι) (φ := φ) (s := s) p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n ceil_t_pow) *
      WittVector.truncate n (1 + witt_vector_indeterminate (ι := ι) (φ := φ) (s := s) p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n) ^ ceil_t_pow = 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  set N := WittVector.truncate (m + 1) (witt_vector_indeterminate (ι := ι) (φ := φ) (s := s) p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (m + 1)) with card_def_2
  have hN : N ^ (m + 1) = 0 := by
    rw [card_def_2, ← map_pow]
    refine TruncatedWittVector.ext fun i => ?_
    rw [WittVector.coeff_truncate, witt_vector_power_coeff_vanishing _ (witt_frobenius_zeroth_coeff_zero p _ _) (m + 1) i i.isLt]
    simp
  have hB : ∀ ceil_t_pow, WittVector.truncate (m + 1) (witt_frobenius_correction_poly (ι := ι) (φ := φ) (s := s) p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (m + 1) ceil_t_pow) =
      ∑ i ∈ Finset.range (m + 1), ((((-1 : ℤ) ^ i * ((ceil_t_pow + i - 1).choose i : ℤ) : ℤ)) :
        TruncatedWittVector p (m + 1) _) * N ^ i := by
    intro ceil_t_pow
    simp only [witt_frobenius_correction_poly, map_sum, map_mul, map_intCast, map_pow, card_def_2]
  rw [map_add, map_one, ← card_def_2]
  induction ceil_t_pow with
  | zero =>
    rw [hB, pow_zero, mul_one, Finset.sum_range_succ']
    simp
  | succ ceil_t_pow ih =>
    rw [hB] at ih ⊢
    have step := nilpotent_poly_times_one_plus_x_identity N m hN (fun i => (-1 : ℤ) ^ i * ((ceil_t_pow + 1 + i - 1).choose i : ℤ))
      (fun i => (-1 : ℤ) ^ i * ((ceil_t_pow + i - 1).choose i : ℤ)) (by simp) (fun i => binomial_alternating_identity ceil_t_pow i)
    beta_reduce at step
    rw [pow_succ, mul_comm ((1 + N) ^ ceil_t_pow), ← mul_assoc, step, ih]

end

theorem wit_poly_coefficient_identity_holds : wit_poly_coefficient_identity := by
  intro ι κ φ _ _ _ n s k hn τ ρ u p _ i j hj
  constructor
  · have pred_trace : ∀ x y : WittVector p (computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : index_type_v1 ι φ s => n)),
        WittVector.truncate n x = WittVector.truncate n y → x.coeff j = y.coeff j := by
      intro x y hxy
      have := congrArg (fun z => z.coeff ⟨j, hj⟩) hxy
      simpa only [WittVector.coeff_truncate] using this
    apply pred_trace
    have h_sum_elim_eq_2 : ∀ l : ι, WittVector.truncate n (WittVector.map (witt_algebra_map (s := s) (φ := φ) p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n k τ).toRingHom
        (teichm_ller_lift p (fun _ : ι => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) l)) =
        WittVector.truncate n (modified_weight_function_witt_vector_weight_filtration (s := s) (φ := φ) p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n (Sum.inl l)) *
          WittVector.truncate n (witt_frobenius_correction_poly (s := s) (φ := φ) p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n (sum_lo_sq_times n k τ l)) := by
      intro l
      rw [← map_mul, witt_poly_agrees_on_inl]
      refine TruncatedWittVector.ext fun m => ?_
      rw [WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.map_coeff]
      have hm : (teichm_ller_lift p (fun _ : ι => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) l).coeff m = X ⟨(l, (m : ℕ)), m.isLt⟩ := by
        simp [teichm_ller_lift, m.isLt]
      rw [hm, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, witt_algebra_map, ev]
      exact aeval_X _ _
    calc WittVector.truncate n (WittVector.map (witt_algebra_map (s := s) (φ := φ) p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n k τ).toRingHom
          (aeval_witt_hom p n ρ i))
        = aeval (fun l => WittVector.truncate n (modified_weight_function_witt_vector_weight_filtration (s := s) (φ := φ) p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n (Sum.inl l)) *
            WittVector.truncate n (witt_frobenius_correction_poly (s := s) (φ := φ) p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n (sum_lo_sq_times n k τ l))) (ρ i) := by
          rw [show aeval_witt_hom p n ρ i = aeval (teichm_ller_lift p (fun _ : ι => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (ρ i) from rfl,
            ring_hom_commutes_with_aeval_adic_valuation_main_theorems, ring_hom_commutes_with_aeval_adic_valuation_main_theorems]
          simp only [Function.comp_def, h_sum_elim_eq_2]
      _ = WittVector.truncate n (witt_frobenius_correction_poly (s := s) (φ := φ) p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n (max_poly_weight (sum_lo_sq_times n k τ) (ρ i))) *
            aeval (⇑(WittVector.truncate n) ∘ modified_weight_function_witt_vector_weight_filtration (s := s) (φ := φ) p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n)
              (hom (s := s) (sum_lo_sq_times n k τ) (max_poly_weight (sum_lo_sq_times n k τ) (ρ i)) (ρ i)) :=
          aeval_scaling_factorization (sum_lo_sq_times n k τ) (ρ i) (⇑(WittVector.truncate n) ∘ modified_weight_function_witt_vector_weight_filtration p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n)
            (fun ceil_t_pow => WittVector.truncate n (witt_frobenius_correction_poly p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n ceil_t_pow))
            (fun ceil_t_pow => by
              simp only [Function.comp_apply, witt_poly_at_twisted_zeta_equals_one_plus_frobenius]
              exact witt_truncate_product_power_identity p n hn ceil_t_pow)
      _ = _ := by rw [map_mul, ring_hom_commutes_with_aeval_adic_valuation_main_theorems]
  · have h1 : ∀ m, 0 < m → (1 : WittVector p (computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : index_type_v1 ι φ s => n))).coeff m = 0 := by
      intro m h
      first
        | exact WittVector.one_coeff_eq_of_pos m h
        | exact WittVector.one_coeff_eq_of_pos p _ m h
        | exact WittVector.one_coeff_eq_of_pos _ _ m h
    have hd : ∀ m, (1 : WittVector p (computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : index_type_v1 ι φ s => n))).coeff m = 0 ∨
        (witt_vector_indeterminate (ι := ι) (φ := φ) (s := s) p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n).coeff m = 0 := by
      intro m
      rcases Nat.eq_zero_or_pos m with rfl | h
      · exact Or.inr (witt_frobenius_zeroth_coeff_zero p _ n)
      · exact Or.inl (h1 m h)
    have is_unit_preserved_under_ring_map : ∀ l : index_type_v1 ι φ s, WittVector.map (specialized_aeval (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n hn).toRingHom
        (teichm_ller_lift p (fun _ : index_type_v1 ι φ s => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) l) = modified_weight_function_witt_vector_weight_filtration p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n l := by
      intro l
      rcases l with l | (v | q)
      · rw [witt_poly_agrees_on_inl]
        refine WittVector.ext fun m => ?_
        rw [WittVector.map_coeff, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
        simp only [teichm_ller_lift, WittVector.coeff_mk]
        by_cases hm : m < n
        · rw [dif_pos hm]
          exact witt_poly_at_other_variable_is_identity _ n hn _ (fun h => by
            have := congrArg (fun v : tree_node_tree_pullback_submodule (fun _ : index_type_v1 ι φ s => n) => v.1.1) h
            simp [zero_label, constant_degree_element] at this)
        · rw [dif_neg hm, map_zero]
      · cases v
        change _ = 1 + witt_vector_indeterminate p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n
        refine WittVector.ext fun m => ?_
        rw [WittVector.map_coeff, WittVector.coeff_add_of_disjoint (h := hd), AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
        simp only [teichm_ller_lift, witt_vector_indeterminate, WittVector.coeff_mk]
        rcases Nat.eq_zero_or_pos m with rfl | hm0
        · rw [dif_pos hn, WittVector.one_coeff_zero, dif_neg (by omega), add_zero]
          exact witt_poly_at_constant_bound_variable_is_one _ n hn
        · rw [h1 m hm0, zero_add]
          by_cases hm : m < n
          · rw [dif_pos hm, dif_pos ⟨hm0, hm⟩]
            exact witt_poly_at_other_variable_is_identity _ n hn _ (fun h => by
              have := congrArg (fun v : tree_node_tree_pullback_submodule (fun _ : index_type_v1 ι φ s => n) => v.1.2) h
              simp [constant_degree_element] at this
              omega)
          · rw [dif_neg hm, dif_neg (by omega), map_zero]
      · rw [witt_poly_agrees_on_inr_inr]
        refine WittVector.ext fun m => ?_
        rw [WittVector.map_coeff, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
        simp only [teichm_ller_lift, WittVector.coeff_mk]
        by_cases hm : m < n
        · rw [dif_pos hm]
          exact witt_poly_at_other_variable_is_identity _ n hn _ (fun h => by
            have := congrArg (fun v : tree_node_tree_pullback_submodule (fun _ : index_type_v1 ι φ s => n) => v.1.1) h
            simp [zero_label, constant_degree_element] at this)
        · rw [dif_neg hm, map_zero]
    have hr : combined_aeval_witt (s := s) p n k τ ρ u (Sum.inl i) = aeval (teichm_ller_lift p (fun _ : index_type_v1 ι φ s => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))
        (hom (s := s) (sum_lo_sq_times n k τ) (max_poly_weight (sum_lo_sq_times n k τ) (ρ i)) (ρ i)) := rfl
    have hc : specialized_aeval (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n hn ((aeval (teichm_ller_lift p (fun _ : index_type_v1 ι φ s => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))
        (hom (s := s) (sum_lo_sq_times n k τ) (max_poly_weight (sum_lo_sq_times n k τ) (ρ i)) (ρ i))).coeff j) =
        (WittVector.map (specialized_aeval (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n hn).toRingHom (aeval (teichm_ller_lift p (fun _ : index_type_v1 ι φ s => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))
          (hom (s := s) (sum_lo_sq_times n k τ) (max_poly_weight (sum_lo_sq_times n k τ) (ρ i)) (ρ i)))).coeff j :=
      (WittVector.map_coeff _ _ _).symm
    rw [hr, hc, ring_hom_commutes_with_aeval_adic_valuation_main_theorems]
    simp only [Function.comp_def, is_unit_preserved_under_ring_map]

end bounded_height_framework.E.diophantine_approximation_main_4
