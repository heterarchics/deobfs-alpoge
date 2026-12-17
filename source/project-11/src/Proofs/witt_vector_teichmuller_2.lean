import Proofs.witt_vector_binomial_series

open scoped BigOperators
noncomputable section
namespace multivariate_polynomial_homogeneous.witt_vector_weight_filtrations
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

variable {ι κ φ : Type} {s : ℕ} {p : ℕ} [Fact p.Prime]
  {n : ℕ} (k : ℕ) (τ : ι → ℝ) (ρ : κ → MvPolynomial ι ℤ)

private theorem ring_hom_commutes_with_aeval_bounds_group {A B σ : Type*} [CommRing A] [CommRing B] (g : A →+* B)
    (x : σ → A) (P : MvPolynomial σ ℤ) : g (aeval x P) = aeval (g ∘ x) P :=
  comp_aeval_apply x g.toIntAlgHom P

private theorem alternating_binomial_identity_bounds_group (m i : ℕ) :
    (-1 : ℤ) ^ (i + 1) * ((m + 1 + (i + 1) - 1).choose (i + 1) : ℤ) +
        (-1) ^ i * ((m + 1 + i - 1).choose i : ℤ) =
      (-1) ^ (i + 1) * ((m + (i + 1) - 1).choose (i + 1) : ℤ) := by
  rw [show m + 1 + (i + 1) - 1 = m + i + 1 by omega, show m + 1 + i - 1 = m + i by omega,
    show m + (i + 1) - 1 = m + i by omega, Nat.choose_succ_succ, pow_succ]
  push_cast
  ring

private theorem nilpotent_polynomial_shift_identity {R : Type*} [CommRing R] (x : R) (d : ℕ)
    (hx : x ^ (d + 1) = 0) (a b : ℕ → ℤ) (h0 : a 0 = b 0) (h : ∀ i, a (i + 1) + a i = b (i + 1)) :
    (∑ i ∈ Finset.range (d + 1), (a i : R) * x ^ i) * (1 + x) =
      ∑ i ∈ Finset.range (d + 1), (b i : R) * x ^ i := by
  have e : (∑ i ∈ Finset.range (d + 1), (a i : R) * x ^ i) * x =
      ∑ i ∈ Finset.range d, (a i : R) * x ^ (i + 1) := by
    rw [Finset.sum_mul, Finset.sum_range_succ, mul_assoc, ← pow_succ, hx, mul_zero, add_zero]
    exact Finset.sum_congr rfl fun i _ => by rw [mul_assoc, ← pow_succ]
  rw [mul_add, mul_one, e, Finset.sum_range_succ' (fun i => (a i : R) * x ^ i),
    Finset.sum_range_succ' (fun i => (b i : R) * x ^ i), ← h0]
  simp only [← h, Int.cast_add, add_mul, Finset.sum_add_distrib]
  ring

private theorem witt_vector_power_vanishing {S : Type*} [CommRing S] [CharP S p] (x : WittVector p S)
    (hx : x.coeff 0 = 0) (m : ℕ) : ∀ j < m, (x ^ m).coeff j = 0 := by
  induction m with
  | zero => intro j hj; omega
  | succ m ih =>
    intro j hj
    have e : x = (⇑(WittVector.verschiebung (p := p) (R := S)))^[1] (x.shift 1) :=
      WittVector.eq_iterate_verschiebung fun i hi => by
        obtain rfl : i = 0 := by omega
        exact hx
    rw [pow_succ, WittVector.eq_iterate_verschiebung ih, e, WittVector.iterate_verschiebung_mul]
    exact WittVector.iterate_verschiebung_coeff_eq_zero _ hj

omit [Fact p.Prime] in
private theorem teichmuller_coeff_zero_vanishes (K : Type) [CommRing K] :
    (witt_vector_x_generator (ι := ι) (φ := φ) (s := s) p K n).coeff 0 = 0 := by
  simp [witt_vector_x_generator]

private theorem truncate_inverse_mod_p_n (hn : 0 < n) (m : ℕ) :
    WittVector.truncate n (witt_vector_binomial_series (ι := ι) (φ := φ) (s := s) p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n m) *
      WittVector.truncate n (1 + witt_vector_x_generator (ι := ι) (φ := φ) (s := s) p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n) ^ m =
        1 := by
  obtain ⟨d, rfl⟩ : ∃ d, n = d + 1 := ⟨n - 1, by omega⟩
  set N := WittVector.truncate (d + 1)
    (witt_vector_x_generator (ι := ι) (φ := φ) (s := s) p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (d + 1)) with hN
  have valuation_bound_submodule_2 : N ^ (d + 1) = 0 := by
    rw [hN, ← map_pow]
    refine TruncatedWittVector.ext fun i => ?_
    rw [WittVector.coeff_truncate, witt_vector_power_vanishing _ (teichmuller_coeff_zero_vanishes _) (d + 1) i i.isLt]
    simp
  have hB : ∀ m, WittVector.truncate (d + 1)
      (witt_vector_binomial_series (ι := ι) (φ := φ) (s := s) p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (d + 1) m) =
      ∑ i ∈ Finset.range (d + 1),
        (((-1 : ℤ) ^ i * ((m + i - 1).choose i : ℤ) : ℤ) : TruncatedWittVector p (d + 1) _) *
          N ^ i := by
    intro m
    rw [witt_vector_binomial_series, map_sum]
    simp only [map_mul, map_intCast, map_pow, hN]
  rw [map_add, map_one, ← hN]
  induction m with
  | zero =>
    rw [hB, pow_zero, mul_one, Finset.sum_range_succ']
    simp
  | succ m ih =>
    rw [hB] at ih ⊢
    have step := nilpotent_polynomial_shift_identity N d valuation_bound_submodule_2
      (fun i => (-1 : ℤ) ^ i * ((m + 1 + i - 1).choose i : ℤ))
      (fun i => (-1 : ℤ) ^ i * ((m + i - 1).choose i : ℤ)) (by simp) (alternating_binomial_identity_bounds_group m)
    beta_reduce at step
    rw [pow_succ, mul_comm ((1 + N) ^ m), ← mul_assoc, step, ih]

private theorem aeval_scalar_factorization {R : Type*} [CommRing R] (w : ι → ℕ)
    (U : MvPolynomial ι ℤ) (x : variable_index_type_bounds_group ι φ s → R) (b : ℕ → R)
    (hb : ∀ m, b m * x zero_marker ^ m = 1) :
    aeval (fun l => x (Sum.inl l) * b (w l)) U =
      b (max_weight w U) * aeval x (homogenize_from_univariate (s := s) w (max_weight w U) U) := by
  classical
  have h1 : x zero_marker * b 1 = 1 := by rw [mul_comm, ← pow_one (x zero_marker), hb]
  have hu : IsUnit (x zero_marker) := IsUnit.of_mul_eq_one _ h1
  conv_lhs => rw [U.as_sum]
  rw [homogenize_from_univariate, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hle : Finsupp.weight w a ≤ max_weight w U :=
    Finset.le_sup (f := fun a => Finsupp.weight w a) ha
  have hL : (a.prod fun i e => b (w i) ^ e) * x zero_marker ^ Finsupp.weight w a = 1 := by
    rw [Finsupp.weight_apply, Finsupp.sum]
    simp only [smul_eq_mul]
    rw [← Finset.prod_pow_eq_pow_sum, Finsupp.prod, ← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ => by rw [mul_comm (a i), pow_mul, ← mul_pow, hb, one_pow]
  have hR : b (max_weight w U) * x zero_marker ^ (max_weight w U - Finsupp.weight w a) *
      x zero_marker ^ Finsupp.weight w a = 1 := by
    rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hle, hb]
  have key : (a.prod fun i e => b (w i) ^ e) =
      b (max_weight w U) * x zero_marker ^ (max_weight w U - Finsupp.weight w a) :=
    (hu.pow _).mul_right_cancel (hL.trans hR.symm)
  rw [monomial_add_single, ← rename_monomial, map_mul, aeval_rename, map_pow, aeval_X,
    aeval_monomial, aeval_monomial]
  simp only [mul_pow, Function.comp_apply]
  rw [Finsupp.prod_mul, key]
  ring

private theorem frobenius_map_on_special_element (K : Type) [Field K] (hn : 0 < n) :
    alg_hom_option_elim (ι := ι) (φ := φ) (s := s) K n hn (X (constant_degree_instance n hn)) = 1 := by
  rw [alg_hom_option_elim, aeval_X, ite_eq_left rfl]

private theorem frobenius_map_fixes_other_elements (K : Type) [Field K] (hn : 0 < n)
    {v : tree_node_tree_pullback_submodule (fun _ : variable_index_type_bounds_group ι φ s => n)} (boolean_component_weight : v ≠ constant_degree_instance n hn) :
    alg_hom_option_elim K n hn (X v) = X v := by
  rw [alg_hom_option_elim, aeval_X, ite_eq_right boolean_component_weight]

private theorem witt_map_coefficient_commute (hn : 0 < n) (l : variable_index_type_bounds_group ι φ s) :
    WittVector.map (alg_hom_option_elim (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n hn).toRingHom
      (teichm_ller_lift p (fun _ : variable_index_type_bounds_group ι φ s => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) l) =
        witt_indexed_family p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n l := by
  have kernel_nonzero : ∀ {l : variable_index_type_bounds_group ι φ s} {m : ℕ} (h : m < n), l ≠ zero_marker ∨ m ≠ 0 →
      (⟨(l, m), h⟩ : tree_node_tree_pullback_submodule (fun _ : variable_index_type_bounds_group ι φ s => n)) ≠ constant_degree_instance n hn := by
    rintro l m h hl he
    simp only [constant_degree_instance, Subtype.mk.injEq, Prod.mk.injEq] at he
    tauto
  have huni : ∀ l, l ≠ zero_marker → WittVector.map (alg_hom_option_elim (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n hn).toRingHom
      (teichm_ller_lift p (fun _ : variable_index_type_bounds_group ι φ s => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) l) =
        teichm_ller_lift p (fun _ : variable_index_type_bounds_group ι φ s => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) l := by
    intro l hl
    refine WittVector.ext fun m => ?_
    rw [WittVector.map_coeff]
    dsimp only [teichm_ller_lift, WittVector.coeff_mk]
    by_cases hm : m < n
    · rw [dite_eq_left hm]
      exact frobenius_map_fixes_other_elements _ hn (kernel_nonzero hm (Or.inl hl))
    · rw [dite_eq_right hm]
      exact map_zero _
  rcases l with l | (_ | q)
  · exact huni _ Sum.inl_ne_inr
  · refine WittVector.ext fun m => ?_
    have hd : ∀ m,
        (1 : WittVector p (computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : variable_index_type_bounds_group ι φ s => n))).coeff m = 0 ∨
        (witt_vector_x_generator (ι := ι) (φ := φ) (s := s) p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n).coeff m = 0 := by
      rintro (_ | m)
      · exact Or.inr (teichmuller_coeff_zero_vanishes _)
      · exact Or.inl (by simp)
    rw [WittVector.map_coeff, show witt_indexed_family p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n (Sum.inr (Sum.inl ())) =
      1 + witt_vector_x_generator p _ n from rfl, WittVector.coeff_add_of_disjoint (h := hd)]
    dsimp only [teichm_ller_lift, witt_vector_x_generator, WittVector.coeff_mk]
    rcases m with _ | m
    · rw [dite_eq_left hn, WittVector.one_coeff_zero, dite_eq_right (by omega), add_zero]
      exact frobenius_map_on_special_element _ hn
    · rw [WittVector.one_coeff_eq_of_pos p _ _ m.succ_pos, zero_add]
      by_cases hm : m + 1 < n
      · rw [dite_eq_left hm, dite_eq_left ⟨m.succ_pos, hm⟩]
        exact frobenius_map_fixes_other_elements _ hn (kernel_nonzero hm (Or.inr m.succ_ne_zero))
      · rw [dite_eq_right hm, dite_eq_right fun h => hm h.2]
        exact map_zero _
  · exact huni _ (by simp [zero_marker])

theorem witt_map_coefficient_formula (i : κ) {j : ℕ} (hj : j < n) :
    (WittVector.map (alg_hom_evaluation_map (s := s) (φ := φ) p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n k τ).toRingHom
        (aeval_witt_polynomial_map p n ρ i)).coeff j =
      (witt_vector_binomial_series p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n (max_weight (ceiling_weighted_value n k τ) (ρ i)) *
        aeval (witt_indexed_family p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n)
          (homogenize_from_univariate (s := s) (ceiling_weighted_value n k τ) (max_weight (ceiling_weighted_value n k τ) (ρ i))
            (ρ i))).coeff j := by
  have hn : 0 < n := by omega
  suffices h : WittVector.truncate n (WittVector.map
      (alg_hom_evaluation_map (s := s) (φ := φ) p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n k τ).toRingHom
        (aeval_witt_polynomial_map p n ρ i)) =
      WittVector.truncate n
        (witt_vector_binomial_series p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n (max_weight (ceiling_weighted_value n k τ) (ρ i)) *
          aeval (witt_indexed_family p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n)
            (homogenize_from_univariate (s := s) (ceiling_weighted_value n k τ) (max_weight (ceiling_weighted_value n k τ) (ρ i))
              (ρ i))) by
    have hc := congrArg (·.coeff ⟨j, hj⟩) h
    rwa [WittVector.coeff_truncate, WittVector.coeff_truncate] at hc
  have hx : ∀ l : ι, WittVector.truncate n (WittVector.map
      (alg_hom_evaluation_map (s := s) (φ := φ) p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n k τ).toRingHom
        (teichm_ller_lift p (fun _ : ι => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) l)) =
      WittVector.truncate n (witt_indexed_family (s := s) (φ := φ) p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n (Sum.inl l)) *
        WittVector.truncate n (witt_vector_binomial_series p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n (ceiling_weighted_value n k τ l)) := by
    intro l
    rw [← map_mul]
    refine TruncatedWittVector.ext fun m => ?_
    rw [WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.map_coeff]
    have hm : (teichm_ller_lift p (fun _ : ι => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) l).coeff m = X ⟨(l, (m : ℕ)), m.isLt⟩ := by
      simp [teichm_ller_lift, m.isLt]
    rw [hm, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, alg_hom_evaluation_map, ev]
    exact aeval_X _ _
  calc _ = aeval (fun l => WittVector.truncate n
          (witt_indexed_family (s := s) (φ := φ) p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n (Sum.inl l)) *
          WittVector.truncate n (witt_vector_binomial_series p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n (ceiling_weighted_value n k τ l)))
          (ρ i) := by
        rw [aeval_witt_polynomial_map, ring_hom_commutes_with_aeval_bounds_group, ring_hom_commutes_with_aeval_bounds_group]
        exact congrArg (fun x => aeval x (ρ i)) (funext hx)
    _ = _ := by
        refine (aeval_scalar_factorization (ceiling_weighted_value n k τ) (ρ i)
          (⇑(WittVector.truncate n) ∘ witt_indexed_family p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n)
          (fun m => WittVector.truncate n (witt_vector_binomial_series p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n m))
          (fun m => truncate_inverse_mod_p_n hn m)).trans ?_
        rw [map_mul, ring_hom_commutes_with_aeval_bounds_group]

theorem frobenius_on_coefficient_of_construction (hn : 0 < n) (u : ℕ → φ → MvPolynomial ι ℤ) (i : κ)
    {j : ℕ} (hj : j < n) :
    alg_hom_option_elim (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n hn ((combined_aeval_map (s := s) p n k τ ρ u (Sum.inl i)).coeff j) =
      (aeval (witt_indexed_family p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n)
        (homogenize_from_univariate (s := s) (ceiling_weighted_value n k τ) (max_weight (ceiling_weighted_value n k τ) (ρ i))
          (ρ i))).coeff j := by
  rw [combined_aeval_map, polynomial_relation_generator]
  refine (WittVector.map_coeff (alg_hom_option_elim (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n hn).toRingHom _ j).symm.trans ?_
  have h : ⇑(WittVector.map (alg_hom_option_elim (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n hn).toRingHom) ∘
      teichm_ller_lift p (fun _ : variable_index_type_bounds_group ι φ s => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) = witt_indexed_family p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n :=
    funext (witt_map_coefficient_commute hn)
  rw [ring_hom_commutes_with_aeval_bounds_group, h]

end multivariate_polynomial_homogeneous.witt_vector_weight_filtrations
