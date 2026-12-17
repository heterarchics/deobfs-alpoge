import Proofs.bounded_weight_finset

open scoped BigOperators
noncomputable section

namespace multivariate_polynomial_homogeneous.witt_vector_filtered_ring

open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

private theorem ev_teichmuller_scalar_pullout {ι : Type} {dep : ι → ℕ} {S : Type} [CommRing S]
    [Algebra K S] (c : S) (y : witt_vector_family p ι S) (I : grid_index_type dep) :
    ev K dep (fun l => WittVector.teichmuller p c * y l) (monomial I 1) =
      c ^ weight_of_element p I * ev K dep y (monomial I 1) := by
  simp only [ev, aeval_monomial, map_one, one_mul, valuation_weight_filtration.teichmuller_times_witt_coeff, mul_pow, Finsupp.prod,
    Finset.prod_mul_distrib]
  rw [weight_of_element, Finsupp.weight_apply, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum]
  congr 1
  exact Finset.prod_congr rfl fun v _ => by rw [← pow_mul, smul_eq_mul, mul_comm]

private theorem witt_eval_commutes_with_map_witt_vector_filtered_ring {S S' : Type} [CommRing S] [Algebra K S] [CommRing S'] [Algebra K S']
    (φ : S →ₐ[K] S') {γ : Type} (z : γ → WittVector p S) (P : MvPolynomial γ (WittVector p K)) :
    number_field_height_closure.witt_eval_hom_number_field_height_closure p K (fun a => WittVector.map (φ : S →+* S') (z a)) P =
      WittVector.map (φ : S →+* S') (number_field_height_closure.witt_eval_hom_number_field_height_closure p K z P) := by
  have h : number_field_height_closure.witt_eval_hom_number_field_height_closure p K (fun a => WittVector.map (φ : S →+* S') (z a)) =
      (WittVector.map (φ : S →+* S')).comp (number_field_height_closure.witt_eval_hom_number_field_height_closure p K z) := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) (fun i => ?_)
    · ext j
      simp [number_field_height_closure.witt_eval_hom_number_field_height_closure, WittVector.map_coeff]
    · simp [number_field_height_closure.witt_eval_hom_number_field_height_closure]
  exact RingHom.congr_fun h P

private theorem coeff_product_teichmuller_approximation {S : Type} [CommRing S] [CharP S p] {n j : ℕ}
    (hj : j < n) (η D : WittVector p S) :
    (η * (D * witt_frobenius_factor n D)).coeff j =
      (η * WittVector.teichmuller p (D.coeff 0) ^ n).coeff j := by
  have h := congrArg (fun Z => (Z : TruncatedWittVector p n S).coeff ⟨j, hj⟩)
    (congrArg (WittVector.truncate n η * ·) (truncate_frobenius_factor n D))
  simpa only [← map_mul, WittVector.coeff_truncate] using h

variable [CharP K p] {n : ℕ} {α β : Type} [Finite α] [Finite β]

omit [CharP K p] in
private theorem vanishing_sum_with_injective_hom {S : Type} [Field S] [Algebra K S]
    [CharP S p] (φ : number_field_height_closure.witt_polynomial_ring K n (α ⊕ β) →ₐ[K] S) (hφ : Function.Injective φ)
    (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) {b : ℕ}
    {A : number_field_height_closure.witt_polynomial_ring K n (α ⊕ β)} (hn : 0 < n) (scaled_eval_bound_2 : number_field_height_closure.witt_poly_invertibility_element p K n
        (β := β) den ≠ 0)
    (hA : A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 b) (hV : number_field_height_closure.witt_divisibility_property p K n den num A) :
    ∑ I ∈ bounded_weight_finset_witt_vector_filtered_ring p (fun _ : α ⊕ β => n) b, D p K I A *
      ((witt_vector_of_denominator p K n (β := β) den).coeff 0 ^ (n * (p ^ (n - 1) * b - weight_of_element p I)) *
        ev K _ (num_den_witt_vector p K n den num) (monomial I 1)) = 0 := by
  classical
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  set ψ : number_field_height_closure.witt_polynomial_ring K n (α ⊕ β) →+* S := (φ : number_field_height_closure.witt_polynomial_ring K n (α ⊕ β) →+* S)
  set multivariate_polynomial_analytic_bounds := witt_vector_of_denominator p K n (β := β) den
  set d₀ := φ (multivariate_polynomial_analytic_bounds.coeff 0)
  have hd₀ : d₀ ≠ 0 := by
    refine fun h => scaled_eval_bound_2 ?_
    have h0 : multivariate_polynomial_analytic_bounds.coeff 0 = 0 := hφ (by rw [map_zero]; exact h)
    change multivariate_polynomial_analytic_bounds.coeff 0 ^ p ^ (n - 1) = 0
    rw [h0, zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)]
  have hU : IsUnit (WittVector.map ψ multivariate_polynomial_analytic_bounds) :=
    WittVector.isUnit_of_coeff_zero_ne_zero _ (by rwa [WittVector.map_coeff])
  let X : witt_vector_family p (α ⊕ β) S := witt_vector_family.map ψ (teichm_ller_lift p _ K)
  let y : β → WittVector p S := fun l =>
    WittVector.map ψ (number_field_height_closure.witt_eval_hom_number_field_height_closure p K (fun a => teichm_ller_lift p _ K (.inl a)) (num l)) * ↑hU.unit⁻¹
  have hy : ∀ l, WittVector.map ψ multivariate_polynomial_analytic_bounds * y l =
      WittVector.map ψ (number_field_height_closure.witt_eval_hom_number_field_height_closure p K (fun a => teichm_ller_lift p _ K (.inl a)) (num l)) := fun l => by
    rw [mul_left_comm, hU.mul_val_inv, mul_one]
  let η : witt_vector_family p (α ⊕ β) S := Sum.elim 0 fun l => y l - X (.inr l)
  have hxl : (X + η) ∘ Sum.inl = fun a => WittVector.map ψ (teichm_ller_lift p _ K (.inl a)) := by
    funext a
    simp [η, X, witt_vector_family.map]
  have hden : number_field_height_closure.witt_eval_hom_number_field_height_closure p K ((X + η) ∘ Sum.inl) den = WittVector.map ψ multivariate_polynomial_analytic_bounds := by
    rw [hxl, witt_eval_commutes_with_map_witt_vector_filtered_ring]
    rfl
  have h_homogeneous_in_set : ev K _ (X + η) A = 0 :=
    hV S (X + η) (by rwa [hden, WittVector.map_coeff]) fun l => by
      rw [hden, hxl, witt_eval_commutes_with_map_witt_vector_filtered_ring, ← hy l]
      simp [η]
  have h_coeff_bound_15 : ∀ I : grid_index_type fun _ : α ⊕ β => n, φ (ev K _ (num_den_witt_vector p K n den num) (monomial I 1)) =
      (d₀ ^ n) ^ weight_of_element p I * ev K _ η (monomial I 1) := fun I => by
    rw [ev_map_commute, ← ev_teichmuller_scalar_pullout]
    congr 1
    refine ev_witt_truncation_invariant fun l => TruncatedWittVector.ext fun i => ?_
    rw [WittVector.coeff_truncate, WittVector.coeff_truncate]
    rcases l with a | l
    · simp [num_den_witt_vector, witt_vector_family.map, η]
    · have key : witt_vector_family.map ψ (num_den_witt_vector p K n den num) (.inr l) =
          (y l - X (.inr l)) * (WittVector.map ψ multivariate_polynomial_analytic_bounds * witt_frobenius_factor n (WittVector.map ψ multivariate_polynomial_analytic_bounds)) := by
        simp only [witt_vector_family.map, num_den_witt_vector, Sum.elim_inr, number_field_height_closure.witt_poly_element, map_mul, map_neg,
            map_sub,
          frobenius_factor_map, ← hy l, X, multivariate_polynomial_analytic_bounds, witt_vector_of_denominator]
        ring
      rw [key, coeff_product_teichmuller_approximation i.2, ← map_pow, mul_comm, valuation_weight_filtration.teichmuller_times_witt_coeff,
        WittVector.map_coeff, valuation_weight_filtration.teichmuller_times_witt_coeff]
      rfl
  have hsupp : (frobenius_composition p _ K A).support ⊆ bounded_weight_finset_witt_vector_filtered_ring p (fun _ : α ⊕ β => n) b := by
    refine fun I hI => mem_bounded_weight_iff.2 ?_
    by_contra! hlt
    obtain ⟨a, ha⟩ := MvPolynomial.ne_zero_iff.mp (mem_support_iff.mp hI)
    have h1 := mem_closed_sublevel_iff.1 (derivative_mem_valuation_set_graded_ideal_witt_constructions_2 I hA) a (mem_support_iff.mpr ha)
    linarith [finsupp_nonneg_degree_nonneg (p := p) (ω := (1 : α ⊕ β → ℝ)) (fun _ => zero_le_one) a]
  apply hφ
  rw [map_zero, map_sum]
  calc _ = ∑ I ∈ bounded_weight_finset_witt_vector_filtered_ring p (fun _ : α ⊕ β => n) b,
          d₀ ^ (n * (p ^ (n - 1) * b)) * (ev K _ X (D p K I A) * ev K _ η (monomial I 1)) := by
        refine Finset.sum_congr rfl fun I hI => ?_
        have hw := weight_bound_by_norm hn (mem_bounded_weight_iff.1 hI)
        rw [map_mul, map_mul, map_pow, h_coeff_bound_15 I, show φ (D p K I A) = ev K _ X (D p K I A) by
          simpa only [ev_teichmuller_id] using ev_map_commute φ (teichm_ller_lift p (fun _ : α ⊕ β => n) K) (D p K I A)]
        rw [← Nat.sub_add_cancel hw, mul_add, pow_add, Nat.add_sub_cancel, ← pow_mul]
        ring
    _ = d₀ ^ (n * (p ^ (n - 1) * b)) * ev K _ (X + η) A := by
        rw [← Finset.mul_sum, truncated_binomial_matrix X η A hsupp]
    _ = 0 := by rw [h_homogeneous_in_set, mul_zero]

theorem vanishing_sum_general (den : MvPolynomial α (WittVector p K))
    (num : β → MvPolynomial α (WittVector p K)) {b : ℕ} {A : number_field_height_closure.witt_polynomial_ring K n (α ⊕ β)} (hn
        : 0 < n)
    (scaled_eval_bound_2 : number_field_height_closure.witt_poly_invertibility_element p K n (β := β) den ≠ 0) (hA : A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 b)
    (hV : number_field_height_closure.witt_divisibility_property p K n den num A) :
    ∑ I ∈ bounded_weight_finset_witt_vector_filtered_ring p (fun _ : α ⊕ β => n) b, D p K I A *
      ((witt_vector_of_denominator p K n (β := β) den).coeff 0 ^ (n * (p ^ (n - 1) * b - weight_of_element p I)) *
        ev K _ (num_den_witt_vector p K n den num) (monomial I 1)) = 0 := by
  let S := FractionRing (number_field_height_closure.witt_polynomial_ring K n (α ⊕ β))
  have : CharP S p := charP_of_injective_algebraMap (algebraMap K S).injective p
  exact vanishing_sum_with_injective_hom (IsScalarTower.toAlgHom K _ S)
    (IsFractionRing.injective _ _) den num hn scaled_eval_bound_2 hA hV

end multivariate_polynomial_homogeneous.witt_vector_filtered_ring
