module
public import Proofs.specialization_height_bound_2

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.height_bound_specialization.weak_weight_structure
open diophantine_approximation_height_bounds MvPolynomial

section Value
variable {K F : Type} [Field K] [Field F] (z : valuation_data_diophantine_approximation_framework_2 K F)

theorem maps_to_val_eq {y : K} (h : y ∈ z.A) : z.val y = z.φ ⟨y, h⟩ := dif_pos h

theorem valuation_zero_height_bound_algebraic_independence : z.val 0 = 0 := by rw [maps_to_val_eq z (zero_mem _)]; exact map_zero z.φ

theorem valuation_one_height_bound_algebraic_independence : z.val 1 = 1 := by rw [maps_to_val_eq z (one_mem _)]; exact map_one z.φ

theorem valuation_additive_height_bound_algebraic_independence {a b : K} (ha : a ∈ z.A) (hb : b ∈ z.A) : z.val (a + b) = z.val a + z.val b := by
  rw [maps_to_val_eq z ha, maps_to_val_eq z hb, maps_to_val_eq z (add_mem ha hb), ← map_add]; rfl

theorem valuation_multiplicative_height_bound_algebraic_independence {a b : K} (ha : a ∈ z.A) (hb : b ∈ z.A) : z.val (a * b) = z.val a * z.val b := by
  rw [maps_to_val_eq z ha, maps_to_val_eq z hb, maps_to_val_eq z (mul_mem ha hb), ← map_mul]; rfl

theorem valuation_preserves_power {a : K} (ha : a ∈ z.A) (n : ℕ) : z.val (a ^ n) = z.val a ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, valuation_one_height_bound_algebraic_independence]
  | succ n ih => rw [pow_succ, pow_succ, valuation_multiplicative_height_bound_algebraic_independence z (pow_mem ha n) ha, ih]

theorem val_nat (n : ℕ) : z.val (n : K) = n := by
  induction n with
  | zero => rw [Nat.cast_zero, Nat.cast_zero, valuation_zero_height_bound_algebraic_independence]
  | succ n ih => rw [Nat.cast_succ, Nat.cast_succ, valuation_additive_height_bound_algebraic_independence z (natCast_mem _ n) (one_mem _), ih, valuation_one_height_bound_algebraic_independence]

theorem valuation_sum_mem_and_additive {ι : Type} (s : Finset ι) (g : ι → K) (h : ∀ i, g i ∈ z.A) :
    z.val (∑ i ∈ s, g i) = ∑ i ∈ s, z.val (g i) := by
  classical
  refine Finset.induction_on s ?_ ?_
  · rw [Finset.sum_empty, Finset.sum_empty, valuation_zero_height_bound_algebraic_independence]
  · intro a s ha ih
    rw [Finset.sum_insert ha, Finset.sum_insert ha, valuation_additive_height_bound_algebraic_independence z (h a) (sum_mem fun i _ => h i), ih]

theorem valuation_preserves_finset_prod {ι : Type} (s : Finset ι) (g : ι → K) (h : ∀ i, g i ∈ z.A) :
    z.val (∏ i ∈ s, g i) = ∏ i ∈ s, z.val (g i) := by
  classical
  refine Finset.induction_on s ?_ ?_
  · rw [Finset.prod_empty, Finset.prod_empty, valuation_one_height_bound_algebraic_independence]
  · intro a s ha ih
    rw [Finset.prod_insert ha, Finset.prod_insert ha, valuation_multiplicative_height_bound_algebraic_independence z (h a) (prod_mem fun i _ => h i), ih]

theorem ultrafilter_val_inv {a : K} (ha : a ∈ z.A) (ha' : a⁻¹ ∈ z.A) (h0 : a ≠ 0) :
    z.val a⁻¹ = (z.val a)⁻¹ ∧ z.val a ≠ 0 := by
  have h : z.val a * z.val a⁻¹ = 1 := by rw [← valuation_multiplicative_height_bound_algebraic_independence z ha ha', mul_inv_cancel₀ h0, valuation_one_height_bound_algebraic_independence]
  exact ⟨(inv_eq_of_mul_eq_one_right h).symm, left_ne_zero_of_mul_eq_one h⟩

theorem valuation_aeval_mem_and_commutes {σ : Type} (ξ : σ → K) (hξ : ∀ i, ξ i ∈ z.A) (p : MvPolynomial σ ℤ) :
    aeval ξ p ∈ z.A ∧ z.val (aeval ξ p) = aeval (fun i => z.val (ξ i)) p := by
  let xi_in_closure : σ → z.A := fun i => ⟨ξ i, hξ i⟩
  have h1 : aeval ξ p = z.A.subtype (aeval xi_in_closure p) := by
    simp only [aeval_def]
    rw [eval₂_comp_left, RingHom.ext_int (z.A.subtype.comp (algebraMap ℤ z.A)) (algebraMap ℤ K)]
    rfl
  have hmem : aeval ξ p ∈ z.A := by rw [h1]; exact (aeval xi_in_closure p).2
  refine ⟨hmem, ?_⟩
  have h2 : (⟨aeval ξ p, hmem⟩ : z.A) = aeval xi_in_closure p := Subtype.ext h1
  have h3 : (⇑z.φ ∘ xi_in_closure) = fun i => z.val (ξ i) := funext fun i => (maps_to_val_eq z (hξ i)).symm
  rw [maps_to_val_eq z hmem, h2]
  simp only [aeval_def]
  rw [eval₂_comp_left, RingHom.ext_int (z.φ.comp (algebraMap ℤ z.A)) (algebraMap ℤ F), h3]

end Value

section Cover
variable (P : Pair) {F : Type} [Field F] (z : valuation_data_diophantine_approximation_framework_2 P.K F)

theorem valuation_preserves_scaled_aeval (hx : ∀ b, P.x b ∈ z.A) (hxi : ∀ b, (P.x b)⁻¹ ∈ z.A) (b : Fin (P.M + 1))
    (p : MvPolynomial (Fin (P.M + 1)) ℤ) :
    eval_ratio_polynomial P b p ∈ z.A ∧ z.val (eval_ratio_polynomial P b p) = aeval (fun i => z.val (P.x i) / z.val (P.x b)) p := by
  have hξ : ∀ i, P.x i / P.x b ∈ z.A := fun i => by rw [div_eq_mul_inv]; exact mul_mem (hx i) (hxi b)
  obtain ⟨h1, h2⟩ := valuation_aeval_mem_and_commutes z _ hξ p
  refine ⟨h1, ?_⟩
  have h3 : (fun i => z.val (P.x i / P.x b)) = fun i => z.val (P.x i) / z.val (P.x b) := by
    funext i
    rw [div_eq_mul_inv (P.x i), valuation_multiplicative_height_bound_algebraic_independence z (hx i) (hxi b), (ultrafilter_val_inv z (hx b) (hxi b) (P.x_ne b)).1,
      div_eq_mul_inv (z.val (P.x i))]
  rw [eval_ratio_polynomial, h2, h3]

theorem denominator_sum_formula {m k N : ℕ} {f : Fin N → P.K} (C : auxiliary_decomposition_data_height_bound_specialization P m k f) (hx : ∀ b, P.x b ∈ z.A)
    (hxi : ∀ b, (P.x b)⁻¹ ∈ z.A) (b : Fin (P.M + 1)) :
    ∑ t with C.adjoin_subalgebra t = b, aeval (fun i => z.val (P.x i) / z.val (P.x b)) (C.r t * C.s t) = (C.den : F) := by
  rw [← val_nat z C.den, ← C.partition b,
    valuation_sum_mem_and_additive z _ (fun t => eval_ratio_polynomial P b (C.r t * C.s t)) fun t => (valuation_preserves_scaled_aeval P z hx hxi b _).1]
  exact Finset.sum_congr rfl fun t _ => ((valuation_preserves_scaled_aeval P z hx hxi b _).2).symm

theorem scaled_s_times_f_decomposition {m k N : ℕ} {f : Fin N → P.K} (C : auxiliary_decomposition_data_height_bound_specialization P m k f) (hx : ∀ b, P.x b ∈ z.A)
    (hxi : ∀ b, (P.x b)⁻¹ ∈ z.A) (hf : ∀ i, f i ∈ z.A) (left_kernel_of_one_minus_eps : ∀ t a l, P.determinant_ratio (C.u t a l) ∈ z.A)
    (t : Fin C.finsupp_from_box) (i : Fin N) :
    aeval (fun j => z.val (P.x j) / z.val (P.x (C.adjoin_subalgebra t))) (C.s t) *
        (z.val (f i) / z.val (P.x (C.adjoin_subalgebra t)) ^ k) =
      ∑ a, aeval (fun j => z.val (P.x j) / z.val (P.x (C.adjoin_subalgebra t))) (C.c t i a) *
        ∏ l, z.val (P.determinant_ratio (C.u t a l)) := by
  have he : f i / P.x (C.adjoin_subalgebra t) ^ k = f i * (P.x (C.adjoin_subalgebra t))⁻¹ ^ k := by rw [inv_pow, div_eq_mul_inv]
  have hm : f i / P.x (C.adjoin_subalgebra t) ^ k ∈ z.A := by rw [he]; exact mul_mem (hf i) (pow_mem (hxi _) k)
  have hL : z.val (eval_ratio_polynomial P (C.adjoin_subalgebra t) (C.s t) * (f i / P.x (C.adjoin_subalgebra t) ^ k)) =
      aeval (fun j => z.val (P.x j) / z.val (P.x (C.adjoin_subalgebra t))) (C.s t) *
        (z.val (f i) / z.val (P.x (C.adjoin_subalgebra t)) ^ k) := by
    rw [valuation_multiplicative_height_bound_algebraic_independence z (valuation_preserves_scaled_aeval P z hx hxi _ _).1 hm, (valuation_preserves_scaled_aeval P z hx hxi _ _).2, he,
      valuation_multiplicative_height_bound_algebraic_independence z (hf i) (pow_mem (hxi _) k), valuation_preserves_power z (hxi _), (ultrafilter_val_inv z (hx _) (hxi _) (P.x_ne _)).1,
      div_eq_mul_inv (z.val (f i)), inv_pow]
  have hR : z.val (∑ a, eval_ratio_polynomial P (C.adjoin_subalgebra t) (C.c t i a) * ∏ l, P.determinant_ratio (C.u t a l)) =
      ∑ a, aeval (fun j => z.val (P.x j) / z.val (P.x (C.adjoin_subalgebra t))) (C.c t i a) *
        ∏ l, z.val (P.determinant_ratio (C.u t a l)) := by
    rw [valuation_sum_mem_and_additive z _ (fun a => eval_ratio_polynomial P (C.adjoin_subalgebra t) (C.c t i a) * ∏ l, P.determinant_ratio (C.u t a l))
      fun a => mul_mem (valuation_preserves_scaled_aeval P z hx hxi _ _).1 (prod_mem fun l _ => left_kernel_of_one_minus_eps t a l)]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [valuation_multiplicative_height_bound_algebraic_independence z (valuation_preserves_scaled_aeval P z hx hxi _ _).1 (prod_mem fun l _ => left_kernel_of_one_minus_eps t a l), (valuation_preserves_scaled_aeval P z hx hxi _ _).2,
      valuation_preserves_finset_prod z _ _ fun l => left_kernel_of_one_minus_eps t a l]
  rw [← hL, ← hR, C.expand t i]

theorem scaled_u_entry_nonvanishing_and_representability {m k N : ℕ} {f : Fin N → P.K} (C : auxiliary_decomposition_data_height_bound_specialization P m k f) (hx : ∀ b, P.x b ∈ z.A)
    (hxi : ∀ b, (P.x b)⁻¹ ∈ z.A) (hu : ∀ t a l i, C.u t a l i ∈ z.A) (hui : ∀ t a l i, (C.u t a l i)⁻¹ ∈ z.A)
    (t : Fin C.finsupp_from_box) (a : Fin C.pseudo_rank_sum) (l : Fin m) (i : Fin P.n) (j : Fin P.r) :
    z.val (C.u t a l i) ≠ 0 ∧ ∃ (n : ℕ) (p p' : MvPolynomial (Fin (P.M + 1)) ℤ),
      aeval (fun j => z.val (P.x j) / z.val (P.x (C.adjoin_subalgebra t))) (C.s t) *
          aeval (fun j => z.val (P.x j) / z.val (P.x (C.adjoin_subalgebra t))) (P.g j) ^ n * z.val (C.u t a l i) =
        aeval (fun j => z.val (P.x j) / z.val (P.x (C.adjoin_subalgebra t))) p ∧
      aeval (fun j => z.val (P.x j) / z.val (P.x (C.adjoin_subalgebra t))) (C.s t) *
          aeval (fun j => z.val (P.x j) / z.val (P.x (C.adjoin_subalgebra t))) (P.g j) ^ n * (z.val (C.u t a l i))⁻¹ =
        aeval (fun j => z.val (P.x j) / z.val (P.x (C.adjoin_subalgebra t))) p' := by
  obtain ⟨hu0, hj⟩ := C.unit t a l i
  obtain ⟨n, p, p', e1, e2⟩ := hj j
  have boolean_component_weight := ultrafilter_val_inv z (hu t a l i) (hui t a l i) hu0
  refine ⟨boolean_component_weight.2, n, p, p', ?_, ?_⟩
  · have h := congrArg z.val e1
    rw [valuation_multiplicative_height_bound_algebraic_independence z (valuation_preserves_scaled_aeval P z hx hxi _ _).1 (hu t a l i), (valuation_preserves_scaled_aeval P z hx hxi _ _).2,
      (valuation_preserves_scaled_aeval P z hx hxi _ _).2, map_mul, map_pow] at h
    exact h
  · have h := congrArg z.val e2
    rw [valuation_multiplicative_height_bound_algebraic_independence z (valuation_preserves_scaled_aeval P z hx hxi _ _).1 (hui t a l i), (valuation_preserves_scaled_aeval P z hx hxi _ _).2,
      (valuation_preserves_scaled_aeval P z hx hxi _ _).2, map_mul, map_pow, boolean_component_weight.1] at h
    exact h

end Cover

end bounded_height_framework.V.height_bound_specialization.weak_weight_structure
