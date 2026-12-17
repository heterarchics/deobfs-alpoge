import Proofs.minkowski_aux_polynomials

noncomputable section
namespace bounded_height_framework_2.algebraic_number_theory_minkowski
open NumberField MvPolynomial

section Norm
variable {F : Type} [Field F] [NumberField F] {r : ℕ} (ℓ : ℝ)

private theorem house_zero_algebraic_number_theory_minkowski_3 : house (0 : F) = 0 := by simp [house]

private theorem house_one_algebraic_number_theory_minkowski_3 : house (1 : F) = 1 := by
  simpa using house_intCast (K := F) 1

private theorem house_neg_algebraic_number_theory_minkowski (x : F) : house (-x) = house x := by simp [house]

private theorem gauss_norm_expansion {η : MvPolynomial (Fin r) F} {s : Finset (Fin r →₀ ℕ)}
    (hs : η.support ⊆ s) :
    house_degree_weighted_sum ℓ η = ∑ μ ∈ s, house (η.coeff μ) * Real.exp (ℓ * μ.degree) := by
  unfold house_degree_weighted_sum
  refine Finset.sum_subset hs fun μ _ hμ => ?_
  rw [notMem_support_iff.mp hμ, house_zero_algebraic_number_theory_minkowski_3, zero_mul]

private theorem house_nonneg_house_function_norm_inequality (η : MvPolynomial (Fin r) F) : 0 ≤ house_degree_weighted_sum ℓ η :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (house_nonneg _) (Real.exp_pos _).le

private theorem house_zero_poly_house_function_norm_inequality : house_degree_weighted_sum ℓ (0 : MvPolynomial (Fin r) F) = 0 := by
  simp [house_degree_weighted_sum]

private theorem gauss_norm_triangle_ineq (η η' : MvPolynomial (Fin r) F) :
    house_degree_weighted_sum ℓ (η + η') ≤ house_degree_weighted_sum ℓ η + house_degree_weighted_sum ℓ η' := by
  classical
  rw [gauss_norm_expansion ℓ (s := η.support ∪ η'.support) support_add,
    gauss_norm_expansion ℓ (s := η.support ∪ η'.support) Finset.subset_union_left,
    gauss_norm_expansion ℓ (s := η.support ∪ η'.support) Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun μ _ => ?_
  rw [show (η + η').coeff μ = η.coeff μ + η'.coeff μ from rfl, ← add_mul]
  exact mul_le_mul_of_nonneg_right (house_add_le _ _) (Real.exp_pos _).le

private theorem house_neg_house_function_polynomial_bounds (η : MvPolynomial (Fin r) F) : house_degree_weighted_sum ℓ (-η) = house_degree_weighted_sum ℓ η := by
  simp [house_degree_weighted_sum, house_neg_algebraic_number_theory_minkowski]

private theorem house_finsum_le {ι : Type} (t : Finset ι) (f : ι → MvPolynomial (Fin r) F) :
    house_degree_weighted_sum ℓ (∑ i ∈ t, f i) ≤ ∑ i ∈ t, house_degree_weighted_sum ℓ (f i) := by
  classical
  refine Finset.induction_on t (by simp [house_zero_poly_house_function_norm_inequality]) ?_
  intro a t ha ih
  rw [Finset.sum_insert ha, Finset.sum_insert ha]
  exact (gauss_norm_triangle_ineq ℓ _ _).trans (add_le_add le_rfl ih)

private theorem house_monomial (μ : Fin r →₀ ℕ) (c : F) :
    house_degree_weighted_sum ℓ (monomial μ c) = house c * Real.exp (ℓ * μ.degree) := by
  classical
  rw [gauss_norm_expansion ℓ (s := {μ}) support_monomial_subset, Finset.sum_singleton, coeff_monomial]
  simp

private theorem house_weight_mul_le_mul (η η' : MvPolynomial (Fin r) F) :
    house_degree_weighted_sum ℓ (η * η') ≤ house_degree_weighted_sum ℓ η * house_degree_weighted_sum ℓ η' := by
  have H_product_rule : η * η' = ∑ μ ∈ η.support, ∑ ν ∈ η'.support,
      monomial (μ + ν) (η.coeff μ * η'.coeff ν) := by
    conv_lhs => rw [η.as_sum, η'.as_sum]
    rw [Finset.sum_mul_sum]
    simp_rw [monomial_mul_monomial]
  calc house_degree_weighted_sum ℓ (η * η')
      ≤ ∑ μ ∈ η.support, ∑ ν ∈ η'.support,
          house_degree_weighted_sum ℓ (monomial (μ + ν) (η.coeff μ * η'.coeff ν)) := by
        rw [H_product_rule]
        exact (house_finsum_le ℓ _ _).trans (Finset.sum_le_sum fun μ _ => house_finsum_le ℓ _ _)
    _ ≤ ∑ μ ∈ η.support, ∑ ν ∈ η'.support,
          house (η.coeff μ) * Real.exp (ℓ * μ.degree) *
            (house (η'.coeff ν) * Real.exp (ℓ * ν.degree)) := by
        refine Finset.sum_le_sum fun μ _ => Finset.sum_le_sum fun ν _ => ?_
        rw [house_monomial, map_add, Nat.cast_add, mul_add, Real.exp_add]
        calc house (η.coeff μ * η'.coeff ν) * (Real.exp (ℓ * μ.degree) * Real.exp (ℓ * ν.degree))
            ≤ house (η.coeff μ) * house (η'.coeff ν) *
                (Real.exp (ℓ * μ.degree) * Real.exp (ℓ * ν.degree)) :=
              mul_le_mul_of_nonneg_right (house_mul_le _ _) (by positivity)
          _ = _ := by ring
    _ = house_degree_weighted_sum ℓ η * house_degree_weighted_sum ℓ η' := by rw [house_degree_weighted_sum, house_degree_weighted_sum, Finset.sum_mul_sum]

private theorem gauss_norm_C (c : F) : house_degree_weighted_sum ℓ (C c : MvPolynomial (Fin r) F) = house c := by
  rw [C_apply, house_monomial]
  simp

private theorem gauss_norm_X (i : Fin r) : house_degree_weighted_sum ℓ (X i : MvPolynomial (Fin r) F) = Real.exp ℓ := by
  change house_degree_weighted_sum ℓ (monomial (Finsupp.single i 1) (1 : F)) = _
  rw [house_monomial, Finsupp.degree_single, house_one_algebraic_number_theory_minkowski_3]
  simp

private theorem gauss_norm_one_algebraic_number_theory_minkowski : house_degree_weighted_sum ℓ (1 : MvPolynomial (Fin r) F) = 1 := by
  rw [← C_1, gauss_norm_C, house_one_algebraic_number_theory_minkowski_3]

private theorem gauss_norm_pow (η : MvPolynomial (Fin r) F) (n : ℕ) :
    house_degree_weighted_sum ℓ (η ^ n) ≤ house_degree_weighted_sum ℓ η ^ n := by
  induction n with
  | zero => simp [gauss_norm_one_algebraic_number_theory_minkowski]
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (house_weight_mul_le_mul ℓ _ _).trans (mul_le_mul_of_nonneg_right ih (house_nonneg_house_function_norm_inequality ℓ _))

private theorem gauss_norm_finset_prod {ι : Type} (t : Finset ι) (f : ι → MvPolynomial (Fin r) F) :
    house_degree_weighted_sum ℓ (∏ i ∈ t, f i) ≤ ∏ i ∈ t, house_degree_weighted_sum ℓ (f i) := by
  classical
  refine Finset.induction_on t (by simp [gauss_norm_one_algebraic_number_theory_minkowski]) ?_
  intro a t ha ih
  rw [Finset.prod_insert ha, Finset.prod_insert ha]
  exact (house_weight_mul_le_mul ℓ _ _).trans (mul_le_mul_of_nonneg_left ih (house_nonneg_house_function_norm_inequality ℓ _))

private theorem aeval_weight_bound {p : MvPolynomial (Fin r) F} {z : Fin r → MvPolynomial (Fin r) F}
    {B ρ : ℝ} (hB : ∀ μ, house (p.coeff μ) ≤ B) (h_delta_bound_7 : 0 ≤ ρ) (rho_cont_diff : ρ ≤ 1)
    (hz : ∀ i, house_degree_weighted_sum ℓ (z i) ≤ ρ) (total_coeff_degree : ∀ μ ∈ p.support, 2 ≤ μ.degree) :
    house_degree_weighted_sum ℓ (aeval z p) ≤ p.support.card * (B * ρ ^ 2) := by
  rw [aeval_def, eval₂_eq', algebraMap_eq]
  refine (house_finsum_le ℓ _ _).trans ?_
  rw [← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun μ hμ => ?_
  refine (house_weight_mul_le_mul ℓ _ _).trans ?_
  rw [gauss_norm_C]
  have H_product_rule : house_degree_weighted_sum ℓ (∏ i, z i ^ μ i) ≤ ρ ^ 2 := by
    refine (gauss_norm_finset_prod ℓ _ _).trans ?_
    calc ∏ i, house_degree_weighted_sum ℓ (z i ^ μ i) ≤ ∏ i, ρ ^ μ i :=
          Finset.prod_le_prod₀ (fun i _ => house_nonneg_house_function_norm_inequality ℓ _) fun i _ =>
            (gauss_norm_pow ℓ _ _).trans (pow_le_pow_left₀ (house_nonneg_house_function_norm_inequality ℓ _) (hz i) _)
      _ = ρ ^ μ.degree := by rw [Finset.prod_pow_eq_pow_sum, Finsupp.degree_eq_sum]
      _ ≤ ρ ^ 2 := pow_le_pow_of_le_one h_delta_bound_7 rho_cont_diff (total_coeff_degree μ hμ)
  exact mul_le_mul (hB μ) H_product_rule (house_nonneg_house_function_norm_inequality ℓ _) ((house_nonneg _).trans (hB μ))

end Norm

private theorem multivariate_polynomial_support_card_bound {R : Type} [CommRing R] {r m : ℕ} {p : MvPolynomial (Fin r) R}
    (hp : p.totalDegree < m) : (p.support.card : ℝ) ≤ (m : ℝ) ^ r := by
  have h : p.support.card ≤ (Fintype.piFinset fun _ : Fin r => Finset.range m).card := by
    refine Finset.card_le_card_of_injOn (fun μ => ⇑μ) (fun μ hμ => ?_)
      (fun μ _ ν _ hμν => DFunLike.coe_injective hμν)
    simp only [Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_range]
    intro i
    have h1 : μ.degree ≤ p.totalDegree := le_totalDegree hμ
    exact (Finsupp.le_degree i μ).trans_lt (h1.trans_lt hp)
  simp only [Fintype.card_piFinset, Finset.card_range, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin] at h
  exact_mod_cast h

section Ideals
variable {F : Type} [Field F] {r : ℕ}

private theorem constant_coeff_zero_in_irrelevant_ideal {p : MvPolynomial (Fin r) F}
    (hp : p ∈ Ideal.span (Set.range X)) : constantCoeff p = 0 := by
  have hle : Ideal.span (Set.range (X : Fin r → MvPolynomial (Fin r) F)) ≤
      RingHom.ker constantCoeff := Ideal.span_le.2 (by rintro _ ⟨j, rfl⟩; simp)
  exact RingHom.mem_ker.1 (hle hp)

private theorem aeval_in_span_of_vars {S : Type} [CommRing S] [Algebra F S] (z : Fin r → S)
    {p : MvPolynomial (Fin r) F} (hp : p ∈ Ideal.span (Set.range X)) :
    aeval z p ∈ Ideal.span (Set.range z) := by
  have h := Ideal.mem_map_of_mem (aeval z) hp
  rw [Ideal.map_span, ← Set.range_comp] at h
  simpa [Function.comp_def] using h

private theorem aeval_diff_in_span_of_diff {S : Type} [CommRing S] [Algebra F S] (u v : Fin r → S)
    (q : MvPolynomial (Fin r) F) : aeval u q - aeval v q ∈ Ideal.span (Set.range (u - v)) := by
  rw [← Ideal.Quotient.eq, ← Ideal.Quotient.mkₐ_eq_mk F, comp_aeval_apply, comp_aeval_apply]
  refine congrArg (fun f => aeval f q) (funext fun i => ?_)
  rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq]
  exact Ideal.subset_span ⟨i, rfl⟩

private theorem aeval_diff_in_product_ideal {S : Type} [CommRing S] [Algebra F S] {I : Ideal S}
    (u v : Fin r → S) (hu : ∀ i, u i ∈ I) (ratio_le_sum_cross : ∀ i, v i ∈ I) {p : MvPolynomial (Fin r) F}
    (hp : p ∈ Ideal.span (Set.range X) ^ 2) :
    aeval u p - aeval v p ∈ I * Ideal.span (Set.range (u - v)) := by
  have hI : ∀ z : Fin r → S, (∀ i, z i ∈ I) → Ideal.span (Set.range z) ≤ I :=
    fun z hz => Ideal.span_le.2 (by rintro _ ⟨i, rfl⟩; exact hz i)
  rw [sq] at hp
  refine Submodule.mul_induction_on
    (C := fun p => aeval u p - aeval v p ∈ I * Ideal.span (Set.range (u - v))) hp
    (fun a ha b hb => ?_) (fun a b ha hb => ?_)
  · have e : aeval u (a * b) - aeval v (a * b) =
        aeval u b * (aeval u a - aeval v a) + aeval v a * (aeval u b - aeval v b) := by
      simp only [map_mul]; ring
    rw [e]
    exact add_mem (Ideal.mul_mem_mul (hI u hu (aeval_in_span_of_vars u hb)) (aeval_diff_in_span_of_diff u v a))
      (Ideal.mul_mem_mul (hI v ratio_le_sum_cross (aeval_in_span_of_vars v ha)) (aeval_diff_in_span_of_diff u v b))
  · simpa only [map_add, add_sub_add_comm] using add_mem ha hb

private theorem coeff_condition_implies_in_irrelevant_ideal_sq {p : MvPolynomial (Fin r) F} (hp : polynomial_truncation_agreement 2 p 0) :
    p ∈ Ideal.span (Set.range (X : Fin r → MvPolynomial (Fin r) F)) ^ 2 := by
  rw [p.as_sum]
  refine Ideal.sum_mem _ fun μ hμ => ?_
  have total_coeff_degree : 2 ≤ μ.degree := by
    by_contra h
    exact (mem_support_iff.mp hμ) (by simpa using hp μ (by omega))
  rw [monomial_eq]
  refine Ideal.mul_mem_left _ _ ?_
  have hmem : μ.prod (fun n e => (X n : MvPolynomial (Fin r) F) ^ e) ∈
      Ideal.span (Set.range (X : Fin r → MvPolynomial (Fin r) F)) ^ μ.degree := by
    rw [Finsupp.degree_apply, ← Finset.prod_pow_eq_pow_sum]
    exact Ideal.prod_mem_prod fun i _ =>
      Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_range_self i)) _
  exact Ideal.pow_le_pow_right total_coeff_degree hmem

private theorem ideal_nakayama_lemma {S : Type} [CommRing S] {K M E : Ideal S} {m : ℕ}
    (h : E ≤ K ⊔ M * E) (hm : M ^ m ≤ K) : E ≤ K := by
  have key : ∀ k : ℕ, E ≤ K ⊔ M ^ k * E := by
    intro k
    induction k with
    | zero => rw [pow_zero, one_mul]; exact le_sup_right
    | succ k ih =>
      have h1 : M * E ≤ M * (K ⊔ M ^ k * E) := Ideal.mul_mono_right ih
      have h2 : M * (K ⊔ M ^ k * E) ≤ K ⊔ M ^ (k + 1) * E := by
        rw [Ideal.mul_sup, pow_succ', mul_assoc]
        exact sup_le_sup_right Ideal.mul_le_right _
      exact h.trans (sup_le le_sup_left (h1.trans h2))
  have h3 : M ^ m * E ≤ K := le_trans Ideal.mul_le_left hm
  exact (key m).trans (sup_le le_rfl h3)

private def coordinate_update_step (i₁ i₂ : Fin r) (α : F) (h : Fin r → MvPolynomial (Fin r) F)
    (z : Fin r → MvPolynomial (Fin r) F) (i : Fin r) : MvPolynomial (Fin r) F :=
  if i = i₁ then C α⁻¹ * (X i₂ + aeval z (h i₂)) else -aeval z (h i)

private def coordinate_update_iterate (i₁ i₂ : Fin r) (α : F) (h : Fin r → MvPolynomial (Fin r) F) :
    ℕ → Fin r → MvPolynomial (Fin r) F
  | 0 => 0
  | k + 1 => coordinate_update_step i₁ i₂ α h (coordinate_update_iterate i₁ i₂ α h k)

variable {i₁ i₂ : Fin r} {α : F} {h : Fin r → MvPolynomial (Fin r) F}

private theorem update_step_in_irrelevant_ideal (hh : ∀ i, h i ∈ Ideal.span (Set.range X) ^ 2)
    {z : Fin r → MvPolynomial (Fin r) F} (hz : ∀ i, z i ∈ Ideal.span (Set.range X)) (i : Fin r) :
    coordinate_update_step i₁ i₂ α h z i ∈ Ideal.span (Set.range X) := by
  have hM : ∀ j, aeval z (h j) ∈ Ideal.span (Set.range (X : Fin r → MvPolynomial (Fin r) F)) :=
    fun j => Ideal.span_le.2 (by rintro _ ⟨k, rfl⟩; exact hz k)
      (aeval_in_span_of_vars z (Ideal.pow_le_self two_ne_zero (hh j)))
  unfold coordinate_update_step
  split_ifs
  · exact Ideal.mul_mem_left _ _ (add_mem (Ideal.subset_span ⟨i₂, rfl⟩) (hM i₂))
  · exact neg_mem (hM i)

private theorem update_step_diff_in_product_ideal (hh : ∀ i, h i ∈ Ideal.span (Set.range X) ^ 2)
    {u v : Fin r → MvPolynomial (Fin r) F} (hu : ∀ i, u i ∈ Ideal.span (Set.range X))
    (ratio_le_sum_cross : ∀ i, v i ∈ Ideal.span (Set.range X)) (i : Fin r) :
    coordinate_update_step i₁ i₂ α h u i - coordinate_update_step i₁ i₂ α h v i ∈
      Ideal.span (Set.range X) * Ideal.span (Set.range (u - v)) := by
  unfold coordinate_update_step
  split_ifs
  · rw [← mul_sub, add_sub_add_left_eq_sub]
    exact Ideal.mul_mem_left _ _ (aeval_diff_in_product_ideal u v hu ratio_le_sum_cross (hh i₂))
  · rw [show -aeval u (h i) - -aeval v (h i) = -(aeval u (h i) - aeval v (h i)) by ring]
    exact neg_mem (aeval_diff_in_product_ideal u v hu ratio_le_sum_cross (hh i))

private theorem iterate_in_irrelevant_ideal (hh : ∀ i, h i ∈ Ideal.span (Set.range X) ^ 2) (k : ℕ) (i : Fin r) :
    coordinate_update_iterate i₁ i₂ α h k i ∈ Ideal.span (Set.range X) := by
  induction k generalizing i with
  | zero => simp [coordinate_update_iterate]
  | succ k ih => exact update_step_in_irrelevant_ideal hh ih i

private theorem iterate_consecutive_diff_in_ideal_pow (hh : ∀ i, h i ∈ Ideal.span (Set.range X) ^ 2) (k : ℕ) :
    ∀ i, coordinate_update_iterate i₁ i₂ α h k i - coordinate_update_iterate i₁ i₂ α h (k + 1) i ∈
      Ideal.span (Set.range X) ^ (k + 1) := by
  induction k with
  | zero =>
    intro i
    simp only [coordinate_update_iterate, Pi.zero_apply, zero_sub, zero_add, pow_one]
    exact neg_mem (update_step_in_irrelevant_ideal hh (fun _ => zero_mem _) i)
  | succ k ih =>
    intro i
    change coordinate_update_step i₁ i₂ α h (coordinate_update_iterate i₁ i₂ α h k) i -
      coordinate_update_step i₁ i₂ α h (coordinate_update_iterate i₁ i₂ α h (k + 1)) i ∈ _
    have h_deformation : Ideal.span (Set.range (coordinate_update_iterate i₁ i₂ α h k - coordinate_update_iterate i₁ i₂ α h (k + 1)))
        ≤ Ideal.span (Set.range X) ^ (k + 1) :=
      Ideal.span_le.2 (by rintro _ ⟨j, rfl⟩; exact ih j)
    rw [pow_succ']
    exact Ideal.mul_mono_right h_deformation
      (update_step_diff_in_product_ideal hh (iterate_in_irrelevant_ideal hh k) (iterate_in_irrelevant_ideal hh (k + 1)) i)

private theorem iterate_coordinate_identity (kernel_nonzero : i₁ ≠ i₂) (hα : α ≠ 0) (k : ℕ) :
    C α * coordinate_update_iterate i₁ i₂ α h (k + 1) i₁ + coordinate_update_iterate i₁ i₂ α h (k + 1) i₂ = X i₂ := by
  change C α * coordinate_update_step i₁ i₂ α h _ i₁ + coordinate_update_step i₁ i₂ α h _ i₂ = X i₂
  simp only [coordinate_update_step, kernel_nonzero.symm, ↓reduceIte]
  rw [← mul_assoc, ← C_mul, mul_inv_cancel₀ hα, C_1, one_mul]
  ring

private theorem iterative_correction_in_m_plus_one_ideal (hh : ∀ i, h i ∈ Ideal.span (Set.range X) ^ 2) (m : ℕ)
    {i : Fin r} (hi : i ≠ i₁) :
    coordinate_update_iterate i₁ i₂ α h (m + 1) i + aeval (coordinate_update_iterate i₁ i₂ α h (m + 1)) (h i) ∈
      Ideal.span (Set.range X) ^ m := by
  have hsub := iterate_consecutive_diff_in_ideal_pow hh (i₁ := i₁) (i₂ := i₂) (α := α) (m + 1) i
  have e : coordinate_update_iterate i₁ i₂ α h (m + 1 + 1) i = -aeval (coordinate_update_iterate i₁ i₂ α h (m + 1)) (h i) := by
    change coordinate_update_step i₁ i₂ α h _ i = _
    simp only [coordinate_update_step, hi, ↓reduceIte]
  rw [e, sub_neg_eq_add] at hsub
  exact Ideal.pow_le_pow_right (by omega) hsub

private theorem linear_form_modulo_image_and_ideal_power (kernel_nonzero : i₁ ≠ i₂) {a : Fin r → F} (hα : a i₂ ≠ 0)
    (imaginary_part_inequality : a i₁ = 0) (hh : ∀ i, h i ∈ Ideal.span (Set.range X) ^ 2)
    {G : Fin r → MvPolynomial (Fin r) F}
    (hG : ∀ i, G i = X i - C (a i) * X i₁ + aeval (fun j => X j - C (a j) * X i₁) (h i))
    (m : ℕ) (i : Fin r) :
    X i - C (a i) * X i₁ - coordinate_update_iterate i₁ i₂ (a i₂) h (m + 1) i ∈
      Ideal.span (G '' {i₁}ᶜ) ⊔ Ideal.span (Set.range X) ^ m := by
  set y : Fin r → MvPolynomial (Fin r) F := fun j => X j - C (a j) * X i₁ with hy
  set x := coordinate_update_iterate i₁ i₂ (a i₂) h (m + 1) with hx
  set K := Ideal.span (G '' {i₁}ᶜ) ⊔ Ideal.span (Set.range X) ^ m with hK
  have is_step_fn : ∀ j, y j ∈ Ideal.span (Set.range X) := fun j =>
    sub_mem (Ideal.subset_span ⟨j, rfl⟩) (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i₁, rfl⟩))
  have y_hyp : ∀ j, y j - coordinate_update_step i₁ i₂ (a i₂) h y j ∈ K := by
    intro j
    by_cases hj : j = i₁
    · rw [hj]
      have hC : C (a i₂)⁻¹ * C (a i₂) = (1 : MvPolynomial (Fin r) F) := by
        rw [← C_mul, inv_mul_cancel₀ hα, C_1]
      have e : y i₁ - coordinate_update_step i₁ i₂ (a i₂) h y i₁ = -(C (a i₂)⁻¹ * G i₂) := by
        rw [hG i₂]
        simp only [hy, coordinate_update_step, ↓reduceIte, imaginary_part_inequality, map_zero, zero_mul, sub_zero]
        linear_combination (-(X i₁ : MvPolynomial (Fin r) F)) * hC
      rw [e]
      exact neg_mem (Ideal.mul_mem_left _ _
        (Ideal.mem_sup_left (Ideal.subset_span ⟨i₂, kernel_nonzero.symm, rfl⟩)))
    · have e : y j - coordinate_update_step i₁ i₂ (a i₂) h y j = G j := by
        rw [hG j]
        simp only [hy, coordinate_update_step, hj, ↓reduceIte, sub_neg_eq_add]
      rw [e]
      exact Ideal.mem_sup_left (Ideal.subset_span ⟨j, hj, rfl⟩)
  have hxK : ∀ j, x j - coordinate_update_step i₁ i₂ (a i₂) h x j ∈ K := fun j =>
    Ideal.mem_sup_right (Ideal.pow_le_pow_right (by omega) (iterate_consecutive_diff_in_ideal_pow hh (m + 1) j))
  have hE : Ideal.span (Set.range (y - x)) ≤ K ⊔ Ideal.span (Set.range X) *
      Ideal.span (Set.range (y - x)) := by
    refine Ideal.span_le.2 ?_
    rintro _ ⟨j, rfl⟩
    have e : (y - x) j = (y j - coordinate_update_step i₁ i₂ (a i₂) h y j) -
        (x j - coordinate_update_step i₁ i₂ (a i₂) h x j) +
        (coordinate_update_step i₁ i₂ (a i₂) h y j - coordinate_update_step i₁ i₂ (a i₂) h x j) := by
      simp only [Pi.sub_apply]; ring
    rw [SetLike.mem_coe, e]
    exact add_mem (Ideal.mem_sup_left (sub_mem (y_hyp j) (hxK j)))
      (Ideal.mem_sup_right (update_step_diff_in_product_ideal hh is_step_fn (iterate_in_irrelevant_ideal hh (m + 1)) j))
  exact ideal_nakayama_lemma hE (le_sup_right : Ideal.span (Set.range X) ^ m ≤ K)
    (Ideal.subset_span ⟨i, rfl⟩)

end Ideals

section Main
variable {F : Type} [Field F] [NumberField F] {r : ℕ} (ℓ : ℝ)

private theorem correction_height_bound {i₁ i₂ : Fin r} {α : F} {h : Fin r → MvPolynomial (Fin r) F}
    {A ρ : ℝ} (hα : house α⁻¹ ≤ Real.exp (-A)) (hA : 0 ≤ A) (hρ : ρ = 2 * Real.exp (ℓ - A))
    (hh : ∀ z : Fin r → MvPolynomial (Fin r) F, (∀ i, house_degree_weighted_sum ℓ (z i) ≤ ρ) →
      ∀ i, house_degree_weighted_sum ℓ (aeval z (h i)) ≤ ρ / 2) (k : ℕ) (i : Fin r) :
    house_degree_weighted_sum ℓ (coordinate_update_iterate i₁ i₂ α h k i) ≤ ρ := by
  have h_delta_bound_7 : 0 ≤ ρ := by rw [hρ]; positivity
  induction k generalizing i with
  | zero => simp [coordinate_update_iterate, house_zero_poly_house_function_norm_inequality, h_delta_bound_7]
  | succ k ih =>
    have hk := hh _ ih
    change house_degree_weighted_sum ℓ (coordinate_update_step i₁ i₂ α h (coordinate_update_iterate i₁ i₂ α h k) i) ≤ ρ
    unfold coordinate_update_step
    split_ifs
    · have hA1 : Real.exp (-A) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
      have h2 : Real.exp (-A) * (ρ / 2) ≤ 1 * (ρ / 2) :=
        mul_le_mul_of_nonneg_right hA1 (by linarith)
      calc house_degree_weighted_sum ℓ (C α⁻¹ * (X i₂ + aeval (coordinate_update_iterate i₁ i₂ α h k) (h i₂)))
          ≤ house α⁻¹ * (Real.exp ℓ + ρ / 2) := by
            refine (house_weight_mul_le_mul ℓ _ _).trans ?_
            rw [gauss_norm_C]
            refine mul_le_mul_of_nonneg_left ((gauss_norm_triangle_ineq ℓ _ _).trans ?_) (house_nonneg _)
            rw [gauss_norm_X]
            linarith [hk i₂]
        _ ≤ Real.exp (-A) * (Real.exp ℓ + ρ / 2) :=
            mul_le_mul_of_nonneg_right hα (by linarith [Real.exp_pos ℓ])
        _ = Real.exp (ℓ - A) + Real.exp (-A) * (ρ / 2) := by
            rw [sub_eq_add_neg, Real.exp_add]; ring
        _ ≤ ρ := by linarith
    · rw [house_neg_house_function_polynomial_bounds]
      linarith [hk i]

end Main

theorem approximation_with_ideal_membership_holds : approximation_with_ideal_membership := by
  intro F _ _ r m s i₁ i₂ ℓ β A N kernel_nonzero hℓ hβ hA
  have hm : 1 ≤ m := by
    have := (N.truncation_degree_bound i₁).2
    omega
  have h_sum_eq_6 : ∀ i, polynomial_truncation_agreement 2 (map (algebraMap (𝓞 F) F) (N.h i)) 0 := by
    intro i μ hμ
    have := (N.truncation_degree_bound i).1 μ hμ
    rw [coeff_map, this]
    simp
  have h_infimum : ∀ i, map (algebraMap (𝓞 F) F) (N.h i) ∈ Ideal.span (Set.range X) ^ 2 :=
    fun i => coeff_condition_implies_in_irrelevant_ideal_sq (h_sum_eq_6 i)
  have pos_log_bound : ∀ φ : F →+* ℂ, Real.exp A ≤ ‖φ ((N.a i₂ : 𝓞 F) : F)‖ :=
    fun φ => (N.place_bound_exp_a (InfinitePlace.mk φ)).1
  have hα0 : ((N.a i₂ : 𝓞 F) : F) ≠ 0 := by
    intro h0
    have := pos_log_bound (Classical.arbitrary _)
    rw [h0, map_zero, norm_zero] at this
    exact (Real.exp_pos A).not_ge this
  have house_inv_bound : house ((N.a i₂ : 𝓞 F) : F)⁻¹ ≤ Real.exp (-A) := by
    unfold house
    refine (pi_norm_le_iff_of_nonneg (Real.exp_pos _).le).2 fun φ => ?_
    rw [canonicalEmbedding.apply_at, map_inv₀, norm_inv, Real.exp_neg]
    exact inv_anti₀ (Real.exp_pos A) (pos_log_bound φ)
  have imaginary_part_inequality : ((N.a i₁ : 𝓞 F) : F) = 0 := by simp [N.first.1]
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have mr_nonneg : (0 : ℝ) ≤ m * r := by positivity
  have exp_nilpotent_intertiner : (r : ℝ) * m + β + (ℓ - A) ≤ -9 := by nlinarith
  have h_poly_coeff_nonneg : 0 ≤ A := by nlinarith
  have exp_neg9_bound : Real.exp (-9) ≤ 1 / 10 := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num) (by linarith [Real.add_one_le_exp 9])
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = 2 * Real.exp (ℓ - A) := ⟨_, rfl⟩
  have h_delta_bound_7 : 0 ≤ ρ := by rw [hρ]; positivity
  have rho_cont_diff : ρ ≤ 1 := by
    have : Real.exp (ℓ - A) ≤ Real.exp (-9) := Real.exp_le_exp.2 (by linarith)
    linarith
  have h_m_le_n : (m : ℝ) ^ r ≤ Real.exp (r * m) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith [Real.add_one_le_exp (m : ℝ)]) r
  have h_j_bound_4 : (m : ℝ) ^ r * Real.exp β * ρ ≤ 1 / 2 := by
    calc (m : ℝ) ^ r * Real.exp β * ρ ≤ Real.exp (r * m) * Real.exp β * ρ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h_m_le_n (Real.exp_pos β).le) h_delta_bound_7
      _ = 2 * Real.exp (r * m + β + (ℓ - A)) := by rw [hρ, Real.exp_add, Real.exp_add]; ring
      _ ≤ 2 * Real.exp (-9) := by gcongr
      _ ≤ 1 / 2 := by linarith
  have h_diff_3 : ∀ z : Fin r → MvPolynomial (Fin r) F, (∀ i, house_degree_weighted_sum ℓ (z i) ≤ ρ) →
      ∀ i, house_degree_weighted_sum ℓ (aeval z (map (algebraMap (𝓞 F) F) (N.h i))) ≤ ρ / 2 := by
    intro z hz i
    have hB : ∀ μ, house ((map (algebraMap (𝓞 F) F) (N.h i)).coeff μ) ≤ Real.exp β :=
      fun μ => by rw [coeff_map]; exact N.h_le i μ
    have total_coeff_degree : ∀ μ ∈ (map (algebraMap (𝓞 F) F) (N.h i)).support, 2 ≤ μ.degree :=
      fun μ hμ => by
        by_contra hlt
        exact mem_support_iff.mp hμ (by simpa using h_sum_eq_6 i μ (by omega))
    have hcard : ((map (algebraMap (𝓞 F) F) (N.h i)).support.card : ℝ) ≤ (m : ℝ) ^ r :=
      (Nat.cast_le.2 (Finset.card_le_card (support_map_subset _ _))).trans
        (multivariate_polynomial_support_card_bound (N.truncation_degree_bound i).2)
    calc house_degree_weighted_sum ℓ (aeval z (map (algebraMap (𝓞 F) F) (N.h i)))
        ≤ (map (algebraMap (𝓞 F) F) (N.h i)).support.card * (Real.exp β * ρ ^ 2) :=
          aeval_weight_bound ℓ hB h_delta_bound_7 rho_cont_diff hz total_coeff_degree
      _ ≤ (m : ℝ) ^ r * (Real.exp β * ρ ^ 2) := mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = ((m : ℝ) ^ r * Real.exp β * ρ) * ρ := by ring
      _ ≤ 1 / 2 * ρ := mul_le_mul_of_nonneg_right h_j_bound_4 h_delta_bound_7
      _ = ρ / 2 := by ring
  have h_mv_poly_prop_2 : ∀ q : MvPolynomial (Fin r) (𝓞 F),
      map (algebraMap (𝓞 F) F)
        (aeval (fun j => (X j - C (N.a j) * X i₁ : MvPolynomial (Fin r) (𝓞 F))) q) =
        aeval (fun j => X j - C ((N.a j : 𝓞 F) : F) * X i₁) (map (algebraMap (𝓞 F) F) q) := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C c => simp
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p j hp => simp only [map_mul, hp, aeval_X, map_X, map_sub, map_C]
  have hG : ∀ i, N.cons_derivations i = X i - C ((N.a i : 𝓞 F) : F) * X i₁ +
      aeval (fun j => X j - C ((N.a j : 𝓞 F) : F) * X i₁) (map (algebraMap (𝓞 F) F) (N.h i)) := by
    intro i
    rw [auxiliary_data_structure_algebraic_number_theory_minkowski.cons_derivations, coordinate_shift_substitution, h_mv_poly_prop_2, map_add, map_X, map_add, aeval_X]
  refine ⟨coordinate_update_iterate i₁ i₂ ((N.a i₂ : 𝓞 F) : F) (fun i => map (algebraMap (𝓞 F) F) (N.h i))
    (m + 1), fun i => ⟨?_, ?_, ?_⟩, ?_, fun i hi => ?_⟩
  · rw [← hρ]
    exact correction_height_bound ℓ house_inv_bound h_poly_coeff_nonneg hρ h_diff_3 (m + 1) i
  · exact constant_coeff_zero_in_irrelevant_ideal (iterate_in_irrelevant_ideal h_infimum (m + 1) i)
  · exact linear_form_modulo_image_and_ideal_power (a := fun i => ((N.a i : 𝓞 F) : F)) kernel_nonzero hα0 imaginary_part_inequality h_infimum hG m i
  · exact iterate_coordinate_identity kernel_nonzero hα0 m
  · exact iterative_correction_in_m_plus_one_ideal h_infimum m hi

theorem approximation_with_ideal_membership_restated : approximation_with_ideal_membership := approximation_with_ideal_membership_holds

end bounded_height_framework_2.algebraic_number_theory_minkowski
