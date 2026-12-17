import Proofs.number_field_approximation

section

noncomputable section
namespace bounded_height_framework.V.number_field_p_adic_transfer.polynomial_specialize_rename_compat
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework.height_bound_implications.shift_invariance_bounds

section Substitution
variable {γ α α' ι S T : Type} [CommRing S] [CommRing T]

theorem rename_commutes_with_aeval_polynomial_specialize_rename_compat (k : α → α') (f : ι → MvPolynomial α S) (P : MvPolynomial ι ℤ) :
    rename k (aeval f P) = aeval (rename k ∘ f) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hP hQ => simp [hP, hQ]
  | mul_X P i hP => simp [hP]

theorem specialize_commutes_with_ring_map (f : S →+* T) (c : γ → S) (P : MvPolynomial (γ ⊕ α) ℤ) :
    map f (specialize c P) = specialize (f ∘ c) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [specialize]
  | add P Q hP hQ => simp_all [specialize]
  | mul_X P i hP =>
    rcases i with g | l <;> simp_all [specialize]

theorem specialize_rename_commutes (c : γ → S) (k : α → α') (P : MvPolynomial (γ ⊕ α) ℤ) :
    specialize c (rename (Sum.map id k) P) = rename k (specialize c P) := by
  simp only [specialize, aeval_rename, rename_commutes_with_aeval_polynomial_specialize_rename_compat]
  refine congrArg (fun f => aeval f P) ?_
  funext x
  rcases x with g | a <;> simp

theorem specialize_rename_inr_eq_map {σ : Type} (c : γ → S) (k : σ → α) (Q : MvPolynomial σ ℤ) :
    specialize c (rename (Sum.inr ∘ k) Q) = rename k (map (Int.castRingHom S) Q) := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp [specialize]
  | add P Q hP hQ => simp_all [specialize]
  | mul_X P i hP => simp_all [specialize]

end Substitution

section entropy_method_data
variable {γ α β σ μ R : Type} [CommRing R]

def construct_specialized_polynomials (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (u : α)
    (a E : ℕ)
    (mon : μ → σ →₀ ℕ) : β ⊕ Bool ⊕ μ × μ → MvPolynomial (γ ⊕ variable_index_type_number_field_p_adic_transfer α β μ) ℤ
  | .inl l => rename (Sum.map id (Sum.inl ∘ Sum.inl)) den * X (.inr (.inl (.inr l))) -
      rename (Sum.map id (Sum.inl ∘ Sum.inl)) (num l)
  | .inr (.inl false) => X (.inr (.inr (.inl 1))) - X (.inr (.inr (.inl 0))) * rename
                           (Sum.map id (Sum.inl ∘ Sum.inl)) den
  | .inr (.inl true) => X (.inr (.inr (.inl 2))) - X (.inr (.inl (.inl u))) ^ a * X
                          (.inr (.inr (.inl 1))) ^ E
  | .inr (.inr (b, i)) => X (.inr (.inr (.inr (.inr (b, i, true))))) -
      (X (.inr (.inr (.inr (.inl b)))) * rename (Sum.inr ∘ Sum.inl ∘ Sum.inl ∘ e)
          (monomial (mon i) 1) +
        X (.inr (.inr (.inl 3))) * X (.inr (.inr (.inr (.inr (b, i, false))))))

theorem specialize_commutes_with_elimination (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ)
    (e : σ → α) (u : α)
    (a E : ℕ) (mon : μ → σ →₀ ℕ) (c : γ → R) (q : β ⊕ Bool ⊕ μ × μ) :
    specialize c (construct_specialized_polynomials den num e u a E mon q) =
      denominator_constraints (specialize c den) (fun l => specialize c (num l)) e u a E mon q := by
  have hX : ∀ v : variable_index_type_number_field_p_adic_transfer α β μ, specialize c
      (X (Sum.inr v) : MvPolynomial (γ ⊕ variable_index_type_number_field_p_adic_transfer α β μ) ℤ) = X v := fun v => by
    simp [specialize]
  have hsub : ∀ P Q : MvPolynomial (γ ⊕ variable_index_type_number_field_p_adic_transfer α β μ) ℤ, specialize c (P - Q) =
      specialize c P - specialize c Q :=
    fun P Q => map_sub _ P Q
  have bound_add_diophantine_approximation_bounds_7 : ∀ P Q : MvPolynomial (γ ⊕ variable_index_type_number_field_p_adic_transfer α β μ) ℤ, specialize c (P + Q) =
      specialize c P + specialize c Q :=
    fun P Q => map_add _ P Q
  have hmul : ∀ P Q : MvPolynomial (γ ⊕ variable_index_type_number_field_p_adic_transfer α β μ) ℤ, specialize c (P * Q) =
      specialize c P * specialize c Q :=
    fun P Q => map_mul _ P Q
  have house_pow_le_pow_house : ∀ (P : MvPolynomial (γ ⊕ variable_index_type_number_field_p_adic_transfer α β μ) ℤ) (m : ℕ), specialize c (P ^ m) =
      specialize c P ^ m :=
    fun P m => map_pow _ P m
  rcases q with l | b | ⟨b, i⟩
  · simp only [construct_specialized_polynomials, denominator_constraints, hsub, hmul, hX, specialize_rename_commutes]
  · cases b <;> simp only [construct_specialized_polynomials, denominator_constraints, hsub, hmul, house_pow_le_pow_house, hX, specialize_rename_commutes]
  · simp only [construct_specialized_polynomials, denominator_constraints, hsub, bound_add_diophantine_approximation_bounds_7, hmul, hX]
    rw [show (Sum.inr ∘ Sum.inl ∘ Sum.inl ∘ e : σ → γ ⊕ variable_index_type_number_field_p_adic_transfer α β μ) =
        Sum.inr ∘ (Sum.inl ∘ Sum.inl ∘ e) from rfl,
      specialize_rename_inr_eq_map]
    simp

end entropy_method_data

end bounded_height_framework.V.number_field_p_adic_transfer.polynomial_specialize_rename_compat

end

end

section

noncomputable section
namespace bounded_height_framework.V.number_field_p_adic_transfer
open MvPolynomial NumberField Module diophantine_approximation_height_bounds bounded_height_framework.height_bound_implications.shift_invariance_bounds Height
open bounded_height_framework.height_bound_monomial_system (log_house discr_log_bound_height_bound_monomial_system)

namespace finsupp_weight_filtration

section Height
variable {F : Type} [Field F] [NumberField F]

theorem degree_positive_height_multivariate_poly_evaluation_bounds : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos

theorem total_weight_equals_degree_height_multivariate_poly_evaluation_bounds : ((totalWeight F : ℕ) : ℝ) = finrank ℚ F := by
  exact_mod_cast totalWeight_eq_finrank F

theorem height_zero_height_function_algebraic_identities : ht (0 : F) = 0 := by unfold ht; rw [logHeight₁_zero, zero_div]

theorem height_one_height_function_algebraic_identities : ht (1 : F) = 0 := by unfold ht; rw [logHeight₁_one, zero_div]

theorem height_add_le_height_function_algebraic_identities (x y : F) : ht (x + y) ≤ Real.log 2 + ht x + ht y := by
  have hd := degree_positive_height_multivariate_poly_evaluation_bounds (F := F)
  have h := logHeight₁_add_le x y
  rw [total_weight_equals_degree_height_multivariate_poly_evaluation_bounds] at h
  unfold ht
  rw [show Real.log 2 = finrank ℚ F * Real.log 2 / finrank ℚ F from
    (mul_div_cancel_left₀ (Real.log 2) hd.ne').symm, ← add_div, ← add_div]
  gcongr

theorem ht_mul_le_valuation_height_bounds_5 (x y : F) : ht (x * y) ≤ ht x + ht y := by
  unfold ht
  rw [← add_div]
  gcongr
  exact logHeight₁_mul_le x y

theorem height_inv_height_function_algebraic_identities (x : F) : ht x⁻¹ = ht x := by unfold ht; rw [logHeight₁_inv]

theorem ht_div_le (x y : F) : ht (x / y) ≤ ht x + ht y := by
  rw [div_eq_mul_inv]
  have h := ht_mul_le_valuation_height_bounds_5 x y⁻¹
  rwa [height_inv_height_function_algebraic_identities] at h

end Height

theorem support_degree_le_total_degree_height_multivariate_poly_evaluation_bounds_3 {γ S : Type} [Fintype γ] [CommSemiring S] {g : MvPolynomial γ S}
    {a : γ →₀ ℕ}
    (ha : a ∈ g.support) : a.degree ≤ g.totalDegree := by
  have h := le_totalDegree ha
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h
  rwa [Finsupp.degree_eq_sum]

theorem scaled_eval_expansion {γ S R : Type} [Fintype γ] [CommSemiring S] [CommRing R] (f : S →+* R)
    (g : MvPolynomial γ S) (D : ℕ) (hD : g.totalDegree ≤ D) (N : R) (x : γ → R) :
    N ^ D * eval₂ f x g = ∑ a ∈ g.support, f (g.coeff a) * N ^ (D - a.degree) * ∏ i,
        (N * x i) ^ a i := by
  rw [eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have total_coeff_degree : a.degree ≤ D := (support_degree_le_total_degree_height_multivariate_poly_evaluation_bounds_3 ha).trans hD
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← Finsupp.degree_eq_sum]
  rw [show N ^ D = N ^ (D - a.degree) * N ^ a.degree by rw [← pow_add, Nat.sub_add_cancel total_coeff_degree]]
  ring

theorem algebra_map_commutes_with_evaluation_height_multivariate_poly_evaluation_bounds {F γ ι : Type} [Field F] [NumberField F] (c : γ → 𝓞 F) (x : ι → 𝓞 F)
    (P : MvPolynomial (γ ⊕ ι) ℤ) :
    algebraMap (𝓞 F) F (eval_split_vars_hom c x P) = eval_split_vars_hom (fun g => algebraMap (𝓞 F) F (c g))
        (fun l => algebraMap (𝓞 F) F (x l)) P := by
  unfold eval_split_vars_hom
  simp only [coe_eval₂Hom]
  rw [eval₂_comp_left, Sum.comp_elim]
  congr 1

theorem transfer_ratio_property {σ F : Type} [Fintype σ] [Field F] [NumberField F] (f_is_additive : house_bound_and_subadditive_height)
    {κ : ℕ} {r : ℝ}
    (P : Option σ → 𝓞 F) (N : 𝓞 F) (hN : N ≠ 0) (y : σ → 𝓞 F) (t : σ → F) (hP0 : P none = N)
    (hPs : ∀ l, P (some l) = y l) (hy : ∀ l, algebraMap (𝓞 F) F (y l) = algebraMap (𝓞 F) F N * t l)
    (h : homogeneous_polynomial_vanishing_number_field_p_adic_transfer κ r P) : height_bound_exists_diophantine_approximation_framework_2 κ r t := by
  classical
  obtain ⟨H, h_alg_indep_apply, h_homogeneous_in_ideal, h_continuous_on, h_witness_12⟩ := h
  have total_coeff_degree : ∀ a ∈ H.support, a.degree = κ := fun a ha =>
    by_contra fun kernel_nonzero => (mem_support_iff.mp ha) (h_homogeneous_in_ideal.coeff_eq_zero kernel_nonzero)
  have hsplit : ∀ a : Option σ →₀ ℕ, a.degree = a none + ∑ l, a.some l := fun a => by
    rw [Finsupp.degree_eq_sum, Fintype.sum_option]
    simp only [Finsupp.some_apply]
  have hinj : ∀ a ∈ H.support, ∀ b ∈ H.support, a.some = b.some → a = b := by
    intro a ha b hb hab
    ext o
    cases o with
    | none =>
      have h1 := hsplit a
      have h2 := hsplit b
      rw [total_coeff_degree a ha, hab] at h1
      rw [total_coeff_degree b hb] at h2
      omega
    | some l => rw [← Finsupp.some_apply, hab, Finsupp.some_apply]
  set H' : MvPolynomial σ F := ∑ a ∈ H.support,
      monomial a.some (algebraMap (𝓞 F) F (H.coeff a)) with h_apply_2
  have hcoeff : ∀ b, H'.coeff b = 0 ∨ ∃ a ∈ H.support, H'.coeff b =
      algebraMap (𝓞 F) F (H.coeff a) := by
    intro b
    rw [h_apply_2, coeff_sum]
    by_cases hb : ∃ a ∈ H.support, a.some = b
    · obtain ⟨a0, ha0, hab⟩ := hb
      refine Or.inr ⟨a0, ha0, ?_⟩
      rw [Finset.sum_eq_single_of_mem a0 ha0 fun a ha kernel_nonzero => ?_]
      · rw [coeff_monomial, ite_eq_left hab]
      · rw [coeff_monomial, ite_eq_right fun h => kernel_nonzero (hinj a ha a0 ha0 (h.trans hab.symm))]
    · refine Or.inl (Finset.sum_eq_zero fun a ha => ?_)
      rw [coeff_monomial, ite_eq_right fun h => hb ⟨a, ha, h⟩]
  obtain ⟨a0, ha0⟩ : ∃ a0, a0 ∈ H.support := by
    obtain ⟨a0, h⟩ := ne_zero_iff.mp h_alg_indep_apply
    exact ⟨a0, mem_support_iff.mpr h⟩
  have hr : 0 ≤ r := (((f_is_additive F).2 (H.coeff a0) 0).2.2.2.1).trans (h_continuous_on a0)
  refine ⟨H', ?_, ?_, ?_, ?_⟩
  · intro h0
    have hc : H'.coeff a0.some = (0 : MvPolynomial σ F).coeff a0.some := by rw [h0]
    rw [h_apply_2, coeff_sum, Finset.sum_eq_single_of_mem a0 ha0 fun a ha kernel_nonzero => ?_, coeff_monomial,
        ite_eq_left rfl] at hc
    · exact (mem_support_iff.mp ha0) (IsFractionRing.injective (𝓞 F) F (by rw [hc]; simp))
    · rw [coeff_monomial, ite_eq_right fun h => kernel_nonzero (hinj a ha a0 ha0 h)]
  · refine (totalDegree_finsetSum _ _).trans
        (Finset.sup_le fun a ha => (totalDegree_monomial_le _ _).trans ?_)
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), ← total_coeff_degree a ha, hsplit a]
    simp only [id_eq]
    omega
  · intro b
    rcases hcoeff b with h | ⟨a, _, h⟩
    · rw [h, finsupp_weight_filtration.height_zero_height_function_algebraic_identities]; exact hr
    · rw [h]; exact (((f_is_additive F).2 (H.coeff a) 0).2.2.2.2.2.1).trans (h_continuous_on a)
  · have key : algebraMap (𝓞 F) F (eval P H) = algebraMap (𝓞 F) F N ^ κ * eval t H' := by
      rw [eval_eq', map_sum, h_apply_2, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), map_mul, map_prod,
          Fintype.prod_option]
      simp only [map_pow, hP0, hPs, hy, Finsupp.some_apply, mul_pow, Finset.prod_mul_distrib,
        Finset.prod_pow_eq_pow_sum]
      have hk : a none + ∑ l, a (some l) = κ := by
        rw [← total_coeff_degree a ha, hsplit a]; simp only [Finsupp.some_apply]
      rw [← hk, pow_add]
      ring
    rw [h_witness_12, map_zero] at key
    have hN' : algebraMap (𝓞 F) F N ≠ 0 :=
        fun h => hN (IsFractionRing.injective (𝓞 F) F (by rw [h, map_zero]))
    exact (mul_eq_zero.mp key.symm).resolve_left (pow_ne_zero _ hN')

theorem product_sum_identity_with_invariants {ι φ F : Type} [Fintype φ] [Field F] (A : ℕ) (x : independent_pair_structure ι φ → F) (D : F)
    (B : φ → F)
    (hD : D ≠ 0) (hB : ∀ f, B f ≠ 0) (j : Fin 4) (s : Bool) :
    weighted_sum_product A x D B j s = (∏ f, B f) * ∑ f,
        x (.inr (.inl (f, j))) * x (independent_pair_structure.pair_with_bool f s) ^ A / (B f / D) := by
  classical
  unfold weighted_sum_product
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [← Finset.mul_prod_erase Finset.univ B (Finset.mem_univ f)]
  field_simp [hB f, hD]

end finsupp_weight_filtration

end bounded_height_framework.V.number_field_p_adic_transfer

end

end
