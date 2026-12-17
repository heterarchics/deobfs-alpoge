import Proofs.noether_normalization_weight

open MvPolynomial Finsupp
noncomputable section
namespace bounded_height_framework.weighted_degree_support

section Box

variable {φ B : Type} [Fintype φ] [CommRing B] (a : φ → ℕ)

private def dependent_function_to_finsupp (i : (v : φ) → Fin (a v)) : φ →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun v => (i v : ℕ)

private lemma dependent_function_to_finsupp_apply (i : (v : φ) → Fin (a v)) (v : φ) : dependent_function_to_finsupp a i v = i v := by
  simp [dependent_function_to_finsupp]

private lemma dependent_function_to_finsupp_injective : Function.Injective (dependent_function_to_finsupp a) := fun i j h =>
  funext fun v => Fin.ext <| by rw [← dependent_function_to_finsupp_apply a i v, ← dependent_function_to_finsupp_apply a j v, h]

private lemma monomial_coefficient_extraction_weighted_degree_support [DecidableEq φ] (c : ((v : φ) → Fin (a v)) → B)
    (j : (v : φ) → Fin (a v)) :
    (∑ i, monomial (dependent_function_to_finsupp a i) (c i)).coeff (dependent_function_to_finsupp a j) = c j := by
  rw [coeff_sum]
  simp only [coeff_monomial, (dependent_function_to_finsupp_injective a).eq_iff]
  simp

private lemma monomial_sum_coeff_off_support [DecidableEq φ] (c : ((v : φ) → Fin (a v)) → B) {m : φ →₀ ℕ}
    (hm : ¬ ∀ v, m v < a v) : (∑ i, monomial (dependent_function_to_finsupp a i) (c i)).coeff m = 0 := by
  rw [coeff_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [coeff_monomial, ite_eq_right_iff]
  rintro rfl
  exact absurd (fun v => by rw [dependent_function_to_finsupp_apply]; exact (i v).isLt) hm

private lemma bounded_support_decomposition [DecidableEq φ] {R : MvPolynomial φ B}
    (hR : ∀ β ∈ R.support, ∀ v, β v < a v) :
    ∑ i, monomial (dependent_function_to_finsupp a i) (R.coeff (dependent_function_to_finsupp a i)) = R := by
  ext m
  by_cases hm : ∀ v, m v < a v
  · have : m = dependent_function_to_finsupp a fun v => ⟨m v, hm v⟩ := by ext v; rw [dependent_function_to_finsupp_apply]
    rw [this, monomial_coefficient_extraction_weighted_degree_support]
  · rw [monomial_sum_coeff_off_support a _ hm]
    exact (MvPolynomial.notMem_support_iff.mp fun h => hm (hR m h)).symm

variable (G : φ → MvPolynomial φ B)

private def unique_remainder_mod_ideal : Prop :=
  ∀ F : MvPolynomial φ B, ∃! R : MvPolynomial φ B,
    (∀ β ∈ R.support, ∀ v, β v < a v) ∧ F - R ∈ Ideal.span (Set.range G)

private lemma quotient_linear_combination_monomial [DecidableEq φ] (c : ((v : φ) → Fin (a v)) → B) :
    Fintype.linearCombination B
        (fun i => Ideal.Quotient.mk (Ideal.span (Set.range G)) (monomial (dependent_function_to_finsupp a i) (1 : B))) c =
      Ideal.Quotient.mk _ (∑ i, monomial (dependent_function_to_finsupp a i) (c i)) := by
  rw [Fintype.linearCombination_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Algebra.smul_def, ← Ideal.Quotient.mk_algebraMap, ← map_mul, algebraMap_eq, C_mul_monomial,
      mul_one]

private def bounded_monomial_quotient_equiv [DecidableEq φ] (hG : unique_remainder_mod_ideal a G) :
    (((v : φ) → Fin (a v)) → B) ≃ₗ[B] MvPolynomial φ B ⧸ Ideal.span (Set.range G) :=
  LinearEquiv.ofBijective
    (Fintype.linearCombination B fun i => Ideal.Quotient.mk _ (monomial (dependent_function_to_finsupp a i) (1 : B))) <| by
    refine ⟨(injective_iff_map_eq_zero _).mpr fun c hc => ?_, fun y => ?_⟩
    · rw [quotient_linear_combination_monomial, Ideal.Quotient.eq_zero_iff_mem] at hc
      have height_product_bound_height_invariance_and_dependence : ∀ β ∈ (∑ i, monomial (dependent_function_to_finsupp a i) (c i)).support, ∀ v, β v < a v := fun β hβ => by
        by_contra h
        exact (MvPolynomial.mem_support_iff.mp hβ) (monomial_sum_coeff_off_support a c h)
      have hP : ∑ i, monomial (dependent_function_to_finsupp a i) (c i) = 0 :=
        (hG _).unique ⟨height_product_bound_height_invariance_and_dependence, by rw [sub_self]; exact zero_mem _⟩
            ⟨fun β hβ => by simp at hβ, by rwa [sub_zero]⟩
      funext i
      rw [← monomial_coefficient_extraction_weighted_degree_support a c i, hP, Pi.zero_apply]
      rfl
    · obtain ⟨F, rfl⟩ := Ideal.Quotient.mk_surjective y
      obtain ⟨R, ⟨hR, h_ring⟩, -⟩ := hG F
      exact ⟨fun i => R.coeff (dependent_function_to_finsupp a i), by
        rw [quotient_linear_combination_monomial, bounded_support_decomposition a hR]; exact (Ideal.Quotient.eq.mpr h_ring).symm⟩

private lemma equiv_apply_as_quotient_sum [DecidableEq φ] (hG : unique_remainder_mod_ideal a G)
    (c : ((v : φ) → Fin (a v)) → B) :
    bounded_monomial_quotient_equiv a G hG c = Ideal.Quotient.mk _ (∑ i, monomial (dependent_function_to_finsupp a i) (c i)) :=
  quotient_linear_combination_monomial a G c

private def quotient_module_basis [DecidableEq φ] (hG : unique_remainder_mod_ideal a G) :
    Module.Basis ((v : φ) → Fin (a v)) B (MvPolynomial φ B ⧸ Ideal.span (Set.range G)) :=
  Module.Basis.ofEquivFun (bounded_monomial_quotient_equiv a G hG).symm

private lemma equiv_basis_image [DecidableEq φ] (hG : unique_remainder_mod_ideal a G)
    (i : (v : φ) → Fin (a v)) :
    quotient_module_basis a G hG i = Ideal.Quotient.mk _ (monomial (dependent_function_to_finsupp a i) (1 : B)) := by
  simp only [quotient_module_basis, Module.Basis.coe_ofEquivFun, LinearEquiv.symm_symm]
  rw [equiv_apply_as_quotient_sum]
  congr 1
  rw [Finset.sum_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj, map_zero]) (by simp),
      Pi.single_eq_same]

private lemma equiv_repr_coefficient [DecidableEq φ] (hG : unique_remainder_mod_ideal a G) {F R : MvPolynomial φ B}
    (hR : ∀ β ∈ R.support, ∀ v, β v < a v) (h_ring : F - R ∈ Ideal.span (Set.range G))
    (i : (v : φ) → Fin (a v)) :
    (quotient_module_basis a G hG).repr (Ideal.Quotient.mk (Ideal.span (Set.range G)) F) i =
        R.coeff (dependent_function_to_finsupp a i) := by
  have : Ideal.Quotient.mk (Ideal.span (Set.range G)) F =
      bounded_monomial_quotient_equiv a G hG (fun i : (v : φ) → Fin (a v) => R.coeff (dependent_function_to_finsupp a i)) := by
    rw [equiv_apply_as_quotient_sum, bounded_support_decomposition a hR]
    exact Ideal.Quotient.eq.mpr h_ring
  rw [quotient_module_basis, Module.Basis.ofEquivFun_repr_apply, this, LinearEquiv.symm_apply_apply]

end Box

section Weight

variable {σ K : Type} [Field K] (w : σ → ℕ)

private def bounded_weight_condition_weighted_degree_support (c y : ℕ) (P : Polynomial (MvPolynomial σ K)) : Prop :=
  ∀ i, ∀ m ∈ (P.coeff i).support, weight w m + c ≤ y

private lemma bounded_weight_condition_weighted_degree_support.zero_2 (c y : ℕ) :
    bounded_weight_condition_weighted_degree_support w c y (0 : Polynomial (MvPolynomial σ K)) := by
  intro i m hm
  simp at hm

private lemma bounded_weight_condition_weighted_degree_support.one_2 : bounded_weight_condition_weighted_degree_support w 0 0 (1 : Polynomial (MvPolynomial σ K)) := by
  intro i m hm
  rw [Polynomial.coeff_one] at hm
  split_ifs at hm <;> simp_all

variable {w}

private lemma bounded_weight_condition_weighted_degree_support.add {c y : ℕ} {P Q : Polynomial (MvPolynomial σ K)}
    (hP : bounded_weight_condition_weighted_degree_support w c y P)
    (hQ : bounded_weight_condition_weighted_degree_support w c y Q) : bounded_weight_condition_weighted_degree_support w c y (P + Q) := by
  classical
  intro i m hm
  rw [Polynomial.coeff_add] at hm
  rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h | h
  exacts [hP i m h, hQ i m h]

private lemma bounded_weight_condition_weighted_degree_support.mul {c₁ c₂ y₁ y₂ : ℕ} {P Q : Polynomial (MvPolynomial σ K)}
    (hP : bounded_weight_condition_weighted_degree_support w c₁ y₁ P) (hQ : bounded_weight_condition_weighted_degree_support w c₂ y₂ Q) :
        bounded_weight_condition_weighted_degree_support w (c₁ + c₂) (y₁ + y₂) (P * Q) := by
  classical
  intro i m hm
  rw [Polynomial.coeff_mul] at hm
  obtain ⟨x, -, hx⟩ := Finset.mem_biUnion.mp (support_sum hm)
  obtain ⟨m₁, hm₁, m₂, hm₂, rfl⟩ := Finset.mem_add.mp (support_mul _ _ hx)
  have h₁ := hP x.1 m₁ hm₁
  have h₂ := hQ x.2 m₂ hm₂
  rw [map_add]
  omega

private lemma bounded_weight_condition_weighted_degree_support.bounded_weight_smul {c y : ℕ} {P : Polynomial (MvPolynomial σ K)} (s : ℤˣ)
    (hP : bounded_weight_condition_weighted_degree_support w c y P) : bounded_weight_condition_weighted_degree_support w c y (s • P) := by
  intro i m hm
  rw [Units.smul_def, Polynomial.coeff_smul] at hm
  exact hP i m (MvPolynomial.support_smul hm)

private lemma bounded_weight_condition_weighted_degree_support.finsum_x {ι : Type} (s : Finset ι) {c y : ℕ}
    {P : ι → Polynomial (MvPolynomial σ K)}
    (h : ∀ j ∈ s, bounded_weight_condition_weighted_degree_support w c y (P j)) : bounded_weight_condition_weighted_degree_support w c y (∑ j ∈ s, P j) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact bounded_weight_condition_weighted_degree_support.zero_2 w c y
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self j s)).add (ih fun k hk => h k (Finset.mem_insert_of_mem hk))

private lemma bounded_weight_condition_weighted_degree_support.finset_prod_x {ι : Type} (s : Finset ι) {c y : ι → ℕ}
    {P : ι → Polynomial (MvPolynomial σ K)}
    (h : ∀ j ∈ s, bounded_weight_condition_weighted_degree_support w (c j) (y j) (P j)) :
    bounded_weight_condition_weighted_degree_support w (∑ j ∈ s, c j) (∑ j ∈ s, y j) (∏ j ∈ s, P j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using bounded_weight_condition_weighted_degree_support.one_2 w
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj, Finset.prod_insert hj]
    exact (h j (Finset.mem_insert_self j s)).mul (ih fun k hk => h k (Finset.mem_insert_of_mem hk))

end Weight

section Shift

variable {σ φ K : Type} [Field K]

private lemma coeff_of_mapped_polynomial_weighted_degree_support (τ : MvPolynomial σ K →ₐ[K] MvPolynomial φ (MvPolynomial σ K))
    (Q : MvPolynomial σ K)
    (β : φ →₀ ℕ) : (shifted_polynomial_map τ Q).coeff β = Polynomial.C ((τ Q).coeff β) * Polynomial.X := by
  rw [shifted_polynomial_map, coeff_C_mul, coeff_map, mul_comm]

private lemma alg_hom_coeff_support_subset {τ : MvPolynomial σ K →ₐ[K] MvPolynomial φ (MvPolynomial σ K)}
    {Q : MvPolynomial σ K} {β : φ →₀ ℕ} {i : ℕ} {m : σ →₀ ℕ}
    (hm : m ∈ (((shifted_polynomial_map τ Q).coeff β).coeff i).support) : m ∈ ((τ Q).coeff β).support := by
  rw [coeff_of_mapped_polynomial_weighted_degree_support, Polynomial.coeff_C_mul_X] at hm
  split_ifs at hm
  · exact hm
  · simp at hm

end Shift

theorem main_implication_chain_holds_weighted_degree_support : main_implication_chain_weighted_degree_support_4 := by
  intro hU hW hD hM σ φ K _ _ _ _ w f τ U a γ g δ J hF hδ left_kernel_of_one_minus_eps
  classical
  obtain ⟨f₀, hf₀, h, M, hh, hlc, congruence_bound, h_lc_bound⟩ := hM σ φ K w f τ U a γ g hF
  let G : φ → MvPolynomial φ (Polynomial (MvPolynomial σ K)) := fun v => X v ^ a v + shifted_polynomial_map τ (h v)
  have hwt : ∀ Q ∈ U, ∀ β i, ∀ m ∈ (((shifted_polynomial_map τ Q).coeff β).coeff i).support,
      weight w m + weight (w ∘ f) β ≤ γ :=
    fun Q hQ β i m hm => hF.shift.total Q γ (hF.weighted_degree_le_add_subgroup Q hQ) β m (alg_hom_coeff_support_subset hm)
  have h_aeval_eq_zero : regular_sequence_weight_condition (w ∘ f) a g G := by
    refine ⟨(Nat.zero_le γ).trans_lt hF.lt, fun v => ⟨hF.box v, fun β hβ => ?_⟩⟩
    have kernel_nonzero : (shifted_polynomial_map τ (h v)).coeff β ≠ 0 := by
      simpa only [G, add_sub_cancel_left, MvPolynomial.mem_support_iff] using hβ
    obtain ⟨i, hi⟩ : ∃ i, ((shifted_polynomial_map τ (h v)).coeff β).coeff i ≠ 0 := by
      by_contra hc
      exact kernel_nonzero (Polynomial.ext fun n => by rw [not_exists_not.mp hc n, Polynomial.coeff_zero])
    obtain ⟨m, hm⟩ := MvPolynomial.ne_zero_iff.mp hi
    have := hwt _ (hh v) β i m (MvPolynomial.mem_support_iff.mpr hm)
    exact (le_add_self.trans this).trans_lt hF.lt
  have h_poly_weight_bounded : ∀ v, nested_poly_weight_bounded w (w ∘ f) (G v) g := by
    intro v β i m hm
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, Polynomial.coeff_add] at hm
    rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with hX | hX
    · rw [coeff_X_pow] at hX
      split_ifs at hX with hβ
      · subst hβ
        rw [Polynomial.coeff_one] at hX
        split_ifs at hX
        · rw [MvPolynomial.support_one, Finset.mem_singleton] at hX
          rw [hX, map_zero, zero_add, weight_single, smul_eq_mul, Function.comp_apply, hF.box v]
        · simp at hX
      · simp at hX
    · exact (hwt _ (hh v) β i m hX).trans hF.lt.le
  have hG : unique_remainder_mod_ideal a G := hU φ _ (w ∘ f) a g G h_aeval_eq_zero
  let g₀ := shifted_polynomial_map τ f₀
  have h_nested_poly_bounded : ∀ i : (v : φ) → Fin (a v), nested_poly_weight_bounded w (w ∘ f) (g₀ * monomial (dependent_function_to_finsupp a i) 1)
      (γ + weight (w ∘ f) (dependent_function_to_finsupp a i)) := by
    intro i β j m hm
    rw [coeff_mul_monomial'] at hm
    split_ifs at hm with hle
    · rw [mul_one] at hm
      have h₁ := hwt f₀ hf₀ _ j m hm
      have h₂ : weight (w ∘ f) β = weight (w ∘ f) (β - dependent_function_to_finsupp a i) + weight (w ∘ f)
          (dependent_function_to_finsupp a i) := by
        rw [← map_add, tsub_add_cancel_of_le hle]
      omega
    · simp at hm
  choose R h_chosen_r h_aux_result_2 h_choose_r using fun i : (v : φ) → Fin (a v) =>
    hW σ φ K w (w ∘ f) a g _ G (g₀ * monomial (dependent_function_to_finsupp a i) 1) h_aeval_eq_zero h_poly_weight_bounded (h_nested_poly_bounded i)
  let N := Algebra.norm (Polynomial (MvPolynomial σ K))
      (Ideal.Quotient.mk (Ideal.span (Set.range G)) g₀)
  have hentry : ∀ i' i, Algebra.leftMulMatrix (quotient_module_basis a G hG) (Ideal.Quotient.mk _ g₀) i' i =
      (R i).coeff (dependent_function_to_finsupp a i') := by
    intro i' i
    rw [Algebra.leftMulMatrix_eq_repr_mul, equiv_basis_image, ← map_mul,
        equiv_repr_coefficient a G hG (h_chosen_r i) (h_aux_result_2 i)]
  have det_bound_divisibility : N = ∑ π : Equiv.Perm ((v : φ) → Fin (a v)),
      Equiv.Perm.sign π • ∏ i, (R i).coeff (dependent_function_to_finsupp a (π i)) := by
    simp only [N, Algebra.norm_eq_matrix_det (quotient_module_basis a G hG), Matrix.det_apply, hentry]
  obtain ⟨q, z, hz, h_span_insert⟩ := Ideal.mem_span_insert.mp h_lc_bound
  have house_pow_le_pow_house : M ^ Fintype.card ((v : φ) → Fin (a v)) =
      Algebra.norm (Polynomial (MvPolynomial σ K))
          (Ideal.Quotient.mk (Ideal.span (Set.range G)) q) * N := by
    rw [← Algebra.norm_algebraMap_of_basis (quotient_module_basis a G hG), ← map_mul]
    congr 1
    rw [IsScalarTower.algebraMap_apply _ (MvPolynomial φ (Polynomial (MvPolynomial σ K))) _,
      Ideal.Quotient.algebraMap_eq, MvPolynomial.algebraMap_eq, h_span_insert, map_add, map_mul,
      Ideal.Quotient.eq_zero_iff_mem.mpr hz, add_zero]
  have h_leading_coeff_pow : M.leadingCoeff ^ Fintype.card ((v : φ) → Fin (a v)) =
      (Algebra.norm (Polynomial (MvPolynomial σ K))
          (Ideal.Quotient.mk (Ideal.span (Set.range G)) q)).leadingCoeff *
        N.leadingCoeff := by
    rw [← Polynomial.leadingCoeff_pow, house_pow_le_pow_house, Polynomial.leadingCoeff_mul]
  have kernel_nonzero : M.leadingCoeff ^ Fintype.card ((v : φ) → Fin (a v)) ≠ 0 := pow_ne_zero _ hlc
  have r_nonneg : N.leadingCoeff ≠ 0 := fun h0 => kernel_nonzero (by rw [h_leading_coeff_pow, h0, mul_zero])
  have hRS : N.leadingCoeff ∈ supported K (Set.range f)ᶜ :=
    hD σ K _ _ _ kernel_nonzero (Subalgebra.pow_mem _ congruence_bound _) (Dvd.intro_left _ h_leading_coeff_pow.symm)
  let J' : Ideal (Polynomial (MvPolynomial σ K)) := J.map Polynomial.C
  let I : Ideal (MvPolynomial φ (Polynomial (MvPolynomial σ K))) :=
    { carrier := {F | ∀ β, weight (w ∘ f) β ≤ δ → F.coeff β ∈ J'}
      add_mem' := fun hF hG β hβ => by rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]; exact
                                         J'.add_mem (hF β hβ) (hG β hβ)
      zero_mem' := fun β _ => by simp
      smul_mem' := fun c F hF β hβ => by
        rw [smul_eq_mul, coeff_mul]
        refine J'.sum_mem fun x hx => J'.mul_mem_left _ (hF _ ?_)
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
        calc weight (w ∘ f) x.2 ≤ weight (w ∘ f) x.1 + weight (w ∘ f) x.2 := Nat.le_add_left _ _
          _ = weight (w ∘ f) β := by rw [← map_add, hx]
          _ ≤ δ := hβ }
  have h_shifted_in_i : ∀ Q ∈ U, shifted_polynomial_map τ Q ∈ I := fun Q hQ β hβ => by
    rw [coeff_of_mapped_polynomial_weighted_degree_support]
    exact J'.mul_mem_right _ (Ideal.mem_map_of_mem _ (left_kernel_of_one_minus_eps Q hQ β hβ))
  have h_g_in_i : ∀ v, G v ∈ I := fun v β hβ => by
    have kernel_nonzero : Finsupp.single v (a v) ≠ β := by
      rintro rfl
      rw [weight_single, smul_eq_mul, Function.comp_apply, hF.box v] at hβ
      omega
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_X_pow]
    simp only [kernel_nonzero, ite_false, zero_add]
    exact h_shifted_in_i _ (hh v) β hβ
  have h_deformation : Ideal.span (Set.range G) ≤ I := Ideal.span_le.mpr (by rintro _ ⟨v, rfl⟩; exact h_g_in_i v)
  have ideal_restriction_norm_bound : ∀ i' i, weight (w ∘ f) (dependent_function_to_finsupp a i') ≤ δ → (R i).coeff (dependent_function_to_finsupp a i') ∈ J' := by
    intro i' i hi'
    have h₁ : g₀ * monomial (dependent_function_to_finsupp a i) 1 ∈ I := I.mul_mem_right _ (h_shifted_in_i f₀ hf₀)
    have h₂ := I.sub_mem h₁ (h_deformation (h_aux_result_2 i))
    rw [sub_sub_cancel] at h₂
    exact h₂ _ hi'
  let L := Finset.univ.filter fun i : (v : φ) → Fin (a v) => weight (w ∘ f) (dependent_function_to_finsupp a i) ≤ δ
  have abs_norm_pos : N ∈ J' ^ L.card := by
    rw [det_bound_divisibility]
    refine Ideal.sum_mem _ fun π _ => ?_
    rw [Units.smul_def, zsmul_eq_mul]
    refine Ideal.mul_mem_left _ _ ?_
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ fun i =>
        weight (w ∘ f) (dependent_function_to_finsupp a (π i)) ≤ δ]
    refine Ideal.mul_mem_right _ _ ?_
    have hc : (Finset.univ.filter fun i => weight (w ∘ f) (dependent_function_to_finsupp a (π i)) ≤ δ).card = L.card :=
      Finset.card_bij (fun i _ => π i) (by simp [L]) (fun _ _ _ _ h => π.injective h)
        (fun j hj => ⟨π.symm j, by simpa [L] using hj, by simp⟩)
    rw [← hc, ← Finset.prod_const]
    exact Ideal.prod_mem_prod fun i hi => ideal_restriction_norm_bound _ _ (Finset.mem_filter.mp hi).2
  have leading_coeff_in_ideal : N.leadingCoeff ∈ J ^ L.card := by
    have : N ∈ (J ^ L.card).map Polynomial.C := by rw [Ideal.map_pow]; exact abs_norm_pos
    exact Ideal.mem_map_C_iff.mp this _
  have hρ : {β : φ →₀ ℕ | weight (w ∘ f) β ≤ δ}.ncard = L.card := by
    rw [← Set.ncard_coe_finset, ← Set.ncard_image_of_injective _ (dependent_function_to_finsupp_injective a)]
    congr 1
    ext β
    simp only [Set.mem_ofPred_eq, Set.mem_image, Finset.coe_filter, Finset.mem_univ, true_and, L]
    constructor
    · intro hβ
      have hlt : ∀ v, β v < a v := fun v => by
        have h₁ : β v * w (f v) ≤ weight (w ∘ f) β := by
          have := Finset.single_le_sum (f := fun v => β v • (w ∘ f) v) (fun _ _ => Nat.zero_le _)
            (Finset.mem_univ v)
          simpa [weight_eq_sum] using this
        have h₂ := hF.box v
        by_contra hc
        have := Nat.mul_le_mul_right (w (f v)) (not_lt.mp hc)
        linarith
      refine ⟨fun v => ⟨β v, hlt v⟩, ?_, ?_⟩
      · have : (dependent_function_to_finsupp a fun v => ⟨β v, hlt v⟩) = β := by ext v; rw [dependent_function_to_finsupp_apply]
        rwa [this]
      · ext v; rw [dependent_function_to_finsupp_apply]
    · rintro ⟨i, hi, rfl⟩
      exact hi
  have h_beta_nat_multiple : bounded_weight_condition_weighted_degree_support w (∑ i, weight (w ∘ f) (dependent_function_to_finsupp a i))
      (Fintype.card ((v : φ) → Fin (a v)) * γ + ∑ i, weight (w ∘ f) (dependent_function_to_finsupp a i)) N := by
    rw [det_bound_divisibility]
    refine bounded_weight_condition_weighted_degree_support.finsum_x _ fun π _ => bounded_weight_condition_weighted_degree_support.bounded_weight_smul _ ?_
    have := bounded_weight_condition_weighted_degree_support.finset_prod_x Finset.univ (c := fun i => weight (w ∘ f) (dependent_function_to_finsupp a (π i)))
      (y := fun i => γ + weight (w ∘ f) (dependent_function_to_finsupp a i)) fun i _ => fun j m hm => h_choose_r i _ j m hm
    rwa [Equiv.sum_comp π (fun i => weight (w ∘ f) (dependent_function_to_finsupp a i)), Finset.sum_add_distrib,
        Finset.sum_const,
      Finset.card_univ, smul_eq_mul] at this
  have hcard : Fintype.card ((v : φ) → Fin (a v)) = ∏ v, a v := by simp [Fintype.card_pi]
  refine ⟨N.leadingCoeff, r_nonneg, hRS, by rw [hρ]; exact leading_coeff_in_ideal, fun m hm => ?_⟩
  have := Nat.le_of_add_le_add_right (h_beta_nat_multiple N.natDegree m hm)
  rwa [hcard, mul_comm] at this

end bounded_height_framework.weighted_degree_support
