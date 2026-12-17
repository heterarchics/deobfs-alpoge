module
public import Proofs.wronskian_biweight
public import Proofs.algebraic_dependence_embedding
public import Proofs.transcendence_degree_derivation
public import Proofs.derivation_extension_kernel
public import Mathlib.RingTheory.Nullstellensatz

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main.bigraded_wronskian_height
open MvPolynomial TensorProduct

variable (S : number_field_setup) {m n : ℕ} {σ : Fin m → MvPolynomial (Fin (S.r + 1)) S.k}
  {law : Fin n → Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1) ⊕ Fin (S.r + 1)) S.k}
  {L : Type} [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]

section Transfer

private theorem aeval_homogeneous_scaling_valuation_subring_evaluation_bounds {R T τ : Type} [CommSemiring R] [CommSemiring T] [Algebra R T]
    [Fintype τ] {p : MvPolynomial τ R} {e : ℕ} (hp : p.IsHomogeneous e) (u : T) (x : τ → T) :
    aeval (u • x) p = u ^ e * aeval x p := by
  classical
  simp only [aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have total_coeff_degree : ∑ i, d i = e := by
    have := hp (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, total_coeff_degree]
  ring

private theorem nullstellensatz_over_alg_closure {q : MvPolynomial (Fin (S.r + 1)) S.E}
    (hq : ∀ y : Fin (S.r + 1) → S.E, y ≠ 0 → (∀ i, aeval y (σ i) = 0) → aeval y q = 0)
    {x : Fin (S.r + 1) → L} (hx0 : x ≠ 0) (hx : ∀ i, aeval x (σ i) = 0) : aeval x q = 0 := by
  have : IsAlgClosed S.E := IsAlgClosure.isAlgClosed S.k
  obtain ⟨o, ho⟩ : ∃ o, x o ≠ 0 := by
    by_contra h
    push Not at h
    exact hx0 (funext h)
  let I : Ideal (MvPolynomial (Fin (S.r + 1)) S.E) :=
    Ideal.span (Set.range fun i => map (algebraMap S.k S.E) (σ i))
  have hmem : X o * q ∈ vanishingIdeal S.E (zeroLocus S.E I) := by
    rw [mem_vanishingIdeal_iff]
    intro y hy
    rw [mem_zeroLocus_iff] at hy
    have h_map_ne_zero : ∀ i, aeval y (σ i) = 0 := fun i => by
      have := hy _ (Ideal.subset_span ⟨i, rfl⟩)
      rwa [aeval_map_algebraMap] at this
    by_cases hy0 : y = 0
    · simp [hy0]
    · rw [map_mul, hq y hy0 h_map_ne_zero, mul_zero]
  rw [vanishingIdeal_zeroLocus_eq_radical] at hmem
  obtain ⟨N, hN⟩ := hmem
  have existence_of_differentiable_determinant_function : I ≤ RingHom.ker (aeval x : MvPolynomial (Fin (S.r + 1)) S.E →ₐ[S.E] L) := by
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    simp only [SetLike.mem_coe, RingHom.mem_ker]
    rw [aeval_map_algebraMap]
    exact hx i
  have h := existence_of_differentiable_determinant_function hN
  rw [RingHom.mem_ker] at h
  erw [map_pow, map_mul, aeval_X] at h
  exact (mul_eq_zero.mp (pow_eq_zero_iff'.mp h).1).resolve_left ho

private theorem aeval_sum_elim_expansion {A B : Type} [Fintype A] [Fintype B] {T : Type} [CommRing T] [Algebra S.E T]
    (F : MvPolynomial (A ⊕ B) S.E) (v : A → T) (w : B → T) :
    aeval (Sum.elim v w) F =
      ∑ γ ∈ F.support, (∏ a, v a ^ γ (Sum.inl a)) * (F.coeff γ • ∏ b, w b ^ γ (Sum.inr b)) := by
  classical
  simp only [aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_eq', Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr]
  refine Finset.sum_congr rfl fun γ _ => ?_
  rw [Algebra.smul_def]
  ring

private theorem tensor_product_vanishing {F : MvPolynomial (Fin (S.r + 1) ⊕ Fin (S.r + 1)) S.E}
    (hF : ∀ a b : Fin (S.r + 1) → S.E, a ≠ 0 → b ≠ 0 → (∀ i, aeval a (σ i) = 0) → (∀ i, aeval b (σ i) = 0) →
      aeval (Sum.elim a b) F = 0)
    {x y : Fin (S.r + 1) → L} (hx0 : x ≠ 0) (hx : ∀ i, aeval x (σ i) = 0) (hy0 : y ≠ 0)
    (hy : ∀ i, aeval y (σ i) = 0) :
    aeval (Sum.elim (fun l => x l ⊗ₜ[S.E] (1 : L)) fun l => (1 : L) ⊗ₜ[S.E] y l) F = 0 := by
  classical
  let monomial_product_foundations : F.support → L := fun γ => F.coeff γ.1 • ∏ b, y b ^ γ.1 (Sum.inr b)
  let W : Submodule S.E L := Submodule.span S.E (Set.range monomial_product_foundations)
  have integrality_result : ∀ γ, monomial_product_foundations γ ∈ W := fun γ => Submodule.subset_span ⟨γ, rfl⟩
  have : Module.Finite S.E W := Module.Finite.span_of_finite S.E (Set.finite_range _)
  let exponent_bound_approximation_framework := Module.finBasis S.E W
  let lam : F.support → Fin (Module.finrank S.E W) → S.E := fun γ u => exponent_bound_approximation_framework.repr ⟨monomial_product_foundations γ, integrality_result γ⟩ u
  have hrep : ∀ γ, monomial_product_foundations γ = ∑ u, lam γ u • (exponent_bound_approximation_framework u : L) := fun γ => by
    have := congrArg Subtype.val (exponent_bound_approximation_framework.sum_repr ⟨monomial_product_foundations γ, integrality_result γ⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul] at this
    exact this.symm
  let H : Fin (Module.finrank S.E W) → MvPolynomial (Fin (S.r + 1)) S.E := fun u =>
    ∑ γ : F.support, C (lam γ u) * ∏ a, X a ^ γ.1 (Sum.inl a)
  have hH : ∀ u, aeval x (H u) = 0 := by
    intro u
    refine nullstellensatz_over_alg_closure S ?_ hx0 hx
    intro a ha0 ha
    have hFa : aeval (Sum.elim (fun l => algebraMap S.E L (a l)) y) F = 0 := by
      have hq : ∀ b : Fin (S.r + 1) → S.E, b ≠ 0 → (∀ i, aeval b (σ i) = 0) →
          aeval b (aeval (Sum.elim (fun l => C (a l)) X) F) = 0 := by
        intro b corollary_Q hb
        rw [← AlgHom.comp_apply, comp_aeval]
        have h_sum_elim_eq_2 : (fun s => aeval b (Sum.elim (fun l => C (a l)) X s)) = Sum.elim a b := by
          funext s
          cases s <;> simp
        rw [h_sum_elim_eq_2]
        exact hF a b ha0 corollary_Q ha hb
      have := nullstellensatz_over_alg_closure S hq hy0 hy
      rw [← AlgHom.comp_apply, comp_aeval] at this
      have h_sum_elim_eq_2 : (fun s => aeval y (Sum.elim (fun l => C (a l)) X s)) =
          Sum.elim (fun l => algebraMap S.E L (a l)) y := by
        funext s
        cases s <;> simp
      rw [h_sum_elim_eq_2] at this
      exact this
    rw [aeval_sum_elim_expansion] at hFa
    have hsum : (∑ γ : F.support, (∏ l, a l ^ γ.1 (Sum.inl l)) • (⟨monomial_product_foundations γ, integrality_result γ⟩ : W)) = 0 := by
      apply Subtype.ext
      rw [Submodule.coe_sum, ZeroMemClass.coe_zero, ← hFa, ← Finset.sum_coe_sort F.support]
      refine Finset.sum_congr rfl fun γ _ => ?_
      simp only [Submodule.coe_smul, Algebra.smul_def, map_prod, map_pow, monomial_product_foundations]
    have := congrArg (fun w => exponent_bound_approximation_framework.repr w u) hsum
    simp only [map_sum, map_smul, Finsupp.coe_finset_sum, Finsupp.coe_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, map_zero, Finsupp.coe_zero, Pi.zero_apply] at this
    rw [← this]
    simp only [H, map_sum, map_mul, aeval_C, map_prod, map_pow, aeval_X, Algebra.algebraMap_self,
      RingHom.id_apply, lam]
    exact Finset.sum_congr rfl fun γ _ => mul_comm _ _
  rw [aeval_sum_elim_expansion, ← Finset.sum_coe_sort F.support]
  have log_height_bound : ∀ γ : F.support, (∏ a, (x a ⊗ₜ[S.E] (1 : L)) ^ γ.1 (Sum.inl a)) *
      (F.coeff γ • ∏ b, ((1 : L) ⊗ₜ[S.E] y b) ^ γ.1 (Sum.inr b)) =
      ∑ u, (lam γ u • ∏ a, x a ^ γ.1 (Sum.inl a)) ⊗ₜ[S.E] (exponent_bound_approximation_framework u : L) := by
    intro γ
    have h1 : (∏ a, (x a ⊗ₜ[S.E] (1 : L)) ^ γ.1 (Sum.inl a)) =
        (∏ a, x a ^ γ.1 (Sum.inl a)) ⊗ₜ[S.E] (1 : L) := by
      have := map_prod (Algebra.TensorProduct.includeLeft : L →ₐ[S.E] L ⊗[S.E] L)
        (fun a => x a ^ γ.1 (Sum.inl a)) Finset.univ
      simp only [Algebra.TensorProduct.includeLeft_apply, map_pow] at this
      exact this.symm
    have h2 : F.coeff γ • ∏ b, ((1 : L) ⊗ₜ[S.E] y b) ^ γ.1 (Sum.inr b) = (1 : L) ⊗ₜ[S.E] monomial_product_foundations γ := by
      have := map_prod (Algebra.TensorProduct.includeRight : L →ₐ[S.E] L ⊗[S.E] L)
        (fun b => y b ^ γ.1 (Sum.inr b)) Finset.univ
      simp only [Algebra.TensorProduct.includeRight_apply, map_pow] at this
      rw [← this, ← tmul_smul]
    rw [h1, h2, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, hrep, tmul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [tmul_smul, smul_tmul']
  simp only [log_height_bound]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun u _ => ?_
  rw [← sum_tmul]
  have := hH u
  simp only [H, map_sum, map_mul, aeval_C, map_prod, map_pow, aeval_X] at this
  have h0 : ∑ γ : F.support, lam γ u • ∏ a, x a ^ γ.1 (Sum.inl a) = 0 := by
    rw [← this]
    exact Finset.sum_congr rfl fun γ _ => by rw [Algebra.smul_def]
  rw [h0, zero_tmul]

private theorem product_map_commutes_with_aeval {K2 : Type} [Field K2] [Algebra S.E K2] (i i' : L →ₐ[S.E] K2) {A B : Type}
    (v : A → L) (w : B → L) (p : MvPolynomial (A ⊕ B) S.E) :
    Algebra.TensorProduct.productMap i i'
        (aeval (Sum.elim (fun l => v l ⊗ₜ[S.E] (1 : L)) fun l => (1 : L) ⊗ₜ[S.E] w l) p) =
      aeval (Sum.elim (fun l => i (v l)) fun l => i' (w l)) p := by
  rw [← AlgHom.comp_apply, comp_aeval]
  have h : (fun s => Algebra.TensorProduct.productMap i i'
      (Sum.elim (fun l => v l ⊗ₜ[S.E] (1 : L)) (fun l => (1 : L) ⊗ₜ[S.E] w l) s)) =
      Sum.elim (fun l => i (v l)) fun l => i' (w l) := by
    funext s
    cases s <;> simp
  rw [h]

private theorem lmul_commutes_with_aeval {A B : Type} (v : A → L) (w : B → L) (p : MvPolynomial (A ⊕ B) S.E) :
    Algebra.TensorProduct.lmul' S.E
        (aeval (Sum.elim (fun l => v l ⊗ₜ[S.E] (1 : L)) fun l => (1 : L) ⊗ₜ[S.E] w l) p) =
      aeval (Sum.elim v w) p := by
  rw [← AlgHom.comp_apply, comp_aeval]
  have h : (fun s => Algebra.TensorProduct.lmul' S.E
      (Sum.elim (fun l => v l ⊗ₜ[S.E] (1 : L)) (fun l => (1 : L) ⊗ₜ[S.E] w l) s)) = Sum.elim v w := by
    funext s
    cases s <;> simp
  rw [h]

theorem rho_vanishes_on_common_zeros (hσ : aeval_scaling_coefficients σ) (morphism_evaluation_at_points : nonvanishing_condition_bigraded_wronskian_height S σ) {x : Fin (S.r + 1) → L} (hx0 : x ≠ 0)
    (hx : ∀ i, aeval x (σ i) = 0) (i : S.ι) : aeval x (S.ρ i) = 0 := by
  have := nullstellensatz_over_alg_closure S (q := map (algebraMap S.k S.E) (S.ρ i)) (fun y hy0 hy => by
    obtain ⟨P, hP⟩ := morphism_evaluation_at_points y hy0 hy
    rw [aeval_map_algebraMap]
    exact gluing_data_structure_derivation_height_main.pointed_stalk_hom.compatibility_condition_extension_data_boundedness.system_aeval_vanishing S.homogeneous hP i) hx0 hx
  rwa [aeval_map_algebraMap] at this

end Transfer

section Laws

private theorem geodesic_point_bound (D : Derivation S.E L L) :
    ∃ (K2 : Type) (_ : Field K2) (_ : Algebra S.k K2) (_ : Algebra S.E K2) (_ : IsScalarTower S.k S.E K2)
      (i i' : L →ₐ[S.E] K2) (D' : Derivation S.E K2 K2), Function.Injective (Algebra.TensorProduct.productMap i i') ∧
        (∀ a, D' (i a) = i (D a)) ∧ ∀ c, D' (i' c) = 0 := by
  have : IsAlgClosed S.E := IsAlgClosure.isAlgClosed S.k
  have : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  obtain ⟨K2, _, _, _, _, i, i', hi⟩ := tensor_product_transcendence_degree.embed_two_extensions_into_common_field S.k S.E L L
  obtain ⟨D', h1, h2⟩ := polynomial_map_valuation.derivation_lift_to_tensor_product i i' hi D 0
  exact ⟨K2, inferInstance, inferInstance, inferInstance, inferInstance, i, i', D', hi, h1, fun c => by
    rw [h2, Derivation.zero_apply, map_zero]⟩

private def directional_derivative_via_partial (p : MvPolynomial (Fin (S.r + 1) ⊕ Fin (S.r + 1)) S.k) (x : Fin (S.r + 1) → L) (D : L → L) :
    L :=
  ∑ m, aeval x (const_map_witt_vector_valuation_filtration_2 (pderiv (Sum.inl m) p)) * D (x m)

private theorem commutator_of_directional_derivatives (lam : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1) ⊕ Fin (S.r + 1)) S.k)
    (o i : Fin (S.r + 1)) (x : Fin (S.r + 1) → L) (D : L → L) :
    wronskian_evaluation lam o i x D =
      aeval x (const_map_witt_vector_valuation_filtration_2 (lam o)) * directional_derivative_via_partial S (lam i) x D - aeval x (const_map_witt_vector_valuation_filtration_2 (lam i)) * directional_derivative_via_partial S (lam o) x D := by
  simp only [wronskian_evaluation, wronskian_pair_term, directional_derivative_via_partial, map_sub, map_mul, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
  congr 1 <;> exact Finset.sum_congr rfl fun m _ => by ring

private theorem product_rule_partial_deriv_sum (p q : MvPolynomial (Fin (S.r + 1) ⊕ Fin (S.r + 1)) S.k) (x : Fin (S.r + 1) → L)
    (D : L → L) :
    ∑ m, aeval (Sum.elim x x) (pderiv (Sum.inl m) (map (algebraMap S.k S.E) p * map (algebraMap S.k S.E) q)) *
        D (x m) = aeval x (const_map_witt_vector_valuation_filtration_2 p) * directional_derivative_via_partial S q x D + aeval x (const_map_witt_vector_valuation_filtration_2 q) * directional_derivative_via_partial S p x D := by
  simp only [Derivation.leibniz, pderiv_map, smul_eq_mul, map_add, map_mul, aeval_map_algebraMap, directional_derivative_via_partial,
    ← diagonal_substitution_aeval_compat, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1 <;> exact Finset.sum_congr rfl fun m _ => by ring

private theorem law_evaluation_scaling (hσ : aeval_scaling_coefficients σ) (morphism_evaluation_at_points : nonvanishing_condition_bigraded_wronskian_height S σ) (hL : separation_condition_bigraded_wronskian_height S σ law)
    {e : Fin (S.r + 1) → S.E} {orthogonal_pair_l : Fin (S.r + 1)} (he : (0 : S.G.pointed_stalk_hom S.E).compatibility_condition_extension_data_boundedness e) (he₀ : e orthogonal_pair_l = 1)
    {x : Fin (S.r + 1) → L} (hx0 : x ≠ 0) (hx : ∀ i, aeval x (σ i) = 0) (j : Fin n) (l : Fin (S.r + 1)) :
    aeval x (const_map_witt_vector_valuation_filtration_2 (law j l)) = algebraMap S.E L (e l) * aeval x (const_map_witt_vector_valuation_filtration_2 (law j orthogonal_pair_l)) := by
  have := nullstellensatz_over_alg_closure S (q := map (algebraMap S.k S.E) (const_map_witt_vector_valuation_filtration_2 (law j l)) -
    C (e l) * map (algebraMap S.k S.E) (const_map_witt_vector_valuation_filtration_2 (law j orthogonal_pair_l))) ?_ hx0 hx
  · rw [map_sub, map_mul, aeval_C, aeval_map_algebraMap, aeval_map_algebraMap, sub_eq_zero] at this
    exact this
  · intro y hy0 hy
    obtain ⟨P, hP⟩ := morphism_evaluation_at_points y hy0 hy
    have h_stabilizer_comap : P.is_pull_family σ := (gluing_data_structure_derivation_height_main.pointed_stalk_hom.compatibility_condition_extension_data_boundedness.membership_iff_range_subset hσ hP).2 hy
    obtain ⟨-, hs⟩ := hL P P y y h_stabilizer_comap h_stabilizer_comap hP hP
    rw [map_sub, map_mul, aeval_C, aeval_map_algebraMap, aeval_map_algebraMap, diagonal_substitution_aeval_compat, diagonal_substitution_aeval_compat,
      Algebra.algebraMap_self, RingHom.id_apply]
    by_cases hz : ∀ l', aeval (Sum.elim y y) (law j l') = 0
    · rw [hz l, hz orthogonal_pair_l, mul_zero, sub_zero]
    · push Not at hz
      obtain ⟨l1, l_ne_one⟩ := hz
      have h0 := hs j l1 l_ne_one
      rw [sub_self] at h0
      obtain ⟨u, -, hu⟩ := gluing_data_structure_derivation_height_main.pointed_stalk_hom.compatibility_condition_extension_data_boundedness.kernel_eq_image_pi_smul he h0
      have h1 := congrFun hu l
      have h2 := congrFun hu orthogonal_pair_l
      simp only [Pi.smul_apply, smul_eq_mul] at h1 h2
      rw [h1, h2, he₀]
      ring

private theorem partial_deriv_sum_vanishes {F : MvPolynomial (Fin (S.r + 1) ⊕ Fin (S.r + 1)) S.E}
    (hF : ∀ a b : Fin (S.r + 1) → S.E, a ≠ 0 → b ≠ 0 → (∀ i, aeval a (σ i) = 0) → (∀ i, aeval b (σ i) = 0) →
      aeval (Sum.elim a b) F = 0)
    {x : Fin (S.r + 1) → L} (hx0 : x ≠ 0) (hx : ∀ i, aeval x (σ i) = 0) (D : Derivation S.E L L) :
    ∑ m, aeval (Sum.elim x x) (pderiv (Sum.inl m) F) * D (x m) = 0 := by
  obtain ⟨K2, _, _, _, _, i, i', D', hi, hD1, local_cont_diff_congruence_2⟩ := geodesic_point_bound S D
  have hT := tensor_product_vanishing S hF hx0 hx hx0 hx
  have hK : aeval (Sum.elim (fun l => i (x l)) fun l => i' (x l)) F = 0 := by
    rw [← product_map_commutes_with_aeval S i i', hT, map_zero]
  have prod_ne_zero_2 := congrArg D' hK
  rw [derivation_extension_and_kernel_structure.module_end_int_poly_commute, map_zero, Fintype.sum_sum_type] at prod_ne_zero_2
  simp only [Sum.elim_inl, Sum.elim_inr, hD1, local_cont_diff_congruence_2, smul_zero, smul_eq_mul, mul_zero, Finset.sum_const_zero,
    add_zero] at prod_ne_zero_2
  let tt : L ⊗[S.E] L := ∑ m, aeval (Sum.elim (fun l => x l ⊗ₜ[S.E] (1 : L)) fun l => (1 : L) ⊗ₜ[S.E] x l)
    (pderiv (Sum.inl m) F) * (D (x m) ⊗ₜ[S.E] (1 : L))
  have h_norm_sq_nonneg : Algebra.TensorProduct.productMap i i' tt = 0 := by
    simp only [tt, map_sum, map_mul, product_map_commutes_with_aeval, Algebra.TensorProduct.productMap_apply_tmul, map_one,
      mul_one]
    exact prod_ne_zero_2
  have h0 : tt = 0 := hi (h_norm_sq_nonneg.trans (map_zero _).symm)
  have := congrArg (Algebra.TensorProduct.lmul' S.E) h0
  simp only [tt, map_sum, map_mul, lmul_commutes_with_aeval, Algebra.TensorProduct.lmul'_apply_tmul, mul_one, map_zero] at this
  exact this

end Laws

theorem omega_coefficient_identity (hΛ : ∀ b, S.ω.Λ b = ∅) (hσ : aeval_scaling_coefficients σ) (morphism_evaluation_at_points : nonvanishing_condition_bigraded_wronskian_height S σ) (hL : separation_condition_bigraded_wronskian_height S σ law)
    {e : Fin (S.r + 1) → S.E} {orthogonal_pair_l : Fin (S.r + 1)} (he : (0 : S.G.pointed_stalk_hom S.E).compatibility_condition_extension_data_boundedness e) (he₀ : e orthogonal_pair_l = 1)
    {o : Fin (S.r + 1)} {x : Fin (S.r + 1) → L} (hxo : x o = 1) (hx : ∀ i, aeval x (σ i) = 0)
    (D : Derivation S.E L L) (j : Fin n) (a : Fin S.ω.g) :
    aeval x (const_map_witt_vector_valuation_filtration_2 (law j orthogonal_pair_l)) ^ 2 * S.ω.gen_element_of_index_schanuel_main_existence a o x D =
      ∑ i, algebraMap S.E L (aeval e (S.ω.c a orthogonal_pair_l i)) * wronskian_evaluation (law j) orthogonal_pair_l i x D := by
  classical
  have hx0 : x ≠ 0 := fun h => by simp [h] at hxo
  set g := aeval x (const_map_witt_vector_valuation_filtration_2 (law j orthogonal_pair_l)) with def_g_def
  have is_homogeneous_2 : ∀ l, aeval x (const_map_witt_vector_valuation_filtration_2 (law j l)) = algebraMap S.E L (e l) * g := fun l =>
    law_evaluation_scaling S hσ morphism_evaluation_at_points hL he he₀ hx0 hx j l
  have hqv : ∀ l, wronskian_evaluation (law j) orthogonal_pair_l l x D =
      g * (directional_derivative_via_partial S (law j l) x D - algebraMap S.E L (e l) * directional_derivative_via_partial S (law j orthogonal_pair_l) x D) := fun l => by
    rw [commutator_of_directional_derivatives, is_homogeneous_2 l, ← def_g_def]
    ring
  by_cases hg : g = 0
  · simp only [hqv, hg]
    simp
  obtain ⟨K2, _, _, _, _, i, i', D', hi, hD1, local_cont_diff_congruence_2⟩ := geodesic_point_bound S D
  obtain ⟨Z, h_z_def⟩ : ∃ Z : Fin (S.r + 1) → L ⊗[S.E] L, Z = fun l =>
      aeval (Sum.elim (fun l => x l ⊗ₜ[S.E] (1 : L)) fun l => (1 : L) ⊗ₜ[S.E] x l)
        (map (algebraMap S.k S.E) (law j l)) := ⟨_, rfl⟩
  obtain ⟨v, h_composed_bound⟩ : ∃ v : Fin (S.r + 1) → K2, v = fun l => i (x l) := ⟨_, rfl⟩
  obtain ⟨v', v_def_x⟩ : ∃ v' : Fin (S.r + 1) → K2, v' = fun l => i' (x l) := ⟨_, rfl⟩
  obtain ⟨z, z_def_2⟩ : ∃ z : Fin (S.r + 1) → K2, z = fun l => Algebra.TensorProduct.productMap i i' (Z l) :=
    ⟨_, rfl⟩
  have hz : ∀ l, z l = aeval (Sum.elim v v') (law j l) := fun l => by
    rw [z_def_2, h_z_def, h_composed_bound, v_def_x]
    show Algebra.TensorProduct.productMap i i' (aeval (Sum.elim (fun l => x l ⊗ₜ[S.E] (1 : L))
      fun l => (1 : L) ⊗ₜ[S.E] x l) (map (algebraMap S.k S.E) (law j l))) = _
    rw [product_map_commutes_with_aeval S i i' x x, aeval_map_algebraMap]
  have h_weight_cond : ∀ l, aeval v (S.ρ l) = 0 := fun l => by
    have := congrArg (i.restrictScalars S.k) (rho_vanishes_on_common_zeros S hσ morphism_evaluation_at_points hx0 hx l)
    rw [map_zero, ← AlgHom.comp_apply, comp_aeval] at this
    rw [h_composed_bound]
    exact this
  have h_aeval_zero_6 : ∀ l, aeval v' (S.ρ l) = 0 := fun l => by
    have := congrArg (i'.restrictScalars S.k) (rho_vanishes_on_common_zeros S hσ morphism_evaluation_at_points hx0 hx l)
    rw [map_zero, ← AlgHom.comp_apply, comp_aeval] at this
    rw [v_def_x]
    exact this
  have hvo : v o = 1 := by simp [h_composed_bound, hxo]
  have h_v_eq_one_2 : v' o = 1 := by simp [v_def_x, hxo]
  obtain ⟨tree_truncation_data, h_bound_41⟩ := gluing_data_structure_derivation_height_main.pointed_stalk_hom.common_zero_gives_projective_point S.homogeneous h_weight_cond ⟨o, hΛ o, by rw [hvo]; exact one_ne_zero⟩
  obtain ⟨saturation_connectedness_transfer, h_matrix_eq_2⟩ := gluing_data_structure_derivation_height_main.pointed_stalk_hom.common_zero_gives_projective_point S.homogeneous h_aeval_zero_6 ⟨o, hΛ o, by rw [h_v_eq_one_2]; exact one_ne_zero⟩
  have h_cross_block : z orthogonal_pair_l ≠ 0 := by
    intro h0
    apply hg
    have h1 : Z orthogonal_pair_l = 0 := hi ((congrFun z_def_2 orthogonal_pair_l).symm.trans h0 |>.trans (map_zero _).symm)
    have := congrArg (Algebra.TensorProduct.lmul' S.E) h1
    rw [h_z_def, map_zero] at this
    beta_reduce at this
    rw [lmul_commutes_with_aeval, aeval_map_algebraMap] at this
    rw [def_g_def, diagonal_substitution_aeval_compat]
    exact this
  obtain ⟨j', l', hjl⟩ := S.G.complete K2 tree_truncation_data saturation_connectedness_transfer v v' h_bound_41 h_matrix_eq_2
  let w : Fin (S.r + 1) → K2 := fun l => aeval (Sum.elim v v') (S.G.law j' l)
  have hw : ((S.G.group K2).sub tree_truncation_data saturation_connectedness_transfer).compatibility_condition_extension_data_boundedness w := S.G.sound K2 tree_truncation_data saturation_connectedness_transfer v v' h_bound_41 h_matrix_eq_2 j' l' hjl
  have exists_orthogonal_nilpotent_element : ∀ a b, z a * w b = z b * w a := by
    intro a b
    let N : MvPolynomial (Fin (S.r + 1) ⊕ Fin (S.r + 1)) S.E :=
      map (algebraMap S.k S.E) (law j a) * map (algebraMap S.k S.E) (S.G.law j' b) -
        map (algebraMap S.k S.E) (law j b) * map (algebraMap S.k S.E) (S.G.law j' a)
    have hN : ∀ a0 index_three : Fin (S.r + 1) → S.E, a0 ≠ 0 → index_three ≠ 0 → (∀ i, aeval a0 (σ i) = 0) →
        (∀ i, aeval index_three (σ i) = 0) → aeval (Sum.elim a0 index_three) N = 0 := by
      intro a0 index_three ha0 corollary_Q ha hb
      obtain ⟨P, hP⟩ := morphism_evaluation_at_points a0 ha0 ha
      obtain ⟨Q, hQ⟩ := morphism_evaluation_at_points index_three corollary_Q hb
      obtain ⟨-, hs⟩ := hL P Q a0 index_three ((gluing_data_structure_derivation_height_main.pointed_stalk_hom.compatibility_condition_extension_data_boundedness.membership_iff_range_subset hσ hP).2 ha)
        ((gluing_data_structure_derivation_height_main.pointed_stalk_hom.compatibility_condition_extension_data_boundedness.membership_iff_range_subset hσ hQ).2 hb) hP hQ
      simp only [N, map_sub, map_mul, aeval_map_algebraMap]
      by_cases coordinate_satisfies_H : ∀ l, aeval (Sum.elim a0 index_three) (law j l) = 0
      · rw [coordinate_satisfies_H a, coordinate_satisfies_H b]
        ring
      by_cases hz2 : ∀ l, aeval (Sum.elim a0 index_three) (S.G.law j' l) = 0
      · rw [hz2 a, hz2 b]
        ring
      push Not at coordinate_satisfies_H hz2
      obtain ⟨l1, l_ne_one⟩ := coordinate_satisfies_H
      obtain ⟨q_times_H1_times_exp_le_H1_pi, linear_le_tower⟩ := hz2
      obtain ⟨u, -, hu⟩ := gluing_data_structure_derivation_height_main.pointed_stalk_hom.compatibility_condition_extension_data_boundedness.kernel_eq_image_pi_smul (hs j l1 l_ne_one) (S.G.sound S.E P Q a0 index_three hP hQ j' q_times_H1_times_exp_le_H1_pi linear_le_tower)
      have h1 := congrFun hu a
      have h2 := congrFun hu b
      simp only [Pi.smul_apply, smul_eq_mul] at h1 h2
      rw [h1, h2]
      ring
    have hT := tensor_product_vanishing S hN hx0 hx hx0 hx
    have hK := congrArg (Algebra.TensorProduct.productMap i i') hT
    rw [product_map_commutes_with_aeval, map_zero] at hK
    simp only [N, map_sub, map_mul, aeval_map_algebraMap] at hK
    rw [hz a, hz b]
    rw [← h_composed_bound, ← v_def_x] at hK
    exact sub_eq_zero.mp hK
  have hwo : w orthogonal_pair_l ≠ 0 := by
    intro h0
    apply hw.ne_zero_of_equiv
    funext b
    have := exists_orthogonal_nilpotent_element orthogonal_pair_l b
    rw [h0, mul_zero] at this
    exact (mul_eq_zero.mp this).resolve_left h_cross_block
  let int_to_rat_matrix_ring_hom : Fin (S.r + 1) → K2 := fun l => z l / z orthogonal_pair_l
  have ring_hom_eq : int_to_rat_matrix_ring_hom = (w orthogonal_pair_l)⁻¹ • w := funext fun l => by
    simp only [int_to_rat_matrix_ring_hom, Pi.smul_apply, smul_eq_mul]
    rw [div_eq_iff h_cross_block]
    have := exists_orthogonal_nilpotent_element orthogonal_pair_l l
    field_simp
    linear_combination -this
  have h_house_bound_2 : ((S.G.group K2).sub tree_truncation_data saturation_connectedness_transfer).compatibility_condition_extension_data_boundedness int_to_rat_matrix_ring_hom := by
    rw [ring_hom_eq]
    exact hw.smul (inv_ne_zero hwo)
  have base_point_condition_3 : S.ω.base_point_condition orthogonal_pair_l int_to_rat_matrix_ring_hom := ⟨hΛ orthogonal_pair_l, div_self h_cross_block, gluing_data_structure_derivation_height_main.pointed_stalk_hom.compatibility_condition_extension_data_boundedness.system_aeval_vanishing S.homogeneous h_house_bound_2⟩
  have h_v_cond : S.ω.base_point_condition o v := ⟨hΛ o, hvo, h_weight_cond⟩
  have h_base_point_cond_2 : S.ω.base_point_condition o v' := ⟨hΛ o, h_v_eq_one_2, h_aeval_zero_6⟩
  let D2 : Derivation S.k K2 K2 := D'.restrictScalars S.k
  have group_convolution_form := (gluing_data_structure_derivation_height_main.group_structure_data.submodule_x S.G S.homogeneous a D2).map_sub tree_truncation_data saturation_connectedness_transfer
  rw [gluing_data_structure_derivation_height_main.group_structure_data.p_map_decomposition S.G S.homogeneous a D2 h_bound_41 h_v_cond,
    gluing_data_structure_derivation_height_main.group_structure_data.p_map_decomposition S.G S.homogeneous a D2 h_matrix_eq_2 h_base_point_cond_2] at group_convolution_form
  erw [gluing_data_structure_derivation_height_main.group_structure_data.p_map_decomposition S.G S.homogeneous a D2 h_house_bound_2 base_point_condition_3] at group_convolution_form
  have h_tensor_eval_zero : S.ω.gen_element_of_index_schanuel_main_existence a o v' D2 = 0 := by
    unfold gluing_data_structure_derivation_height_main.gen_element_of_index_schanuel_main_existence
    refine Finset.sum_eq_zero fun l _ => ?_
    show aeval v' (S.ω.c a o l) * D' (v' l) = 0
    simp only [v_def_x, local_cont_diff_congruence_2, mul_zero]
  have hcomm : ∀ q : MvPolynomial (Fin (S.r + 1)) S.k, aeval v q = i (aeval x q) := fun q => by
    have := (AlgHom.comp_apply (i.restrictScalars S.k) (aeval x) q).symm
    rw [comp_aeval] at this
    rw [h_composed_bound]
    exact this.symm
  have val_nonzero : S.ω.gen_element_of_index_schanuel_main_existence a o v D2 = i (S.ω.gen_element_of_index_schanuel_main_existence a o x D) := by
    unfold gluing_data_structure_derivation_height_main.gen_element_of_index_schanuel_main_existence
    rw [map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    show aeval v (S.ω.c a o l) * D' (v l) = _
    rw [hcomm, map_mul]
    congr 1
    simp only [h_composed_bound, hD1]
  rw [h_tensor_eval_zero, sub_zero, val_nonzero] at group_convolution_form
  set ζ := z orthogonal_pair_l with hζ
  have h_ring_hom_eq : int_to_rat_matrix_ring_hom = ζ⁻¹ • z := funext fun l => by
    simp only [int_to_rat_matrix_ring_hom, Pi.smul_apply, smul_eq_mul, div_eq_inv_mul, hζ]
  have implies_euclidean_plane : ζ ^ (S.ω.M + 2) * i (S.ω.gen_element_of_index_schanuel_main_existence a o x D) =
      ∑ l, aeval z (S.ω.c a orthogonal_pair_l l) * (ζ * D' (z l) - z l * D' ζ) := by
    rw [← group_convolution_form]
    unfold gluing_data_structure_derivation_height_main.gen_element_of_index_schanuel_main_existence
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    show ζ ^ (S.ω.M + 2) * (aeval int_to_rat_matrix_ring_hom (S.ω.c a orthogonal_pair_l l) * D' (int_to_rat_matrix_ring_hom l)) = _
    have hA : aeval int_to_rat_matrix_ring_hom (S.ω.c a orthogonal_pair_l l) = (ζ⁻¹) ^ S.ω.M * aeval z (S.ω.c a orthogonal_pair_l l) := by
      rw [h_ring_hom_eq, aeval_homogeneous_scaling_valuation_subring_evaluation_bounds (S.ω.homogeneous a orthogonal_pair_l l)]
    have hC : int_to_rat_matrix_ring_hom l * ζ = z l := div_mul_cancel₀ (z l) h_cross_block
    have hB : ζ * D' (int_to_rat_matrix_ring_hom l) = D' (z l) - int_to_rat_matrix_ring_hom l * D' ζ := by
      have h := D'.leibniz (int_to_rat_matrix_ring_hom l) ζ
      rw [hC, smul_eq_mul, smul_eq_mul] at h
      rw [h]
      ring
    have hP : ζ ^ (S.ω.M + 2) * (ζ⁻¹) ^ S.ω.M = ζ ^ 2 := by
      rw [pow_add, mul_comm (ζ ^ S.ω.M), mul_assoc, ← mul_pow, mul_inv_cancel₀ h_cross_block, one_pow, mul_one]
    linear_combination (ζ ^ (S.ω.M + 2) * D' (int_to_rat_matrix_ring_hom l)) * hA + (aeval z (S.ω.c a orthogonal_pair_l l) * D' (int_to_rat_matrix_ring_hom l)) * hP +
      (aeval z (S.ω.c a orthogonal_pair_l l) * ζ) * hB - (aeval z (S.ω.c a orthogonal_pair_l l) * D' ζ) * hC
  rw [hζ] at implies_euclidean_plane
  obtain ⟨constant_on_preconnected_set, h_exists_12⟩ : ∃ constant_on_preconnected_set : Fin (S.r + 1) → L ⊗[S.E] L, constant_on_preconnected_set = fun l => ∑ m,
      aeval (Sum.elim (fun l => x l ⊗ₜ[S.E] (1 : L)) fun l => (1 : L) ⊗ₜ[S.E] x l)
        (pderiv (Sum.inl m) (map (algebraMap S.k S.E) (law j l))) * (D (x m) ⊗ₜ[S.E] (1 : L)) := ⟨_, rfl⟩
  have analytic_const_impl : ∀ l, Algebra.TensorProduct.productMap i i' (constant_on_preconnected_set l) = D' (z l) := fun l => by
    rw [hz l, (aeval_map_algebraMap S.E _ _).symm, derivation_extension_and_kernel_structure.module_end_int_poly_commute, Fintype.sum_sum_type, h_exists_12]
    simp only [Sum.elim_inl, Sum.elim_inr, h_composed_bound, v_def_x, hD1, local_cont_diff_congruence_2, smul_zero, smul_eq_mul, mul_zero,
      Finset.sum_const_zero, add_zero, map_sum, map_mul, product_map_commutes_with_aeval,
      Algebra.TensorProduct.productMap_apply_tmul, map_one, mul_one]
  have nonvanishing_rep : ∀ l, Algebra.TensorProduct.productMap i i' (Z l) = z l := fun l => by rw [z_def_2]
  have h_span_ideal : ∀ l, Algebra.TensorProduct.productMap i i' (aeval Z (map (algebraMap S.k S.E) (S.ω.c a orthogonal_pair_l l))) =
      aeval z (S.ω.c a orthogonal_pair_l l) := fun l => by
    rw [← AlgHom.comp_apply, comp_aeval, aeval_map_algebraMap, z_def_2]
  have complex_sign_to_zmod2 : Algebra.TensorProduct.productMap i i' (S.ω.gen_element_of_index_schanuel_main_existence a o x D ⊗ₜ[S.E] (1 : L)) =
      i (S.ω.gen_element_of_index_schanuel_main_existence a o x D) := by
    rw [Algebra.TensorProduct.productMap_apply_tmul, map_one, mul_one]
  obtain ⟨linear_combination_map_modular_lift_approximations, h_tendsto_2⟩ : ∃ linear_combination_map_modular_lift_approximations : L ⊗[S.E] L, linear_combination_map_modular_lift_approximations = Z orthogonal_pair_l ^ (S.ω.M + 2) * (S.ω.gen_element_of_index_schanuel_main_existence a o x D ⊗ₜ[S.E] (1 : L)) -
      ∑ l, aeval Z (map (algebraMap S.k S.E) (S.ω.c a orthogonal_pair_l l)) * (Z orthogonal_pair_l * constant_on_preconnected_set l - Z l * constant_on_preconnected_set orthogonal_pair_l) := ⟨_, rfl⟩
  have valuation_subring_integral_2 : linear_combination_map_modular_lift_approximations = 0 := by
    apply hi
    rw [map_zero, h_tendsto_2, map_sub, map_mul, map_pow, map_sum, complex_sign_to_zmod2, nonvanishing_rep]
    simp only [map_mul, map_sub, h_span_ideal, analytic_const_impl, nonvanishing_rep]
    linear_combination implies_euclidean_plane
  have hypothesis_15 : ∀ l, Algebra.TensorProduct.lmul' S.E (Z l) = algebraMap S.E L (e l) * g := fun l => by
    rw [h_z_def]
    beta_reduce
    rw [lmul_commutes_with_aeval, aeval_map_algebraMap, ← diagonal_substitution_aeval_compat, is_homogeneous_2 l]
  have h_lmul_eq_directional : ∀ l, Algebra.TensorProduct.lmul' S.E (constant_on_preconnected_set l) = directional_derivative_via_partial S (law j l) x D := fun l => by
    rw [h_exists_12]
    beta_reduce
    rw [map_sum]
    unfold directional_derivative_via_partial
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [map_mul, lmul_commutes_with_aeval, Algebra.TensorProduct.lmul'_apply_tmul, mul_one, pderiv_map, aeval_map_algebraMap,
      diagonal_substitution_aeval_compat]
  have hcx : ∀ l, Algebra.TensorProduct.lmul' S.E (aeval Z (map (algebraMap S.k S.E) (S.ω.c a orthogonal_pair_l l))) =
      g ^ S.ω.M * algebraMap S.E L (aeval e (S.ω.c a orthogonal_pair_l l)) := fun l => by
    rw [← AlgHom.comp_apply, comp_aeval, aeval_map_algebraMap]
    simp only [hypothesis_15]
    rw [show (fun l => algebraMap S.E L (e l) * g) = g • (algebraMap S.E L ∘ e) from
      funext fun l => by simp [mul_comm], aeval_homogeneous_scaling_valuation_subring_evaluation_bounds (S.ω.homogeneous a orthogonal_pair_l l),
      aeval_algebraMap_apply L e]
  have complexification_tensor_lift : Algebra.TensorProduct.lmul' S.E linear_combination_map_modular_lift_approximations = g ^ (S.ω.M + 2) * S.ω.gen_element_of_index_schanuel_main_existence a o x D -
      ∑ l, (g ^ S.ω.M * algebraMap S.E L (aeval e (S.ω.c a orthogonal_pair_l l))) *
        (g * directional_derivative_via_partial S (law j l) x D - (algebraMap S.E L (e l) * g) * directional_derivative_via_partial S (law j orthogonal_pair_l) x D) := by
    rw [h_tendsto_2, map_sub, map_mul, map_pow, map_sum, hypothesis_15, Algebra.TensorProduct.lmul'_apply_tmul, mul_one, he₀,
      map_one, one_mul]
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_mul, hcx, map_sub, map_mul, map_mul, hypothesis_15, hypothesis_15, h_lmul_eq_directional, h_lmul_eq_directional, he₀, map_one, one_mul]
  have hfin := complexification_tensor_lift.symm.trans ((congrArg (Algebra.TensorProduct.lmul' S.E) valuation_subring_integral_2).trans (map_zero _))
  simp only [hqv]
  apply mul_left_cancel₀ (pow_ne_zero S.ω.M hg)
  rw [Finset.mul_sum]
  have hsum : ∑ l, g ^ S.ω.M * (algebraMap S.E L (aeval e (S.ω.c a orthogonal_pair_l l)) *
      (g * (directional_derivative_via_partial S (law j l) x D - algebraMap S.E L (e l) * directional_derivative_via_partial S (law j orthogonal_pair_l) x D))) =
      ∑ l, (g ^ S.ω.M * algebraMap S.E L (aeval e (S.ω.c a orthogonal_pair_l l))) *
        (g * directional_derivative_via_partial S (law j l) x D - (algebraMap S.E L (e l) * g) * directional_derivative_via_partial S (law j orthogonal_pair_l) x D) :=
    Finset.sum_congr rfl fun l _ => by ring
  rw [hsum]
  linear_combination hfin

theorem law_symmetry (hσ : aeval_scaling_coefficients σ) (morphism_evaluation_at_points : nonvanishing_condition_bigraded_wronskian_height S σ) (hL : separation_condition_bigraded_wronskian_height S σ law)
    {e : Fin (S.r + 1) → S.E} {orthogonal_pair_l : Fin (S.r + 1)} (he : (0 : S.G.pointed_stalk_hom S.E).compatibility_condition_extension_data_boundedness e) (he₀ : e orthogonal_pair_l = 1)
    {x : Fin (S.r + 1) → L} (hx0 : x ≠ 0) (hx : ∀ i, aeval x (σ i) = 0) (D : Derivation S.E L L) (j j' : Fin n)
    (i : Fin (S.r + 1)) :
    aeval x (const_map_witt_vector_valuation_filtration_2 (law j' orthogonal_pair_l)) ^ 2 * wronskian_evaluation (law j) orthogonal_pair_l i x D =
      aeval x (const_map_witt_vector_valuation_filtration_2 (law j orthogonal_pair_l)) ^ 2 * wronskian_evaluation (law j') orthogonal_pair_l i x D := by
  let M : MvPolynomial (Fin (S.r + 1) ⊕ Fin (S.r + 1)) S.E :=
    map (algebraMap S.k S.E) (law j i) * map (algebraMap S.k S.E) (law j' orthogonal_pair_l) -
      map (algebraMap S.k S.E) (law j' i) * map (algebraMap S.k S.E) (law j orthogonal_pair_l)
  have hM : ∀ a b : Fin (S.r + 1) → S.E, a ≠ 0 → b ≠ 0 → (∀ i, aeval a (σ i) = 0) → (∀ i, aeval b (σ i) = 0) →
      aeval (Sum.elim a b) M = 0 := by
    intro a b ha0 corollary_Q ha hb
    obtain ⟨P, hP⟩ := morphism_evaluation_at_points a ha0 ha
    obtain ⟨Q, hQ⟩ := morphism_evaluation_at_points b corollary_Q hb
    obtain ⟨-, hs⟩ := hL P Q a b ((gluing_data_structure_derivation_height_main.pointed_stalk_hom.compatibility_condition_extension_data_boundedness.membership_iff_range_subset hσ hP).2 ha) ((gluing_data_structure_derivation_height_main.pointed_stalk_hom.compatibility_condition_extension_data_boundedness.membership_iff_range_subset hσ hQ).2 hb)
      hP hQ
    simp only [M, map_sub, map_mul, aeval_map_algebraMap]
    by_cases hz : ∀ l, aeval (Sum.elim a b) (law j l) = 0
    · rw [hz i, hz orthogonal_pair_l]
      ring
    by_cases hz' : ∀ l, aeval (Sum.elim a b) (law j' l) = 0
    · rw [hz' i, hz' orthogonal_pair_l]
      ring
    push Not at hz hz'
    obtain ⟨l1, l_ne_one⟩ := hz
    obtain ⟨q_times_H1_times_exp_le_H1_pi, linear_le_tower⟩ := hz'
    obtain ⟨u, -, hu⟩ := gluing_data_structure_derivation_height_main.pointed_stalk_hom.compatibility_condition_extension_data_boundedness.kernel_eq_image_pi_smul (hs j l1 l_ne_one) (hs j' q_times_H1_times_exp_le_H1_pi linear_le_tower)
    have h1 := congrFun hu i
    have h2 := congrFun hu orthogonal_pair_l
    simp only [Pi.smul_apply, smul_eq_mul] at h1 h2
    rw [h1, h2]
    ring
  have hd := partial_deriv_sum_vanishes S hM hx0 hx D
  simp only [M, map_sub, Finset.sum_sub_distrib, sub_mul] at hd
  rw [product_rule_partial_deriv_sum, product_rule_partial_deriv_sum] at hd
  rw [commutator_of_directional_derivatives, commutator_of_directional_derivatives, law_evaluation_scaling S hσ morphism_evaluation_at_points hL he he₀ hx0 hx j i,
    law_evaluation_scaling S hσ morphism_evaluation_at_points hL he he₀ hx0 hx j' i]
  rw [law_evaluation_scaling S hσ morphism_evaluation_at_points hL he he₀ hx0 hx j i, law_evaluation_scaling S hσ morphism_evaluation_at_points hL he he₀ hx0 hx j' i] at hd
  linear_combination (aeval x (const_map_witt_vector_valuation_filtration_2 (law j orthogonal_pair_l)) * aeval x (const_map_witt_vector_valuation_filtration_2 (law j' orthogonal_pair_l))) * hd

end valuation_height_bounds_4.derivation_height_main.bigraded_wronskian_height
