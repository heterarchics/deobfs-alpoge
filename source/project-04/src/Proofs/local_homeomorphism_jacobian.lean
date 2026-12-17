import Proofs.hypothesis_chain_props

noncomputable section

open Set Topology

namespace bounded_height_framework.height_bound_conjectures_2.adelic_structure

open main_multivariable_approximation (complex_vector_main_multivariable_approximation)

variable {k K : Type} [Field k] [Field K] [Algebra k K] [Algebra k ℂ]

private theorem alg_hom_val_coeq_discriminant_height_main_3 {A : Subalgebra k K} (φ : complex_points_of_subalgebra A) (a : A) :
    φ.val (a : K) = (show A →ₐ[k] ℂ from φ) a := by
  unfold complex_points_of_subalgebra.val
  simp [a.2]

private theorem aeval_commutes_with_alg_hom_discriminant_height_main {A : Subalgebra k K} {σ : Type} (x : σ → K) (hx : ∀ s, x s ∈ A)
    (φ : complex_points_of_subalgebra A) (P : MvPolynomial σ k) :
    MvPolynomial.aeval (complex_points_of_subalgebra.to_int_finsupp x φ) P = φ.val (MvPolynomial.aeval x P) := by
  let xA : σ → A := fun s => ⟨x s, hx s⟩
  have h : MvPolynomial.aeval x P = ((MvPolynomial.aeval xA P : A) : K) := by
    rw [← A.val_apply, MvPolynomial.comp_aeval_apply]
    rfl
  rw [h, alg_hom_val_coeq_discriminant_height_main_3, MvPolynomial.comp_aeval_apply]
  exact congrArg (fun v => MvPolynomial.aeval v P) (funext fun s => alg_hom_val_coeq_discriminant_height_main_3 φ (xA s))

private theorem mv_polynomial_has_strict_fderiv {σ : Type} [Fintype σ] [DecidableEq σ]
    (P : MvPolynomial σ k) (w : σ → ℂ) :
    HasStrictFDerivAt (fun u : σ → ℂ => MvPolynomial.aeval u P)
      (∑ s, MvPolynomial.aeval w (MvPolynomial.pderiv s P) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : σ => ℂ) s) w := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simpa using hasStrictFDerivAt_const (algebraMap k ℂ a) w
  | add p q hp hq =>
    simp only [map_add, add_smul, Finset.sum_add_distrib]
    exact hp.add hq
  | mul_X p i hp =>
    have h := hp.mul (hasStrictFDerivAt_apply i w)
    convert h using 1
    · funext u
      simp
    · ext v
      simp [Derivation.leibniz, Pi.single_apply, mul_add, Finset.sum_add_distrib, Finset.mul_sum,
        apply_ite (MvPolynomial.aeval w), mul_left_comm, mul_comm]

private theorem is_local_homeomorph_from_jacobian {A : Subalgebra k K} {n M : ℕ} (z : Fin n → K)
    (x : Fin M → K) (hA : ∀ s, Sum.elim z x s ∈ A) (f : Fin M → MvPolynomial (Fin n ⊕ Fin M) k)
    (g : MvPolynomial (Fin n ⊕ Fin M) k)
    (hf : ∀ i, MvPolynomial.aeval (Sum.elim z x) (f i) = 0 ∧ ∀ j,
      MvPolynomial.aeval (Sum.elim z x) (MvPolynomial.pderiv (Sum.inr j) (f i)) = if i = j then 1 else 0)
    (hg : MvPolynomial.aeval (Sum.elim z x) g = 1)
    (hrel : ∀ h, MvPolynomial.aeval (Sum.elim z x) h = 0 → g * h ∈ Ideal.span (range f))
    (h_next_component : IsEmbedding (complex_points_of_subalgebra.to_int_finsupp (Sum.elim z x) : complex_points_of_subalgebra A → Fin n ⊕ Fin M → ℂ))
    (hrange : range (complex_points_of_subalgebra.to_int_finsupp (Sum.elim z x) : complex_points_of_subalgebra A → Fin n ⊕ Fin M → ℂ) =
      {v | ∀ h : MvPolynomial (Fin n ⊕ Fin M) k, MvPolynomial.aeval (Sum.elim z x) h = 0 →
        MvPolynomial.aeval v h = 0}) :
    IsLocalHomeomorph (complex_points_of_subalgebra.to_int_finsupp z : complex_points_of_subalgebra A → complex_vector_main_multivariable_approximation n) := by
  classical
  let e : complex_points_of_subalgebra A → Fin n ⊕ Fin M → ℂ := complex_points_of_subalgebra.to_int_finsupp (Sum.elim z x)
  have complex_sign_to_zmod2 : ∀ (φ : complex_points_of_subalgebra A) (P : MvPolynomial (Fin n ⊕ Fin M) k),
      MvPolynomial.aeval (e φ) P = φ.val (MvPolynomial.aeval (Sum.elim z x) P) :=
    fun φ P => aeval_commutes_with_alg_hom_discriminant_height_main _ hA φ P
  have house_zero_eq_zero_house_function_and_theta_polynomials : ∀ φ : complex_points_of_subalgebra A, φ.val 0 = 0 := fun φ =>
    (alg_hom_val_coeq_discriminant_height_main_3 φ 0).trans (map_zero (show A →ₐ[k] ℂ from φ))
  have house_one_le_one_house_function_and_theta_polynomials : ∀ φ : complex_points_of_subalgebra A, φ.val 1 = 1 := fun φ =>
    (alg_hom_val_coeq_discriminant_height_main_3 φ 1).trans (map_one (show A →ₐ[k] ℂ from φ))
  have hmem : ∀ w : Fin n ⊕ Fin M → ℂ, (∀ j, MvPolynomial.aeval w (f j) = 0) →
      MvPolynomial.aeval w g ≠ 0 → w ∈ range e := by
    intro w hw h_approx_bound_10
    rw [hrange]
    intro h hh
    have existence_of_differentiable_determinant_function : Ideal.span (range f) ≤ RingHom.ker (MvPolynomial.aeval w : _ →ₐ[k] ℂ) := by
      rw [Ideal.span_le]
      rintro _ ⟨j, rfl⟩
      exact hw j
    have h0 := existence_of_differentiable_determinant_function (hrel h hh)
    rw [RingHom.mem_ker, map_mul] at h0
    exact (mul_eq_zero.mp h0).resolve_left h_approx_bound_10
  let F : (Fin n ⊕ Fin M → ℂ) → Fin n ⊕ Fin M → ℂ := fun u s =>
    Sum.elim (fun i => u (Sum.inl i)) (fun j => MvPolynomial.aeval u (f j)) s
  let ι : complex_vector_main_multivariable_approximation n → Fin n ⊕ Fin M → ℂ := fun ζ => Sum.elim ζ fun _ => 0
  have hι : Continuous ι := continuous_pi fun s => by
    rcases s with i | j
    · exact continuous_apply i
    · exact continuous_const
  have factorization_eq_2 : ∀ φ : complex_points_of_subalgebra A, F (e φ) = ι (complex_points_of_subalgebra.to_int_finsupp z φ) := fun φ => by
    funext s
    rcases s with i | j
    · rfl
    · change MvPolynomial.aeval (e φ) (f j) = 0
      rw [complex_sign_to_zmod2, (hf j).1, house_zero_eq_zero_house_function_and_theta_polynomials]
  have alg_elem_in_bot_over_alg_closed : Continuous fun u : Fin n ⊕ Fin M → ℂ => MvPolynomial.aeval u g :=
    continuous_iff_continuousAt.2 fun u => (mv_polynomial_has_strict_fderiv g u).continuousAt
  refine IsLocalHomeomorph.mk _ fun p => ?_
  have : Nonempty (complex_points_of_subalgebra A) := ⟨p⟩
  let L : Fin n ⊕ Fin M → (Fin n ⊕ Fin M → ℂ) →L[ℂ] ℂ := Sum.elim
    (fun i => ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ⊕ Fin M => ℂ) (Sum.inl i))
    (fun j => ∑ s, MvPolynomial.aeval (e p) (MvPolynomial.pderiv s (f j)) •
      ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ⊕ Fin M => ℂ) s)
  have hL : HasStrictFDerivAt F (ContinuousLinearMap.pi L) (e p) := by
    refine hasStrictFDerivAt_pi.2 fun s => ?_
    rcases s with i | j
    · exact hasStrictFDerivAt_apply (Sum.inl i) (e p)
    · exact mv_polynomial_has_strict_fderiv (f j) (e p)
  have primrec_comp : ∀ j l, MvPolynomial.aeval (e p) (MvPolynomial.pderiv (Sum.inr l) (f j)) =
      if j = l then 1 else 0 := by
    intro j l
    rw [complex_sign_to_zmod2, (hf j).2 l]
    split_ifs
    · exact house_one_le_one_house_function_and_theta_polynomials p
    · exact house_zero_eq_zero_house_function_and_theta_polynomials p
  have hinj : Function.Injective (ContinuousLinearMap.pi L) := by
    rw [injective_iff_map_eq_zero]
    intro h hh
    have hl : ∀ i, h (Sum.inl i) = 0 := fun i => congrFun hh (Sum.inl i)
    funext s
    rcases s with i | j
    · exact hl i
    · have hj := congrFun hh (Sum.inr j)
      simpa [L, Fintype.sum_sum_type, hl, primrec_comp] using hj
  let Le := (LinearEquiv.ofInjectiveEndo (ContinuousLinearMap.pi L :
    (Fin n ⊕ Fin M → ℂ) →ₗ[ℂ] Fin n ⊕ Fin M → ℂ) hinj).toContinuousLinearEquiv
  have h_measure_bound_3 : (Le : (Fin n ⊕ Fin M → ℂ) →L[ℂ] Fin n ⊕ Fin M → ℂ) = ContinuousLinearMap.pi L := by
    ext1 u
    rfl
  have hF : HasStrictFDerivAt F (Le : (Fin n ⊕ Fin M → ℂ) →L[ℂ] Fin n ⊕ Fin M → ℂ) (e p) :=
    h_measure_bound_3 ▸ hL
  let Φ := hF.toOpenPartialHomeomorph F
  have hΦ : ∀ w, Φ w = F w := fun w => congrFun hF.toOpenPartialHomeomorph_coe w
  let S : Set (Fin n ⊕ Fin M → ℂ) := Φ.source ∩ {w | MvPolynomial.aeval w g ≠ 0}
  have hS : IsOpen S := Φ.open_source.inter (isOpen_ne_fun alg_elem_in_bot_over_alg_closed continuous_const)
  let W : Set (complex_vector_main_multivariable_approximation n) := ι ⁻¹' (Φ '' S)
  have hW : IsOpen W := (Φ.isOpen_image_of_subset_source hS inter_subset_left).preimage hι
  have hW' : ∀ ζ ∈ W, Φ.symm (ι ζ) ∈ S ∧ e (Function.invFun e (Φ.symm (ι ζ))) = Φ.symm (ι ζ) ∧
      F (Φ.symm (ι ζ)) = ι ζ := by
    rintro ζ ⟨w, w_in_s, zeta_pos_x⟩
    have h_nested_poly_bounded : F w = ι ζ := by rw [← hΦ]; exact zeta_pos_x
    rw [← zeta_pos_x, Φ.left_inv w_in_s.1]
    exact ⟨w_in_s, Function.invFun_eq (hmem w (fun j => congrFun h_nested_poly_bounded (Sum.inr j)) w_in_s.2), (hΦ w).symm⟩
  let E : OpenPartialHomeomorph (complex_points_of_subalgebra A) (complex_vector_main_multivariable_approximation n) :=
    { toFun := complex_points_of_subalgebra.to_int_finsupp z
      invFun := fun ζ => Function.invFun e (Φ.symm (ι ζ))
      source := e ⁻¹' S
      target := W
      map_source' := fun φ hφ => ⟨e φ, hφ, by rw [hΦ, factorization_eq_2]⟩
      map_target' := fun ζ hζ => by
        change e _ ∈ S
        rw [(hW' ζ hζ).2.1]
        exact (hW' ζ hζ).1
      left_inv' := fun φ hφ => by
        rw [← factorization_eq_2, ← hΦ, Φ.left_inv hφ.1]
        exact Function.leftInverse_invFun h_next_component.injective φ
      right_inv' := fun ζ hζ => by
        obtain ⟨-, h1, h2⟩ := hW' ζ hζ
        funext i
        change e (Function.invFun e (Φ.symm (ι ζ))) (Sum.inl i) = ζ i
        rw [h1]
        exact congrFun h2 (Sum.inl i)
      open_source := hS.preimage h_next_component.continuous
      open_target := hW
      continuousOn_toFun :=
        (continuous_pi fun i => (continuous_apply (Sum.inl i)).comp h_next_component.continuous).continuousOn
      continuousOn_invFun := by
        rw [h_next_component.isInducing.continuousOn_iff]
        refine ContinuousOn.congr (Φ.continuousOn_symm.comp hι.continuousOn ?_) fun ζ hζ =>
          (hW' ζ hζ).2.1
        rintro ζ ⟨w, hw, zeta_pos_x⟩
        rw [← zeta_pos_x]
        exact Φ.map_source hw.1 }
  refine ⟨E, ⟨hF.mem_toOpenPartialHomeomorph_source, ?_⟩, fun _ _ => rfl⟩
  change MvPolynomial.aeval (e p) g ≠ 0
  rw [complex_sign_to_zmod2, hg, house_one_le_one_house_function_and_theta_polynomials]
  exact one_ne_zero

theorem main_result_via_three_hypotheses : inverse_implies_local_homeomorphism_from_transcendence_basis := by
  intro h_remainder_22 hSpace k K _ _ _ _ n d y A _ z a hfg eventually_near_zero_2 product_valuation_bound_relation_valuation_construction
  have : CharZero k := (algebraMap k ℂ).charZero
  obtain ⟨t, ht⟩ := hfg
  let x : Fin t.card → K := fun j => (t.equivFin.symm j : K)
  have hrx : range x = (t : Set K) := by
    ext w
    constructor
    · rintro ⟨j, rfl⟩
      exact (t.equivFin.symm j).2
    · intro hw
      exact ⟨t.equivFin ⟨w, hw⟩, by simp [x]⟩
  have h_z_in_analytic : ∀ i, z i ∈ A := fun i => (eventually_near_zero_2.2.mem i).1
  have hxA : ∀ j, x j ∈ A := fun j => ht ▸ Algebra.subset_adjoin (t.equivFin.symm j).2
  have hadj : Algebra.adjoin k (range (Sum.elim z x)) = A := by
    rw [Set.Sum.elim_range, hrx]
    apply le_antisymm
    · rw [Algebra.adjoin_le_iff]
      rintro _ (⟨i, rfl⟩ | hw)
      · exact h_z_in_analytic i
      · exact ht ▸ Algebra.subset_adjoin hw
    · rw [← ht]
      exact Algebra.adjoin_mono subset_union_right
  obtain ⟨f, g, hf, hg, hrel⟩ :=
    h_remainder_22 k K n t.card A z x hadj eventually_near_zero_2.1 product_valuation_bound_relation_valuation_construction fun j => eventually_near_zero_2.2.span (x j) (hxA j)
  obtain ⟨h_next_component, hrange⟩ := hSpace k K (Fin n ⊕ Fin t.card) A (Sum.elim z x) hadj
  exact is_local_homeomorph_from_jacobian z x (fun s => s.rec h_z_in_analytic hxA) f g hf hg hrel
    h_next_component.isEmbedding hrange

end bounded_height_framework.height_bound_conjectures_2.adelic_structure
