import Proofs.witt_vector_monomial_evaluation_2
import Proofs.witt_system_frobenius

section

noncomputable section
namespace multivariate_polynomial_homogeneous.witt_vector_height_assembly.step_finite_decomposition
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial
  witt_vector_height_assembly.step_finite_decomposition.witt_vector_irreducible_factorization
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_2)

section witt_vector_irreducible_factorization
variable {p : ℕ} [Fact p.Prime] {γ Φ : Type} {s : ℕ} (𝓜 : number_field_height_closure.recursive_system_structure γ s Φ Unit)
  (c : γ → WittVector p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (n : ℕ) (hn : 0 < n)

private theorem irreducible_polynomial_instance (i : Fin (witt_vector_irreducible_factorization.irreducible_factors_list (witt_vector_irreducible_factorization.mapped_W_polynomial 𝓜
    c)).length) :
    Fact (Irreducible (witt_vector_irreducible_factorization.map_coefficient_polynomial_to_witt_poly (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) s n (witt_vector_irreducible_factorization.mapped_W_polynomial 𝓜 c) hn i)) :=
  ⟨witt_vector_irreducible_factorization.mapped_coefficient_polynomial_irreducible (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) s n (witt_vector_irreducible_factorization.mapped_W_is_monic 𝓜 c) hn i⟩

private abbrev adjoin_root_extension_witt_vector_approximation_2 (i : Fin (witt_vector_irreducible_factorization.irreducible_factors_list (witt_vector_irreducible_factorization.mapped_W_polynomial 𝓜
    c)).length) : Type :=
  AdjoinRoot (witt_vector_irreducible_factorization.map_coefficient_polynomial_to_witt_poly (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) s n (witt_vector_irreducible_factorization.mapped_W_polynomial 𝓜 c) hn i)

private def alg_hom_to_adjoin_root_component (i : Fin (witt_vector_irreducible_factorization.irreducible_factors_list (witt_vector_irreducible_factorization.mapped_W_polynomial 𝓜 c)).length) :
    witt_vector_irreducible_factorization.mv_polynomial_fin_s_n (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) s n →ₐ[algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p] adjoin_root_extension_witt_vector_approximation_2 𝓜 c n hn i :=
  ((Algebra.ofId (witt_vector_irreducible_factorization.fraction_ring_of_mv_poly_witt_vector_irreducible_factorization_3 (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) s n) (adjoin_root_extension_witt_vector_approximation_2 𝓜 c n hn i)).restrictScalars (algebraic_closure_zmod_p_probabilistic_independence_bounds_2
      p)).comp
    (IsScalarTower.toAlgHom (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (witt_vector_irreducible_factorization.mv_polynomial_fin_s_n (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) s n) (witt_vector_irreducible_factorization.fraction_ring_of_mv_poly_witt_vector_irreducible_factorization_3 (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) s
        n))

private def witt_vector_lift_witt_vector_approximation_2 (i : Fin (witt_vector_irreducible_factorization.irreducible_factors_list (witt_vector_irreducible_factorization.mapped_W_polynomial 𝓜 c)).length)
    :
    witt_vector_family p (Fin s) (adjoin_root_extension_witt_vector_approximation_2 𝓜 c n hn i) :=
  fun l => WittVector.mk p fun j => if h : j < n then alg_hom_to_adjoin_root_component 𝓜 c n hn i (X ⟨(l, j), h⟩) else 0

private theorem witt_eval_eq_alg_hom (i : Fin (witt_vector_irreducible_factorization.irreducible_factors_list (witt_vector_irreducible_factorization.mapped_W_polynomial 𝓜
    c)).length) :
    ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : Fin s => n) (witt_vector_lift_witt_vector_approximation_2 𝓜 c n hn i) = alg_hom_to_adjoin_root_component 𝓜 c n hn i :=
  MvPolynomial.algHom_ext fun w => by
    simp [ev, witt_vector_lift_witt_vector_approximation_2, w.2]
    rfl

private theorem alg_hom_injective (i : Fin (witt_vector_irreducible_factorization.irreducible_factors_list (witt_vector_irreducible_factorization.mapped_W_polynomial 𝓜
    c)).length) :
    Function.Injective (alg_hom_to_adjoin_root_component 𝓜 c n hn i) := by
  have := irreducible_polynomial_instance 𝓜 c n hn i
  intro x y h
  apply IsFractionRing.injective (witt_vector_irreducible_factorization.mv_polynomial_fin_s_n (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) s n) (witt_vector_irreducible_factorization.fraction_ring_of_mv_poly_witt_vector_irreducible_factorization_3 (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) s
      n)
  exact (algebraMap (witt_vector_irreducible_factorization.fraction_ring_of_mv_poly_witt_vector_irreducible_factorization_3 (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) s n) (adjoin_root_extension_witt_vector_approximation_2 𝓜 c n hn i)).injective h

private theorem witt_map_factorization (i : Fin (witt_vector_irreducible_factorization.irreducible_factors_list (witt_vector_irreducible_factorization.mapped_W_polynomial 𝓜
    c)).length) :
    witt_vector_irreducible_factorization.teichmuller_alg_hom (witt_vector_lift_witt_vector_approximation_2 𝓜 c n hn i) = (alg_hom_to_adjoin_root_component 𝓜 c n hn i).comp
        (witt_vector_irreducible_factorization.lift_to_power_ring (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) s n hn) :=
  MvPolynomial.algHom_ext fun l => by
    simp [witt_vector_irreducible_factorization.teichmuller_alg_hom, witt_vector_lift_witt_vector_approximation_2, hn, witt_vector_irreducible_factorization.lift_to_power_ring,
        witt_vector_irreducible_factorization.zero_index_embedding]

private theorem minimal_poly_eval_root_zero (i : Fin (witt_vector_irreducible_factorization.irreducible_factors_list (witt_vector_irreducible_factorization.mapped_W_polynomial 𝓜
    c)).length) :
    ((witt_vector_irreducible_factorization.monic_irreducible_factor (witt_vector_irreducible_factorization.mapped_W_polynomial 𝓜 c) i).map
      (witt_vector_irreducible_factorization.teichmuller_alg_hom (witt_vector_lift_witt_vector_approximation_2 𝓜 c n hn i) :
        MvPolynomial (Fin s) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) →+* adjoin_root_extension_witt_vector_approximation_2 𝓜 c n hn i)).eval
        (AdjoinRoot.root _) = 0 := by
  have e : (witt_vector_irreducible_factorization.teichmuller_alg_hom (witt_vector_lift_witt_vector_approximation_2 𝓜 c n hn i) :
      MvPolynomial (Fin s) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) →+* adjoin_root_extension_witt_vector_approximation_2 𝓜 c n hn i) =
      (AdjoinRoot.of _).comp (witt_vector_irreducible_factorization.mv_poly_to_witt_poly_ring_hom (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) s n hn) := by
    rw [witt_map_factorization]
    exact RingHom.ext fun x => rfl
  rw [e, ← Polynomial.map_map, Polynomial.eval_map]
  exact AdjoinRoot.eval₂_root _

end witt_vector_irreducible_factorization

theorem separating_polynomial_system_existence_main : minimal_prime_specialization := by
  intro γ Φ _ _ s 𝓜 I n g hV hn p _ c hc
  obtain ⟨hM, hC, hB⟩ := hV
  obtain ⟨a, a', _, _, hCe⟩ := hC
  by_cases hd : witt_vector_irreducible_factorization.specialized_m_poly 𝓜 c = 0
  · refine ⟨0, fun _ => algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p, fun _ => inferInstance, fun _ => inferInstance, fun i => i.elim0,
      fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
      fun Ω' _ _ T' tiling_type v' h _ => ?_⟩
    exfalso
    have h0 : (mv_polynomial_eval_hom_multivariate_polynomial_homogeneous (witt_vector_irreducible_factorization.witt_vector_map_of_generator c Ω') T' 𝓜.dl).coeff 0 = 0 := by
      rw [witt_vector_irreducible_factorization.mv_polynomial_coeff_zero_eval]
      change witt_vector_irreducible_factorization.teichmuller_alg_hom T' (witt_vector_irreducible_factorization.specialized_m_poly 𝓜 c) = 0
      rw [hd, map_zero]
    have h1 := h.1.map WittVector.constantCoeff
    rw [WittVector.constantCoeff_apply] at h1
    exact not_isUnit_zero (h0 ▸ h1)
  set q := witt_vector_irreducible_factorization.mapped_W_polynomial 𝓜 c with h_def_q
  have hq : q.Monic := witt_vector_irreducible_factorization.mapped_W_is_monic 𝓜 c
  have inst : ∀ i, Fact (Irreducible (witt_vector_irreducible_factorization.map_coefficient_polynomial_to_witt_poly (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) s n q hn i)) :=
      irreducible_polynomial_instance 𝓜 c n hn
  have hex : ∀ i, ∃ (Θ : WittVector p (adjoin_root_extension_witt_vector_approximation_2 𝓜 c n hn i))
      (v : witt_vector_family p Φ (adjoin_root_extension_witt_vector_approximation_2 𝓜 c n hn i)), Θ.coeff 0 = AdjoinRoot.root _ ∧
        jacobi_tree_truncation 𝓜 p c (witt_vector_lift_witt_vector_approximation_2 𝓜 c n hn i) Θ v := fun i =>
    witt_vector_irreducible_factorization.hensel_lift_exists_witt_vector_irreducible_factorization_2 𝓜 hM hc _ _
      (by
        rw [witt_map_factorization, AlgHom.comp_apply]
        intro h0
        have h1 : witt_vector_irreducible_factorization.lift_to_power_ring (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) s n hn (witt_vector_irreducible_factorization.specialized_m_poly 𝓜 c) = 0 :=
          alg_hom_injective 𝓜 c n hn i (by rw [h0, map_zero])
        exact hd (witt_vector_irreducible_factorization.mv_poly_to_witt_vector_injective (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) s n hn (by rw [h1, map_zero])))
      (by
        rw [show (witt_vector_irreducible_factorization.mapped_W_polynomial 𝓜 c).map (witt_vector_irreducible_factorization.teichmuller_alg_hom (witt_vector_lift_witt_vector_approximation_2 𝓜 c n hn
            i) :
            MvPolynomial (Fin s) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) →+* adjoin_root_extension_witt_vector_approximation_2 𝓜 c n hn i) =
              (witt_vector_irreducible_factorization.monic_irreducible_factor q i * witt_vector_irreducible_factorization.product_of_other_monic_factors q i).map (witt_vector_irreducible_factorization.teichmuller_alg_hom
                  (witt_vector_lift_witt_vector_approximation_2 𝓜 c n hn i) :
                MvPolynomial (Fin s) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) →+* adjoin_root_extension_witt_vector_approximation_2 𝓜 c n hn i)
                    by rw [witt_vector_irreducible_factorization.factor_times_cofactor_equals_q hq i],
          Polynomial.map_mul, Polynomial.eval_mul, minimal_poly_eval_root_zero, zero_mul])
  choose Θ v h_cast_nonneg_4 existence_special_eigenvector using hex
  let G : Option (Fin s) → MvPolynomial Φ (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) :=
    fun o => o.elim (X a - X a') fun l => X (𝓜.fr 𝓜.root l)
  have hG : ∀ o, (G o).totalDegree ≤ 1 := by
    intro o
    cases o with
    | none => exact (totalDegree_sub _ _).trans (by simp [totalDegree_X])
    | some l => simp [G, totalDegree_X]
  have ideal_vanishes_all : ∀ i, ideal_vanishes_at_point_multivariate_polynomial_homogeneous I (witt_vector_irreducible_factorization.witt_vector_map_of_generator c (adjoin_root_extension_witt_vector_approximation_2 𝓜 c n hn i)) :=
      fun i =>
    witt_vector_irreducible_factorization.avoid_ideal_preserved_under_map (WittVector.map (algebraMap (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (adjoin_root_extension_witt_vector_approximation_2 𝓜 c n hn i))) hc
  have complex_sign_to_zmod2 : ∀ i j, aeval (fun f => (v j f).coeff 0)
      (bind₁ G ((optionEquivLeft (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (Fin s)).symm (witt_vector_irreducible_factorization.product_of_other_monic_factors q i))) =
        ((witt_vector_irreducible_factorization.product_of_other_monic_factors q i).map (witt_vector_irreducible_factorization.teichmuller_alg_hom (witt_vector_lift_witt_vector_approximation_2 𝓜 c n hn j) :
          MvPolynomial (Fin s) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) →+* _)).eval ((Θ j).coeff 0) := by
    intro i j
    obtain ⟨-, -, hfr, -, -⟩ := hM _ _ _ _ _ (ideal_vanishes_all j) (existence_special_eigenvector j).1 (existence_special_eigenvector j).2.1 (existence_special_eigenvector j).2.2
    have degree_upper_bound := (hCe _ _ _ _ _ (ideal_vanishes_all j) (existence_special_eigenvector j).1 (existence_special_eigenvector j).2.1 (existence_special_eigenvector j).2.2).1
    rw [aeval_bind₁]
    have hy : (fun o => aeval (fun f => (v j f).coeff 0) (G o)) =
        fun o => o.elim ((Θ j).coeff 0) fun l => (witt_vector_lift_witt_vector_approximation_2 𝓜 c n hn j l).coeff 0 := by
      funext o
      cases o with
      | none =>
        have := congrArg WittVector.constantCoeff degree_upper_bound
        rw [map_sub] at this
        simpa [G] using this
      | some l => simp [G, hfr l]
    rw [hy, witt_vector_irreducible_factorization.aeval_option_equiv_symm_formula]
    rfl
  refine ⟨(witt_vector_irreducible_factorization.irreducible_factors_list q).length, adjoin_root_extension_witt_vector_approximation_2 𝓜 c n hn, fun i => inferInstance,
    fun i => inferInstance, witt_vector_lift_witt_vector_approximation_2 𝓜 c n hn, Θ, v,
    fun i => bind₁ G ((optionEquivLeft (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (Fin s)).symm (witt_vector_irreducible_factorization.product_of_other_monic_factors q i)),
    fun i => ⟨existence_special_eigenvector i, ?_, ?_, fun j => ?_⟩, ?_⟩
  · rw [witt_eval_eq_alg_hom]; exact alg_hom_injective 𝓜 c n hn i
  · refine (witt_vector_irreducible_factorization.total_degree_bound_under_linear_substitution G hG _).trans ?_
    have hsym := witt_vector_irreducible_factorization.option_equiv_total_degree_bound_witt_vector_irreducible_factorization_3 q g (Polynomial.natDegree_map_le.trans hB.2.2.1.1)
      (fun k => by
        rw [h_def_q, witt_vector_irreducible_factorization.mapped_W_polynomial, Polynomial.coeff_map]
        exact (witt_vector_irreducible_factorization.aeval_totalDegree_le_witt_vector_irreducible_factorization_2 _ _).trans (hB.2.2.1.2 k).1)
    have hne1 : (optionEquivLeft (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (Fin s)).symm (witt_vector_irreducible_factorization.monic_irreducible_factor q i) ≠ 0 := fun h =>
      (witt_vector_irreducible_factorization.monic_factor_is_monic hq i).ne_zero
        ((optionEquivLeft (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (Fin s)).symm.injective (h.trans (map_zero _).symm))
    have hne2 : (optionEquivLeft (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (Fin s)).symm (witt_vector_irreducible_factorization.product_of_other_monic_factors q i) ≠ 0 := fun h =>
      (Polynomial.monic_prod_of_monic _ _ fun k _ => witt_vector_irreducible_factorization.monic_factor_is_monic hq k).ne_zero
        ((optionEquivLeft (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (Fin s)).symm.injective (h.trans (map_zero _).symm))
    rw [← witt_vector_irreducible_factorization.factor_times_cofactor_equals_q hq i, map_mul, totalDegree_mul_of_isDomain hne1 hne2] at hsym
    omega
  · rw [complex_sign_to_zmod2]
    by_cases hij : i = j
    · subst hij
      simp only [iff_true]
      intro h0
      have hu := ((hM _ _ _ _ _ (ideal_vanishes_all i) (existence_special_eigenvector i).1 (existence_special_eigenvector i).2.1 (existence_special_eigenvector i).2.2).1).map
        WittVector.constantCoeff
      rw [WittVector.constantCoeff_apply, witt_vector_irreducible_factorization.coeff_zero_poly_aeval_reduce_mod_I, ←
          Polynomial.derivative_map,
        ← Polynomial.derivative_map] at hu
      change IsUnit (Polynomial.eval _ (Polynomial.derivative (q.map _))) at hu
      rw [← witt_vector_irreducible_factorization.factor_times_cofactor_equals_q hq i, Polynomial.map_mul, Polynomial.derivative_mul,
          Polynomial.eval_add,
        Polynomial.eval_mul, Polynomial.eval_mul, h0, h_cast_nonneg_4 i, minimal_poly_eval_root_zero] at hu
      simp at hu
    · simp only [hij, iff_false, not_not]
      rw [witt_vector_irreducible_factorization.product_of_other_monic_factors, Polynomial.map_prod, Polynomial.eval_prod]
      refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩) ?_
      rw [h_cast_nonneg_4 j]
      exact minimal_poly_eval_root_zero 𝓜 c n hn j
  · intro Ω' _ _ T' tiling_type v' h hinj
    have h_witness_5 : ideal_vanishes_at_point_multivariate_polynomial_homogeneous I (witt_vector_irreducible_factorization.witt_vector_map_of_generator c Ω') :=
      witt_vector_irreducible_factorization.avoid_ideal_preserved_under_map (WittVector.map (algebraMap (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) Ω')) hc
    obtain ⟨w_theta, v'', h'', h_spectral_decomp, hv''⟩ := witt_vector_irreducible_factorization.hensel_lift_truncation 𝓜 hM hc hn h
    let μ : witt_vector_irreducible_factorization.fraction_ring_of_mv_poly_witt_vector_irreducible_factorization_3 (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) s n →ₐ[algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p] Ω' := IsFractionRing.liftAlgHom hinj
    have hμ : ∀ x, μ (algebraMap (witt_vector_irreducible_factorization.mv_polynomial_fin_s_n (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) s n) (witt_vector_irreducible_factorization.fraction_ring_of_mv_poly_witt_vector_irreducible_factorization_3 (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) s
        n) x) =
        ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : Fin s => n) T' x := fun x => by
      simp [μ]
    have hβ : (ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
        (fun _ : Fin s => n) T').comp (witt_vector_irreducible_factorization.lift_to_power_ring (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) s n hn) =
            witt_vector_irreducible_factorization.teichmuller_alg_hom T' :=
      MvPolynomial.algHom_ext fun l => by
        rw [AlgHom.comp_apply, witt_vector_irreducible_factorization.lift_to_power_ring, rename_X, witt_vector_irreducible_factorization.teichmuller_alg_hom, aeval_X, ev]
        exact aeval_X _ _
    have h_w_nonneg : (q.map (witt_vector_irreducible_factorization.teichmuller_alg_hom T' : MvPolynomial (Fin s) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) →+* Ω')).eval
        (tiling_type.coeff 0) =
        0 := by
      have := congrArg (fun x : WittVector p Ω' => x.coeff 0) h.2.1
      simp only [WittVector.zero_coeff] at this
      rw [← this]
      exact (witt_vector_irreducible_factorization.coeff_zero_poly_aeval_reduce_mod_I c T' tiling_type 𝓜.W).symm
    rw [← witt_vector_irreducible_factorization.product_of_monic_factors_equals_q hq, Polynomial.map_prod, Polynomial.eval_prod,
      Finset.prod_eq_zero_iff] at h_w_nonneg
    obtain ⟨i, -, hi⟩ := h_w_nonneg
    have hcomp : (μ : witt_vector_irreducible_factorization.fraction_ring_of_mv_poly_witt_vector_irreducible_factorization_3 (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) s n →+* Ω').comp (witt_vector_irreducible_factorization.mv_poly_to_witt_poly_ring_hom (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
        s n hn) =
        (witt_vector_irreducible_factorization.teichmuller_alg_hom T' : MvPolynomial (Fin s) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) →+* Ω') := by
      rw [← hβ]
      exact RingHom.ext fun x => hμ _
    have bounded_integral_power_and_root : Polynomial.eval₂ (μ : witt_vector_irreducible_factorization.fraction_ring_of_mv_poly_witt_vector_irreducible_factorization_3 (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) s n →+* Ω') (tiling_type.coeff 0)
        (witt_vector_irreducible_factorization.map_coefficient_polynomial_to_witt_poly (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) s n q hn i) = 0 := by
      rw [witt_vector_irreducible_factorization.map_coefficient_polynomial_to_witt_poly, Polynomial.eval₂_map, hcomp, ← Polynomial.eval_map]
      exact hi
    let χ := AdjoinRoot.liftAlgHom (witt_vector_irreducible_factorization.map_coefficient_polynomial_to_witt_poly (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) s n q hn i) μ (tiling_type.coeff 0) bounded_integral_power_and_root
    have h_10 : ∀ x, χ (alg_hom_to_adjoin_root_component 𝓜 c n hn i x) = ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : Fin s => n) T' x := fun x => by
      rw [← hμ]
      exact AdjoinRoot.lift_of bounded_integral_power_and_root
    have h_last_cond : χ (AdjoinRoot.root _) = tiling_type.coeff 0 := AdjoinRoot.lift_root bounded_integral_power_and_root
    refine ⟨i, χ, fun f j hj => ?_⟩
    have hP : WittVector.map (χ : adjoin_root_extension_witt_vector_approximation_2 𝓜 c n hn i →+* Ω') ∘
        witt_vector_irreducible_factorization.witt_vector_map_of_generator c (adjoin_root_extension_witt_vector_approximation_2 𝓜 c n hn i) = witt_vector_irreducible_factorization.witt_vector_map_of_generator c Ω' := by
      funext g'
      ext k
      simp [WittVector.map_coeff]
    have hT : WittVector.map (χ : adjoin_root_extension_witt_vector_approximation_2 𝓜 c n hn i →+* Ω') ∘ witt_vector_lift_witt_vector_approximation_2 𝓜 c n hn i =
        witt_vector_irreducible_factorization.truncate_teichmuller n T' := by
      funext l
      ext k
      simp only [Function.comp_apply, WittVector.map_coeff, witt_vector_lift_witt_vector_approximation_2, witt_vector_irreducible_factorization.truncate_teichmuller]
      by_cases hk : k < n
      · simp only [hk, dite_true, ite_true, WittVector.coeff_mk]
        rw [RingHom.coe_coe, h_10, ev]
        exact aeval_X _ _
      · simp [hk]
    have h_push_eq := witt_vector_irreducible_factorization.witt_system_preserved_under_map 𝓜 (WittVector.map (χ : adjoin_root_extension_witt_vector_approximation_2 𝓜 c n hn i →+* Ω'))
        (existence_special_eigenvector i)
    rw [hP, hT] at h_push_eq
    have : CharP Ω' p := charP_of_injective_ringHom (algebraMap (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) Ω').injective p
    have witt_map_eq : WittVector.map (χ : adjoin_root_extension_witt_vector_approximation_2 𝓜 c n hn i →+* Ω') (Θ i) = w_theta := by
      refine witt_vector_irreducible_factorization.hensel_lemma_witt_vectors (𝓜.W.map (mv_polynomial_eval_hom_multivariate_polynomial_homogeneous (witt_vector_irreducible_factorization.witt_vector_map_of_generator c Ω')
          (witt_vector_irreducible_factorization.truncate_teichmuller n T'))) ?_ ?_ ?_ ?_
      · rw [Polynomial.eval_map]; exact h''.2.1
      · rw [Polynomial.eval_map]; exact h_push_eq.2.1
      · rw [WittVector.map_coeff, h_cast_nonneg_4 i, h_spectral_decomp]
        exact h_last_cond.symm
      · rw [Polynomial.derivative_map, Polynomial.eval_map]
        exact ((hM _ _ _ _ _ h_witness_5 h''.1 h''.2.1 h''.2.2).1).map WittVector.constantCoeff
    have h_index_prop : WittVector.map (χ : adjoin_root_extension_witt_vector_approximation_2 𝓜 c n hn i →+* Ω') (v i f) = v'' f := by
      apply h''.1.mul_left_cancel
      rw [h''.2.2 f, ← witt_map_eq]
      exact h_push_eq.2.2 f
    rw [← hv'' f j hj, ← h_index_prop, WittVector.map_coeff]
    rfl

end multivariate_polynomial_homogeneous.witt_vector_height_assembly.step_finite_decomposition
