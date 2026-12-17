module
public import Proofs.witt_vector_monomial_eval
public import Proofs.witt_vector_frobenius

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.four_distinct_indices
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework.V.graded_valuation_witt_vectors bounded_height_framework.V.four_distinct_indices.witt_vector_irreducible_factorization
open bounded_height_framework.height_bound_implications.Core (auxiliary_polynomial_system_height_bound_transcendence witt_vector_truncation_agreement_core_diophantine_approximation)
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_2)

section witt_vector_irreducible_factorization
variable {p : ℕ} [Fact p.Prime] {γ Φ : Type} {s : ℕ} (𝓜 : auxiliary_polynomial_system_height_bound_transcendence γ s Φ Unit)
  (c : γ → WittVector p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (n : ℕ) (hn : 0 < n)

private theorem irreducible_polynomial_fact (i : Fin (irreducible_factors_list (mapped_W_polynomial 𝓜 c)).length) :
    Fact (Irreducible (map_coefficient_polynomial_to_witt_poly (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) s n (mapped_W_polynomial 𝓜 c) hn i)) :=
  ⟨mapped_coefficient_polynomial_irreducible (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) s n (mapped_W_is_monic 𝓜 c) hn i⟩

private abbrev adjoin_root_type_number_field_approximation_and_witt_vectors (i : Fin (irreducible_factors_list (mapped_W_polynomial 𝓜 c)).length) : Type :=
  AdjoinRoot (map_coefficient_polynomial_to_witt_poly (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) s n (mapped_W_polynomial 𝓜 c) hn i)

private def algebra_map_to_adjoin_root (i : Fin (irreducible_factors_list (mapped_W_polynomial 𝓜 c)).length) :
    mv_polynomial_fin_s_n (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) s n →ₐ[algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p] adjoin_root_type_number_field_approximation_and_witt_vectors 𝓜 c n hn i :=
  ((Algebra.ofId (fraction_ring_of_mv_poly_witt_vector_irreducible_factorization_3 (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) s n) (adjoin_root_type_number_field_approximation_and_witt_vectors 𝓜 c n hn i)).restrictScalars (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)).comp
    (IsScalarTower.toAlgHom (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (mv_polynomial_fin_s_n (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) s n) (fraction_ring_of_mv_poly_witt_vector_irreducible_factorization_3 (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) s n))

private def witt_vector_from_polynomial (i : Fin (irreducible_factors_list (mapped_W_polynomial 𝓜 c)).length) :
    tree_truncation_data p (Fin s) (adjoin_root_type_number_field_approximation_and_witt_vectors 𝓜 c n hn i) :=
  fun l => WittVector.mk p fun j => if h : j < n then algebra_map_to_adjoin_root 𝓜 c n hn i (X ⟨(l, j), h⟩) else 0

private theorem witt_vector_evaluate_recovers_hom (i : Fin (irreducible_factors_list (mapped_W_polynomial 𝓜 c)).length) :
    ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : Fin s => n) (witt_vector_from_polynomial 𝓜 c n hn i) = algebra_map_to_adjoin_root 𝓜 c n hn i :=
  MvPolynomial.algHom_ext fun w => by
    simp [ev, witt_vector_from_polynomial, w.2]
    rfl

private theorem algebra_map_to_adjoin_root_injective (i : Fin (irreducible_factors_list (mapped_W_polynomial 𝓜 c)).length) :
    Function.Injective (algebra_map_to_adjoin_root 𝓜 c n hn i) := by
  have := irreducible_polynomial_fact 𝓜 c n hn i
  intro x y h
  apply IsFractionRing.injective (mv_polynomial_fin_s_n (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) s n) (fraction_ring_of_mv_poly_witt_vector_irreducible_factorization_3 (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) s n)
  exact (algebraMap (fraction_ring_of_mv_poly_witt_vector_irreducible_factorization_3 (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) s n) (adjoin_root_type_number_field_approximation_and_witt_vectors 𝓜 c n hn i)).injective h

private theorem witt_polynomial_composition_identity (i : Fin (irreducible_factors_list (mapped_W_polynomial 𝓜 c)).length) :
    teichmuller_alg_hom (witt_vector_from_polynomial 𝓜 c n hn i) = (algebra_map_to_adjoin_root 𝓜 c n hn i).comp (lift_to_power_ring (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) s n hn) :=
  MvPolynomial.algHom_ext fun l => by
    simp [teichmuller_alg_hom, witt_vector_from_polynomial, hn, lift_to_power_ring, zero_index_embedding]

private theorem witt_polynomial_eval_at_root_is_zero (i : Fin (irreducible_factors_list (mapped_W_polynomial 𝓜 c)).length) :
    ((monic_irreducible_factor (mapped_W_polynomial 𝓜 c) i).map
      (teichmuller_alg_hom (witt_vector_from_polynomial 𝓜 c n hn i) :
        MvPolynomial (Fin s) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) →+* adjoin_root_type_number_field_approximation_and_witt_vectors 𝓜 c n hn i)).eval
        (AdjoinRoot.root _) = 0 := by
  have e : (teichmuller_alg_hom (witt_vector_from_polynomial 𝓜 c n hn i) :
      MvPolynomial (Fin s) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) →+* adjoin_root_type_number_field_approximation_and_witt_vectors 𝓜 c n hn i) =
      (AdjoinRoot.of _).comp (mv_poly_to_witt_poly_ring_hom (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) s n hn) := by
    rw [witt_polynomial_composition_identity]
    exact RingHom.ext fun x => rfl
  rw [e, ← Polynomial.map_map, Polynomial.eval_map]
  exact AdjoinRoot.eval₂_root _

end witt_vector_irreducible_factorization

theorem witt_vector_field_separation_number_field_approximation_and_witt_vectors_3 : minimal_prime_specialization := by
  intro γ Φ _ _ s 𝓜 I n g hV hn p _ c hc
  obtain ⟨hM, hC, hB⟩ := hV
  obtain ⟨a, a', _, _, hCe⟩ := hC
  by_cases hd : specialized_m_poly 𝓜 c = 0
  · refine ⟨0, fun _ => algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p, fun _ => inferInstance, fun _ => inferInstance, fun i => i.elim0,
      fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
      fun Ω' _ _ T' tiling_type v' h _ => ?_⟩
    exfalso
    have h0 : (ring_hom_from_pq (witt_vector_map_of_generator c Ω') T' 𝓜.dl).coeff 0 = 0 := by
      rw [witt_vector_zero_coeff_eval]
      change teichmuller_alg_hom T' (specialized_m_poly 𝓜 c) = 0
      rw [hd, map_zero]
    have h1 := h.1.map WittVector.constantCoeff
    rw [WittVector.constantCoeff_apply] at h1
    exact not_isUnit_zero (h0 ▸ h1)
  set q := mapped_W_polynomial 𝓜 c with h_def_q
  have hq : q.Monic := mapped_W_is_monic 𝓜 c
  have inst : ∀ i, Fact (Irreducible (map_coefficient_polynomial_to_witt_poly (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) s n q hn i)) := irreducible_polynomial_fact 𝓜 c n hn
  have hex : ∀ i, ∃ (Θ : WittVector p (adjoin_root_type_number_field_approximation_and_witt_vectors 𝓜 c n hn i))
      (v : tree_truncation_data p Φ (adjoin_root_type_number_field_approximation_and_witt_vectors 𝓜 c n hn i)), Θ.coeff 0 = AdjoinRoot.root _ ∧
        witt_vector_condition_number_field_approximation_and_witt_vectors 𝓜 p c (witt_vector_from_polynomial 𝓜 c n hn i) Θ v := fun i =>
    existence_witt_vector_solution 𝓜 hM hc _ _
      (by
        rw [witt_polynomial_composition_identity, AlgHom.comp_apply]
        intro h0
        have h1 : lift_to_power_ring (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) s n hn (specialized_m_poly 𝓜 c) = 0 :=
          algebra_map_to_adjoin_root_injective 𝓜 c n hn i (by rw [h0, map_zero])
        exact hd (mv_poly_to_witt_vector_injective (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) s n hn (by rw [h1, map_zero])))
      (by
        rw [show (mapped_W_polynomial 𝓜 c).map (teichmuller_alg_hom (witt_vector_from_polynomial 𝓜 c n hn i) :
            MvPolynomial (Fin s) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) →+* adjoin_root_type_number_field_approximation_and_witt_vectors 𝓜 c n hn i) =
              (monic_irreducible_factor q i * p_plus_inverse_val q i).map (teichmuller_alg_hom (witt_vector_from_polynomial 𝓜 c n hn i) :
                MvPolynomial (Fin s) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) →+* adjoin_root_type_number_field_approximation_and_witt_vectors 𝓜 c n hn i) by rw [factor_times_cofactor_equals_q hq i],
          Polynomial.map_mul, Polynomial.eval_mul, witt_polynomial_eval_at_root_is_zero, zero_mul])
  choose Θ v h_cast_nonneg_3 existence_special_eigenvector using hex
  let G : Option (Fin s) → MvPolynomial Φ (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) :=
    fun o => o.elim (X a - X a') fun l => X (𝓜.fr 𝓜.root l)
  have hG : ∀ o, (G o).totalDegree ≤ 1 := by
    intro o
    cases o with
    | none => exact (totalDegree_sub _ _).trans (by simp [totalDegree_X])
    | some l => simp [G, totalDegree_X]
  have ideal_vanishes_all : ∀ i, ideal_vanishes_at_point_diophantine_approximation_framework_2_2 I (witt_vector_map_of_generator c (adjoin_root_type_number_field_approximation_and_witt_vectors 𝓜 c n hn i)) := fun i =>
    ideal_maps_to_under_ring_hom (WittVector.map (algebraMap (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (adjoin_root_type_number_field_approximation_and_witt_vectors 𝓜 c n hn i))) hc
  have complex_sign_to_zmod2 : ∀ i j, aeval (fun f => (v j f).coeff 0)
      (bind₁ G ((optionEquivLeft (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (Fin s)).symm (p_plus_inverse_val q i))) =
        ((p_plus_inverse_val q i).map (teichmuller_alg_hom (witt_vector_from_polynomial 𝓜 c n hn j) :
          MvPolynomial (Fin s) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) →+* _)).eval ((Θ j).coeff 0) := by
    intro i j
    obtain ⟨-, -, hfr, -, -⟩ := hM _ _ _ _ _ (ideal_vanishes_all j) (existence_special_eigenvector j).1 (existence_special_eigenvector j).2.1 (existence_special_eigenvector j).2.2
    have degree_upper_bound := (hCe _ _ _ _ _ (ideal_vanishes_all j) (existence_special_eigenvector j).1 (existence_special_eigenvector j).2.1 (existence_special_eigenvector j).2.2).1
    rw [aeval_bind₁]
    have hy : (fun o => aeval (fun f => (v j f).coeff 0) (G o)) =
        fun o => o.elim ((Θ j).coeff 0) fun l => (witt_vector_from_polynomial 𝓜 c n hn j l).coeff 0 := by
      funext o
      cases o with
      | none =>
        have := congrArg WittVector.constantCoeff degree_upper_bound
        rw [map_sub] at this
        simpa [G] using this
      | some l => simp [G, hfr l]
    rw [hy, aeval_option_equiv_symm_formula]
    rfl
  refine ⟨(irreducible_factors_list q).length, adjoin_root_type_number_field_approximation_and_witt_vectors 𝓜 c n hn, fun i => inferInstance,
    fun i => inferInstance, witt_vector_from_polynomial 𝓜 c n hn, Θ, v,
    fun i => bind₁ G ((optionEquivLeft (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (Fin s)).symm (p_plus_inverse_val q i)),
    fun i => ⟨existence_special_eigenvector i, ?_, ?_, fun j => ?_⟩, ?_⟩
  · rw [witt_vector_evaluate_recovers_hom]; exact algebra_map_to_adjoin_root_injective 𝓜 c n hn i
  · refine (total_degree_bound_under_aeval G hG _).trans ?_
    have hsym := option_equiv_total_degree_bound_degree_bounds_and_spec_evaluation q g (Polynomial.natDegree_map_le.trans hB.2.2.1.1)
      (fun k => by
        rw [h_def_q, mapped_W_polynomial, Polynomial.coeff_map]
        exact (eval_total_degree_bound_witt_vector_irreducible_factorization_3 _ _).trans (hB.2.2.1.2 k).1)
    have hne1 : (optionEquivLeft (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (Fin s)).symm (monic_irreducible_factor q i) ≠ 0 := fun h =>
      (monic_factor_is_monic hq i).ne_zero
        ((optionEquivLeft (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (Fin s)).symm.injective (h.trans (map_zero _).symm))
    have hne2 : (optionEquivLeft (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (Fin s)).symm (p_plus_inverse_val q i) ≠ 0 := fun h =>
      (Polynomial.monic_prod_of_monic _ _ fun k _ => monic_factor_is_monic hq k).ne_zero
        ((optionEquivLeft (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (Fin s)).symm.injective (h.trans (map_zero _).symm))
    rw [← factor_times_cofactor_equals_q hq i, map_mul, totalDegree_mul_of_isDomain hne1 hne2] at hsym
    omega
  · rw [complex_sign_to_zmod2]
    by_cases hij : i = j
    · subst hij
      simp only [iff_true]
      intro h0
      have hu := ((hM _ _ _ _ _ (ideal_vanishes_all i) (existence_special_eigenvector i).1 (existence_special_eigenvector i).2.1 (existence_special_eigenvector i).2.2).1).map
        WittVector.constantCoeff
      rw [WittVector.constantCoeff_apply, teichmuller_poly_eval_coeff_zero, ← Polynomial.derivative_map,
        ← Polynomial.derivative_map] at hu
      change IsUnit (Polynomial.eval _ (Polynomial.derivative (q.map _))) at hu
      rw [← factor_times_cofactor_equals_q hq i, Polynomial.map_mul, Polynomial.derivative_mul, Polynomial.eval_add,
        Polynomial.eval_mul, Polynomial.eval_mul, h0, h_cast_nonneg_3 i, witt_polynomial_eval_at_root_is_zero] at hu
      simp at hu
    · simp only [hij, iff_false, not_not]
      rw [p_plus_inverse_val, Polynomial.map_prod, Polynomial.eval_prod]
      refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩) ?_
      rw [h_cast_nonneg_3 j]
      exact witt_polynomial_eval_at_root_is_zero 𝓜 c n hn j
  · intro Ω' _ _ T' tiling_type v' h hinj
    have h_witness_8 : ideal_vanishes_at_point_diophantine_approximation_framework_2_2 I (witt_vector_map_of_generator c Ω') :=
      ideal_maps_to_under_ring_hom (WittVector.map (algebraMap (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) Ω')) hc
    obtain ⟨w_theta, v'', h'', h_spectral_decomp, hv''⟩ := exists_spectral_decomp 𝓜 hM hc hn h
    let μ : fraction_ring_of_mv_poly_witt_vector_irreducible_factorization_3 (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) s n →ₐ[algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p] Ω' := IsFractionRing.liftAlgHom hinj
    have hμ : ∀ x, μ (algebraMap (mv_polynomial_fin_s_n (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) s n) (fraction_ring_of_mv_poly_witt_vector_irreducible_factorization_3 (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) s n) x) =
        ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : Fin s => n) T' x := fun x => by
      simp [μ]
    have hβ : (ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : Fin s => n) T').comp (lift_to_power_ring (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) s n hn) = teichmuller_alg_hom T' :=
      MvPolynomial.algHom_ext fun l => by
        rw [AlgHom.comp_apply, lift_to_power_ring, rename_X, teichmuller_alg_hom, aeval_X, ev]
        exact aeval_X _ _
    have h_w_nonneg : (q.map (teichmuller_alg_hom T' : MvPolynomial (Fin s) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) →+* Ω')).eval (tiling_type.coeff 0) =
        0 := by
      have := congrArg (fun x : WittVector p Ω' => x.coeff 0) h.2.1
      simp only [WittVector.zero_coeff] at this
      rw [← this]
      exact (teichmuller_poly_eval_coeff_zero c T' tiling_type 𝓜.W).symm
    rw [← product_of_monic_factors_equals_q hq, Polynomial.map_prod, Polynomial.eval_prod,
      Finset.prod_eq_zero_iff] at h_w_nonneg
    obtain ⟨i, -, hi⟩ := h_w_nonneg
    have hcomp : (μ : fraction_ring_of_mv_poly_witt_vector_irreducible_factorization_3 (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) s n →+* Ω').comp (mv_poly_to_witt_poly_ring_hom (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) s n hn) =
        (teichmuller_alg_hom T' : MvPolynomial (Fin s) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) →+* Ω') := by
      rw [← hβ]
      exact RingHom.ext fun x => hμ _
    have bounded_integral_power_and_root : Polynomial.eval₂ (μ : fraction_ring_of_mv_poly_witt_vector_irreducible_factorization_3 (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) s n →+* Ω') (tiling_type.coeff 0)
        (map_coefficient_polynomial_to_witt_poly (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) s n q hn i) = 0 := by
      rw [map_coefficient_polynomial_to_witt_poly, Polynomial.eval₂_map, hcomp, ← Polynomial.eval_map]
      exact hi
    let χ := AdjoinRoot.liftAlgHom (map_coefficient_polynomial_to_witt_poly (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) s n q hn i) μ (tiling_type.coeff 0) bounded_integral_power_and_root
    have h_14 : ∀ x, χ (algebra_map_to_adjoin_root 𝓜 c n hn i x) = ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : Fin s => n) T' x := fun x => by
      rw [← hμ]
      exact AdjoinRoot.lift_of bounded_integral_power_and_root
    have h_last_cond_2 : χ (AdjoinRoot.root _) = tiling_type.coeff 0 := AdjoinRoot.lift_root bounded_integral_power_and_root
    refine ⟨i, χ, fun f j hj => ?_⟩
    have hP : WittVector.map (χ : adjoin_root_type_number_field_approximation_and_witt_vectors 𝓜 c n hn i →+* Ω') ∘
        witt_vector_map_of_generator c (adjoin_root_type_number_field_approximation_and_witt_vectors 𝓜 c n hn i) = witt_vector_map_of_generator c Ω' := by
      funext g'
      ext k
      simp [WittVector.map_coeff]
    have hT : WittVector.map (χ : adjoin_root_type_number_field_approximation_and_witt_vectors 𝓜 c n hn i →+* Ω') ∘ witt_vector_from_polynomial 𝓜 c n hn i =
        truncate_teichmuller n T' := by
      funext l
      ext k
      simp only [Function.comp_apply, WittVector.map_coeff, witt_vector_from_polynomial, truncate_teichmuller]
      by_cases hk : k < n
      · simp only [hk, dite_true, ite_true, WittVector.coeff_mk]
        rw [RingHom.coe_coe, h_14, ev]
        exact aeval_X _ _
      · simp [hk]
    have h_push_eq := specialization_preserved_under_ring_hom 𝓜 (WittVector.map (χ : adjoin_root_type_number_field_approximation_and_witt_vectors 𝓜 c n hn i →+* Ω')) (existence_special_eigenvector i)
    rw [hP, hT] at h_push_eq
    have : CharP Ω' p := charP_of_injective_ringHom (algebraMap (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) Ω').injective p
    have witt_map_eq : WittVector.map (χ : adjoin_root_type_number_field_approximation_and_witt_vectors 𝓜 c n hn i →+* Ω') (Θ i) = w_theta := by
      refine hensel_lemma_witt_vectors (𝓜.W.map (ring_hom_from_pq (witt_vector_map_of_generator c Ω') (truncate_teichmuller n T'))) ?_ ?_ ?_ ?_
      · rw [Polynomial.eval_map]; exact h''.2.1
      · rw [Polynomial.eval_map]; exact h_push_eq.2.1
      · rw [WittVector.map_coeff, h_cast_nonneg_3 i, h_spectral_decomp]
        exact h_last_cond_2.symm
      · rw [Polynomial.derivative_map, Polynomial.eval_map]
        exact ((hM _ _ _ _ _ h_witness_8 h''.1 h''.2.1 h''.2.2).1).map WittVector.constantCoeff
    have h_index_prop : WittVector.map (χ : adjoin_root_type_number_field_approximation_and_witt_vectors 𝓜 c n hn i →+* Ω') (v i f) = v'' f := by
      apply h''.1.mul_left_cancel
      rw [h''.2.2 f, ← witt_map_eq]
      exact h_push_eq.2.2 f
    rw [← hv'' f j hj, ← h_index_prop, WittVector.map_coeff]
    rfl

end bounded_height_framework.V.four_distinct_indices
