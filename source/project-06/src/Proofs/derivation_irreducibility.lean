import Proofs.bivariate_height_bound
import Proofs.adjoin_root_matrix_norm
import Proofs.homogenize_dehomogenize_poly
import Proofs.homogeneous_poly_house_bounds
import Proofs.height_house_sum_bounds

noncomputable section
namespace bounded_height_framework.irreducibility_height_bounds
open NumberField Polynomial IntermediateField Module
open height_bound_transcendence (algebraic_closure_Q_galois_stabilizer_arithmetic step_function_structure_matrix_step_filtration_foundations)
open D (analytic_growth_bounds monic_homogeneous_degree_condition map_aeval_to_polynomial aeval_to_polynomial coeff_derivative_sum)

namespace shift_degree_preservation_statement
variable {K : Type} [Field K] {Ω : Type} [Field Ω] [Algebra algebraic_closure_Q_galois_stabilizer_arithmetic Ω]

theorem derivation_chain_rule_poly (C : step_function_structure_matrix_step_filtration_foundations Ω) (i : K →+* algebraic_closure_Q_galois_stabilizer_arithmetic) (s : Ω) (P : K[X][X]) :
    C.d (P.eval₂ (eval₂RingHom ((algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω).comp i) C.t) s) =
      (coeff_derivative_sum P).eval₂ (eval₂RingHom ((algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω).comp i) C.t) s +
        (derivative P).eval₂ (eval₂RingHom ((algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω).comp i) C.t) s * C.d s := by
  set ψ := eval₂RingHom ((algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω).comp i) C.t with hψ
  have hρ : ∀ f : K[X], ψ f = aeval C.t (f.map i) := fun f => by rw [aeval_def, eval₂_map]; rfl
  have e1 : P.eval₂ ψ s = ∑ j ∈ P.support, ψ (P.coeff j) * s ^ j := eval₂_eq_sum
  have e2 : (coeff_derivative_sum P).eval₂ ψ s = ∑ j ∈ P.support, ψ (derivative (P.coeff j)) * s ^ j := by
    simp only [coeff_derivative_sum, Polynomial.sum_def, eval₂_finsetSum, eval₂_monomial]
  have eval_rename_sum_inr_eq_aeval_map : (derivative P).eval₂ ψ s = ∑ j ∈ P.support, ψ (P.coeff j) * j * s ^ (j - 1) := by
    rw [derivative_apply, Polynomial.sum_def, eval₂_finsetSum]
    simp only [eval₂_mul, eval₂_C, eval₂_X_pow, map_mul, map_natCast, eval₂_natCast]
  rw [e1, e2, eval_rename_sum_inr_eq_aeval_map, map_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Derivation.leibniz, Derivation.leibniz_pow, hρ (P.coeff j), Derivation.map_aeval, C.d_t_eq_one, derivative_map, ← hρ,
    ← hρ]
  simp only [smul_eq_mul, nsmul_eq_mul]
  ring

theorem homogeneous_degree_bound_derivation_irreducibility_criterion [NumberField K] {F : analytic_growth_bounds K} {n : ℕ} (hF : F.IsHomogeneous n) : D.height_of_univariate_polynomial (aeval_to_polynomial F) ≤ D.height_of_mv_polynomial F := by
  classical
  have hinj : Set.InjOn (fun m : Fin 2 →₀ ℕ => m 1) F.support := fun m hm m' hm' h => by
    have h1 := D.auxiliary_solution_data.homogeneous_degree_sum_root_height_bounds_3 hF hm
    have h2 := D.auxiliary_solution_data.homogeneous_degree_sum_root_height_bounds_3 hF hm'
    have h3 : m 1 = m' 1 := h
    ext j
    fin_cases j
    · show m 0 = m' 0
      omega
    · exact h3
  have co_intertwining : ∀ j, (aeval_to_polynomial F).coeff j = ∑ m ∈ F.support, if j = m 1 then F.coeff m else 0 := fun j => by
    rw [D.dehomogenize_sum_formula, finset_sum_coeff]
    simp only [coeff_C_mul_X_pow]
  have hsub : (aeval_to_polynomial F).support ⊆ F.support.image fun m => m 1 := fun j hj => by
    rw [Polynomial.mem_support_iff, co_intertwining] at hj
    obtain ⟨m, hm, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero hj
    exact Finset.mem_image.2 ⟨m, hm, (ite_ne_right_iff.1 h).1.symm⟩
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => D.approximation_condition_weighted_triple_approximation.height_nonneg_height_and_house_sum_bounds _).trans ?_
  rw [Finset.sum_image hinj]
  refine le_of_eq (Finset.sum_congr rfl fun m hm => ?_)
  rw [co_intertwining, Finset.sum_eq_single_of_mem m hm fun m' hm' kernel_nonzero => if_neg fun h => kernel_nonzero (hinj hm' hm h.symm), if_pos rfl]

theorem irreducibility_criterion_monic_poly (i : K →+* algebraic_closure_Q_galois_stabilizer_arithmetic) [Algebra.IsAlgebraic K (AlgebraicClosure K)] (C : step_function_structure_matrix_step_filtration_foundations Ω) (s : Ω) (l : ℕ) {G : K[X][X]}
    (hm : G.Monic) (total_coeff_degree : G.natDegree = C.adjoin_finite_rank) (h2 : 2 ≤ C.adjoin_finite_rank) (height_one_spectrum_of_maximal : algebraic_closure_Q_galois_stabilizer_arithmetic⟮C.t, s⟯ = ⊤)
    (hs : G.eval₂ (eval₂RingHom ((algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω).comp i) C.t) s = 0)
    (hR : ∀ A B : algebraic_closure_Q_galois_stabilizer_arithmetic[X], B ≠ 0 → (Algebra.norm algebraic_closure_Q_galois_stabilizer_arithmetic⟮C.t⟯ ((l : Ω) + C.d s) : Ω) * aeval C.t B = aeval C.t A →
      C.adjoin_finite_rank < B.natDegree) :
    poly_resultant G (derivative G) ≠ 0 ∧ (∀ h : K[X], h ∣ poly_resultant G (derivative G) →
      h ∣ poly_resultant G ((l : K[X][X]) * derivative G - coeff_derivative_sum G) → h.natDegree + C.adjoin_finite_rank < (poly_resultant G (derivative G)).natDegree) ∧
      Irreducible (G.map (mapRingHom (algebraMap K (AlgebraicClosure K)))) := by
  have : FiniteDimensional algebraic_closure_Q_galois_stabilizer_arithmetic⟮C.t⟯ Ω := C.finite
  let alg_hom_2 : K[X] →+* algebraic_closure_Q_galois_stabilizer_arithmetic⟮C.t⟯ := eval₂RingHom ((algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic algebraic_closure_Q_galois_stabilizer_arithmetic⟮C.t⟯).comp i) (AdjoinSimple.gen algebraic_closure_Q_galois_stabilizer_arithmetic C.t)
  set ψ : K[X] →+* Ω := eval₂RingHom ((algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω).comp i) C.t with h_cod_restrict
  have hψ : (algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic⟮C.t⟯ Ω).comp alg_hom_2 = ψ := Polynomial.ringHom_ext (fun r => by simp [alg_hom_2, ψ]) (by simp [alg_hom_2, ψ])
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ P : K[X][X], aeval s (P.map alg_hom_2) = P.eval₂ ψ s := fun P => by rw [aeval_def, eval₂_map, hψ]
  have htop : algebraic_closure_Q_galois_stabilizer_arithmetic⟮C.t⟯⟮s⟯ = ⊤ :=
    restrictScalars_eq_top_iff.1 (by rw [adjoin_adjoin_left, Set.singleton_union]; exact height_one_spectrum_of_maximal)
  have hsi : IsIntegral algebraic_closure_Q_galois_stabilizer_arithmetic⟮C.t⟯ s := .of_finite _ s
  have exists_orthogonal_nilpotent_element : G.map alg_hom_2 = minpoly algebraic_closure_Q_galois_stabilizer_arithmetic⟮C.t⟯ s := by
    refine eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hsi) (hm.map alg_hom_2)
      (minpoly.dvd _ s (by rw [homogeneous_form_eval_diophantine_approximation_main_2]; exact hs)) ?_
    have := IntermediateField.adjoin.finrank hsi
    rw [htop, IntermediateField.finrank_top'] at this
    rw [hm.natDegree_map, total_coeff_degree, ← this]
    rfl
  have hnorm : ∀ p : algebraic_closure_Q_galois_stabilizer_arithmetic⟮C.t⟯[X], Algebra.norm algebraic_closure_Q_galois_stabilizer_arithmetic⟮C.t⟯ (AdjoinRoot.mk (minpoly algebraic_closure_Q_galois_stabilizer_arithmetic⟮C.t⟯ s) p) =
      Algebra.norm algebraic_closure_Q_galois_stabilizer_arithmetic⟮C.t⟯ (aeval s p) := by
    intro p
    let e : AdjoinRoot (minpoly algebraic_closure_Q_galois_stabilizer_arithmetic⟮C.t⟯ s) ≃ₐ[algebraic_closure_Q_galois_stabilizer_arithmetic⟮C.t⟯] Ω :=
      (adjoinRootEquivAdjoin _ hsi).trans ((equivOfEq htop).trans topEquiv)
    have he : e (AdjoinRoot.mk _ p) = aeval s p := by
      rw [← AdjoinRoot.aeval_eq, ← aeval_algHom_apply]
      congr 1
      simp [e, adjoinRootEquivAdjoin_apply_root]
    rw [← he, Algebra.norm_eq_of_algEquiv]
  have hres : ∀ H : K[X][X], alg_hom_2 (poly_resultant G H) = Algebra.norm algebraic_closure_Q_galois_stabilizer_arithmetic⟮C.t⟯ (H.eval₂ ψ s) := fun H => by
    rw [poly_resultant, D.norm_commutes_with_ring_hom_root_height_bounds_3 alg_hom_2 hm, exists_orthogonal_nilpotent_element, hnorm, homogeneous_form_eval_diophantine_approximation_main_2]
  have hd := derivation_chain_rule_poly C i s G
  rw [← h_cod_restrict, hs, map_zero] at hd
  have hf : ((l : K[X][X]) * derivative G - coeff_derivative_sum G).eval₂ ψ s = (derivative G).eval₂ ψ s * ((l : Ω) + C.d s) := by
    rw [eval₂_sub, eval₂_mul, eval₂_natCast]
    linear_combination hd
  have hG' : (derivative G).eval₂ ψ s ≠ 0 := by
    rw [← homogeneous_form_eval_diophantine_approximation_main_2, ← derivative_map, exists_orthogonal_nilpotent_element]
    exact (Algebra.IsSeparable.isSeparable _ s).aeval_derivative_ne_zero (minpoly.aeval _ s)
  have hΔ : alg_hom_2 (poly_resultant G (derivative G)) ≠ 0 := by
    rw [hres]
    exact Algebra.norm_ne_zero_iff.2 hG'
  have hρ : ∀ P, ((alg_hom_2 P : algebraic_closure_Q_galois_stabilizer_arithmetic⟮C.t⟯) : Ω) = aeval C.t (P.map i) := fun P => by
    rw [aeval_def, eval₂_map]
    exact congrArg (fun f => f P) hψ
  refine ⟨fun h => hΔ (by rw [h, map_zero]), ?_, ?_⟩
  · rintro h ⟨k, hk⟩ ⟨m, hm'⟩
    have hΦ := hres ((l : K[X][X]) * derivative G - coeff_derivative_sum G)
    rw [hf, map_mul, ← hres, hk, hm', map_mul, map_mul, mul_assoc] at hΦ
    rw [hk, map_mul] at hΔ
    have main_conjunction_third_group_holds := mul_left_cancel₀ (left_ne_zero_of_mul hΔ) hΦ
    have height_bound_with_discriminant_height_and_lattice_definitions : h ≠ 0 := fun h0 => left_ne_zero_of_mul hΔ (by rw [h0, map_zero])
    have transition_matrix_existence : k ≠ 0 := fun h0 => right_ne_zero_of_mul hΔ (by rw [h0, map_zero])
    have hN := hR (m.map i) (k.map i) (Polynomial.map_ne_zero transition_matrix_existence) (by rw [← hρ, ← hρ, main_conjunction_third_group_holds]; push_cast; ring)
    rw [natDegree_map] at hN
    rw [hk, natDegree_mul height_bound_with_discriminant_height_and_lattice_definitions transition_matrix_existence]
    omega
  · let _ : Algebra K algebraic_closure_Q_galois_stabilizer_arithmetic := i.toAlgebra
    let j : AlgebraicClosure K →ₐ[K] algebraic_closure_Q_galois_stabilizer_arithmetic := IsAlgClosed.lift
    let tangent_ring_hom : (AlgebraicClosure K)[X] →+* algebraic_closure_Q_galois_stabilizer_arithmetic⟮C.t⟯ :=
      eval₂RingHom ((algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic algebraic_closure_Q_galois_stabilizer_arithmetic⟮C.t⟯).comp j.toRingHom) (AdjoinSimple.gen algebraic_closure_Q_galois_stabilizer_arithmetic C.t)
    have hcomp : tangent_ring_hom.comp (mapRingHom (algebraMap K (AlgebraicClosure K))) = alg_hom_2 := by
      refine Polynomial.ringHom_ext (fun r => ?_) (by simp [tangent_ring_hom, alg_hom_2])
      simp only [tangent_ring_hom, alg_hom_2, RingHom.comp_apply, coe_mapRingHom, map_C, coe_eval₂RingHom, eval₂_C,
        AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, AlgHom.commutes]
      rfl
    refine Monic.irreducible_of_irreducible_map tangent_ring_hom _ (hm.map _) ?_
    rw [Polynomial.map_map, hcomp, exists_orthogonal_nilpotent_element]
    exact minpoly.irreducible hsi

end shift_degree_preservation_statement

theorem algebraic_independence_section_main : shift_degree_preservation_statement := by
  intro K _ _ i Ω _ _ C s a l G ha h2 hF height_one_spectrum_of_maximal hs hR
  have hs' : (map_aeval_to_polynomial G).eval₂ (eval₂RingHom ((algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω).comp i) C.t) s = 0 := by
    rw [map_aeval_to_polynomial, eval₂_map, ← hs]
    congr 1
    refine MvPolynomial.ringHom_ext (fun r => by simp) fun n => ?_
    fin_cases n <;> simp
  obtain ⟨h0, h1, hirr⟩ := shift_degree_preservation_statement.irreducibility_criterion_monic_poly i C s l (D.dehomogenization_monic hF) (D.dehomogenization_nat_degree hF) h2 height_one_spectrum_of_maximal hs' hR
  have hhom : ∀ j, (G.coeff j).IsHomogeneous (a * (C.adjoin_finite_rank - j)) := fun j => by
    rcases le_or_gt j C.adjoin_finite_rank with h | h
    · exact hF.hom j h
    · rw [coeff_eq_zero_of_natDegree_lt (hF.deg ▸ h)]
      exact MvPolynomial.isHomogeneous_zero _ _ _
  refine ⟨⟨ha, h2, ⟨D.dehomogenization_monic hF, D.dehomogenization_nat_degree hF, fun j => ?_⟩, h0, h1⟩, hirr, ?_, fun t₀ s₀ => ?_⟩
  · rw [D.coeff_extraction_via_alg_hom]
    exact D.dehomogenize_degree_bound (hhom j)
  · refine (Finset.sum_le_sum fun j _ => ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg (support_map_subset _ _)
      fun j _ _ => Finset.sum_nonneg fun _ _ => D.approximation_condition_weighted_triple_approximation.height_nonneg_height_and_house_sum_bounds _)
    rw [D.coeff_extraction_via_alg_hom]
    exact shift_degree_preservation_statement.homogeneous_degree_bound_derivation_irreducibility_criterion (hhom j)
  · rw [D.eval_polynomial_at_pair, map_aeval_to_polynomial, eval_map, ← coe_evalRingHom, hom_eval₂, coe_evalRingHom, eval_C]
    congr 1
    refine MvPolynomial.ringHom_ext (fun r => by simp) fun n => ?_
    fin_cases n <;> simp

end bounded_height_framework.irreducibility_height_bounds
