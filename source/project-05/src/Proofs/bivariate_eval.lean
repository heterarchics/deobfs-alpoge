module
public import Proofs.alg_independence_transfer
public import Proofs.multiplicative_height_bounds

@[expose] public section

noncomputable section
namespace bounded_height_framework.valid_construction.bivariate_transcendence_valuation
open MvPolynomial bounded_height_framework.V.extended_scheme_height_properties bounded_height_framework.V.algebraic_independence_bounding NumberField Height Module Filter algebraic_independence_and_ring_homomorphisms

def eval_two_var_polynomial (H : MvPolynomial (Fin 2) ℤ) : lie_adjoint_and_bilinear_forms := aeval ![(Polynomial.C Polynomial.X : lie_adjoint_and_bilinear_forms), Polynomial.X] H

theorem nested_aeval_equals_direct_aeval {A : Type} [CommRing A] [Algebra ℚ A] (u v : A) (H : MvPolynomial (Fin 2) ℤ) :
    Polynomial.aevalAeval u v (eval_two_var_polynomial H) = aeval ![u, v] H := by
  have := comp_aeval_apply (f := ![(Polynomial.C Polynomial.X : lie_adjoint_and_bilinear_forms), Polynomial.X])
    ((Polynomial.aevalAeval u v : lie_adjoint_and_bilinear_forms →ₐ[ℚ] A).restrictScalars ℤ) H
  rw [AlgHom.restrictScalars_apply] at this
  rw [eval_two_var_polynomial, this]
  congr 2
  funext i
  fin_cases i <;> simp

theorem universal_implication_prop : universal_function_implies_main_transcendence := by
  intro G h_alg_indep_basis K _ _ P s m φ hK hind hreg
  classical
  set a : Fin 4 → K := ![1, P.x, P.y, s] with ha
  have h0 : a 0 = 1 := rfl
  have hb := variable_not_in_ideal_algebraic_independence_and_ring_homomorphisms a h0
  let V := span_set a h0
  let L := V.adjoin_y_gamma
  let w := ratio_map V (1 : ℚ) hb
  let T : Fin 2 → Fin (V.M + 1) := ![1, 2]
  let t : Fin 2 → L := fun l => w (some (T l))
  let e : L ≃+* K := RingEquiv.ofBijective (subring_to_K_ring_hom a h0) (bijective_adjoin_fin4 a h0 hK)
  have he : ∀ o, e (w o) = o.elim 1 a := evaluation_of_constructed_element_algebraic_independence_and_ring_homomorphisms a h0 hb
  have het : ∀ l, e (t l) = ![P.x, P.y] l := fun l => by
    fin_cases l
    exacts [he (some 1), he (some 2)]
  have h_equivariant_perm := pair_is_transcendence_basis P
  have htop : IntermediateField.adjoin ℚ (Set.range fun o => e (w o)) = ⊤ := by
    rw [eq_top_iff, ← hK, IntermediateField.adjoin_le_iff]
    rintro _ (rfl | rfl | rfl) <;> apply IntermediateField.subset_adjoin
    exacts [⟨some 1, he _⟩, ⟨some 2, he _⟩, ⟨some 3, he _⟩]
  have h_sum_elim_eq_2 : (fun l => e (t l)) = ![P.x, P.y] := funext het
  have hq := fun i => eventually_approximation_via_adjoin_top e w htop (e.symm (φ i))
  have hr := fun o => eventually_approximation_algebraic_element e t (w o) (by rw [h_sum_elim_eq_2]; exact h_equivariant_perm.isAlgebraic.isAlgebraic _)
  obtain ⟨g, h_vec_mul_zero_2, hgr, hgq⟩ :=
    ((eventually_ge_atTop (V.M + m)).and ((eventually_all.2 hr).and (eventually_all.2 hq))).exists
  have hS := finite_set_of_polynomials_with_property (Fin 2) (G g)
  let lattice_reindexing_linear_maps : Finset (MvPolynomial (Fin 2) ℤ) := hS.toFinset.filter (· ≠ 0)
  have morphism_evaluation_at_points := P.independent.restrictScalars (algebraMap ℤ ℚ).injective_int
  refine ⟨∏ H ∈ lattice_reindexing_linear_maps, eval_two_var_polynomial H, fun h => ?_, fun F _ _ => ?_⟩
  · have := congrArg (Polynomial.aevalAeval P.x P.y) h
    rw [map_zero, map_prod] at this
    obtain ⟨H, hH, hz⟩ := Finset.prod_eq_zero_iff.1 this
    rw [nested_aeval_equals_direct_aeval] at hz
    exact (Finset.mem_filter.1 hH).2 (morphism_evaluation_at_points.eq_zero_of_aeval_eq_zero H hz)
  have hθ : IntermediateField.adjoin ℚ {(1 : ℚ)} = ⊤ := eq_top_iff.2 fun q _ => by
    simpa using IntermediateField.algebraMap_mem (IntermediateField.adjoin ℚ {(1 : ℚ)}) q
  set H₀ : ℝ := G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) * finrank ℚ F
  have hfin := Northcott.finite_le (h := (logHeight₁ : F → ℝ)) H₀
  refine (Set.Finite.pi (t := fun _ : Fin 3 => {z : F | logHeight₁ z ≤ H₀}) fun _ => hfin).subset ?_
  rintro p ⟨h_has_fderiv_2, p_le_h⟩
  rw [Set.mem_univ_pi]
  intro j
  let x : Fin (V.M + 1) → F := Fin.cons 1 p
  have existence_special_eigenvector : V.is_common_zero_point x := by
    refine ⟨fun h => one_ne_zero (congrFun h 0), fun R hR => ?_⟩
    have hR' : aeval ![P.x, P.y, s] (aeval (Fin.cons 1 X : Fin 4 → MvPolynomial (Fin 3) ℚ) R) = 0 :=
      (aeval_cons_composition ![P.x, P.y, s] R).trans (eval_zero_implies_aeval_zero_algebraic_independence_and_ring_homomorphisms a R hR)
    exact (aeval_cons_composition p R).symm.trans (h_has_fderiv_2 _ hR')
  rcases h_alg_indep_basis g ℚ 1 V 0 hb 2 m T (fun i => e.symm (φ i)) hθ h_vec_mul_zero_2
      (algebraic_independence_preserved_under_ring_equiv_algebraic_independence_and_ring_homomorphisms e (by rw [← h_sum_elim_eq_2] at h_equivariant_perm; exact h_equivariant_perm.1)) hgr hgq
      (algebraic_independence_transfer_algebraic_independence_and_ring_homomorphisms P e t het m φ hind hreg) F x existence_special_eigenvector one_ne_zero with ⟨H, h_alg_indep_apply, h_second_component_16, h_coeff_degree_3⟩ | hineq
  · exfalso
    have hxy : (fun l => x (T l) / x 0) = ![p 0, p 1] := funext fun l => by fin_cases l <;> exact div_one _
    rw [hxy] at h_coeff_degree_3
    rw [map_prod] at p_le_h
    have hmem : H ∈ lattice_reindexing_linear_maps := Finset.mem_filter.2 ⟨hS.mem_toFinset.2 h_second_component_16, h_alg_indep_apply⟩
    exact Finset.prod_ne_zero_iff.1 p_le_h H hmem (by rw [nested_aeval_equals_direct_aeval]; exact h_coeff_degree_3)
  · have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
    rw [div_le_iff₀ hd] at hineq
    exact (bounded_height_framework.V.homogeneous_aeval_and_localization.logHeight_one_le_cons_height       p j).trans hineq

end bounded_height_framework.valid_construction.bivariate_transcendence_valuation
