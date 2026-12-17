module
public import Proofs.valuation_wronskian_properties
public import Proofs.stalk_definedness_generic_point

@[expose] public section

noncomputable section
namespace bounded_height_framework.distance_completeness.height_norm_convergence_estimate
open NumberField Module TopologicalSpace bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.extended_scheme_height_properties bounded_height_framework.distance_completeness proper_integral_group_object_etale_derivations_galois_spectrum

private theorem coeff_natAbs_bounded_by_2_pow_e {e : ℕ} {σ : Type} {H : MvPolynomial σ ℤ} (hH : bounded_height_number_field_structure e H)
    (s : σ →₀ ℕ) : (H.coeff s).natAbs ≤ 2 ^ e := by
  classical
  by_cases hs : s ∈ H.support
  · exact (Finset.single_le_sum (f := fun a => (H.coeff a).natAbs)
      (fun _ _ => Nat.zero_le _) hs).trans hH.2
  · rw [MvPolynomial.mem_support_iff, not_not] at hs
    simp [hs]

private theorem coeff_in_interval_by_height {e : ℕ} {σ : Type} {H : MvPolynomial σ ℤ} (hH : bounded_height_number_field_structure e H)
    (s : σ →₀ ℕ) : H.coeff s ∈ Set.Icc (-(2 ^ e : ℤ)) (2 ^ e) := by
  have h : ((H.coeff s).natAbs : ℤ) ≤ 2 ^ e := by exact_mod_cast coeff_natAbs_bounded_by_2_pow_e hH s
  rw [Int.natCast_natAbs] at h
  exact abs_le.mp h

private theorem bounded_poly_exponent_bound {e : ℕ} {σ : Type} {H : MvPolynomial σ ℤ} (hH : bounded_height_number_field_structure e H)
    {s : σ →₀ ℕ} (hs : s ∈ H.support) (i : σ) : s i ≤ e :=
  (MvPolynomial.monomial_le_degreeOf i hs).trans ((MvPolynomial.degreeOf_le_totalDegree H i).trans hH.1)

private theorem bounded_degree_mvpoly_finite (σ : Type) [Finite σ] (e : ℕ) :
    {H : MvPolynomial σ ℤ | bounded_height_number_field_structure e H}.Finite := by
  classical
  have hT : (Set.univ.pi fun _ : σ → Fin (e + 1) => Set.Icc (-(2 ^ e : ℤ)) (2 ^ e)).Finite :=
    Set.Finite.pi fun _ => Set.finite_Icc _ _
  refine Set.Finite.of_finite_image (f := fun H : MvPolynomial σ ℤ => fun v : σ → Fin (e + 1) =>
    H.coeff (Finsupp.equivFunOnFinite.symm fun i => (v i : ℕ))) (hT.subset ?_) ?_
  · rintro _ ⟨H, hH, rfl⟩ v -
    exact coeff_in_interval_by_height hH _
  · intro H hH H' h_apply_4 h_extra_21
    ext s
    by_cases hs : s ∈ H.support ∨ s ∈ H'.support
    · have key : ∀ i, s i < e + 1 := fun i =>
        Nat.lt_succ_of_le (hs.elim (fun h => bounded_poly_exponent_bound hH h i) fun h => bounded_poly_exponent_bound h_apply_4 h i)
      have h := congrFun h_extra_21 fun i => ⟨s i, key i⟩
      simpa only [Fin.val_mk, Finsupp.equivFunOnFinite_symm_coe] using h
    · rw [not_or, MvPolynomial.mem_support_iff, MvPolynomial.mem_support_iff, not_not, not_not] at hs
      rw [hs.1, hs.2]

private theorem eval_point_commutes_with_aeval {k : Type} [Field k] {V : proper_integral_group_object_etale_derivations_galois_spectrum k} {F : Type} [Field F] [Algebra k F]
    (P : V.pointed_stalk_hom F) {σ : Type} (τ : σ → V.K) (hτ : ∀ j, formally_rational_at_point P.pt (τ j)) (H : MvPolynomial σ ℤ) :
    formally_rational_at_point P.pt (MvPolynomial.aeval τ H) ∧
      P.gen_element_of_index_schanuel_main_existence (MvPolynomial.aeval τ H) = MvPolynomial.aeval (P.gen_element_of_index_schanuel_main_existence ∘ τ) H := by
  induction H using MvPolynomial.induction_on with
  | C a =>
    have h : MvPolynomial.aeval τ (MvPolynomial.C a) = algebraMap k V.K (a : k) := by
      rw [MvPolynomial.aeval_C, eq_intCast, map_intCast]
    refine ⟨h ▸ valuation_on_constants _ _, ?_⟩
    rw [h, P.evaluation_on_constants]
    simp
  | add p r hp hr =>
    rw [map_add, map_add, P.derivation_map_add hp.1 hr.1, hp.2, hr.2]
    exact ⟨(stalk_image_subring P.pt).add_mem hp.1 hr.1, rfl⟩
  | mul_X p j hp =>
    rw [map_mul, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X, P.evaluation_multiplicative_quadratic_form_evaluation_properties hp.1 (hτ j), hp.2]
    exact ⟨(stalk_image_subring P.pt).mul_mem hp.1 (hτ j), rfl⟩

private def open_to_closed_complement {X : Type} [TopologicalSpace X] (U : Opens X) : Closeds X :=
  ⟨(U : Set X)ᶜ, U.isOpen.isClosed_compl⟩

private theorem open_complement_not_top {X : Type} [TopologicalSpace X] {U : Opens X} {x : X} (hx : x ∈ U) :
    open_to_closed_complement U ≠ ⊤ := by
  intro h
  have : x ∈ (open_to_closed_complement U : Set X) := by rw [h, Closeds.coe_top]; trivial
  exact this hx

theorem tower_existence_from_integer (hU : proper_closed_generic_point_regularity) {k : Type} [Field k] [NumberField k] {V : proper_integral_group_object_etale_derivations_galois_spectrum k} {q s : ℕ}
    (𝒜 : V.covering_data_divisor_valuation_covering_data q s) (h𝒜 : ∀ i, ∃ x, x ∈ (𝒜.U i).1) (E : Finset ℕ) (Φ : Finset V.K) (hΦ : 0 ∉ Φ) {ι : Type}
    [Finite ι] (D : ι → V.divisor_data) : ∃ Z : Closeds V.X, Z ≠ ⊤ ∧
      ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.pointed_stalk_hom F), P.pt ∉ Z →
        (∀ i, P.pt ∈ (𝒜.U i).1) ∧ (∀ f ∈ Φ, regular_and_invertible P.pt f) ∧ (∀ a, P.pt ∉ (D a).singular_locus) ∧
          ∀ e ∈ E, ¬ bounded_algebraic_dependence e (P.gen_element_of_index_schanuel_main_existence ∘ 𝒜.τ) := by
  obtain ⟨h_tau_3, hsupp, hunion⟩ := hU k V
  set S : Set (MvPolynomial (Fin V.dim) ℤ) := {H | H ≠ 0 ∧ ∃ e ∈ E, bounded_height_number_field_structure e H}
  have h_finite_4 : S.Finite := by
    refine (Set.Finite.biUnion E.finite_toSet fun e _ => bounded_degree_mvpoly_finite (Fin V.dim) e).subset ?_
    rintro H ⟨-, e, he, hH⟩
    exact Set.mem_biUnion he hH
  have kernel_nonzero : ∀ H ∈ S, MvPolynomial.aeval 𝒜.τ H ≠ 0 := by
    rintro H ⟨hH, -⟩ h
    have h' : MvPolynomial.aeval 𝒜.τ (MvPolynomial.map (algebraMap ℤ ℚ) H) = 0 := by
      rw [MvPolynomial.aeval_map_algebraMap, h]
    have h0 := (algebraicIndependent_iff.1 𝒜.independent) _ h'
    exact hH (MvPolynomial.map_injective _ (algebraMap ℤ ℚ).injective_int (h0.trans (map_zero _).symm))
  set Ψ : Set V.K := (Φ : Set V.K) ∪ (fun H => MvPolynomial.aeval 𝒜.τ H) '' S
  have h_finite_union : Ψ.Finite := Φ.finite_toSet.union (h_finite_4.image _)
  have has_fderiv_at : (0 : V.K) ∉ Ψ := by
    rintro (h | ⟨H, hH, h⟩)
    · exact hΦ h
    · exact kernel_nonzero H hH h
  obtain ⟨Z₀, zero_set_exists, h_z0_exists⟩ := h_tau_3 Ψ h_finite_union has_fderiv_at
  choose definable_by_bounded_degree_polynomials h_coeff_bounded_3 h_bdd_degree using fun a => hsupp (D a)
  let closeds_map : Unit ⊕ Fin (q + 1) ⊕ ι → Closeds V.X
    | .inl _ => Z₀
    | .inr (.inl i) => open_to_closed_complement (𝒜.U i).1
    | .inr (.inr a) => definable_by_bounded_degree_polynomials a
  have cubic_diophantine_bound_for_helper_fn : ∀ j, closeds_map j ≠ ⊤ := by
    rintro (_ | i | a)
    · exact zero_set_exists
    · obtain ⟨x, hx⟩ := h𝒜 i
      exact open_complement_not_top hx
    · exact h_coeff_bounded_3 a
  obtain ⟨Z, morphism_evaluation_at_points, h_le_to_nat⟩ := hunion _ closeds_map cubic_diophantine_bound_for_helper_fn
  refine ⟨Z, morphism_evaluation_at_points, fun F _ _ _ P hP => ?_⟩
  have hoff : ∀ j, P.pt ∉ (closeds_map j : Set V.X) := fun j h => hP (h_le_to_nat j h)
  have hU' : ∀ i, P.pt ∈ (𝒜.U i).1 := fun i => by
    by_contra h
    exact hoff (.inr (.inl i)) h
  have h_k_scalar_zero : ∀ f ∈ Ψ, regular_and_invertible P.pt f := h_z0_exists P.pt (hoff (.inl ()))
  refine ⟨hU', fun f hf => h_k_scalar_zero f (Or.inl hf), fun a h => hoff (.inr (.inr a)) (h_bdd_degree a h), ?_⟩
  rintro e he ⟨H, h_alg_indep_apply, h_second_component_16, house_zero_eq_zero_house_function_and_theta_polynomials⟩
  have hτ : ∀ l, formally_rational_at_point P.pt (𝒜.τ l) := fun l =>
    ((𝒜.psi_eval_dense_set_cover_map 0) _).2 (Algebra.subset_adjoin (R := k) (Set.mem_range_self (𝒜.base l))) P.pt (hU' 0)
  have complex_sign_to_zmod2 := (eval_point_commutes_with_aeval P 𝒜.τ hτ H).2
  have hunit := h_k_scalar_zero _ (Or.inr ⟨H, ⟨h_alg_indep_apply, e, he, h_second_component_16⟩, rfl⟩)
  exact (P.evaluation_nonzero_iff_valuation.2 hunit) (complex_sign_to_zmod2.trans house_zero_eq_zero_house_function_and_theta_polynomials)

end bounded_height_framework.distance_completeness.height_norm_convergence_estimate
