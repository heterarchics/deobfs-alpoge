module
public import Proofs.ramification_galois_descent
public import Proofs.specialization_transcendence

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.derivation_height_main.derivation_extension_and_dependence
open MvPolynomial Pointwise

variable (S : number_field_setup) {K : Type} [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K]

private theorem vanishing_on_generators_implies_vanishing {P : S.G.pointed_stalk_hom K} {q : MvPolynomial (Fin (S.r + 1)) S.E} {e : ℕ}
    (hq : q.IsHomogeneous e) (h : ∀ p ∈ S.lifted_data_construction P, aeval p.1.rep q = 0) : aeval P.1.rep q = 0 :=
  (S.equivalence_iff P P).2 (fun _ _ _ h0 => h0) q e hq h

private theorem product_vanishing_factor {P : S.G.pointed_stalk_hom K} {ι : Type} (s : Finset ι)
    (f : ι → MvPolynomial (Fin (S.r + 1)) S.E) (e : ι → ℕ) (hf : ∀ i ∈ s, (f i).IsHomogeneous (e i))
    (h : ∀ p ∈ S.lifted_data_construction P, aeval p.1.rep (∏ i ∈ s, f i) = 0) :
    ∃ i ∈ s, ∀ p ∈ S.lifted_data_construction P, aeval p.1.rep (f i) = 0 := by
  have h0 := vanishing_on_generators_implies_vanishing S (IsHomogeneous.prod s f e hf) h
  rw [map_prod, Finset.prod_eq_zero_iff] at h0
  obtain ⟨i, hi, h0⟩ := h0
  exact ⟨i, hi, fun p hp => hp (f i) (e i) (hf i hi) h0⟩

private theorem separating_homogeneous_polynomial_root_existence_number_field {P : S.G.pointed_stalk_hom K} {p : S.G.pointed_stalk_hom S.E} (hp : p ∉ S.lifted_data_construction P) :
    ∃ (q : MvPolynomial (Fin (S.r + 1)) S.E) (e : ℕ), q.IsHomogeneous e ∧
      (∀ p' ∈ S.lifted_data_construction P, aeval p'.1.rep q = 0) ∧ aeval p.1.rep q ≠ 0 := by
  have h : ¬ S.vanishing_condition_transcendence_setup (S.lifted_data_construction P) p := fun h => hp ((S.equivalence_iff P p).1 h)
  unfold number_field_setup.vanishing_condition_transcendence_setup at h
  push_neg at h
  exact h

private theorem aeval_map_commutes_with_equiv (τ : S.E ≃ₐ[S.k] S.E) (x : Fin (S.r + 1) → S.E)
    (q : MvPolynomial (Fin (S.r + 1)) S.E) :
    aeval (fun l => (τ : S.E →ₐ[S.k] S.E) (x l)) (map (τ : S.E →+* S.E) q) = τ (aeval x q) := by
  have h := eval₂_comp_left (τ : S.E →+* S.E) (algebraMap S.E S.E) x q
  rw [aeval_def, aeval_def, eval₂_map]
  refine Eq.trans ?_ h.symm
  congr 1

private theorem vanishing_invariant_under_equiv (τ : S.E ≃ₐ[S.k] S.E) (p : S.G.pointed_stalk_hom S.E)
    {q : MvPolynomial (Fin (S.r + 1)) S.E} {e : ℕ} (hq : q.IsHomogeneous e) :
    aeval (S.base_tag_true τ p).1.rep (map (τ : S.E →+* S.E) q) = 0 ↔ aeval p.1.rep q = 0 := by
  have hx : (S.base_tag_true τ p).compatibility_condition_extension_data_boundedness fun l => (τ : S.E →ₐ[S.k] S.E) (p.1.rep l) :=
    S.G.base_change_map_ideal_hom_spec S.homogeneous _ (gluing_data_structure_derivation_height_main.pointed_stalk_hom.representative_satisfies_representative_relation p)
  obtain ⟨u, hu, hrep⟩ := gluing_data_structure_derivation_height_main.pointed_stalk_hom.compatibility_condition_extension_data_boundedness.kernel_eq_image_pi_smul hx (gluing_data_structure_derivation_height_main.pointed_stalk_hom.representative_satisfies_representative_relation (S.base_tag_true τ p))
  rw [hrep, tensor_product_transcendence_degree.aeval_homogeneous_scaling_valuation_subring_evaluation_bounds (hq.map _), mul_eq_zero,
    or_iff_right (pow_ne_zero _ hu)]
  rw [aeval_map_commutes_with_equiv, map_eq_zero_iff _ τ.injective]

private theorem norm_scaling_under_isomorphism {q : MvPolynomial (Fin (S.r + 1)) S.E} {e : ℕ} (hq : q.IsHomogeneous e) :
    ∃ (O : Finset (MvPolynomial (Fin (S.r + 1)) S.E)) (N : MvPolynomial (Fin (S.r + 1)) S.k) (d : ℕ),
      q ∈ O ∧ (∀ q' ∈ O, ∃ τ : S.E ≃ₐ[S.k] S.E, q' = map (τ : S.E →+* S.E) q) ∧ N.IsHomogeneous d ∧
      map (algebraMap S.k S.E) N = ∏ q' ∈ O, q' := by
  classical
  have hfin : (Set.range fun τ : S.E ≃ₐ[S.k] S.E => map (τ : S.E →+* S.E) q).Finite := by
    refine Set.Finite.of_injOn (f := fun q' (m : q.support) => q'.coeff m.1)
      (t := Set.pi Set.univ fun m : q.support => (minpoly S.k (q.coeff m.1)).rootSet S.E) ?_ ?_
      (Set.Finite.pi fun _ => Polynomial.rootSet_finite _ _)
    · rintro _ ⟨τ, rfl⟩ m _
      have hint : IsIntegral S.k (q.coeff m.1) := Algebra.IsIntegral.isIntegral _
      rw [Polynomial.mem_rootSet]
      refine ⟨minpoly.ne_zero hint, ?_⟩
      have h := Polynomial.aeval_algHom_apply (τ : S.E →ₐ[S.k] S.E) (q.coeff m.1) (minpoly S.k (q.coeff m.1))
      rw [minpoly.aeval, map_zero] at h
      simpa [coeff_map] using h
    · rintro _ ⟨σ, rfl⟩ _ ⟨τ, rfl⟩ h
      ext m
      by_cases hm : m ∈ q.support
      · exact congrFun h ⟨m, hm⟩
      · rw [notMem_support_iff] at hm
        simp [coeff_map, hm]
  set O := hfin.toFinset with hO
  have hmem : ∀ q', q' ∈ O ↔ ∃ τ : S.E ≃ₐ[S.k] S.E, map (τ : S.E →+* S.E) q = q' := fun q' => by
    rw [hO, Set.Finite.mem_toFinset, Set.mem_range]
  have h_ratio_in_o_2 : q ∈ O := (hmem q).2 ⟨1, by ext m; simp [coeff_map]⟩
  have is_unit_preserved_under_ring_map : ∀ σ : S.E ≃ₐ[S.k] S.E, ∀ q' ∈ O, map (σ : S.E →+* S.E) q' ∈ O := by
    intro σ q' hq'
    obtain ⟨τ, rfl⟩ := (hmem q').1 hq'
    exact (hmem _).2 ⟨σ * τ, by ext m; simp [coeff_map]⟩
  have hfix : ∀ σ : S.E ≃ₐ[S.k] S.E, map (σ : S.E →+* S.E) (∏ q' ∈ O, q') = ∏ q' ∈ O, q' := by
    intro σ
    rw [map_prod]
    exact Finset.prod_nbij' (fun q' => map (σ : S.E →+* S.E) q') (fun q' => map ((σ⁻¹ : S.E ≃ₐ[S.k] S.E) : S.E →+* S.E) q')
      (is_unit_preserved_under_ring_map σ) (is_unit_preserved_under_ring_map σ⁻¹) (fun q' _ => by ext m; simp [coeff_map]) (fun q' _ => by ext m; simp [coeff_map])
      (fun _ _ => rfl)
  haveI : IsGalois S.k S.E := IsAlgClosure.isGalois S.k S.E
  obtain ⟨N, hN⟩ : (∏ q' ∈ O, q') ∈ Set.range (map (algebraMap S.k S.E)) := by
    rw [mem_range_map_iff_coeffs_subset]
    intro c hc
    obtain ⟨m, -, rfl⟩ := mem_coeffs_iff.1 hc
    have h1 : (∏ q' ∈ O, q').coeff m ∈ (⊥ : IntermediateField S.k S.E) := by
      rw [← InfiniteGalois.fixedField_fixingSubgroup ⊥, IntermediateField.mem_fixedField_iff]
      intro σ _
      have h := congrArg (fun P => P.coeff m) (hfix σ)
      simp only [coeff_map] at h
      exact h
    exact IntermediateField.mem_bot.1 h1
  have hhom : (∏ q' ∈ O, q').IsHomogeneous (∑ _q' ∈ O, e) :=
    IsHomogeneous.prod O (fun q' => q') (fun _ => e) fun q' hq' => by
      obtain ⟨τ, rfl⟩ := (hmem q').1 hq'
      exact hq.map _
  refine ⟨O, N, ∑ _q' ∈ O, e, h_ratio_in_o_2, fun q' hq' => ?_, ?_, hN⟩
  · obtain ⟨τ, rfl⟩ := (hmem q').1 hq'
    exact ⟨τ, rfl⟩
  · intro m hm
    refine hhom ?_
    rw [← hN, coeff_map]
    exact (map_ne_zero_iff _ (algebraMap S.k S.E).injective).2 hm

theorem galois_stable_subgroup (hC : divisibility_closure_condition) {P : S.G.pointed_stalk_hom K}
    (hk : ∀ (q : MvPolynomial (Fin (S.r + 1)) S.k) (m : ℕ), q.IsHomogeneous m → aeval P.1.rep q = 0 →
      ∀ p : S.G.pointed_stalk_hom S.E, aeval p.1.rep q = 0) :
    ∃ H : AddSubgroup (S.G.pointed_stalk_hom S.E), S.lifted_data_construction P = (H : Set (S.G.pointed_stalk_hom S.E)) ∧
      ∀ τ : S.E ≃ₐ[S.k] S.E, ∀ p ∈ H, S.base_tag_true τ p ∈ H := by
  classical
  obtain ⟨G₀, hG₀⟩ := hC S ⊤ fun p _ => AddSubgroup.mem_top p
  obtain ⟨n, hn, cont_diff_composed⟩ := number_field_setup.admissible_pair_transcendence_setup.subgroup_index_finite_torsion S hG₀
  obtain ⟨-, hfi, gauss_valuation_on_polynomials, K₀, _, _, _, _, Z, -, morphism_evaluation_at_points⟩ := hG₀
  have hstab : ∀ τ : S.E ≃ₐ[S.k] S.E, ∀ p ∈ G₀, S.base_tag_true τ p ∈ G₀ := by
    intro τ p hp
    obtain ⟨p', -, rfl⟩ := gauss_valuation_on_polynomials n hn p hp
    rw [map_nsmul]
    exact cont_diff_composed _ (AddSubgroup.mem_top _)
  have h_homogeneous_in_set : ∀ (q : MvPolynomial (Fin (S.r + 1)) S.E) (e : ℕ), q.IsHomogeneous e → aeval P.1.rep q = 0 →
      ∀ g ∈ G₀, aeval g.1.rep q = 0 := by
    intro q e hq hP0 g hg
    obtain ⟨O, N, d, h_ratio_in_o_2, hO, hN, hNO⟩ := norm_scaling_under_isomorphism S hq
    have scalar_point_eq_zero : aeval P.1.rep N = 0 := by
      have h := aeval_map_algebraMap (R := S.k) (A := S.E) P.1.rep N
      rw [← h, hNO, map_prod]
      exact Finset.prod_eq_zero h_ratio_in_o_2 hP0
    have H_product_rule : ∀ p ∈ S.lifted_data_construction Z, aeval p.1.rep (∏ q' ∈ O, q') = 0 := fun p _ => by
      rw [← hNO, aeval_map_algebraMap]
      exact hk N d hN scalar_point_eq_zero p
    obtain ⟨q', h_q_prime_2, hq'⟩ := product_vanishing_factor S O (fun q' => q') (fun _ => e)
      (fun q' h => by obtain ⟨τ, rfl⟩ := hO q' h; exact hq.map _) H_product_rule
    obtain ⟨τ, rfl⟩ := hO q' h_q_prime_2
    rw [← vanishing_invariant_under_equiv S τ g hq]
    refine hq' _ ?_
    rw [morphism_evaluation_at_points]
    exact hstab τ g hg
  have hsub : ∀ g ∈ G₀, g ∈ S.lifted_data_construction P := by
    intro g hg
    by_contra integer_primitive
    obtain ⟨q, e, hq, h_root_exists_3, denominator_exists⟩ := separating_homogeneous_polynomial_root_existence_number_field S integer_primitive
    exact denominator_exists (h_homogeneous_in_set q e hq (vanishing_on_generators_implies_vanishing S hq h_root_exists_3) g hg)
  have hrel : G₀.relIndex ⊤ ≠ 0 := hfi.index_ne_zero
  rw [AddSubgroup.relIndex_top_right] at hrel
  haveI : G₀.FiniteIndex := ⟨hrel⟩
  haveI : Fintype (S.G.pointed_stalk_hom S.E ⧸ G₀) := Fintype.ofFinite _
  have main_bound_applied : ∀ c p : S.G.pointed_stalk_hom S.E, p ∈ S.lifted_data_construction (Z + S.const K₀ c) ↔ -c + p ∈ G₀ := by
    intro c p
    rw [number_field_setup.stabilizer_translation.add_const_2, morphism_evaluation_at_points]
    constructor
    · rintro ⟨x, hx, rfl⟩
      simpa using hx
    · intro h
      exact ⟨-c + p, h, by simp⟩
  have house_one_le_one_house_function_and_theta_polynomials : ∃ c : S.G.pointed_stalk_hom S.E, ∀ y ∈ S.lifted_data_construction P, -c + y ∈ G₀ := by
    by_contra hno
    push_neg at hno
    choose y h_y_exists_8 hyc using hno
    choose q e hq hqc hq_mem using fun c => separating_homogeneous_polynomial_root_existence_number_field S ((main_bound_applied c (y c)).not.2 (hyc c))
    let T := (Finset.univ : Finset (S.G.pointed_stalk_hom S.E ⧸ G₀)).image Quotient.out
    have H_product_rule : ∀ p ∈ S.lifted_data_construction P, aeval p.1.rep (∏ c ∈ T, q c) = 0 := by
      intro p _
      rw [map_prod]
      refine Finset.prod_eq_zero (Finset.mem_image_of_mem _ (Finset.mem_univ (p : S.G.pointed_stalk_hom S.E ⧸ G₀)))
        (hqc _ p ((main_bound_applied _ p).2 ?_))
      exact QuotientAddGroup.eq.1 (QuotientAddGroup.out_eq' _)
    obtain ⟨c, -, hc⟩ := product_vanishing_factor S T q e (fun c _ => hq c) H_product_rule
    exact hq_mem c (hc _ (h_y_exists_8 c))
  obtain ⟨c, hc⟩ := house_one_le_one_house_function_and_theta_polynomials
  have hc0 : -c ∈ G₀ := by simpa using hc 0 (hsub 0 G₀.zero_mem)
  refine ⟨G₀, Set.Subset.antisymm (fun y hy => ?_) hsub, hstab⟩
  simpa using G₀.add_mem (G₀.neg_mem hc0) (hc y hy)

end valuation_height_bounds_3.derivation_height_main.derivation_extension_and_dependence
