module
public import Proofs.bounded_transcendence_degree
public import Proofs.effective_nullstellensatz
public import Proofs.integral_extension

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main.divisibility_closure_condition
open MvPolynomial gluing_data_structure_derivation_height_main
variable (S : number_field_setup)

section
variable {K L : Type} [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K]
  [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]

private theorem homogeneous_aeval_vanishing_equivalence {M : Type} [Field M] [Algebra S.k M] [Algebra S.E M] {P : S.G.pointed_stalk_hom M}
    {x y : Fin (S.r + 1) → M} (hx : P.compatibility_condition_extension_data_boundedness x) (hy : P.compatibility_condition_extension_data_boundedness y) {q : MvPolynomial (Fin (S.r + 1)) S.E} {e : ℕ}
    (hq : q.IsHomogeneous e) : aeval x q = 0 ↔ aeval y q = 0 := by
  obtain ⟨u, hu, rfl⟩ := hx.kernel_eq_image_pi_smul hy
  rw [tensor_product_transcendence_degree.aeval_homogeneous_scaling_valuation_subring_evaluation_bounds hq, mul_eq_zero, or_iff_right (pow_ne_zero _ hu)]

private theorem pair_membership_transfer_via_injective_algebra_map {A : Type} [CommRing A] [Algebra S.E A] (i : A →ₐ[S.E] K)
    (hi : Function.Injective i) (φ : A →ₐ[S.E] L) {J : AddSubgroup (S.G.pointed_stalk_hom K × S.G.pointed_stalk_hom L)}
    (left_kernel_of_one_minus_eps : ∀ P p, (P, p) ∈ J ↔ ∃ z : Fin (S.r + 1) → A, P.compatibility_condition_extension_data_boundedness (fun l => i (z l)) ∧ p.compatibility_condition_extension_data_boundedness fun l => φ (z l))
    {P : S.G.pointed_stalk_hom K} {p : S.G.pointed_stalk_hom L} (h : (P, p) ∈ J) {x : Fin (S.r + 1) → A} {o : Fin (S.r + 1)} (hxo : x o = 1)
    (hP : P.compatibility_condition_extension_data_boundedness fun l => i (x l)) : p.compatibility_condition_extension_data_boundedness fun l => φ (x l) := by
  obtain ⟨z, hPz, hpz⟩ := (left_kernel_of_one_minus_eps P p).1 h
  obtain ⟨u, -, hz⟩ := hP.kernel_eq_image_pi_smul hPz
  have h_cross_block : ∀ l, z l = z o * x l := by
    intro l
    apply hi
    have h1 := congrFun hz l
    have h2 := congrFun hz o
    simp only [Pi.smul_apply, smul_eq_mul, hxo, map_one, mul_one] at h1 h2
    rw [map_mul, h1, h2]
  have compat_bounded : p.compatibility_condition_extension_data_boundedness (φ (z o) • fun l => φ (x l)) := by
    convert hpz using 1
    funext l
    rw [h_cross_block l, map_mul]
    rfl
  have hc : φ (z o) ≠ 0 := by
    intro h0
    obtain ⟨kernel_nonzero, -⟩ := compat_bounded
    exact kernel_nonzero (by rw [h0, zero_smul])
  have := compat_bounded.smul (inv_ne_zero hc)
  rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at this

private theorem specialization_transfer_via_injective_alg_hom {A : Type} [CommRing A] [Algebra S.E A] (i : A →ₐ[S.E] K)
    (hi : Function.Injective i) (φ : A →ₐ[S.E] L) {x : Fin (S.r + 1) → A} {o : Fin (S.r + 1)}
    (ho : S.ω.base_point_condition o fun l => i (x l)) : ∃ p : S.G.pointed_stalk_hom L, p.compatibility_condition_extension_data_boundedness fun l => φ (x l) := by
  refine pointed_stalk_hom.common_zero_gives_projective_point S.homogeneous (fun j => ?_) ⟨o, ho.1, ?_⟩
  · have h1 : aeval (fun l => i (x l)) (map (algebraMap S.k S.E) (S.ρ j)) = 0 := by
      rw [aeval_map_algebraMap]
      exact ho.2.2 j
    rw [tensor_product_transcendence_degree.aeval_alg_hom_commute] at h1
    have h2 : aeval x (map (algebraMap S.k S.E) (S.ρ j)) = 0 := hi (h1.trans (map_zero i).symm)
    have h3 := tensor_product_transcendence_degree.aeval_alg_hom_commute φ x (map (algebraMap S.k S.E) (S.ρ j))
    rwa [h2, map_zero, aeval_map_algebraMap] at h3
  · have hxo : x o = 1 := hi (by rw [map_one]; exact ho.2.1)
    show φ (x o) ≠ 0
    rw [hxo, map_one]
    exact one_ne_zero

private theorem finite_set_adjoin_is_finitely_generated {s : Set K} (hs : s.Finite) : (Algebra.adjoin S.E s).FG :=
  ⟨hs.toFinset, by rw [Set.Finite.coe_toFinset]⟩

private theorem fg_subalgebra_admits_retraction (T : Subalgebra S.E K) (hT : T.FG) : Nonempty (T →ₐ[S.E] S.E) := by
  haveI : IsAlgClosed S.E := IsAlgClosure.isAlgClosed S.k
  haveI : Algebra.FiniteType S.E T := (Subalgebra.fg_iff_finiteType T).1 hT
  obtain ⟨f, rational_in_zmultiples_implies_zero, group_morphism_eq_of_hom_eq⟩ := base_change_add_monoid_hom S.E T (algebraMap S.E T).injective
  obtain ⟨ψ, hψ, -⟩ := group_morphism_eq_of_hom_eq S.E (RingHom.id S.E) rational_in_zmultiples_implies_zero
  exact ⟨{ ψ with commutes' := fun e => RingHom.congr_fun hψ e }⟩

private theorem scalar_multiple_relation_from_subgroup {Z : S.G.pointed_stalk_hom K} {H₀ : AddSubgroup (S.G.pointed_stalk_hom S.E)} (morphism_evaluation_at_points : S.frobenius_twisted_vector Z = H₀)
    (m : ℕ) : Z.structure_equivalence_under_substitution S.E (m • Z) := by
  have h1 : S.vanishing_condition_transcendence_setup (S.frobenius_twisted_vector Z) Z := (number_field_setup.specialization_equivalence.equivalence_iff S Z Z).2 fun _ _ _ h => h
  have h2 := prop_scaling_extension.smul_set_preserves_membership S h1 (m : ℤ)
  rw [natCast_zsmul] at h2
  refine (number_field_setup.specialization_equivalence.equivalence_iff S Z (m • Z)).1 fun q e hq h_homogeneous_in_set => h2 q e hq ?_
  rintro _ ⟨p, hp, rfl⟩
  apply h_homogeneous_in_set
  rw [morphism_evaluation_at_points] at hp ⊢
  exact H₀.zsmul_mem hp m

private theorem symmetric_scalar_multiple_relation {Z : S.G.pointed_stalk_hom K} (morphism_evaluation_at_points : S.is_denominator Z) {m : ℕ} (hm : m ≠ 0)
    (h : Z.structure_equivalence_under_substitution S.E (m • Z)) : (m • Z).structure_equivalence_under_substitution S.E Z := by
  haveI : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap S.E K).injective
  obtain ⟨o, x, ho, hx⟩ := pointed_stalk_hom.projective_point_has_nonvanishing_representative S.homogeneous (m • Z)
  obtain ⟨b, y, -, hy⟩ := pointed_stalk_hom.projective_point_has_nonvanishing_representative S.homogeneous Z
  have hyo : y o ≠ 0 := h.ne_zero_of_equiv hy hx (by rw [ho.2.1]; exact one_ne_zero)
  have hξ : Z.compatibility_condition_extension_data_boundedness ((y o)⁻¹ • y) := hy.smul (inv_ne_zero hyo)
  have h_inr_eq_one : ((y o)⁻¹ • y) o = 1 := by simp [hyo]
  have h_complex_lift : S.ω.base_point_condition o ((y o)⁻¹ • y) := ⟨ho.1, h_inr_eq_one, fun i => hξ.system_aeval_vanishing S.homogeneous i⟩
  have htop := number_field_setup.specialization_equivalence.is_denominator.adjoin_theta_is_top S morphism_evaluation_at_points hξ
  set K' := IntermediateField.adjoin S.E (Set.range x)
  haveI : CharZero K' := charZero_of_injective_algebraMap (algebraMap S.E K').injective
  have hD : ∀ (D : Derivation K' K K) t, D t = 0 := by
    intro D t
    set D₁ : Derivation S.E K K := D.restrictScalars S.E
    have h_tuple_eq_2 : ∀ a, S.G.submodule_x S.homogeneous a (D₁.restrictScalars S.k) Z = 0 := by
      intro a
      have h1 : S.G.submodule_x S.homogeneous a (D₁.restrictScalars S.k) (m • Z) = 0 := by
        rw [gluing_data_structure_derivation_height_main.group_structure_data.p_map_decomposition S.G S.homogeneous a _ hx ho]
        refine Finset.sum_eq_zero fun l _ => ?_
        have hxl : D (x l) = 0 :=
          D.map_algebraMap (⟨x l, IntermediateField.subset_adjoin _ _ ⟨l, rfl⟩⟩ : K')
        simp [D₁, hxl]
      rw [map_nsmul, nsmul_eq_mul] at h1
      exact (mul_eq_zero.1 h1).resolve_left (Nat.cast_ne_zero.2 hm)
    have homogeneous_submodule_as_span := S.spanning K o _ h_complex_lift (D₁.restrictScalars S.k) fun a => by
      rw [← gluing_data_structure_derivation_height_main.group_structure_data.p_map_decomposition S.G S.homogeneous a _ hξ h_complex_lift]
      exact h_tuple_eq_2 a
    have ht : t ∈ IntermediateField.adjoin S.E (Set.range ((y o)⁻¹ • y)) := htop ▸ IntermediateField.mem_top
    exact derivation_extension_and_kernel_structure.derivation_vanishes_on_adjoin_algebraic_derivation_extension_and_kernel_structure D₁ (S := Set.range ((y o)⁻¹ • y))
      (by rintro _ ⟨l, rfl⟩; exact homogeneous_submodule_as_span l)
      (isAlgebraic_algebraMap (⟨t, ht⟩ : IntermediateField.adjoin S.E (Set.range ((y o)⁻¹ • y))))
  haveI : Algebra.IsAlgebraic K' K :=
    ⟨fun t => derivation_extension_and_kernel_structure.algebraic_iff_all_derivations_vanish (E := K') fun D => hD D t⟩
  have pred_trace : Algebra.trdeg S.E K = Algebra.trdeg S.E K' := by
    rw [← trdeg_add_eq (R := S.E) (S := K') (A := K), trdeg_eq_zero (R := K') (A := K), add_zero]
  refine h.eq_of_specialization_with_trdeg_bound hξ hx h_inr_eq_one ho.2.1 (le_of_eq ?_)
  rw [htop, IntermediateField.topEquiv.trdeg_eq, pred_trace]

private theorem zmodq_module_extension {Z : S.G.pointed_stalk_hom K} {m : ℕ} (h : (m • Z).structure_equivalence_under_substitution S.E Z) :
    ∃ (G : MvPolynomial (Fin (S.r + 1)) S.E) (e : ℕ), G.IsHomogeneous e ∧ aeval (m • Z).1.rep G ≠ 0 ∧
      ∀ p ∈ S.frobenius_twisted_vector (m • Z), aeval p.1.rep G ≠ 0 → ∃ a ∈ S.frobenius_twisted_vector Z, m • a = p := by
  classical
  haveI : IsAlgClosed S.E := IsAlgClosure.isAlgClosed S.k
  obtain ⟨o, y, ho, hy⟩ := pointed_stalk_hom.projective_point_has_nonvanishing_representative S.homogeneous Z
  have hwo : (m • Z).1.rep o ≠ 0 := h.ne_zero_of_equiv (pointed_stalk_hom.representative_satisfies_representative_relation _) hy (by rw [ho.2.1]; exact one_ne_zero)
  set y' : Fin (S.r + 1) → K := ((m • Z).1.rep o)⁻¹ • (m • Z).1.rep
  have hy' : (m • Z).compatibility_condition_extension_data_boundedness y' := (pointed_stalk_hom.representative_satisfies_representative_relation _).smul (inv_ne_zero hwo)
  have h_qa_bound : y' o = 1 := by simp [y', hwo]
  set R := (aeval y' : MvPolynomial (Fin (S.r + 1)) S.E →ₐ[S.E] K).range
  set T := Algebra.adjoin S.E (Set.range y ∪ Set.range y')
  have hRT : R ≤ T := by
    have hR : R = Algebra.adjoin S.E (Set.range y') := (Algebra.adjoin_range_eq_range_aeval S.E y').symm
    rw [hR]
    exact Algebra.adjoin_mono Set.subset_union_right
  letI : Algebra R T := (Subalgebra.inclusion hRT).toRingHom.toAlgebra
  haveI : IsScalarTower S.E R T := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : Algebra.FiniteType S.E T := (Subalgebra.fg_iff_finiteType T).1
    (finite_set_adjoin_is_finitely_generated S ((Set.finite_range y).union (Set.finite_range y')))
  haveI : Algebra.FiniteType R T := Algebra.FiniteType.of_restrictScalars_finiteType S.E R T
  obtain ⟨f, rational_in_zmultiples_implies_zero, group_morphism_eq_of_hom_eq⟩ := base_change_add_monoid_hom R T (Subalgebra.inclusion_injective hRT)
  obtain ⟨F, hF⟩ := (AlgHom.mem_range _).1 f.2
  obtain ⟨h_finite_cover, h_f_prop, homogeneous_form_eval_diophantine_approximation_main_2⟩ := exists_homogeneous_component_matching_at_coordinate F o F.totalDegree le_rfl
  have hG := (isHomogeneous_X S.E o).mul h_f_prop
  refine ⟨X o * h_finite_cover, 1 + F.totalDegree, hG, ?_, ?_⟩
  · have hf : (f : K) ≠ 0 := fun h0 => rational_in_zmultiples_implies_zero (Subtype.ext h0)
    rw [Ne, homogeneous_aeval_vanishing_equivalence S (pointed_stalk_hom.representative_satisfies_representative_relation _) hy' hG, map_mul, aeval_X, h_qa_bound, one_mul, homogeneous_form_eval_diophantine_approximation_main_2 K y' h_qa_bound, hF]
    exact hf
  intro p hp point_map_eval
  have hpo : p.1.rep o ≠ 0 := fun h0 => point_map_eval (by simp [h0])
  set x := (p.1.rep o)⁻¹ • p.1.rep
  have hx : p.compatibility_condition_extension_data_boundedness x := (pointed_stalk_hom.representative_satisfies_representative_relation p).smul (inv_ne_zero hpo)
  have hxo : x o = 1 := by simp [x, hpo]
  obtain ⟨φ, hφ⟩ := tensor_product_transcendence_degree.algebraic_dependence_implies_homomorphism (E := S.E) y' x
    ((pointed_stalk_hom.base_change_iff_aeval_vanishing hy' hx h_qa_bound hxo).1 hp)
  have gal_embeddings_transitivity : φ.comp (aeval y').rangeRestrict = aeval x := MvPolynomial.algHom_ext fun l => by
    rw [AlgHom.comp_apply, aeval_X, ← hφ l]
    congr 1
    exact Subtype.ext (aeval_X y' l)
  have h_phi_exists : φ f ≠ 0 := by
    have hfq : f = (aeval y').rangeRestrict F := Subtype.ext hF.symm
    rw [hfq, ← AlgHom.comp_apply, gal_embeddings_transitivity, ← homogeneous_form_eval_diophantine_approximation_main_2 S.E x hxo]
    intro h0
    apply point_map_eval
    rw [homogeneous_aeval_vanishing_equivalence S (pointed_stalk_hom.representative_satisfies_representative_relation p) hx hG, map_mul, h0, mul_zero]
  obtain ⟨ψ, hψ, -⟩ := group_morphism_eq_of_hom_eq S.E φ.toRingHom h_phi_exists
  have h_psi1_alg_map : ∀ r : R, ψ (algebraMap R T r) = φ r := fun r => RingHom.congr_fun hψ r
  have hcomm : ∀ e : S.E, ψ (algebraMap S.E T e) = e := fun e => by
    have := h_psi1_alg_map (algebraMap S.E R e)
    rw [← IsScalarTower.algebraMap_apply, AlgHom.commutes] at this
    exact this
  let χ : T →ₐ[S.E] S.E := { ψ with commutes' := hcomm }
  let imag_part : Fin (S.r + 1) → T := fun l => ⟨y l, Algebra.subset_adjoin (Or.inl ⟨l, rfl⟩)⟩
  let poly_coeffs : Fin (S.r + 1) → R := fun l => ⟨y' l, X l, aeval_X y' l⟩
  obtain ⟨J, left_kernel_of_one_minus_eps, -⟩ := number_field_setup.specialization_equivalence.nonvanishing_extension_lemma S T.val Subtype.val_injective χ
  obtain ⟨v', hv'⟩ := specialization_transfer_via_injective_alg_hom S T.val Subtype.val_injective χ (x := imag_part) ho
  have divisibility_prop : (Z, v') ∈ J := (left_kernel_of_one_minus_eps Z v').2 ⟨imag_part, hy, hv'⟩
  have cardinality_bound_2 : (m • Z, m • v') ∈ J := J.nsmul_mem divisibility_prop m
  have alg_hom_result := pair_membership_transfer_via_injective_algebra_map S T.val Subtype.val_injective χ left_kernel_of_one_minus_eps cardinality_bound_2 (x := fun l => algebraMap R T (poly_coeffs l))
    (o := o) (Subtype.ext h_qa_bound) hy'
  have hypothesis_name : (fun l => χ (algebraMap R T (poly_coeffs l))) = x := funext fun l => (h_psi1_alg_map _).trans (hφ l)
  rw [hypothesis_name] at alg_hom_result
  exact ⟨v', pointed_stalk_hom.eq_of_alg_hom_image T.val Subtype.val_injective χ imag_part hy hv', pointed_stalk_hom.compatibility_condition_extension_data_boundedness.ext alg_hom_result hx⟩

private theorem simultaneous_nonvanishing_in_subgroup {W : S.G.pointed_stalk_hom K} {H₀ : AddSubgroup (S.G.pointed_stalk_hom S.E)} (hW : S.frobenius_twisted_vector W = H₀)
    {G : MvPolynomial (Fin (S.r + 1)) S.E} {e : ℕ} (hG : G.IsHomogeneous e) (h_dim_bound_4 : aeval W.1.rep G ≠ 0)
    {v : S.G.pointed_stalk_hom S.E} (boolean_component_weight : v ∈ H₀) : ∃ u ∈ H₀, aeval u.1.rep G ≠ 0 ∧ aeval (u + v).1.rep G ≠ 0 := by
  classical
  have is_unit_preserved_under_ring_map : ∀ t : S.G.pointed_stalk_hom S.E, S.const S.E t = t := fun t => S.G.map_scalar_tower_self_is_id S.homogeneous t
  have hsub : S.frobenius_twisted_vector W ⊆ S.frobenius_twisted_vector (W + S.const K v) := by
    intro p hp
    have h_selector_def : p - v ∈ S.frobenius_twisted_vector W := by
      rw [hW] at hp ⊢
      exact H₀.sub_mem hp boolean_component_weight
    have := number_field_setup.specialization_equivalence.congruence_add_const S h_selector_def v
    rwa [is_unit_preserved_under_ring_map, sub_add_cancel] at this
  have h_structure_equiv_4 : (W + S.const K v).structure_equivalence_under_substitution S.E W :=
    (number_field_setup.specialization_equivalence.equivalence_iff S _ W).1 fun q e hq h0 =>
      (number_field_setup.specialization_equivalence.equivalence_iff S W W).2 (fun _ _ _ h => h) q e hq fun p hp => h0 p (hsub hp)
  have h_nonzero_2 : aeval (W + S.const K v).1.rep G ≠ 0 := fun h0 => h_dim_bound_4 (h_structure_equiv_4 G e hG h0)
  obtain ⟨o, w, ho, hw⟩ := pointed_stalk_hom.projective_point_has_nonvanishing_representative S.homogeneous W
  obtain ⟨o', w', ho', hw'⟩ := pointed_stalk_hom.projective_point_has_nonvanishing_representative S.homogeneous (W + S.const K v)
  have hg : aeval w G ≠ 0 := by rwa [Ne, ← homogeneous_aeval_vanishing_equivalence S (pointed_stalk_hom.representative_satisfies_representative_relation W) hw hG]
  have hg' : aeval w' G ≠ 0 := by rwa [Ne, ← homogeneous_aeval_vanishing_equivalence S (pointed_stalk_hom.representative_satisfies_representative_relation _) hw' hG]
  set T := Algebra.adjoin S.E (Set.range w ∪ Set.range w' ∪ {(aeval w G * aeval w' G)⁻¹})
  obtain ⟨χ⟩ := fg_subalgebra_admits_retraction S T (finite_set_adjoin_is_finitely_generated S
    (((Set.finite_range w).union (Set.finite_range w')).union (Set.finite_singleton _)))
  let formal_deriv_coeff : Fin (S.r + 1) → T := fun l => ⟨w l, Algebra.subset_adjoin (Or.inl (Or.inl ⟨l, rfl⟩))⟩
  let lifted_map : Fin (S.r + 1) → T := fun l => ⟨w' l, Algebra.subset_adjoin (Or.inl (Or.inr ⟨l, rfl⟩))⟩
  let t_injective : T := ⟨_, Algebra.subset_adjoin (Or.inr rfl)⟩
  have e1 : ((aeval formal_deriv_coeff G : T) : K) = aeval w G := (tensor_product_transcendence_degree.aeval_alg_hom_commute T.val formal_deriv_coeff G).symm
  have e2 : ((aeval lifted_map G : T) : K) = aeval w' G := (tensor_product_transcendence_degree.aeval_alg_hom_commute T.val lifted_map G).symm
  have hunit : aeval formal_deriv_coeff G * aeval lifted_map G * t_injective = 1 := Subtype.ext (by
    rw [Subalgebra.coe_mul, Subalgebra.coe_mul, e1, e2, Subalgebra.coe_one]
    exact mul_inv_cancel₀ (mul_ne_zero hg hg'))
  have hχ := congrArg χ hunit
  rw [map_mul, map_mul, map_one] at hχ
  have hc1 : χ (aeval formal_deriv_coeff G) ≠ 0 := fun h0 => by
    rw [h0, zero_mul, zero_mul] at hχ
    exact zero_ne_one hχ
  have norm_inv_two_complex_le_one : χ (aeval lifted_map G) ≠ 0 := fun h0 => by
    rw [h0, mul_zero, zero_mul] at hχ
    exact zero_ne_one hχ
  obtain ⟨J, left_kernel_of_one_minus_eps, hc⟩ := number_field_setup.specialization_equivalence.nonvanishing_extension_lemma S T.val Subtype.val_injective χ
  obtain ⟨u, hu⟩ := specialization_transfer_via_injective_alg_hom S T.val Subtype.val_injective χ (x := formal_deriv_coeff) ho
  have h_unique : (W, u) ∈ J := (left_kernel_of_one_minus_eps W u).2 ⟨formal_deriv_coeff, hw, hu⟩
  have h_pair_in_j : (W + S.const K v, u + v) ∈ J := by
    have := J.add_mem h_unique (hc v)
    rwa [Prod.mk_add_mk, is_unit_preserved_under_ring_map] at this
  have huv := pair_membership_transfer_via_injective_algebra_map S T.val Subtype.val_injective χ left_kernel_of_one_minus_eps h_pair_in_j (x := lifted_map) (o := o') (Subtype.ext ho'.2.1) hw'
  refine ⟨u, ?_, ?_, ?_⟩
  · have hu' : u ∈ S.frobenius_twisted_vector W := pointed_stalk_hom.eq_of_alg_hom_image T.val Subtype.val_injective χ formal_deriv_coeff hw hu
    rwa [hW] at hu'
  · rw [Ne, homogeneous_aeval_vanishing_equivalence S (pointed_stalk_hom.representative_satisfies_representative_relation u) hu hG, tensor_product_transcendence_degree.aeval_alg_hom_commute]
    exact hc1
  · rw [Ne, homogeneous_aeval_vanishing_equivalence S (pointed_stalk_hom.representative_satisfies_representative_relation _) huv hG, tensor_product_transcendence_degree.aeval_alg_hom_commute]
    exact norm_inv_two_complex_le_one

end

theorem trdeg_bound_from_subgroup_data (H : AddSubgroup (S.G.pointed_stalk_hom S.E))
    (hH : ∀ p : S.G.pointed_stalk_hom S.E, S.vanishing_condition_transcendence_setup (H : Set (S.G.pointed_stalk_hom S.E)) p → p ∈ H) {d : ℕ}
    (hd : bounded_transcendence_degree_homogeneous_vanishing_and_relations S (H : Set (S.G.pointed_stalk_hom S.E)) d) {K : Type} [Field K] [Algebra S.k K] [Algebra S.E K]
    [IsScalarTower S.k S.E K] {Z : S.G.pointed_stalk_hom K}
    (morphism_evaluation_at_points : S.vanishing_condition_transcendence_setup (H : Set (S.G.pointed_stalk_hom S.E)) Z) {b : Fin (S.r + 1)} {y : Fin (S.r + 1) → K}
    (hy : Z.compatibility_condition_extension_data_boundedness y) (hb : S.ω.base_point_condition b y) (h_d_exists : (d : Cardinal) ≤ Algebra.trdeg S.E (IntermediateField.adjoin S.E (Set.range y)))
    (H₀ : AddSubgroup (S.G.pointed_stalk_hom S.E)) (h_mem_ideal : S.frobenius_twisted_vector Z = H₀) : divisible_subgroup H₀ := by
  intro m hm v boolean_component_weight
  obtain ⟨K₀, Z₀, hgen, is_unit_preserved_under_ring_map⟩ := number_field_setup.specialization_equivalence.exists_base_change_polynomial S Z
  have hloc : S.frobenius_twisted_vector Z₀ = H₀ := by rw [← h_mem_ideal, ← is_unit_preserved_under_ring_map, number_field_setup.specialization_equivalence.degree_invariant_under_map]
  have h1 := scalar_multiple_relation_from_subgroup S hloc m
  have h2 := symmetric_scalar_multiple_relation S hgen hm h1
  have h_frobenius_eq : S.frobenius_twisted_vector (m • Z₀) = H₀ := by
    rw [← hloc]
    ext p
    exact ⟨fun hp => h1.trans hp, fun hp => h2.trans hp⟩
  obtain ⟨G, e, hG, h_dim_bound_4, group_morphism_eq_of_hom_eq⟩ := zmodq_module_extension S h2
  obtain ⟨u, hu, h_unipotent_radical_subgroup, h_nonvanishing_5⟩ := simultaneous_nonvanishing_in_subgroup S h_frobenius_eq hG h_dim_bound_4 boolean_component_weight
  obtain ⟨a, ha, hau⟩ := group_morphism_eq_of_hom_eq u (h_frobenius_eq ▸ hu) h_unipotent_radical_subgroup
  obtain ⟨c, hc, hcu⟩ := group_morphism_eq_of_hom_eq (u + v) (h_frobenius_eq ▸ H₀.add_mem hu boolean_component_weight) h_nonvanishing_5
  rw [hloc] at ha hc
  exact ⟨c - a, H₀.sub_mem hc ha, by rw [nsmul_sub, hcu, hau, add_sub_cancel_left]⟩

end valuation_height_bounds_4.derivation_height_main.divisibility_closure_condition
