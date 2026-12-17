module
public import Proofs.transcendence_setup
public import Proofs.specialization_transcendence
public import Proofs.transcendence_degree_derivations
public import Proofs.transcendence_degree_derivation

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main.number_field_setup
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding

variable (S : number_field_setup)

private theorem subfield_alg_closed {Ω C ι : Type} [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Field C] [Algebra C Ω]
    (w : ι → Ω) (h : ∀ x, x ∈ (algebraMap C Ω).range ↔ IsAlgebraic (gen w) x) : IsAlgClosed C := by
  let A := algebraicClosure (gen w) Ω
  haveI : IsAlgClosed A := IsAlgClosure.isAlgClosed (gen w)
  have hmem : ∀ c : C, algebraMap C Ω c ∈ A := fun c => mem_algebraicClosure_iff.2 ((h _).1 ⟨c, rfl⟩)
  let e : C →+* A := (algebraMap C Ω).codRestrict A hmem
  have hbij : Function.Bijective e := by
    refine ⟨fun a b hab => (algebraMap C Ω).injective (congrArg Subtype.val hab), fun z => ?_⟩
    obtain ⟨c, hc⟩ := (h z).2 (mem_algebraicClosure_iff.1 z.2)
    exact ⟨c, Subtype.ext hc⟩
  exact IsAlgClosed.of_ringEquiv A C (RingEquiv.ofBijective e hbij).symm

private theorem linear_dependence_criterion_transcendence_setup {E : Type} [Field E] {p g : ℕ} (lam : Fin p → Fin g → E) (h_poly_witness : Fin g → E)
    (h : ∀ v : Fin g → E, (∀ i, ∑ b, lam i b * v b = 0) → ∑ b, h_poly_witness b * v b = 0) :
    ∃ c : Fin p → E, ∀ b, h_poly_witness b = ∑ i, c i * lam i b := by
  let L : Fin p → (Fin g → E) →ₗ[E] E := fun i => ∑ b, lam i b • LinearMap.proj b
  let K : (Fin g → E) →ₗ[E] E := ∑ b, h_poly_witness b • LinearMap.proj b
  have hL : ∀ i v, L i v = ∑ b, lam i b * v b := fun i v => by simp [L]
  have hK : ∀ v, K v = ∑ b, h_poly_witness b * v b := fun v => by simp [K]
  have hLK : ⨅ i, LinearMap.ker (L i) ≤ LinearMap.ker K := fun v boolean_component_weight => by
    simp only [Submodule.mem_iInf, LinearMap.mem_ker, hL] at boolean_component_weight
    rw [LinearMap.mem_ker, hK]
    exact h v boolean_component_weight
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun E).1 (mem_span_of_iInf_ker_le_ker hLK)
  refine ⟨c, fun b => ?_⟩
  have := LinearMap.congr_fun hc (Pi.single b 1)
  rw [hK, LinearMap.sum_apply] at this
  simp only [LinearMap.smul_apply, hL, smul_eq_mul] at this
  simpa [Pi.single_apply] using this.symm

variable {K L : Type} [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K]
  [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]

private theorem derivation_sub_linearity (D : Derivation S.E K K) (A B : S.G.pointed_stalk_hom K) :
    S.derivation_component D (A - B) = S.derivation_component D A - S.derivation_component D B := by
  funext a
  simp [number_field_setup.derivation_component, map_sub]

private theorem derivation_relation_transfer {p : ℕ} {P : S.G.pointed_stalk_hom K} {δ : S.G.pointed_stalk_hom L} (lam : Fin p → Fin S.ω.g → S.E)
    (hc : ∀ v : Fin S.ω.g → S.E, (∀ i, ∑ b, lam i b * v b = 0) ↔ ∃ D, S.derivation_component D P = fun b => algebraMap S.E K (v b))
    (h : ∀ (D : Derivation S.E L L) i, ∑ b, lam i b • S.derivation_component D δ b = 0) : S.structure_equivalence_section_bundle_quotient P δ := by
  intro h_poly_witness h_norm_pos_2 D
  obtain ⟨c, hcb⟩ := linear_dependence_criterion_transcendence_setup lam h_poly_witness fun v boolean_component_weight => h_norm_pos_2 v ((hc v).1 boolean_component_weight)
  calc ∑ b, h_poly_witness b • S.derivation_component D δ b = ∑ b, ∑ i, c i • (lam i b • S.derivation_component D δ b) := by
        simp [hcb, Finset.sum_smul, mul_smul]
    _ = ∑ i, c i • ∑ b, lam i b • S.derivation_component D δ b := by
        rw [Finset.sum_comm]
        simp [Finset.smul_sum]
    _ = 0 := by simp [h D]

private theorem relation_invariance_under_map {K₀ : Type} [Field K₀] [Algebra S.k K₀] [Algebra S.E K₀] [IsScalarTower S.k S.E K₀]
    (f : K₀ →ₐ[S.E] K) (P₀ : S.G.pointed_stalk_hom K₀) (δ : S.G.pointed_stalk_hom L) :
    S.structure_equivalence_section_bundle_quotient (S.G.map S.homogeneous (f.restrictScalars S.k) P₀) δ ↔ S.structure_equivalence_section_bundle_quotient P₀ δ := by
  simp only [number_field_setup.structure_equivalence_section_bundle_quotient, S.derivation_existence_equiv]

private theorem map_invariance_under_homomorphism {K₀ : Type} [Field K₀] [Algebra S.k K₀] [Algebra S.E K₀] [IsScalarTower S.k S.E K₀]
    (f : K₀ →ₐ[S.E] K) (P₀ : S.G.pointed_stalk_hom K₀) :
    S.stabilizer_subgroup_transcendence_setup (S.G.map S.homogeneous (f.restrictScalars S.k) P₀) = S.stabilizer_subgroup_transcendence_setup P₀ := by
  rw [number_field_setup.stabilizer_subgroup_transcendence_setup, number_field_setup.stabilizer_subgroup_transcendence_setup, S.degree_invariant_under_map]

private theorem relation_base_change_transcendence_setup {C : Type} [Field C] [Algebra S.E C] [Algebra C K] [Algebra C L]
    [IsScalarTower S.E C K] [IsScalarTower S.E C L] {P : S.G.pointed_stalk_hom K} {p : S.G.pointed_stalk_hom L} (h : P.structure_equivalence_under_substitution C p) :
    P.structure_equivalence_under_substitution S.E p := by
  intro q e hq h0
  have := h (map (algebraMap S.E C) q) e (hq.map _) (by rw [aeval_map_algebraMap]; exact h0)
  rwa [aeval_map_algebraMap] at this

private theorem zero_in_span_criterion {P : S.G.pointed_stalk_hom K} (h : P.structure_equivalence_under_substitution S.E (0 : S.G.pointed_stalk_hom L)) :
    (0 : S.G.pointed_stalk_hom S.E) ∈ S.frobenius_twisted_vector P := by
  have h0 : (0 : S.G.pointed_stalk_hom S.E) ∈ S.frobenius_twisted_vector (0 : S.G.pointed_stalk_hom L) := by
    have := S.degree_invariant_under_map (Algebra.ofId S.E L) (0 : S.G.pointed_stalk_hom S.E)
    rw [map_zero] at this
    rw [this]
    exact fun _ _ _ h => h
  exact gluing_data_structure_derivation_height_main.pointed_stalk_hom.structure_equivalence_under_substitution.trans h h0

private theorem derivation_relation_transfer_map {K₂ : Type} [Field K₂] [Algebra S.k K₂] [Algebra S.E K₂] [IsScalarTower S.k S.E K₂]
    (f : K →ₐ[S.E] K₂) (P : S.G.pointed_stalk_hom K) (c : Fin S.ω.g → S.E) {n : ℕ} (a y : Fin n → K)
    (h : ∀ D : Derivation S.E K K, ∑ b, c b • S.derivation_component D P b = ∑ j, a j * D (y j)) (D' : Derivation S.E K₂ K₂) :
    ∑ b, c b • S.derivation_component D' (S.G.map S.homogeneous (f.restrictScalars S.k) P) b = ∑ j, f (a j) * D' (f (y j)) := by
  obtain ⟨o, x, ho, hx⟩ := gluing_data_structure_derivation_height_main.pointed_stalk_hom.projective_point_has_nonvanishing_representative S.homogeneous P
  have hfo : S.ω.base_point_condition o fun l => (f.restrictScalars S.k) (x l) :=
    ⟨ho.1, show f (x o) = 1 by rw [ho.2.1, map_one], fun j => by
      rw [tensor_product_transcendence_degree.aeval_alg_hom_commute, ho.2.2 j, map_zero]⟩
  have boolean_component_weight : ∀ (D : Derivation S.E K K) b, S.derivation_component D P b = ∑ l, aeval x (S.ω.c b o l) * D (x l) := by
    intro D b
    rw [number_field_setup.derivation_component, S.G.p_map_decomposition S.homogeneous b _ hx ho]
    simp [gluing_data_structure_derivation_height_main.gen_element_of_index_schanuel_main_existence]
  have hv' : ∀ b, S.derivation_component D' (S.G.map S.homogeneous (f.restrictScalars S.k) P) b =
      ∑ l, f (aeval x (S.ω.c b o l)) * D' (f (x l)) := by
    intro b
    rw [number_field_setup.derivation_component, S.G.p_map_decomposition S.homogeneous b _ (S.G.base_change_map_ideal_hom_spec S.homogeneous _ hx) hfo]
    simp only [gluing_data_structure_derivation_height_main.gen_element_of_index_schanuel_main_existence, Derivation.restrictScalars_apply, AlgHom.restrictScalars_apply]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [show (aeval fun l => f (x l)) (S.ω.c b o l) = f (aeval x (S.ω.c b o l)) from
      tensor_product_transcendence_degree.aeval_alg_hom_commute (f.restrictScalars S.k) x _]
  let d := KaehlerDifferential.D S.E K
  let w : KaehlerDifferential S.E K :=
    ∑ b, algebraMap S.E K (c b) • ∑ l, aeval x (S.ω.c b o l) • d (x l) - ∑ j, a j • d (y j)
  have hw : w = 0 := by
    refine (Module.forall_dual_apply_eq_zero_iff K w).1 fun φ => ?_
    have hφ : ∀ z, (φ.compDer d) z = φ (d z) := fun z => rfl
    have := h (φ.compDer d)
    simp only [boolean_component_weight, hφ, Algebra.smul_def] at this
    simp only [w, map_sub, map_sum, map_smul, smul_eq_mul]
    linear_combination this
  letI : Algebra K K₂ := f.toRingHom.toAlgebra
  haveI : IsScalarTower S.E K K₂ := .of_algebraMap_eq fun z => (f.commutes z).symm
  let D'' : Derivation S.E K K₂ := D'.compAlgebraMap K
  have size_l_bound : ∀ z, D'' z = D' (f z) := fun z => rfl
  have h0 := congrArg D''.liftKaehlerDifferential hw
  simp only [w, d, map_sub, map_sum, map_smul, Derivation.liftKaehlerDifferential_comp_D, map_zero,
    Algebra.smul_def, size_l_bound, RingHom.algebraMap_toAlgebra, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe, AlgHom.commutes] at h0
  simp only [hv', Algebra.smul_def]
  linear_combination h0

theorem transcendence_data_transcendence_setup.subgroup_bound_from_relation (hsub : conjugate_difference_condition) (implies_hecke_eigenvec_and_sl2_triple_3 : polynomial_map_valuation) {g : ℕ} {θ : S.k} {Ω C : Type} [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra S.k Ω]
    [Algebra S.E Ω] [IsScalarTower S.k S.E Ω] [Field C] [Algebra S.k C] [Algebra S.E C] [IsScalarTower S.k S.E C]
    [Algebra C Ω] [IsScalarTower S.E C Ω] [IsScalarTower S.k C Ω] {P : S.G.pointed_stalk_hom Ω} {o : Fin (S.r + 1)}
    {ξ : Fin (S.r + 1) → Ω}
    (Γ : S.transcendence_data_transcendence_setup g θ P o ξ C) (t : Fin Γ.p → Fin Γ.a → C)
    (ht : ∀ (D : Derivation S.E Ω Ω) i,
      ∑ b, Γ.lam i b • S.derivation_component D P b = ∑ j, algebraMap C Ω (t i j) * D (algebraMap C Ω (Γ.u j)))
    {Q : S.G.pointed_stalk_hom C} {η : Fin (S.r + 1) → C} (hη : S.ω.base_point_condition o η) (hQ : Q.compatibility_condition_extension_data_boundedness η)
    (hspec : def_specialization C ξ η) :
    ∃ H : AddSubgroup (S.G.pointed_stalk_hom S.E),
      S.frobenius_twisted_vector (P - S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k C Ω) Q) = H ∧ H ≤ S.stabilizer_subgroup_transcendence_setup P := by
  classical
  set eval_linear_map := S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k C Ω) Q
  set δ := P - eval_linear_map with hδ
  haveI : IsAlgClosed C := subfield_alg_closed _ Γ.closure
  obtain ⟨K₀, P₀, hgen, hP₀⟩ := S.exists_base_change_polynomial P
  have hstab : S.stabilizer_subgroup_transcendence_setup P = S.stabilizer_subgroup_transcendence_setup P₀ := by rw [← hP₀]; exact S.map_invariance_under_homomorphism _ _
  have h_edge : ∀ {L : Type} [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]
      (δ' : S.G.pointed_stalk_hom L), S.structure_equivalence_section_bundle_quotient P δ' ↔ S.structure_equivalence_section_bundle_quotient P₀ δ' := fun δ' => by
    rw [← hP₀]; exact S.relation_invariance_under_map _ _ _
  have hPQ : P.structure_equivalence_under_substitution C eval_linear_map := by
    refine (gluing_data_structure_derivation_height_main.pointed_stalk_hom.base_change_iff_aeval_vanishing Γ.map_4 (S.G.base_change_map_ideal_hom_spec S.homogeneous _ hQ) Γ.rename_to_expanded_vars_extension_existence_and_growth_bounds.2.1
      (show algebraMap C Ω (η o) = 1 by rw [hη.2.1, map_one])).2 fun q hq => ?_
    change aeval (algebraMap C Ω ∘ η) q = 0
    rw [MvPolynomial.aeval_algebraMap_apply, hspec q hq, map_zero]
  have h_closed_ball_prop : P.structure_equivalence_under_substitution C P := fun _ _ _ h => h
  obtain ⟨K₂, _, _, _, _, i, i', hi⟩ := tensor_product_transcendence_degree.embed_two_extensions_into_common_field S.E C Ω Ω
  letI : Algebra S.k K₂ := ((algebraMap S.E K₂).comp (algebraMap S.k S.E)).toAlgebra
  haveI : IsScalarTower S.k S.E K₂ := .of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower S.k C K₂ := .of_algebraMap_eq fun x => by
    rw [IsScalarTower.algebraMap_apply S.k S.E C x, ← IsScalarTower.algebraMap_apply S.E C K₂]
    rfl
  set δ' := S.G.map S.homogeneous (i.restrictScalars S.k) P - S.G.map S.homogeneous (i'.restrictScalars S.k) P
    with h_delta_prime_bound
  have h_section_bundle_quotient : S.structure_equivalence_section_bundle_quotient P δ' := by
    refine S.derivation_relation_transfer Γ.lam (fun v => Γ.constant v) fun D j => ?_
    have e1 := S.derivation_relation_transfer_map (i.restrictScalars S.E) P (Γ.lam j) (fun m => algebraMap C Ω (t j m))
      (fun m => algebraMap C Ω (Γ.u m)) (fun D => ht D j) D
    have e2 := S.derivation_relation_transfer_map (i'.restrictScalars S.E) P (Γ.lam j) (fun m => algebraMap C Ω (t j m))
      (fun m => algebraMap C Ω (Γ.u m)) (fun D => ht D j) D
    simp only [AlgHom.restrictScalars_apply, AlgHom.commutes] at e1 e2
    rw [h_delta_prime_bound, derivation_sub_linearity]
    simp only [Pi.sub_apply, smul_sub, Finset.sum_sub_distrib]
    erw [e1, e2]
    exact sub_self _
  have delta_nonneg : (0 : S.G.pointed_stalk_hom S.E) ∈ S.frobenius_twisted_vector δ' := by
    have := S.G.difference_of_maps_in_ideal S.homogeneous i i' hi h_closed_ball_prop h_closed_ball_prop
    rw [sub_self] at this
    exact S.zero_in_span_criterion (S.relation_base_change_transcendence_setup this)
  have structure_equiv_subst : δ'.structure_equivalence_under_substitution S.E δ := S.relation_base_change_transcendence_setup (S.G.difference_of_maps_in_ideal S.homogeneous i i' hi h_closed_ball_prop hPQ)
  have hfl_result : S.frobenius_twisted_vector δ' ⊆ S.stabilizer_subgroup_transcendence_setup P := fun c hc => by
    have := hsub S K₀ K₂ P₀ δ' hgen ((h_edge δ').1 h_section_bundle_quotient) c hc 0 delta_nonneg
    rwa [sub_zero, ← hstab] at this
  have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat : S.vanishing_condition_transcendence_setup (S.stabilizer_subgroup_transcendence_setup P) δ := by
    have := (S.equivalence_iff δ' δ).2 structure_equiv_subst
    exact fun q e hq h0 => this q e hq fun p hp => h0 p (hfl_result hp)
  have h_equiv_2 : S.structure_equivalence_section_bundle_quotient P δ := (h_edge δ).2 (implies_hecke_eigenvec_and_sl2_triple_3 S K₀ Ω P₀ δ hgen (hstab ▸ nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat))
  have h_zero_mem : (0 : S.G.pointed_stalk_hom S.E) ∈ S.frobenius_twisted_vector δ := by
    have hinj : Function.Injective (Algebra.TensorProduct.productMap (AlgHom.id C Ω) (Algebra.ofId C Ω)) := by
      have : Algebra.TensorProduct.productMap (AlgHom.id C Ω) (Algebra.ofId C Ω) =
          (Algebra.TensorProduct.rid C C Ω).toAlgHom :=
        Algebra.TensorProduct.ext' fun a b => by simp [Algebra.smul_def, mul_comm]
      rw [this]
      exact (Algebra.TensorProduct.rid C C Ω).injective
    have h_transpose_mul_inv : Q.structure_equivalence_under_substitution C eval_linear_map := conjugate_difference_condition.map_respects_membership S.G S.homogeneous (fun _ _ _ h => h)
    have := S.G.difference_of_maps_in_ideal S.homogeneous (AlgHom.id C Ω) (Algebra.ofId C Ω) hinj hPQ h_transpose_mul_inv
    have e1 : S.G.map S.homogeneous ((AlgHom.id C Ω).restrictScalars S.k) P = P :=
      gluing_data_structure_derivation_height_main.pointed_stalk_hom.compatibility_condition_extension_data_boundedness.ext (S.G.base_change_map_ideal_hom_spec S.homogeneous _ (gluing_data_structure_derivation_height_main.pointed_stalk_hom.representative_satisfies_representative_relation P)) (gluing_data_structure_derivation_height_main.pointed_stalk_hom.representative_satisfies_representative_relation P)
    have e2 : S.G.map S.homogeneous ((Algebra.ofId C Ω).restrictScalars S.k) Q = eval_linear_map := rfl
    rw [e1, e2, sub_self] at this
    exact S.zero_in_span_criterion (S.relation_base_change_transcendence_setup this)
  have frobenius_subset_stab : S.frobenius_twisted_vector δ ⊆ S.stabilizer_subgroup_transcendence_setup P := fun c hc => by
    have := hsub S K₀ Ω P₀ δ hgen ((h_edge δ).1 h_equiv_2) c hc 0 h_zero_mem
    rwa [sub_zero, ← hstab] at this
  have h_struct_eq : S.structure_equivalence_section_bundle_quotient δ δ := by
    intro h_poly_witness h_norm_pos_2 D
    refine h_equiv_2 h_poly_witness (fun v boolean_component_weight => h_norm_pos_2 v ?_) D
    obtain ⟨D₀, h_eventually_2⟩ := boolean_component_weight
    have hu : ∀ j, D₀ (algebraMap C Ω (Γ.u j)) = 0 := (Γ.kernel D₀).2 fun i => by
      rw [h_eventually_2]
      have := ((Γ.constant v).2 ⟨D₀, h_eventually_2⟩) i
      simp only [Algebra.smul_def, ← map_mul, ← map_sum, this, map_zero]
    have hC : ∀ x : C, D₀ (algebraMap C Ω x) = 0 := fun x =>
      derivation_extension_and_kernel_structure.derivation_vanishes_on_adjoin_algebraic_derivation_extension_and_kernel_structure (D₀.restrictScalars ℚ)
        (by rintro _ ⟨j, rfl⟩; exact hu j) ((Γ.closure _).1 ⟨x, rfl⟩)
    have h_log_height_nonneg_2 : S.derivation_component D₀ eval_linear_map = 0 := by
      funext a
      have := S.G.monic_preserved_under_field_map S.homogeneous (IsScalarTower.toAlgHom S.k C Ω) a
        (((0 : Derivation S.E C C)).restrictScalars S.k) (D₀.restrictScalars S.k) (fun x => by simpa using hC x) Q
      simp only [number_field_setup.derivation_component, Pi.zero_apply]
      rw [this]
      have h_val_bound_13 := congrFun (polynomial_map_valuation.operator_vanishes_at_zero S Q) a
      simp only [number_field_setup.derivation_component, Pi.zero_apply] at h_val_bound_13
      rw [h_val_bound_13, map_zero]
    refine ⟨D₀, ?_⟩
    rw [hδ, derivation_sub_linearity, h_eventually_2, h_log_height_nonneg_2, sub_zero]
  obtain ⟨K₁, δ₀, base_change_poly, hδ₀⟩ := S.exists_base_change_polynomial δ
  have h_cthickening_subset : ∀ c ∈ S.frobenius_twisted_vector δ, c ∈ S.stabilizer_subgroup_transcendence_setup δ := fun c hc => by
    have hA : S.structure_equivalence_section_bundle_quotient δ₀ δ := (S.relation_invariance_under_map K₁.val δ₀ δ).1 (by rw [hδ₀]; exact h_struct_eq)
    have := hsub S K₁ Ω δ₀ δ base_change_poly hA c hc 0 h_zero_mem
    rwa [sub_zero, ← S.map_invariance_under_homomorphism K₁.val δ₀, hδ₀] at this
  have hmem : ∀ c, c ∈ S.stabilizer_subgroup_transcendence_setup δ → c ∈ S.frobenius_twisted_vector δ := fun c hc => by
    have := (S.mem_iff_shift δ c).1 hc 0 h_zero_mem
    rwa [zero_add] at this
  exact ⟨S.stabilizer_subgroup_transcendence_setup δ, Set.ext fun c => ⟨h_cthickening_subset c, hmem c⟩, fun c hc => frobenius_subset_stab (hmem c hc)⟩

end valuation_height_bounds_4.derivation_height_main.number_field_setup
