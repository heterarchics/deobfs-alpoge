module
public import Proofs.number_field_frobenius_setup
public import Proofs.derivation_extension_kernel

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main.number_field_setup.derivation_extension_lifting
open NumberField MvPolynomial
variable (S : number_field_setup) {K L : Type} [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K]
  [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]

private theorem algebra_map_preserves_order {L₁ L₂ : Type} [Field L₁] [Field L₂] [Algebra S.k L₁] [Algebra S.k L₂]
    (f : L₁ →ₐ[S.k] L₂) {o x} (ho : S.ω.base_point_condition o x) : S.ω.base_point_condition o fun l => f (x l) :=
  ⟨ho.1, show f (x o) = 1 by rw [ho.2.1, map_one], fun i => by rw [← MvPolynomial.comp_aeval_apply, ho.2.2 i, map_zero]⟩

private theorem extended_derivation_expand (D : Derivation S.E K K) {P : S.G.pointed_stalk_hom K} {o x} (hx : P.compatibility_condition_extension_data_boundedness x)
    (ho : S.ω.base_point_condition o x) (a : Fin S.ω.g) : S.derivation_component D P a = ∑ l, aeval x (S.ω.c a o l) * D (x l) := by
  rw [number_field_setup.derivation_component, gluing_data_structure_derivation_height_main.group_structure_data.p_map_decomposition S.G S.homogeneous a _ hx ho]
  rfl

private def derivation_linear_map (P : S.G.pointed_stalk_hom K) : Derivation S.E K K →ₗ[K] (Fin S.ω.g → K) where
  toFun D := S.derivation_component D P
  map_add' D D' := by
    funext a
    have h := P.base_change_point_properties S.homogeneous
    simp only [Pi.add_apply, extended_derivation_expand S _ h.2 h.1, Derivation.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c D := by
    funext a
    have h := P.base_change_point_properties S.homogeneous
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, extended_derivation_expand S _ h.2 h.1, Derivation.smul_apply,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by ring

private theorem derivation_apply_eq_coefficient (P : S.G.pointed_stalk_hom K) (D : Derivation S.E K K) :
    derivation_linear_map S P D = S.derivation_component D P := rfl

theorem derivation_const_is_zero_transcendence_setup (D : Derivation S.E K K) (c : S.G.pointed_stalk_hom S.E) : S.derivation_component D (S.const K c) = 0 := by
  obtain ⟨o, x, ho, hx⟩ := gluing_data_structure_derivation_height_main.pointed_stalk_hom.projective_point_has_nonvanishing_representative S.homogeneous c
  have hx' := gluing_data_structure_derivation_height_main.group_structure_data.base_change_map_ideal_hom_spec S.G S.homogeneous (IsScalarTower.toAlgHom S.k S.E K) hx
  funext a
  rw [show S.const K c = S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k S.E K) c from rfl,
    extended_derivation_expand S D (gluing_data_structure_derivation_height_main.group_structure_data.base_change_map_ideal_hom_spec S.G S.homogeneous _ hx) (algebra_map_preserves_order S _ ho)]
  simp

private theorem derivation_lifts_through_alg_hom (f : K →ₐ[S.E] L) (D : Derivation S.E K K) :
    ∃ D' : Derivation S.E L L, ∀ t, D' (f t) = f (D t) := by
  haveI : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  letI : Algebra K L := f.toRingHom.toAlgebra
  haveI : IsScalarTower S.E K L := IsScalarTower.of_algebraMap_eq' f.comp_algebraMap.symm
  obtain ⟨D', hD'⟩ := derivation_extension_and_kernel_structure.lift_derivation_to_base (C := K) (K := L) ((Algebra.linearMap K L).compDer D)
  exact ⟨D', fun t => hD' t⟩

private theorem derivation_coefficient_commutes_with_alg_hom (f : K →ₐ[S.E] L) (D : Derivation S.E K K) (D' : Derivation S.E L L)
    (h : ∀ t, D' (f t) = f (D t)) (P : S.G.pointed_stalk_hom K) (a : Fin S.ω.g) :
    S.derivation_component D' (S.G.map S.homogeneous (f.restrictScalars S.k) P) a = f (S.derivation_component D P a) :=
  gluing_data_structure_derivation_height_main.group_structure_data.monic_preserved_under_field_map S.G S.homogeneous (f.restrictScalars S.k) a (D.restrictScalars S.k)
    (D'.restrictScalars S.k) h P

theorem derivation_span_characterization (f : K →ₐ[S.E] L) {n : Type} [Finite n] (P : n → S.G.pointed_stalk_hom K) (v : n → Fin S.ω.g → L) :
    (∃ D : Derivation S.E L L, ∀ i, S.derivation_component D (S.G.map S.homogeneous (f.restrictScalars S.k) (P i)) = v i) ↔
      v ∈ Submodule.span L (Set.range fun (D : Derivation S.E K K) i a => f (S.derivation_component D (P i) a)) := by
  classical
  haveI : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  choose o x ho hx using fun i => gluing_data_structure_derivation_height_main.pointed_stalk_hom.projective_point_has_nonvanishing_representative S.homogeneous (P i)
  have deriv_leibniz_rule : ∀ (D' : Derivation S.E L L) i a,
      S.derivation_component D' (S.G.map S.homogeneous (f.restrictScalars S.k) (P i)) a =
        ∑ l, f (aeval (x i) (S.ω.c a (o i) l)) * D' (f (x i l)) := by
    intro D' i a
    rw [extended_derivation_expand S D' (gluing_data_structure_derivation_height_main.group_structure_data.base_change_map_ideal_hom_spec S.G S.homogeneous _ (hx i))
      (algebra_map_preserves_order S (f.restrictScalars S.k) (ho i))]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← MvPolynomial.comp_aeval_apply]
    rfl
  have h_tuple_eq_2 : ∀ (D : Derivation S.E K K) i a,
      f (S.derivation_component D (P i) a) = ∑ l, f (aeval (x i) (S.ω.c a (o i) l)) * f (D (x i l)) := by
    intro D i a
    rw [extended_derivation_expand S D (hx i) (ho i), map_sum]
    simp only [map_mul]
  constructor
  · rintro ⟨D', hD'⟩
    obtain rfl : v = fun i => S.derivation_component D' (S.G.map S.homogeneous (f.restrictScalars S.k) (P i)) :=
      funext fun i => (hD' i).symm
    haveI : FaithfulSMul S.E K := (faithfulSMul_iff_algebraMap_injective S.E K).2 (algebraMap S.E K).injective
    letI : Algebra K L := f.toRingHom.toAlgebra
    haveI : IsScalarTower S.E K L := IsScalarTower.of_algebraMap_eq' f.comp_algebraMap.symm
    set ξ : n × Fin (S.r + 1) → K := fun q => x q.1 q.2 with hξ
    obtain ⟨B, hB⟩ := (AlgebraicIndependent.matroid S.E K).exists_isBasis (Set.range ξ)
      (by rw [AlgebraicIndependent.matroid_e]; exact Set.subset_univ _)
    obtain ⟨hind, hBt, halg⟩ := AlgebraicIndependent.matroid_isBasis_iff.1 hB
    haveI : Fintype B := ((Set.finite_range ξ).subset hBt).fintype
    choose integrally_bounded h_param_power_bound using fun b : B => derivation_extension_and_kernel_structure.derivation_extends_on_alg_indep (C := K) (K := K) hind
      (fun b' : B => if b' = b then (1 : K) else 0)
    have v_le_bound_expr : ∀ i l, D' (f (x i l)) = ∑ b : B, D' (f b) * f (integrally_bounded b (x i l)) := by
      let Δ : Derivation S.E K L :=
        D'.compAlgebraMap K - ∑ b : B, D' (f b) • (Algebra.linearMap K L).compDer (integrally_bounded b)
      intro i l
      have h0 : Δ (x i l) = 0 := by
        refine derivation_extension_and_kernel_structure.derivation_vanishes_on_adjoin_algebraic_derivation_extension_and_kernel_structure Δ (S := B) (fun s hs => ?_)
          ((IntermediateField.isAlgebraic_adjoin_iff).2 (halg _ ⟨(i, l), rfl⟩))
        have hs' : ∀ b : B, integrally_bounded b s = if (⟨s, hs⟩ : B) = b then 1 else 0 := fun b => h_param_power_bound b ⟨s, hs⟩
        simp [Δ, Derivation.compAlgebraMap_apply, hs', RingHom.algebraMap_toAlgebra]
      simpa [Δ, Derivation.compAlgebraMap_apply, sub_eq_zero, RingHom.algebraMap_toAlgebra] using h0
    have hsum : (fun i => S.derivation_component D' (S.G.map S.homogeneous (f.restrictScalars S.k) (P i))) =
        ∑ b : B, D' (f b) • fun i a => f (S.derivation_component (integrally_bounded b) (P i) a) := by
      funext i a
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, deriv_leibniz_rule, h_tuple_eq_2, v_le_bound_expr, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun l _ => by ring
    rw [hsum]
    exact Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨integrally_bounded b, rfl⟩)
  · intro boolean_component_weight
    induction boolean_component_weight using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨D, rfl⟩ := hw
      obtain ⟨D', hD'⟩ := derivation_lifts_through_alg_hom S f D
      exact ⟨D', fun i => funext fun a => derivation_coefficient_commutes_with_alg_hom S f D D' hD' (P i) a⟩
    | zero =>
      refine ⟨0, fun i => funext fun a => ?_⟩
      simp [deriv_leibniz_rule]
    | add w w' _ _ hw hw' =>
      obtain ⟨D₁, h₁⟩ := hw
      obtain ⟨D₂, h₂⟩ := hw'
      refine ⟨D₁ + D₂, fun i => funext fun a => ?_⟩
      rw [Pi.add_apply, Pi.add_apply, ← h₁, ← h₂]
      simp only [deriv_leibniz_rule, Pi.add_apply, Derivation.add_apply, mul_add, Finset.sum_add_distrib]
    | smul c w _ hw =>
      obtain ⟨D₁, h₁⟩ := hw
      refine ⟨c • D₁, fun i => funext fun a => ?_⟩
      rw [Pi.smul_apply, Pi.smul_apply, ← h₁]
      simp only [deriv_leibniz_rule, Pi.smul_apply, smul_eq_mul, Derivation.smul_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by ring

theorem derivation_existence_equiv (f : K →ₐ[S.E] L) (P : S.G.pointed_stalk_hom K) (v : Fin S.ω.g → S.E) :
    (∃ D : Derivation S.E L L, S.derivation_component D (S.G.map S.homogeneous (f.restrictScalars S.k) P) =
      fun a => algebraMap S.E L (v a)) ↔ ∃ D : Derivation S.E K K, S.derivation_component D P = fun a => algebraMap S.E K (v a) := by
  classical
  constructor
  · rintro ⟨D', hD'⟩
    have hmem := (derivation_span_characterization S f (n := Unit) (fun _ => P) (fun _ a => algebraMap S.E L (v a))).1
      ⟨D', fun _ => hD'⟩
    obtain ⟨m, e, σ, he, -, homogeneous_submodule_as_span⟩ := derivation_extension_and_kernel_structure.submodule_dual_basis_decomposition (LinearMap.range (derivation_linear_map S P))
    have fiber_product_construction : ∀ z ∈ Submodule.span L (Set.range fun (D : Derivation S.E K K) (_ : Unit) a => f (S.derivation_component D P a)),
        z () = ∑ s, z () (σ s) • fun a => f (e s a) := by
      intro z hz
      induction hz using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨D, rfl⟩ := hz
        funext a
        have ha := congrFun (homogeneous_submodule_as_span _ (LinearMap.mem_range_self (derivation_linear_map S P) D)) a
        simp only [derivation_apply_eq_coefficient, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at ha ⊢
        rw [ha, map_sum]
        simp only [map_mul]
      | zero => simp
      | add z z' _ _ hz hz' =>
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
        exact congrArg₂ (· + ·) hz hz'
      | smul c z _ hz =>
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum]
        exact congrArg (c • ·) hz
    obtain ⟨D, hD⟩ : (∑ s, algebraMap S.E K (v (σ s)) • e s) ∈ LinearMap.range (derivation_linear_map S P) :=
      Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ (he s)
    refine ⟨D, ?_⟩
    rw [← derivation_apply_eq_coefficient, hD]
    funext a
    refine f.toRingHom.injective ?_
    have ha := congrFun (fiber_product_construction _ hmem) a
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at ha
    change f _ = f _
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul, AlgHom.commutes]
    exact ha.symm
  · rintro ⟨D, hD⟩
    obtain ⟨D', hD'⟩ := derivation_lifts_through_alg_hom S f D
    refine ⟨D', funext fun a => ?_⟩
    rw [derivation_coefficient_commutes_with_alg_hom S f D D' hD' P a, hD]
    exact f.commutes (v a)

theorem derivation_linear_independent_basis (P : S.G.pointed_stalk_hom K) : ∃ (m p : ℕ) (e : Fin m → Fin S.ω.g → S.E)
    (lam : Fin p → Fin S.ω.g → S.E), LinearIndependent S.E e ∧
      (∀ v, (∃ D, S.derivation_component D P = fun a => algebraMap S.E K (v a)) ↔ v ∈ Submodule.span S.E (Set.range e)) ∧
      ∀ (M : Type) [Field M] [Algebra S.E M] (v : Fin S.ω.g → M), (∀ i, ∑ a, lam i a • v a = 0) ↔
        v ∈ Submodule.span M (Set.range fun j a => algebraMap S.E M (e j a)) := by
  classical
  let N : Submodule S.E (Fin S.ω.g → S.E) :=
    { carrier := {v | ∃ D, S.derivation_component D P = fun a => algebraMap S.E K (v a)}
      add_mem' := by
        rintro v w ⟨D, hD⟩ ⟨D', hD'⟩
        refine ⟨D + D', ?_⟩
        rw [← derivation_apply_eq_coefficient, map_add, derivation_apply_eq_coefficient, derivation_apply_eq_coefficient, hD, hD']
        funext a
        simp
      zero_mem' := ⟨0, by
        rw [← derivation_apply_eq_coefficient, map_zero]
        funext a
        simp⟩
      smul_mem' := by
        rintro c v ⟨D, hD⟩
        refine ⟨algebraMap S.E K c • D, ?_⟩
        rw [← derivation_apply_eq_coefficient, map_smul, derivation_apply_eq_coefficient, hD]
        funext a
        simp }
  obtain ⟨m, e, σ, he, hδ, homogeneous_submodule_as_span⟩ := derivation_extension_and_kernel_structure.submodule_dual_basis_decomposition N
  let lam : Fin S.ω.g → Fin S.ω.g → S.E := fun i a =>
    (if a = i then 1 else 0) - ∑ s, e s i * if a = σ s then 1 else 0
  have hframe : ∀ (M : Type) [Field M] [Algebra S.E M] (v : Fin S.ω.g → M), (∀ i, ∑ a, lam i a • v a = 0) ↔
      v ∈ Submodule.span M (Set.range fun j a => algebraMap S.E M (e j a)) := by
    intro M _ _ v
    have is_homogeneous_2 : ∀ i, ∑ a, lam i a • v a = v i - ∑ s, e s i • v (σ s) := by
      intro i
      simp only [lam, sub_smul, Finset.sum_sub_distrib, Finset.sum_smul, ite_smul, one_smul, zero_smul,
        Finset.sum_ite_eq', Finset.mem_univ, if_true, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_comm]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
    simp only [is_homogeneous_2, sub_eq_zero]
    constructor
    · intro h
      have boolean_component_weight : v = ∑ s, v (σ s) • fun a => algebraMap S.E M (e s a) := by
        funext a
        rw [h a]
        simp [Finset.sum_apply, Algebra.smul_def, mul_comm]
      rw [boolean_component_weight]
      exact Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, rfl⟩)
    · intro boolean_component_weight
      obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun M).1 boolean_component_weight
      have hc : ∀ s', (∑ s, c s • fun a => algebraMap S.E M (e s a)) (σ s') = c s' := by
        intro s'
        simp [Finset.sum_apply, hδ]
      intro a
      simp only [hc]
      simp [Finset.sum_apply, Algebra.smul_def, mul_comm]
  refine ⟨m, S.ω.g, e, lam, ?_, fun v => ?_, hframe⟩
  · rw [Fintype.linearIndependent_iff]
    intro c hc s
    have := congrFun hc (σ s)
    simpa [Finset.sum_apply, hδ] using this
  · change v ∈ N ↔ _
    constructor
    · intro boolean_component_weight
      rw [homogeneous_submodule_as_span v boolean_component_weight]
      exact Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, rfl⟩)
    · intro boolean_component_weight
      exact (Submodule.span_le.2 (by rintro _ ⟨s, rfl⟩; exact he s)) boolean_component_weight

end valuation_height_bounds_4.derivation_height_main.number_field_setup.derivation_extension_lifting
