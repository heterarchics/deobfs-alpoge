module
public import Proofs.transcendence_setup
public import Proofs.derivation_extension_kernel
public import Proofs.conj_derivation_linear_map

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.derivation_height_main.schur_vanishing_and_height_bounds
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding

private theorem sum_derivations_apply_pointwise_growth_derivations_and_transcendence {R A : Type} [CommRing R] [CommRing A] [Algebra R A] {ι : Type} (t : Finset ι)
    (f : ι → Derivation R A A) (x : A) : (∑ i ∈ t, f i) x = ∑ i ∈ t, f i x := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert i t hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, Derivation.add_apply, ih]

private theorem linear_dependence_decomposition_schur_vanishing_and_height_bounds {E Ω : Type} [Field E] [Field Ω] [Algebra E Ω] {g p : ℕ}
    (lam : Fin p → Fin g → E) (z : Fin g → Ω) (hz : ∀ i, ∑ b, lam i b • z b = 0) :
    ∃ f : Fin g → Fin g → E, (∀ b i, ∑ b', lam i b' * f b b' = 0) ∧
      z = ∑ b, z b • fun b' => algebraMap E Ω (f b b') := by
  classical
  obtain ⟨m, e, σ, he, -, hrep⟩ := derivation_extension_and_kernel_structure.lift_coefficient_prescription (Submodule.span E (Set.range lam))
  have is_homogeneous_2 : ∀ i b, lam i b = ∑ s, lam i (σ s) * e s b := fun i b => by
    have h := congrFun (hrep _ (Submodule.subset_span ⟨i, rfl⟩)) b
    simpa [Finset.sum_apply, smul_eq_mul] using h
  have hz_mem : ∀ s, ∑ b, e s b • z b = 0 := by
    have key : ∀ v ∈ Submodule.span E (Set.range lam), ∑ b, v b • z b = 0 := by
      intro v frame_derivative_formula
      induction frame_derivative_formula using Submodule.span_induction with
      | mem x hx => obtain ⟨i, rfl⟩ := hx; exact hz i
      | zero => simp
      | add x y _ _ hx hy => simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, hx, hy, add_zero]
      | smul c x _ hx => simp only [Pi.smul_apply, smul_assoc, ← Finset.smul_sum, hx, smul_zero]
    exact fun s => key _ (he s)
  refine ⟨fun b b' => (if b' = b then 1 else 0) - ∑ s, if b' = σ s then e s b else 0, fun b i => ?_, ?_⟩
  · simp only [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero, Finset.mul_sum]
    rw [Finset.sum_comm (f := fun b' s => if b' = σ s then lam i b' * e s b else 0)]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [← is_homogeneous_2 i b, sub_self]
  · funext b'
    have h0 : ∀ s, ∑ b, (if b' = σ s then z b * algebraMap E Ω (e s b) else 0) = 0 := fun s => by
      by_cases h : b' = σ s
      · simp only [h, if_true]
        rw [← hz_mem s]
        exact Finset.sum_congr rfl fun b _ => by rw [Algebra.smul_def, mul_comm]
      · simp [h]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sub, map_sum, apply_ite (algebraMap E Ω), map_one,
      map_zero, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    rw [Finset.sum_comm (f := fun b s => z b * if b' = σ s then algebraMap E Ω (e s b) else 0)]
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rw [Finset.sum_eq_zero fun s _ => h0 s, sub_zero]

theorem derivation_weighted_sum_construction (S : number_field_setup) {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra S.k Ω]
    [Algebra S.E Ω] [IsScalarTower S.k S.E Ω] {g : ℕ} {θ : S.k} {P : S.G.pointed_stalk_hom Ω} {o : Fin (S.r + 1)}
    {ξ : Fin (S.r + 1) → Ω} (C : IntermediateField S.E Ω) (Γ : S.transcendence_data_transcendence_setup g θ P o ξ C) {N : ℕ} (hN : 0 < N)
    (n : Fin N → ℕ) (o' : Fin N → Fin (S.r + 1)) (y : Fin N → Fin (S.r + 1) → C) (hn : ∀ j, 0 < n j)
    (hy : ∀ j (D : Derivation S.E Ω Ω) (D' : Derivation S.E C C),
      (∀ f, D (algebraMap C Ω f) = algebraMap C Ω (D' f)) →
        ∀ i, algebraMap C Ω (∑ b, Γ.lam i b • S.ω.gen_element_of_index_schanuel_main_existence b (o' j) (y j) D') = n j • ∑ b, Γ.lam i b • S.derivation_component D P b) :
    let w : Derivation S.E C C → Fin Γ.p → C := fun D i =>
      (n ⟨0, hN⟩ : C)⁻¹ * ∑ b, Γ.lam i b • S.ω.gen_element_of_index_schanuel_main_existence b (o' ⟨0, hN⟩) (y ⟨0, hN⟩) D
    (∀ j (D : Derivation S.E C C) i, ∑ b, Γ.lam i b • S.ω.gen_element_of_index_schanuel_main_existence b (o' j) (y j) D = n j • w D i) ∧
      (∀ D, determinant_height_bound w D → D = 0) ∧ ∀ D : Derivation S.E C C, (∀ j l, D (y j l) = 0) → D = 0 := by
  classical
  haveI : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  haveI : Algebra.IsAlgebraic ℚ S.E := Algebra.IsAlgebraic.trans ℚ S.k S.E
  intro w
  have group_morphism_eq_of_hom_eq : ∀ D' : Derivation S.E C C, ∃ D : Derivation S.E Ω Ω,
      ∀ f, D (algebraMap C Ω f) = algebraMap C Ω (D' f) := fun D' => derivation_extension_and_kernel_structure.extend_derivation_C_to_K D'
  have hwv : ∀ (D : Derivation S.E Ω Ω) (D' : Derivation S.E C C),
      (∀ f, D (algebraMap C Ω f) = algebraMap C Ω (D' f)) →
        ∀ i, algebraMap C Ω (w D' i) = ∑ b, Γ.lam i b • S.derivation_component D P b := by
    intro D D' hD i
    have quadratic_form_real_part_nonnegativity : ((n ⟨0, hN⟩ : ℕ) : Ω) ≠ 0 := Nat.cast_ne_zero.mpr (hn _).ne'
    simp only [w]
    rw [map_mul, hy _ D D' hD i, map_inv₀, map_natCast, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ quadratic_form_real_part_nonnegativity, one_mul]
  have gen_frame_properties : ∀ j (D : Derivation S.E C C) i,
      ∑ b, Γ.lam i b • S.ω.gen_element_of_index_schanuel_main_existence b (o' j) (y j) D = n j • w D i := by
    intro j D' i
    obtain ⟨D, hD⟩ := group_morphism_eq_of_hom_eq D'
    apply (algebraMap C Ω).injective
    rw [hy j D D' hD i, map_nsmul, hwv D D' hD i]
  have existence_of_frame_element : ∀ D', determinant_height_bound w D' → D' = 0 := by
    intro D' hst
    obtain ⟨D, hD⟩ := group_morphism_eq_of_hom_eq D'
    have h_alg_indep_6 : AlgebraicIndependent ℚ fun i => algebraMap C Ω (Γ.u i) :=
      Γ.basis.1.comp Sum.inl Sum.inl_injective
    have h_cont_diff_7 : AlgebraicIndependent S.E Γ.u :=
      AlgebraicIndependent.of_comp (IsScalarTower.toAlgHom S.E C Ω) (h_alg_indep_6.extendScalars S.E)
    choose eval_u_factorization trunc_error_bound_2 using fun i =>
      derivation_extension_and_kernel_structure.derivation_extends_on_alg_indep (K := C) h_cont_diff_7 fun j => if i = j then (1 : C) else 0
    choose search_witness h_poly_comb_prop using fun i => group_morphism_eq_of_hom_eq (eval_u_factorization i)
    choose s hs using fun i => hst (eval_u_factorization i)
    choose true_side_finset h_trans_3 using fun i => group_morphism_eq_of_hom_eq (s i)
    let lv : Fin Γ.p → Derivation S.E Ω Ω →ₗ[Ω] Ω := fun i' =>
      (∑ b, Γ.lam i' b • (LinearMap.proj b : (Fin S.ω.g → Ω) →ₗ[Ω] Ω)) ∘ₗ prop_main_implication_group2.derivation_to_linear_map_ultrafilter_companion_and_periodicity S P
    have hlv : ∀ i' X, lv i' X = ∑ b, Γ.lam i' b • S.derivation_component X P b := fun i' X => by
      simp [lv, prop_main_implication_group2.derivation_to_linear_map_ultrafilter_companion_and_periodicity, LinearMap.sum_apply]
    have element_decomposition : ∀ (D1 : Derivation S.E Ω Ω) i',
        lv i' D1 = ∑ i, D1 (algebraMap C Ω (Γ.u i)) * algebraMap C Ω (w (eval_u_factorization i) i') := by
      intro D1 i'
      have hX : ∀ j, (D1 - ∑ i, D1 (algebraMap C Ω (Γ.u i)) • search_witness i) (algebraMap C Ω (Γ.u j)) = 0 := by
        intro j
        rw [Derivation.sub_apply, sum_derivations_apply_pointwise_growth_derivations_and_transcendence]
        simp only [Derivation.smul_apply, h_poly_comb_prop, trunc_error_bound_2, smul_eq_mul, apply_ite (algebraMap C Ω), map_one, map_zero,
          mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, sub_self]
      have hk := (Γ.kernel _).1 hX i'
      rw [← hlv, map_sub, map_sum, sub_eq_zero] at hk
      rw [hk]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, smul_eq_mul, hlv, hwv _ _ (h_poly_comb_prop i)]
    have h_det_height_bound_2 : determinant_height_bound (fun X : Derivation S.E Ω Ω => S.derivation_component X P) D := by
      intro D1
      let D2 : Derivation S.E Ω Ω :=
        ∑ i, (D (D1 (algebraMap C Ω (Γ.u i))) • search_witness i + D1 (algebraMap C Ω (Γ.u i)) • true_side_finset i)
      have hz : ∀ i', ∑ b, Γ.lam i' b • (fun b => D (S.derivation_component D1 P b) - S.derivation_component D2 P b) b = 0 := by
        intro i'
        have lv_eq_eval_u : ∀ i, lv i' (true_side_finset i) = D (algebraMap C Ω (w (eval_u_factorization i) i')) := fun i => by
          rw [hlv, ← hwv _ _ (h_trans_3 i), hD]
          exact congrArg _ (congrFun (hs i) i').symm
        have lv_eval_factorization : ∀ i, lv i' (search_witness i) = algebraMap C Ω (w (eval_u_factorization i) i') := fun i => by rw [hlv, hwv _ _ (h_poly_comb_prop i)]
        have h1 : ∑ b, Γ.lam i' b • D (S.derivation_component D1 P b) = D (lv i' D1) := by
          rw [hlv, map_sum]
          exact Finset.sum_congr rfl fun b _ => (D.map_smul _ _).symm
        simp only [smul_sub, Finset.sum_sub_distrib, h1, ← hlv]
        rw [element_decomposition D1 i', sub_eq_zero, map_sum, map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_add, map_smul, map_smul, lv_eval_factorization, lv_eq_eval_u, Derivation.leibniz]
        simp only [smul_eq_mul]
        ring
      obtain ⟨f, hf, hzf⟩ := linear_dependence_decomposition_schur_vanishing_and_height_bounds Γ.lam _ hz
      choose V hV using fun b => (Γ.constant (f b)).1 (hf b)
      refine ⟨D2 + ∑ b, (D (S.derivation_component D1 P b) - S.derivation_component D2 P b) • V b, ?_⟩
      have hsum : S.derivation_component (∑ b, (D (S.derivation_component D1 P b) - S.derivation_component D2 P b) • V b) P =
          ∑ b, (D (S.derivation_component D1 P b) - S.derivation_component D2 P b) • S.derivation_component (V b) P := by
        change prop_main_implication_group2.derivation_to_linear_map_ultrafilter_companion_and_periodicity S P _ = _
        rw [map_sum]
        simp only [map_smul]
        rfl
      show (fun a => D (S.derivation_component D1 P a)) = S.derivation_component (D2 + _) P
      rw [prop_main_implication_group2.extended_derivation_additive, hsum]
      simp only [hV]
      rw [← hzf]
      funext b
      simp
    have h_dual_deriv_3 := (Γ.stationary D).1 h_det_height_bound_2
    refine Derivation.ext fun f => ?_
    apply (algebraMap C Ω).injective
    rw [← hD f, Derivation.zero_apply, map_zero]
    have halg := (Γ.closure (algebraMap C Ω f)).1 ⟨f, rfl⟩
    exact derivation_extension_and_kernel_structure.derivation_vanishes_on_adjoin_algebraic_derivation_extension_and_kernel_structure (D.restrictScalars ℚ)
      (fun x hx => by obtain ⟨i, rfl⟩ := hx; exact h_dual_deriv_3 i) halg
  refine ⟨gen_frame_properties, existence_of_frame_element, fun D' h_forall_b_y => existence_of_frame_element D' fun D1 => ⟨⁅D', D1⁆, ?_⟩⟩
  funext i
  simp only [w]
  rw [Derivation.leibniz, Derivation.leibniz_inv, Derivation.map_natCast, smul_zero, smul_zero, add_zero, smul_eq_mul, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Derivation.map_smul]
  congr 1
  simp only [gluing_data_structure_derivation_height_main.gen_element_of_index_schanuel_main_existence, map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  have hc : D' (aeval (y ⟨0, hN⟩) (S.ω.c b (o' ⟨0, hN⟩) l)) = 0 := by
    have h := derivation_extension_and_kernel_structure.phi_aeval_comp (D'.restrictScalars S.k) (y ⟨0, hN⟩) (S.ω.c b (o' ⟨0, hN⟩) l)
    simp only [Derivation.restrictScalars_apply, h_forall_b_y, smul_zero, Finset.sum_const_zero] at h
    exact h
  rw [Derivation.leibniz, hc, smul_zero, add_zero, smul_eq_mul, Derivation.commutator_apply, h_forall_b_y, map_zero,
    sub_zero]

end valuation_height_bounds_3.derivation_height_main.schur_vanishing_and_height_bounds
