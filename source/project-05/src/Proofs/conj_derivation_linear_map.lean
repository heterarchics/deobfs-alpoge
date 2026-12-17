module
public import Proofs.ramification_galois_descent
public import Proofs.specialization_transcendence
public import Proofs.ultrafilter_aeval_limit
public import Proofs.ultraproduct_transfer
public import Proofs.periodic_points_subfield
public import Proofs.linear_dependence_descent
public import Proofs.companion_matrix_invertibility

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main.prop_main_implication_group2
open MvPolynomial

section
variable (S : number_field_setup) {L : Type} [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]

def conj (s : L ≃+* L) (σ : S.E ≃+* S.E) (hs : ∀ a, s (algebraMap S.E L a) = algebraMap S.E L (σ a))
    (D : Derivation S.E L L) : Derivation S.E L L where
  toFun x := s (D (s.symm x))
  map_add' x y := by simp
  map_smul' c x := by
    have hc : s.symm (algebraMap S.E L c) = algebraMap S.E L (σ.symm c) := by
      apply s.injective
      rw [hs, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]
    simp only [Algebra.smul_def, map_mul, hc, RingHom.id_apply]
    rw [← Algebra.smul_def, D.map_smul, Algebra.smul_def, map_mul, hs, RingEquiv.apply_symm_apply]
  map_one_eq_zero' := by simp
  leibniz' x y := by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, map_mul, Derivation.leibniz, smul_eq_mul, map_add,
      RingEquiv.apply_symm_apply]

theorem conj_apply_hasse_derivative_conjugation_saturation (s : L ≃+* L) (σ : S.E ≃+* S.E) (hs : ∀ a, s (algebraMap S.E L a) = algebraMap S.E L (σ a))
    (D : Derivation S.E L L) (x : L) : conj S s σ hs D x = s (D (s.symm x)) := rfl

theorem conj_derivation_surjective (s : L ≃+* L) (σ : S.E ≃+* S.E) (hs : ∀ a, s (algebraMap S.E L a) = algebraMap S.E L (σ a)) :
    Function.Surjective (conj S s σ hs) := by
  have hs' : ∀ a, s.symm (algebraMap S.E L a) = algebraMap S.E L (σ.symm a) := fun a => by
    apply s.injective
    rw [hs, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]
  intro D
  refine ⟨conj S s.symm σ.symm hs' D, ?_⟩
  ext x
  simp [conj_apply_hasse_derivative_conjugation_saturation]

theorem extended_derivation_expand (D : Derivation S.E L L) (P : S.G.pointed_stalk_hom L) (a : Fin S.ω.g) :
    S.derivation_component D P a = ∑ l, aeval (P.base_change_point S.homogeneous) (S.ω.c a (P.base_change_index S.homogeneous) l) *
      D (P.base_change_point S.homogeneous l) := by
  simp only [number_field_setup.derivation_component]
  rw [S.G.p_map_decomposition S.homogeneous a _ (P.base_change_point_properties S.homogeneous).2 (P.base_change_point_properties S.homogeneous).1]
  rfl

theorem extended_derivation_additive (D D' : Derivation S.E L L) (P : S.G.pointed_stalk_hom L) :
    S.derivation_component (D + D') P = S.derivation_component D P + S.derivation_component D' P := by
  funext a
  simp only [extended_derivation_expand, Pi.add_apply, Derivation.coe_add, mul_add, Finset.sum_add_distrib]

theorem derivation_smul_eq_smul_map (c : L) (D : Derivation S.E L L) (P : S.G.pointed_stalk_hom L) :
    S.derivation_component (c • D) P = c • S.derivation_component D P := by
  funext a
  simp only [extended_derivation_expand, Pi.smul_apply, Derivation.coe_smul, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ => by ring

def derivation_to_linear_map_ultrafilter_companion_and_periodicity (P : S.G.pointed_stalk_hom L) : Derivation S.E L L →ₗ[L] (Fin S.ω.g → L) where
  toFun D := S.derivation_component D P
  map_add' D D' := extended_derivation_additive S D D' P
  map_smul' c D := derivation_smul_eq_smul_map S c D P

theorem conj_equiv_commutes_map (s : L ≃ₐ[S.k] L) (σ : S.E ≃+* S.E)
    (hs : ∀ a, s (algebraMap S.E L a) = algebraMap S.E L (σ a)) (D : Derivation S.E L L) (Q : S.G.pointed_stalk_hom L)
    (a : Fin S.ω.g) :
    S.derivation_component (conj S s.toRingEquiv σ hs D) (S.G.map S.homogeneous (s : L →ₐ[S.k] L) Q) a =
      s (S.derivation_component D Q a) := by
  simp only [number_field_setup.derivation_component]
  exact S.G.monic_preserved_under_field_map S.homogeneous (s : L →ₐ[S.k] L) a _ _ (fun t => by
    simp [conj_apply_hasse_derivative_conjugation_saturation]) Q

end

theorem ring_equiv_pow_iterate {E : Type} [Field E] (σ : E ≃+* E) (j : ℕ) (a : E) : (σ ^ j) a = σ^[j] a := by
  induction j generalizing a with
  | zero => rfl
  | succ j ih => rw [pow_succ, Function.iterate_succ_apply, ← ih]; rfl

theorem galois_stability_of_support (S : number_field_setup) {K : Type} [Field K] [Algebra S.k K] [Algebra S.E K]
    [IsScalarTower S.k S.E K] (P : S.G.pointed_stalk_hom K) (Γ : Subgroup (S.E ≃ₐ[S.k] S.E))
    (hΓ : ∀ τ ∈ Γ, ∀ p, p ∈ S.frobenius_twisted_vector P ↔ S.base_tag_true τ p ∈ S.frobenius_twisted_vector P) {σ : S.E ≃ₐ[S.k] S.E} (hσ : σ ∈ Γ)
    (b : S.G.pointed_stalk_hom S.E) : b ∈ S.stabilizer_subgroup_transcendence_setup P ↔ S.base_tag_true σ b ∈ S.stabilizer_subgroup_transcendence_setup P := by
  have hinv : ∀ τ ∈ Γ, ∀ b, b ∈ S.stabilizer_subgroup_transcendence_setup P → S.base_tag_true τ b ∈ S.stabilizer_subgroup_transcendence_setup P := by
    intro τ hτ b hb
    rw [S.mem_iff_shift] at hb ⊢
    intro p hp
    have h1 : S.base_tag_true τ (S.base_tag_true τ⁻¹ p) = p := by
      rw [← Module.End.mul_apply, ← S.mulVec_mul_assoc, mul_inv_cancel, S.mulVec_one_x, Module.End.one_apply]
    have h2 := hb _ ((hΓ τ⁻¹ (inv_mem hτ) p).1 hp)
    rw [← h1, ← map_add]
    exact (hΓ τ hτ _).1 h2
  refine ⟨hinv σ hσ b, fun h => ?_⟩
  have := hinv σ⁻¹ (inv_mem hσ) _ h
  rwa [← Module.End.mul_apply, ← S.mulVec_mul_assoc, inv_mul_cancel, S.mulVec_one_x, Module.End.one_apply] at this

theorem module_wrapper : prop_main_implication_group2 := by
  intro h_hypothesis_2 hSub h_section_bundle_quotient_2 h_transfer_10 h_admissible h_applied_result S K _ _ _ _ P hP
  classical
  haveI : Algebra.IsAlgebraic S.k S.E := IsAlgClosure.isAlgebraic
  obtain ⟨F₀, hF₀, finite_set_inverse_result, -⟩ := h_hypothesis_2 S K P
  obtain ⟨m, p, e, lam, -, hN, is_homogeneous_2⟩ := S.derivation_linear_independent_basis P
  set C : Set S.E := Set.range fun mul_e2_eq_self : Fin p × Fin S.ω.g => lam mul_e2_eq_self.1 mul_e2_eq_self.2 with hC
  haveI : Finite C := Set.finite_range _ |>.to_subtype
  haveI : FiniteDimensional S.k (IntermediateField.adjoin S.k C) :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  refine ⟨F₀ ⊔ IntermediateField.adjoin S.k C, inferInstance, ?_⟩
  intro σ hσ Φ hΦ A hA section_bundle_quotient_2
  have sigma_2 : ∀ x ∈ F₀ ⊔ IntermediateField.adjoin S.k C, σ x = x := (IntermediateField.mem_fixingSubgroup_iff _ _).1 hσ
  have h_sigma_exists_2 : σ ∈ F₀.fixingSubgroup :=
    (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx => sigma_2 x (le_sup_left (a := F₀) hx)
  have sigma_fixes_lam : ∀ b a, σ (lam b a) = lam b a := fun b a =>
    sigma_2 _ (le_sup_right (a := F₀) (IntermediateField.subset_adjoin S.k C ⟨(b, a), rfl⟩))
  have hstab := galois_stability_of_support S P _ finite_set_inverse_result h_sigma_exists_2
  obtain ⟨Ψ, hn, h0, hΨ⟩ := algebraic_element_satisfies_polynomial (S.base_tag_true σ) (S.stabilizer_subgroup_transcendence_setup P) hstab hΦ
  obtain ⟨𝒰, h_ultrafilter, ultrafilter_prop⟩ := ultrafilter_nonvanishing_homogeneous S P hA.2
  obtain ⟨L, _, _, _, _, g, γ, hgs, hg, hγ, hloc, bounded_dependence_10⟩ := h_admissible S (S.G.pointed_stalk_hom S.E) 𝒰
  haveI : CharZero L := charZero_of_injective_algebraMap (algebraMap S.E L).injective
  obtain ⟨s, hsg, h_sum_approx⟩ := bounded_dependence_10 σ
  have h_witness : ∀ a, s (algebraMap S.E L a) = algebraMap S.E L (σ a) := by
    intro a
    have := hsg (algebraMap S.E _ a)
    rw [AlgHom.commutes] at this
    have h2 : (fun i => σ ((algebraMap S.E (S.G.pointed_stalk_hom S.E → S.E)) a i)) = algebraMap S.E _ (σ a) := by
      funext i
      simp
    rw [this, h2, AlgHom.commutes]
  have hz := fun t {q} {e} (hq : MvPolynomial.IsHomogeneous q e) => ultrafilter_aeval_limit S 𝒰 g hg γ hγ t hq
  set ξ := γ id with hξ
  have h_boundedness_2 : P.structure_equivalence_under_substitution S.E ξ := by
    intro q e hq h0
    rw [hz id hq]
    filter_upwards [h_ultrafilter] with t ht
    exact hA.1 ht q e hq h0
  have prime_ideal_point : ξ.structure_equivalence_under_substitution S.E P := by
    intro q e hq h0
    by_contra kernel_nonzero
    rw [hz id hq] at h0
    obtain ⟨t, h1, h2⟩ := (h0.and (ultrafilter_prop q e hq kernel_nonzero)).exists
    exact h2 h1
  have h_second_component_13 : ∀ B ∈ 𝒰, S.vanishing_condition_transcendence_setup (A ∩ B) P := by
    intro B hB q e hq h0
    refine prime_ideal_point q e hq ((hz id hq).2 ?_)
    filter_upwards [Filter.inter_mem h_ultrafilter hB] with t ht
    exact h0 t ht
  have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat : ∀ (u : S.G.pointed_stalk_hom S.E → S.G.pointed_stalk_hom S.E) (X : Set (S.G.pointed_stalk_hom S.E)), (∀ᶠ t in (𝒰 : Filter _), u t ∈ X) →
      S.vanishing_condition_transcendence_setup X (γ u) := by
    intro u X hu q e hq h0
    rw [hz u hq]
    filter_upwards [hu] with t ht using h0 _ ht
  obtain ⟨f, h_x_eq_xi⟩ := number_field_setup.is_denominator.algebra_adjoin_extension S hP h_boundedness_2 prime_ideal_point
  let vd_seq : ℕ → S.G.pointed_stalk_hom L := fun i => γ fun t => (S.base_tag_true σ ^ i) t
  have h_cc_nonzero : vd_seq 0 = ξ := by
    simp only [vd_seq, pow_zero, Module.End.one_apply]
    rfl
  have h_theta_bound_5 : ∀ i, S.G.map S.homogeneous (s : L →ₐ[S.k] L) (vd_seq i) = vd_seq (i + 1) := by
    intro i
    simp only [vd_seq]
    rw [h_sum_approx]
    congr 1
    funext t
    rw [pow_succ', Module.End.mul_apply]
  have h_forall_b_y : ∀ b (v : Fin S.ω.g → S.E), (∃ D, S.derivation_component D P = fun a => algebraMap S.E K (v a)) →
      ∑ a, lam b a * v a = 0 := by
    intro b v boolean_component_weight
    have h1 := (hN v).1 boolean_component_weight
    have := (is_homogeneous_2 S.E v).2 (by simpa using h1) b
    simpa [smul_eq_mul] using this
  have hrel : ∀ (D : Derivation S.E L L) b, ∑ i ∈ Finset.range (Ψ.natDegree + 1),
      (Ψ.coeff i : L) * ∑ a, lam b a • S.derivation_component D (vd_seq i) a = 0 := by
    intro D b
    have h_psi_prop_2 : S.vanishing_condition_transcendence_setup (S.stabilizer_subgroup_transcendence_setup P : Set _) (γ fun t => Polynomial.aeval (S.base_tag_true σ) Ψ t) :=
      nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat _ _ (by filter_upwards [h_ultrafilter] with t ht using hΨ t (section_bundle_quotient_2 t ht))
    have implies_hecke_eigenvec_and_sl2_triple_3 := h_section_bundle_quotient_2 S K L P _ hP h_psi_prop_2 (lam b) (h_forall_b_y b) D
    have hsum : (γ fun t => Polynomial.aeval (S.base_tag_true σ) Ψ t) =
        ∑ i ∈ Finset.range (Ψ.natDegree + 1), Ψ.coeff i • vd_seq i := by
      have : (fun t => Polynomial.aeval (S.base_tag_true σ) Ψ t) =
          ∑ i ∈ Finset.range (Ψ.natDegree + 1), Ψ.coeff i • fun t => (S.base_tag_true σ ^ i) t := by
        funext t
        simp [Polynomial.aeval_eq_sum_range, Finset.sum_apply, LinearMap.sum_apply]
      rw [this, map_sum]
      simp only [map_zsmul, vd_seq]
    rw [hsum] at implies_hecke_eigenvec_and_sl2_triple_3
    have boolean_component_weight : ∀ a, S.derivation_component D (∑ i ∈ Finset.range (Ψ.natDegree + 1), Ψ.coeff i • vd_seq i) a =
        ∑ i ∈ Finset.range (Ψ.natDegree + 1), (Ψ.coeff i : L) * S.derivation_component D (vd_seq i) a := by
      intro a
      simp only [number_field_setup.derivation_component, map_sum, map_zsmul, zsmul_eq_mul]
    simp only [boolean_component_weight, Finset.smul_sum, Finset.mul_sum] at implies_hecke_eigenvec_and_sl2_triple_3 ⊢
    rw [Finset.sum_comm] at implies_hecke_eigenvec_and_sl2_triple_3
    rw [← implies_hecke_eigenvec_and_sl2_triple_3]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => ?_
    simp only [Algebra.smul_def]
    ring
  let W : Derivation S.E L L →ₗ[L] (Fin Ψ.natDegree × Fin p → L) :=
    { toFun := fun D ib => ∑ a, lam ib.2 a • S.derivation_component D (vd_seq ib.1) a
      map_add' := fun D D' => by
        funext ib
        simp only [extended_derivation_additive, Pi.add_apply, smul_add, Finset.sum_add_distrib]
      map_smul' := fun c D => by
        funext ib
        simp only [derivation_smul_eq_smul_map, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, RingHom.id_apply]
        exact Finset.sum_congr rfl fun a _ => by rw [Algebra.smul_def, Algebra.smul_def]; ring }
  set norm_at_infty : L ≃+* L := s.toRingEquiv with h_rs_bound
  set σR : S.E ≃+* S.E := σ.toRingEquiv with h_sigma_prop
  have h_ne_zero_4 : ∀ a, norm_at_infty (algebraMap S.E L a) = algebraMap S.E L (σR a) := h_witness
  have h_linear_equivariant : ∀ b a (x : L), s (lam b a • x) = lam b a • s x := by
    intro b a x
    rw [Algebra.smul_def, map_mul, h_witness, sigma_fixes_lam, ← Algebra.smul_def]
  have hvs : ∀ D i a, s (S.derivation_component D (vd_seq i) a) = S.derivation_component (conj S norm_at_infty σR h_ne_zero_4 D) (vd_seq (i + 1)) a := by
    intro D i a
    rw [← h_theta_bound_5, conj_equiv_commutes_map S s σR h_witness]
  have reduce_polynomial_identity_to_S : ∀ D, (fun ib => s (W D ib)) =
      ((companion_matrix_block Ψ p).map (algebraMap ℚ L)).mulVec (W (conj S norm_at_infty σR h_ne_zero_4 D)) := by
    intro D
    funext ib
    rw [companion_matrix_mulVec_formula]
    simp only [W, LinearMap.coe_mk, AddHom.coe_mk, map_sum, h_linear_equivariant, hvs]
    split_ifs with h
    · rfl
    · have hi : (ib.1 : ℕ) + 1 = Ψ.natDegree := by omega
      have hr := hrel (conj S norm_at_infty σR h_ne_zero_4 D) ib.2
      rw [Finset.sum_range_succ, ← Fin.sum_univ_eq_sum_range (fun i => (Ψ.coeff i : L) *
        ∑ a, lam ib.2 a • S.derivation_component (conj S norm_at_infty σR h_ne_zero_4 D) (vd_seq i) a), Polynomial.coeff_natDegree] at hr
      have hlead : (Ψ.leadingCoeff : L) ≠ 0 := by
        have : Ψ ≠ 0 := by
          rintro rfl
          simp at hn
        exact_mod_cast Polynomial.leadingCoeff_ne_zero.2 this
      rw [hi, eq_div_iff hlead]
      linear_combination hr
  have hT : ∀ v ∈ LinearMap.range W, ∃ u ∈ LinearMap.range W,
      (fun i => norm_at_infty (v i)) = ((companion_matrix_block Ψ p).map (algebraMap ℚ L)).mulVec u := by
    rintro v ⟨D, rfl⟩
    exact ⟨W (conj S norm_at_infty σR h_ne_zero_4 D), ⟨_, rfl⟩, reduce_polynomial_identity_to_S D⟩
  have h_periodic_orbit : ∀ a, ∃ j : ℕ, j ≠ 0 ∧ σR^[j] a = a := fun a => alg_equiv_periodic_on_algebraic_ext σ a
  have hE := h_applied_result S.E σR (fun a => by
    obtain ⟨j, hj, h⟩ := h_periodic_orbit a
    exact ⟨j, hj, by rw [ring_equiv_pow_iterate]; exact h⟩) (Fin Ψ.natDegree × Fin p) (companion_matrix_block Ψ p)
    (companion_matrix_isUnit p h0)
  obtain ⟨j, hj, h_j_not_mem_t⟩ := transfer_matrix_power_invariance σR (companion_matrix_block Ψ p) hE 𝒰 g hgs hg norm_at_infty hsg
  obtain ⟨Y, h_r_bound_le_qy, h_bound_plus_kappa⟩ := h_transfer_10 S L Ψ.natDegree p (fun i => vd_seq i) lam
  have h_iterate_fixed : ∀ y ∈ Y, norm_at_infty^[j] y = y := by
    intro y hy
    rw [← ring_equiv_pow_iterate]
    refine h_r_bound_le_qy (norm_at_infty ^ j) (fun D => ?_) y hy
    obtain ⟨D', hD'⟩ := h_j_not_mem_t _ hT (W D) ⟨D, rfl⟩
    refine ⟨D', ?_⟩
    funext i
    rw [ring_equiv_pow_iterate]
    exact (congrFun hD' i).symm
  have h_claim : ∀ (D : Derivation S.E L L) (v : Fin p → S.E),
      (∀ b, ∑ a, lam b a • S.derivation_component D ξ a = algebraMap S.E L (v b)) → ∀ b, v b = 0 := by
    intro D v boolean_component_weight b
    obtain ⟨u', hu'⟩ := solution_descent_field_extension lam v (S.derivation_component D ξ) boolean_component_weight
    have hk : ∀ b, ∑ a, lam b a • (fun a => S.derivation_component D ξ a - algebraMap S.E L (u' a)) a = 0 := by
      intro b
      have h1 : ∑ a, lam b a • algebraMap S.E L (u' a) = algebraMap S.E L (v b) := by
        rw [← hu' b, map_sum]
        simp only [Algebra.smul_def, map_mul]
      simp only [smul_sub, Finset.sum_sub_distrib, boolean_component_weight b, h1, sub_self]
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun L).1 ((is_homogeneous_2 L _).1 hk)
    have coroot_commutes_with_other_e : ∀ i, ∃ h_source : Derivation S.E L L, S.derivation_component h_source ξ = fun a => algebraMap S.E L (e i a) := by
      intro i
      rw [← h_x_eq_xi]
      exact (S.derivation_existence_equiv f P (e i)).2 ((hN (e i)).2 (Submodule.subset_span ⟨i, rfl⟩))
    choose h_source d_is_integral using coroot_commutes_with_other_e
    have hconst : S.derivation_component (D - ∑ i, c i • h_source i) (S.G.map S.homogeneous (f.restrictScalars S.k) P) =
        fun a => algebraMap S.E L (u' a) := by
      rw [h_x_eq_xi]
      change derivation_to_linear_map_ultrafilter_companion_and_periodicity S ξ (D - ∑ i, c i • h_source i) = _
      rw [map_sub, map_sum]
      simp only [map_smul]
      change S.derivation_component D ξ - ∑ i, c i • S.derivation_component (h_source i) ξ = _
      simp only [d_is_integral]
      rw [hc]
      funext a
      simp
    have derivation_const := (hN u').1 ((S.derivation_existence_equiv f P u').1 ⟨_, hconst⟩)
    have := (is_homogeneous_2 S.E u').2 (by simpa using derivation_const) b
    rw [← hu' b]
    simpa [smul_eq_mul] using this
  have hpos : 0 < Ψ.natDegree := hn
  let i0 : Fin Ψ.natDegree := ⟨0, hpos⟩
  have hμ : ∀ b, ∀ v : Fin Ψ.natDegree × Fin p → S.E, (∃ D, W D = fun i => algebraMap S.E L (v i)) →
      ∑ i, (fun i' => if i' = (i0, b) then (1 : S.E) else 0) i * v i = 0 := by
    rintro b v ⟨D, hD⟩
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    refine h_claim D (fun b' => v (i0, b')) (fun b' => ?_) b
    have := congrFun hD (i0, b')
    change ∑ a, lam b' a • S.derivation_component D (vd_seq 0) a = _ at this
    rwa [h_cc_nonzero] at this
  choose frobenius_element tb yb halg hrep using fun b => h_bound_plus_kappa _ (hμ b)
  have hw0 : ∀ b D, ∑ i, (fun i' => if i' = (i0, b) then (1 : S.E) else 0) i • W D i =
      ∑ a, lam b a • S.derivation_component D ξ a := by
    intro b D
    simp only [ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    change ∑ a, lam b a • S.derivation_component D (vd_seq 0) a = _
    rw [h_cc_nonzero]
  have hr : ∀ b D, ∑ a, lam b a • S.derivation_component D ξ a = ∑ k, tb b k * D (yb b k) :=
    fun b D => (hw0 b D).symm.trans (hrep b D)
  let Z : Finset L := Finset.univ.biUnion fun b => Finset.univ.image (tb b) ∪ Finset.univ.image (yb b)
  obtain ⟨J, left_kernel_of_one_minus_eps, h_commutator_shift⟩ := uniform_period_for_algebraic_extension σR h_periodic_orbit norm_at_infty h_ne_zero_4 Y hj h_iterate_fixed Z (by
    intro z hz
    simp only [Z, Finset.mem_biUnion, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hz
    obtain ⟨b, ⟨k, rfl⟩ | ⟨k, rfl⟩⟩ := hz
    · exact (halg b k).1
    · exact (halg b k).2)
  have ht : ∀ b k, norm_at_infty^[J] (tb b k) = tb b k := fun b k => h_commutator_shift _ (Finset.mem_biUnion.2
    ⟨b, Finset.mem_univ _, Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))⟩)
  have hy : ∀ b k, norm_at_infty^[J] (yb b k) = yb b k := fun b k => h_commutator_shift _ (Finset.mem_biUnion.2
    ⟨b, Finset.mem_univ _, Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))⟩)
  have tower_growth_result : ∀ (J : ℕ) (D : Derivation S.E L L) a,
      S.derivation_component ((conj S norm_at_infty σR h_ne_zero_4)^[J] D) (vd_seq J) a = norm_at_infty^[J] (S.derivation_component D ξ a) := by
    intro J
    induction J with
    | zero => intro D a; simp [h_cc_nonzero]
    | succ J ih =>
      intro D a
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih, ← hvs]
      rfl
  have h_derivation_7 : ∀ (J : ℕ) (D : Derivation S.E L L) x,
      ((conj S norm_at_infty σR h_ne_zero_4)^[J] D) (norm_at_infty^[J] x) = norm_at_infty^[J] (D x) := by
    intro J
    induction J with
    | zero => intro D x; rfl
    | succ J ih =>
      intro D x
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply', conj_apply_hasse_derivative_conjugation_saturation,
        RingEquiv.symm_apply_apply, ih]
  have h_norm_commutes : ∀ (J : ℕ) b a (x : L), norm_at_infty^[J] (lam b a • x) = lam b a • norm_at_infty^[J] x := by
    intro J b a
    induction J with
    | zero => intro x; rfl
    | succ J ih =>
      intro x
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      exact h_linear_equivariant b a _
  have hfin : ∀ b (D' : Derivation S.E L L),
      ∑ a, lam b a • S.derivation_component D' (vd_seq J) a = ∑ a, lam b a • S.derivation_component D' ξ a := by
    intro b D'
    obtain ⟨D, rfl⟩ := (conj_derivation_surjective S norm_at_infty σR h_ne_zero_4).iterate J D'
    have e1 : ∑ a, lam b a • S.derivation_component ((conj S norm_at_infty σR h_ne_zero_4)^[J] D) (vd_seq J) a =
        (norm_at_infty ^ J) (∑ a, lam b a • S.derivation_component D ξ a) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [tower_growth_result, ring_equiv_pow_iterate, h_norm_commutes]
    rw [e1, hr b D, hr b, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, ring_equiv_pow_iterate, ring_equiv_pow_iterate, ht, ← h_derivation_7, hy]
  set δ := γ fun t => (S.base_tag_true σ ^ J) t - t with hδ
  have h_delta_prime_bound : δ = vd_seq J - ξ := by
    rw [hδ, ← map_sub]
    rfl
  have h_aeval_ne_zero_12 : S.structure_equivalence_section_bundle_quotient P δ := by
    intro h_poly_witness h_norm_pos_2 D
    obtain ⟨c, hc⟩ := linear_dependence_span_criterion lam h_poly_witness (fun v boolean_component_weight => h_norm_pos_2 v ((hN v).2 (by
      have := (is_homogeneous_2 S.E v).1 (fun b => by simpa [smul_eq_mul] using boolean_component_weight b)
      simpa using this)))
    have hsub : ∀ a, S.derivation_component D (vd_seq J - ξ) a = S.derivation_component D (vd_seq J) a - S.derivation_component D ξ a := fun a => by
      simp only [number_field_setup.derivation_component, map_sub]
    have key : ∀ Z : Fin S.ω.g → L, ∑ a, (∑ b, c b • lam b) a • Z a = ∑ b, c b • ∑ a, lam b a • Z a := by
      intro Z
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_smul, Finset.smul_sum, mul_smul]
      exact Finset.sum_comm
    rw [h_delta_prime_bound, hc, key]
    refine Finset.sum_eq_zero fun b _ => ?_
    simp only [hsub, smul_sub, Finset.sum_sub_distrib, hfin b D, sub_self, smul_zero]
  have h_support_sub := hSub S K L P δ hP h_aeval_ne_zero_12
  obtain ⟨t₀, ht₀⟩ := (hloc fun t => (S.base_tag_true σ ^ J) t - t).exists
  refine ⟨J, (S.base_tag_true σ ^ J) t₀ - t₀, left_kernel_of_one_minus_eps, fun t ht => hA.1 ht.1, ?_⟩
  intro q e hq h0
  exact h_second_component_13 _ (hloc fun t => (S.base_tag_true σ ^ J) t - t) q e hq fun x hx => h0 x ⟨hx.1, h_support_sub _ hx.2 _ ht₀⟩

end valuation_height_bounds_4.derivation_height_main.prop_main_implication_group2
