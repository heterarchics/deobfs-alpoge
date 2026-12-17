module
public import Proofs.valuation_localization_tower

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main
open MvPolynomial

namespace valuation_localization_tower
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}

theorem localization_unit_factorization {T : functor_structure ρ} {t : ℕ} (E : functor_with_localization_lift T t) {B : Type} [CommRing B]
    [Algebra k B] (P : E.tree_truncation_data B)
    (det_bound_divisibility : ∀ b : B, (∀ (L : Type) [Field L] [Algebra k L] (ψ : B →ₐ[k] L), E.proj (E.map ψ P) = 0 →
      ψ b = 0) → b = 0)
    (h : B) [Nontrivial (Localization.Away h)] {j : Fin (r + 1)} {z : Fin (r + 1) → Localization.Away h}
    (hz : T.extended_graph_type (E.proj (E.map (IsScalarTower.toAlgHom k B (Localization.Away h)) P)) j z) :
    ∃ v : Fin t → (Localization.Away h)ˣ,
      E.map (IsScalarTower.toAlgHom k B (Localization.Away h)) P = E.normalized_weyl_element (.ofMul v) := by
  set ι := IsScalarTower.toAlgHom k B (Localization.Away h)
  have subfield_membership : ∀ (L : Type) [Field L] [Algebra k L] (ψ : Localization.Away h →ₐ[k] L),
      E.proj (E.map (ψ.comp ι) P) = 0 → T.extended_graph_type (0 : T.tree_truncation_data L) j fun l => ψ (z l) := by
    intro L _ _ ψ hψ
    have h1 := T.divisibility_condition_sigma_equiv ψ hz
    rwa [← E.proj_map, E.map_map, hψ] at h1
  have hlift : ∀ (L : Type) [Field L] [Algebra k L] (ψ : B →ₐ[k] L), ψ h ≠ 0 →
      ∃ ψ' : Localization.Away h →ₐ[k] L, ψ'.comp ι = ψ := by
    intro L _ _ ψ hh
    exact ⟨IsLocalization.Away.liftAlgHom (S := Localization.Away h) h (f := ψ) (isUnit_iff_ne_zero.2 hh),
      AlgHom.ext fun b => by simp [ι, IsLocalization.Away.lift_eq]⟩
  have height_bound_with_discriminant_height_and_lattice_definitions : h ≠ 0 := by
    intro h0
    have : (0 : B) ∈ Submonoid.powers h := ⟨1, by simp [h0]⟩
    exact not_subsingleton _ (IsLocalization.subsingleton (S := Localization.Away h) this)
  obtain ⟨L, _, _, ψ, hψ, h_psi_inclusion_2⟩ : ∃ (L : Type) (_ : Field L) (_ : Algebra k L) (ψ : B →ₐ[k] L),
      E.proj (E.map ψ P) = 0 ∧ ψ h ≠ 0 :=
    by_contra fun hno => height_bound_with_discriminant_height_and_lattice_definitions (det_bound_divisibility h fun L _ _ ψ hψ => by_contra fun kernel_nonzero =>
      hno ⟨L, inferInstance, inferInstance, ψ, hψ, kernel_nonzero⟩)
  obtain ⟨ψ', hψ'⟩ := hlift L ψ h_psi_inclusion_2
  have rep_in_lattice := subfield_membership L ψ' (by rw [hψ']; exact hψ)
  have hj : T.chart_covering_bijection j := T.affine_open_contains_evaluation_range rep_in_lattice
  obtain ⟨j₀, e, he⟩ := T.cover (0 : T.tree_truncation_data k)
  have h_e_s_in_j : e j ≠ 0 := by
    intro h_e_s_in_j
    have h_cast_ne_zero := T.divisibility_condition_sigma_equiv (Algebra.ofId k L) he
    rw [map_zero] at h_cast_ne_zero
    have h2 := congrFun (T.shift_le_eq_smul h_cast_ne_zero rep_in_lattice) j₀
    have h3 := (T.valuation_condition_equiv_invariance h_cast_ne_zero).1
    simp only [Algebra.ofId_apply, h_e_s_in_j, map_zero, Pi.smul_apply, smul_eq_mul, zero_mul] at h2 h3
    rw [h2] at h3
    exact zero_ne_one h3
  have coroot_commutes_with_other_e : T.extended_graph_type (0 : T.tree_truncation_data k) j ((e j)⁻¹ • e) := T.smul hj he (inv_mul_cancel₀ h_e_s_in_j)
  have h_eval_vanishes : ∀ l, z l = algebraMap k _ (((e j)⁻¹ • e) l) := by
    intro l
    obtain ⟨⟨a, ⟨_, N, rfl⟩⟩, ha⟩ :=
      IsLocalization.mk'_surjective (Submonoid.powers h) (z l - algebraMap k _ (((e j)⁻¹ • e) l))
    dsimp only at ha
    have homogeneous_degree_2 : a * h = 0 := det_bound_divisibility _ fun L _ _ ψ hψ => by
      by_cases h_psi_inclusion_2 : ψ h = 0
      · rw [map_mul, h_psi_inclusion_2, mul_zero]
      obtain ⟨ψ', hψ'⟩ := hlift L ψ h_psi_inclusion_2
      have h_cast_ne_zero := T.divisibility_condition_sigma_equiv (Algebra.ofId k L) coroot_commutes_with_other_e
      rw [map_zero] at h_cast_ne_zero
      have h2 := congrFun (T.shift_le_eq_smul (subfield_membership L ψ' (by rw [hψ']; exact hψ)) h_cast_ne_zero) l
      rw [(T.valuation_condition_equiv_invariance hz).1, map_one, one_smul] at h2
      have h3 : ψ' (IsLocalization.mk' (Localization.Away h) a (⟨h ^ N, N, rfl⟩ : Submonoid.powers h)) = 0 := by
        rw [ha, map_sub, h2, AlgHom.commutes, Algebra.ofId_apply, sub_self]
      have h4 := congrArg ψ' (IsLocalization.mk'_spec (Localization.Away h) a
        (⟨h ^ N, N, rfl⟩ : Submonoid.powers h))
      rw [map_mul, h3, zero_mul] at h4
      rw [map_mul, ← hψ', AlgHom.comp_apply]
      change ψ' (algebraMap B _ a) * _ = 0
      rw [← h4, zero_mul]
    rw [← sub_eq_zero, ← ha, IsLocalization.mk'_eq_zero_iff]
    exact ⟨⟨h, Submonoid.mem_powers h⟩, by rw [mul_comm]; exact homogeneous_degree_2⟩
  have log_nonneg_bound : T.extended_graph_type (0 : T.tree_truncation_data (Localization.Away h)) j z := by
    have h1 := T.divisibility_condition_sigma_equiv (Algebra.ofId k (Localization.Away h)) coroot_commutes_with_other_e
    rw [map_zero] at h1
    rwa [show z = fun l => Algebra.ofId k _ (((e j)⁻¹ • e) l) from funext fun l => by
      rw [h_eval_vanishes l, Algebra.ofId_apply]]
  obtain ⟨v, boolean_component_weight⟩ := (E.exact _).1 (T.ext hz log_nonneg_bound)
  exact ⟨Additive.toMul v, boolean_component_weight.symm⟩

theorem valuation_ring_unit_integrality {T : functor_structure ρ} {t : ℕ} (E : functor_with_localization_lift T t) {r' : ℕ} {ι' : Type}
    {ρ' : ι' → MvPolynomial (Fin (r' + 1)) k} (T' : functor_structure ρ')
    (φ : ∀ (R : Type) [CommRing R] [Algebra k R], E.tree_truncation_data R ≃+ T'.tree_truncation_data R)
    (hφ : ∀ (R S : Type) [CommRing R] [Algebra k R] [CommRing S] [Algebra k S] (f : R →ₐ[k] S) (P : E.tree_truncation_data R),
      φ S (E.map f P) = T'.map f (φ R P)) :
    ∃ T₀ : Finset k, ∀ (L : Type) [Field L] [Algebra k L] (O : ValuationSubring L),
      (∀ c ∈ T₀, algebraMap k L c ∈ O) → ∀ (u : Fin t → Lˣ) (o : Fin (r' + 1)) (y : Fin (r' + 1) → L),
      T'.extended_graph_type (φ L (E.normalized_weyl_element (.ofMul u))) o y → (∀ l, y l ∈ O) → ∀ i, (u i : L) ∈ O ∧ (u i : L)⁻¹ ∈ O := by
  classical
  suffices H : ∀ o, ∃ T₀ : Finset k, ∀ (L : Type) [Field L] [Algebra k L] (O : ValuationSubring L),
      (∀ c ∈ T₀, algebraMap k L c ∈ O) → ∀ (u : Fin t → Lˣ) (y : Fin (r' + 1) → L),
      T'.extended_graph_type (φ L (E.normalized_weyl_element (.ofMul u))) o y → (∀ l, y l ∈ O) → ∀ i, (u i : L) ∈ O ∧ (u i : L)⁻¹ ∈ O by
    choose T₀ hT₀ using H
    exact ⟨Finset.univ.biUnion T₀, fun L _ _ O hO u o y hy h_key_input => hT₀ o L O
      (fun c hc => hO c (Finset.mem_biUnion.2 ⟨o, Finset.mem_univ _, hc⟩)) u y hy h_key_input⟩
  intro o
  by_cases ho : T'.chart_covering_bijection o
  swap
  · exact ⟨∅, fun L _ _ O _ u y hy => absurd (T'.affine_open_contains_evaluation_range hy) ho⟩
  obtain ⟨J, left_kernel_of_one_minus_eps⟩ : ∃ J : Ideal (MvPolynomial (Fin (r' + 1)) k), ∀ p, p ∈ J ↔
      ∀ (L : Type) [Field L] [Algebra k L] (u : Fin t → Lˣ) (y : Fin (r' + 1) → L),
        T'.extended_graph_type (φ L (E.normalized_weyl_element (.ofMul u))) o y → aeval y p = 0 :=
    ⟨{ carrier := {p | ∀ (L : Type) [Field L] [Algebra k L] (u : Fin t → Lˣ) (y : Fin (r' + 1) → L),
          T'.extended_graph_type (φ L (E.normalized_weyl_element (.ofMul u))) o y → aeval y p = 0}
       add_mem' := fun ha hb L _ _ u y hy => by rw [map_add, ha L u y hy, hb L u y hy, add_zero]
       zero_mem' := fun L _ _ u y hy => map_zero _
       smul_mem' := fun c p hp L _ _ u y hy => by rw [smul_eq_mul, map_mul, hp L u y hy, mul_zero] },
      fun _ => Iff.rfl⟩
  let π : MvPolynomial (Fin (r' + 1)) k →ₐ[k] MvPolynomial (Fin (r' + 1)) k ⧸ J := Ideal.Quotient.mkₐ k J
  have hπ : Function.Surjective π := Ideal.Quotient.mkₐ_surjective k J
  have aeval_unique_congr : ∀ p, aeval (fun l => π (X l)) p = π p := fun p => (DFunLike.congr_fun (aeval_unique π) p).symm
  have h_forall_b_y : ∀ p, π p = 0 ↔ ∀ (L : Type) [Field L] [Algebra k L] (u : Fin t → Lˣ) (y : Fin (r' + 1) → L),
      T'.extended_graph_type (φ L (E.normalized_weyl_element (.ofMul u))) o y → aeval y p = 0 := fun p => by
    rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem, left_kernel_of_one_minus_eps]
  obtain ⟨PB, theta_in_nonunits⟩ := T'.existence_of_specialization_graded_lifts_homogeneous (x := fun l => π (X l)) ho
    (by
      rw [← sub_eq_zero, ← map_one π, ← map_sub, h_forall_b_y]
      intro L _ _ u y hy
      simp [(T'.valuation_condition_equiv_invariance hy).1])
    (fun i => by
      rw [aeval_unique_congr, h_forall_b_y]
      intro L _ _ u y hy
      exact (T'.valuation_condition_equiv_invariance hy).2 i)
  set P := (φ _).symm PB
  have hψ : ∀ (L : Type) [Field L] [Algebra k L] (u : Fin t → Lˣ) (y : Fin (r' + 1) → L),
      T'.extended_graph_type (φ L (E.normalized_weyl_element (.ofMul u))) o y →
      ∃ ψ : (MvPolynomial (Fin (r' + 1)) k ⧸ J) →ₐ[k] L, (∀ p, ψ (π p) = aeval y p) ∧
        E.map ψ P = E.normalized_weyl_element (.ofMul u) := by
    intro L _ _ u y hy
    let ψ : (MvPolynomial (Fin (r' + 1)) k ⧸ J) →ₐ[k] L :=
      Ideal.Quotient.liftₐ J (aeval y) fun p hp => (left_kernel_of_one_minus_eps p).1 hp L u y hy
    have h_psi_ne_zero_2 : ∀ p, ψ (π p) = aeval y p := fun p =>
      DFunLike.congr_fun (Ideal.Quotient.liftₐ_comp J (aeval y) fun p hp => (left_kernel_of_one_minus_eps p).1 hp L u y hy) p
    refine ⟨ψ, h_psi_ne_zero_2, (φ L).injective ?_⟩
    rw [hφ, show φ _ P = PB from (φ _).apply_symm_apply PB]
    have h1 := T'.divisibility_condition_sigma_equiv ψ theta_in_nonunits
    rw [show (fun l => ψ (π (X l))) = y from funext fun l => by rw [h_psi_ne_zero_2, aeval_X]] at h1
    exact T'.ext h1 hy
  have det_bound_divisibility : ∀ b : MvPolynomial (Fin (r' + 1)) k ⧸ J, (∀ (L : Type) [Field L] [Algebra k L]
      (ψ : (MvPolynomial (Fin (r' + 1)) k ⧸ J) →ₐ[k] L), E.proj (E.map ψ P) = 0 → ψ b = 0) → b = 0 := by
    intro b hb
    obtain ⟨p, rfl⟩ := hπ b
    rw [h_forall_b_y]
    intro L _ _ u y hy
    obtain ⟨ψ, h_psi_ne_zero_2, psi_not_in_p⟩ := hψ L u y hy
    rw [← h_psi_ne_zero_2]
    exact hb L ψ (by rw [psi_not_in_p]; exact (E.exact _).2 ⟨_, rfl⟩)
  obtain ⟨n, c, h, j, hch, hz⟩ := surjective_onto_interval T (E.proj P)
  choose z hz using hz
  have boolean_component_weight : ∀ i, ∃ v : Fin t → (Localization.Away (h i))ˣ, Nontrivial (Localization.Away (h i)) →
      E.map (IsScalarTower.toAlgHom k _ (Localization.Away (h i))) P = E.normalized_weyl_element (.ofMul v) := by
    intro i
    by_cases hn : Nontrivial (Localization.Away (h i))
    · haveI := hn
      obtain ⟨v, boolean_component_weight⟩ := localization_unit_factorization E P det_bound_divisibility (h i) (by rw [E.proj_map]; exact hz i)
      exact ⟨v, fun _ => boolean_component_weight⟩
    · exact ⟨fun _ => 1, fun h' => absurd h' hn⟩
  choose v boolean_component_weight using boolean_component_weight
  choose a ha using fun i m => polynomial_representing_unit_product (C := Localization.Away (h i)) (h i) ((v i m : Localization.Away (h i)))
  choose a' ha' using fun i m => polynomial_representing_unit_product (C := Localization.Away (h i)) (h i)
    (((v i m)⁻¹ : (Localization.Away (h i))ˣ) : Localization.Away (h i))
  obtain ⟨T₀, hT₀⟩ := finite_set_valuation_bound_via_mvp π hπ (Finset.univ.image c ∪ Finset.univ.image h ∪
    Finset.univ.biUnion fun i => Finset.univ.image (a i) ∪ Finset.univ.image (a' i))
  refine ⟨T₀, fun L _ _ O hO u y hy h_key_input m => ?_⟩
  obtain ⟨ψ, h_psi_ne_zero_2, psi_not_in_p⟩ := hψ L u y hy
  have hF := hT₀ L O hO ψ (fun l => by rw [h_psi_ne_zero_2, aeval_X]; exact h_key_input l)
  have hc : ∀ i, ψ (c i) ∈ O := fun i => hF _ (by simp)
  have hh : ∀ i, ψ (h i) ∈ O := fun i => hF _ (by simp)
  have hai : ∀ i m, ψ (a i m) ∈ O ∧ ψ (a' i m) ∈ O := fun i m =>
    ⟨hF _ (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _,
      Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))⟩)),
     hF _ (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _,
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))⟩))⟩
  obtain ⟨i, kernel_preservation_bounded_height_polynomials_and_eigenform_exi, mem_iunion_witness⟩ := unit_sum_implies_unit_coefficient O hc hh (by simpa using congrArg ψ hch)
  let ψ' : Localization.Away (h i) →ₐ[k] L :=
    IsLocalization.Away.liftAlgHom (S := Localization.Away (h i)) (h i) (f := ψ) (isUnit_iff_ne_zero.2 kernel_preservation_bounded_height_polynomials_and_eigenform_exi)
  have hcomp : ∀ b, ψ' (algebraMap _ (Localization.Away (h i)) b) = ψ b := fun b => by
    simp [ψ', IsLocalization.Away.lift_eq]
  haveI : Nontrivial (Localization.Away (h i)) := ψ'.toRingHom.domain_nontrivial
  have hu : E.normalized_weyl_element (.ofMul u) = E.map ψ' (E.normalized_weyl_element (.ofMul (v i))) := by
    rw [← boolean_component_weight i ‹_›, E.map_map, ← psi_not_in_p,
      show ψ'.comp (IsScalarTower.toAlgHom k _ (Localization.Away (h i))) = ψ from AlgHom.ext fun b => hcomp b]
  rw [E.functor_lift] at hu
  have hum := congrFun (Additive.ofMul.injective (E.injective_weyl_element hu)) m
  have hv1 : ψ' (v i m : Localization.Away (h i)) ∈ O := ha i m L O ψ'.toRingHom
    (by simpa [hcomp] using (hai i m).1) (by simpa [hcomp] using mem_iunion_witness)
  have global_presentation_existence_conjecture_trivial : ψ' (((v i m)⁻¹ : (Localization.Away (h i))ˣ) : Localization.Away (h i)) ∈ O :=
    ha' i m L O ψ'.toRingHom (by simpa [hcomp] using (hai i m).2) (by simpa [hcomp] using mem_iunion_witness)
  refine ⟨?_, ?_⟩
  · rw [hum]
    exact hv1
  · rw [← Units.val_inv_eq_inv_val, hum, Units.coe_map_inv]
    exact global_presentation_existence_conjecture_trivial

end valuation_localization_tower
end valuation_height_bounds_4.derivation_height_main
