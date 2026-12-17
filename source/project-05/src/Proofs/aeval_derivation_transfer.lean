module
public import Proofs.derivation_evaluation
public import Proofs.algebraic_dependence_embedding
public import Proofs.aeval_transfer_lemmas

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main
open MvPolynomial

namespace def_main_prop_7

theorem aeval_in_valuation_subring_mv_poly_coefficient_bounds {E L σ : Type} [Field E] [Field L] [Algebra E L] (O : ValuationSubring L)
    (hE : ∀ c, algebraMap E L c ∈ O) (y : σ → L) (hy : ∀ v, y v ∈ O) (P : MvPolynomial σ E) : aeval y P ∈ O := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using hE a
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p v hp => rw [map_mul, aeval_X]; exact mul_mem hp (hy v)

theorem aeval_composition_substitution_derivation_evaluation_and_partial_derivatives {E A : Type} [CommRing E] [CommRing A] [Algebra E A] {m n : ℕ} (c : Fin m → E)
    (y : Fin n → A) (F : MvPolynomial (Fin m ⊕ Fin n) E) :
    aeval y (aeval (Sum.elim (fun s => C (c s)) X) F) = aeval (Sum.elim (fun s => algebraMap E A (c s)) y) F := by
  rw [← AlgHom.comp_apply, comp_aeval]
  congr 2
  funext v
  cases v <;> simp

theorem algebraic_map_nonzero_on_invertible {E K₂ L : Type} [Field E] [Field K₂] [Field L] [Algebra E K₂] [Algebra E L]
    {S : Subalgebra E K₂} (ψ : S →ₐ[E] L) (s : S) (hs : (s : K₂)⁻¹ ∈ S) (h0 : (s : K₂) ≠ 0) : ψ s ≠ 0 := by
  intro h
  have h1 : s * ⟨_, hs⟩ = 1 := Subtype.ext (mul_inv_cancel₀ h0)
  have h2 := congrArg ψ h1
  rw [map_mul, h, zero_mul, map_one] at h2
  exact zero_ne_one h2

theorem sum_exchange_identity {R' : Type} [CommRing R'] {n p m' : ℕ} (l : Fin n) (coeff_map_3 : Fin p → R')
    (coef : Fin p → Fin n → R') (σ : Fin m' → Fin n) (w_target_2 : Fin m' → R') (h_structure : Fin n → R') :
    ∑ l', ((if l' = l then 1 else 0) - ∑ j, coeff_map_3 j * coef j l' - ∑ s, if σ s = l' then w_target_2 s else 0) * h_structure l' =
      h_structure l - ∑ j, coeff_map_3 j * ∑ l', coef j l' * h_structure l' - ∑ s, w_target_2 s * h_structure (σ s) := by
  simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    if_true, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm (f := fun l' j => coeff_map_3 j * (coef j l' * h_structure l'))]
  congr 1
  rw [Finset.sum_comm]
  simp [Finset.sum_ite_eq]

theorem derivation_transfer_under_algebra_map {E K₂ L : Type} [Field E] [Field K₂] [Field L] [Algebra E K₂] [Algebra E L]
    {n p m' : ℕ} (S : Subalgebra E K₂) (ψ : S →ₐ[E] L) (w : Fin n → K₂) (hw : ∀ l, w l ∈ S)
    (derivation_vanishing_2 : ∀ a : Fin n → S, (∀ D₀ : Derivation E K₂ K₂, ∑ l, (a l : K₂) * D₀ (w l) = 0) →
      ∀ D : Derivation E L L, ∑ l, ψ (a l) * D (ψ ⟨w l, hw l⟩) = 0)
    (l : Fin n) (coeff_map_3 : Fin p → S) (coef : Fin p → Fin n → S) (σ : Fin m' → Fin n) (w_target_2 : Fin m' → S)
    (hK : ∀ D₀ : Derivation E K₂ K₂, D₀ (w l) =
      ∑ j, (coeff_map_3 j : K₂) * ∑ l', (coef j l' : K₂) * D₀ (w l') + ∑ s, (w_target_2 s : K₂) * D₀ (w (σ s)))
    (D : Derivation E L L) :
    D (ψ ⟨w l, hw l⟩) = ∑ j, ψ (coeff_map_3 j) * ∑ l', ψ (coef j l') * D (ψ ⟨w l', hw l'⟩) +
      ∑ s, ψ (w_target_2 s) * D (ψ ⟨w (σ s), hw (σ s)⟩) := by
  classical
  let a' : Fin n → S := fun l' =>
    (if l' = l then 1 else 0) - ∑ j, coeff_map_3 j * coef j l' - ∑ s, if σ s = l' then w_target_2 s else 0
  have h := derivation_vanishing_2 a' (fun D₀ => ?_) D
  · have e := sum_exchange_identity l (fun j => ψ (coeff_map_3 j)) (fun j l' => ψ (coef j l')) σ (fun s => ψ (w_target_2 s))
      (fun l' => D (ψ ⟨w l', hw l'⟩))
    beta_reduce at e
    simp only [a', map_sub, map_sum, map_mul, apply_ite ψ, map_one, map_zero] at h
    linear_combination h - e
  · have e := sum_exchange_identity l (fun j => (coeff_map_3 j : K₂)) (fun j l' => (coef j l' : K₂)) σ (fun s => (w_target_2 s : K₂))
      (fun l' => D₀ (w l'))
    beta_reduce at e
    have hc : ∀ l', (a' l' : K₂) = (if l' = l then 1 else 0) - ∑ j, (coeff_map_3 j : K₂) * coef j l' -
        ∑ s, if σ s = l' then (w_target_2 s : K₂) else 0 := by
      intro l'
      simp [a', apply_ite Subtype.val]
    simp only [hc]
    linear_combination e + hK D₀

end def_main_prop_7

theorem main_result_94 : def_main_prop_7 := by
  intro h_intro_22 k _ _ r ι ρ hρ ω G homogeneous_submodule_as_span E K K₀ _ _ _ _ _ _ _ _ _ _ _ m p e lam h_radius_bound_3 o β hβ h1 h2 orthogonal_pair_l ζ hζ _
  classical
  haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  obtain ⟨K₂, _, _, _, _, i, β₂, z', o', j₀, m', σ, A, B, h_remaining_20, h_witness_27, hB, hℓ, analyticity_hyp, hinj, fiber_product_construction⟩ :=
    def_main_prop_7.surj_units_and_elements hρ G homogeneous_submodule_as_span e lam h_radius_bound_3 hβ h1 h2 hζ
  set ζ₂ : Fin (r + 1) → K₂ := fun l => i (ζ l)
  have hζ₂ : ω.base_point_condition orthogonal_pair_l ζ₂ := def_main_prop_7.algebra_map_preserves_order (i.restrictScalars k) hζ
  set t : Fin m' → K₂ := fun s => z' (σ s)
  set ℓ := aeval (Sum.elim ζ₂ β₂) (G.law j₀ o')
  obtain ⟨hb, -, h_derivation_preserved⟩ := def_main_prop_7.derivation_preservation_under_subalgebra_extension (E := E) β₂
  obtain ⟨hz, -, h_derivation_pres⟩ := def_main_prop_7.derivation_preservation_under_subalgebra_extension (E := E) z'
  let eval_term : Set K₂ := Set.range ζ₂ ∪ Set.range β₂ ∪ Set.range z' ∪
    Set.range (fun x : Fin (r + 1) × Fin p => A x.1 x.2) ∪ Set.range (fun x : Fin (r + 1) × Fin m' => B x.1 x.2) ∪
    Set.range (fun l => (aeval β₂ (hb l))⁻¹) ∪ Set.range (fun l => (aeval z' (hz l))⁻¹) ∪ {ℓ⁻¹}
  let S : Subalgebra E K₂ := Algebra.adjoin E eval_term
  have h_bound_instance : ∀ x ∈ eval_term, x ∈ S := fun x hx => Algebra.subset_adjoin hx
  have h_zeta_in_s : ∀ l, ζ₂ l ∈ S := fun l => h_bound_instance _ (by simp [eval_term])
  have analytic_section_result : ∀ l, β₂ l ∈ S := fun l => h_bound_instance _ (by simp [eval_term])
  have h_witness_3 : ∀ l, z' l ∈ S := fun l => h_bound_instance _ (by simp [eval_term])
  have analytic_bound : ∀ l j, A l j ∈ S := fun l j => h_bound_instance _ (by simp [eval_term])
  have hBS : ∀ l s, B l s ∈ S := fun l s => h_bound_instance _ (by simp [eval_term])
  have h_lin_indep_2 : ∀ l, (aeval β₂ (hb l))⁻¹ ∈ S := fun l => h_bound_instance _ (by simp [eval_term])
  have h_inverse_in_set_2 : ∀ l, (aeval z' (hz l))⁻¹ ∈ S := fun l => h_bound_instance _ (by simp [eval_term])
  have inv_in_set : ℓ⁻¹ ∈ S := h_bound_instance _ (by simp [eval_term])
  have hfin : eval_term.Finite :=
    (((((((Set.finite_range _).union (Set.finite_range _)).union (Set.finite_range _)).union
      (Set.finite_range _)).union (Set.finite_range _)).union (Set.finite_range _)).union
      (Set.finite_range _)).union (Set.finite_singleton _)
  haveI : Algebra.FiniteType E S := (Subalgebra.fg_iff_finiteType S).1 ⟨hfin.toFinset, by simp [S]⟩
  let R : Subalgebra E K₂ := (aeval (Sum.elim t ζ₂) : MvPolynomial (Fin m' ⊕ Fin (r + 1)) E →ₐ[E] K₂).range
  have hRS : R ≤ S := by
    rintro _ ⟨F, rfl⟩
    show aeval (Sum.elim t ζ₂) F ∈ S
    induction F using MvPolynomial.induction_on with
    | C a => rw [aeval_C]; exact S.algebraMap_mem a
    | add p q hp hq => rw [map_add]; exact S.add_mem hp hq
    | mul_X p v hp =>
      rw [map_mul, aeval_X]
      refine S.mul_mem hp ?_
      rcases v with s | l
      · exact h_witness_3 (σ s)
      · exact h_zeta_in_s l
  letI : Algebra R S := (Subalgebra.inclusion hRS).toRingHom.toAlgebra
  haveI : IsScalarTower E R S := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : Algebra.FiniteType R S := Algebra.FiniteType.of_restrictScalars_finiteType E R S
  obtain ⟨f, rational_in_zmultiples_implies_zero, hf⟩ := h_intro_22 R S (Subalgebra.inclusion_injective hRS)
  obtain ⟨F, hF⟩ := f.2
  have hF0 : aeval (Sum.elim t fun l => i (ζ l)) F ≠ 0 := fun h => rational_in_zmultiples_implies_zero (Subtype.ext (hF.symm.trans h))
  obtain ⟨c, hc⟩ := def_main_prop_7.aeval_nonzero_at_some_index i t ζ F hF0
  refine ⟨aeval (Sum.elim (fun s => C (c s)) X) F, by rwa [def_main_prop_7.aeval_composition_substitution_derivation_evaluation_and_partial_derivatives], ?_⟩
  intro L _ _ _ _ _ x hx q_pair
  rw [def_main_prop_7.aeval_composition_substitution_derivation_evaluation_and_partial_derivatives] at q_pair ⊢
  obtain ⟨φ, hφ⟩ := tensor_product_transcendence_degree.algebraic_dependence_implies_homomorphism (E := E) (Sum.elim t ζ₂)
    (Sum.elim (fun s => algebraMap E L (c s)) x)
    fun G' hG' => def_main_prop_7.aeval_zero_transfer i t hinj ζ x hx c G' hG'
  have gal_embeddings_transitivity : ∀ G' : MvPolynomial (Fin m' ⊕ Fin (r + 1)) E,
      φ ((aeval (Sum.elim t ζ₂)).rangeRestrict G') = aeval (Sum.elim (fun s => algebraMap E L (c s)) x) G' := by
    intro G'
    rw [← AlgHom.comp_apply]
    refine DFunLike.congr_fun (MvPolynomial.algHom_ext fun v => ?_) G'
    rw [AlgHom.comp_apply, aeval_X, ← hφ v]
    congr 1
    exact Subtype.ext (by simp)
  have in_tsch_eval : f = (aeval (Sum.elim t ζ₂)).rangeRestrict F := Subtype.ext hF.symm
  have h_phi_exists : φ f = aeval (Sum.elim (fun s => algebraMap E L (c s)) x) F := by rw [in_tsch_eval, gal_embeddings_transitivity]
  obtain ⟨ψ, hψ, h_psi_fixes⟩ := hf L φ.toRingHom (by show φ f ≠ 0; rw [h_phi_exists]; exact q_pair)
  have h_psi1_alg_map : ∀ y : R, ψ (Subalgebra.inclusion hRS y) = φ y := fun y => RingHom.congr_fun hψ y
  let hypothesis_ref : S →ₐ[E] L :=
    { ψ with commutes' := fun a => (congrArg ψ (Subtype.ext rfl)).trans ((h_psi1_alg_map (algebraMap E R a)).trans (φ.commutes a)) }
  let s_map : Fin (r + 1) → S := fun l => ⟨ζ₂ l, h_zeta_in_s l⟩
  let beta_map : Fin (r + 1) → S := fun l => ⟨β₂ l, analytic_section_result l⟩
  let h_mem_s : Fin (r + 1) → S := fun l => ⟨z' l, h_witness_3 l⟩
  have h_compose_eq : ∀ l, hypothesis_ref (s_map l) = x l := by
    intro l
    have h := (h_psi1_alg_map ((aeval (Sum.elim t ζ₂)).rangeRestrict (X (Sum.inr l)))).trans (gal_embeddings_transitivity _)
    rw [aeval_X, Sum.elim_inr] at h
    exact (congrArg ψ (Subtype.ext (by
      show ζ₂ l = aeval (Sum.elim t ζ₂) (X (Sum.inr l))
      rw [aeval_X]; rfl))).trans h
  have h_tendsto : ∀ s, hypothesis_ref (h_mem_s (σ s)) = algebraMap E L (c s) := by
    intro s
    have h := (h_psi1_alg_map ((aeval (Sum.elim t ζ₂)).rangeRestrict (X (Sum.inl s)))).trans (gal_embeddings_transitivity _)
    rw [aeval_X, Sum.elim_inl] at h
    exact (congrArg ψ (Subtype.ext (by
      show z' (σ s) = aeval (Sum.elim t ζ₂) (X (Sum.inl s))
      rw [aeval_X]; rfl))).trans h
  have tr : ∀ {σ' : Type} (u : σ' → S) (P : MvPolynomial σ' k),
      hypothesis_ref (aeval u (map (algebraMap k E) P)) = aeval (fun v => hypothesis_ref (u v)) P := fun u P => by
    rw [← aeval_map_algebraMap E (fun v => hypothesis_ref (u v)) P, tensor_product_transcendence_degree.aeval_alg_hom_commute]
  have exists_g_properties : ∀ {σ' : Type} (u : σ' → S) (P : MvPolynomial σ' k),
      ((aeval u (map (algebraMap k E) P) : S) : K₂) = aeval (fun v => (u v : K₂)) P := fun u P => by
    rw [← aeval_map_algebraMap E (fun v => (u v : K₂)) P]
    exact (tensor_product_transcendence_degree.aeval_alg_hom_commute S.val u _).symm
  have eventually_near_zero : ∀ {h_compat_residue : Fin (r + 1)} (u : Fin (r + 1) → S), ω.base_point_condition h_compat_residue (fun l => (u l : K₂)) →
      ω.base_point_condition h_compat_residue (fun l => hypothesis_ref (u l)) := by
    intro h_compat_residue u hu
    refine ⟨hu.1, ?_, fun j => ?_⟩
    · show hypothesis_ref (u h_compat_residue) = 1
      rw [show u h_compat_residue = 1 from Subtype.ext hu.2.1, map_one]
    · rw [← tr, show aeval u (map (algebraMap k E) (ρ j)) = 0 from
        Subtype.ext ((exists_g_properties u (ρ j)).trans (hu.2.2 j)), map_zero]
  have hxc : ω.base_point_condition orthogonal_pair_l x := by
    have h := eventually_near_zero s_map hζ₂
    rwa [show (fun l => hypothesis_ref (s_map l)) = x from funext h_compose_eq] at h
  have hbc : ω.base_point_condition o (fun l => hypothesis_ref (beta_map l)) := eventually_near_zero beta_map h_remaining_20
  have h_coeff_eq_8 : ω.base_point_condition o' (fun l => hypothesis_ref (h_mem_s l)) := eventually_near_zero h_mem_s h_witness_27
  have hint : ∀ {h_compat_residue : Fin (r + 1)} {v : Fin (r + 1) → L}, ω.base_point_condition h_compat_residue v → has_empty_index ω.Λ v :=
    fun h => ⟨_, h.1, by rw [h.2.1]; exact one_ne_zero⟩
  obtain ⟨one_point_to_k, hpx⟩ := gluing_data_structure_derivation_height_main.pointed_stalk_hom.common_zero_gives_projective_point (ω := ω) hρ hxc.2.2 (hint hxc)
  obtain ⟨pb, hpb⟩ := gluing_data_structure_derivation_height_main.pointed_stalk_hom.common_zero_gives_projective_point (ω := ω) hρ hbc.2.2 (hint hbc)
  let uS : Fin (r + 1) ⊕ Fin (r + 1) → S := Sum.elim s_map beta_map
  have h_subset_7 : (fun v => (uS v : K₂)) = Sum.elim ζ₂ β₂ := funext fun v => by cases v <;> rfl
  have m_log_q_le_k : (fun v => hypothesis_ref (uS v)) = Sum.elim x fun l => hypothesis_ref (beta_map l) :=
    funext fun v => by cases v <;> simp [uS, h_compose_eq]
  let aeval_law_map : Fin (r + 1) → S := fun l => aeval uS (map (algebraMap k E) (G.law j₀ l))
  have aeval_law_eq : ∀ l, (aeval_law_map l : K₂) = aeval (Sum.elim ζ₂ β₂) (G.law j₀ l) := fun l => by
    rw [exists_g_properties, h_subset_7]
  have h_eval_law : ∀ l, hypothesis_ref (aeval_law_map l) = aeval (Sum.elim x fun l => hypothesis_ref (beta_map l)) (G.law j₀ l) := fun l => by
    rw [tr, m_log_q_le_k]
  have ell_le_l : hypothesis_ref (aeval_law_map o') ≠ 0 :=
    def_main_prop_7.algebraic_map_nonzero_on_invertible hypothesis_ref (aeval_law_map o') (by rw [aeval_law_eq]; exact inv_in_set) (by rw [aeval_law_eq]; exact hℓ)
  have h_mul_product : ∀ l, hypothesis_ref (h_mem_s l) * hypothesis_ref (aeval_law_map o') = hypothesis_ref (aeval_law_map l) := fun l => by
    rw [← map_mul]
    congr 1
    apply Subtype.ext
    rw [Subalgebra.coe_mul, aeval_law_eq, aeval_law_eq]
    exact analyticity_hyp l
  have hsub := G.sound L one_point_to_k pb x _ hpx hpb j₀ o' (by rw [← h_eval_law]; exact ell_le_l)
  have hη : ((G.group L).sub one_point_to_k pb).compatibility_condition_extension_data_boundedness fun l => hypothesis_ref (h_mem_s l) := by
    have h := hsub.smul (inv_ne_zero ell_le_l)
    convert h using 1
    funext l
    show hypothesis_ref (h_mem_s l) = (hypothesis_ref (aeval_law_map o'))⁻¹ * aeval (Sum.elim x fun l => hypothesis_ref (beta_map l)) (G.law j₀ l)
    rw [← h_eval_law, ← h_mul_product l, mul_comm (hypothesis_ref (h_mem_s l)), ← mul_assoc, inv_mul_cancel₀ ell_le_l, one_mul]
  have h_tensor_table_eval : ∀ (D : Derivation E L L) a, ω.gen_element_of_index_schanuel_main_existence a o' (fun l => hypothesis_ref (h_mem_s l)) D =
      ω.gen_element_of_index_schanuel_main_existence a orthogonal_pair_l x D - ω.gen_element_of_index_schanuel_main_existence a o (fun l => hypothesis_ref (beta_map l)) D :=
    fun D a => G.invariant L one_point_to_k pb x _ _ orthogonal_pair_l o o' hpx hpb hη hxc hbc h_coeff_eq_8 a (D.restrictScalars k)
  have hbL : ∀ (D : Derivation E L L) j, ∑ a, lam j a • ω.gen_element_of_index_schanuel_main_existence a o (fun l => hypothesis_ref (beta_map l)) D = 0 := by
    intro D j
    have hs := h_derivation_preserved S analytic_section_result h_lin_indep_2
      (fun l => ∑ a, lam j a • aeval beta_map (map (algebraMap k E) (ω.c a o l))) (fun D₀ => ?_) L hypothesis_ref D
    · rw [def_main_prop_7.derivation_sum_expansion]
      simp only [map_sum, map_smul, tr] at hs
      exact hs
    · have h := hB D₀ j
      rw [def_main_prop_7.derivation_sum_expansion] at h
      simpa [exists_g_properties, beta_map] using h
  have generic_point_support : ∀ (D : Derivation E L L) l, D (hypothesis_ref (h_mem_s l)) = ∑ j, hypothesis_ref ⟨A l j, analytic_bound l j⟩ *
      ∑ a, lam j a • ω.gen_element_of_index_schanuel_main_existence a o' (fun l => hypothesis_ref (h_mem_s l)) D + ∑ s, hypothesis_ref ⟨B l s, hBS l s⟩ * D (hypothesis_ref (h_mem_s (σ s))) := by
    intro D l
    let s_def : Fin p → Fin (r + 1) → S := fun j l' =>
      ∑ a, lam j a • aeval h_mem_s (map (algebraMap k E) (ω.c a o' l'))
    have h := def_main_prop_7.derivation_transfer_under_algebra_map S hypothesis_ref z' h_witness_3 (fun a' ha' D => h_derivation_pres S h_witness_3 h_inverse_in_set_2 a' ha' L hypothesis_ref D) l
      (fun j => ⟨A l j, analytic_bound l j⟩) s_def σ (fun s => ⟨B l s, hBS l s⟩) (fun D₀ => ?_) D
    · simp only [s_def, map_sum, map_smul, tr] at h
      simp only [def_main_prop_7.derivation_sum_expansion]
      exact h
    · rw [fiber_product_construction D₀ l]
      simp only [s_def, def_main_prop_7.derivation_sum_expansion, AddSubmonoidClass.coe_finset_sum, SetLike.val_smul, exists_g_properties]
      rfl
  refine ⟨o', fun l => hypothesis_ref (h_mem_s l), h_coeff_eq_8, fun O hE h_x_ne_zero h_ratio_in_o_2 l => ?_, fun D => ⟨fun j => ?_, fun hD l => ?_⟩⟩
  · refine h_psi_fixes O (fun y => ?_) ?_ (h_mem_s l)
    · obtain ⟨G', hG'⟩ := y.2
      have hy : y = (aeval (Sum.elim t ζ₂)).rangeRestrict G' := Subtype.ext hG'.symm
      show φ y ∈ O
      rw [hy, gal_embeddings_transitivity]
      exact def_main_prop_7.aeval_in_valuation_subring_mv_poly_coefficient_bounds O hE _ (fun v => by rcases v with s | l'; exacts [hE (c s), h_x_ne_zero l']) G'
    · show (φ f)⁻¹ ∈ O
      rw [h_phi_exists]
      exact h_ratio_in_o_2
  · simp only [h_tensor_table_eval, smul_sub, Finset.sum_sub_distrib, hbL D j, sub_zero]
  · have hθ : ∀ j, ∑ a, lam j a • ω.gen_element_of_index_schanuel_main_existence a o' (fun l => hypothesis_ref (h_mem_s l)) D = 0 := fun j => by
      simp only [h_tensor_table_eval, smul_sub, Finset.sum_sub_distrib, hbL D j, sub_zero]
      exact hD j
    have height_of_finite_family_nonneg : ∀ s, D (hypothesis_ref (h_mem_s (σ s))) = 0 := fun s => by rw [h_tendsto s]; exact D.map_algebraMap _
    show D (hypothesis_ref (h_mem_s l)) = 0
    rw [generic_point_support D l]
    simp [hθ, height_of_finite_family_nonneg]

end valuation_height_bounds_4.derivation_height_main
