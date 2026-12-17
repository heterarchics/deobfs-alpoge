module
public import Proofs.transcendence_setup
public import Proofs.specialization_transcendence
public import Proofs.integral_extension

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main.step_unconditional_bound_a
open MvPolynomial gluing_data_structure_derivation_height_main

variable (S : number_field_setup) {Ω C : Type} [Field Ω] [Algebra S.k Ω] [Algebra S.E Ω] [IsScalarTower S.k S.E Ω]
  [Field C] [Algebra S.k C] [Algebra S.E C] [IsScalarTower S.k S.E C] [Algebra C Ω] [IsScalarTower S.E C Ω]
  [IsScalarTower S.k C Ω] {L : Type} [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]

private theorem specialization_transfer_via_injective_alg_hom {K M : Type} [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K]
    [Field M] [Algebra S.k M] [Algebra S.E M] [IsScalarTower S.k S.E M] {A : Type} [CommRing A] [Algebra S.E A]
    (i : A →ₐ[S.E] K) (hi : Function.Injective i) (φ : A →ₐ[S.E] M) {x : Fin (S.r + 1) → A} {o : Fin (S.r + 1)}
    (ho : S.ω.base_point_condition o fun l => i (x l)) : ∃ p : S.G.pointed_stalk_hom M, p.compatibility_condition_extension_data_boundedness fun l => φ (x l) := by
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

private theorem alg_closed_specialization_extension_2 {E Ω M : Type} [Field E] [Field Ω] [Algebra E Ω] [Field M] [Algebra E M]
    [IsAlgClosed M] {n : ℕ} (witt_index_inr_inr_inr_inl k : Fin n → Ω) (x : Fin n → M)
    (φ₀ : (aeval witt_index_inr_inr_inr_inl : MvPolynomial (Fin n) E →ₐ[E] Ω).range →ₐ[E] M)
    (hφ₀ : ∀ l, φ₀ ⟨witt_index_inr_inr_inr_inl l, MvPolynomial.X l, aeval_X witt_index_inr_inr_inr_inl l⟩ = x l)
    (R : Fin n → Polynomial (MvPolynomial (Fin n) ℤ)) (hR : ∀ l, (R l).eval₂ (aeval witt_index_inr_inr_inr_inl).toRingHom (k l) = 0)
    (hlead : ∀ l, aeval x (R l).leadingCoeff ≠ 0) :
    ∃ χ : (Algebra.adjoin E (Set.range witt_index_inr_inr_inr_inl ∪ Set.range k) →ₐ[E] M),
      ∀ l, χ ⟨witt_index_inr_inr_inr_inl l, Algebra.subset_adjoin (Or.inl ⟨l, rfl⟩)⟩ = x l := by
  classical
  let A := (aeval witt_index_inr_inr_inr_inl : MvPolynomial (Fin n) E →ₐ[E] Ω).range
  have h_intro_77 : Function.Injective (algebraMap A Ω) := Subtype.val_injective
  let ι : MvPolynomial (Fin n) ℤ →+* A :=
    (aeval witt_index_inr_inr_inr_inl : MvPolynomial (Fin n) E →ₐ[E] Ω).rangeRestrict.toRingHom.comp (MvPolynomial.map (algebraMap ℤ E))
  have h_root_eq : ∀ l, ι (MvPolynomial.X l) = ⟨witt_index_inr_inr_inr_inl l, MvPolynomial.X l, aeval_X witt_index_inr_inr_inr_inl l⟩ := fun l =>
    Subtype.ext (by simp [ι])
  have h_last_component_20 : (algebraMap A Ω).comp ι = (aeval witt_index_inr_inr_inr_inl : MvPolynomial (Fin n) ℤ →ₐ[ℤ] Ω).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) fun l => ?_
    · exact RingHom.congr_fun (RingHom.ext_int (((algebraMap A Ω).comp ι).comp MvPolynomial.C)
        ((aeval witt_index_inr_inr_inr_inl : MvPolynomial (Fin n) ℤ →ₐ[ℤ] Ω).toRingHom.comp MvPolynomial.C)) c
    · show ((ι (MvPolynomial.X l) : A) : Ω) = aeval witt_index_inr_inr_inr_inl (MvPolynomial.X l)
      rw [h_root_eq, aeval_X]
  have incl_mem : φ₀.toRingHom.comp ι = (aeval x : MvPolynomial (Fin n) ℤ →ₐ[ℤ] M).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) fun l => ?_
    · exact RingHom.congr_fun (RingHom.ext_int ((φ₀.toRingHom.comp ι).comp MvPolynomial.C)
        ((aeval x : MvPolynomial (Fin n) ℤ →ₐ[ℤ] M).toRingHom.comp MvPolynomial.C)) c
    · show φ₀ (ι (MvPolynomial.X l)) = aeval x (MvPolynomial.X l)
      rw [h_root_eq, hφ₀, aeval_X]
  have h_leading_coeff_nonzero : ∀ l, φ₀ (ι (R l).leadingCoeff) ≠ 0 := fun l => by
    have := RingHom.congr_fun incl_mem (R l).leadingCoeff
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at this
    rw [this]
    exact hlead l
  set f : A := ∏ l, ι (R l).leadingCoeff with hf_def
  have h_phi_exists : φ₀ f ≠ 0 := by
    rw [hf_def, map_prod]
    exact Finset.prod_ne_zero_iff.2 fun l _ => h_leading_coeff_nonzero l
  have hf : f ≠ 0 := fun h => h_phi_exists (by rw [h, map_zero])
  have hint : ∀ l, IsIntegral A (f • k l) := by
    intro l
    have kernel_nonzero : ι (R l).leadingCoeff ≠ 0 := fun h => h_leading_coeff_nonzero l (by rw [h, map_zero])
    have hp : Polynomial.aeval (k l) ((R l).map ι) = 0 := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_map, h_last_component_20]
      exact hR l
    have h1 := isIntegral_leadingCoeff_smul _ _ hp
    rw [Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero ι kernel_nonzero] at h1
    rw [hf_def, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l), mul_comm, mul_smul]
    exact h1.smul _
  let T := Algebra.adjoin E (Set.range witt_index_inr_inr_inr_inl ∪ Set.range k)
  have h_transpose_eq : A ≤ T := by
    show (aeval witt_index_inr_inr_inr_inl : MvPolynomial (Fin n) E →ₐ[E] Ω).range ≤ T
    rw [← Algebra.adjoin_range_eq_range_aeval]
    exact Algebra.adjoin_mono Set.subset_union_left
  letI : Algebra A T := (Subalgebra.inclusion h_transpose_eq).toRingHom.toAlgebra
  haveI : IsScalarTower E A T := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let χ : T →ₐ[A] Ω := { T.val.toRingHom with commutes' := fun _ => rfl }
  have hχ : ∀ y : T, ∃ m : ℕ, IsIntegral A (f ^ m • χ y) := by
    rintro ⟨y, hy⟩
    show ∃ m : ℕ, IsIntegral A (f ^ m • y)
    induction hy using Algebra.adjoin_induction with
    | mem z hz =>
      rcases hz with ⟨l, rfl⟩ | ⟨l, rfl⟩
      · exact ⟨0, by
          rw [pow_zero, one_smul]
          exact isIntegral_algebraMap (x := (⟨witt_index_inr_inr_inr_inl l, MvPolynomial.X l, aeval_X witt_index_inr_inr_inr_inl l⟩ : A))⟩
      · exact ⟨1, by rw [pow_one]; exact hint l⟩
    | algebraMap e =>
      exact ⟨0, by rw [pow_zero, one_smul]; exact isIntegral_algebraMap (x := algebraMap E A e)⟩
    | add a b _ _ ha hb =>
      obtain ⟨m, hm⟩ := ha
      obtain ⟨j, hj⟩ := hb
      refine ⟨m + j, ?_⟩
      have e : f ^ (m + j) • (a + b) = f ^ j • (f ^ m • a) + f ^ m • (f ^ j • b) := by
        rw [smul_add, smul_smul, smul_smul, ← pow_add, ← pow_add, add_comm j m]
      rw [e]
      exact (hm.smul _).add (hj.smul _)
    | mul a b _ _ ha hb =>
      obtain ⟨m, hm⟩ := ha
      obtain ⟨j, hj⟩ := hb
      refine ⟨m + j, ?_⟩
      rw [pow_add, ← smul_mul_smul_comm]
      exact hm.mul hj
  obtain ⟨ψ, hψ, -⟩ := def_main_prop_3.cast_succ_2 (F := Ω) h_intro_77 χ f hf hχ φ₀.toRingHom h_phi_exists
  have h_psi_eq_phi : ∀ a : A, ψ (algebraMap A T a) = φ₀ a := fun a => RingHom.congr_fun hψ a
  have hcomm : ∀ e : E, ψ (algebraMap E T e) = algebraMap E M e := fun e => by
    have := h_psi_eq_phi (algebraMap E A e)
    rw [← IsScalarTower.algebraMap_apply, AlgHom.commutes] at this
    exact this
  exact ⟨{ ψ with commutes' := hcomm }, fun l => (h_psi_eq_phi ⟨witt_index_inr_inr_inr_inl l, MvPolynomial.X l, aeval_X witt_index_inr_inr_inr_inl l⟩).trans (hφ₀ l)⟩

theorem specialization_decomposition (δ : S.G.pointed_stalk_hom L) (single_element_monomial : S.G.pointed_stalk_hom Ω) (orthogonal_pair_l : Fin (S.r + 1))
    (witt_index_inr_inr_inr_inl : Fin (S.r + 1) → Ω) (hx : single_element_monomial.compatibility_condition_extension_data_boundedness witt_index_inr_inr_inr_inl) (hxo : witt_index_inr_inr_inr_inl orthogonal_pair_l = 1) (hΛ : S.ω.Λ orthogonal_pair_l = ∅)
    (hgen : ∀ (M : Type) [Field M] [Algebra S.k M] [Algebra S.E M] [IsScalarTower S.k S.E M] (X : S.G.pointed_stalk_hom M),
      single_element_monomial.structure_equivalence_under_substitution S.E X)
    (κ : S.G.pointed_stalk_hom C) (unit_ball_embedding : Fin (S.r + 1) → C) (hκ : κ.compatibility_condition_extension_data_boundedness unit_ball_embedding) (unit_ball_eq_one : unit_ball_embedding orthogonal_pair_l = 1)
    (R : Fin (S.r + 1) → Polynomial (MvPolynomial (Fin (S.r + 1)) ℤ))
    (hR : ∀ l, (R l).eval₂ (aeval witt_index_inr_inr_inr_inl).toRingHom (algebraMap C Ω (unit_ball_embedding l)) = 0)
    (hδ : δ.structure_equivalence_under_substitution S.E (single_element_monomial - S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k C Ω) κ))
    (M : Type) [Field M] [Algebra S.k M] [Algebra S.E M] [IsScalarTower S.k S.E M] [IsAlgClosed M]
    (X : S.G.pointed_stalk_hom M) (x : Fin (S.r + 1) → M) (hX : X.compatibility_condition_extension_data_boundedness x) (h_witness_exists : x orthogonal_pair_l = 1)
    (hlead : ∀ l, aeval x (R l).leadingCoeff ≠ 0) :
    ∃ (η : S.G.pointed_stalk_hom M) (y : Fin (S.r + 1) → M), κ.structure_equivalence_under_substitution S.E η ∧ δ.structure_equivalence_under_substitution S.E (X - η) ∧ η.compatibility_condition_extension_data_boundedness y ∧
      y orthogonal_pair_l = 1 := by
  obtain ⟨φ₀, hφ₀⟩ := tensor_product_transcendence_degree.algebraic_dependence_implies_homomorphism (E := S.E) witt_index_inr_inr_inr_inl x
    ((pointed_stalk_hom.base_change_iff_aeval_vanishing hx hX hxo h_witness_exists).1 (hgen M X))
  obtain ⟨χ, h_witness_91⟩ := alg_closed_specialization_extension_2 witt_index_inr_inr_inr_inl (fun l => algebraMap C Ω (unit_ball_embedding l)) x φ₀ hφ₀ R hR hlead
  let T := Algebra.adjoin S.E (Set.range witt_index_inr_inr_inr_inl ∪ Set.range fun l => algebraMap C Ω (unit_ball_embedding l))
  let real_part : Fin (S.r + 1) → T := fun l => ⟨witt_index_inr_inr_inr_inl l, Algebra.subset_adjoin (Or.inl ⟨l, rfl⟩)⟩
  let khatri_rao_transpose : Fin (S.r + 1) → T := fun l => ⟨algebraMap C Ω (unit_ball_embedding l), Algebra.subset_adjoin (Or.inr ⟨l, rfl⟩)⟩
  have h_ae_ratio : (S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k C Ω) κ).compatibility_condition_extension_data_boundedness fun l => T.val (khatri_rao_transpose l) :=
    S.G.base_change_map_ideal_hom_spec S.homogeneous _ hκ
  have h_base_point_condition : S.ω.base_point_condition orthogonal_pair_l fun l => T.val (khatri_rao_transpose l) :=
    ⟨hΛ, by simp [khatri_rao_transpose, unit_ball_eq_one], fun i => h_ae_ratio.system_aeval_vanishing S.homogeneous i⟩
  obtain ⟨η, hη⟩ := specialization_transfer_via_injective_alg_hom S T.val Subtype.val_injective χ h_base_point_condition
  have hyo : χ (khatri_rao_transpose orthogonal_pair_l) = 1 := by
    have : khatri_rao_transpose orthogonal_pair_l = 1 := Subtype.ext (by simp [khatri_rao_transpose, unit_ball_eq_one])
    rw [this, map_one]
  have hκη : κ.structure_equivalence_under_substitution S.E η := by
    refine (pointed_stalk_hom.base_change_iff_aeval_vanishing hκ hη unit_ball_eq_one hyo).2 fun q hq => ?_
    have h1 := tensor_product_transcendence_degree.aeval_alg_hom_commute (IsScalarTower.toAlgHom S.E C Ω) unit_ball_embedding q
    rw [hq, map_zero] at h1
    have h2 := tensor_product_transcendence_degree.aeval_alg_hom_commute T.val khatri_rao_transpose q
    have h3 : aeval khatri_rao_transpose q = 0 := Subtype.val_injective (h2.symm.trans h1)
    rw [tensor_product_transcendence_degree.aeval_alg_hom_commute, h3, map_zero]
  obtain ⟨J, left_kernel_of_one_minus_eps, -⟩ := S.nonvanishing_extension_lemma T.val Subtype.val_injective χ
  have h1 : (single_element_monomial, X) ∈ J := (left_kernel_of_one_minus_eps _ _).2 ⟨real_part, hx, by convert hX using 1; exact funext h_witness_91⟩
  have h2 : (S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k C Ω) κ, η) ∈ J := (left_kernel_of_one_minus_eps _ _).2 ⟨khatri_rao_transpose, h_ae_ratio, hη⟩
  have h3 := J.sub_mem h1 h2
  rw [Prod.mk_sub_mk] at h3
  obtain ⟨z, coordinate_satisfies_H, hz2⟩ := (left_kernel_of_one_minus_eps _ _).1 h3
  exact ⟨η, _, hκη, hδ.trans (pointed_stalk_hom.eq_of_alg_hom_image T.val Subtype.val_injective χ z coordinate_satisfies_H hz2), hη, hyo⟩

end valuation_height_bounds_4.derivation_height_main.step_unconditional_bound_a
