module
public import Proofs.automorphism_field_extension
public import Proofs.mv_polynomial_l1_norm_2

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.derivation_height_main.galois_torsion_and_derivations
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding Pointwise

theorem aeval_optionEquivLeft_eval2 {R σ A : Type} [CommRing R] [CommRing A] [Algebra R A] (x : A) (v : σ → A)
    (F : MvPolynomial (Option σ) R) :
    aeval (fun o : Option σ => o.elim x v) F = (optionEquivLeft R σ F).eval₂ (aeval v).toRingHom x := by
  induction F using MvPolynomial.induction_on with
  | C r => rw [optionEquivLeft_C, Polynomial.eval₂_C]; simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p o hp => cases o <;> simp [hp, optionEquivLeft_X_none, optionEquivLeft_X_some]

theorem bounded_roots_alg_independent {Ω : Type} [Field Ω] [CharZero Ω] {a M : ℕ} {w : Fin a → Ω}
    (hw : AlgebraicIndependent ℚ w) {F : MvPolynomial (Option (Fin a)) ℤ} (hF : F ≠ 0) (hb : bounded_height_number_field_structure M F) :
    ∃ R : Finset Ω, R.card ≤ M ∧ ∀ x, aeval (fun o : Option (Fin a) => o.elim x w) F = 0 → x ∈ R := by
  classical
  set p : Polynomial Ω := (optionEquivLeft ℤ (Fin a) F).map (aeval w).toRingHom with hp
  have hinj : Function.Injective (aeval w : MvPolynomial (Fin a) ℤ →ₐ[ℤ] Ω) := by
    intro c c' h
    refine MvPolynomial.map_injective (algebraMap ℤ ℚ) (RingHom.injective_int _) (hw ?_)
    rw [aeval_map_algebraMap, aeval_map_algebraMap]
    exact h
  have hp0 : p ≠ 0 := by
    rw [hp, Ne, Polynomial.map_eq_zero_iff hinj]
    exact fun h => hF ((optionEquivLeft ℤ (Fin a)).injective (by rw [h, map_zero]))
  refine ⟨p.roots.toFinset, (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' p).trans ?_),
    fun x hx => ?_⟩
  · rw [hp]
    refine Polynomial.natDegree_map_le.trans ?_
    rw [natDegree_optionEquivLeft]
    exact (degreeOf_le_totalDegree F none).trans hb.1
  · rw [Multiset.mem_toFinset, Polynomial.mem_roots hp0, Polynomial.IsRoot, hp, Polynomial.eval_map,
      ← aeval_optionEquivLeft_eval2]
    exact hx

theorem torsion_bound_galois_module {S : number_field_setup} {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra S.k Ω]
    [Algebra S.E Ω] [IsScalarTower S.k S.E Ω] (P : S.G.pointed_stalk_hom Ω) {a M : ℕ} {w : Fin a → Ω}
    (hw : AlgebraicIndependent ℚ w) (hfix : ∀ (σ : Ω ≃ₐ[S.E] Ω) (s : S.G.pointed_stalk_hom S.E),
      S.G.map S.homogeneous ((σ : Ω →ₐ[S.E] Ω).restrictScalars S.k) P = P + S.const Ω s → ∀ i, σ (w i) = w i)
    {Q : S.G.pointed_stalk_hom Ω} {η : Fin (S.r + 1) → Ω} (hQ : Q.compatibility_condition_extension_data_boundedness η) (h_theta_bound_10 : ∀ l, bounded_dependence_with_constant M w (η l))
    {H : AddSubgroup (S.G.pointed_stalk_hom S.E)} (hH : S.lifted_data_construction (P - Q) = H) :
    ∃ n, 0 < n ∧ n ≤ (M ^ (S.r + 1)).factorial ∧ ∀ s ∈ S.stabilizer_subgroup_transcendence_setup P, n • s ∈ H := by
  classical
  choose F hF0 h_norm_bound_3 h_normalized_ratio using h_theta_bound_10
  choose R h_transform_set_2 hR using fun l => bounded_roots_alg_independent hw (hF0 l) (h_norm_bound_3 l)
  choose σ hσ using fun s : S.stabilizer_subgroup_transcendence_setup P => exists_automorphism_shift P s.2
  let f : S.stabilizer_subgroup_transcendence_setup P → S.G.pointed_stalk_hom Ω →+ S.G.pointed_stalk_hom Ω := fun s =>
    S.G.map S.homogeneous (((σ s : Ω ≃ₐ[S.E] Ω) : Ω →ₐ[S.E] Ω).restrictScalars S.k)
  let φ : S.stabilizer_subgroup_transcendence_setup P → Fin (S.r + 1) → Ω := fun s l => σ s (η l)
  have card_le_k : ∀ s, φ s ∈ Fintype.piFinset R := by
    intro s
    rw [Fintype.mem_piFinset]
    intro l
    apply hR
    have e : (fun o : Option (Fin a) => o.elim (φ s l) w) =
        fun o : Option (Fin a) => (σ s).toAlgHom.toRingHom.toIntAlgHom (o.elim (η l) w) := by
      funext o
      cases o with
      | none => rfl
      | some i => exact (hfix (σ s) s (hσ s) i).symm
    rw [e, ← MvPolynomial.comp_aeval_apply, h_normalized_ratio l, map_zero]
  have v_le_bound_expr : ∀ s t : S.stabilizer_subgroup_transcendence_setup P, φ s = φ t → (s : S.G.pointed_stalk_hom S.E) - t ∈ H := by
    intro s t h
    have hQs : ∀ s, (f s Q).compatibility_condition_extension_data_boundedness (φ s) := fun s => S.G.base_change_map_ideal_hom_spec S.homogeneous _ hQ
    have h_matrix_eq_3 : f s Q = f t Q := (hQs s).ext (h ▸ hQs t)
    have hloc : ∀ s, S.lifted_data_construction (f s (P - Q)) = H := fun s => by
      rw [← hH]
      exact number_field_setup.specialization_equivalence.degree_invariant_under_map S ((σ s : Ω ≃ₐ[S.E] Ω) : Ω →ₐ[S.E] Ω) (P - Q)
    have hsum : f s (P - Q) = f t (P - Q) + S.const Ω ((s : S.G.pointed_stalk_hom S.E) - t) := by
      simp only [map_sub, f, hσ, h_matrix_eq_3]
      abel
    have h1 := hloc s
    rw [hsum, number_field_setup.stabilizer_translation.add_const_2, hloc t] at h1
    have h0 : ((s : S.G.pointed_stalk_hom S.E) - t) + 0 ∈ ((s : S.G.pointed_stalk_hom S.E) - t) +ᵥ (H : Set (S.G.pointed_stalk_hom S.E)) :=
      Set.vadd_mem_vadd_set H.zero_mem
    rwa [h1, add_zero] at h0
  let K := H.addSubgroupOf (S.stabilizer_subgroup_transcendence_setup P)
  let ψ : S.stabilizer_subgroup_transcendence_setup P ⧸ K → Fintype.piFinset R := fun q => ⟨φ q.out, card_le_k _⟩
  have hψ : Function.Injective ψ := by
    intro q q' h
    rw [← QuotientAddGroup.out_eq' q, ← QuotientAddGroup.out_eq' q', QuotientAddGroup.eq,
      AddSubgroup.mem_addSubgroupOf]
    have h2 := H.neg_mem (v_le_bound_expr _ _ (congrArg Subtype.val h))
    rw [neg_sub] at h2
    simpa [sub_eq_neg_add] using h2
  have : Finite (S.stabilizer_subgroup_transcendence_setup P ⧸ K) := Finite.of_injective ψ hψ
  have hcard : Nat.card (S.stabilizer_subgroup_transcendence_setup P ⧸ K) ≤ M ^ (S.r + 1) := by
    refine (Nat.card_le_card_of_injective ψ hψ).trans ?_
    rw [Nat.card_eq_fintype_card, Fintype.card_coe, Fintype.card_piFinset]
    simpa using Finset.prod_le_pow_card Finset.univ (fun l => (R l).card) M fun l _ => h_transform_set_2 l
  refine ⟨(M ^ (S.r + 1)).factorial, Nat.factorial_pos _, le_rfl, fun s hs => ?_⟩
  have hdvd : addOrderOf (QuotientAddGroup.mk ⟨s, hs⟩ : S.stabilizer_subgroup_transcendence_setup P ⧸ K) ∣ (M ^ (S.r + 1)).factorial :=
    (addOrderOf_dvd_natCard _).trans (Nat.dvd_factorial Nat.card_pos hcard)
  have h0 := addOrderOf_dvd_iff_nsmul_eq_zero.1 hdvd
  rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf] at h0
  simpa using h0

end valuation_height_bounds_3.derivation_height_main.galois_torsion_and_derivations
