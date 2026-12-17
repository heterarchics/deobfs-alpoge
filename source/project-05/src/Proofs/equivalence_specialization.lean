module
public import Proofs.number_field_frobenius_setup
public import Proofs.algebraic_dependence_embedding

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main.number_field_setup.specialization_equivalence
open NumberField MvPolynomial gluing_data_structure_derivation_height_main
variable (S : number_field_setup) {K L : Type} [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K]
  [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]

private theorem aeval_law_eq_polynomial_eval {A B : Type} [CommRing A] [Algebra S.E A] [CommRing B] [Algebra S.k B] [Algebra S.E B]
    [IsScalarTower S.k S.E B] (f : A →ₐ[S.E] B) (z w : Fin (S.r + 1) → A) (p : MvPolynomial (Fin (S.r + 1) ⊕ Fin (S.r + 1)) S.k) :
    f (aeval (Sum.elim z w) (MvPolynomial.map (algebraMap S.k S.E) p)) =
      aeval (Sum.elim (fun l => f (z l)) fun l => f (w l)) p := by
  have e : (fun s => f (Sum.elim z w s)) = Sum.elim (fun l => f (z l)) fun l => f (w l) := by
    funext s
    cases s <;> rfl
  rw [← tensor_product_transcendence_degree.aeval_alg_hom_commute, aeval_map_algebraMap, e]

theorem nonvanishing_extension_lemma {A : Type} [CommRing A] [Algebra S.E A] (i : A →ₐ[S.E] K) (hi : Function.Injective i)
    (φ : A →ₐ[S.E] L) : ∃ J : AddSubgroup (S.G.pointed_stalk_hom K × S.G.pointed_stalk_hom L),
      (∀ P p, (P, p) ∈ J ↔ ∃ z : Fin (S.r + 1) → A, P.compatibility_condition_extension_data_boundedness (fun l => i (z l)) ∧ p.compatibility_condition_extension_data_boundedness fun l => φ (z l)) ∧
      ∀ c, (S.const K c, S.const L c) ∈ J := by
  let s : Set (S.G.pointed_stalk_hom K × S.G.pointed_stalk_hom L) :=
    {x | ∃ z : Fin (S.r + 1) → A, x.1.compatibility_condition_extension_data_boundedness (fun l => i (z l)) ∧ x.2.compatibility_condition_extension_data_boundedness fun l => φ (z l)}
  have hc : ∀ c, (S.const K c, S.const L c) ∈ s := by
    intro c
    refine ⟨fun l => algebraMap S.E A (c.1.rep l), ?_, ?_⟩
    · have := S.G.base_change_map_ideal_hom_spec S.homogeneous (IsScalarTower.toAlgHom S.k S.E K) (pointed_stalk_hom.representative_satisfies_representative_relation c)
      simpa [number_field_setup.const, AlgHom.commutes] using this
    · have := S.G.base_change_map_ideal_hom_spec S.homogeneous (IsScalarTower.toAlgHom S.k S.E L) (pointed_stalk_hom.representative_satisfies_representative_relation c)
      simpa [number_field_setup.const, AlgHom.commutes] using this
  have hsub : ∀ x ∈ s, ∀ y ∈ s, x - y ∈ s := by
    rintro ⟨P, p⟩ ⟨z, hPz, hpz⟩ ⟨Q, q⟩ ⟨w, h_lies_over, hqw⟩
    obtain ⟨j, l, hjl⟩ := S.G.complete L p q _ _ hpz hqw
    let v : Fin (S.r + 1) → A := fun m => aeval (Sum.elim z w) (MvPolynomial.map (algebraMap S.k S.E) (S.G.law j m))
    have kernel_nonzero : aeval (Sum.elim (fun l => i (z l)) fun l => i (w l)) (S.G.law j l) ≠ 0 := by
      rw [← aeval_law_eq_polynomial_eval]
      intro h0
      apply hjl
      rw [← aeval_law_eq_polynomial_eval, hi (h0.trans (map_zero i).symm), map_zero]
    refine ⟨v, ?_, ?_⟩
    · have := S.G.sound K P Q _ _ hPz h_lies_over j l kernel_nonzero
      simp only [← aeval_law_eq_polynomial_eval] at this
      exact this
    · have := S.G.sound L p q _ _ hpz hqw j l hjl
      simp only [← aeval_law_eq_polynomial_eval] at this
      exact this
  refine ⟨AddSubgroup.ofSub s ⟨_, hc 0⟩ fun x hx y hy => by rw [← sub_eq_add_neg]; exact hsub x hx y hy,
    fun P p => Iff.rfl, hc⟩

private theorem existence_of_congruence_subgroup {P : S.G.pointed_stalk_hom K} {p : S.G.pointed_stalk_hom L} (h : P.structure_equivalence_under_substitution S.E p) :
    ∃ J : AddSubgroup (S.G.pointed_stalk_hom K × S.G.pointed_stalk_hom L), (P, p) ∈ J ∧ (∀ c, (S.const K c, S.const L c) ∈ J) ∧
      ∀ Q q, (Q, q) ∈ J → Q.structure_equivalence_under_substitution S.E q := by
  obtain ⟨b, ξ, x, h_boundedness_2, hpx, -, -, hs⟩ := h.elim_2 S.homogeneous
  obtain ⟨φ, hφ⟩ := tensor_product_transcendence_degree.algebraic_dependence_implies_homomorphism (E := S.E) ξ x hs
  let A := (aeval ξ : MvPolynomial (Fin (S.r + 1)) S.E →ₐ[S.E] K).range
  obtain ⟨J, left_kernel_of_one_minus_eps, hc⟩ := nonvanishing_extension_lemma S A.val Subtype.val_injective φ
  refine ⟨J, (left_kernel_of_one_minus_eps P p).2 ⟨fun l => ⟨ξ l, X l, aeval_X ξ l⟩, h_boundedness_2, ?_⟩, hc, fun Q q hQ => ?_⟩
  · convert hpx using 1
    funext l
    exact hφ l
  · obtain ⟨z, h1, h2⟩ := (left_kernel_of_one_minus_eps Q q).1 hQ
    exact pointed_stalk_hom.eq_of_alg_hom_image A.val Subtype.val_injective φ z h1 h2

theorem specialization_scalar_compatible {P : S.G.pointed_stalk_hom K} {p : S.G.pointed_stalk_hom L} (h : P.structure_equivalence_under_substitution S.E p) (n : ℤ) :
    (n • P).structure_equivalence_under_substitution S.E (n • p) := by
  obtain ⟨J, hP, -, left_kernel_of_one_minus_eps⟩ := existence_of_congruence_subgroup S h
  exact left_kernel_of_one_minus_eps _ _ (J.zsmul_mem hP n)

theorem congruence_add_const {P : S.G.pointed_stalk_hom K} {p : S.G.pointed_stalk_hom L} (h : P.structure_equivalence_under_substitution S.E p) (c : S.G.pointed_stalk_hom S.E) :
    (P + S.const K c).structure_equivalence_under_substitution S.E (p + S.const L c) := by
  obtain ⟨J, hP, hc, left_kernel_of_one_minus_eps⟩ := existence_of_congruence_subgroup S h
  exact left_kernel_of_one_minus_eps _ _ (J.add_mem hP (hc c))

private theorem homogeneous_aeval_vanishing_equivalence {M : Type} [Field M] [Algebra S.k M] [Algebra S.E M] {P : S.G.pointed_stalk_hom M}
    {x y : Fin (S.r + 1) → M} (hx : P.compatibility_condition_extension_data_boundedness x) (hy : P.compatibility_condition_extension_data_boundedness y) {q : MvPolynomial (Fin (S.r + 1)) S.E} {e : ℕ}
    (hq : q.IsHomogeneous e) : aeval x q = 0 ↔ aeval y q = 0 := by
  obtain ⟨u, hu, rfl⟩ := hx.kernel_eq_image_pi_smul hy
  rw [tensor_product_transcendence_degree.aeval_homogeneous_scaling_valuation_subring_evaluation_bounds hq, mul_eq_zero, or_iff_right (pow_ne_zero _ hu)]

theorem equivalence_iff (P : S.G.pointed_stalk_hom K) (δ : S.G.pointed_stalk_hom L) :
    S.vanishing_condition_transcendence_setup (S.frobenius_twisted_vector P) δ ↔ P.structure_equivalence_under_substitution S.E δ := by
  haveI : IsAlgClosed S.E := IsAlgClosure.isAlgClosed S.k
  refine ⟨fun h q e hq h0 => h q e hq fun p hp => hp q e hq h0, fun h_deg_le_delta q e hq h_homogeneous_in_set => h_deg_le_delta q e hq ?_⟩
  obtain ⟨o, ξ, ho, hξ⟩ := pointed_stalk_hom.projective_point_has_nonvanishing_representative S.homogeneous P
  rw [homogeneous_aeval_vanishing_equivalence S (pointed_stalk_hom.representative_satisfies_representative_relation P) hξ hq]
  let I := RingHom.ker (aeval ξ : MvPolynomial (Fin (S.r + 1)) S.E →ₐ[S.E] K)
  have hmem : q ∈ vanishingIdeal S.E (zeroLocus S.E I) := by
    intro x hx
    have hxo : x o = 1 := by
      have := hx (X o - 1) (by simp [I, ho.2.1])
      simpa [sub_eq_zero] using this
    have hρ : ∀ i, aeval x (S.ρ i) = 0 := fun i => by
      have := hx (MvPolynomial.map (algebraMap S.k S.E) (S.ρ i))
        (by simp only [I, RingHom.mem_ker, AlgHom.coe_toRingHom, aeval_map_algebraMap]; exact ho.2.2 i)
      rwa [aeval_map_algebraMap] at this
    obtain ⟨p, hp⟩ := pointed_stalk_hom.common_zero_gives_projective_point S.homogeneous hρ ⟨o, ho.1, by rw [hxo]; exact one_ne_zero⟩
    have hPp : P.structure_equivalence_under_substitution S.E p :=
      (pointed_stalk_hom.base_change_iff_aeval_vanishing hξ hp ho.2.1 hxo).2 fun q' hq' => hx q' hq'
    exact (homogeneous_aeval_vanishing_equivalence S (pointed_stalk_hom.representative_satisfies_representative_relation p) hp hq).1 (h_homogeneous_in_set p hPp)
  rw [vanishingIdeal_zeroLocus_eq_radical] at hmem
  obtain ⟨n, hn⟩ := hmem
  have : (aeval ξ q) ^ n = 0 := by
    rw [← map_pow]
    exact hn
  exact IsReduced.eq_zero _ ⟨n, this⟩

theorem exists_base_change_polynomial (P : S.G.pointed_stalk_hom K) : ∃ (K₀ : IntermediateField S.E K) (P₀ : S.G.pointed_stalk_hom K₀),
    S.is_denominator P₀ ∧ S.G.map S.homogeneous (K₀.val.restrictScalars S.k) P₀ = P := by
  obtain ⟨o, ξ, ho, hP⟩ := pointed_stalk_hom.projective_point_has_nonvanishing_representative S.homogeneous P
  let K₀ := IntermediateField.adjoin S.E (Set.range ξ)
  let poly_family : Fin (S.r + 1) → K₀ := fun l => ⟨ξ l, IntermediateField.subset_adjoin _ _ ⟨l, rfl⟩⟩
  have h_basic_proj : S.ω.base_point_condition o poly_family := by
    refine ⟨ho.1, Subtype.ext ho.2.1, fun i => Subtype.val_injective ?_⟩
    have := tensor_product_transcendence_degree.aeval_alg_hom_commute (K₀.val.restrictScalars S.k) poly_family (S.ρ i)
    exact this.symm.trans (ho.2.2 i)
  obtain ⟨P₀, hP₀⟩ := pointed_stalk_hom.common_zero_gives_projective_point (ω := S.ω) S.homogeneous h_basic_proj.2.2 ⟨o, ho.1, by rw [h_basic_proj.2.1]; exact one_ne_zero⟩
  refine ⟨K₀, P₀, ⟨o, poly_family, h_basic_proj, hP₀, ?_⟩, pointed_stalk_hom.compatibility_condition_extension_data_boundedness.ext (S.G.base_change_map_ideal_hom_spec S.homogeneous _ hP₀) hP⟩
  apply IntermediateField.lift_injective
  rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, ← Set.range_comp]
  rfl

theorem is_denominator.adjoin_theta_is_top {P : S.G.pointed_stalk_hom K} (h : S.is_denominator P) {ξ : Fin (S.r + 1) → K} (hξ : P.compatibility_condition_extension_data_boundedness ξ) :
    IntermediateField.adjoin S.E (Set.range ξ) = ⊤ := by
  obtain ⟨o, η, ho, hη, htop⟩ := h
  obtain ⟨u, hu, h_ball_subset⟩ := hξ.kernel_eq_image_pi_smul hη
  have hu' : u = (ξ o)⁻¹ := by
    have := congrFun h_ball_subset o
    simp only [ho.2.1, Pi.smul_apply, smul_eq_mul] at this
    exact eq_inv_of_mul_eq_one_left this.symm
  rw [eq_top_iff, ← htop, IntermediateField.adjoin_le_iff]
  rintro _ ⟨l, rfl⟩
  rw [h_ball_subset, Pi.smul_apply, smul_eq_mul, hu']
  exact mul_mem (inv_mem (IntermediateField.subset_adjoin _ _ ⟨o, rfl⟩))
    (IntermediateField.subset_adjoin _ _ ⟨l, rfl⟩)

theorem degree_invariant_under_map (f : K →ₐ[S.E] L) (P : S.G.pointed_stalk_hom K) :
    S.frobenius_twisted_vector (S.G.map S.homogeneous (f.restrictScalars S.k) P) = S.frobenius_twisted_vector P := by
  have h1 : P.structure_equivalence_under_substitution S.E (S.G.map S.homogeneous (f.restrictScalars S.k) P) :=
    pointed_stalk_hom.eq_of_alg_hom_image (AlgHom.id S.E K) Function.injective_id f P.1.rep (pointed_stalk_hom.representative_satisfies_representative_relation P)
      (S.G.base_change_map_ideal_hom_spec S.homogeneous _ (pointed_stalk_hom.representative_satisfies_representative_relation P))
  have h2 : (S.G.map S.homogeneous (f.restrictScalars S.k) P).structure_equivalence_under_substitution S.E P :=
    pointed_stalk_hom.eq_of_alg_hom_image f f.toRingHom.injective (AlgHom.id S.E K) P.1.rep
      (S.G.base_change_map_ideal_hom_spec S.homogeneous _ (pointed_stalk_hom.representative_satisfies_representative_relation P)) (pointed_stalk_hom.representative_satisfies_representative_relation P)
  ext p
  exact ⟨fun h => h1.trans h, fun h => h2.trans h⟩

theorem is_denominator.alg_hom_eq_of_X_and_C_agree {P : S.G.pointed_stalk_hom K} (h : S.is_denominator P) {f g : K →ₐ[S.E] L}
    (hfg : S.G.map S.homogeneous (f.restrictScalars S.k) P = S.G.map S.homogeneous (g.restrictScalars S.k) P) :
    f = g := by
  obtain ⟨o, ξ, ho, hξ, htop⟩ := h
  have h1 := S.G.base_change_map_ideal_hom_spec S.homogeneous (f.restrictScalars S.k) hξ
  have h2 := S.G.base_change_map_ideal_hom_spec S.homogeneous (g.restrictScalars S.k) hξ
  rw [hfg] at h1
  obtain ⟨u, -, he⟩ := h1.kernel_eq_image_pi_smul h2
  have hu : u = 1 := by
    have := congrFun he o
    simp only [ho.2.1, map_one, Pi.smul_apply, smul_eq_mul, mul_one] at this
    exact this.symm
  have fg_agree_on_seq : ∀ l, f (ξ l) = g (ξ l) := fun l => by
    have := congrFun he l
    simp only [hu, one_smul] at this
    exact this.symm
  have hle : Algebra.adjoin S.E (Set.range ξ) ≤ AlgHom.equalizer f g :=
    Algebra.adjoin_le fun x hx => by obtain ⟨l, rfl⟩ := hx; exact fg_agree_on_seq l
  ext z
  have hz : z ∈ IntermediateField.adjoin S.E (Set.range ξ) := htop ▸ IntermediateField.mem_top
  obtain ⟨a, ha, b, hb, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 hz
  rw [map_div₀, map_div₀, (hle ha : f a = g a), (hle hb : f b = g b)]

theorem is_denominator.algebra_adjoin_extension {P : S.G.pointed_stalk_hom K} (h : S.is_denominator P) {Q : S.G.pointed_stalk_hom L} (hPQ : P.structure_equivalence_under_substitution S.E Q)
    (hQP : Q.structure_equivalence_under_substitution S.E P) : ∃ f : K →ₐ[S.E] L, S.G.map S.homogeneous (f.restrictScalars S.k) P = Q := by
  obtain ⟨o, ξ, ho, hξ, htop⟩ := h
  have hy0 : Q.1.rep o ≠ 0 := hQP.ne_zero_of_equiv (pointed_stalk_hom.representative_satisfies_representative_relation Q) hξ (by rw [ho.2.1]; exact one_ne_zero)
  let y := (Q.1.rep o)⁻¹ • Q.1.rep
  have q_in_witt_ideal : Q.compatibility_condition_extension_data_boundedness y := (pointed_stalk_hom.representative_satisfies_representative_relation Q).smul (inv_ne_zero hy0)
  have hyo : y o = 1 := by simp [y, hy0]
  have h1 := (pointed_stalk_hom.base_change_iff_aeval_vanishing hξ q_in_witt_ideal ho.2.1 hyo).1 hPQ
  have h2 := (pointed_stalk_hom.base_change_iff_aeval_vanishing q_in_witt_ideal hξ hyo ho.2.1).1 hQP
  obtain ⟨φ, hφ⟩ := tensor_product_transcendence_degree.algebraic_dependence_implies_homomorphism (E := S.E) ξ y h1
  let T := (aeval ξ : MvPolynomial (Fin (S.r + 1)) S.E →ₐ[S.E] K).range
  let gen : Fin (S.r + 1) → T := fun l => ⟨ξ l, X l, aeval_X ξ l⟩
  have hinj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨a, q, hq⟩ ha
    have main_conjunction_third_group_holds : (⟨a, q, hq⟩ : T) = aeval gen q :=
      Subtype.ext (hq.symm.trans (tensor_product_transcendence_degree.aeval_alg_hom_commute T.val gen q))
    rw [main_conjunction_third_group_holds, ← tensor_product_transcendence_degree.aeval_alg_hom_commute] at ha
    have hy : (fun l => φ (gen l)) = y := funext hφ
    have hq : aeval y q = 0 := by rw [← hy]; exact ha
    rw [main_conjunction_third_group_holds]
    exact Subtype.ext ((tensor_product_transcendence_degree.aeval_alg_hom_commute T.val gen q).symm.trans (h2 q hq))
  haveI : IsFractionRing T K := IsFractionRing.of_field T K fun z => by
    have hz : z ∈ IntermediateField.adjoin S.E (Set.range ξ) := htop ▸ IntermediateField.mem_top
    obtain ⟨a, ha, b, hb, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 hz
    rw [Algebra.adjoin_range_eq_range_aeval] at ha hb
    exact ⟨⟨a, ha⟩, ⟨b, hb⟩, rfl⟩
  refine ⟨IsFractionRing.liftAlgHom (K := K) hinj, pointed_stalk_hom.compatibility_condition_extension_data_boundedness.ext (S.G.base_change_map_ideal_hom_spec S.homogeneous _ hξ) ?_⟩
  convert q_in_witt_ideal using 1
  funext l
  exact (IsFractionRing.lift_algebraMap hinj (gen l)).trans (hφ l)

end valuation_height_bounds_4.derivation_height_main.number_field_setup.specialization_equivalence
