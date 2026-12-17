import Proofs.definable_valuation_fields
set_option autoImplicit false

noncomputable section

open MvPolynomial

namespace derivation_frame_existence

namespace gl_lift_valuation_orbits

theorem gen {A B : Type} [CommRing A] [CommRing B] {t : Finset A} (ht : Algebra.adjoin ℤ (t : Set A) = ⊤)
    (f : A →+* B) (S : Subring B) (h : ∀ x ∈ t, f x ∈ S) (a : A) : f a ∈ S := by
  have m : a ∈ Algebra.adjoin ℤ (t : Set A) := by rw [ht]; exact Algebra.mem_top
  induction m using Algebra.adjoin_induction with
  | mem x hx => exact h x hx
  | algebraMap r => rw [eq_intCast (algebraMap ℤ A) r, map_intCast]; exact intCast_mem S r
  | add x y _ _ hx hy => rw [map_add]; exact S.add_mem hx hy
  | mul x y _ _ hx hy => rw [map_mul]; exact S.mul_mem hx hy

theorem alg_closure_surj_onto_alg_elem {A K : Type} [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [Field K] [Algebra A K]
    [IsFractionRing A K] (x : K) (h : ∀ O : ValuationSubring K, (∀ a, algebraMap A K a ∈ O) → x ∈ O) :
    ∃ a, algebraMap A K a = x := by
  have h1 : x ∈ (integralClosure (Subring.closure (Set.range (algebraMap A K))) K).toSubring := by
    rw [← iInf_valuationSubring_superset, Subring.mem_iInf]
    exact fun V => h V.1 fun a => V.2 ⟨a, rfl⟩
  let φ : A →+* Subring.closure (Set.range (algebraMap A K)) :=
    (algebraMap A K).codRestrict _ fun a => Subring.subset_closure ⟨a, rfl⟩
  have hs : Function.Surjective φ := by
    rintro ⟨y, hy⟩
    have le : Subring.closure (Set.range (algebraMap A K)) ≤ (algebraMap A K).range :=
      Subring.closure_le.2 (by rintro _ ⟨a, rfl⟩; exact ⟨a, rfl⟩)
    obtain ⟨a, rfl⟩ := le hy
    exact ⟨a, rfl⟩
  have h2 : IsIntegral (Subring.closure (Set.range (algebraMap A K))) x := h1
  obtain ⟨p, pm, perm_cond_apply⟩ := h2
  obtain ⟨q, rfl, -, int_to_mv_polynomial_map⟩ := Polynomial.lifts_and_natDegree_eq_and_monic
    ((Polynomial.mem_lifts p).2 (Polynomial.map_surjective φ hs p)) pm
  have e : (algebraMap (Subring.closure (Set.range (algebraMap A K))) K).comp φ = algebraMap A K :=
    RingHom.ext fun _ => rfl
  rw [Polynomial.eval₂_map, e] at perm_cond_apply
  exact IsIntegrallyClosed.algebraMap_eq_of_integral ⟨q, int_to_mv_polynomial_map, perm_cond_apply⟩

theorem lift {A K : Type} [CommRing A] [Field K] [Algebra A K] {n : ℕ} (inj : Function.Injective (algebraMap A K))
    (γ : GL (Fin n) K) (h : ∀ i j, ∃ a, algebraMap A K a = γ.val i j)
    (h' : ∀ i j, ∃ a, algebraMap A K a = (γ⁻¹).val i j) : ∃ g : GL (Fin n) A, g.val.map (algebraMap A K) = γ.val := by
  choose M hM using h
  choose M' hM' using h'
  have e1 : (Matrix.of M).map (algebraMap A K) = γ.val := Matrix.ext hM
  have e2 : (Matrix.of M').map (algebraMap A K) = (γ⁻¹).val := Matrix.ext hM'
  have sigma_fst_is_nat_fn : ∀ N N' : Matrix (Fin n) (Fin n) A, N.map (algebraMap A K) = N'.map (algebraMap A K) → N = N' :=
    fun N N' e => Matrix.ext fun i j => inj (congrFun (congrFun e i) j)
  refine ⟨⟨Matrix.of M, Matrix.of M', sigma_fst_is_nat_fn _ _ ?_, sigma_fst_is_nat_fn _ _ ?_⟩, e1⟩
  · rw [Matrix.map_mul, e1, e2, Matrix.map_one _ (map_zero _) (map_one _)]
    exact Units.mul_inv γ
  · rw [Matrix.map_mul, e1, e2, Matrix.map_one _ (map_zero _) (map_one _)]
    exact Units.inv_mul γ

theorem from_avg (pointwise_subset_of_family_eq : subst_operational_identities) (perm_cond_apply : finite_homogeneous_substitution_property_derivation_frame_existence_3) (multi_index_sub_add_single : property_from_finitely_generated_over_q) (sh : adelic_transcendence_setup) (iterated_power_tower_bounded_height_finiteness : finite_orbit_representatives) (n d : ℕ) (hd : 3 ≤ d)
    (A K Ω : Type) [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [amf_construction : Algebra.FiniteType ℤ A] [Field K]
    [CharZero K] [Algebra A K] [IsFractionRing A K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω] :
    ∃ T : Finset (MvPolynomial (Fin n) A), ∀ F : MvPolynomial (Fin n) A, F.IsHomogeneous d →
      nondegenerate_polynomial F → ∃ F₀ ∈ T, ∃ g : GL (Fin n) A, F = subst g.val F₀ := by
  classical
  obtain ⟨t, ht⟩ := amf_construction.out
  have inj := IsFractionRing.injective A K
  haveI : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  haveI : IsAlgClosed Ω := IsAlgClosure.isAlgClosed K
  have fg : (⊤ : IntermediateField ℚ K).FG := by
    refine ⟨t.image (algebraMap A K), top_le_iff.1 fun x _ => ?_⟩
    obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective A x
    have m : ∀ c, algebraMap A K c ∈ IntermediateField.adjoin ℚ ((t.image (algebraMap A K) : Finset K) : Set K) :=
      gen ht (algebraMap A K)
        (IntermediateField.adjoin ℚ ((t.image (algebraMap A K) : Finset K) : Set K)).toSubfield.toSubring
        fun y hy => IntermediateField.subset_adjoin _ _ (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hy))
    exact div_mem (m a) (m b)
  have good : ∀ F : MvPolynomial (Fin n) A, nondegenerate_polynomial F → ∀ O : ValuationSubring K,
      (∀ a, algebraMap A K a ∈ O) → ramification_condition_ramification_uniformization O (map (algebraMap A K) F) := by
    intro F hF O h
    let ψ : A →+* O := (algebraMap A K).codRestrict O h
    have e : O.subtype.comp ψ = algebraMap A K := RingHom.ext fun _ => rfl
    exact ⟨map ψ F, by rw [map_map, e], ((pointwise_subset_of_family_eq n A F).2.2.2.2.2.1 _ ψ).2.2.2.2 hF⟩
  obtain ⟨ι, hι⟩ : ∃ ι : A →+* Ω, (algebraMap K Ω).comp (algebraMap A K) = ι := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ := perm_cond_apply n d hd Ω (t.image ι)
  have cls : ∀ F : MvPolynomial (Fin n) A, F.IsHomogeneous d → nondegenerate_polynomial F →
      ∃ g : GL (Fin n) Ω, subst g.val (map ι F) ∈ s := by
    intro F h1 h2
    let φ : A →+* Subring.closure ((t.image ι : Finset Ω) : Set Ω) := ι.codRestrict _
      (gen ht ι _ fun y hy => Subring.subset_closure (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hy)))
    have e : (Subring.subtype _).comp φ = ι := RingHom.ext fun _ => rfl
    obtain ⟨g, hg⟩ := hs (map φ F) (h1.map φ) (((pointwise_subset_of_family_eq n A F).2.2.2.2.2.1 _ φ).2.2.2.2 h2)
    rw [map_map, e] at hg
    exact ⟨g, hg⟩
  have key : ∀ G : MvPolynomial (Fin n) Ω, ∃ u : Set (MvPolynomial (Fin n) A), u.Finite ∧
      ∀ F : MvPolynomial (Fin n) A, F.IsHomogeneous d → nondegenerate_polynomial F → ∀ g : GL (Fin n) Ω,
        subst g.val (map ι F) = G → ∃ F₀ ∈ u, ∃ g : GL (Fin n) A, F = subst g.val F₀ := by
    intro G
    obtain ⟨u, u1, primrec_snd_unpair, witt_vector_generator_root_height_bounds_3_2⟩ := iterated_power_tower_bounded_height_finiteness n d K Ω (algebraMap A K '' (t : Set A)) (map (algebraMap A K) ''
      {F : MvPolynomial (Fin n) A | F.IsHomogeneous d ∧ nondegenerate_polynomial F ∧
        ∃ g : GL (Fin n) Ω, subst g.val (map ι F) = G}) hd (multi_index_sub_add_single K fg) (t.finite_toSet.image _)
      (by
        rintro _ ⟨F, ⟨h1, h2, -⟩, rfl⟩
        exact ⟨h1.map _, fun O h => good F h2 O (gen ht _ O.toSubring fun y hy => h ⟨y, hy, rfl⟩)⟩)
      (by
        rintro _ ⟨F, ⟨-, -, g, hg⟩, rfl⟩ _ ⟨F', ⟨-, -, g', hg'⟩, rfl⟩
        refine ⟨g * g'⁻¹, ?_⟩
        rw [map_map, map_map, hι, Units.val_mul, ← (pointwise_subset_of_family_eq n Ω (map ι F)).2.1, hg, ← hg', (pointwise_subset_of_family_eq n Ω (map ι F')).2.1,
          Units.mul_inv, (pointwise_subset_of_family_eq n Ω (map ι F')).1])
    refine ⟨_, primrec_snd_unpair.preimage (map_injective (algebraMap A K) inj).injOn, fun F h1 h2 g hg => ?_⟩
    obtain ⟨F₀, m, γ, e⟩ := witt_vector_generator_root_height_bounds_3_2 _ ⟨F, ⟨h1, h2, g, hg⟩, rfl⟩
    obtain ⟨F₁, ⟨nat_index_eq, pair_two_eq_add, -⟩, rfl⟩ := u1 m
    have hγ : ∀ i j (O : ValuationSubring K), (∀ a, algebraMap A K a ∈ O) → γ.val i j ∈ O ∧ (γ⁻¹).val i j ∈ O :=
      fun i j O h => sh n d K O _ γ hd (nat_index_eq.map _) (good F₁ pair_two_eq_add O h) (by rw [← e]; exact good F h2 O h) i j
    obtain ⟨g₀, e1⟩ := lift inj γ (fun i j => alg_closure_surj_onto_alg_elem _ fun O h => (hγ i j O h).1)
      fun i j => alg_closure_surj_onto_alg_elem _ fun O h => (hγ i j O h).2
    refine ⟨F₁, m, g₀, map_injective (algebraMap A K) inj ?_⟩
    rw [((pointwise_subset_of_family_eq n A F₁).2.2.2.2.2.1 K (algebraMap A K)).1, e1]
    exact e
  choose u u1 primrec_snd_unpair using key
  refine ⟨(s.finite_toSet.biUnion fun G _ => u1 G).toFinset, fun F h1 h2 => ?_⟩
  obtain ⟨g, hg⟩ := cls F h1 h2
  obtain ⟨F₀, m, r⟩ := primrec_snd_unpair _ F h1 h2 g rfl
  exact ⟨F₀, (Set.Finite.mem_toFinset _).2 (Set.mem_biUnion (Finset.mem_coe.2 hg) m), r⟩

end gl_lift_valuation_orbits

theorem finite_orbit_homogeneous_forms_implication : subst_operational_identities → finite_homogeneous_substitution_property_derivation_frame_existence_3 → property_from_finitely_generated_over_q → adelic_transcendence_setup → finite_orbit_representatives → field_galois_approximation.bounded_generation :=
  fun pointwise_subset_of_family_eq perm_cond_apply multi_index_sub_add_single sh iterated_power_tower_bounded_height_finiteness n d hd A _ _ _ _ _ =>
    gl_lift_valuation_orbits.from_avg pointwise_subset_of_family_eq perm_cond_apply multi_index_sub_add_single sh iterated_power_tower_bounded_height_finiteness n d hd A (FractionRing A) (AlgebraicClosure (FractionRing A))

end derivation_frame_existence
