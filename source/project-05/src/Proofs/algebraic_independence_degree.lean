module
public import Proofs.derivation_height_nonvanishing
public import Proofs.galois_fixed_field_member
public import Proofs.galois_valuation_approximation_3
public import Proofs.algebraic_dependence_transfer_2
public import Proofs.poly_coefficient_norms
public import Proofs.fast_growing_iterate_bounds

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main.bounded_dependence_approximation
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding

private theorem linear_growth_lower_bound {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (b : ℕ) : 3 * b + 1 ≤ G b := by
  have h1 := hG.2 b
  have h2 : (b + 2) ^ 2 ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  nlinarith

private theorem galois_invariance_of {g : ℕ} {σ F F' : Type} [CommRing F] [CommRing F'] (f : F →+* F') {t : σ → F}
    (h : bounded_algebraic_dependence g t) : bounded_algebraic_dependence g fun i => f (t i) := by
  obtain ⟨H, h_alg_indep_apply, h_second_component_16, hH⟩ := h
  refine ⟨H, h_alg_indep_apply, h_second_component_16, ?_⟩
  have h1 := AlgHom.congr_fun (MvPolynomial.comp_aeval (R := ℤ) t f.toIntAlgHom) H
  rw [AlgHom.comp_apply, hH, map_zero] at h1
  simpa using h1.symm

private theorem approx_bound_unit_implies {g : ℕ} {τ K : Type} [CommRing K] {y : τ → K} {x : K}
    (h : bounded_algebraic_dependence g fun _ : Unit => x) : bounded_dependence_with_constant g y x := by
  obtain ⟨H, h_alg_indep_apply, h_second_component_16, hH⟩ := h
  refine ⟨rename (fun _ : Unit => (none : Option τ)) H, fun h0 => h_alg_indep_apply ?_,
    (bounded_poly_closure_properties_holds Unit (Option τ) g g H H).2.2.2.2.2.2.2.2.2.1 h_second_component_16 _, ?_⟩
  · exact rename_injective _ (fun a b _ => Subsingleton.elim a b) (h0.trans (map_zero _).symm)
  · rw [aeval_rename]
    exact hH

private theorem is_algebraic_extension_field {Ω : Type} [Field Ω] [Algebra ℚ Ω] {F F' : IntermediateField ℚ Ω} (h : F ≤ F')
    {x : Ω} (hx : IsAlgebraic F x) : IsAlgebraic F' x :=
  IsAlgebraic.tower_top_of_subalgebra_le (IntermediateField.toSubalgebra_le_toSubalgebra.2 h) hx

private theorem weighted_homogeneous_component_preserves_degree {σ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (hP : bounded_height_number_field_structure g P)
    (w : σ → ℕ) (k : ℕ) : bounded_height_number_field_structure g (weightedHomogeneousComponent w k P) := by
  classical
  have hsub : (weightedHomogeneousComponent w k P).support ⊆ P.support := by
    intro d hd
    rw [mem_support_iff, coeff_weightedHomogeneousComponent] at hd
    rw [mem_support_iff]
    split_ifs at hd
    · exact hd
    · exact absurd rfl hd
  refine ⟨(totalDegree_le_of_support_subset hsub).trans hP.1, le_trans ?_ hP.2⟩
  calc ∑ a ∈ (weightedHomogeneousComponent w k P).support, ((weightedHomogeneousComponent w k P).coeff a).natAbs
      ≤ ∑ a ∈ (weightedHomogeneousComponent w k P).support, (P.coeff a).natAbs :=
        Finset.sum_le_sum fun a _ => by rw [coeff_weightedHomogeneousComponent]; split_ifs <;> simp
    _ ≤ _ := Finset.sum_le_sum_of_subset hsub

private def left_weight_one (σ κ : Type) : σ ⊕ κ → ℕ := Sum.elim (fun _ => 1) fun _ => 0

private theorem decompose_bounded_degree_polynomial {σ κ : Type} {D : ℕ} {P : MvPolynomial (σ ⊕ κ) ℤ}
    (hP : P.totalDegree ≤ D) :
    ∑ k ∈ Finset.range (D + 1), weightedHomogeneousComponent (left_weight_one σ κ) k P = P := by
  classical
  ext d
  rw [coeff_sum]
  simp only [coeff_weightedHomogeneousComponent]
  rw [Finset.sum_ite_eq]
  split_ifs with hd
  · rfl
  · symm
    by_contra h0
    apply hd
    rw [Finset.mem_range, Nat.lt_succ_iff]
    refine le_trans ?_ (le_trans (le_totalDegree (mem_support_iff.2 h0)) hP)
    rw [Finsupp.weight_apply]
    refine Finsupp.sum_le_sum fun i _ => ?_
    cases i <;> simp [left_weight_one]

private theorem exists_weighted_homogeneous_agreeing_polynomial {σ κ : Type} (o : σ) {g : ℕ} {P : MvPolynomial (σ ⊕ κ) ℤ} (hP : bounded_height_number_field_structure g P) :
    ∃ Q : MvPolynomial (σ ⊕ κ) ℤ, bounded_height_number_field_structure (3 * g + 1) Q ∧ IsWeightedHomogeneous (left_weight_one σ κ) Q g ∧
      ∀ (R : Type) [CommRing R] (x : σ ⊕ κ → R), x (Sum.inl o) = 1 → aeval x Q = aeval x P := by
  classical
  have hL := bounded_poly_closure_properties_holds (σ ⊕ κ) (σ ⊕ κ) g g P P
  refine ⟨∑ k ∈ Finset.range (g + 1), X (Sum.inl o) ^ (g - k) * weightedHomogeneousComponent (left_weight_one σ κ) k P,
    ?_, ?_, ?_⟩
  · have log_height_bound : ∀ k ∈ Finset.range (g + 1), bounded_height_number_field_structure (2 * g)
        (X (Sum.inl o) ^ (g - k) * weightedHomogeneousComponent (left_weight_one σ κ) k P) := by
      intro k _
      have hX := (bounded_poly_closure_properties_holds (σ ⊕ κ) (σ ⊕ κ) 1 1 (X (Sum.inl o)) (X (Sum.inl o))).2.2.2.2.2.2.2.1
        ((bounded_poly_closure_properties_holds (σ ⊕ κ) (σ ⊕ κ) 1 1 0 0).2.2.1 (Sum.inl o)) (g - k)
      have hm := (bounded_poly_closure_properties_holds (σ ⊕ κ) (σ ⊕ κ) ((g - k) * 1) g (X (Sum.inl o) ^ (g - k))
        (weightedHomogeneousComponent (left_weight_one σ κ) k P)).2.2.2.2.2.2.1 hX
        (weighted_homogeneous_component_preserves_degree hP _ k)
      exact hm.mono (by omega)
    have hs := ((bounded_poly_closure_properties_holds (σ ⊕ κ) ℕ (2 * g) (2 * g) P P).2.2.2.2.2.2.2.2.2.2.2.2.1
      (Finset.range (g + 1))
      (fun k => X (Sum.inl o) ^ (g - k) * weightedHomogeneousComponent (left_weight_one σ κ) k P)
      log_height_bound).1
    rw [Finset.card_range] at hs
    exact hs.mono (by omega)
  · refine IsWeightedHomogeneous.sum _ _ _ fun k hk => ?_
    have hk' : k ≤ g := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    have h1 := ((isWeightedHomogeneous_X ℤ (left_weight_one σ κ) (Sum.inl o)).pow (g - k)).mul
      (weightedHomogeneousComponent_isWeightedHomogeneous (w := left_weight_one σ κ) k P)
    convert h1 using 1
    simp [left_weight_one]
    omega
  · intro R _ x hx
    have total_coeff_degree : P.totalDegree ≤ g := hP.1
    conv_rhs => rw [← decompose_bounded_degree_polynomial total_coeff_degree]
    simp [map_sum, hx]

private theorem weighted_to_homogeneous_under_substitution {σ κ R : Type} [CommRing R] {n : ℕ}
    {φ : MvPolynomial (σ ⊕ κ) ℤ} (hφ : IsWeightedHomogeneous (left_weight_one σ κ) φ n) (c : κ → R) :
    (aeval (Sum.elim X fun i => C (c i)) φ : MvPolynomial σ R).IsHomogeneous n := by
  classical
  rw [φ.as_sum, map_sum]
  refine IsHomogeneous.sum _ _ _ fun d hd => ?_
  rw [aeval_monomial]
  have hw : Finsupp.weight (left_weight_one σ κ) d = n := hφ (mem_support_iff.1 hd)
  have H_product_rule : IsHomogeneous
      (d.prod fun i k => (Sum.elim X (fun i => C (c i)) i : MvPolynomial σ R) ^ k) n := by
    rw [← hw, Finsupp.prod, Finsupp.weight_apply, Finsupp.sum]
    refine IsHomogeneous.prod _ _ _ fun i _ => ?_
    cases i with
    | inl j => simpa [left_weight_one] using (isHomogeneous_X R j).pow (d (Sum.inl j))
    | inr j => simpa [left_weight_one] using (isHomogeneous_C σ (c j)).pow (d (Sum.inr j))
  have hC : IsHomogeneous (algebraMap ℤ (MvPolynomial σ R) (φ.coeff d)) 0 := by
    rw [eq_intCast, ← map_intCast (C : R →+* MvPolynomial σ R)]
    exact isHomogeneous_C σ _
  simpa using hC.mul H_product_rule

theorem main_parametrization_theorem_bounded_dependence_approximation {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (hT : derivation_height_bounds G) (h_param_scheme : polynomial_characterization_of_relation G) (S : number_field_setup)
    {g m : ℕ} (hgm : g ≤ m) (hr : S.r + 1 ≤ g) {K₀ : Type} [Field K₀] [Algebra S.k K₀] [Algebra S.E K₀]
    {Z : S.G.pointed_stalk_hom K₀} {orthogonal_pair_l : Fin (S.r + 1)} {ζ : Fin (S.r + 1) → K₀}
    {T₀ : Finset (Fin (S.r + 1))} (morphism_evaluation_at_points : S.good_tuple_condition_transcendence_setup g Z orthogonal_pair_l ζ T₀) (Ω : Type) [Field Ω] [CharZero Ω]
    [IsAlgClosed Ω] [Algebra S.k Ω] [Algebra S.E Ω] [IsScalarTower S.k S.E Ω] [Algebra K₀ Ω]
    [IsScalarTower S.E K₀ Ω] {Ψ : S.G.pointed_stalk_hom Ω} {o' : Fin (S.r + 1)}
    {y : Fin (S.r + 1) → Ω} (hy : S.ω.base_point_condition o' y) (hΨ : Ψ.compatibility_condition_extension_data_boundedness y)
    (unique_derivation_implies_homogeneous_irreducibility : ∀ l, bounded_dependence_with_constant m (fun t : T₀ => algebraMap K₀ Ω (ζ t)) (y l))
    (hfix : ∀ σ : Ω ≃ₐ[S.E] Ω, (∀ l, σ (algebraMap K₀ Ω (ζ l)) = algebraMap K₀ Ω (ζ l)) →
      S.G.map S.homogeneous ((σ : Ω →ₐ[S.E] Ω).restrictScalars S.k) Ψ = Ψ) :
    ∃ (κ : Type) (_ : Fintype κ) (c : κ → S.E) (d : ℕ) (A : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1) ⊕ κ) ℤ),
      Fintype.card κ ≤ G^[6] m ∧ (∀ i, bounded_algebraic_dependence (G^[6] m) fun _ : Unit => c i) ∧
      (∀ l, bounded_height_number_field_structure (G^[6] m) (A l)) ∧
      (∀ l, (aeval (Sum.elim X fun i => C (c i)) (A l) : MvPolynomial (Fin (S.r + 1)) S.E).IsHomogeneous d) ∧
      Ψ.compatibility_condition_extension_data_boundedness fun l => aeval (Sum.elim (fun j => algebraMap K₀ Ω (ζ j)) fun i => algebraMap S.E Ω (c i)) (A l) := by
  classical
  have : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  have : Algebra.IsAlgebraic ℚ S.E := Algebra.IsAlgebraic.trans ℚ S.k S.E
  have : IsAlgClosed S.E := IsAlgClosure.isAlgClosed S.k
  have hL := growth_hierarchy_axioms_holds G hG
  have hle : ∀ i j, i ≤ j → G^[i] m ≤ G^[j] m := fun i j h => hL.2.2.2.1 i j m m h le_rfl
  have hm1 : m ≤ G m := (hL.1 m).le
  have hr : S.r + 1 ≤ m := hr.trans hgm
  set ξ : Fin (S.r + 1) → Ω := fun l => algebraMap K₀ Ω (ζ l) with hξ
  set xi_as_map : T₀ → Ω := fun t => ξ t with h_mem_t
  have h_inr_eq_one : ξ orthogonal_pair_l = 1 := by simp [ξ, morphism_evaluation_at_points.1.2.1]
  have hind : AlgebraicIndependent S.E xi_as_map :=
    morphism_evaluation_at_points.2.2.1.map' (f := IsScalarTower.toAlgHom S.E K₀ Ω) (algebraMap K₀ Ω).injective
  have linear_indep_lifts : AlgebraicIndependent ℚ xi_as_map := (S.alg_indep_over_E_iff_Q xi_as_map).1 hind
  have h_choose_12 : ∀ l, bounded_dependence_with_constant g xi_as_map (ξ l) := fun l => by
    have e : (fun o : Option T₀ => o.elim (ξ l) xi_as_map) =
        fun o => algebraMap K₀ Ω (o.elim (ζ l) fun t : T₀ => ζ t) := by
      funext o
      cases o <;> rfl
    change bounded_algebraic_dependence g _
    rw [e]
    exact galois_invariance_of _ (morphism_evaluation_at_points.2.2.2 l)
  have h_is_alg_adjoin : ∀ l, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range xi_as_map)) (y l) := fun l =>
    step_unconditional_bound_a.approximant_is_algebraic linear_indep_lifts (unique_derivation_implies_homogeneous_irreducibility l)
  have fixes_y : ∀ σ : Ω ≃ₐ[S.E] Ω, (∀ l, σ (ξ l) = ξ l) → ∀ l, σ (y l) = y l := by
    intro σ hσ l
    have h1 := S.G.base_change_map_ideal_hom_spec S.homogeneous ((σ : Ω →ₐ[S.E] Ω).restrictScalars S.k) hΨ
    rw [hfix σ hσ] at h1
    have h2 := galois_valuation_approximation_2.evaluation_vector_unique_at_one hΨ h1 hy.2.1 (by simp [hy.2.1])
    exact (congrFun h2 l).symm
  set epsilon_fn : S.E ⊕ Fin (S.r + 1) → Ω := Sum.elim (fun e => algebraMap S.E Ω e) ξ with pow_in_set
  have h_delta_bound_13 : IntermediateField.adjoin ℚ (Set.range xi_as_map) ≤ gen epsilon_fn :=
    IntermediateField.adjoin_le_iff.2 (by
      rintro _ ⟨t, rfl⟩
      exact IntermediateField.subset_adjoin _ _ ⟨Sum.inr t, rfl⟩)
  have h_t2_in_e : ∀ l, y l ∈ gen epsilon_fn := fun l =>
    galois_valuation_approximation_2.galois_fixed_field_membership_galois_valuation_approximation_3 (k := S.E) epsilon_fn
      (fun c => IntermediateField.subset_adjoin _ _ ⟨Sum.inl c, rfl⟩) (y l)
      (is_algebraic_extension_field h_delta_bound_13 (h_is_alg_adjoin l)) (fun σ hσ => fixes_y σ (fun j => hσ (Sum.inr j)) l)
  have hcard : Fintype.card (Fin (S.r + 1) ⊕ Fin (S.r + 1)) + Fintype.card T₀ ≤ G m := by
    have hT : T₀.card ≤ S.r + 1 := by simpa using T₀.card_le_univ
    have := linear_growth_lower_bound hG m
    simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_coe]
    omega
  have hsize : ∀ l, bounded_dependence_with_constant (G m) xi_as_map (Sum.elim ξ y l) := by
    intro l
    cases l with
    | inl j => exact (h_choose_12 j).mono (hgm.trans hm1)
    | inr j => exact (unique_derivation_implies_homogeneous_irreducibility j).mono hm1
  obtain ⟨V, s, hV, -, hs, hspec⟩ :=
    h_param_scheme (G m) (Fin (S.r + 1) ⊕ Fin (S.r + 1)) T₀ S.E Ω xi_as_map (Sum.elim ξ y) hcard hind hsize
  have q_map_sigma_eq : ∀ σ : Ω ≃ₐ[ℚ] Ω, (∀ t ∈ V, σ (algebraMap S.E Ω t) = algebraMap S.E Ω t) → ∀ q ∈ s,
      ∀ x : Fin (S.r + 1) ⊕ Fin (S.r + 1) → Ω, aeval (fun i => σ (x i)) q = σ (aeval x q) := by
    intro σ hσ q hq x
    simp only [aeval_def, eval₂_eq, map_sum, map_mul, map_prod, map_pow]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [hσ _ ((hs q hq).2 d)]
  let φ : MvPolynomial (S.E ⊕ Fin (S.r + 1)) ℚ →ₐ[ℚ]
      MvPolynomial (Fin (S.r + 1) ⊕ Fin (S.r + 1)) S.E :=
    aeval (Sum.elim (fun e => C e) fun j => X (Sum.inl j))
  have hφ : ∀ (x : Fin (S.r + 1) ⊕ Fin (S.r + 1) → Ω) (p : MvPolynomial (S.E ⊕ Fin (S.r + 1)) ℚ),
      aeval x (φ p) = aeval (Sum.elim (fun e => algebraMap S.E Ω e) fun j => x (Sum.inl j)) p := by
    intro x p
    have h := AlgHom.congr_fun (MvPolynomial.comp_aeval (R := ℚ)
      (Sum.elim (fun e : S.E => (C e : MvPolynomial (Fin (S.r + 1) ⊕ Fin (S.r + 1)) S.E))
        fun j => X (Sum.inl j))
      ((aeval x).restrictScalars ℚ)) p
    rw [AlgHom.comp_apply] at h
    refine h.trans (congrArg (fun F => aeval F p) (funext fun i => ?_))
    cases i <;> simp
  have fixing_implies : ∀ σ : Ω ≃ₐ[ℚ] Ω, (∀ t ∈ V, σ (algebraMap S.E Ω t) = algebraMap S.E Ω t) →
      (∀ j, σ (ξ j) = ξ j) → ∀ l, σ (y l) = y l := by
    intro σ sigma_sq_le_v h_is_pull_family_4 l
    have homogeneous_submodule_as_span : def_specialization S.E (Sum.elim ξ y) (fun i => σ (Sum.elim ξ y i)) :=
      (hspec Ω _).1 fun q hq => by rw [q_map_sigma_eq σ sigma_sq_le_v q hq, (hspec Ω _).2 (fun _ h => h) q hq, map_zero]
    obtain ⟨p, q, hpq⟩ := (IntermediateField.mem_adjoin_range_iff ℚ epsilon_fn (y l)).1 (h_t2_in_e l)
    by_cases zero_character_bounded_denominator : aeval epsilon_fn q = 0
    · rw [hpq, zero_character_bounded_denominator, div_zero, map_zero]
    have hrel : aeval (Sum.elim ξ y) (φ q * X (Sum.inr l) - φ p) = 0 := by
      rw [map_sub, map_mul, aeval_X, hφ, hφ]
      simp only [Sum.elim_inl, Sum.elim_inr]
      rw [← pow_in_set]
      have h1 : aeval epsilon_fn q * (aeval epsilon_fn p / aeval epsilon_fn q) = aeval epsilon_fn p := by field_simp
      rw [← hpq] at h1
      rw [h1, sub_self]
    have h_alg_extension_eq := homogeneous_submodule_as_span _ hrel
    rw [map_sub, map_mul, aeval_X, hφ, hφ] at h_alg_extension_eq
    simp only [Sum.elim_inl, Sum.elim_inr, h_is_pull_family_4] at h_alg_extension_eq
    rw [← pow_in_set] at h_alg_extension_eq
    have hy' : y l * aeval epsilon_fn q = aeval epsilon_fn p := by rw [hpq]; field_simp
    apply mul_right_cancel₀ zero_character_bounded_denominator
    linear_combination h_alg_extension_eq - hy'
  set w' : Fin (S.r + 1) ⊕ V → Ω := Sum.elim ξ fun t => algebraMap S.E Ω t with hw'
  have hle' : IntermediateField.adjoin ℚ (Set.range xi_as_map) ≤ gen w' :=
    IntermediateField.adjoin_le_iff.2 (by
      rintro _ ⟨t, rfl⟩
      exact IntermediateField.subset_adjoin _ _ ⟨Sum.inl t, rfl⟩)
  have hmem : ∀ l, y l ∈ gen w' := fun l =>
    galois_valuation_approximation_2.galois_fixed_field_membership_galois_valuation_approximation_3 (k := ℚ) w' (fun q => IntermediateField.algebraMap_mem _ q) (y l)
      (is_algebraic_extension_field hle' (h_is_alg_adjoin l))
      (fun σ hσ => fixing_implies σ (fun t ht => hσ (Sum.inr ⟨t, ht⟩)) (fun j => hσ (Sum.inl j)) l)
  let B : alg_indep_data_algebraic_independence_bounding := { K := Ω, τ := T₀, y := xi_as_map, indep := linear_indep_lifts }
  have bounded_submodule_family : B.good_tuple_structure_truncated_gauge_approximation (G^[3] m) w' := by
    refine ⟨?_, ?_, ?_⟩
    · change Fintype.card T₀ ≤ _
      rw [Fintype.card_coe]
      have hT : T₀.card ≤ S.r + 1 := by simpa using T₀.card_le_univ
      exact (hT.trans hr).trans (hle 0 3 (by omega))
    · rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_coe]
      exact (hL.2.2.2.2.1 2 m _ _ (hr.trans (hle 0 2 (by omega))) hV.1).1
    · intro i
      cases i with
      | inl j => exact (h_choose_12 j).mono ((hgm.trans (hle 0 3 (by omega))))
      | inr t =>
        exact bounded_dependence_with_constant.mono (hle 2 3 (by omega))
          (approx_bound_unit_implies (galois_invariance_of (algebraMap S.E Ω) (hV.2 t t.2)))
  choose a b ha hb corollary_Q hab using fun l =>
    hT.1.2.2.2.2.1 B (G^[3] m) (Fin (S.r + 1) ⊕ V) w' (y l) bounded_submodule_family
      ((unique_derivation_implies_homogeneous_irreducibility l).mono (hle 0 3 (by omega))) (hmem l)
  let A' : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1) ⊕ V) ℤ :=
    fun l => a l * ∏ j ∈ Finset.univ.erase l, b j
  have hu : ∏ j, aeval w' (b j) ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => corollary_Q j
  have h_compat_bounded_2 : Ψ.compatibility_condition_extension_data_boundedness fun l => aeval w' (A' l) := by
    have h1 := hΨ.smul hu
    convert h1 using 1
    funext l
    simp only [A', map_mul, map_prod, Pi.smul_apply, smul_eq_mul, ← hab l]
    rw [← Finset.mul_prod_erase Finset.univ (fun j => aeval w' (b j)) (Finset.mem_univ l)]
    ring
  have h_bounded_height_2 : ∀ l, bounded_height_number_field_structure (G^[5] m) (A' l) := by
    intro l
    have hp := ((bounded_poly_closure_properties_holds (Fin (S.r + 1) ⊕ V) (Fin (S.r + 1)) (G^[4] m) (G^[4] m) (a l)
      (a l)).2.2.2.2.2.2.2.2.2.2.2.2.1 (Finset.univ.erase l) b fun j _ => hb j).2
    have hm := (bounded_poly_closure_properties_holds (Fin (S.r + 1) ⊕ V) (Fin (S.r + 1)) (G^[4] m) _ (a l)
      _).2.2.2.2.2.2.1 (ha l) hp
    refine hm.mono ?_
    have hc : (Finset.univ.erase l).card + 1 ≤ G^[4] m := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ l), Finset.card_univ, Fintype.card_fin]
      exact (by omega : S.r + 1 ≤ m).trans (hle 0 4 (by omega))
    have := (hL.2.2.2.2.1 4 m _ _ hc le_rfl).2.1
    nlinarith
  choose Q hQb log_height_bound_2 hQe using fun l => exists_weighted_homogeneous_agreeing_polynomial (κ := V) orthogonal_pair_l (h_bounded_height_2 l)
  refine ⟨V, inferInstance, fun t => t, G^[5] m, Q, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Fintype.card_coe]
    exact hV.1.trans (hle 2 6 (by omega))
  · exact fun i => (hV.2 i i.2).mono (hle 2 6 (by omega))
  · intro l
    refine (hQb l).mono ?_
    have := linear_growth_lower_bound hG (G^[5] m)
    rwa [← Function.iterate_succ_apply' G 5 m] at this
  · exact fun l => weighted_to_homogeneous_under_substitution (log_height_bound_2 l) _
  · convert h_compat_bounded_2 using 2 with l
    exact hQe l Ω w' h_inr_eq_one

end valuation_height_bounds_4.derivation_height_main.bounded_dependence_approximation
