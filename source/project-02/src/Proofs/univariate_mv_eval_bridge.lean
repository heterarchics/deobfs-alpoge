import Proofs.place_height_cone_fundamentals

noncomputable section

namespace bounded_height_framework.height_bound_conjectures_2.Cone.univariate_evaluation_and_ring_homomorphisms
open MvPolynomial Module bounded_height_framework.V.algebraic_independence_bounding reduction_axioms

private theorem ring_hom_commutes_with_aeval_adic_valuation_main_theorems {σ A B : Type*} [CommRing A] [CommRing B] [Algebra ℤ A] [Algebra ℤ B]
    (f : A →+* B) (y : σ → A) (H : MvPolynomial σ ℤ) : f (aeval y H) = aeval (f ∘ y) H := by
  rw [aeval_def, aeval_def, eval₂_comp_left]
  congr 1
  exact RingHom.ext_int _ _

private def univariate_eval_from_mv {n : ℕ} {R : Type*} [CommRing R] (H : MvPolynomial (Option (Fin n)) ℤ) (u : Fin n → R) :
    Polynomial R :=
  aeval (fun o : Option (Fin n) => o.elim Polynomial.X fun l => Polynomial.C (u l)) H

private theorem univariate_eval_at_point {n : ℕ} {R : Type*} [CommRing R] (H : MvPolynomial (Option (Fin n)) ℤ)
    (u : Fin n → R) (y : R) : (univariate_eval_from_mv H u).eval y = aeval (fun o : Option (Fin n) => o.elim y u) H := by
  rw [univariate_eval_from_mv, ← Polynomial.coe_evalRingHom, ring_hom_commutes_with_aeval_adic_valuation_main_theorems]
  congr 2
  funext o
  cases o <;> simp

private theorem univariate_eval_map_ring_hom {n : ℕ} {R S : Type*} [CommRing R] [CommRing S] (H : MvPolynomial (Option (Fin n)) ℤ)
    (u : Fin n → R) (f : R →+* S) : (univariate_eval_from_mv H u).map f = univariate_eval_from_mv H (f ∘ u) := by
  rw [univariate_eval_from_mv, ← Polynomial.coe_mapRingHom, ring_hom_commutes_with_aeval_adic_valuation_main_theorems]
  congr 2
  funext o
  cases o <;> simp

private theorem univariate_eval_option_equiv {n : ℕ} {R : Type*} [CommRing R] (H : MvPolynomial (Option (Fin n)) ℤ)
    (u : Fin n → R) : univariate_eval_from_mv H u = (optionEquivLeft ℤ (Fin n) H).map (aeval u).toRingHom := by
  rw [optionEquivLeft_apply, ← Polynomial.coe_mapRingHom, ring_hom_commutes_with_aeval_adic_valuation_main_theorems]
  unfold univariate_eval_from_mv
  congr 2
  funext o
  cases o <;> simp

private theorem univariate_eval_nonzero_alg_indep {n : ℕ} {R : Type*} [CommRing R] [Algebra ℚ R]
    (H : MvPolynomial (Option (Fin n)) ℤ) (u : Fin n → R) (hu : AlgebraicIndependent ℚ u) (hH : H ≠ 0) :
    univariate_eval_from_mv H u ≠ 0 := by
  intro h0
  apply hH
  apply (optionEquivLeft ℤ (Fin n)).injective
  rw [map_zero]
  ext k : 1
  have hk := congrArg (fun p : Polynomial R => p.coeff k) ((univariate_eval_option_equiv H u).symm.trans h0)
  simp only [Polynomial.coeff_map, Polynomial.coeff_zero, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hk
  rw [Polynomial.coeff_zero]
  have h1 : aeval u (MvPolynomial.map (algebraMap ℤ ℚ) ((optionEquivLeft ℤ (Fin n) H).coeff k)) =
      aeval u (0 : MvPolynomial (Fin n) ℚ) := by
    rw [aeval_map_algebraMap, hk, map_zero]
  exact MvPolynomial.map_injective _ (algebraMap ℤ ℚ).injective_int (by rw [hu h1, map_zero])

private theorem interpolation_ring_hom_equiv {ι A B : Type} [CommRing A] [CommRing B] (f : A →+* B)
    (hf : Function.Injective f) (y : ι → A) (x : A) (g : ℕ) : bounded_dependence_with_constant g (f ∘ y) (f x) ↔ bounded_dependence_with_constant g y x := by
  have he : (fun o : Option ι => o.elim (f x) (f ∘ y)) = f ∘ fun o : Option ι => o.elim x y := by
    funext o; cases o <;> rfl
  unfold bounded_dependence_with_constant bounded_algebraic_dependence
  simp only [he, ← ring_hom_commutes_with_aeval_adic_valuation_main_theorems, map_eq_zero_iff f hf]

private theorem singleton_element {ι K : Type} [CommRing K] [Nontrivial K] (y : ι → K) (l : ι) {g : ℕ}
    (hg : 1 ≤ g) : bounded_dependence_with_constant g y (y l) := by
  classical
  refine ⟨X none - X (some l), ?_, ⟨?_, ?_⟩, by simp⟩
  · intro h
    have := congrArg (fun p : MvPolynomial (Option ι) ℤ => p.coeff (Finsupp.single none 1)) h
    simp [MvPolynomial.coeff_X, Finsupp.single_eq_single_iff] at this
  · exact (totalDegree_sub _ _).trans (max_le (totalDegree_X _).le (totalDegree_X _).le) |>.trans hg
  · have hsub : (X none - X (some l) : MvPolynomial (Option ι) ℤ).support ⊆
        {Finsupp.single none 1, Finsupp.single (some l) 1} := by
      intro m hm
      have := support_sub (Option ι) (X none : MvPolynomial (Option ι) ℤ) (X (some l)) hm
      simp only [support_X, Finset.mem_union, Finset.mem_singleton] at this
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact this
    calc ∑ a ∈ (X none - X (some l) : MvPolynomial (Option ι) ℤ).support, ((X none - X (some l) :
          MvPolynomial (Option ι) ℤ).coeff a).natAbs
        ≤ ∑ a ∈ ({Finsupp.single none 1, Finsupp.single (some l) 1} : Finset (Option ι →₀ ℕ)),
          ((X none - X (some l) : MvPolynomial (Option ι) ℤ).coeff a).natAbs :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
      _ = 2 := by
          rw [Finset.sum_pair (by simp [Finsupp.single_eq_single_iff])]
          simp [MvPolynomial.coeff_X, Finsupp.single_eq_single_iff]
      _ ≤ 2 ^ g := by
          calc 2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ g := Nat.pow_le_pow_right (by norm_num) hg

private theorem adjoin_preimage_eq_top_transcendence_degree_field_constructions {F E : Type*} [Field F] [Field E] [Algebra F E] (S : Set E) :
    IntermediateField.adjoin F (Subtype.val ⁻¹' S : Set (IntermediateField.adjoin F S)) = ⊤ := by
  apply IntermediateField.map_injective (IntermediateField.adjoin F S).val
  rw [IntermediateField.adjoin_map, ← AlgHom.fieldRange_eq_map, IntermediateField.fieldRange_val]
  congr 1
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩; exact hy
  · intro hx; exact ⟨⟨x, IntermediateField.subset_adjoin F S hx⟩, hx, rfl⟩

theorem transcendence_basis_finite_generation (G : ℕ → ℕ) (hC : finite_solution_bound G) (s n : ℕ) (hns : n ≤ s) :
    ∃ (K : Type) (_ : Field K) (_ : CharZero K) (τ : Fin n → K), IsTranscendenceBasis ℚ τ ∧
      (⊤ : IntermediateField ℚ K).FG ∧ ∃ (r : ℕ) (w : Fin r → K), r ≤ G s ∧ (∀ i, bounded_dependence_with_constant s τ (w i)) ∧
        (∀ a, bounded_dependence_with_constant s τ a → ∃ i, w i = a) ∧ gen w = ⊤ ∧
        ∀ (L : Type) [Field L] (ρ : K →+* L) (x : L), bounded_dependence_with_constant s (ρ ∘ τ) x → ∃ a, bounded_dependence_with_constant s τ a ∧ ρ a = x := by
  classical
  let Ω := AlgebraicClosure (FractionRing (MvPolynomial (Fin n) ℚ))
  let alg_map_comp : Fin n → Ω := algebraMap (FractionRing (MvPolynomial (Fin n) ℚ)) Ω ∘
    (algebraMap (MvPolynomial (Fin n) ℚ) (FractionRing (MvPolynomial (Fin n) ℚ)) ∘ X)
  have t1 := IsScalarTower.of_algebraMap_eq' (R := ℚ) (S := MvPolynomial (Fin n) ℚ)
    (A := FractionRing (MvPolynomial (Fin n) ℚ)) (RingHom.ext_rat _ _)
  have t2 := IsScalarTower.of_algebraMap_eq' (R := ℚ) (S := FractionRing (MvPolynomial (Fin n) ℚ)) (A := Ω)
    (RingHom.ext_rat _ _)
  have : Algebra.IsAlgebraic (MvPolynomial (Fin n) ℚ) (FractionRing (MvPolynomial (Fin n) ℚ)) :=
    IsLocalization.isAlgebraic _ (nonZeroDivisors (MvPolynomial (Fin n) ℚ))
  have is_trans_basis : IsTranscendenceBasis ℚ alg_map_comp :=
    ((IsTranscendenceBasis.mvPolynomial (Fin n) ℚ).algebraMap_comp
      (A := FractionRing (MvPolynomial (Fin n) ℚ))).algebraMap_comp
  let alg_indep_data : alg_indep_data_algebraic_independence_bounding := { K := Ω, τ := Fin n, y := alg_map_comp, indep := is_trans_basis.1 }
  have finrank_eq_m : {f : Ω | bounded_dependence_with_constant s alg_map_comp f}.Finite := (hC alg_indep_data s (by simpa [alg_indep_data] using hns)).1
  set W : Set Ω := {f : Ω | bounded_dependence_with_constant s alg_map_comp f} with hW
  let cyclotomic_field_class : IntermediateField ℚ Ω := IntermediateField.adjoin ℚ W
  have tau_le_bound : ∀ l, alg_map_comp l ∈ W := fun l => singleton_element alg_map_comp l (le_trans (Nat.one_le_iff_ne_zero.2
    (Nat.pos_iff_ne_zero.1 (lt_of_le_of_lt (Nat.zero_le _) l.isLt))) hns)
  let τ : Fin n → cyclotomic_field_class := fun l => ⟨alg_map_comp l, IntermediateField.subset_adjoin ℚ W (tau_le_bound l)⟩
  have hinj : Function.Injective (cyclotomic_field_class.val : cyclotomic_field_class →+* Ω) := cyclotomic_field_class.val.injective
  have hbasis : IsTranscendenceBasis ℚ τ := IsTranscendenceBasis.of_comp cyclotomic_field_class.val cyclotomic_field_class.val.injective is_trans_basis
  have hsize : ∀ a : cyclotomic_field_class, bounded_dependence_with_constant s τ a ↔ (a : Ω) ∈ W := fun a =>
    (interpolation_ring_hom_equiv (cyclotomic_field_class.val : cyclotomic_field_class →+* Ω) hinj τ a s).symm
  have hfg : (⊤ : IntermediateField ℚ cyclotomic_field_class).FG := IntermediateField.fg_def.2
    ⟨Subtype.val ⁻¹' W, finrank_eq_m.preimage Subtype.val_injective.injOn, adjoin_preimage_eq_top_transcendence_degree_field_constructions W⟩
  let matrix_from_element_and_half : alg_indep_data_algebraic_independence_bounding := { K := cyclotomic_field_class, τ := Fin n, y := τ, indep := hbasis.1 }
  obtain ⟨zero_locus_subset, hc_matrix_bound⟩ := hC matrix_from_element_and_half s (by simpa [matrix_from_element_and_half] using hns)
  set bounded_polynomial_systems : Set cyclotomic_field_class := {f : cyclotomic_field_class | bounded_dependence_with_constant s τ f} with h_bounded_set_def
  have h_bounded_eq : bounded_polynomial_systems = Subtype.val ⁻¹' W := by ext a; exact hsize a
  let T := zero_locus_subset.toFinset
  refine ⟨cyclotomic_field_class, inferInstance, inferInstance, τ, hbasis, hfg, T.card, fun i => (T.equivFin.symm i : cyclotomic_field_class), ?_, ?_, ?_,
    ?_, ?_⟩
  · rw [← Set.ncard_eq_toFinset_card _ zero_locus_subset]; exact hc_matrix_bound
  · intro i
    exact (zero_locus_subset.mem_toFinset).1 (T.equivFin.symm i).2
  · intro a ha
    exact ⟨T.equivFin ⟨a, zero_locus_subset.mem_toFinset.2 ha⟩, by simp⟩
  · have hrange : Set.range (fun i => (T.equivFin.symm i : cyclotomic_field_class)) = Subtype.val ⁻¹' W := by
      rw [← h_bounded_eq]
      ext a
      constructor
      · rintro ⟨i, rfl⟩; exact (zero_locus_subset.mem_toFinset).1 (T.equivFin.symm i).2
      · intro ha; exact ⟨T.equivFin ⟨a, zero_locus_subset.mem_toFinset.2 ha⟩, by simp⟩
    show IntermediateField.adjoin ℚ _ = ⊤
    rw [hrange]
    exact adjoin_preimage_eq_top_transcendence_degree_field_constructions W
  · intro L _ ρ x hx
    obtain ⟨H, h_alg_indep_apply, h_second_component_24, h_remaining_21⟩ := hx
    have hp0 : univariate_eval_from_mv H τ ≠ 0 := univariate_eval_nonzero_alg_indep H τ hbasis.1 h_alg_indep_apply
    have roots_in_range : ∀ y ∈ ((univariate_eval_from_mv H τ).map (cyclotomic_field_class.val : cyclotomic_field_class →+* Ω)).roots, y ∈ (cyclotomic_field_class.val : cyclotomic_field_class →+* Ω).range := by
      intro y hy
      rw [Polynomial.mem_roots (Polynomial.map_ne_zero hp0), Polynomial.IsRoot, univariate_eval_map_ring_hom, univariate_eval_at_point] at hy
      exact ⟨⟨y, IntermediateField.subset_adjoin ℚ W ⟨H, h_alg_indep_apply, h_second_component_24, hy⟩⟩, rfl⟩
    have hcard : Multiset.card (univariate_eval_from_mv H τ).roots = (univariate_eval_from_mv H τ).natDegree := by
      have h1 := Polynomial.filter_roots_map_range_eq_map_roots (f := (cyclotomic_field_class.val : cyclotomic_field_class →+* Ω)) hinj (univariate_eval_from_mv H τ)
      rw [Multiset.filter_eq_self.2 roots_in_range] at h1
      rw [← Multiset.card_map (cyclotomic_field_class.val : cyclotomic_field_class →+* Ω), ← h1,
        IsAlgClosed.card_roots_map_eq_natDegree_of_injective _ hinj]
    have h_delta_bound_3 : (univariate_eval_from_mv H τ).map ρ ≠ 0 := Polynomial.map_ne_zero hp0
    have heq : (univariate_eval_from_mv H τ).roots.map ρ = ((univariate_eval_from_mv H τ).map ρ).roots :=
      Multiset.eq_of_le_of_card_le (Polynomial.map_roots_le h_delta_bound_3) (by
        rw [Multiset.card_map, hcard]
        exact (Polynomial.card_roots' _).trans Polynomial.natDegree_map_le)
    have hxr : x ∈ ((univariate_eval_from_mv H τ).map ρ).roots := by
      rw [Polynomial.mem_roots h_delta_bound_3, Polynomial.IsRoot, univariate_eval_map_ring_hom, univariate_eval_at_point]
      exact h_remaining_21
    rw [← heq, Multiset.mem_map] at hxr
    obtain ⟨a, ha, rfl⟩ := hxr
    refine ⟨a, ⟨H, h_alg_indep_apply, h_second_component_24, ?_⟩, rfl⟩
    rw [Polynomial.mem_roots hp0, Polynomial.IsRoot, univariate_eval_at_point] at ha
    exact ha

end bounded_height_framework.height_bound_conjectures_2.Cone.univariate_evaluation_and_ring_homomorphisms
