import Proofs.fast_growing_iterate_bounds
import Proofs.poly_coefficient_norms
import Proofs.monomial_adjoin_degree
import Proofs.trace_valuation_adjoin
import Proofs.algebraic_independence_inversion
import Proofs.transcendence_valuation_subring

noncomputable section

namespace bounded_height_framework.height_bound_conjectures_2.reduction_axioms

open MvPolynomial Module bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding
open MvPolynomial Module bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding

namespace approximation_height_integral

variable {K : Type} [Field K] [CharZero K]

theorem evaluation_divisibility_monotone {g g' : ℕ} {σ : Type} {τ : σ → K} {x : K} (h : g ≤ g')
    (hx : bounded_dependence_with_constant g τ x) : bounded_dependence_with_constant g' τ x := by
  obtain ⟨H, hH, hb, h0⟩ := hx
  exact ⟨H, hH, ((bounded_poly_closure_properties_holds _ σ g g' H H).1 h hb), h0⟩

theorem approximation_ring_hom_preserved {K' : Type} [Field K'] (f : K →+* K') {g : ℕ} {σ : Type} {τ : σ → K}
    {x : K} (hx : bounded_dependence_with_constant g (f ∘ τ) (f x)) : bounded_dependence_with_constant g τ x := by
  obtain ⟨H, hH, hb, h0⟩ := hx
  refine ⟨H, hH, hb, ?_⟩
  have : f (aeval (fun o : Option σ => o.elim x τ) H) = aeval (fun o : Option σ =>
      o.elim (f x) (f ∘ τ)) H := by
    rw [show (fun o : Option σ => o.elim (f x) (f ∘ τ)) = f.toIntAlgHom ∘ (fun o : Option σ =>
        o.elim x τ) by
      funext o; cases o <;> rfl]
    change f.toIntAlgHom _ = _
    rw [MvPolynomial.comp_aeval_apply]
    rfl
  rw [h0] at this
  exact f.injective (by rw [this, map_zero])


theorem mv_poly_approximation_monotone {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : bounded_height_number_field_structure g P) :
    bounded_height_number_field_structure g' P :=
  (bounded_poly_closure_properties_holds σ σ g g' P P).1 h hP

theorem X_is_unit {σ : Type} (i : σ) : bounded_height_number_field_structure 1 (X i : MvPolynomial σ ℤ) :=
    (bounded_poly_closure_properties_holds σ σ 0 0 0 0).2.2.1 i

theorem base_parameter_b {σ : Type} {g : ℕ} (m : ℤ) (hm : m.natAbs ≤ 2 ^ g) : bounded_height_number_field_structure g (C m : MvPolynomial σ ℤ)
    :=
  (bounded_poly_closure_properties_holds σ σ g g 0 0).2.2.2.1 m hm

theorem neg_poly_height_bound {σ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (hP : bounded_height_number_field_structure g P) : bounded_height_number_field_structure g (-P) :=
  (bounded_poly_closure_properties_holds σ σ g g P P).2.2.2.2.1 hP

theorem height_add_approximation_height_integral {σ : Type} {g : ℕ} {P Q : MvPolynomial σ ℤ} (hP : bounded_height_number_field_structure g P) (hQ : bounded_height_number_field_structure g Q) :
    bounded_height_number_field_structure (g + 1) (P + Q) :=
  (bounded_poly_closure_properties_holds σ σ g g P Q).2.2.2.2.2.1 hP hQ

theorem height_mul_approximation_height_integral {σ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : bounded_height_number_field_structure g P) (hQ : bounded_height_number_field_structure g' Q) :
    bounded_height_number_field_structure (g + g') (P * Q) :=
  (bounded_poly_closure_properties_holds σ σ g g' P Q).2.2.2.2.2.2.1 hP hQ

theorem height_pow_approximation_height_integral {σ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (hP : bounded_height_number_field_structure g P) (k : ℕ) : bounded_height_number_field_structure (k *
    g) (P ^ k) :=
  (bounded_poly_closure_properties_holds σ σ g g P P).2.2.2.2.2.2.2.1 hP k

theorem height_finset_sum_prod_approximation_height_integral {σ ι : Type} {g : ℕ} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) (hf : ∀ i ∈ s,
    bounded_height_number_field_structure g (f i)) :
    bounded_height_number_field_structure (g + s.card) (∑ i ∈ s, f i) ∧ bounded_height_number_field_structure (s.card * g) (∏ i ∈ s, f i) :=
  (bounded_poly_closure_properties_holds σ ι g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 s f hf

theorem aeval_mem_ring_hom {n : ℕ} (τ : Fin n → K) (P : MvPolynomial (Fin n) ℤ) : aeval τ P ∈ ring τ :=
    by
  show _ ∈ Algebra.adjoin ℚ (Set.range τ)
  rw [← MvPolynomial.aeval_map_algebraMap ℚ, Algebra.adjoin_range_eq_range_aeval]
  exact ⟨_, rfl⟩

theorem variable_divisibility_lift {σ κ : Type} [Field κ] [CharZero κ] (l : σ) (c : MvPolynomial σ ℤ)
    (h : (X l : MvPolynomial σ κ) ∣ MvPolynomial.map (algebraMap ℤ κ) c) : (X l : MvPolynomial σ
        ℤ) ∣ c := by
  classical
  rw [MvPolynomial.X_dvd_iff_modMonomial_eq_zero] at h ⊢
  ext m
  have := congrArg (fun p : MvPolynomial σ κ => p.coeff m) h
  by_cases hm : Finsupp.single l 1 ≤ m
  · rw [MvPolynomial.coeff_modMonomial_of_le _ hm]; rfl
  · rw [MvPolynomial.coeff_modMonomial_of_not_le _ hm, MvPolynomial.coeff_map] at this
    rw [MvPolynomial.coeff_modMonomial_of_not_le _ hm]
    have h0 : (algebraMap ℤ κ) (c.coeff m) = 0 := by simpa using this
    have : c.coeff m = 0 := by simpa using h0
    simpa using this

theorem fg_top_preservation_integrality_adjoin_valuation {ι : Type} [Finite ι] (y : ι → K) (hy : gen y = ⊤) :
    (⊤ : IntermediateField (⊥ : IntermediateField ℚ K) K).FG := by
  refine IntermediateField.fg_def.2 ⟨Set.range y, Set.finite_range y, ?_⟩
  apply IntermediateField.restrictScalars_injective ℚ
  rw [IntermediateField.restrictScalars_adjoin_eq_sup, bot_sup_eq,
      IntermediateField.restrictScalars_top]
  exact hy

theorem adjoin_restrict_scalars (s : Set K) :
    (Algebra.adjoin (⊥ : IntermediateField ℚ K) s).restrictScalars ℚ = Algebra.adjoin ℚ s := by
  rw [Algebra.Subalgebra.restrictScalars_adjoin]
  refine sup_eq_right.mpr ?_
  rintro _ ⟨c, rfl⟩
  obtain ⟨r, hr⟩ := IntermediateField.mem_bot.mp c.2
  show (c : K) ∈ _
  rw [← hr]; exact Subalgebra.algebraMap_mem _ r

theorem transcendence_basis_bot_to {n : ℕ} {τ : Fin n → K} (hτ : IsTranscendenceBasis ℚ τ) (l : Fin n) :
    IsTranscendenceBasis (⊥ : IntermediateField ℚ K) (Function.update τ l (τ l)⁻¹) := by
  have hind := bounded_height_framework.distance_completeness.alg_indep_inversion_adjoin.algebraic_independent_invert_one_element hτ.1 l
  have : Algebra.IsAlgebraic ℚ (⊥ : IntermediateField ℚ K) := Algebra.IsAlgebraic.of_finite _ _
  have aeval_injective : AlgebraicIndependent (⊥ : IntermediateField ℚ K) (Function.update τ l (τ l)⁻¹) :=
    hind.extendScalars _
  refine (aeval_injective.isTranscendenceBasis_iff_isAlgebraic).2 ⟨fun z => ?_⟩
  have h1 : IsAlgebraic (Algebra.adjoin ℚ (Set.range τ)) z := hτ.isAlgebraic.isAlgebraic z
  rw [← IntermediateField.isAlgebraic_adjoin_iff,
    ← bounded_height_framework.distance_completeness.alg_indep_inversion_adjoin.adjoin_invariant_under_inverting_one_element τ l,
        IntermediateField.isAlgebraic_adjoin_iff,
    ← adjoin_restrict_scalars] at h1
  exact h1

theorem minpoly_degree_and_trace_expansion {n : ℕ} {τ : Fin n → K} {θ : K} {W : Polynomial (MvPolynomial (Fin n) ℤ)}
    (hW : monic_root_nondeg_deriv τ θ W) :
    0 < (minpoly (IntermediateField.adjoin ℚ (Set.range τ)) θ).natDegree ∧
    (minpoly (IntermediateField.adjoin ℚ (Set.range τ)) θ).natDegree ≤ W.natDegree ∧
    Polynomial.aeval θ (Polynomial.derivative (minpoly (IntermediateField.adjoin ℚ (Set.range τ))
        θ)) ≠ 0 ∧
    ∀ x, x = ∑ i : Fin (minpoly (IntermediateField.adjoin ℚ (Set.range τ)) θ).natDegree,
      ((Algebra.trace (IntermediateField.adjoin ℚ (Set.range τ)) K (x * θ ^ (i : ℕ)) :
        IntermediateField.adjoin ℚ (Set.range τ)) : K) *
      ((minpolyDiv (IntermediateField.adjoin ℚ (Set.range τ)) θ).coeff i /
        Polynomial.aeval θ (Polynomial.derivative (minpoly (IntermediateField.adjoin ℚ (Set.range
            τ)) θ))) := by
  classical
  set L := IntermediateField.adjoin ℚ (Set.range τ) with hessian_def
  have term_txxhqi : ∀ i, τ i ∈ L := fun i => IntermediateField.subset_adjoin ℚ _ (Set.mem_range_self i)
  let φ : MvPolynomial (Fin n) ℤ →+* L := (MvPolynomial.aeval (fun i => (⟨τ i,
      term_txxhqi i⟩ : L))).toRingHom
  have hφ : (algebraMap L K).comp φ = (aeval τ).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp [φ]
    · intro i; simp [φ]
  have det_bound : Polynomial.aeval θ (W.map φ) = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, hφ]; exact hW.2.1
  have h_nat_degree_bound_3 : (W.map φ).Monic := hW.1.map φ
  have coeff_mul_hull : IsIntegral L θ := ⟨W.map φ, h_nat_degree_bound_3, det_bound⟩
  have total_coeff_degree : (minpoly L θ).natDegree ≤ W.natDegree := by
    have := Polynomial.natDegree_le_of_dvd (minpoly.dvd L θ det_bound) h_nat_degree_bound_3.ne_zero
    rwa [hW.1.natDegree_map] at this
  have htop : IntermediateField.adjoin L {θ} = ⊤ := by
    apply IntermediateField.restrictScalars_injective ℚ
    rw [IntermediateField.restrictScalars_adjoin_eq_sup, IntermediateField.restrictScalars_top,
        eq_top_iff,
      ← hW.2.2.2, IntermediateField.adjoin_le_iff]
    rintro _ ⟨o, rfl⟩
    rcases o with _ | j
    · show θ ∈ L ⊔ IntermediateField.adjoin ℚ {θ}
      exact (le_sup_right : IntermediateField.adjoin ℚ {θ} ≤ L ⊔ _)
          (IntermediateField.mem_adjoin_simple_self ℚ θ)
    · show τ j ∈ L ⊔ IntermediateField.adjoin ℚ {θ}
      exact (le_sup_left : L ≤ L ⊔ _) (term_txxhqi j)
  have hadj : Algebra.adjoin L {θ} = ⊤ := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic coeff_mul_hull.isAlgebraic, htop,
      IntermediateField.top_toSubalgebra]
  let pb := PowerBasis.ofAdjoinEqTop coeff_mul_hull hadj
  have hgen : pb.gen = θ := PowerBasis.ofAdjoinEqTop_gen coeff_mul_hull hadj
  have hdim : pb.dim = (minpoly L θ).natDegree := PowerBasis.ofAdjoinEqTop_dim coeff_mul_hull hadj
  have : FiniteDimensional L K := pb.finite
  have : Algebra.IsSeparable L K := Algebra.IsAlgebraic.isSeparable_of_perfectField
  refine ⟨minpoly.natDegree_pos coeff_mul_hull, total_coeff_degree,
    (Algebra.IsSeparable.isSeparable L θ).aeval_derivative_ne_zero (minpoly.aeval L θ), fun x => ?_⟩
  conv_lhs => rw [← pb.basis.traceDual.sum_repr x]
  refine Fintype.sum_equiv (finCongr hdim) _ _ fun i => ?_
  rw [Module.Basis.traceDual_repr_apply, Module.Basis.traceDual_powerBasis_eq,
      Algebra.traceForm_apply,
    PowerBasis.coe_basis, hgen, Algebra.smul_def, IntermediateField.algebraMap_apply]
  simp

theorem mv_polynomial_factorization_through_adjoin {n : ℕ} (τ : Fin n → K) : ∃ φ : MvPolynomial (Fin n) ℤ →+*
    IntermediateField.adjoin ℚ (Set.range τ),
    (algebraMap (IntermediateField.adjoin ℚ (Set.range τ)) K).comp φ = (aeval τ).toRingHom := by
  have term_txxhqi : ∀ i, τ i ∈ IntermediateField.adjoin ℚ (Set.range τ) :=
    fun i => IntermediateField.subset_adjoin ℚ _ (Set.mem_range_self i)
  refine ⟨(MvPolynomial.aeval (fun i => (⟨τ i,
      term_txxhqi i⟩ : IntermediateField.adjoin ℚ (Set.range τ)))).toRingHom, ?_⟩
  apply MvPolynomial.ringHom_ext
  · intro r; simp
  · intro i; simp

theorem aeval_option_decomposition_approximation_height_integral {σ A : Type} [CommRing A] (v : Option σ → A) (R : MvPolynomial (Option σ) ℤ) :
    aeval v R = Polynomial.eval₂ (aeval (v ∘ some)).toRingHom (v none) (optionEquivLeft ℤ σ R) := by
  have h : (aeval v).toRingHom =
      (Polynomial.eval₂RingHom (aeval (v ∘ some)).toRingHom (v none)).comp
      (optionEquivLeft ℤ σ).toRingEquiv.toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp
    · rintro (_ | s) <;> simp [optionEquivLeft_X_none, optionEquivLeft_X_some]
  exact congrArg (fun f => f R) h

theorem divisibility_at_zero_divisibility_degree_wronskian_bound {σ : Type} {τ : σ → K} {b : ℕ} (hb : 1 ≤ b) : bounded_dependence_with_constant b τ 0 :=
  ⟨X none, X_ne_zero _, mv_poly_approximation_monotone hb (X_is_unit _), by simp⟩

theorem height_esymm (N k : ℕ) : bounded_height_number_field_structure (N + 2 ^ N) (MvPolynomial.esymm (Fin N) ℤ k) := by
  classical
  rw [MvPolynomial.esymm]
  have h := (height_finset_sum_prod_approximation_height_integral (g := N) (Finset.powersetCard k (Finset.univ : Finset (Fin N)))
    (fun t => ∏ i ∈ t, (X i : MvPolynomial (Fin N) ℤ)) fun t ht => by
      have := (height_finset_sum_prod_approximation_height_integral (g := 1) t (fun i => (X i : MvPolynomial (Fin N) ℤ)) fun i _ => X_is_unit i).2
      refine mv_poly_approximation_monotone ?_ this
      have := Finset.card_le_univ t
      simp only [Fintype.card_fin] at this
      omega).1
  refine mv_poly_approximation_monotone ?_ h
  have : (Finset.powersetCard k (Finset.univ : Finset (Fin N))).card ≤ 2 ^ N := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    exact Nat.choose_le_two_pow N k
  omega

theorem iterate_coeff_minpoly_integral {G : ℕ → ℕ} (intro_hypothesis_2 : has_nat_size.entropy_admissibility G) (hG : good_function_structure_probabilistic_independence_bounds G) {g n : ℕ} {τ : Fin n → K}
    (hτ : AlgebraicIndependent ℚ τ) {θ : K} {W : Polynomial (MvPolynomial (Fin n) ℤ)}
    (hW : monic_root_nondeg_deriv τ θ W) (h_bound_99 : bounded_univariate_poly_of_mv (G g) W) (j : ℕ) :
    bounded_dependence_with_constant (G^[4] g) τ ((minpoly (IntermediateField.adjoin ℚ (Set.range τ)) θ).coeff j : K) := by
  classical
  obtain ⟨hpos, total_coeff_degree, -, -⟩ := minpoly_degree_and_trace_expansion hW
  obtain ⟨φ, hφ⟩ := mv_polynomial_factorization_through_adjoin τ
  have hN : (minpoly (IntermediateField.adjoin ℚ (Set.range τ)) θ).natDegree ≤ G g :=
      total_coeff_degree.trans h_bound_99.1
  have h1 : 1 ≤ G^[4] g := by have := hG.iterate_growth_bound_growing_function_iteration_bounds 4 g; omega
  by_cases hj : (minpoly (IntermediateField.adjoin ℚ (Set.range τ)) θ).natDegree < j
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hj]; simpa using divisibility_at_zero_divisibility_degree_wronskian_bound (τ := τ) h1
  rw [not_lt] at hj
  have h_y_prop_2 : IsIntegral (IntermediateField.adjoin ℚ (Set.range τ)) θ := by
    by_contra h; rw [minpoly.eq_zero h] at hpos; simp at hpos
  have h_monic_4 := minpoly.monic h_y_prop_2
  set P := minpoly (IntermediateField.adjoin ℚ (Set.range τ)) θ with h_p_def_4
  set N := P.natDegree with card_def_2
  let ι : K →+* AlgebraicClosure K := algebraMap K (AlgebraicClosure K)
  let f : IntermediateField.adjoin ℚ (Set.range τ) →+* AlgebraicClosure K :=
    ι.comp (algebraMap (IntermediateField.adjoin ℚ (Set.range τ)) K)
  have coeff_mul_hull : Polynomial.aeval θ (W.map φ) = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, hφ]; exact hW.2.1
  have hdvd : P.map f ∣ (W.map φ).map f := Polynomial.map_dvd f (minpoly.dvd _ θ coeff_mul_hull)
  have nat_degree_map : (P.map f).natDegree = N := Polynomial.natDegree_map f
  have hsplit : (P.map f).Splits := IsAlgClosed.splits _
  have hcard : (P.map f).roots.card = N :=
      by rw [← nat_degree_map]; exact Polynomial.splits_iff_card_roots.mp hsplit
  have hcoeff : (P.map f).coeff j = (-1) ^ (N - j) * (P.map f).roots.esymm (N - j) := by
    rw [Polynomial.coeff_eq_esymm_roots_of_splits hsplit (by rw [nat_degree_map]; exact hj), nat_degree_map,
      (h_monic_4.map f).leadingCoeff, one_mul]
  let r : Fin (P.map f).roots.toList.length → AlgebraicClosure K := (P.map f).roots.toList.get
  have hr : Multiset.map r Finset.univ.val = (P.map f).roots := by
    rw [Fin.univ_val_map, List.ofFn_get, Multiset.coe_toList]
  have hlen : (P.map f).roots.toList.length = N := by rw [Multiset.length_toList, hcard]
  have hcomp : f.comp φ = (aeval (ι ∘ τ)).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [f]
    · intro i
      have := congrArg (fun h => ι (h (X i))) hφ
      simpa [f] using this
  have bounded_integral_power_and_root : ∀ i, W.eval₂ (aeval (ι ∘ τ)).toRingHom (r i) = 0 := fun i => by
    have hmem : r i ∈ (P.map f).roots := by rw [← Multiset.mem_toList]; exact List.get_mem _ _
    have h0 : Polynomial.eval (r i) (P.map f) = 0 :=
        (Polynomial.mem_roots (h_monic_4.map f).ne_zero).1 hmem
    have h2 := Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero hdvd h0
    rwa [Polynomial.map_map, hcomp, Polynomial.eval_map] at h2
  have hb1 : 2 * G g + 1 ≤ G^[3] g := by
    have h2g : 2 ≤ G^[1] g := by
      have := hG.grows_at_least_b_plus_two g; simp only [Function.iterate_one]; omega
    have h2 : 2 * G g ≤ G^[2] g := hG.entropy_subadditive (i := 1) h2g le_rfl
    exact hG.c_plus_8_le_C h2 (by have := hG.iterate_growth_bound_growing_function_iteration_bounds 2 g; omega)
  have hrs : ∀ i, bounded_dependence_with_constant (G^[3] g) (ι ∘ τ) (r i) := fun i => by
    refine ⟨(optionEquivLeft ℤ (Fin n)).symm W, ?_, ?_, ?_⟩
    · intro h; apply hW.1.ne_zero
      have := congrArg (optionEquivLeft ℤ (Fin n)) h
      simpa using this
    · refine mv_poly_approximation_monotone hb1 ((bounded_poly_closure_properties_holds (Fin n) (Fin n) (G g) (G g) 0
        0).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 _ ?_)
      rw [AlgEquiv.apply_symm_apply]; exact h_bound_99
    · rw [aeval_option_decomposition_approximation_height_integral, AlgEquiv.apply_symm_apply]
      exact bounded_integral_power_and_root i
  have hind : AlgebraicIndependent ℚ (ι ∘ τ) :=
    hτ.map' (f := IsScalarTower.toAlgHom ℚ K (AlgebraicClosure K)) (RingHom.injective _)
  let E' : alg_indep_data_algebraic_independence_bounding := { K := AlgebraicClosure K, τ := Fin n, y := ι ∘ τ, indep := hind }
  have hbe : (P.map f).roots.toList.length + 2 ^ (P.map f).roots.toList.length ≤ G^[3] g := by
    rw [hlen]
    have h2 : 2 ^ N ≤ G^[2] g := hG.two_pow_leq_growth (i := 1) hN
    exact hG.c_plus_8_le_C (hG.up (i := 1) hN (by norm_num)) h2
  have hq := (intro_hypothesis_2.2.1 E' (G^[3] g) (Fin (P.map f).roots.toList.length)).1 r (ι (P.coeff j : K))
      hrs
    ⟨C ((-1) ^ (N - j)) * MvPolynomial.esymm (Fin (P.map f).roots.toList.length) ℤ (N - j), 1, ?_,
        ?_,
      by simp, ?_⟩
  · rw [← Function.iterate_succ_apply' G 3 g] at hq
    exact approximation_ring_hom_preserved ι hq
  · exact mv_poly_approximation_monotone (by omega) (height_mul_approximation_height_integral (base_parameter_b (g := 0) ((-1) ^ (N - j)) (by simp [Int.natAbs_pow]))
      (height_esymm _ (N - j)))
  · simpa using base_parameter_b (σ := Fin (P.map f).roots.toList.length) (g := G^[3] g) 1
      (by rw [Int.natAbs_one]; exact Nat.one_le_two_pow)
  · have : ι (P.coeff j : K) = (P.map f).coeff j := by rw [Polynomial.coeff_map]; rfl
    rw [map_one, one_mul, this, hcoeff, map_mul, MvPolynomial.aeval_esymm_eq_multiset_esymm, hr]
    simp

theorem minpolyDiv_coeff_formula {L : Type} [Field L] [Algebra L K] {θ : K} (hθ : IsIntegral L θ) (i :
    ℕ) :
    (minpolyDiv L θ).coeff i = ∑ m ∈ Finset.range ((minpoly L θ).natDegree - i),
      algebraMap L K ((minpoly L θ).coeff (i + 1 + m)) * θ ^ m := by
  suffices h : ∀ k i, (minpoly L θ).natDegree - i = k → (minpolyDiv L θ).coeff i =
      ∑ m ∈ Finset.range k,
      algebraMap L K ((minpoly L θ).coeff (i + 1 + m)) * θ ^ m from h _ i rfl
  intro k
  induction k with
  | zero =>
    intro i hi
    rw [Finset.sum_range_zero]
    apply Polynomial.coeff_eq_zero_of_natDegree_lt
    have := natDegree_minpolyDiv_lt (R := L) hθ
    omega
  | succ k ih =>
    intro i hi
    rw [coeff_minpolyDiv, ih (i + 1) (by omega), Finset.sum_range_succ', Finset.sum_mul]
    simp only [pow_zero, mul_one, add_zero]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [pow_succ, show i + 1 + (m + 1) = i + 1 + 1 + m by omega]
    ring

theorem aeval_derivative_minpoly_formula {L : Type} [Field L] [Algebra L K] {θ : K} (hpos : 0 < (minpoly L
    θ).natDegree) :
    Polynomial.aeval θ (Polynomial.derivative (minpoly L θ)) =
        ∑ j ∈ Finset.range (minpoly L θ).natDegree,
      ((j : K) + 1) * algebraMap L K ((minpoly L θ).coeff (j + 1)) * θ ^ j := by
  rw [Polynomial.aeval_eq_sum_range' (Polynomial.natDegree_derivative_lt (by omega))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Polynomial.coeff_derivative, Algebra.smul_def, map_mul]
  simp only [map_add, map_natCast, map_one]
  ring

theorem span_by {d g : ℕ} (X : transcendence_basis_structure d) (hy : X.good_tuple_structure_truncated_gauge_approximation g X.y) : has_rational_expansion g X.τ := by
  refine ⟨X.basis.1, ?_, d + 2, hy.1, X.y, hy.2, X.top⟩
  have hinj : Function.Injective X.T := fun a b h => X.basis.1.injective (by simp [h])
  have := Fintype.card_le_of_injective _ hinj
  simp only [Fintype.card_fin] at this
  exact this.trans hy.1

theorem integral_element_in_valuation_subring_lift_preservation_main_theorems {n : ℕ} {z : Fin n →
    K} {O : ValuationSubring K} (hO : rationals_and_elements_in_valuation_subring O z) {ρ : K}
    (hρ : IsIntegral (ring z) ρ) : ρ ∈ O := by
  let S : Subalgebra ℚ K := { O.toSubring with algebraMap_mem' := fun q => by simpa using hO.1 q }
  have hle : ring z ≤ S := Algebra.adjoin_le (by rintro _ ⟨j, rfl⟩; exact hO.2 j)
  let φ : ring z →+* O :=
    { toFun := fun a => ⟨a, hle a.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hi : IsIntegral O ρ := IsIntegral.map_of_comp_eq φ (RingHom.id K) (by ext; rfl) hρ
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp hi
  rw [← hy]
  exact y.2

theorem monic_poly_integral_root {S : Subalgebra ℚ K} {p : Polynomial K} (hp : p.Monic) (hS : ∀ j,
    p.coeff j ∈ S)
    {t : K} (ht : p.eval t = 0) : IsIntegral S t := by
  obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic (f := algebraMap S K)
    ((Polynomial.lifts_iff_coeff_lifts p).2 fun j => ⟨⟨_, hS j⟩, rfl⟩) hp
  exact ⟨q, hqm, by rw [← Polynomial.eval_map, hq, ht]⟩

theorem aeval_scaled_inverse_in_ring {n : ℕ} (τ : Fin n → K) (l : Fin n) (P : MvPolynomial (Fin n) ℤ) (e : ℕ)
    (h : P.degreeOf l ≤ e) (hτ : τ l ≠ 0) :
    aeval τ P * (τ l)⁻¹ ^ e ∈ ring (Function.update τ l (τ l)⁻¹) := by
  classical
  have hmem : ∀ j, j ≠ l → τ j ∈ ring (Function.update τ l (τ l)⁻¹) := fun j hj => by
    have := Algebra.subset_adjoin (R := ℚ) (s := Set.range (Function.update τ l (τ l)⁻¹)) ⟨j, rfl⟩
    rwa [Function.update_of_ne hj] at this
  have hinv : (τ l)⁻¹ ∈ ring (Function.update τ l (τ l)⁻¹) := by
    have := Algebra.subset_adjoin (R := ℚ) (s := Set.range (Function.update τ l (τ l)⁻¹)) ⟨l, rfl⟩
    rwa [Function.update_self] at this
  rw [P.as_sum, map_sum, Finset.sum_mul]
  refine Subalgebra.sum_mem _ fun a ha => ?_
  have implies_hecke_eigenvec_and_sl2_triple_3 : a l ≤ e := (monomial_le_degreeOf l ha).trans h
  rw [aeval_monomial, Finsupp.prod_pow, ← Finset.mul_prod_erase _ _ (Finset.mem_univ l)]
  have h1 : (τ l)⁻¹ ^ e = (τ l)⁻¹ ^ (e - a l) * (τ l)⁻¹ ^ a l := by rw [← pow_add,
      Nat.sub_add_cancel implies_hecke_eigenvec_and_sl2_triple_3]
  have h2 : τ l ^ a l * (τ l)⁻¹ ^ a l = 1 := by rw [← mul_pow, mul_inv_cancel₀ hτ, one_pow]
  have key : algebraMap ℤ K (P.coeff a) * (τ l ^ a l * ∏ j ∈ Finset.univ.erase l, τ j ^ a j) *
      (τ l)⁻¹ ^ e
      = algebraMap ℤ K (P.coeff a) * (∏ j ∈ Finset.univ.erase l, τ j ^ a j) *
          (τ l)⁻¹ ^ (e - a l) := by
    rw [h1]
    linear_combination (algebraMap ℤ K (P.coeff a) * (∏ j ∈ Finset.univ.erase l, τ j ^ a j) *
      (τ l)⁻¹ ^ (e - a l)) * h2
  rw [key]
  refine Subalgebra.mul_mem _ (Subalgebra.mul_mem _ ?_ ?_) (Subalgebra.pow_mem _ hinv _)
  · rw [eq_intCast]; exact intCast_mem _ _
  · exact Subalgebra.prod_mem _ fun j hj =>
      Subalgebra.pow_mem _ (hmem j (Finset.ne_of_mem_erase hj)) _

theorem W_relation_implies_integral {n : ℕ} {τ : Fin n →
    K} {θ : K} {W : Polynomial (MvPolynomial (Fin n) ℤ)}
    (hW : monic_root_nondeg_deriv τ θ W) : IsIntegral (ring τ) θ := by
  refine monic_poly_integral_root (p := W.map (aeval τ).toRingHom) (hW.1.map _) (fun j => ?_) ?_
  · rw [Polynomial.coeff_map]; exact aeval_mem_ring_hom τ _
  · rw [Polynomial.eval_map]; exact hW.2.1

theorem scaled_theta_integral_over_inverted_ring {n : ℕ} {τ : Fin n → K} {θ : K} {W : Polynomial (MvPolynomial (Fin n) ℤ)}
    (hW : monic_root_nondeg_deriv τ θ W) {D : ℕ} (hD : ∀ k,
        (W.coeff k).totalDegree ≤ D) (l : Fin n) (hτ : τ l ≠ 0) :
    IsIntegral (ring (Function.update τ l (τ l)⁻¹)) (θ * (τ l)⁻¹ ^ D) := by
  have hm := hW.1.map (aeval τ).toRingHom
  refine monic_poly_integral_root (p := (W.map (aeval τ).toRingHom).scaleRoots ((τ l)⁻¹ ^ D))
    ((Polynomial.monic_scaleRoots_iff _).2 hm) (fun j => ?_) ?_
  · rw [Polynomial.coeff_scaleRoots, hW.1.natDegree_map, Polynomial.coeff_map, ← pow_mul]
    refine aeval_scaled_inverse_in_ring τ l _ _ ?_ hτ
    by_cases hj : j < W.natDegree
    · exact (MvPolynomial.degreeOf_le_totalDegree _ _).trans ((hD j).trans
        (Nat.le_mul_of_pos_right _ (by omega)))
    · rcases (not_lt.mp hj).eq_or_lt with h | h
      · rw [← h, hW.1.coeff_natDegree]; simp
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt h]; simp
  · have h0 : Polynomial.eval₂ (RingHom.id K) θ (W.map (aeval τ).toRingHom) = 0 := by
      rw [← Polynomial.eval, Polynomial.eval_map]; exact hW.2.1
    have := Polynomial.scaleRoots_eval₂_eq_zero (RingHom.id K) (s := (τ l)⁻¹ ^ D) h0
    rw [Polynomial.eval, mul_comm]; exact this

theorem quotient_integral_over_inverted_ring (h_divisor_2 : derivation_logarithmic_matrix.valuation_construction_from_transcendence_basis_derivation_logarithmic_matrix_3) {d : ℕ} (X : transcendence_basis_structure d) {x : X.K} (hx : IsIntegral
    (ring X.τ) x)
    (g : ℕ) (degree_bound_eq_2 : ∀ l O, inverse_update_valuation_condition X.τ l O → x / X.τ l ^ g ∈ O) (l : Fin X.n) :
    IsIntegral (ring (Function.update X.τ l (X.τ l)⁻¹)) (x / X.τ l ^ g) := by
  classical
  set τ' := Function.update X.τ l (X.τ l)⁻¹ with hτ'
  have hind : AlgebraicIndependent ℚ τ' :=
    bounded_height_framework.distance_completeness.alg_indep_inversion_adjoin.algebraic_independent_invert_one_element X.basis.1 l
  by_contra hni
  have not_integral : ¬ IsIntegral (Algebra.adjoin (⊥ : IntermediateField ℚ X.K) (Set.range τ')) (x / X.τ
      l ^ g) := by
    intro h; apply hni
    have : IsIntegral ((Algebra.adjoin (⊥ : IntermediateField ℚ X.K) (Set.range
        τ')).restrictScalars ℚ)
      (x / X.τ l ^ g) := h
    rwa [adjoin_restrict_scalars] at this
  have hfg := fg_top_preservation_integrality_adjoin_valuation X.y X.top
  have hbasis := transcendence_basis_bot_to X.basis l
  obtain ⟨q, v, R, B, e, hq, frame_derivative_formula, h_val_pos, hR, hB, -, b_le_g_sub_u, -⟩ := h_divisor_2 X.K ⊥ hfg X.n τ' hbasis _ not_integral
  have h_eventually_bound_2 : ∀ r ∈ R, v r ≤ 1 := fun r hr => b_le_g_sub_u r ((hB r).2 (isIntegral_algebraMap (x := (⟨r,
      hr⟩ : R))))
  have integral_valued_implies_bounded_denominator : ¬ q ∣ 1 := fun h => hq.not_isUnit (isUnit_of_dvd_one h)
  have coefficients_realizable_as_mvpolynomials : ∀ p, v (MvPolynomial.aeval τ' p) ≤ 1 := fun p => h_eventually_bound_2 _ ((hR _).2 ⟨p, 1, integral_valued_implies_bounded_denominator,
      by simp⟩)
  have hunit : ∀ c, ¬ q ∣ c → v (MvPolynomial.aeval τ' c) = 1 := fun c hc => by
    have hc0 : MvPolynomial.aeval τ' c ≠ 0 := fun h0 => hc (by
      rw [hbasis.1 (h0.trans (map_zero _).symm)]; exact dvd_zero q)
    have h1 := coefficients_realizable_as_mvpolynomials c
    have h2 : v (MvPolynomial.aeval τ' c)⁻¹ ≤ 1 :=
      h_eventually_bound_2 _ ((hR _).2 ⟨1, c, hc, by rw [map_one, inv_mul_cancel₀ hc0]⟩)
    rw [map_inv₀] at h2
    exact le_antisymm h1 ((inv_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff v).2 hc0))).1 h2)
  have hequiv := Valuation.isEquiv_valuation_valuationSubring v
  have hC : ∀ r : ℚ, (r : X.K) ∈ v.valuationSubring := fun r => by
    have := coefficients_realizable_as_mvpolynomials (MvPolynomial.C (algebraMap ℚ (⊥ : IntermediateField ℚ X.K) r))
    rw [MvPolynomial.aeval_C, ← IsScalarTower.algebraMap_apply, eq_ratCast] at this
    exact (v.mem_valuationSubring_iff _).2 this
  have in_valuation_ring_2 : ∀ j, τ' j ∈ v.valuationSubring := fun j => by
    have := coefficients_realizable_as_mvpolynomials (MvPolynomial.X j)
    rw [MvPolynomial.aeval_X] at this
    exact (v.mem_valuationSubring_iff _).2 this
  have hρ : x / X.τ l ^ g ∈ v.valuationSubring := by
    by_cases q_ne_zero_2 : q ∣ MvPolynomial.X l
    · refine degree_bound_eq_2 l _ fun h => ⟨⟨hC, in_valuation_ring_2⟩, ?_, fun c _ hc => ?_⟩
      · obtain ⟨r, hr⟩ := q_ne_zero_2
        have h1 : v (τ' l) ≤ v (MvPolynomial.aeval τ' q) := by
          have : τ' l = MvPolynomial.aeval τ' q * MvPolynomial.aeval τ' r := by
            rw [← map_mul, ← hr, MvPolynomial.aeval_X]
          rw [this, map_mul]; exact mul_le_of_le_one_right' (coefficients_realizable_as_mvpolynomials r)
        exact hequiv.lt_one_iff_lt_one.1 (h1.trans_lt h_val_pos)
      · obtain ⟨u, hu, q_le_u⟩ := MvPolynomial.dvd_X_iff_exists.1 q_ne_zero_2
        have hqX : q = u • MvPolynomial.X l := by
          rcases q_le_u with h | h
          · exact absurd (h ▸ hu.map MvPolynomial.C) hq.not_isUnit
          · exact h
        have bounded_height_bound : (MvPolynomial.X l : MvPolynomial (Fin X.n) (⊥ : IntermediateField ℚ X.K)) ∣ q :=
          ⟨MvPolynomial.C u, by rw [hqX, MvPolynomial.smul_eq_C_mul, mul_comm]⟩
        have hnd : ¬ q ∣ MvPolynomial.map (algebraMap ℤ (⊥ : IntermediateField ℚ X.K)) c :=
          fun hd => hc (variable_divisibility_lift l c (dvd_trans bounded_height_bound hd))
        have := hunit _ hnd
        rw [MvPolynomial.aeval_map_algebraMap] at this
        exact hequiv.eq_one_iff_eq_one.1 this
    · have hl : v (τ' l) = 1 := by
        have := hunit (MvPolynomial.X l) q_ne_zero_2
        rwa [MvPolynomial.aeval_X] at this
      have equiv_witness : v (X.τ l) = 1 := by
        have : τ' l = (X.τ l)⁻¹ := Function.update_self _ _ _
        rw [this, map_inv₀] at hl; exact inv_eq_one.1 hl
      have h_x_ne_zero : x ∈ v.valuationSubring := by
        refine integral_element_in_valuation_subring_lift_preservation_main_theorems (z := X.τ) ⟨hC, fun j => ?_⟩ hx
        by_cases hj : j = l
        · subst hj; exact (v.mem_valuationSubring_iff _).2 equiv_witness.le
        · have : τ' j = X.τ j := Function.update_of_ne hj _ _
          rw [← this]; exact in_valuation_ring_2 j
      rw [Valuation.mem_valuationSubring_iff] at h_x_ne_zero ⊢
      rw [map_div₀, map_pow, equiv_witness, one_pow, div_one]; exact h_x_ne_zero
  rw [Valuation.mem_valuationSubring_iff] at hρ
  exact absurd frame_derivative_formula (not_lt.mpr hρ)

theorem trace_representation_bounded_degree {n : ℕ} {τ : Fin n → K} (hτ : AlgebraicIndependent ℚ τ) {x θ : K}
    (hx : IsIntegral (ring τ) x) (hθ : IsIntegral (ring τ) θ) {g D : ℕ}
    (hxl : ∀ l, IsIntegral (ring (Function.update τ l (τ l)⁻¹)) (x / τ l ^ g))
    (theta_sum_eq_c_times_x : ∀ l, IsIntegral (ring (Function.update τ l (τ l)⁻¹)) (θ * (τ l)⁻¹ ^ D)) (i : ℕ) :
    ∃ P : MvPolynomial (Fin n) ℚ, aeval τ P =
      ((Algebra.trace (IntermediateField.adjoin ℚ (Set.range τ)) K (x * θ ^ i) :
        IntermediateField.adjoin ℚ (Set.range τ)) : K) ∧ ∀ l, P.degreeOf l ≤ g + i * D := by
  classical
  have val_le_one_imp_mem : ∀ {z : Fin n → K} {ρ : K}, IsIntegral (ring z) ρ → ∀ O : ValuationSubring K,
      (∀ c : ℚ, algebraMap ℚ K c ∈ O) → (∀ i, z i ∈ O) → ρ ∈ O :=
    fun hρ O h1 h2 => integral_element_in_valuation_subring_lift_preservation_main_theorems ⟨fun q => by simpa using h1 q, h2⟩ hρ
  have ht := bounded_height_framework.distance_completeness.alg_indep_inversion_adjoin.trace_of_valuation_bounded_element_in_adjoin hτ
    (L := IntermediateField.adjoin ℚ (Set.range τ)) rfl (val_le_one_imp_mem (hx.mul (hθ.pow i)))
  rw [Algebra.adjoin_range_eq_range_aeval] at ht
  obtain ⟨P, hP⟩ := ht
  refine ⟨P, hP, fun l => ?_⟩
  apply bounded_height_framework.distance_completeness.alg_indep_inversion_adjoin.degree_bound_via_adjoin_inverse hτ l
  have hL' : IntermediateField.adjoin ℚ (Set.range τ) =
      IntermediateField.adjoin ℚ (Set.range (Function.update τ l (τ l)⁻¹)) :=
    (bounded_height_framework.distance_completeness.alg_indep_inversion_adjoin.adjoin_invariant_under_inverting_one_element τ l).symm
  have hc : (τ l)⁻¹ ^ (g + i * D) ∈ IntermediateField.adjoin ℚ (Set.range τ) :=
    pow_mem (inv_mem (IntermediateField.subset_adjoin ℚ (Set.range τ) (Set.mem_range_self l))) _
  have hf : (x / τ l ^ g) * (θ * (τ l)⁻¹ ^ D) ^ i =
      (⟨_, hc⟩ : IntermediateField.adjoin ℚ (Set.range τ)) • (x * θ ^ i) := by
    rw [Algebra.smul_def, IntermediateField.algebraMap_apply, div_eq_mul_inv, ← inv_pow]
    ring
  have := bounded_height_framework.distance_completeness.alg_indep_inversion_adjoin.trace_of_valuation_bounded_element_in_adjoin
    (bounded_height_framework.distance_completeness.alg_indep_inversion_adjoin.algebraic_independent_invert_one_element hτ l) hL'
    (val_le_one_imp_mem ((hxl l).mul ((theta_sum_eq_c_times_x l).pow i)))
  rw [hf, map_smul, smul_eq_mul, IntermediateField.coe_mul, ← hP, mul_comm] at this
  exact this

theorem trace_decomposition_existence {G : ℕ → ℕ} (intro_hypothesis_2 : has_nat_size.entropy_admissibility G) (hG : good_function_structure_probabilistic_independence_bounds G) {g n : ℕ} {τ : Fin n → K}
    (hτ : AlgebraicIndependent ℚ τ) {θ : K} {W : Polynomial (MvPolynomial (Fin n) ℤ)}
    (hW : monic_root_nondeg_deriv τ θ W) (h_bound_99 : bounded_univariate_poly_of_mv (G g) W) (hθ : bounded_dependence_with_constant (G g) τ θ) :
    ∃ k ≤ G g, ∃ δ : Fin k → K, (∀ i, bounded_dependence_with_constant (G^[6] g) τ (δ i)) ∧ ∀ x, x = ∑ i : Fin k,
      ((Algebra.trace (IntermediateField.adjoin ℚ (Set.range τ)) K (x * θ ^ (i : ℕ)) :
        IntermediateField.adjoin ℚ (Set.range τ)) : K) * δ i := by
  classical
  obtain ⟨hpos, total_coeff_degree, hD0, exp_nilpotent_intertiner⟩ := minpoly_degree_and_trace_expansion hW
  have h_y_prop_2 : IsIntegral (IntermediateField.adjoin ℚ (Set.range τ)) θ := by
    by_contra h; rw [minpoly.eq_zero h] at hpos; simp at hpos
  set P := minpoly (IntermediateField.adjoin ℚ (Set.range τ)) θ with h_p_def_4
  set N := P.natDegree with card_def_2
  have hN : N ≤ G g := total_coeff_degree.trans h_bound_99.1
  refine ⟨N, hN, fun i => (minpolyDiv (IntermediateField.adjoin ℚ (Set.range τ)) θ).coeff i /
    Polynomial.aeval θ (Polynomial.derivative P), fun i => ?_, exp_nilpotent_intertiner⟩
  let w : Option (Fin (N + 1)) → K := fun o =>
    o.elim θ fun j => algebraMap (IntermediateField.adjoin ℚ (Set.range τ)) K (P.coeff j)
  have h_vanishing_lift_2 : 4 * N + 1 ≤ G^[4] g := by
    have a1 : N + N ≤ G^[2] g := hG.c_plus_8_le_C (i := 1) hN hN
    have a2 : (N + N) + (N + N) ≤ G^[3] g := hG.c_plus_8_le_C a1 a1
    have a0 : 1 ≤ G^[3] g := by have := hG.iterate_growth_bound_growing_function_iteration_bounds 3 g; omega
    have a3 : (N + N) + (N + N) + 1 ≤ G^[4] g := hG.c_plus_8_le_C a2 a0
    omega
  have hw : ∀ o, bounded_dependence_with_constant (G^[4] g) τ (w o) := by
    rintro (_ | j)
    · exact evaluation_divisibility_monotone (hG.lift_iterate_monotone (i := 1) (by norm_num) le_rfl) hθ
    · exact iterate_coeff_minpoly_integral intro_hypothesis_2 hG hτ hW h_bound_99 j
  let EB : alg_indep_data_algebraic_independence_bounding := { K := K, τ := Fin n, y := τ, indep := hτ }
  have h_sum_bound_22 : aeval w (∑ j : Fin N, C ((j : ℤ) + 1) * X (some ⟨j + 1, by omega⟩) *
      X none ^ (j : ℕ) :
      MvPolynomial (Option (Fin (N + 1))) ℤ) = Polynomial.aeval θ (Polynomial.derivative P) := by
    rw [aeval_derivative_minpoly_formula hpos, Finset.sum_range (fun j => ((j : K) + 1) *
      algebraMap (IntermediateField.adjoin ℚ (Set.range τ)) K (P.coeff (j + 1)) * θ ^ j)]
    simp only [map_sum, map_mul, map_pow, aeval_X, aeval_C, w, Option.elim]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp
  have h_sum_eq_4 : aeval w (∑ m : Fin (N - i), X (some ⟨i + 1 + m, by omega⟩) * X none ^ (m : ℕ) :
      MvPolynomial (Option (Fin (N + 1))) ℤ) =
      (minpolyDiv (IntermediateField.adjoin ℚ (Set.range τ)) θ).coeff i := by
    rw [minpolyDiv_coeff_formula h_y_prop_2, Finset.sum_range (fun m => algebraMap
      (IntermediateField.adjoin ℚ (Set.range τ)) K (P.coeff (i + 1 + m)) * θ ^ m)]
    simp only [map_sum, map_mul, map_pow, aeval_X, w, Option.elim]
    rfl
  have hq := (intro_hypothesis_2.2.1 EB (G^[4] g) (Option (Fin (N + 1)))).1 w
    ((minpolyDiv (IntermediateField.adjoin ℚ (Set.range τ)) θ).coeff i /
      Polynomial.aeval θ (Polynomial.derivative P)) hw
    ⟨∑ m : Fin (N - i), X (some ⟨i + 1 + m, by omega⟩) * X none ^ (m : ℕ),
      ∑ j : Fin N, C ((j : ℤ) + 1) * X (some ⟨j + 1, by omega⟩) * X none ^ (j : ℕ), ?_, ?_, ?_, ?_⟩
  · rw [← Function.iterate_succ_apply' G 4 g] at hq
    exact evaluation_divisibility_monotone (hG.lift_iterate_monotone (by norm_num) le_rfl) hq
  · have := (height_finset_sum_prod_approximation_height_integral (g := N) (Finset.univ : Finset (Fin (N - i)))
      (fun m : Fin (N - i) => (X (some ⟨i + 1 + m, by omega⟩) * X none ^ (m : ℕ) :
        MvPolynomial (Option (Fin (N + 1))) ℤ))
      fun m _ => mv_poly_approximation_monotone (by have := m.2; omega) (height_mul_approximation_height_integral (X_is_unit _) (height_pow_approximation_height_integral (X_is_unit none) (m : ℕ)))).1
    simp only [Finset.card_univ, Fintype.card_fin] at this
    exact mv_poly_approximation_monotone (by omega) this
  · have := (height_finset_sum_prod_approximation_height_integral (g := N + 1 + N) (Finset.univ : Finset (Fin N))
      (fun j : Fin N => (C ((j : ℤ) + 1) * X (some ⟨j + 1, by omega⟩) * X none ^ (j : ℕ) :
        MvPolynomial (Option (Fin (N + 1))) ℤ))
      fun j _ => mv_poly_approximation_monotone (by have := j.2; omega) (height_mul_approximation_height_integral (height_mul_approximation_height_integral (base_parameter_b (g := N) ((j : ℤ) + 1) (by
        have := j.2
        have h2 : N < 2 ^ N := Nat.lt_two_pow_self
        omega)) (X_is_unit _)) (height_pow_approximation_height_integral (X_is_unit none) (j : ℕ)))).1
    simp only [Finset.card_univ, Fintype.card_fin] at this
    exact mv_poly_approximation_monotone (by omega) this
  · rw [h_sum_bound_22]; exact hD0
  · rw [h_sum_bound_22, h_sum_eq_4, mul_div_cancel₀ _ hD0]

theorem product_times_integral_element {G : ℕ → ℕ} (intro_hypothesis_2 : has_nat_size.entropy_admissibility G) {b n E : ℕ} {τ : Fin n → K}
    (hτ : AlgebraicIndependent ℚ τ) (hb : 1 + n *
        E ≤ b) (hb2 : 2 ≤ b) {δ : K} (hδ : bounded_dependence_with_constant b τ δ) (α : Fin n → Fin (E + 1)) :
    bounded_dependence_with_constant (G b) τ ((∏ l, τ l ^ (α l : ℕ)) * δ) := by
  let EB : alg_indep_data_algebraic_independence_bounding := { K := K, τ := Fin n, y := τ, indep := hτ }
  let w : Option (Fin n) → K := fun o => o.elim δ τ
  have hw : ∀ o, bounded_dependence_with_constant b EB.y (w o) := by
    rintro (_ | j)
    · exact hδ
    · refine ⟨X none - X (some j), sub_ne_zero.mpr (X_injective.ne (by simp)), ?_, by simp [w, EB]⟩
      rw [sub_eq_add_neg]
      exact mv_poly_approximation_monotone (by omega) (height_add_approximation_height_integral (X_is_unit _) (neg_poly_height_bound (X_is_unit _)))
  refine (intro_hypothesis_2.2.1 EB b (Option (Fin n))).1 w _ hw
    ⟨X none * ∏ l, X (some l) ^ (α l : ℕ), 1, ?_, ?_, by simp, ?_⟩
  · have hp : bounded_height_number_field_structure (Finset.univ.card * E) (∏ l : Fin n,
      (X (some l) : MvPolynomial (Option (Fin n)) ℤ) ^ (α l : ℕ)) :=
      (height_finset_sum_prod_approximation_height_integral _ _ fun l _ =>
          mv_poly_approximation_monotone (by have := (α l).2; simp; omega) (height_pow_approximation_height_integral (X_is_unit (some l)) (α l : ℕ))).2
    simp only [Finset.card_univ, Fintype.card_fin] at hp
    exact mv_poly_approximation_monotone (by omega) (height_mul_approximation_height_integral (X_is_unit none) hp)
  · simpa using base_parameter_b (σ := Option (Fin n)) (g :=
      b) 1 (by rw [Int.natAbs_one]; exact Nat.one_le_two_pow)
  · simp [w, mul_comm]

end approximation_height_integral

theorem approximation_height_integral : lift_preserves_property_a_lift_preservation_main_theorems := by
  intro h_divisor_2 G G' hL intro_hypothesis_2 symplectic_faithful g d X hy
  have hG := hL.1
  have homogeneous_submodule_as_span := approximation_height_integral.span_by X hy
  obtain ⟨θ, W, hW, h_bound_99, hθ⟩ := symplectic_faithful g X.K X.n X.τ homogeneous_submodule_as_span
  obtain ⟨k, hk, δ, hδ, exp_nilpotent_intertiner⟩ := approximation_height_integral.trace_decomposition_existence intro_hypothesis_2 hG X.basis.1 hW h_bound_99 hθ
  have theta_is_integral_2 := approximation_height_integral.W_relation_implies_integral hW
  set E := g + k * G g with hE
  let e : Fin k × (Fin X.n → Fin (E + 1)) → X.K := fun p => (∏ l, X.τ l ^ ((p.2 l : ℕ))) * δ p.1
  let eqv := Fintype.equivFin (Fin k × (Fin X.n → Fin (E + 1)))
  have from_membership : k ≤ G^[1] g := hk
  have hn : X.n ≤ G^[1] g := homogeneous_submodule_as_span.2.1.trans (hG.le_iterate_self 1 g)
  have implies_euclidean_plane : E ≤ G^[3] g := by
    have h1 : k * G g ≤ G^[2] g := hG.entropy_subadditive (i := 1) from_membership le_rfl
    have h2 : g ≤ G^[2] g := hG.le_iterate_self 2 g
    exact hG.c_plus_8_le_C h2 h1
  refine ⟨Fintype.card (Fin k × (Fin X.n → Fin (E + 1))), e ∘ eqv.symm, ⟨?_, ?_⟩, ?_⟩
  · simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_fun]
    have h1 : E + 1 ≤ G^[4] g := hG.c_plus_8_le_C implies_euclidean_plane (by have := hG.iterate_growth_bound_growing_function_iteration_bounds 3 g; omega)
    have h2 : (E + 1) ^ X.n ≤ G^[5] g := hG.two_pow_q_le_C h1 (hG.up hn (by norm_num))
    have h3 : k * (E + 1) ^ X.n ≤ G^[6] g := hG.entropy_subadditive (hG.up from_membership (by norm_num)) h2
    exact hL.le h3 (by norm_num)
  · intro p
    have hb : 1 + X.n * E ≤ G^[6] g := by
      have h1 : X.n * E ≤ G^[4] g := hG.entropy_subadditive (hG.up hn (by norm_num)) implies_euclidean_plane
      have h2 : 1 + X.n * E ≤ G^[5] g := hG.c_plus_8_le_C (by have := hG.iterate_growth_bound_growing_function_iteration_bounds 4 g; omega) h1
      exact hG.up h2 (by norm_num)
    exact approximation_height_integral.evaluation_divisibility_monotone (hL.le (i :=
        7) (Function.iterate_succ_apply' G 6 g).ge (by norm_num))
      (approximation_height_integral.product_times_integral_element intro_hypothesis_2 X.basis.1 hb (by have := hG.iterate_growth_bound_growing_function_iteration_bounds 6 g; omega)
          (hδ _) _)
  · intro x hx degree_bound_eq_2
    have hxl := fun l => approximation_height_integral.quotient_integral_over_inverted_ring h_divisor_2 X hx g degree_bound_eq_2 l
    have theta_sum_eq_c_times_x := fun l => approximation_height_integral.scaled_theta_integral_over_inverted_ring hW (D := G g) (fun j => (h_bound_99.2 j).1) l
      (X.basis.1.ne_zero l)
    rw [exp_nilpotent_intertiner x]
    refine Submodule.sum_mem _ fun i _ => ?_
    obtain ⟨P, hP, total_coeff_degree⟩ := approximation_height_integral.trace_representation_bounded_degree X.basis.1 hx theta_is_integral_2 hxl theta_sum_eq_c_times_x i
    rw [← hP, P.as_sum, map_sum, Finset.sum_mul]
    refine Submodule.sum_mem _ fun a ha => ?_
    have implies_hecke_eigenvec_and_sl2_triple_3 : ∀ l, a l < E + 1 := fun l => by
      have h1 := (monomial_le_degreeOf l ha).trans (total_coeff_degree l)
      have h2 : (i : ℕ) * G g ≤ k * G g := Nat.mul_le_mul_right _ i.2.le
      omega
    have hmem : e (i, fun l => ⟨a l, implies_hecke_eigenvec_and_sl2_triple_3 l⟩) ∈ span_closed (e ∘ eqv.symm) :=
      Submodule.subset_span ⟨eqv (i, fun l => ⟨a l, implies_hecke_eigenvec_and_sl2_triple_3 l⟩), by simp⟩
    have : aeval X.τ (monomial a (P.coeff a)) * δ i = P.coeff a • e (i, fun l => ⟨a l, implies_hecke_eigenvec_and_sl2_triple_3 l⟩) := by
      simp only [e, aeval_monomial, Finsupp.prod_pow, Algebra.smul_def]
      ring
    rw [this]
    exact Submodule.smul_mem _ _ hmem

end bounded_height_framework.height_bound_conjectures_2.reduction_axioms
