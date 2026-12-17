import Proofs.witt_vector_valuation_transfer
import Proofs.valuation_bound_derivations
set_option autoImplicit false

noncomputable section

open MvPolynomial derivation_frame_existence derivation_frame_existence.matrix_lift_to_mv_polynomial Matrix IntermediateField

namespace ideal_saturation_main_theorems.B.existence_of_good_step
section
variable {k E R ι : Type} [Field k] [Field E] [Field R] [Algebra E R]

theorem adjoin_finite_witness_derivation_chain_rule_assembly {U : Set R} {a : R} (h : a ∈ adjoin E U) : ∃ T : Set E, T.Finite ∧ ∀ F : Subfield R, U ⊆ F → (∀ t ∈ T, algebraMap E R t ∈ F) → a ∈ F := by
  induction h using adjoin_induction with
  | mem x hx => exact ⟨∅, Set.finite_empty, fun F u _ => u hx⟩
  | algebraMap x => exact ⟨{x}, Set.finite_singleton x, fun F _ v => v x rfl⟩
  | inv x _ u => exact u.imp fun T h => ⟨h.1, fun F u v => inv_mem (h.2 F u v)⟩
  | add x y _ _ u v =>
    obtain ⟨T, a, b⟩ := u
    obtain ⟨T', a', b'⟩ := v
    exact ⟨T ∪ T', a.union a', fun F u v => add_mem (b F u fun t m => v t (.inl m)) (b' F u fun t m => v t (.inr m))⟩
  | mul x y _ _ u v =>
    obtain ⟨T, a, b⟩ := u
    obtain ⟨T', a', b'⟩ := v
    exact ⟨T ∪ T', a.union a', fun F u v => mul_mem (b F u fun t m => v t (.inl m)) (b' F u fun t m => v t (.inr m))⟩

variable [Algebra k E] [Algebra k R] [IsScalarTower k E R]
theorem holds_commutation_under_algebra_map {w : ι → R} (h : ∀ f : MvPolynomial ι E, aeval w f = 0 → f ∈ Ideal.span (map (algebraMap k E) '' {g | aeval w g = 0})) {c : E}
    (m : algebraMap E R c ∈ adjoin k (Set.range w)) : ∃ a, algebraMap k E a = c := by
  classical
  obtain ⟨π, hπ⟩ := (Algebra.linearMap k E).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (algebraMap k E).injective)
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : MvPolynomial ι E →+ MvPolynomial ι k, ∀ f α, (Φ f).coeff α = π (f.coeff α) :=
    ⟨⟨⟨AddMonoidAlgebra.map π.toAddMonoidHom, by simp⟩, fun f g => MvPolynomial.ext _ _ fun α => by simp⟩, fun f α => by simp⟩
  have p1 : ∀ g f, Φ (map (algebraMap k E) g * f) = g * Φ f := fun g f => MvPolynomial.ext _ _ fun α => by
    simp only [hΦ, coeff_mul, coeff_map, map_sum, ← Algebra.smul_def, map_smul, smul_eq_mul]
  have p2 : ∀ a, Φ (C a) = C (π a) := fun a => MvPolynomial.ext _ _ fun α => by rw [hΦ, coeff_C, coeff_C, apply_ite π, map_zero]
  have main_composite_result_height_bounds : ∀ f ∈ Ideal.span (map (algebraMap k E) '' {g | aeval w g = 0}), ∀ g, aeval w (Φ (f * g)) = 0 := fun f m => by
    induction m using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨x, m, rfl⟩ := hx
      exact fun g => by rw [p1, map_mul, m, zero_mul]
    | zero => simp
    | add x y _ _ u v => exact fun g => by rw [add_mul, map_add, map_add, u, v, add_zero]
    | smul c x _ u => exact fun g => by rw [smul_eq_mul, mul_comm c, mul_assoc]; exact u _
  obtain ⟨r, s, e⟩ := (mem_adjoin_range_iff k w _).1 m
  by_cases z : aeval w s = 0
  · rw [z, div_zero, map_eq_zero] at e
    exact ⟨0, (map_zero _).trans e.symm⟩
  have := main_composite_result_height_bounds _ (h (map (algebraMap k E) r * C 1 - map (algebraMap k E) s * C c) (by simp [aeval_map_algebraMap, e, mul_div_cancel₀ _ z])) 1
  rw [mul_one, map_sub, p1, p1, p2, p2, show π 1 = 1 by simpa using LinearMap.congr_fun hπ 1] at this
  refine ⟨π c, (algebraMap E R).injective ?_⟩
  rw [e, ← IsScalarTower.algebraMap_apply, eq_div_iff z, mul_comm]
  exact (sub_eq_zero.1 (by simpa using this)).symm

theorem make_instance (k : Type) [Field k] [Algebra k E] [IsAlgClosed E] {H : Type} [Finite H] {N : ℕ} (x : H → Fin N → R) (hx : ∀ h, adjoin E {w | ∃ i j, w = x h i / x h j} = ⊤)
    {T : Set E} (hT : T.Finite) : ∃ (E₀ : IntermediateField k E) (R₀ : IntermediateField E₀ R) (x₀ : H → Fin N → R₀), E₀.FG ∧ T ⊆ E₀ ∧ (∀ h i, (x₀ h i : R) = x h i) ∧
      derivation_approximation_framework.algebraic_elements_in_bottom E₀ R₀ ∧ ∀ h, adjoin E₀ {w | ∃ i j, w = x₀ h i / x₀ h j} = ⊤ := by
  classical
  choose S s1 s2 using fun u : H × H × Fin N => adjoin_finite_witness_derivation_chain_rule_assembly ((hx u.1).ge (mem_top (x := x u.2.1 u.2.2)))
  obtain ⟨g, hg⟩ := IsNoetherian.noetherian (RingHom.ker (aeval (R := E) fun u : H × Fin N => x u.1 u.2))
  obtain ⟨E₀, fg, t1, t2, bound_on_bind_one_pow_height_bound_parameters⟩ : ∃ E₀ : IntermediateField k E, E₀.FG ∧ T ⊆ E₀ ∧ (∀ u, S u ⊆ E₀) ∧ ∀ f ∈ g, ↑f.coeffs ⊆ (E₀ : Set E) :=
    ⟨adjoin k (T ∪ ((⋃ u, S u) ∪ g.biUnion coeffs)), fg_adjoin_of_finite (hT.union ((Set.finite_iUnion s1).union (Finset.finite_toSet _))),
      fun t m => subset_adjoin _ _ (.inl m), fun u t m => subset_adjoin _ _ (.inr (.inl (Set.mem_iUnion.2 ⟨u, m⟩))),
      fun f m t n => subset_adjoin _ _ (.inr (.inr (Finset.mem_biUnion.2 ⟨f, m, n⟩)))⟩
  refine ⟨E₀, adjoin E₀ (Set.range fun u : H × Fin N => x u.1 u.2), fun h i => ⟨x h i, subset_adjoin _ _ ⟨(h, i), rfl⟩⟩, fg, t1, fun _ _ => rfl, fun a ha => ?_, fun h => ?_⟩
  · obtain ⟨c, e⟩ : ∃ c, algebraMap E R c = a := by
      have := ((ha.algHom (IntermediateField.val _)).tower_top E).isIntegral
      exact minpoly.mem_range_of_degree_eq_one E _ (IsAlgClosed.degree_eq_one_of_irreducible E (minpoly.irreducible this))
    obtain ⟨b, rfl⟩ := holds_commutation_under_algebra_map (k := E₀) (fun f m => Ideal.span_mono (fun q n => by
      obtain ⟨q, rfl⟩ := (mem_range_map_iff_coeffs_subset (f := algebraMap E₀ E)).2 fun t u => ⟨⟨t, bound_on_bind_one_pow_height_bound_parameters q n u⟩, rfl⟩
      exact ⟨q, (aeval_map_algebraMap E _ q).symm.trans (hg.le (Ideal.subset_span n)), rfl⟩) (hg.ge m)) (e ▸ a.2)
    exact mem_bot.2 ⟨b, Subtype.ext e⟩
  · refine map_injective (IntermediateField.val _) (le_antisymm (map_mono _ le_top) ?_)
    rw [← AlgHom.fieldRange_eq_map, fieldRange_val, adjoin_le_iff, Set.range_subset_iff]
    intro u
    rw [SetLike.mem_coe, ← mem_toSubfield]
    refine s2 (h, u) _ ?_ fun t m => IntermediateField.algebraMap_mem _ (⟨t, t2 _ m⟩ : E₀)
    rintro _ ⟨i, j, rfl⟩
    exact ⟨_, subset_adjoin _ _ ⟨i, j, rfl⟩, rfl⟩

theorem degree_2 [Algebra.IsAlgebraic k E] (F : IntermediateField k R) (h : adjoin E (F : Set R) = ⊤) : Algebra.trdeg E R = Algebra.trdeg k F := by
  have : Algebra.IsAlgebraic F R := ⟨fun a => by
    obtain ⟨T, -, e⟩ := adjoin_finite_witness_derivation_chain_rule_assembly (h.ge (mem_top (x := a)))
    exact mem_algebraicClosure_iff.1 (e (algebraicClosure F R).toSubfield (fun y m => (algebraicClosure F R).algebraMap_mem ⟨y, m⟩)
      fun t _ => mem_algebraicClosure_iff.2 ((Algebra.IsAlgebraic.isAlgebraic (R := k) t).algebraMap.tower_top F))⟩
  have := (trdeg_add_eq k E (A := R)).trans (trdeg_add_eq k F).symm
  rwa [trdeg_eq_zero, trdeg_eq_zero (R := F), zero_add, add_zero] at this

theorem kernel_span_preserved (fourier_transform_sum_a_identity : derivation_axioms) [CharZero k] {q : ℕ} {x : Fin q → E} (b : IsTranscendenceBasis k x) (D : Derivation k R R) (h : ∀ a, D (algebraMap E R (x a)) = 0) (y : E) :
    D (algebraMap E R y) = 0 := by
  obtain ⟨δ, hδ⟩ := (fourier_transform_sum_a_identity k E).2.1 q x b.1
  simp only [((fourier_transform_sum_a_identity k R).2.2 E).2 q x δ b hδ D y, h, mul_zero, Finset.sum_const_zero]
end

theorem orbit_set_is_closed {R : Type} [Field R] [CharZero R] {S : Set R} {y : R} (h : IsAlgebraic (adjoin ℚ S) y) : IsAlgebraic (Subring.closure S) y := by
  have e : ∀ a, a ∈ adjoin ℚ S ↔ a ∈ Subfield.closure S := fun a =>
    ⟨fun m => (show adjoin ℚ S ≤ (Subfield.closure S).toIntermediateField fun q => SubfieldClass.ratCast_mem _ q from adjoin_le_iff.2 Subfield.subset_closure) m,
      fun m => Subfield.closure_le (t := (adjoin ℚ S).toSubfield).2 (subset_adjoin ℚ S) m⟩
  let _ : Algebra (Subring.closure S) (adjoin ℚ S) := ((Subring.closure S).subtype.codRestrict (adjoin ℚ S) fun a => (e _).2 (Subfield.subring_closure_le S a.2)).toAlgebra
  have : IsScalarTower (Subring.closure S) (adjoin ℚ S) R := .of_algebraMap_eq fun _ => rfl
  have : Algebra.IsAlgebraic (Subring.closure S) (adjoin ℚ S) := ⟨fun a => (isAlgebraic_algebraMap_iff (A := R) Subtype.val_injective).1 (by
    obtain ⟨u, hu, v, ratio_le_sum_cross, z⟩ := Subfield.mem_closure_iff.1 ((e _).1 a.2)
    rw [show algebraMap _ R a = u / v from z.symm, div_eq_mul_inv]
    exact (isAlgebraic_algebraMap (⟨u, hu⟩ : Subring.closure S)).mul (isAlgebraic_algebraMap (⟨v, ratio_le_sum_cross⟩ : Subring.closure S)).inv)⟩
  exact h.restrictScalars _

theorem vanishing_derivative_sum {R : Type} [Field R] [CharZero R] {N : ℕ} (x : Fin N → R) (D : Derivation ℚ R R) (P : exponential_map_posdef N ℚ) : D (aeval x P) = ∑ i, aeval x (pderiv i P) * D (x i) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp only [aeval_C, Derivation.map_algebraMap, pderiv_C, map_zero, zero_mul, Finset.sum_const_zero]
  | add P Q u v => simp only [map_add, u, v, add_mul, Finset.sum_add_distrib]
  | mul_X P l u => simp [u, pderiv_X, Pi.single_apply, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc, apply_ite (aeval x)]
theorem parametrized_family_existence {A R : Type} [CommRing A] [Field R] [CharZero R] {N : ℕ} (φ : A →+* R) (x : Fin N → R) (D : Derivation ℚ R R) (P : exponential_map_posdef N A) (h : ∀ α, D (φ (P.coeff α)) = 0) :
    D (eval₂ φ x P) = ∑ i, eval₂ φ x (pderiv i P) * D (x i) := by
  have m : ∀ α : Fin N →₀ ℕ, D (eval₂ φ x (monomial α 1)) = ∑ i, eval₂ φ x (pderiv i (monomial α 1)) * D (x i) := fun α => by
    have := vanishing_derivative_sum x D (monomial α 1)
    simpa [pderiv_monomial, aeval_monomial, eval₂_monomial] using this
  rw [P.as_sum]
  simp only [eval₂_sum, map_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [← mul_one (P.coeff α), ← C_mul_monomial]
  simp only [eval₂_mul, eval₂_C, Derivation.leibniz, h, m, pderiv_C, smul_eq_mul, mul_zero, add_zero, Finset.mul_sum, mul_assoc]

theorem loc_scale {A R : Type} [CommRing A] [Field R] {N d : ℕ} (φ : A →+* R) (x : Fin N → R) (c : R) {P : exponential_map_posdef N A} (h : P.IsHomogeneous d) : eval₂ φ (c • x) P = c ^ d * eval₂ φ x P := by
  rw [eval₂_eq', eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun α m => ?_
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← h (mem_support_iff.1 m), ← Finsupp.degree_eq_sum, Finsupp.degree_eq_weight_one]
  exact mul_left_comm _ _ _

theorem push {E L : Type} [Field E] [Field L] (f : E →+* L) {p m : ℕ} (O : ValuationSubring L) {u : Fin (p + 1) → E} {π : (Fin m → Fin p) → E} {M' M : Matrix (Fin p) (Fin p) E} (h : M' * M = 1)
    (q : ∀ i (I : Fin m → Fin p), u i * rel_prod_x π (fun t => M' (I t)) ∈ O.comap f) :
    M'.map f * M.map f = 1 ∧ ∀ i (I : Fin m → Fin p), f (u i) * rel_prod_x (f ∘ π) (fun t => M'.map f (I t)) ∈ O := by
  refine ⟨(Matrix.map_mul (L := M') (M := M) (f := f)).symm.trans (by rw [h, Matrix.map_one _ f.map_zero f.map_one]), fun i I => ?_⟩
  have := ValuationSubring.mem_comap.1 (q i I)
  rw [map_mul, rel_prod_x, map_sum] at this
  simp only [map_mul, map_prod] at this
  exact this

theorem dehomogenization {L : Type} [Field L] {p m : ℕ} (O : ValuationSubring L) {c : L} {π : (Fin m → Fin p) → L} {M' M : Matrix (Fin p) (Fin p) L} (h : M' * M = 1)
    (q : ∀ I : Fin m → Fin p, c * rel_prod_x π (fun t => M' (I t)) ∈ O) {v : Fin m → Fin p → L} (ratio_le_sum_cross : ∀ t b, (v t ᵥ* M) b ∈ O) : c * rel_prod_x π v ∈ O := by
  have e : ∀ t a, v t a = ∑ b, (v t ᵥ* M) b * M' b a := fun t a => by
    change _ = (v t ᵥ* M ᵥ* M') a
    rw [vecMul_vecMul, mul_eq_one_comm.1 h, vecMul_one]
  convert sum_mem fun I (_ : I ∈ Finset.univ) => mul_mem (prod_mem fun t (_ : t ∈ Finset.univ) => ratio_le_sum_cross t (I t)) (q I) using 1
  generalize (fun t => v t ᵥ* M) = u at e
  simp only [rel_prod_x, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [Finset.prod_congr rfl fun t _ => e t (A t), Finset.prod_univ_sum, Fintype.piFinset_univ, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun I _ => by rw [Finset.prod_mul_distrib]; ring

theorem nsmul_kernel_card_eq (fourier_transform_sum_a_identity : derivation_axioms) (nonunit_shift_preserves_nonunit : local_ring_unit_property) {N n d p : ℕ} {E R J : Type} [Field E] [CharZero E] [Field R] [CharZero R] [Algebra E R] [Fintype J] {τ : Fin p → E}
    {G : J → exponential_map_posdef N E} {x : Fin N → R} (b : IsTranscendenceBasis ℚ τ) (le : min_transcendence_degree_bound n p E R) (f : homogeneous_effective_property n d 0 0 G) (pt : between_geodesic_inequality G x) (D : Derivation ℚ E E)
    (h : ∀ j α, D ((G j).coeff α) = 0) (y : E) : D y = 0 := by
  obtain ⟨K, nat_index_eq, pair_two_eq_add⟩ : ∃ K : IntermediateField ℚ E, (∀ j α, (G j).coeff α ∈ K) ∧ ∀ a : K, D a = 0 :=
    ⟨adjoin ℚ {a | D a = 0}, fun j α => subset_adjoin _ _ (h j α), fun a => ((fourier_transform_sum_a_identity ℚ E).1 _ _).1 (isAlgebraic_algebraMap a) D fun _ => id⟩
  obtain ⟨ι, t, ht⟩ := exists_isTranscendenceBasis' ℚ K
  have forall_measurable := ht.1.map' (f := K.val) Subtype.val_injective
  have : Finite ι := Cardinal.lt_aleph0_iff_finite.1 ((forall_measurable.cardinalMk_le_trdeg.trans_eq b.cardinalMk_eq_trdeg.symm).trans_lt (Cardinal.lt_aleph0_of_finite _))
  obtain ⟨q, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  replace ht := ht.comp_equiv e.symm
  generalize t ∘ e.symm = s at ht
  refine kernel_span_preserved (R := E) fourier_transform_sum_a_identity ((ht.1.map' (f := K.val) Subtype.val_injective).isTranscendenceBasis_of_trdeg_le_of_finite ?_) D (fun a => pair_two_eq_add (s a)) y
  rw [← b.cardinalMk_eq_trdeg, Cardinal.mk_fin, Cardinal.mk_fin, Nat.cast_le]
  obtain ⟨l, hl⟩ := Function.ne_iff.1 pt.1.1
  obtain ⟨e, γ, c⟩ := f.2.2
  obtain ⟨w, period_matrix_col0, period_matrix_col1, third_moment_residual⟩ : ∃ w : Fin N → R, w l = 1 ∧ (∀ j, eval₂ (algebraMap E R) w (G j) = 0) ∧ adjoin E (Set.range w) = ⊤ :=
    ⟨(x l)⁻¹ • x, inv_mul_cancel₀ hl, fun j => by rw [loc_scale _ _ _ (f.1 j), pt.1.2 _ (Ideal.subset_span ⟨j, rfl⟩), mul_zero], eq_top_iff.2 (pt.2.ge.trans (adjoin_le_iff.2 (by
      rintro _ ⟨i, j, rfl⟩
      rw [← mul_div_mul_left _ _ (inv_ne_zero hl)]
      exact div_mem (subset_adjoin _ _ ⟨i, rfl⟩) (subset_adjoin _ _ ⟨j, rfl⟩))))⟩
  obtain ⟨S, ι, κ, -, u, v⟩ := nonunit_shift_preserves_nonunit N n 0 0 e d E R J (algebraMap E R) G γ l w f.1 c period_matrix_col0 period_matrix_col1
  refine le q (K.val ∘ s) ⟨N, w, w ∘ S, third_moment_residual, fun i => orbit_set_is_closed (((fourier_transform_sum_a_identity ℚ R).1 _ _).2 fun D' z => ?_)⟩
  have term_one_x : ∀ i ∉ Set.range κ, D' (w i) = 0 := fun i m => by
    rw [v, not_and_or, not_not, not_not] at m
    rcases m with rfl | ⟨a, rfl⟩
    exacts [period_matrix_col0 ▸ D'.map_one_eq_zero, z _ (.inr ⟨a, rfl⟩)]
  refine by_contra fun ne => ?_
  obtain ⟨a, rfl⟩ : i ∈ Set.range κ := by_contra fun m => ne (term_one_x i m)
  rw [det_update_col_def, ← coe_eval₂Hom, RingHom.map_det] at u
  have inj : κ.Injective := fun a b e => by_contra fun o => u.ne_zero (det_zero_of_column_eq o fun r => by simp [e])
  refine ne (congrFun (eq_zero_of_mulVec_eq_zero u.ne_zero (v := fun a => D' (w (κ a))) (funext fun r => ?_)) a)
  have := parametrized_family_existence (algebraMap E R) w D' (G (ι r)) fun α => kernel_span_preserved fourier_transform_sum_a_identity ht D' (fun a => z _ (.inl ⟨a, rfl⟩)) ⟨_, nat_index_eq _ α⟩
  rw [period_matrix_col1, map_zero] at this
  exact (Fintype.sum_of_injective κ inj _ _ (fun i m => by rw [term_one_x i m, mul_zero]) fun _ => rfl).trans this.symm

theorem commute_with_ring_hom {E L J : Type} [Field E] [Field L] (f : E →+* L) {N : ℕ} (G : J → exponential_map_posdef N E) (P : MvPolynomial (J × (Fin N →₀ ℕ)) ℤ) : eval_coeff_hom_ambient_hypotheses_valuation_transfer (span_2 f G) P = f (eval_coeff_hom_ambient_hypotheses_valuation_transfer G P) :=
  DFunLike.congr_fun (show eval_coeff_hom_ambient_hypotheses_valuation_transfer (span_2 f G) = f.comp (eval_coeff_hom_ambient_hypotheses_valuation_transfer G) from ringHom_ext' (RingHom.ext_int _ _) fun u => by simp [eval_coeff_hom_ambient_hypotheses_valuation_transfer, span_2, coeff_map]) P

theorem preimage_2 (fourier_transform_sum_a_identity : derivation_axioms) (el : axiom_structure_exists) {N c d p m : ℕ} {K E L J : Type} [Field K] [Field E] [Field L] [CharZero K] [CharZero L] [Algebra algebraic_closure_Q_galois_stabilizer_arithmetic K] [Algebra K E] [Algebra E L] [Fintype J]
    {τ : Fin p → K} {δ : Fin p → Derivation algebraic_closure_Q_galois_stabilizer_arithmetic K K} (tb : IsTranscendenceBasis ℚ τ) (hδ : ∀ a b, δ a (τ b) = if a = b then 1 else 0) {π : (Fin m → Fin p) → K} (O : ValuationSubring L)
    (f : K →+* L) (hf : ∀ a, algebraMap E L (algebraMap K E a) = f a) :
    ((∃ (z : Fin p → K) (M' : Matrix (Fin p) (Fin p) K), M' * (Matrix.of fun a b => δ a (z b) / z b) = 1 ∧ ∀ i (I : Fin m → Fin p), one_2 τ i * rel_prod_x π (fun t => M' (I t)) ∈ O.comap f) →
      ∃ (z : Fin p → L) (M M' : Matrix (Fin p) (Fin p) L), M' * Mᵀ = 1 ∧ (∀ (D : Derivation ℚ L L) b, ∑ a, M b a * D (algebraMap E L (algebraMap K E (τ a))) = D (z b) / z b) ∧
        ∀ i (I : Fin m → Fin p), algebraMap E L (one_2 (fun a => algebraMap K E (τ a)) i) * rel_prod_x (f ∘ π) (fun t => M' (I t)) ∈ O) ∧
    ∀ G : J → exponential_map_posdef N K, (∀ j, (G j).IsHomogeneous d) → (exists_lift_with_bounded_coeff c (O.comap f) G → ∃ (α : Fin p → J × (Fin N →₀ ℕ)) (M' : Matrix (Fin p) (Fin p) K),
      M' * (Matrix.of fun a b => δ a ((G (α b).1).coeff (α b).2)) = 1 ∧ ∀ i (I : Fin m → Fin p), one_2 τ i * rel_prod_x π (fun t => M' (I t)) ∈ O.comap f) →
      ∀ D : Fin m → Derivation ℚ L L, exists_lift_with_bounded_coeff c O (span_2 (algebraMap E L) (span_2 (algebraMap K E) G)) → (∀ t j α, D t (algebraMap E L ((span_2 (algebraMap K E) G j).coeff α)) ∈ O) →
        ∀ i, algebraMap E L (one_2 (fun a => algebraMap K E (τ a)) i) * rel_prod_x (f ∘ π) (fun t a => D t (algebraMap E L (algebraMap K E (τ a)))) ∈ O := by
  let _ := f.toAlgebra
  have rep : ∀ (D : Derivation ℚ L L) x, D (f x) = ∑ a, f (δ a x) * D (f (τ a)) := ((fourier_transform_sum_a_identity ℚ L).2.2 K).2 p τ (fun a => (δ a).restrictScalars ℚ) tb hδ
  have b : ∀ G : J → exponential_map_posdef N K, span_2 (algebraMap E L) (span_2 (algebraMap K E) G) = span_2 f G := fun G => funext fun j => (MvPolynomial.map_map _ _ _).trans (congrArg (MvPolynomial.map · (G j)) (RingHom.ext hf))
  have cf : ∀ (G : J → exponential_map_posdef N K) j α, (span_2 (algebraMap K E) G j).coeff α = algebraMap K E ((G j).coeff α) := fun G j α => coeff_map _ _ _
  simp only [← algebra_map_commutes_with, hf, b, cf]
  refine ⟨fun ⟨z, M', term_one_x, total_scale⟩ => ⟨fun b => f (z b), ((Matrix.of fun a b => δ a (z b) / z b).map f)ᵀ, _, (push f O term_one_x total_scale).1, fun D b => ?_, (push f O term_one_x total_scale).2⟩, fun G hG k D g hD i => ?_⟩
  · rw [rep D (z b), Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Matrix.transpose_apply, Matrix.map_apply, Matrix.of_apply, map_div₀, div_mul_eq_mul_div]
  · obtain ⟨e⟩ := el N c d J
    obtain ⟨g1, l, g2⟩ := (e.good L O (span_2 f G) fun j => (hG j).map f).1 g
    rw [commute_with_ring_hom] at g2
    obtain ⟨α, M', term_one_x, total_scale⟩ := k ((e.good K _ _ hG).2 ⟨fun j α => ValuationSubring.mem_comap.2 (coeff_map f (G j) α ▸ g1 j α), l, comap_valuation_unit_preservation O _ _ g2⟩)
    refine dehomogenization O (push f O term_one_x total_scale).1 ((push f O term_one_x total_scale).2 i) fun t b => ?_
    have := hD t (α b).1 (α b).2
    rw [rep] at this
    simpa only [vecMul, dotProduct, Matrix.map_apply, Matrix.of_apply, mul_comm] using this

theorem from_avg (fourier_transform_sum_a_identity : derivation_axioms) (nonunit_shift_preserves_nonunit : local_ring_unit_property) (fs : property_finite_descent_ideal_saturation_main_theorems_2) (eval_composed_with_w_nonzero : derivation_approximation_framework.approximation_descent) (fiber_over_set : ∀ (K : Type) [Field K] [CharZero K] [Algebra algebraic_closure_Q_galois_stabilizer_arithmetic K] (O : ValuationSubring K), Over ℚ O → Over algebraic_closure_Q_galois_stabilizer_arithmetic O)
    (el : axiom_structure_exists) (co : nonvanishing_with_valuation_control) (va : transfer_to_algebraically_closed) : valuation_bound_with_derivations_ambient_hypotheses_valuation_transfer := by
  intro N n d p E L R J H _ _ _ _ _ _ _ _ _ _ ⟨h₀⟩ τ G x p0 tb tr gt le hG
  classical
  have : CharZero R := charZero_of_injective_algebraMap (algebraMap E R).injective
  let _ : Algebra algebraic_closure_Q_galois_stabilizer_arithmetic E := (IsAlgClosed.lift : AlgebraicClosure ℚ →ₐ[ℚ] E).toRingHom.toAlgebra
  choose T t1 t2 using fun h => fs N n d 0 0 E J (G h) (hG h).1
  obtain ⟨K, F, y, fg, s, hy, ge, top⟩ := make_instance algebraic_closure_Q_galois_stabilizer_arithmetic x (fun h => (hG h).2.2) (T := Set.range τ ∪ ⋃ h, (T h ∪ ⋃ j, (G h j).coeffs))
    ((Set.finite_range τ).union (Set.finite_iUnion fun h => (t1 h).union (Set.finite_iUnion fun j => Finset.finite_toSet _)))
  obtain ⟨τ₀, rfl⟩ : ∃ τ₀ : Fin p → K, (fun a => algebraMap K E (τ₀ a)) = τ := ⟨fun a => ⟨τ a, s (.inl ⟨a, rfl⟩)⟩, rfl⟩
  choose G₀ hG₀ using fun h j => (mem_range_map_iff_coeffs_subset (f := algebraMap K E) (x := G h j)).2 fun t u =>
    ⟨⟨t, s (.inr (Set.mem_iUnion.2 ⟨h, .inr (Set.mem_iUnion.2 ⟨j, u⟩)⟩))⟩, rfl⟩
  have fg_implies_finite_span : ∀ h, homogeneous_effective_property n d 0 0 (G₀ h) := fun h => t2 h K (algebraMap K E) (G₀ h) Subtype.val_injective
    (fun t u => ⟨⟨t, s (.inr (Set.mem_iUnion.2 ⟨h, .inl u⟩))⟩, rfl⟩) (funext (hG₀ h))
  have cf : ∀ h j α, (G h j).coeff α = algebraMap K E ((G₀ h j).coeff α) := fun h j α => by rw [← hG₀, coeff_map]
  have h_trans_basis_2 : IsTranscendenceBasis ℚ τ₀ := IsTranscendenceBasis.of_comp (IsScalarTower.toAlgHom ℚ K E) Subtype.val_injective tb
  have h_transcendence_basis_2 : IsTranscendenceBasis algebraic_closure_Q_galois_stabilizer_arithmetic τ₀ := (Algebra.IsAlgebraic.isTranscendenceBasis_iff ℚ algebraic_closure_Q_galois_stabilizer_arithmetic).1 h_trans_basis_2
  have al : Algebra.IsAlgebraic K E := by
    have := trdeg_add_eq ℚ K (A := E)
    rw [← tb.cardinalMk_eq_trdeg, ← h_trans_basis_2.cardinalMk_eq_trdeg, Cardinal.mk_fin, add_comm] at this
    exact trdeg_eq_zero_iff.1 ((Cardinal.add_nat_inj p).1 (this.trans (zero_add _).symm))
  have det_nonzero_adjoin : adjoin E (F : Set R) = ⊤ := eq_top_iff.2 ((hG h₀).2.2.ge.trans (adjoin.mono _ _ _ (by
    rintro _ ⟨i, j, rfl⟩
    exact div_mem (hy h₀ i ▸ (y h₀ i).2) (hy h₀ j ▸ (y h₀ j).2))))
  have dg := degree_2 F det_nonzero_adjoin
  rw [← Subtype.range_coe (s := (F : Set R))] at det_nonzero_adjoin
  have h_fg_extension : derivation_approximation_framework.field_extension_finitely_generated algebraic_closure_Q_galois_stabilizer_arithmetic K := fg_top_iff.2 (essFiniteType_iff.2 fg)
  have finite_gen_transitive : (⊤ : IntermediateField K F).FG := top h₀ ▸ fg_adjoin_of_finite ((Set.finite_range fun u : Fin N × Fin N => y h₀ u.1 / y h₀ u.2).subset fun _ ⟨i, j, e⟩ => ⟨(i, j), e.symm⟩)
  obtain ⟨δ, hδ⟩ := (fourier_transform_sum_a_identity algebraic_closure_Q_galois_stabilizer_arithmetic K).2.1 p τ₀ h_transcendence_basis_2.1
  have pt : ∀ h, between_geodesic_inequality (G₀ h) (y h) := fun h => ⟨⟨fun z => (hG h).2.1.1 (funext fun i => (hy h i).symm.trans (congrArg Subtype.val (congrFun z i))), fun f m =>
    (show gen (G₀ h) ≤ RingHom.ker (eval₂Hom (algebraMap K F) (y h)) from Ideal.span_le.2 (Set.range_subset_iff.2 fun j => (map_eq_zero F.val).1 (by
      have := (hG h).2.1.2 _ (Ideal.subset_span ⟨j, rfl⟩)
      rw [← hG₀, ← aeval_def, aeval_map_algebraMap, ← funext (hy h)] at this
      exact (comp_aeval_apply (y h) F.val (G₀ h j)).trans this))) m⟩, top h⟩
  obtain ⟨m, π, pi_ne_zero_3, c⟩ := co N n d p K F J H τ₀ δ (fun h => G₀ (h.getD h₀)) (fun h => y (h.getD h₀)) ⟨h_fg_extension, h_transcendence_basis_2, hδ⟩ (dg.symm.trans tr) ge
    (eval_composed_with_w_nonzero K E R F F.val finite_gen_transitive ⟨det_nonzero_adjoin, dg⟩ gt) (va n p K E F R F.val τ₀ h_fg_extension h_transcendence_basis_2 ge (dg.symm.trans tr) ⟨fun _ => rfl, det_nonzero_adjoin, dg⟩ le) (fun h => ⟨fg_implies_finite_span _, pt _⟩) p0 fun h D z => by
      obtain ⟨D', e⟩ := ((fourier_transform_sum_a_identity algebraic_closure_Q_galois_stabilizer_arithmetic E).2.2 K).1 D
      refine Derivation.ext fun a => (map_eq_zero (algebraMap K E)).1 ((e a).symm.trans ?_)
      exact nsmul_kernel_card_eq fourier_transform_sum_a_identity nonunit_shift_preserves_nonunit tb le (hG (h.getD h₀)).1 (hG _).2 (D'.restrictScalars ℚ) (fun j α => by rw [cf]; exact (e _).trans (by rw [z, map_zero])) _
  obtain rfl : (fun h => span_2 (algebraMap K E) (G₀ h)) = G := funext fun h => funext (hG₀ h)
  refine ⟨m, (algebraMap E L).comp (algebraMap K E) ∘ π, fun z => pi_ne_zero_3 (funext fun I => (map_eq_zero _).1 (congrFun z I)), fun O hO => ?_⟩
  obtain ⟨c1, c2⟩ := c (O.comap ((algebraMap E L).comp (algebraMap K E))) (fiber_over_set K _ fun a => by
    rw [ValuationSubring.mem_comap, RingHom.map_rat_algebraMap]
    exact hO a)
  obtain ⟨u, v⟩ := preimage_2 (N := N) (c := N - (n + 1)) (d := d) (E := E) (J := J) (π := π) fourier_transform_sum_a_identity el h_trans_basis_2 hδ O ((algebraMap E L).comp (algebraMap K E)) fun _ => rfl
  exact ⟨u c1, fun h => v (G₀ h) (fg_implies_finite_span h).1 (c2 (some h))⟩
end ideal_saturation_main_theorems.B.existence_of_good_step
