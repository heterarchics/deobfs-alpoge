import Proofs.galois_descent_vanishing_transfer
import Proofs.linear_derivation_polynomial

set_option autoImplicit false
noncomputable section
namespace matrix_quadratic_form_bounds.number_theoretic_transfer.weighted_summable_submodule
open matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds MvPolynomial Filter Topology

theorem valuation_subring_isomorphism_existence {K L R : Type} [Field K] [Field L] [Algebra K L] [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] [IsAlgClosed L] [Algebra.IsAlgebraic K L] {j : R →+* L} {π : R} (hF : linear_recurrence_and_polynomial_bounds.fraction_ring_embedding K j)
    (hπ : Prime π) (hn : ∀ n : ℕ, n ≠ 0 → ¬ π ∣ n) {O O' : ValuationSubring L} (sup_intermediate_field : IntermediateField K L)
    [FiniteDimensional K sup_intermediate_field] (hO : linear_recurrence_and_polynomial_bounds.Over j π O) (h_comap_bound : linear_recurrence_and_polynomial_bounds.Over j π O') :
    ∃ ι : sup_intermediate_field →ₐ[K] L, ∀ a : sup_intermediate_field, (a : L) ∈ O' ↔ ι a ∈ O := by
  classical
  obtain ⟨q, hq⟩ := hF.mem π
  have d := hO.field_sum_sq_bound hF hπ hn hq
  have d' := h_comap_bound.field_sum_sq_bound hF hπ hn hq
  by_contra hn
  have : ∀ ι : sup_intermediate_field →ₐ[K] L, ∃ s : sup_intermediate_field, (∀ σ : sup_intermediate_field →ₐ[K] L, O.valuation (σ s) ≤ 1) ∧ O.valuation (ι s) < 1 ∧
      1 ≤ O'.valuation (s : L) := fun ι => by
    have : ∃ a : sup_intermediate_field, O'.valuation (a : L) ≤ 1 ∧ ¬ O.valuation (ι a) ≤ 1 := by
      by_contra h
      have h1 : ∀ a : sup_intermediate_field, O'.valuation (a : L) ≤ 1 → O.valuation (ι a) ≤ 1 := fun a l => by_contra fun l' => h ⟨a, l, l'⟩
      refine hn ⟨ι, fun a => ?_⟩
      rw [← O.valuation_le_one_iff, ← O'.valuation_le_one_iff]
      exact ⟨h1 a, (d.reindex_T ι).valuation_equivalence_on_unit_ball (d'.reindex_T sup_intermediate_field.val) h1⟩
    obtain ⟨a, h1, h2⟩ := this
    obtain ⟨m, hm⟩ := exists_integer_separating_valuations (K := K) d.nat a
    refine ⟨_, fun σ => (em _).elim (fun l => ((hm σ).1 l).le) fun l => ((hm σ).2 l).le, (hm ι).2 h2, ?_⟩
    have h0 : (a : L) - m ≠ 0 := fun e => h2 (by
      have : a = m := Subtype.ext (by simpa using sub_eq_zero.1 e)
      rw [this, map_natCast]; exact valuation_nat_le_one_transcendence_valuation_bounds _ m)
    have e : (((a - m)⁻¹ : sup_intermediate_field) : L) = ((a : L) - m)⁻¹ := by simp
    rw [e, map_inv₀]
    exact (one_le_inv₀ (zero_lt_iff.2 (O'.valuation.ne_zero_iff.2 h0))).2 (O'.valuation.map_sub_le h1 (valuation_nat_le_one_transcendence_valuation_bounds _ m))
  choose s s1 s2 main_theorem_chain_2_main_implication_chains using this
  let x : sup_intermediate_field := ∏ i, s i
  set N := (minpoly K (x : L)).natDegree
  have h1 : (x : L) ^ N / algebraMap K L q ∈ O' := element_in_valuation_subring_if_minpoly_coeffs (K := K) O' fun i =>
    hO.equiv_centers hF hπ h_comap_bound (taylor_coeff_in_submodule O.toSubring (fun g => by
      have l : O.valuation (linear_recurrence_and_polynomial_bounds.real_span_lie sup_intermediate_field g x) < 1 := by
        simp only [x, map_prod]; exact product_strictly_less_than_one (fun k _ => s1 k _) (Finset.mem_univ _) (s2 _)
      have sum_type_cardinality_bound := d.two_pow_q_le_C (a := g x) (Algebra.IsIntegral.isIntegral _) l (N := N) (by rw [minpoly.algEquiv_eq])
      refine (O.valuation_le_one_iff _).1 ?_
      rw [map_div₀, map_pow, g.commutes, map_div₀, map_pow]
      exact div_le_one_of_le₀ sum_type_cardinality_bound zero_le) i)
  have h2 : 1 ≤ O'.valuation (x : L) := by
    simp only [x, IntermediateField.coe_prod, map_prod]; exact Finset.one_le_prod' fun i _ => main_theorem_chain_2_main_implication_chains i
  rw [← O'.valuation_le_one_iff, map_div₀, map_pow, div_le_one₀ d'.to_nat_primrec] at h1
  exact absurd (((one_le_pow₀ h2).trans h1).trans_lt d'.lt) (lt_irrefl _)

theorem mv_poly_decompose_var0_plus_renamed {R : Type} [CommRing R] {n : ℕ} (x : MvPolynomial (Fin (n + 1)) R) :
    ∃ q r, x = X 0 * q + rename Fin.succ r := by
  induction x using MvPolynomial.induction_on with
  | C a => exact ⟨0, C a, by simp⟩
  | add p p' hp hp' =>
    obtain ⟨q, r, rfl⟩ := hp
    obtain ⟨q', r', rfl⟩ := hp'
    exact ⟨q + q', r + r', by rw [map_add]; ring⟩
  | mul_X p i hp =>
    obtain ⟨q, r, rfl⟩ := hp
    refine Fin.cases ?_ (fun i => ?_) i
    · exact ⟨X 0 * q + rename Fin.succ r, 0, by rw [map_zero]; ring⟩
    · exact ⟨q * X i.succ, r * X i, by rw [map_mul, rename_X]; ring⟩
theorem almost_every_non_divisor {R : Type} [CommRing R] {n : ℕ} {c : MvPolynomial (Fin n) R}
    (h : (X 0 : MvPolynomial (Fin (n + 1)) R) ∣ rename Fin.succ c) : c = 0 := by
  have := map_dvd (aeval (R := R) (Fin.cons 0 X : Fin (n + 1) → MvPolynomial (Fin n) R)) h
  rw [aeval_rename] at this
  simpa [Function.comp_def] using this

variable {n : ℕ} {L : Type} [Field L] [CharZero L] {T : Fin (n + 1) → L}
abbrev ceil_t_pow (L : Type) [Field L] [CharZero L] := algebraicClosure ℚ L
def aeval_ring_hom_transcendence_composite_result (T : Fin (n + 1) → L) : MvPolynomial (Fin (n + 1)) (ceil_t_pow L) →+* L :=
  (aeval T : MvPolynomial (Fin (n + 1)) (ceil_t_pow L) →ₐ[ceil_t_pow L] L).toRingHom
abbrev threshold_at_least_one_diophantine_approximation (T : Fin (n + 1) → L) : IntermediateField (ceil_t_pow L) L := IntermediateField.adjoin (ceil_t_pow L) (Set.range T)

attribute [local instance] MvPolynomial.algebraMvPolynomial in
theorem over_preserved_under_aeval (hT : AlgebraicIndependent ℚ T) {O : ValuationSubring L} (h : linear_recurrence_and_polynomial_bounds.Over (eval_ring_hom_transcendence_valuation_bounds_3 T) (X 0) O) :
    linear_recurrence_and_polynomial_bounds.Over (aeval_ring_hom_transcendence_composite_result T) (X 0) O := by
  have hq : ∀ q : ℚ, (q : L) ∈ O := fun q =>
    unit_cancellation_in_valuation_ring ((valuation_ring_element_in_valuation hT h).nat q.den q.den_ne_zero) (by
      rw [← Rat.cast_natCast, ← Rat.cast_mul, Rat.den_mul_eq_num, Rat.cast_intCast]; exact intCast_mem _ _)
  have hk : ∀ a : ceil_t_pow L, (a : L) ∈ O := fun a => by
    obtain ⟨p, hp, e⟩ := (mem_algebraicClosure_iff.1 a.2).isIntegral
    exact monic_poly_root_in_valuation_subring_transcendence_valuation_bounds O (hp.map (algebraMap ℚ L)) (fun k => by rw [Polynomial.coeff_map]; exact hq _)
      (by rwa [Polynomial.eval_map])
  have eval_ring_hom_transcendence_valuation_bounds_2 : ∀ i, aeval_ring_hom_transcendence_composite_result T (X i) = T i := fun i => by simp [aeval_ring_hom_transcendence_composite_result]
  have hm : ∀ x, aeval_ring_hom_transcendence_composite_result T x ∈ O := fun x => by
    induction x using MvPolynomial.induction_on with
    | C a => simpa [aeval_ring_hom_transcendence_composite_result] using hk a
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | mul_X p i hp => rw [map_mul, eval_ring_hom_transcendence_valuation_bounds_2]; exact mul_mem hp (by simpa using (h (X i)).1)
  have h0 : ∀ q, O.valuation (aeval_ring_hom_transcendence_composite_result T (X 0 * q)) < 1 := fun q => by
    have : O.valuation (T 0) < 1 := by simpa using (h (X 0)).2.2 dvd_rfl
    rw [map_mul, map_mul, eval_ring_hom_transcendence_valuation_bounds_2]
    exact (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 (hm q))).trans_lt this
  refine fun x => ⟨hm x, fun l => ?_, by rintro ⟨q, rfl⟩; exact h0 q⟩
  obtain ⟨q, r, rfl⟩ := mv_poly_decompose_var0_plus_renamed x
  have l' : O.valuation (aeval_ring_hom_transcendence_composite_result T (rename Fin.succ r)) < 1 := by
    have := O.valuation.map_sub_lt l (h0 q)
    rwa [map_add, add_sub_cancel_left] at this
  suffices r = 0 by simp [this]
  by_contra hr
  let ψ : MvPolynomial (Fin n) (ceil_t_pow L) →+* O :=
    ((aeval_ring_hom_transcendence_composite_result T).comp (rename Fin.succ).toRingHom).codRestrict O fun _ => hm _
  have : Algebra.IsAlgebraic ℤ (ceil_t_pow L) := (IsFractionRing.comap_isAlgebraic_iff (K := ℚ)).2 inferInstance
  have := Ideal.under_ne_bot_of_algebraic_mem (R := MvPolynomial (Fin n) ℤ)
    (I := (IsLocalRing.maximalIdeal O).comap ψ) hr ((O.valuation_lt_one_iff _).2 l') (Algebra.IsAlgebraic.isAlgebraic r)
  obtain ⟨c, hc, c0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot this
  refine c0 (almost_every_non_divisor ((h _).2.1 ?_))
  have e : aeval_ring_hom_transcendence_composite_result T (rename Fin.succ (MvPolynomial.map (algebraMap ℤ (ceil_t_pow L)) c)) = eval_ring_hom_transcendence_valuation_bounds_3 T (rename Fin.succ c) := by
    rw [← map_rename]; exact aeval_map_algebraMap (ceil_t_pow L) T _
  rw [← e]
  exact (O.valuation_lt_one_iff _).1 hc

theorem algebraic_independence_gives_good_pair (hT : AlgebraicIndependent ℚ T) : linear_recurrence_and_polynomial_bounds.fraction_ring_embedding (threshold_at_least_one_diophantine_approximation T) (aeval_ring_hom_transcendence_composite_result T) := by
  have hj : Function.Injective (aeval_ring_hom_transcendence_composite_result T) := hT.algebraicClosure
  refine ⟨hj, fun x => ⟨⟨aeval_ring_hom_transcendence_composite_result T x, (IntermediateField.mem_adjoin_range_iff _ _ _).2
    ⟨x, 1, by rw [map_one, div_one]; rfl⟩⟩, rfl⟩, fun b => ?_⟩
  obtain ⟨x, y, e⟩ := (IntermediateField.mem_adjoin_range_iff _ _ _).1 b.2
  by_cases hy : y = 0
  · refine ⟨0, 1, one_ne_zero, ?_⟩
    change (b : L) * _ = _
    simp [e, hy]
  · refine ⟨x, y, hy, ?_⟩
    change (b : L) * aeval T y = aeval T x
    rw [e]
    exact div_mul_cancel₀ _ fun e' => hy (hj (Eq.trans e' (map_zero (aeval_ring_hom_transcendence_composite_result T)).symm))
theorem le_of_T_in_A {b : L} (h : b ∈ kernel_sub T) : b ∈ threshold_at_least_one_diophantine_approximation T :=
  (IntermediateField.adjoin_le_iff (T := (threshold_at_least_one_diophantine_approximation T).toSubfield.toIntermediateField fun q => SubfieldClass.ratCast_mem _ q)).2
    (fun _ hx => IntermediateField.subset_adjoin (ceil_t_pow L) (Set.range T) hx) h
theorem algebraic_invariance_under_automorphism (σ : L ≃ₐ[kernel_sub T] L) {a : L} (h : IsAlgebraic ℚ a) : IsAlgebraic ℚ (σ a) :=
  h.algHom (σ.restrictScalars ℚ).toAlgHom
theorem over_invariant_under_field_equiv {O : ValuationSubring L} (h : linear_recurrence_and_polynomial_bounds.Over (eval_ring_hom_transcendence_valuation_bounds_3 T) (X 0) O) (σ : L ≃ₐ[kernel_sub T] L) :
    linear_recurrence_and_polynomial_bounds.Over (eval_ring_hom_transcendence_valuation_bounds_3 T) (X 0) (prime_subgroup O σ) := fun x => by
  have e : σ (eval_ring_hom_transcendence_valuation_bounds_3 T x) = eval_ring_hom_transcendence_valuation_bounds_3 T x := σ.commutes ⟨_, aeval_in_over_ring _ (mem_adjoin_range_T T) x⟩
  have m : ∀ y, y ∈ prime_subgroup O σ ↔ σ y ∈ O := fun _ => Iff.rfl
  refine ⟨(m _).2 (e.symm ▸ (h x).1), Iff.trans ?_ (h x).2⟩
  rw [← ValuationSubring.mem_nonunits_iff, ← ValuationSubring.mem_nonunits_iff,
    ValuationSubring.mem_nonunits_iff_or, ValuationSubring.mem_nonunits_iff_or, m, map_inv₀, e]

theorem F_b_relation [IsAlgClosed L] (hT : IsTranscendenceBasis ℚ T) (E : IntermediateField (kernel_sub T) L)
    [FiniteDimensional (kernel_sub T) E] {O : ValuationSubring L} (hO : linear_recurrence_and_polynomial_bounds.Over (eval_ring_hom_transcendence_valuation_bounds_3 T) (X 0) O) (σ : L ≃ₐ[kernel_sub T] L) :
    ∃ d : L ≃ₐ[kernel_sub T] L, (∀ a, IsAlgebraic ℚ a → d a = σ a) ∧ ∀ (ι : E →ₐ[kernel_sub T] L) a, d (ι a) ∈ O ↔ ι a ∈ O := by
  have := hT.isAlgebraic_field
  have : Algebra.IsAlgebraic (threshold_at_least_one_diophantine_approximation T) L := ⟨fun x => by
    obtain ⟨p, hp, e⟩ := (Algebra.IsIntegral.isIntegral (R := kernel_sub T) x)
    let f : kernel_sub T →+* threshold_at_least_one_diophantine_approximation T := (algebraMap (kernel_sub T) L).codRestrict (threshold_at_least_one_diophantine_approximation T) fun b => le_of_T_in_A b.2
    exact IsIntegral.isAlgebraic ⟨p.map f, hp.map f, by rw [Polynomial.eval₂_map]; exact e⟩⟩
  let b := Module.finBasis (kernel_sub T) E
  let S : Set L := Set.range fun p : (E →ₐ[kernel_sub T] L) × Fin (Module.finrank (kernel_sub T) E) => p.1 (b p.2)
  have : FiniteDimensional (threshold_at_least_one_diophantine_approximation T) (IntermediateField.adjoin (threshold_at_least_one_diophantine_approximation T) S) :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  have mem : ∀ (ι : E →ₐ[kernel_sub T] L) a, ι a ∈ IntermediateField.adjoin (threshold_at_least_one_diophantine_approximation T) S := fun ι a => by
    rw [← b.sum_repr a, map_sum]
    refine sum_mem fun i _ => ?_
    rw [Algebra.smul_def, map_mul, ι.commutes]
    exact mul_mem ((IntermediateField.adjoin (threshold_at_least_one_diophantine_approximation T) S).algebraMap_mem ⟨_, le_of_T_in_A (b.repr a i).2⟩)
      (IntermediateField.subset_adjoin _ _ ⟨(ι, i), rfl⟩)
  obtain ⟨ι₁, h₁⟩ := valuation_subring_isomorphism_existence (algebraic_independence_gives_good_pair hT.1) X_prime (fun m hm d => by
    have := map_dvd constantCoeff d
    simp at this; exact hm this) (IntermediateField.adjoin (threshold_at_least_one_diophantine_approximation T) S) (over_preserved_under_aeval hT.1 (over_invariant_under_field_equiv hO σ)) (over_preserved_under_aeval hT.1 hO)
  obtain ⟨g₀, hg⟩ := embedding_extends_to_automorphism _ ι₁
  let σ₀ : L ≃ₐ[kernel_sub T] L := AlgEquiv.ofRingEquiv (f := g₀.toRingEquiv) fun x => g₀.commutes ⟨x, le_of_T_in_A x.2⟩
  refine ⟨σ₀.trans σ, fun a ha => congrArg σ (g₀.commutes
    ⟨a, (threshold_at_least_one_diophantine_approximation T).algebraMap_mem ⟨a, mem_algebraicClosure_iff.2 ha⟩⟩), fun ι a => ?_⟩
  have := h₁ ⟨_, mem ι a⟩
  rw [← hg] at this
  exact this.symm

theorem lift_fraction_ring : valuation_embedding_counting := by
  intro n L _ _ _ T hT E _ O I₀ hO hI
  classical
  have := hT.isAlgebraic_field
  let r : (E →ₐ[kernel_sub T] L) → (E →ₐ[kernel_sub T] L) → Prop := fun ι ι' => ∃ σ σ' : L ≃ₐ[kernel_sub T] L,
    (∀ a, IsAlgebraic ℚ a → σ a = σ' a) ∧ ι = project_x E σ ∧ ι' = project_x E σ'
  have cross_term_matrix : ∀ ι ι', r ι ι' → r ι' ι := fun _ _ ⟨σ, σ', a, b, c⟩ => ⟨σ', σ, fun x h => (a x h).symm, c, b⟩
  have orbit : ∀ ι, r ι ι ∧ ∃ f : (E →ₐ[kernel_sub T] L) → (E →ₐ[kernel_sub T] L), Function.Injective f ∧
      (∀ ι₀ a, f ι₀ a ∈ O ↔ ι₀ a ∈ O) ∧ ∀ ι', r ι ι' ↔ ∃ ι₀ ∈ I₀, f ι₀ = ι' := fun ι => by
    obtain ⟨σ₁, h₁⟩ := embedding_extends_to_automorphism E ι
    have e₁ : ι = project_x E σ₁ := AlgHom.ext fun a => (h₁ a).symm
    obtain ⟨d, fourier_transform_sum_a_identity, h_eps⟩ := F_b_relation hT E hO σ₁
    refine ⟨⟨σ₁, σ₁, fun _ _ => rfl, e₁, e₁⟩, fun ι₀ => d.toAlgHom.comp ι₀,
      fun a b h => AlgHom.ext fun x => d.injective (AlgHom.congr_fun h x), h_eps, fun ι' => ⟨?_, ?_⟩⟩
    · rintro ⟨σ, σ', h, e, rfl⟩
      refine ⟨_, (hI _).2 ⟨((σ₁.trans σ.symm).trans σ').trans d.symm, fun a ha => ?_, rfl⟩, AlgHom.ext fun a => ?_⟩
      · change d.symm (σ' (σ.symm (σ₁ a))) = a
        rw [← h _ (algebraic_invariance_under_automorphism _ (algebraic_invariance_under_automorphism _ ha)), σ.apply_symm_apply, ← fourier_transform_sum_a_identity a ha, d.symm_apply_apply]
      · change d (d.symm (σ' (σ.symm (σ₁ a)))) = σ' a
        have : ι a = σ a := AlgHom.congr_fun e a
        rw [d.apply_symm_apply, h₁, this, σ.symm_apply_apply]
    · rintro ⟨ι₀, h₀, rfl⟩
      obtain ⟨τ, hτ, rfl⟩ := (hI _).1 h₀
      exact ⟨σ₁, τ.trans d, fun a ha => by rw [AlgEquiv.trans_apply, hτ a ha, fourier_transform_sum_a_identity a ha], e₁, rfl⟩
  refine ⟨fun ι => ?_, fun B hB => ?_⟩
  · obtain ⟨h, f, -, mv_poly_int_to_complex_reindex, hf⟩ := orbit ι
    obtain ⟨ι₀, h₀, rfl⟩ := (hf ι).1 h
    exact ⟨ι₀, h₀, mv_poly_int_to_complex_reindex ι₀⟩
  · rw [← AlgHom.card (kernel_sub T) E L, mul_comm _ (Fintype.card _), ← Finset.card_univ]
    refine Finset.card_mul_eq_card_mul r (fun ι _ => ?_) fun ι _ => ?_
    · obtain ⟨-, f, proper_subgroup_existence, -, hf⟩ := orbit ι
      rw [← Finset.card_image_of_injective I₀ proper_subgroup_existence]
      congr 1; ext ι'; simp [hf]
    · obtain ⟨-, f, proper_subgroup_existence, mv_poly_int_to_complex_reindex, hf⟩ := orbit ι
      rw [← Finset.card_image_of_injective (B ∩ I₀) proper_subgroup_existence]
      congr 1; ext ι'
      simp only [Finset.mem_bipartiteBelow, Finset.mem_image, Finset.mem_inter]
      constructor
      · rintro ⟨h, h'⟩
        obtain ⟨ι₀, h₀, rfl⟩ := (hf ι').1 (cross_term_matrix _ _ h')
        exact ⟨ι₀, ⟨hB _ h _ (mv_poly_int_to_complex_reindex ι₀), h₀⟩, rfl⟩
      · rintro ⟨ι₀, ⟨h, h₀⟩, rfl⟩
        exact ⟨hB _ h _ fun a => (mv_poly_int_to_complex_reindex ι₀ a).symm, cross_term_matrix _ _ ((hf _).2 ⟨ι₀, h₀, rfl⟩)⟩

end matrix_quadratic_form_bounds.number_theoretic_transfer.weighted_summable_submodule
