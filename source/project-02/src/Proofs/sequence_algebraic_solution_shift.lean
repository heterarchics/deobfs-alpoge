import Proofs.interleave_sequence_bounds
noncomputable section
namespace bounded_height_framework.algebraic_independence_bounding
namespace transcendental_element_existence
open MvPolynomial V.extended_scheme_height_properties computable_polynomial_axioms_and_schanuel

theorem sequence_property_preserved_under_equivalence (E : List signed_nat_list) (x x' : ℕ → ℂ) (h : equivalent_characters x x') (hs : satisfiable_by_interleave E x) : satisfiable_by_interleave E x' := by
  obtain ⟨y, hy⟩ := hs
  let f : MvPolynomial ℕ ℤ →+* ℂ := (aeval (R := ℤ) x).toRingHom
  let f' : MvPolynomial ℕ ℤ →+* ℂ := (aeval (R := ℤ) x').toRingHom
  have : (RingHom.ker f).IsPrime := RingHom.ker_isPrime f
  let φ₁ : MvPolynomial ℕ ℤ ⧸ RingHom.ker f →+* ℂ := RingHom.kerLift f
  have hφ₁ : Function.Injective φ₁ := RingHom.kerLift_injective f
  let φ₂ : MvPolynomial ℕ ℤ ⧸ RingHom.ker f →+* ℂ :=
    Ideal.Quotient.lift (RingHom.ker f) f' fun a ha => (h a).mp ha
  have hφ₂ : Function.Injective φ₂ := by
    rw [injective_iff_map_eq_zero]
    intro d hd
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective d
    rw [Ideal.Quotient.lift_mk] at hd
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ((h a).mpr hd)
  let ι₁ : FractionRing (MvPolynomial ℕ ℤ ⧸ RingHom.ker f) →+* ℂ := IsFractionRing.lift hφ₁
  let ι₂ : FractionRing (MvPolynomial ℕ ℤ ⧸ RingHom.ker f) →+* ℂ := IsFractionRing.lift hφ₂
  let a : ℕ → FractionRing (MvPolynomial ℕ ℤ ⧸ RingHom.ker f) := fun j =>
    algebraMap _ _ (Ideal.Quotient.mk (RingHom.ker f) (X j))
  have e₁ : ∀ j, ι₁ (a j) = x j := fun j => by
    simp only [ι₁, a, IsFractionRing.lift_algebraMap, φ₁, RingHom.kerLift_mk, f]; simp
  have e₂ : ∀ j, ι₂ (a j) = x' j := fun j => by
    simp only [ι₂, a, IsFractionRing.lift_algebraMap, φ₂, Ideal.Quotient.lift_mk, f']; simp
  obtain ⟨y', hy', -⟩ := transfer ι₁ ι₂ a E y (by simpa only [e₁, interleave_eq_complex_interleave] using hy)
  exact ⟨y', by simpa only [e₂, interleave_eq_complex_interleave] using hy'⟩

theorem existence_algebraic_solution (E : List signed_nat_list) (x : ℕ → ℂ) (hs : satisfiable_by_interleave E x) : ∃ y, (∀ c ∈ E, c.val (matrix_patch x y) = 0) ∧
    ∀ i, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range x)) (y i) := by
  obtain ⟨y, hy⟩ := hs
  let a : ℕ → IntermediateField.adjoin ℚ (Set.range x) := fun j =>
    ⟨x j, IntermediateField.subset_adjoin ℚ _ ⟨j, rfl⟩⟩
  have e : ∀ j, algebraMap (IntermediateField.adjoin ℚ (Set.range x)) ℂ (a j) = x j := fun _ => rfl
  obtain ⟨y', hy', halg⟩ := transfer (algebraMap _ ℂ) (algebraMap _ ℂ) a E y
    (by simpa only [e, interleave_eq_complex_interleave] using hy)
  refine ⟨y', by simpa only [e, interleave_eq_complex_interleave] using hy', fun i => ?_⟩
  obtain ⟨p, hp, hp0⟩ := halg i
  exact ⟨p, hp, by rwa [Polynomial.aeval_def]⟩

def shift_label : ℕ → Option ℕ
  | 0 => none
  | n + 1 => some n

def mv_to_poly_equiv (p : MvPolynomial ℕ ℤ) : Polynomial (MvPolynomial ℕ ℤ) := optionEquivLeft ℤ ℕ (rename shift_label p)

theorem eval_option_poly_eval_eq {S : Type} [CommRing S] (t : S) (x : ℕ → S) (p : MvPolynomial ℕ ℤ) :
    (mv_to_poly_equiv p).eval₂ (aeval (R := ℤ) x).toRingHom t = aeval (cons_nat t x) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp only [mv_to_poly_equiv, rename_C, optionEquivLeft_C, Polynomial.eval₂_C]; simp
  | add p q hp hq => simp only [mv_to_poly_equiv] at *; rw [map_add, map_add, Polynomial.eval₂_add, hp, hq, map_add]
  | mul_X p n hp =>
    simp only [mv_to_poly_equiv] at *
    rw [map_mul, map_mul, Polynomial.eval₂_mul, hp, map_mul, rename_X]
    cases n with
    | zero => simp [shift_label, optionEquivLeft_X_none, cons_nat]
    | succ n => simp [shift_label, optionEquivLeft_X_some, cons_nat]

def adjoin_element_of_sequence (x : ℕ → ℂ) (j : ℕ) : IntermediateField.adjoin ℚ (Set.range x) :=
  ⟨x j, IntermediateField.subset_adjoin ℚ _ ⟨j, rfl⟩⟩

theorem aeval_adjoin_coeq_complex (x : ℕ → ℂ) (r : MvPolynomial ℕ ℤ) : ((aeval (adjoin_element_of_sequence x) r : IntermediateField.adjoin ℚ (Set.range x)) : ℂ) = aeval x r := by
  induction r using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, IntermediateField.coe_add, hp, hq]
  | mul_X p n hp => simp only [map_mul, IntermediateField.coe_mul, hp, aeval_X, adjoin_element_of_sequence]

theorem polynomial_aeval_map_shift (x : ℕ → ℂ) (t : ℂ) (p : MvPolynomial ℕ ℤ) :
    Polynomial.aeval t ((mv_to_poly_equiv p).map (aeval (R := ℤ) (adjoin_element_of_sequence x)).toRingHom) = aeval (cons_nat t x) p := by
  rw [Polynomial.aeval_def, Polynomial.eval₂_map, ← eval_option_poly_eval_eq]
  congr 1
  ext r <;> simp [adjoin_element_of_sequence]

theorem aeval_composition_transcendental_iff (x : ℕ → ℂ) (t : ℂ) (ht : Transcendental (IntermediateField.adjoin ℚ (Set.range x)) t)
    (p : MvPolynomial ℕ ℤ) : aeval (cons_nat t x) p = 0 ↔ ∀ k, aeval x ((mv_to_poly_equiv p).coeff k) = 0 := by
  rw [← polynomial_aeval_map_shift]
  constructor
  · intro h k
    have h0 := transcendental_iff.mp ht _ h
    have h1 := congrArg (fun q => ((q.coeff k : IntermediateField.adjoin ℚ (Set.range x)) : ℂ)) h0
    simp only [Polynomial.coeff_map, Polynomial.coeff_zero, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_adjoin_coeq_complex,
      ZeroMemClass.coe_zero] at h1
    exact h1
  · intro h
    have h0 : (mv_to_poly_equiv p).map (aeval (R := ℤ) (adjoin_element_of_sequence x)).toRingHom = 0 := by
      refine Polynomial.ext fun k => ?_
      rw [Polynomial.coeff_map, Polynomial.coeff_zero]
      apply Subtype.ext
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_adjoin_coeq_complex, ZeroMemClass.coe_zero]
      exact h k
    rw [h0, map_zero]

theorem equivalence_preserved_under_composition (x x' : ℕ → ℂ) (t t' : ℂ) (h : equivalent_characters x x')
    (ht : Transcendental (IntermediateField.adjoin ℚ (Set.range x)) t)
    (ht' : Transcendental (IntermediateField.adjoin ℚ (Set.range x')) t') : equivalent_characters (cons_nat t x) (cons_nat t' x') := by
  intro p
  rw [aeval_composition_transcendental_iff x t ht, aeval_composition_transcendental_iff x' t' ht']
  exact forall_congr' fun k => h _

end transcendental_element_existence
end bounded_height_framework.algebraic_independence_bounding
