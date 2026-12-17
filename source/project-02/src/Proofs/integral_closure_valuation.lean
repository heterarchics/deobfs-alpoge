import Proofs.valuation_axiom_hierarchy

namespace bounded_height_framework.filter_structure_shift_lift_convexity.integral_closure_valuation_membership
open valuation_derivation_degree.V IsLocalRing Polynomial IntermediateField Module
open scoped Classical Polynomial.Bivariate
variable {K L : Type} [Field K] [Field L] [Algebra K L]

theorem gen_le {R : Subring K} {φ x : L} (h : x ∈ gen R {φ}) : x ∈ integral_closure_gen_valuation_ring_axioms R φ :=
  isIntegral_algebraMap (R := gen R {φ}) (x := ⟨x, h⟩)

theorem algebra_map_mem_adjoin_phi {R : Subring K} {φ : L} {a : K} (h : a ∈ R) : algebraMap K L a ∈ integral_closure_gen_valuation_ring_axioms R φ :=
  gen_le (algebra_map_mem_gen h)

theorem subring_inclusion_monotonicity {R R' : Subring K} (h : R ≤ R') {φ : L} : integral_closure_gen_valuation_ring_axioms R φ ≤ integral_closure_gen_valuation_ring_axioms R' φ := fun _ hx =>
  mem_adjoin_iff_isIntegral_valuation_ring_axioms.2 <| IsIntegral.map_of_comp_eq (T := gen R' {φ}) (Subring.inclusion (gen_mono_x h subset_rfl))
    (RingHom.id L) rfl (mem_adjoin_iff_isIntegral_valuation_ring_axioms.1 hx)

theorem adic_subring_le_valuation_ring {W : ValuationSubring K} {U : ValuationSubring L} (h : weighted_homogeneous_support_condition W U) {φ x : L} (hφ : φ ∈ U)
    (hx : x ∈ integral_closure_gen_valuation_ring_axioms W.toSubring φ) : x ∈ U := by
  have le : gen W.toSubring {φ} ≤ U.toSubring := gen_le_iff.2 ⟨fun a ha => (h a).2 ha, Set.singleton_subset_iff.2 hφ⟩
  have : IsIntegral U x := IsIntegral.map_of_comp_eq (T := U) (Subring.inclusion le) (RingHom.id L) rfl (mem_adjoin_iff_isIntegral_valuation_ring_axioms.1 hx)
  obtain ⟨y, rfl⟩ := (IsIntegrallyClosed.isIntegral_iff (R := U) (K := L)).1 this
  exact y.2

theorem aeval_fin_bot_in_adjoin {R : Subring K} {C : Subring L} (h : ∀ a ∈ R, algebraMap K L a ∈ C) {φ : L} (hφ : φ ∈ C) {p : K[X]}
    (hp : ∀ n, p.coeff n ∈ R) : aeval φ p ∈ C := by
  rw [aeval_eq_sum_range]
  exact sum_mem fun n _ => by rw [Algebra.smul_def]; exact mul_mem (h _ (hp n)) (pow_mem hφ n)

theorem val_poly_in_subring {R : Subring K} {C : Subring L} (h : ∀ a ∈ R, algebraMap K L a ∈ C) {φ z : L} (hφ : φ ∈ C) (hz : z ∈ C)
    {p : K[X][Y]} (hp : ∀ i j, (p.coeff i).coeff j ∈ R) : aevalAeval φ z p ∈ C := by
  rw [p.as_sum_range_C_mul_X_pow, map_sum]
  refine sum_mem fun n _ => ?_
  rw [map_mul, map_pow, aevalAeval_C, aevalAeval_Y]
  exact mul_mem (aeval_fin_bot_in_adjoin h hφ (hp n)) (pow_mem hz n)

theorem formal_derivative_coefficient (G : K[X][Y]) (n : ℕ) : (derivative_monomial_map G).coeff n = derivative (G.coeff n) := by
  rw [derivative_monomial_map, sum_def, finsetSum_coeff]
  simp only [coeff_monomial, Finset.sum_ite_eq', Polynomial.mem_support_iff]
  split_ifs with h
  · rfl
  · rw [not_not.1 h, map_zero]

theorem partial_derivative_preserves_lifted_subring {R : Subring K} {p : K[X][Y]} (hp : ∀ i j, (p.coeff i).coeff j ∈ R) (i j : ℕ) :
    ((derivative_monomial_map p).coeff i).coeff j ∈ R := by
  rw [formal_derivative_coefficient, coeff_derivative]
  exact mul_mem (hp _ _) (add_mem (natCast_mem _ _) (one_mem _))

theorem derivative_preserves_lifted_subring {R : Subring K} {p : K[X][Y]} (hp : ∀ i j, (p.coeff i).coeff j ∈ R) (i j : ℕ) :
    ((derivative p).coeff i).coeff j ∈ R := by
  rw [coeff_derivative, ← Nat.cast_succ, coeff_mul_natCast]
  exact mul_mem (hp _ _) (natCast_mem _ _)

theorem formal_derivative_commutes_with_polynomial_derivative (G : K[X][Y]) : derivative (derivative_monomial_map G) = derivative_monomial_map (derivative G) := by
  ext1 n
  rw [coeff_derivative, formal_derivative_coefficient, formal_derivative_coefficient, coeff_derivative, derivative_mul]
  simp

theorem chain_property (d : Derivation K L L) (φ z : L) (G : K[X][Y]) :
    d (aevalAeval φ z G) = aevalAeval φ z (derivative_monomial_map G) * d φ + aevalAeval φ z (derivative G) * d z := by
  induction G using Polynomial.induction_on' with
  | add p q hp hq =>
    have : derivative_monomial_map (p + q) = derivative_monomial_map p + derivative_monomial_map q := by ext1 n; simp [formal_derivative_coefficient]
    simp only [this, map_add, hp, hq]; ring
  | monomial n a =>
    have : derivative_monomial_map (monomial n a) = monomial n (derivative a) := by
      ext1 i; rw [formal_derivative_coefficient, coeff_monomial, coeff_monomial]; split_ifs <;> simp
    rw [this, derivative_monomial]
    simp only [← C_mul_X_pow_eq_monomial, map_mul, map_pow, aevalAeval_C, aevalAeval_Y, map_natCast,
      Derivation.leibniz, Derivation.leibniz_pow, Derivation.map_aeval, smul_eq_mul, nsmul_eq_mul]
    ring

theorem mu_in_valuation_subring (U : ValuationSubring L) {A B a b c s t μ : L} (ha : a ∈ U) (hb : b ∈ U) (hc : c ∈ U) (hs : s ∈ U)
    (ht : t ∈ U) (h0 : a * c - b ^ 2 ≠ 0) (hH : (a * c - b ^ 2)⁻¹ ∈ U) (hB : B ≠ 0)
    (h1 : μ * (a * B - b * A) = s * A) (h2 : μ * (b * B - c * A) = t * B) : μ ∈ U := by
  by_cases h : A / B ∈ U
  · have : μ = (a * c - b ^ 2)⁻¹ * (c * s * (A / B) - b * t) := by
      field_simp
      linear_combination c * h1 - b * h2
    exact this ▸ mul_mem hH (sub_mem (mul_mem (mul_mem hc hs) h) (mul_mem hb ht))
  · have h' := (U.mem_or_inv_mem _).resolve_left h
    have hA : A ≠ 0 := fun e => h (by rw [e, zero_div]; exact zero_mem _)
    have : μ = (a * c - b ^ 2)⁻¹ * (b * s - a * t * (A / B)⁻¹) := by
      field_simp
      linear_combination b * h1 - a * h2
    exact this ▸ mul_mem hH (sub_mem (mul_mem hb hs) (mul_mem (mul_mem ha ht) h'))

theorem transcendental_representation_uniqueness {φ y : L} (h : Transcendental K φ) {p q : K[X]} (hp : trace_represented_by_polynomial φ y p) (hq : trace_represented_by_polynomial φ y q) :
    p = q := transcendental_iff_injective.1 h (hp.symm.trans hq)

theorem matrix_det_times_vector_in_subring {A ι : Type} [CommRing A] [Fintype ι] [DecidableEq ι] (C : Subring A) (M : Matrix ι ι A)
    (v : ι → A) (hM : ∀ i j, M i j ∈ C) (frame_derivative_formula : ∀ i, M.mulVec v i ∈ C) (i : ι) : M.det * v i ∈ C := by
  let N : Matrix ι ι C := fun i j => ⟨M i j, hM i j⟩
  have e : M = C.subtype.mapMatrix N := rfl
  have : M.det * v i = M.adjugate.mulVec (M.mulVec v) i := by
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]; rfl
  rw [this]
  refine sum_mem fun j _ => mul_mem ?_ (frame_derivative_formula j)
  rw [e, ← RingHom.map_adjugate]
  exact (N.adjugate i j).2

theorem det_mem_valuation_subring_intermediate_field_integral_subalgebra {A ι : Type} [CommRing A] [Fintype ι] [DecidableEq ι] (C : Subring A) (M : Matrix ι ι A)
    (hM : ∀ i j, M i j ∈ C) : M.det ∈ C := by
  let N : Matrix ι ι C := fun i j => ⟨M i j, hM i j⟩
  have e : M = C.subtype.mapMatrix N := rfl
  rw [e, ← RingHom.map_det]
  exact N.det.2

theorem det_matrix_eval_times_element_in_subring {φ : L} (h : Transcendental K φ) [FiniteDimensional K⟮φ⟯ L] (C : Subring L)
    (β : Fin (finrank K⟮φ⟯ L) → L) (p : Matrix _ _ K[X]) (hβ : ∀ a, β a ∈ C)
    (hp : ∀ a a', trace_represented_by_polynomial φ (β a * β a') (p a a')) (h0 : p.det ≠ 0) (hC : ∀ a a', aeval φ (p a a') ∈ C) (y : L)
    (hy : ∀ a, (Algebra.trace K⟮φ⟯ L (y * β a) : L) ∈ C) : aeval φ p.det * y ∈ C := by
  have e : (algebraMap K⟮φ⟯ L).mapMatrix (Algebra.traceMatrix K⟮φ⟯ β) = (aeval φ : K[X] →ₐ[K] L).mapMatrix p := by
    ext a a'; exact hp a a'
  have e' : algebraMap K⟮φ⟯ L (Algebra.traceMatrix K⟮φ⟯ β).det = aeval φ p.det := by
    rw [RingHom.map_det, AlgHom.map_det, e]
  have li : LinearIndependent K⟮φ⟯ β := by
    by_contra c
    have := Algebra.discr_zero_of_not_linearIndependent K⟮φ⟯ c
    rw [Algebra.discr_def] at this
    apply h0 (transcendental_iff_injective.1 h _)
    rw [← e', map_zero]
    convert map_zero (algebraMap K⟮φ⟯ L)
  have : Nonempty (Fin (finrank K⟮φ⟯ L)) := ⟨⟨0, finrank_pos⟩⟩
  let b := basisOfLinearIndependentOfCardEqFinrank li (Fintype.card_fin _)
  have hb : (b : _ → L) = β := coe_basisOfLinearIndependentOfCardEqFinrank _ _
  have t := Algebra.traceMatrix_of_basis_mulVec b y
  rw [hb] at t
  rw [← b.sum_equivFun y, Finset.mul_sum, hb]
  refine sum_mem fun a _ => ?_
  rw [Algebra.smul_def, ← mul_assoc, ← e', ← map_mul]
  refine mul_mem ?_ (hβ a)
  have := matrix_det_times_vector_in_subring (C.comap (algebraMap K⟮φ⟯ L)) (Algebra.traceMatrix K⟮φ⟯ β) (b.equivFun y)
    (fun i j => by have := hC i j; rwa [← hp i j] at this) (fun i => by rw [t]; exact hy i) a
  convert Subring.mem_comap.1 this

theorem exists_unit_integral_scaling_for_element (W : ValuationSubring K) {s : Set L} {y : L} (h : y ∈ gen (⊤ : Subring K) s) :
    ∃ a ∈ W, a ≠ 0 ∧ algebraMap K L a * y ∈ gen W.toSubring s := by
  induction h using Subring.closure_induction with
  | mem x hx =>
    rcases hx with ⟨a, -, rfl⟩ | hx
    · by_cases h : a ∈ W
      · exact ⟨1, one_mem _, one_ne_zero, by simpa using algebra_map_mem_gen h⟩
      · have a0 : a ≠ 0 := fun e => h (e ▸ zero_mem _)
        exact ⟨a⁻¹, (W.mem_or_inv_mem a).resolve_left h, inv_ne_zero a0, by
          rw [← map_mul, inv_mul_cancel₀ a0, map_one]; exact one_mem _⟩
    · exact ⟨1, one_mem _, one_ne_zero, by simpa using mem_gen_of_mem_set hx⟩
  | zero => exact ⟨1, one_mem _, one_ne_zero, by simp⟩
  | one => exact ⟨1, one_mem _, one_ne_zero, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha, a0, hx⟩ := hx
    obtain ⟨b, hb, index_three, hy⟩ := hy
    refine ⟨a * b, mul_mem ha hb, mul_ne_zero a0 index_three, ?_⟩
    convert add_mem (mul_mem (algebra_map_mem_gen (R := W.toSubring) hb) hx) (mul_mem (algebra_map_mem_gen ha) hy) using 1
    rw [map_mul]; ring
  | neg x _ hx =>
    obtain ⟨a, ha, a0, hx⟩ := hx
    exact ⟨a, ha, a0, by rw [mul_neg]; exact neg_mem hx⟩
  | mul x y _ _ hx hy =>
    obtain ⟨a, ha, a0, hx⟩ := hx
    obtain ⟨b, hb, index_three, hy⟩ := hy
    refine ⟨a * b, mul_mem ha hb, mul_ne_zero a0 index_three, ?_⟩
    convert mul_mem hx hy using 1
    rw [map_mul]; ring

theorem element_in_subring_via_partition_of_unity {ι : Type} (C : Subring L) (s : Finset ι) (β h : ι → L) (hβ : ∀ i, β i ∈ C)
    (hh : ∀ i ∈ s, h i ∈ C) (e : ∑ i ∈ s, β i * h i = 1) {y : L} (hy : ∀ i ∈ s, ∃ n : ℕ, h i ^ n * y ∈ C) : y ∈ C := by
  let I : Ideal C :=
    { carrier := {r | r * y ∈ C}
      add_mem' := fun {a b} ha hb => by
        have := add_mem (show _ ∈ C from ha) (show _ ∈ C from hb)
        rwa [← add_mul] at this
      zero_mem' := by simp
      smul_mem' := fun c x hx => by
        have := mul_mem c.2 (show _ ∈ C from hx)
        rwa [← mul_assoc] at this }
  have e' : ∑ i : s, (⟨β i, hβ i⟩ : C) * ⟨h i, hh i i.2⟩ = 1 := by
    apply Subtype.ext
    rw [AddSubmonoidClass.coe_finsetSum, OneMemClass.coe_one, ← e, ← Finset.sum_coe_sort s]
    rfl
  have : (1 : C) ∈ I.radical := e' ▸ sum_mem fun i _ => Ideal.mul_mem_left _ _ (hy i i.2)
  obtain ⟨n, hn⟩ := this
  have : ((1 ^ n : C) : L) * y ∈ C := hn
  simpa using this

end bounded_height_framework.filter_structure_shift_lift_convexity.integral_closure_valuation_membership
