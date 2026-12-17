module
public import Proofs.valuation_lifting_specialization

@[expose] public section

noncomputable section
namespace bounded_height_framework.valuation_transcendence_main
open Module Polynomial IntermediateField valuation_height_bounds_4.heights_valuations_kahler bounded_height_framework.V

namespace valuation_integral_closure

section Point
variable {R S : Type} [Field R] [Field S] (w : valuation_data_diophantine_approximation_framework_2 R S)

theorem val_agrees_with_phi_valuation_filtration_derivatives {x : R} (hx : x ∈ w.A) : w.val x = w.φ ⟨x, hx⟩ := by
  simp [valuation_data_diophantine_approximation_framework_2.val, hx]

theorem add_preserves_val {x y : R} (hx : x ∈ w.A) (hy : y ∈ w.A) : w.val (x + y) = w.val x + w.val y := by
  rw [val_agrees_with_phi_valuation_filtration_derivatives w hx, val_agrees_with_phi_valuation_filtration_derivatives w hy, val_agrees_with_phi_valuation_filtration_derivatives w (w.A.add_mem hx hy), ← map_add]; rfl

theorem valuation_preserves_multiplication_valuation_ring_hom_and_derivations {x y : R} (hx : x ∈ w.A) (hy : y ∈ w.A) : w.val (x * y) = w.val x * w.val y := by
  rw [val_agrees_with_phi_valuation_filtration_derivatives w hx, val_agrees_with_phi_valuation_filtration_derivatives w hy, val_agrees_with_phi_valuation_filtration_derivatives w (w.A.mul_mem hx hy), ← map_mul]; rfl

theorem valuation_maps_one_to_one_valuation_ring_hom_and_derivations : w.val 1 = 1 := by
  rw [val_agrees_with_phi_valuation_filtration_derivatives w w.A.one_mem]; exact map_one w.φ

theorem valuation_maps_zero_to_zero_valuation_ring_hom_and_derivations : w.val 0 = 0 := by
  rw [val_agrees_with_phi_valuation_filtration_derivatives w w.A.zero_mem]; exact map_zero w.φ

theorem val_preserves_nat_pow {x : R} (hx : x ∈ w.A) (n : ℕ) : w.val (x ^ n) = w.val x ^ n := by
  induction n with
  | zero => simp [valuation_maps_one_to_one_valuation_ring_hom_and_derivations]
  | succ n ih => rw [pow_succ, valuation_preserves_multiplication_valuation_ring_hom_and_derivations w (w.A.pow_mem hx n) hx, ih, pow_succ]

theorem val_finset_sum_valuation_integral_closure_3 {ι : Type} (s : Finset ι) (f : ι → R) (h : ∀ i ∈ s, f i ∈ w.A) :
    ∑ i ∈ s, f i ∈ w.A ∧ w.val (∑ i ∈ s, f i) = ∑ i ∈ s, w.val (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [valuation_maps_zero_to_zero_valuation_ring_hom_and_derivations, w.A.zero_mem]
  | insert a s ha ih =>
    have ih := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    have bilinear_form_add_left_pointwise_product_bilinear_shift := h a (Finset.mem_insert_self a s)
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact ⟨w.A.add_mem bilinear_form_add_left_pointwise_product_bilinear_shift ih.1, by rw [add_preserves_val w bilinear_form_add_left_pointwise_product_bilinear_shift ih.1, ih.2]⟩

theorem rel_inv_eq_inv_val {x : R} (hx : x ∈ w.A) (hx' : x⁻¹ ∈ w.A) (h0 : x ≠ 0) : w.val x⁻¹ = (w.val x)⁻¹ := by
  have h := valuation_preserves_multiplication_valuation_ring_hom_and_derivations w hx hx'
  rw [mul_inv_cancel₀ h0, valuation_maps_one_to_one_valuation_ring_hom_and_derivations] at h
  exact eq_inv_of_mul_eq_one_right h.symm

theorem val_ne_zero_2 {x : R} (hx : x ∈ w.A) (hx' : x⁻¹ ∈ w.A) (h0 : x ≠ 0) : w.val x ≠ 0 := by
  intro h
  have h1 := valuation_preserves_multiplication_valuation_ring_hom_and_derivations w hx hx'
  rw [mul_inv_cancel₀ h0, valuation_maps_one_to_one_valuation_ring_hom_and_derivations, h, zero_mul] at h1
  exact one_ne_zero h1

end Point

section Spec
variable {k F : Type} [Field k] [Field F] (z : valuation_data_diophantine_approximation_framework_2 k F)

theorem map_poly_coeff_valuation_adjoin_simple (B : k[X]) (j : ℕ) : (lift_polynomial_heights_valuations_kahler z B).coeff j = z.val (B.coeff j) := by
  classical
  simp only [lift_polynomial_heights_valuations_kahler, finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h, valuation_maps_zero_to_zero_valuation_ring_hom_and_derivations]

theorem map_poly_natDegree_le (B : k[X]) : (lift_polynomial_heights_valuations_kahler z B).natDegree ≤ B.natDegree :=
  natDegree_le_iff_coeff_eq_zero.mpr fun j hj => by
    rw [map_poly_coeff_valuation_adjoin_simple, coeff_eq_zero_of_natDegree_lt hj, valuation_maps_zero_to_zero_valuation_ring_hom_and_derivations]

theorem map_poly_zero : lift_polynomial_heights_valuations_kahler z 0 = 0 := by simp [lift_polynomial_heights_valuations_kahler]

theorem map_poly_ne_zero {B : k[X]} (h : z.val B.leadingCoeff ≠ 0) : lift_polynomial_heights_valuations_kahler z B ≠ 0 := fun h0 => h (by
  rw [Polynomial.leadingCoeff, ← map_poly_coeff_valuation_adjoin_simple, h0, coeff_zero])

theorem spec_coeff (G : k[X][X]) (i : ℕ) : (spec z G).coeff i = lift_polynomial_heights_valuations_kahler z (G.coeff i) := by
  classical
  simp only [spec, finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h, map_poly_zero]

theorem map_iterated_poly_natDegree (G : k[X][X]) (h : z.val G.leadingCoeff.leadingCoeff ≠ 0) :
    (spec z G).natDegree = G.natDegree :=
  natDegree_eq_of_le_of_coeff_ne_zero
    (natDegree_le_iff_coeff_eq_zero.mpr fun j hj => by
      rw [spec_coeff, coeff_eq_zero_of_natDegree_lt hj, map_poly_zero])
    (by rw [spec_coeff]; exact map_poly_ne_zero z h)

variable {K K' : Type} [Field K] [Algebra k K] [Field K'] [Algebra F K'] (w : valuation_data_diophantine_approximation_framework_2 K K')

theorem val_respects_aeval
    (hz : ∀ c ∈ z.A, algebraMap k K c ∈ w.A ∧ w.val (algebraMap k K c) = algebraMap F K' (z.val c))
    {t : K} (ht : t ∈ w.A) {B : k[X]} (hB : ∀ j, B.coeff j ∈ z.A) :
    aeval t B ∈ w.A ∧ w.val (aeval t B) = aeval (w.val t) (lift_polynomial_heights_valuations_kahler z B) := by
  have log_height_bound_2 : ∀ j ∈ B.support, algebraMap k K (B.coeff j) * t ^ j ∈ w.A := fun j _ =>
    w.A.mul_mem (hz _ (hB j)).1 (w.A.pow_mem ht j)
  have hs := val_finset_sum_valuation_integral_closure_3 w B.support _ log_height_bound_2
  have heq : aeval t B = ∑ j ∈ B.support, algebraMap k K (B.coeff j) * t ^ j := by
    rw [aeval_def, eval₂_eq_sum, Polynomial.sum_def]
  refine ⟨heq ▸ hs.1, ?_⟩
  rw [heq, hs.2, lift_polynomial_heights_valuations_kahler, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [valuation_preserves_multiplication_valuation_ring_hom_and_derivations w (hz _ (hB j)).1 (w.A.pow_mem ht j), (hz _ (hB j)).2, val_preserves_nat_pow w ht, aeval_monomial]

end Spec

section Basis
variable {k K F K' : Type} [Field k] [Field K] [Algebra k K] [Field F] [Field K'] [Algebra F K']

variable (F) in
def val_in_adjoin (w : valuation_data_diophantine_approximation_framework_2 K K') (t' : K') (x : K) : Prop := x ∈ w.A ∧ w.val x ∈ F⟮t'⟯

variable (F) in
def basis_val_in_adjoin {t : K} {ι : Type} (b : Basis ι k⟮t⟯ K) (w : valuation_data_diophantine_approximation_framework_2 K K') (t' : K') (x : K) : Prop :=
  ∀ a, val_in_adjoin F w t' (b.repr x a : K)

variable {w : valuation_data_diophantine_approximation_framework_2 K K'} {t' : K'}

theorem val_in_adjoin.add {x y : K} (hx : val_in_adjoin F w t' x) (hy : val_in_adjoin F w t' y) :
    val_in_adjoin F w t' (x + y) :=
  ⟨w.A.add_mem hx.1 hy.1, by rw [add_preserves_val w hx.1 hy.1]; exact add_mem hx.2 hy.2⟩

theorem val_in_adjoin.mul {x y : K} (hx : val_in_adjoin F w t' x) (hy : val_in_adjoin F w t' y) :
    val_in_adjoin F w t' (x * y) :=
  ⟨w.A.mul_mem hx.1 hy.1, by rw [valuation_preserves_multiplication_valuation_ring_hom_and_derivations w hx.1 hy.1]; exact mul_mem hx.2 hy.2⟩

theorem integral_element_zero_valuation_integral_closure_3 : val_in_adjoin F w t' 0 := ⟨w.A.zero_mem, by rw [valuation_maps_zero_to_zero_valuation_ring_hom_and_derivations]; exact zero_mem _⟩

theorem integral_element_one_valuation_integral_closure_3 : val_in_adjoin F w t' 1 := ⟨w.A.one_mem, by rw [valuation_maps_one_to_one_valuation_ring_hom_and_derivations]; exact one_mem _⟩

theorem integral_element_finset_sum_valuation_integral_closure_3 {ι : Type} (s : Finset ι) (f : ι → K) (h : ∀ i ∈ s, val_in_adjoin F w t' (f i)) :
    val_in_adjoin F w t' (∑ i ∈ s, f i) := by
  have hs := val_finset_sum_valuation_integral_closure_3 w s f fun i hi => (h i hi).1
  exact ⟨hs.1, by rw [hs.2]; exact sum_mem fun i hi => (h i hi).2⟩

variable {t : K} {ι : Type} (b : Basis ι k⟮t⟯ K)

theorem homogenized_eval_expanded [Fintype ι] (hb : ∀ a, b a ∈ w.A) {x : K} (hx : basis_val_in_adjoin F b w t' x) :
    x ∈ w.A ∧ w.val x = ∑ a, (⟨w.val (b.repr x a), (hx a).2⟩ : F⟮t'⟯) • w.val (b a) := by
  have log_height_bound_2 : ∀ a ∈ Finset.univ, ((b.repr x a : k⟮t⟯) : K) * b a ∈ w.A := fun a _ =>
    w.A.mul_mem (hx a).1 (hb a)
  have hs := val_finset_sum_valuation_integral_closure_3 w Finset.univ _ log_height_bound_2
  have heq : x = ∑ a, ((b.repr x a : k⟮t⟯) : K) * b a := by
    conv_lhs => rw [← b.sum_repr x]
    rfl
  refine ⟨heq ▸ hs.1, ?_⟩
  calc w.val x = w.val (∑ a, ((b.repr x a : k⟮t⟯) : K) * b a) := congrArg w.val heq
    _ = _ := by
      rw [hs.2]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [valuation_preserves_multiplication_valuation_ring_hom_and_derivations w (hx a).1 (hb a)]
      rfl

theorem integral_element_repr_compat [Fintype ι] (hb : ∀ a, b a ∈ w.A) (b' : Basis ι F⟮t'⟯ K') (hb' : ∀ a, b' a = w.val (b a)) {x : K}
    (hx : basis_val_in_adjoin F b w t' x) (a : ι) : (b'.repr (w.val x) a : K') = w.val (b.repr x a) := by
  rw [(homogenized_eval_expanded b hb hx).2]
  simp_rw [← hb']
  rw [b'.repr_sum_self]

theorem integral_element_basis_vector [DecidableEq ι] (l : ι) : basis_val_in_adjoin F b w t' (b l) := fun a => by
  rw [b.repr_self, Finsupp.single_apply]
  split_ifs
  · exact integral_element_one_valuation_integral_closure_3
  · exact integral_element_zero_valuation_integral_closure_3

theorem basis_val_in_adjoin.add {x y : K} (hx : basis_val_in_adjoin F b w t' x) (hy : basis_val_in_adjoin F b w t' y) :
    basis_val_in_adjoin F b w t' (x + y) := fun a => by
  rw [map_add, Finsupp.add_apply, IntermediateField.coe_add]
  exact (hx a).add (hy a)

theorem basis_val_in_adjoin.smul {x : K} (hx : basis_val_in_adjoin F b w t' x) {s : k⟮t⟯}
    (hs : val_in_adjoin F w t' (s : K)) : basis_val_in_adjoin F b w t' (s • x) := fun a => by
  rw [map_smul, Finsupp.smul_apply, smul_eq_mul, IntermediateField.coe_mul]
  exact hs.mul (hx a)

theorem integral_wrt_basis_finset_sum {κ : Type} (s : Finset κ) (f : κ → K) (h : ∀ i ∈ s, basis_val_in_adjoin F b w t' (f i)) :
    basis_val_in_adjoin F b w t' (∑ i ∈ s, f i) := fun a => by
  rw [map_sum, Finsupp.finsetSum_apply, AddSubmonoidClass.coe_finsetSum]
  exact integral_element_finset_sum_valuation_integral_closure_3 s _ fun i hi => h i hi a

theorem integral_wrt_basis_linear_comb [Fintype ι] (c : ι → K) (hc : ∀ a, c a ∈ k⟮t⟯) (hs : ∀ a, val_in_adjoin F w t' (c a)) :
    basis_val_in_adjoin F b w t' (∑ a, c a * b a) := by
  classical
  refine integral_wrt_basis_finset_sum b _ _ fun a _ => ?_
  have h := (integral_element_basis_vector (w := w) (t' := t') (F := F) b a).smul b (s := ⟨c a, hc a⟩) (hs a)
  exact h

theorem basis_val_in_adjoin.mul [Fintype ι] (h_log_height_2 : ∀ l l', basis_val_in_adjoin F b w t' (b l * b l')) {x y : K}
    (hx : basis_val_in_adjoin F b w t' x) (hy : basis_val_in_adjoin F b w t' y) : basis_val_in_adjoin F b w t' (x * y) := by
  have hbx : ∀ l, basis_val_in_adjoin F b w t' (b l * y) := by
    intro l
    rw [← b.sum_repr y, Finset.mul_sum]
    refine integral_wrt_basis_finset_sum b _ _ fun l' _ => ?_
    rw [mul_smul_comm]
    exact (h_log_height_2 l l').smul b (hy l')
  rw [← b.sum_repr x, Finset.sum_mul]
  refine integral_wrt_basis_finset_sum b _ _ fun l _ => ?_
  rw [smul_mul_assoc]
  exact (hbx l).smul b (hx l)

end Basis

section Trace
variable {k K F K' : Type} [Field k] [Field K] [Algebra k K] [Field F] [Field K'] [Algebra F K']
  {w : valuation_data_diophantine_approximation_framework_2 K K'} {t' : K'} {t : K} {ι : Type} [Fintype ι] (b : Basis ι k⟮t⟯ K)

theorem integral_element_trace_commutes [DecidableEq ι] (hb : ∀ a, b a ∈ w.A) (b' : Basis ι F⟮t'⟯ K') (hb' : ∀ a, b' a = w.val (b a))
    (h_log_height_2 : ∀ l l', basis_val_in_adjoin F b w t' (b l * b l')) {x : K} (hx : basis_val_in_adjoin F b w t' x) :
    w.val (Algebra.trace k⟮t⟯ K x : K) = (Algebra.trace F⟮t'⟯ K' (w.val x) : K') := by
  have hxa : ∀ a, basis_val_in_adjoin F b w t' (x * b a) := fun a => hx.mul b h_log_height_2 (integral_element_basis_vector b a)
  rw [Algebra.trace_eq_matrix_trace b, Algebra.trace_eq_matrix_trace b', Matrix.trace, Matrix.trace]
  simp only [Matrix.diag, Algebra.leftMulMatrix_eq_repr_mul]
  rw [AddSubmonoidClass.coe_finsetSum, AddSubmonoidClass.coe_finsetSum,
    (val_finset_sum_valuation_integral_closure_3 w _ _ fun a _ => (hxa a a).1).2]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [hb' a, ← valuation_preserves_multiplication_valuation_ring_hom_and_derivations w (homogenized_eval_expanded b hb hx).1 (hb a), integral_element_repr_compat b hb b' hb' (hxa a)]

theorem integral_element_adjoin_span (hb : ∀ a, b a ∈ w.A) (h_log_height_2 : ∀ l l', basis_val_in_adjoin F b w t' (b l * b l'))
    (h1 : basis_val_in_adjoin F b w t' 1) {y : K} (hy : basis_val_in_adjoin F b w t' y) {y' : K'} (hyv : w.val y = y')
    (hadj : Algebra.adjoin F⟮t'⟯ {y'} = ⊤) :
    ⊤ ≤ Submodule.span F⟮t'⟯ (Set.range fun a => w.val (b a)) := by
  have house_pow_le_pow_house : ∀ n : ℕ, basis_val_in_adjoin F b w t' (y ^ n) := by
    intro n
    induction n with
    | zero => simpa using h1
    | succ n ih => rw [pow_succ]; exact ih.mul b h_log_height_2 hy
  have hmem : ∀ n : ℕ, y' ^ n ∈ Submodule.span F⟮t'⟯ (Set.range fun a => w.val (b a)) := by
    intro n
    rw [← hyv, ← val_preserves_nat_pow w (homogenized_eval_expanded b hb hy).1, (homogenized_eval_expanded b hb (house_pow_le_pow_house n)).2]
    exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
  intro v _
  have boolean_component_weight : v ∈ Algebra.adjoin F⟮t'⟯ {y'} := hadj ▸ Algebra.mem_top
  rw [Algebra.adjoin_singleton_eq_range_aeval] at boolean_component_weight
  obtain ⟨p, rfl⟩ := boolean_component_weight
  rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_eq_sum_range]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hmem i)

end Trace

section Rational
variable {k K F K' : Type} [Field k] [Field K] [Algebra k K] [Field F] [Field K'] [Algebra F K']

theorem fraction_decomposition {t : K} (s : k⟮t⟯) :
    ∃ p q : k[X], aeval t q ≠ 0 ∧ (s : K) = aeval t p * (aeval t q)⁻¹ := by
  obtain ⟨p, q, h⟩ := (IntermediateField.mem_adjoin_simple_iff k (s : K)).mp s.2
  by_cases hq : aeval t q = 0
  · exact ⟨0, 1, by simp, by rw [h, hq, div_zero]; simp⟩
  · exact ⟨p, q, hq, by rw [h, div_eq_mul_inv]⟩

theorem alg_elem_preserved_under_embedding (z : valuation_data_diophantine_approximation_framework_2 k F) (w : valuation_data_diophantine_approximation_framework_2 K K')
    (hz : ∀ c ∈ z.A, algebraMap k K c ∈ w.A ∧ w.val (algebraMap k K c) = algebraMap F K' (z.val c))
    {t : K} (ht : t ∈ w.A) {t' : K'} (htv : w.val t = t') {p q : k[X]}
    (hp : ∀ j, p.coeff j ∈ z.A) (hq : ∀ j, q.coeff j ∈ z.A) (zero_character_bounded_denominator : aeval t q ≠ 0) (hinv : (aeval t q)⁻¹ ∈ w.A) :
    val_in_adjoin F w t' (aeval t p * (aeval t q)⁻¹) := by
  have hP := val_respects_aeval z w hz ht hp
  have hQ := val_respects_aeval z w hz ht hq
  refine ⟨w.A.mul_mem hP.1 hinv, ?_⟩
  rw [valuation_preserves_multiplication_valuation_ring_hom_and_derivations w hP.1 hinv, rel_inv_eq_inv_val w hQ.1 hinv zero_character_bounded_denominator, hP.2, hQ.2, htv]
  exact mul_mem (algebra_adjoin_le_adjoin F _ (aeval_mem_adjoin_singleton F _))
    (inv_mem (algebra_adjoin_le_adjoin F _ (aeval_mem_adjoin_singleton F _)))

end Rational

section Derivation
open TrivSqZeroExt

theorem exists_derivation_X_maps_to_one {F K : Type} [Field F] [CharZero F] [Field K] [Algebra F K] {t : K}
    (ht : Transcendental F t) [FiniteDimensional F⟮t⟯ K] : ∃ D : Derivation F K K, D t = 1 := by
  classical
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  have hx : AlgebraicIndependent F (fun _ : Unit => t) := algebraicIndependent_unique_type_iff.mpr ht
  let h_prime_order : MvPolynomial Unit F →ₐ[F] TrivSqZeroExt K K := MvPolynomial.aeval fun _ => inl t + inr 1
  have h0 : (fstHom F K K).comp h_prime_order = MvPolynomial.aeval fun _ : Unit => t :=
    MvPolynomial.algHom_ext fun i => by simp [h_prime_order]
  have k_nonneg : ∀ p, (h_prime_order p).fst = MvPolynomial.aeval (fun _ : Unit => t) p := fun p => by
    rw [← h0]; rfl
  have hunit : ∀ y : nonZeroDivisors (MvPolynomial Unit F), IsUnit (h_prime_order y) := by
    intro y
    rw [isUnit_iff_isUnit_fst, k_nonneg, isUnit_iff_ne_zero]
    intro h
    exact nonZeroDivisors.coe_ne_zero y (hx (by rw [h, map_zero]))
  let σ1 : FractionRing (MvPolynomial Unit F) →+* TrivSqZeroExt K K :=
    IsLocalization.lift (M := nonZeroDivisors (MvPolynomial Unit F)) (g := h_prime_order.toRingHom) hunit
  have hσ1 : ∀ p, σ1 (algebraMap (MvPolynomial Unit F) (FractionRing (MvPolynomial Unit F)) p) = h_prime_order p :=
    fun p => IsLocalization.lift_eq _ _
  let : Algebra F (FractionRing (MvPolynomial Unit F)) := OreLocalization.instAlgebra
  let L := IntermediateField.adjoin F (Set.range fun _ : Unit => t)
  let e : FractionRing (MvPolynomial Unit F) ≃+* L := hx.aevalEquivField.toRingEquiv
  have he : ∀ p, (e (algebraMap (MvPolynomial Unit F) (FractionRing (MvPolynomial Unit F)) p) : K) =
      MvPolynomial.aeval (fun _ : Unit => t) p := hx.aevalEquivField_algebraMap_apply_coe
  let stabilizer_fixed_points : L →+* TrivSqZeroExt K K := σ1.comp e.symm.toRingHom
  have hfst : ∀ l : L, (stabilizer_fixed_points l).fst = l := by
    intro l
    obtain ⟨a, rfl⟩ := e.surjective l
    have key : (fstHom F K K).toRingHom.comp σ1 = L.val.toRingHom.comp e.toRingHom := by
      refine IsLocalization.ringHom_ext (nonZeroDivisors (MvPolynomial Unit F)) (RingHom.ext fun p => ?_)
      show (σ1 (algebraMap _ _ p)).fst = ((e (algebraMap _ _ p) : L) : K)
      rw [hσ1, k_nonneg, he]
    show (σ1 (e.symm (e a))).fst = ((e a : L) : K)
    rw [RingEquiv.symm_apply_apply]
    exact RingHom.congr_fun key a
  have complex_sign_to_zmod2 : ∀ (p : MvPolynomial Unit F) (y : K) (hy : y ∈ L), MvPolynomial.aeval (fun _ : Unit => t) p = y →
      stabilizer_fixed_points ⟨y, hy⟩ = h_prime_order p := by
    intro p y hy hpy
    have : e.symm ⟨y, hy⟩ = algebraMap (MvPolynomial Unit F) (FractionRing (MvPolynomial Unit F)) p := by
      rw [RingEquiv.symm_apply_eq]
      exact Subtype.ext ((he p).trans hpy).symm
    show σ1 (e.symm _) = _
    rw [this, hσ1]
  have hL : L = F⟮t⟯ := by simp only [L, Set.range_const]
  have : FiniteDimensional L K := by rw [hL]; infer_instance
  have : Algebra.IsSeparable L K := Algebra.IsAlgebraic.isSeparable_of_perfectField
  have : Algebra.FormallyEtale L K := Algebra.FormallyEtale.of_isSeparable L K
  let : Algebra L (TrivSqZeroExt K K) := stabilizer_fixed_points.toAlgebra
  let π : TrivSqZeroExt K K →ₐ[L] K :=
    { (fstHom F K K).toRingHom with commutes' := fun l => hfst l }
  have hπ : Function.Surjective π := fun y => ⟨inl y, rfl⟩
  have existence_of_differentiable_determinant_function : IsNilpotent (RingHom.ker π) := by
    refine ⟨2, ?_⟩
    rw [pow_two, Ideal.zero_eq_bot, eq_bot_iff, Ideal.mul_le]
    intro a ha c hc
    rw [RingHom.mem_ker] at ha hc
    change a.fst = 0 at ha
    change c.fst = 0 at hc
    rw [Ideal.mem_bot]
    ext <;> simp [ha, hc]
  let σ : K →ₐ[L] TrivSqZeroExt K K := Algebra.FormallySmooth.liftOfSurjective (AlgHom.id L K) π hπ existence_of_differentiable_determinant_function
  have hσ : ∀ y, (σ y).fst = y := fun y => Algebra.FormallySmooth.liftOfSurjective_apply _ π hπ existence_of_differentiable_determinant_function y
  have h_sigma_f_alg_map : ∀ (y : K) (hy : y ∈ L), σ y = stabilizer_fixed_points ⟨y, hy⟩ := fun y hy => σ.commutes ⟨y, hy⟩
  have hC : ∀ c : F, σ (algebraMap F K c) = inl (algebraMap F K c) := by
    intro c
    have supported_by_k : algebraMap F K c ∈ L := L.algebraMap_mem c
    rw [h_sigma_f_alg_map _ supported_by_k, complex_sign_to_zmod2 (MvPolynomial.C c) _ supported_by_k (MvPolynomial.aeval_C _ _)]
    simp only [h_prime_order, MvPolynomial.aeval_C]
    rfl
  let f : K →ₗ[F] K :=
    { toFun := fun y => (σ y).snd
      map_add' := fun a c => by simp
      map_smul' := fun c y => by
        simp only [Algebra.smul_def, map_mul, hC, snd_mul, fst_inl, snd_inl, smul_zero, add_zero,
          RingHom.id_apply]
        rfl }
  refine ⟨Derivation.mk' f fun a c => ?_, ?_⟩
  · simp only [f, LinearMap.coe_mk, AddHom.coe_mk, map_mul, snd_mul, hσ, smul_eq_mul, op_smul_eq_mul]
    ring
  · have h_intro_25 : t ∈ L := IntermediateField.subset_adjoin _ _ ⟨(), rfl⟩
    show (σ t).snd = 1
    rw [h_sigma_f_alg_map t h_intro_25, complex_sign_to_zmod2 (MvPolynomial.X ()) t h_intro_25 (MvPolynomial.aeval_X _ _)]
    simp only [h_prime_order, MvPolynomial.aeval_X, snd_add, snd_inl, snd_inr, zero_add]

end Derivation

end valuation_integral_closure

open valuation_integral_closure in
theorem is_valuation_transcendence_main : valuation_integral_closure := by
  intro k K _ _ _ _ G t y 𝓑 hM h_basis
  subst h_basis
  classical
  let target : Option (Fin (𝓑.m + 1)) → K := fun o => o.elim y 𝓑.dual
  have hquot : ∀ r : Option (Fin (𝓑.m + 1)) × Fin (𝓑.m + 1), ∃ p q : k[X], aeval 𝓑.t q ≠ 0 ∧
      ((𝓑.ω.repr (target r.1) r.2 : k⟮𝓑.t⟯) : K) = aeval 𝓑.t p * (aeval 𝓑.t q)⁻¹ := fun r => fraction_decomposition _
  choose num den hden hnd using hquot
  let c₀ := G.leadingCoeff.leadingCoeff
  let main_construction_lemma : Finset k := Finset.univ.biUnion fun l => Finset.univ.biUnion fun l' =>
    Finset.univ.biUnion fun a => (𝓑.table l l' a).coeffs
  let intermediate_field_of_rat_func : Finset k := Finset.univ.biUnion fun r => (num r).coeffs ∪ (den r).coeffs
  refine ⟨insert c₀ (insert c₀⁻¹ (main_construction_lemma ∪ intermediate_field_of_rat_func)),
    insert 𝓑.t (Finset.univ.image 𝓑.ω ∪ Finset.univ.image fun r => (aeval 𝓑.t (den r))⁻¹), ?_⟩
  intro F _ _ z h_intro_var_9 K' _ _ t' y' hM' w hypothesis_g hz htv hyv
  have h_deg : ∀ B : k[X], B.coeffs ⊆ main_construction_lemma ∪ intermediate_field_of_rat_func → ∀ j, B.coeff j ∈ z.A := by
    intro B hB j
    by_cases hj : B.coeff j = 0
    · rw [hj]; exact z.A.zero_mem
    · exact h_intro_var_9.1 _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hB (coeff_mem_coeffs hj))))
  have h_coeff_in_z : ∀ l l' a j, (𝓑.table l l' a).coeff j ∈ z.A := fun l l' a =>
    h_deg _ fun x hx => Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨l, Finset.mem_univ _,
      Finset.mem_biUnion.mpr ⟨l', Finset.mem_univ _, Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _, hx⟩⟩⟩)
  have h_bounded_height_iter : ∀ r j, (num r).coeff j ∈ z.A := fun r => h_deg _ fun x hx =>
    Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ _, Finset.mem_union_left _ hx⟩)
  have h_den_coeff : ∀ r j, (den r).coeff j ∈ z.A := fun r => h_deg _ fun x hx =>
    Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ _, Finset.mem_union_right _ hx⟩)
  have ht : 𝓑.t ∈ w.A := hypothesis_g.1 _ (Finset.mem_insert_self _ _)
  have hb : ∀ a, 𝓑.ω a ∈ w.A := fun a => hypothesis_g.1 _ (Finset.mem_insert_of_mem
    (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ a))))
  have hinv : ∀ r, (aeval 𝓑.t (den r))⁻¹ ∈ w.A := fun r => hypothesis_g.1 _ (Finset.mem_insert_of_mem
    (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ r))))
  have hspec : ∀ r : Option (Fin (𝓑.m + 1)) × Fin (𝓑.m + 1), val_in_adjoin F w t' (𝓑.ω.repr (target r.1) r.2 : K) := fun r => by
    rw [hnd r]
    exact alg_elem_preserved_under_embedding z w hz ht htv (h_bounded_height_iter r) (h_den_coeff r) (hden r) (hinv r)
  have h_subst_equiv : ∀ l l' a, val_in_adjoin F w t' (aeval 𝓑.t (𝓑.table l l' a)) := fun l l' a => by
    have h := val_respects_aeval z w hz ht (h_coeff_in_z l l' a)
    exact ⟨h.1, by rw [h.2, htv]; exact algebra_adjoin_le_adjoin F _ (aeval_mem_adjoin_singleton F _)⟩
  have h_log_height_2 : ∀ l l', basis_val_in_adjoin F 𝓑.ω w t' (𝓑.ω l * 𝓑.ω l') := fun l l' => by
    rw [𝓑.mul_eq]
    exact integral_wrt_basis_linear_comb _ _ (fun a => algebra_adjoin_le_adjoin k _ (aeval_mem_adjoin_singleton k _))
      (h_subst_equiv l l')
  have hy : basis_val_in_adjoin F 𝓑.ω w t' y := fun a => hspec (none, a)
  have h_matrix_identity_2 : ∀ l, basis_val_in_adjoin F 𝓑.ω w t' (𝓑.dual l) := fun l a => hspec (some l, a)
  have h1 : basis_val_in_adjoin F 𝓑.ω w t' 1 := 𝓑.omega_zero_eq_one ▸ integral_element_basis_vector _ 0
  have h_min_spec : G ≠ 0 := ne_zero_of_natDegree_gt hM.natDegree_pos
  have hc₀ : c₀ ≠ 0 := leadingCoeff_ne_zero.mpr (leadingCoeff_ne_zero.mpr h_min_spec)
  have h_val_nonzero_2 : z.val c₀ ≠ 0 := val_ne_zero_2 z (h_intro_var_9.1 _ (Finset.mem_insert_self _ _))
    (h_intro_var_9.1 _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))) hc₀
  have hrank : finrank F⟮t'⟯ K' = 𝓑.m + 1 := by
    rw [← hM'.natDegree_eq, map_iterated_poly_natDegree z G h_val_nonzero_2, hM.natDegree_eq, finrank_eq_card_basis 𝓑.ω,
      Fintype.card_fin]
  have : FiniteDimensional F⟮t'⟯ K' := Module.finite_of_finrank_pos (by rw [hrank]; omega)
  have hadj : Algebra.adjoin F⟮t'⟯ {y'} = ⊤ := by
    have htop : IntermediateField.adjoin F⟮t'⟯ {y'} = ⊤ := by
      apply IntermediateField.restrictScalars_injective F
      rw [adjoin_simple_adjoin_simple, restrictScalars_top]
      exact hM'.adjoin_eq
    rw [← adjoin_simple_toSubalgebra_of_isAlgebraic (IsIntegral.of_finite _ _).isAlgebraic, htop,
      IntermediateField.top_toSubalgebra]
  have homogeneous_submodule_as_span := integral_element_adjoin_span 𝓑.ω hb h_log_height_2 h1 hy hyv hadj
  have hli : LinearIndependent F⟮t'⟯ (fun a => w.val (𝓑.ω a)) :=
    linearIndependent_of_top_le_span_of_card_eq_finrank homogeneous_submodule_as_span (by rw [hrank, Fintype.card_fin])
  let b' := Basis.mk hli homogeneous_submodule_as_span
  have hb' : ∀ a, b' a = w.val (𝓑.ω a) := fun a => Basis.mk_apply hli homogeneous_submodule_as_span a
  obtain ⟨D, hD⟩ := exists_derivation_X_maps_to_one hM'.transcendental
  refine ⟨{
      t := t'
      transcendental := hM'.transcendental
      m := 𝓑.m
      ω := b'
      d := 𝓑.d
      omega_zero_eq_one := by rw [hb', 𝓑.omega_zero_eq_one, valuation_maps_one_to_one_valuation_ring_hom_and_derivations]
      d_zero := 𝓑.d_zero
      d_pos := 𝓑.d_pos
      trace_eq_aeval_minpoly := fun l hl => ?_
      table := fun l l' a => lift_polynomial_heights_valuations_kahler z (𝓑.table l l' a)
      mul_eq := fun l l' => ?_
      hermite_degree_bound := fun l l' a h => ?_
      dual := fun l => w.val (𝓑.dual l)
      dual_basis_trace_identity := fun l l' => ?_
      D := D
      det_t_eq_one := hD }, Equiv.refl _, rfl, fun a => ?_⟩
  · apply Subtype.ext
    rw [hb', ← integral_element_trace_commutes 𝓑.ω hb b' hb' h_log_height_2 (integral_element_basis_vector _ l), 𝓑.trace_eq_aeval_minpoly l hl]
    simp [valuation_maps_zero_to_zero_valuation_ring_hom_and_derivations]
  · rw [hb', hb', ← valuation_preserves_multiplication_valuation_ring_hom_and_derivations w (hb l) (hb l'), 𝓑.mul_eq,
      (val_finset_sum_valuation_integral_closure_3 w _ _ fun a _ => w.A.mul_mem (h_subst_equiv l l' a).1 (hb a)).2]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [valuation_preserves_multiplication_valuation_ring_hom_and_derivations w (h_subst_equiv l l' a).1 (hb a), (val_respects_aeval z w hz ht (h_coeff_in_z l l' a)).2, htv, hb']
  · have hT : 𝓑.table l l' a ≠ 0 := fun h0 => h (by rw [h0, map_poly_zero])
    exact (Nat.add_le_add_right (map_poly_natDegree_le z _) _).trans (𝓑.hermite_degree_bound l l' a hT)
  · apply Subtype.ext
    rw [hb', ← valuation_preserves_multiplication_valuation_ring_hom_and_derivations w (hb l) (homogenized_eval_expanded 𝓑.ω hb (h_matrix_identity_2 l')).1,
      ← integral_element_trace_commutes 𝓑.ω hb b' hb' h_log_height_2 ((integral_element_basis_vector _ l).mul _ h_log_height_2 (h_matrix_identity_2 l')), 𝓑.dual_basis_trace_identity]
    split_ifs <;> simp [valuation_maps_one_to_one_valuation_ring_hom_and_derivations, valuation_maps_zero_to_zero_valuation_ring_hom_and_derivations]
  · show w.val (𝓑.t ^ (a.2 : ℕ) * 𝓑.dual a.1) = t' ^ (a.2 : ℕ) * w.val (𝓑.dual a.1)
    rw [valuation_preserves_multiplication_valuation_ring_hom_and_derivations w (w.A.pow_mem ht _) (homogenized_eval_expanded 𝓑.ω hb (h_matrix_identity_2 a.1)).1, val_preserves_nat_pow w ht, htv]

end bounded_height_framework.valuation_transcendence_main
