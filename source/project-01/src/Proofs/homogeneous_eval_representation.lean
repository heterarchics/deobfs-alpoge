import Proofs.scheme_ideal_approximation

noncomputable section

open MvPolynomial bounded_height_framework_2.V.extended_scheme_height_properties

namespace bounded_height_framework_2.main_multivariable_approximation

namespace divisor_rank_bound

theorem aeval_homogeneous_scaling_aeval_homogeneous_representation {k R σ : Type} [CommSemiring k] [CommSemiring R] [Algebra k R]
    {p : MvPolynomial σ k} {m : ℕ} (hp : p.IsHomogeneous m) (r : R) (x : σ → R) :
    aeval (fun i => r * x i) p = r ^ m * aeval x p := by
  induction hp using IsWeightedHomogeneous.induction_on with
  | zero => simp
  | add p q _ _ hp hq => simp [hp, hq, mul_add]
  | monomial d c hd =>
    have hm : ∑ i ∈ d.support, d i = m := by
      rw [← Finsupp.degree_apply, Finsupp.degree_eq_weight_one]
      exact hd
    rw [aeval_monomial, aeval_monomial]
    simp_rw [mul_pow]
    rw [Finsupp.prod_mul]
    simp only [Finsupp.prod, Finset.prod_pow_eq_pow_sum, hm]
    ring

theorem aeval_composition_aeval_homogeneous_representation {k R σ τ : Type} [CommSemiring k] [CommSemiring R] [Algebra k R]
    (y : τ → R) (A : σ → MvPolynomial τ k) (p : MvPolynomial σ k) :
    aeval y (aeval A p) = aeval (fun i => aeval y (A i)) p :=
  aeval_bind₁ y A p

theorem aeval_vanishes_on_homogeneous_components {k R σ : Type} [CommSemiring k] [CommSemiring R] [Algebra k R]
    (y : σ → R) (p : MvPolynomial σ k) (h : ∀ m, aeval y (homogeneousComponent m p) = 0) :
    aeval y p = 0 := by
  rw [← sum_homogeneousComponent p, map_sum]
  exact Finset.sum_eq_zero fun m _ => h m

variable {k L : Type} [Field k] [Field L] [Algebra k L]

def same_degree_representable {N : ℕ} (x : Fin N → L) (z : L) : Prop :=
  ∃ (d : ℕ) (P Q : MvPolynomial (Fin N) k), P.IsHomogeneous d ∧ Q.IsHomogeneous d ∧ aeval x Q ≠ 0 ∧
    aeval x P = z * aeval x Q

theorem adjoin_element_same_degree_representable {N : ℕ} (x : Fin N → L) (j : Fin N) (hx : x j = 1) {z : L}
    (hz : z ∈ IntermediateField.adjoin k (Set.range x)) : same_degree_representable (k := k) x z := by
  induction hz using IntermediateField.adjoin_induction with
  | mem z hz =>
    obtain ⟨i, rfl⟩ := hz
    exact ⟨1, X i, X j, isHomogeneous_X _ _, isHomogeneous_X _ _, by simp [hx], by simp [hx]⟩
  | algebraMap c =>
    exact ⟨0, C c, 1, isHomogeneous_C _ _, isHomogeneous_one _ _, by simp, by simp⟩
  | add z w _ _ hz hw =>
    obtain ⟨d, P, Q, hP, hQ, h_log_height_nonneg_2, hPQ⟩ := hz
    obtain ⟨d', P', Q', hP', hQ', h_degree_bound_8, hPQ'⟩ := hw
    refine ⟨d + d', P * Q' + Q * P', Q * Q', (hP.mul hQ').add (hQ.mul hP'), hQ.mul hQ', ?_, ?_⟩
    · simp [h_log_height_nonneg_2, h_degree_bound_8]
    · simp only [map_add, map_mul, hPQ, hPQ']
      ring
  | inv z _ hz =>
    obtain ⟨d, P, Q, hP, hQ, h_log_height_nonneg_2, hPQ⟩ := hz
    by_cases h : z = 0
    · exact ⟨0, 0, 1, isHomogeneous_zero _ _ _, isHomogeneous_one _ _, by simp, by simp [h]⟩
    · refine ⟨d, Q, P, hQ, hP, ?_, ?_⟩
      · rw [hPQ]
        exact mul_ne_zero h h_log_height_nonneg_2
      · rw [hPQ]
        field_simp
  | mul z w _ _ hz hw =>
    obtain ⟨d, P, Q, hP, hQ, h_log_height_nonneg_2, hPQ⟩ := hz
    obtain ⟨d', P', Q', hP', hQ', h_degree_bound_8, hPQ'⟩ := hw
    refine ⟨d + d', P * P', Q * Q', hP.mul hP', hQ.mul hQ', ?_, ?_⟩
    · simp [h_log_height_nonneg_2, h_degree_bound_8]
    · simp only [map_mul, hPQ, hPQ']
      ring

theorem clear_rational_denominators {N : ℕ} (x : Fin N → L) (j : Fin N) (hx : x j = 1) {ι : Type}
    [Finite ι] (z : ι → L) (hz : ∀ i, z i ∈ IntermediateField.adjoin k (Set.range x)) :
    ∃ (d : ℕ) (P : ι → MvPolynomial (Fin N) k) (Q : MvPolynomial (Fin N) k),
      (∀ i, (P i).IsHomogeneous d) ∧ Q.IsHomogeneous d ∧ aeval x Q ≠ 0 ∧
        ∀ i, aeval x (P i) = z i * aeval x Q := by
  classical
  have := Fintype.ofFinite ι
  suffices h : ∀ s : Finset ι,
      ∃ (d : ℕ) (P : ι → MvPolynomial (Fin N) k) (Q : MvPolynomial (Fin N) k),
      (∀ i ∈ s, (P i).IsHomogeneous d) ∧ Q.IsHomogeneous d ∧ aeval x Q ≠ 0 ∧
        ∀ i ∈ s, aeval x (P i) = z i * aeval x Q by
    obtain ⟨d, P, Q, hP, hQ, h_log_height_nonneg_2, hPQ⟩ := h Finset.univ
    exact ⟨d, P, Q, fun i => hP i (Finset.mem_univ i), hQ, h_log_height_nonneg_2, fun i => hPQ i (Finset.mem_univ i)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨0, fun _ => 0, 1, by simp, isHomogeneous_one _ _, by simp, by simp⟩
  | insert a s ha ih =>
    obtain ⟨d, P, Q, hP, hQ, h_log_height_nonneg_2, hPQ⟩ := ih
    obtain ⟨d', P', Q', hP', hQ', h_degree_bound_8, hPQ'⟩ := adjoin_element_same_degree_representable (k := k) x j hx (hz a)
    refine ⟨d + d', fun i => if i = a then Q * P' else P i * Q', Q * Q', ?_, hQ.mul hQ', ?_, ?_⟩
    · intro i hi
      by_cases h : i = a
      · simpa [h] using hQ.mul hP'
      · simpa [h] using (hP i ((Finset.mem_insert.1 hi).resolve_left h)).mul hQ'
    · simp [h_log_height_nonneg_2, h_degree_bound_8]
    · intro i hi
      by_cases h : i = a
      · subst h
        simp only [↓reduceIte, map_mul, hPQ']
        ring
      · simp only [h, ↓reduceIte, map_mul, hPQ i ((Finset.mem_insert.1 hi).resolve_left h)]
        ring


section smooth_proper_scheme_over_field

variable {k : Type} [Field k] (V : projective_scheme_data k)

theorem aeval_via_quotient (p : MvPolynomial (Fin (V.M + 1)) k) :
    aeval V.coeff_in_W_of_sum_mem p = algebraMap _ V.homogeneous_fraction_ring (Ideal.Quotient.mk V.ideal p) := by
  let f : MvPolynomial (Fin (V.M + 1)) k →ₐ[k] V.homogeneous_fraction_ring :=
    (IsScalarTower.toAlgHom k (MvPolynomial (Fin (V.M + 1)) k ⧸ V.ideal) V.homogeneous_fraction_ring).comp
      (Ideal.Quotient.mkₐ k V.ideal)
  have hf : aeval V.coeff_in_W_of_sum_mem = f := MvPolynomial.algHom_ext fun i => by
    simp [f, projective_scheme_data.coeff_in_W_of_sum_mem]
  rw [hf]
  rfl

theorem aeval_eq_zero_iff_mem_ideal (p : MvPolynomial (Fin (V.M + 1)) k) :
    aeval V.coeff_in_W_of_sum_mem p = 0 ↔ p ∈ V.ideal := by
  rw [aeval_via_quotient, IsFractionRing.to_map_eq_zero_iff, Ideal.Quotient.eq_zero_iff_mem]

theorem ideal_elem_constant_coeff_zero {p : MvPolynomial (Fin (V.M + 1)) k} (hp : p ∈ V.ideal) :
    constantCoeff p = 0 := by
  by_contra h
  have h0 := V.homogeneous p hp 0
  rw [homogeneousComponent_zero] at h0
  have : IsUnit (C (p.coeff 0) : MvPolynomial (Fin (V.M + 1)) k) :=
    (isUnit_iff_ne_zero.2 h).map C
  exact (Ideal.IsPrime.ne_top inferInstance) (V.ideal.eq_top_of_isUnit_mem h0 this)

theorem variety_eq_intersection_zero_set [Algebra k ℂ] :
    insert 0 {y : complex_vector_main_multivariable_approximation (V.M + 1) | V.frame_structure_ideal_saturation_main_theorems y} = ⋂ p ∈ V.ideal, {y | aeval y p = 0} := by
  ext y
  simp only [Set.mem_insert_iff, Set.mem_ofPred_eq, Set.mem_iInter, projective_scheme_data.frame_structure_ideal_saturation_main_theorems]
  constructor
  · rintro (rfl | ⟨_, h⟩)
    · intro p hp
      rw [aeval_zero, ideal_elem_constant_coeff_zero V hp, map_zero]
    · exact h
  · intro h
    by_cases hy : y = 0
    · exact Or.inl hy
    · exact Or.inr ⟨hy, h⟩

theorem variety_is_irreducible [Algebra k ℂ] : star_closed_conic_set_def {y : complex_vector_main_multivariable_approximation (V.M + 1) | V.frame_structure_ideal_saturation_main_theorems y} := by
  refine ⟨fun h => h.1 rfl, ?_, ?_⟩
  · rw [variety_eq_intersection_zero_set]
    refine isClosed_biInter fun p _ => isClosed_eq ?_ continuous_const
    have : (fun y : complex_vector_main_multivariable_approximation (V.M + 1) => aeval y p) = fun y => eval y (map (algebraMap k ℂ) p) :=
      funext fun y => by rw [eval_map, aeval_def]
    rw [this]
    exact MvPolynomial.continuous_eval _
  · intro y hy c hc
    refine ⟨smul_ne_zero hc hy.1, fun p hp => aeval_vanishes_on_homogeneous_components _ _ fun m => ?_⟩
    have h_smul_eq_2 : c • y = fun i => c * y i := rfl
    rw [h_smul_eq_2, aeval_homogeneous_scaling_aeval_homogeneous_representation (homogeneousComponent_isHomogeneous m p),
      hy.2 _ (V.homogeneous p hp m), mul_zero]

end smooth_proper_scheme_over_field


theorem main_transfer_lemma_aeval_homogeneous_representation {k K : Type} [Field k] [Algebra k ℂ] [Field K] [Algebra k K]
    (V : projective_scheme_data k) {N : ℕ} (x : Fin (N + 1) → K) (hx0 : x 0 = 1) (S : Set (complex_vector_main_multivariable_approximation (N + 1)))
    (hS : cone_membership_condition_main_multivariable_approximation (k := k) x S) (G : MvPolynomial (Fin (V.M + 1)) k) (g : ℕ)
    (hG : G.IsHomogeneous g)
    (t : Fin (V.M + 1) → K) (dA d_a_param : ℕ) (A : Fin (V.M + 1) → MvPolynomial (Fin (N + 1)) k)
    (product_manifold_block_decomposition : MvPolynomial (Fin (N + 1)) k) (hA : ∀ i, (A i).IsHomogeneous dA) (aeval_ne_zero_4 : aeval x product_manifold_block_decomposition ≠ 0)
    (h_aeval_eq_13 : ∀ i, aeval x (A i) = t i * aeval x product_manifold_block_decomposition) (b : Fin (N + 1) → MvPolynomial (Fin (V.M + 1)) k)
    (b_is_homogeneous : ∀ l, (b l).IsHomogeneous (1 + d_a_param)) (hbt : ∀ l, aeval t (b l) = x l * aeval t (b 0))
    (corollary_Q : aeval t (b 0) ≠ 0) (h_ideal_vanishes : ∀ p ∈ V.ideal, ∀ m, p.IsHomogeneous m → aeval t p = 0)
    (h_aeval_ne_zero : aeval t G ≠ 0) :
    ∃ (e e' : ℕ) (a : Fin (V.M + 1) → MvPolynomial (Fin (N + 1)) k)
      (b : Fin (N + 1) → MvPolynomial (Fin (V.M + 1)) k) (h : MvPolynomial (Fin (N + 1)) k),
      0 < e ∧ (∀ i, (b i).IsHomogeneous e) ∧ (∀ i, (a i).IsHomogeneous e') ∧
        aeval x (h * aeval a G) ≠ 0 ∧ ∀ y ∈ S,
          (fun i => aeval y (a i)) ∈ insert 0 {y : complex_vector_main_multivariable_approximation (V.M + 1) | V.frame_structure_ideal_saturation_main_theorems y} ∧
            ∀ l, aeval (fun i => aeval y (a i)) (b l) = aeval y h * y l := by
  obtain ⟨a, ha⟩ : ∃ a : Fin (V.M + 1) → MvPolynomial (Fin (N + 1)) k, ∀ i, a i = X 0 * A i :=
    ⟨_, fun _ => rfl⟩
  have homogeneous_degree : ∀ i, (a i).IsHomogeneous (1 + dA) := fun i => by
    rw [ha]
    exact (isHomogeneous_X _ _).mul (hA i)
  have homogeneous_poly_bound : ∀ (p : MvPolynomial (Fin (V.M + 1)) k) (m : ℕ), p.IsHomogeneous m →
      aeval x (aeval A p) = aeval x product_manifold_block_decomposition ^ m * aeval t p := fun p m hp => by
    rw [aeval_composition_aeval_homogeneous_representation]
    have : (fun i => aeval x (A i)) = fun i => aeval x product_manifold_block_decomposition * t i :=
      funext fun i => by rw [h_aeval_eq_13]; exact mul_comm _ _
    rw [this, aeval_homogeneous_scaling_aeval_homogeneous_representation hp]
  have homogeneous_degree_bound : ∀ (p : MvPolynomial (Fin (V.M + 1)) k) (m : ℕ), p.IsHomogeneous m →
      aeval x (aeval a p) = aeval x product_manifold_block_decomposition ^ m * aeval t p := fun p m hp => by
    rw [aeval_composition_aeval_homogeneous_representation]
    have : (fun i => aeval x (a i)) = fun i => aeval x product_manifold_block_decomposition * t i := funext fun i => by
      rw [ha, map_mul, aeval_X, hx0, one_mul, h_aeval_eq_13]
      exact mul_comm _ _
    rw [this, aeval_homogeneous_scaling_aeval_homogeneous_representation hp]
  have h_homogeneous_in_set : ∀ y ∈ S, ∀ (H : MvPolynomial (Fin (N + 1)) k) (m : ℕ), H.IsHomogeneous m →
      aeval x H = 0 → aeval y H = 0 := fun y hy H m hH h0 => ((hS y).1 hy).2 H m hH h0
  refine ⟨1 + d_a_param, 1 + dA, a, b, X 0 ^ d_a_param * aeval A (b 0), by omega, b_is_homogeneous, homogeneous_degree, ?_, ?_⟩
  · rw [map_mul, map_mul, map_pow, aeval_X, hx0, one_pow, one_mul, homogeneous_poly_bound _ _ (b_is_homogeneous 0),
      homogeneous_degree_bound G g hG]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ aeval_ne_zero_4) corollary_Q) (mul_ne_zero (pow_ne_zero _ aeval_ne_zero_4) h_aeval_ne_zero)
  · intro y hy
    have ratio_le_sum_cross : (fun i => aeval y (a i)) = fun i => y 0 * aeval y (A i) := funext fun i => by
      rw [ha, map_mul, aeval_X]
    refine ⟨?_, fun l => ?_⟩
    · by_cases cons_le_sum_pairs : (fun i => aeval y (a i)) = 0
      · exact Or.inl cons_le_sum_pairs
      · refine Or.inr ⟨cons_le_sum_pairs, fun p hp => aeval_vanishes_on_homogeneous_components _ _ fun m => ?_⟩
        have hq := homogeneousComponent_isHomogeneous m p
        rw [← aeval_composition_aeval_homogeneous_representation y a]
        refine h_homogeneous_in_set y hy _ _ (hq.aeval a homogeneous_degree) ?_
        rw [homogeneous_degree_bound _ _ hq, h_ideal_vanishes _ (V.homogeneous p hp m) m hq, mul_zero]
    · have hH : (X 0 * aeval A (b l) - X l * aeval A (b 0) :
          MvPolynomial (Fin (N + 1)) k).IsHomogeneous (1 + dA * (1 + d_a_param)) :=
        ((isHomogeneous_X _ _).mul ((b_is_homogeneous l).aeval A hA)).sub
          ((isHomogeneous_X _ _).mul ((b_is_homogeneous 0).aeval A hA))
      have h0 := h_homogeneous_in_set y hy _ _ hH (by
        rw [map_sub, map_mul, map_mul, aeval_X, aeval_X, homogeneous_poly_bound _ _ (b_is_homogeneous l), homogeneous_poly_bound _ _ (b_is_homogeneous 0),
          hbt l, hx0]
        ring)
      rw [map_sub, map_mul, map_mul, aeval_X, aeval_X, sub_eq_zero] at h0
      rw [ratio_le_sum_cross, aeval_homogeneous_scaling_aeval_homogeneous_representation (b_is_homogeneous l), ← aeval_composition_aeval_homogeneous_representation y A, map_mul, map_pow, aeval_X]
      linear_combination y 0 ^ d_a_param * h0

theorem exists_good_evaluation_point {k : Type} [Field k] (V : projective_scheme_data k) :
    ∃ (i0 : Fin (V.M + 1)) (t : Fin (V.M + 1) → V.function_field_adjoin), t i0 = 1 ∧
      (∀ (p : MvPolynomial (Fin (V.M + 1)) k) (m : ℕ), p.IsHomogeneous m →
        (aeval t p = 0 ↔ p ∈ V.ideal)) ∧
      ∀ z : V.function_field_adjoin, (z : V.homogeneous_fraction_ring) ∈
        IntermediateField.adjoin k (Set.range fun i => (t i : V.homogeneous_fraction_ring)) := by
  obtain ⟨i0, kernel_preservation_bounded_height_polynomials_and_eigenform_exi⟩ := V.relevant
  have h_tensor_nonzero : ∀ j, X j ∉ V.ideal → V.coeff_in_W_of_sum_mem j ≠ 0 := fun j hj h0 =>
    hj ((aeval_eq_zero_iff_mem_ideal V (X j)).1 (by rw [aeval_X]; exact h0))
  have hc0 := h_tensor_nonzero i0 kernel_preservation_bounded_height_polynomials_and_eigenform_exi
  have ratio_in_adjoin_2 : ∀ i, V.coeff_in_W_of_sum_mem i / V.coeff_in_W_of_sum_mem i0 ∈ V.function_field_adjoin := fun i =>
    IntermediateField.subset_adjoin _ _ ⟨i, i0, kernel_preservation_bounded_height_polynomials_and_eigenform_exi, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t : Fin (V.M + 1) → V.function_field_adjoin,
      ∀ i, (t i : V.homogeneous_fraction_ring) = V.coeff_in_W_of_sum_mem i / V.coeff_in_W_of_sum_mem i0 :=
    ⟨fun i => ⟨_, ratio_in_adjoin_2 i⟩, fun _ => rfl⟩
  have htc : (fun i => (t i : V.homogeneous_fraction_ring)) = fun i => (V.coeff_in_W_of_sum_mem i0)⁻¹ * V.coeff_in_W_of_sum_mem i :=
    funext fun i => by rw [ht, div_eq_inv_mul]
  refine ⟨i0, t, Subtype.ext (by rw [ht, div_self hc0]; rfl), fun p m hp => ?_, fun z => ?_⟩
  · have hcoe : ((aeval t p : V.function_field_adjoin) : V.homogeneous_fraction_ring) =
        (V.coeff_in_W_of_sum_mem i0)⁻¹ ^ m * aeval V.coeff_in_W_of_sum_mem p := by
      exact (comp_aeval_apply t V.function_field_adjoin.val p).trans
        ((congrArg (aeval · p) htc).trans (aeval_homogeneous_scaling_aeval_homogeneous_representation hp _ _))
    rw [← aeval_eq_zero_iff_mem_ideal, ← ZeroMemClass.coe_eq_zero, hcoe, mul_eq_zero,
      or_iff_right (pow_ne_zero _ (inv_ne_zero hc0))]
  · refine (IntermediateField.adjoin_le_iff.2 ?_ : V.function_field_adjoin ≤ _) z.2
    rintro _ ⟨i, j, hj, rfl⟩
    have hcj := h_tensor_nonzero j hj
    have : V.coeff_in_W_of_sum_mem i / V.coeff_in_W_of_sum_mem j = (t i : V.homogeneous_fraction_ring) / t j := by
      rw [ht, ht]
      field_simp
    rw [this]
    exact div_mem (IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩)
      (IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩)

theorem exists_homogeneous_representation_under_algebra_map {k K F : Type} [Field k] [Field K] [Field F] [Algebra k K]
    [Algebra k F]
    (φ : K →ₐ[k] F) {M N : ℕ} (t : Fin (M + 1) → K) (i0 : Fin (M + 1)) (flat_subproperty_from_valuation_separation : t i0 = 1)
    (x : Fin (N + 1) → K) (hx0 : x 0 = 1)
    (hx : ∀ l, φ (x l) ∈ IntermediateField.adjoin k (Set.range fun i => φ (t i))) :
    ∃ (d_a_param : ℕ) (b : Fin (N + 1) → MvPolynomial (Fin (M + 1)) k),
      (∀ l, (b l).IsHomogeneous (1 + d_a_param)) ∧ (∀ l, aeval t (b l) = x l * aeval t (b 0)) ∧
        aeval t (b 0) ≠ 0 := by
  obtain ⟨d_a_param, B, matrix_auxiliary_linear_relation_existence, hB, _, h_common_denom, h_common_denom_2⟩ := clear_rational_denominators (k := k)
    (fun i => φ (t i)) i0 (by rw [flat_subproperty_from_valuation_separation, map_one]) (fun l => φ (x l)) hx
  have hφ : ∀ p : MvPolynomial (Fin (M + 1)) k, aeval (fun i => φ (t i)) p = φ (aeval t p) :=
    fun p => (comp_aeval_apply t φ p).symm
  have hinj : Function.Injective φ := φ.toRingHom.injective
  have hBt : ∀ l, aeval t (B l) = x l * aeval t matrix_auxiliary_linear_relation_existence := fun l => hinj (by
    rw [map_mul, ← hφ, ← hφ]
    exact h_common_denom_2 l)
  have h_aeval_ne_zero_3 : aeval t matrix_auxiliary_linear_relation_existence ≠ 0 := fun h0 => h_common_denom (by rw [hφ, h0, map_zero])
  refine ⟨d_a_param, fun l => X i0 * B l, fun l => (isHomogeneous_X _ _).mul (hB l), fun l => ?_, ?_⟩
  · simp only [map_mul, aeval_X, flat_subproperty_from_valuation_separation, one_mul, hBt, hx0]
  · simpa [flat_subproperty_from_valuation_separation, hBt, hx0] using h_aeval_ne_zero_3

theorem dual_basis_of_independent {k : Type} [Field k] [Algebra k ℂ] (V : projective_scheme_data k)
    (Y : cone_data_transcendence_cone_existence k V.function_field_adjoin)
    (S : Set (complex_vector_main_multivariable_approximation (Y.M + 1))) (G : MvPolynomial (Fin (V.M + 1)) k) (g : ℕ)
    (hS : cone_membership_condition_main_multivariable_approximation (k := k) Y.x S) (hG : G.IsHomogeneous g) (g_not_in_ideal : G ∉ V.ideal) :
    ∃ (e e' : ℕ) (a : Fin (V.M + 1) → MvPolynomial (Fin (Y.M + 1)) k)
      (b : Fin (Y.M + 1) → MvPolynomial (Fin (V.M + 1)) k) (h : MvPolynomial (Fin (Y.M + 1)) k),
      0 < e ∧ (∀ i, (b i).IsHomogeneous e) ∧ (∀ i, (a i).IsHomogeneous e') ∧
        aeval Y.x (h * aeval a G) ≠ 0 ∧ ∀ y ∈ S,
          (fun i => aeval y (a i)) ∈ insert 0 {y : complex_vector_main_multivariable_approximation (V.M + 1) | V.frame_structure_ideal_saturation_main_theorems y} ∧
            ∀ l, aeval (fun i => aeval y (a i)) (b l) = aeval y h * y l := by
  obtain ⟨i0, t, flat_subproperty_from_valuation_separation, height_of_finite_family_nonneg, hgen⟩ := exists_good_evaluation_point V
  obtain ⟨dA, A, product_manifold_block_decomposition, hA, _, aeval_ne_zero_4, h_aeval_eq_13⟩ := clear_rational_denominators (k := k) Y.x 0 Y.x_zero t
    (fun i => by rw [Y.adjoin_eq_top_2]; exact IntermediateField.mem_top)
  obtain ⟨d_a_param, b, b_is_homogeneous, hbt, corollary_Q⟩ := exists_homogeneous_representation_under_algebra_map V.function_field_adjoin.val t i0 flat_subproperty_from_valuation_separation Y.x Y.x_zero
    (fun l => hgen (Y.x l))
  exact main_transfer_lemma_aeval_homogeneous_representation V Y.x Y.x_zero S hS G g hG t dA d_a_param A product_manifold_block_decomposition hA aeval_ne_zero_4 h_aeval_eq_13 b b_is_homogeneous hbt corollary_Q
    (fun p hp m hm => (height_of_finite_family_nonneg p m hm).2 hp) (fun h0 => g_not_in_ideal ((height_of_finite_family_nonneg G g hG).1 h0))

end divisor_rank_bound

theorem elliptic_curve_membership : equigeneric_ideals := by
  intro k _ _ V Y S G g hS hG g_not_in_ideal
  exact ⟨divisor_rank_bound.variety_is_irreducible V, divisor_rank_bound.dual_basis_of_independent V Y S G g hS hG g_not_in_ideal⟩

end bounded_height_framework_2.main_multivariable_approximation

