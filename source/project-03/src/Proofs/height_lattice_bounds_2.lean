module
public import Proofs.torsion_height_sign_consistency
public import Proofs.height_normalization
public import Proofs.height_subadditivity
public import Proofs.height_power_multiplicativity

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
open NumberField Polynomial

private theorem root_norm_bound_height_and_lattice_definitions {k H : ℕ} (a : Fin k → ℤ) (ha : ∀ i, |a i| ≤ H) (z : ℂ)
    (hz : z ^ k = ∑ i : Fin k, (a i : ℂ) * z ^ (i : ℕ)) : ‖z‖ ≤ H + 1 := by
  by_contra hlt
  push Not at hlt
  set r := ‖z‖ with hr
  have hH : (0 : ℝ) ≤ H := Nat.cast_nonneg H
  have hr1 : 1 < r := by linarith
  have hsum : r ^ k ≤ H * ∑ i ∈ Finset.range k, r ^ i := by
    calc r ^ k = ‖z ^ k‖ := (norm_pow z k).symm
      _ = ‖∑ i : Fin k, (a i : ℂ) * z ^ (i : ℕ)‖ := by rw [hz]
      _ ≤ ∑ i : Fin k, ‖(a i : ℂ) * z ^ (i : ℕ)‖ := norm_sum_le _ _
      _ ≤ ∑ i : Fin k, (H : ℝ) * r ^ (i : ℕ) := by
          gcongr with i
          rw [norm_mul, norm_pow, ← hr, Complex.norm_intCast]
          gcongr
          exact_mod_cast ha i
      _ = H * ∑ i ∈ Finset.range k, r ^ i := by
          rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun i => r ^ i) k]
  have h_geom_sum := geom_sum_mul r k
  have hpos : 0 < r ^ k := pow_pos (by linarith) k
  have h1 : (r - 1) * r ^ k ≤ H * (r ^ k - 1) := by
    rw [← h_geom_sum]
    have := mul_le_mul_of_nonneg_left hsum (show 0 ≤ r - 1 by linarith)
    linarith
  nlinarith

private theorem integral_element_finite_place_bound_height_and_lattice_definitions {K : Type} [Field K] [NumberField K]
    (v : FinitePlace K) {x : K} (hx : IsIntegral ℤ x) : v x ≤ 1 := by
  obtain ⟨y, rfl⟩ : ∃ y : 𝓞 K, (y : K) = x := ⟨⟨x, hx⟩, rfl⟩
  rw [← FinitePlace.mk_maximalIdeal v, FinitePlace.mk_apply]
  exact FinitePlace.norm_le_one K _ y

private theorem vector_height_bound {K : Type} [Field K] [NumberField K] {n : ℕ} (x : Fin n → K)
    (hfin : ∀ (v : FinitePlace K) i, v (x i) ≤ 1) {B : ℝ} (hB : 1 ≤ B)
    (hinf : ∀ (w : InfinitePlace K) i, w (x i) ≤ B) : height_with_unity_prepended x ≤ Real.log B := by
  classical
  unfold height_with_unity_prepended degree_weight_finsupp
  set y : Fin (n + 1) → K := Fin.cons 1 x with hy
  have nonlattice_tuple_shift : ∀ v : FinitePlace K, finite_place_sup_norm v y = 1 := by
    intro v
    unfold finite_place_sup_norm
    apply le_antisymm
    · apply ciSup_le
      intro i
      refine Fin.cases ?_ (fun i => ?_) i
      · simp [y]
      · simpa [y] using hfin v i
    · have hb : BddAbove (Set.range fun i => v (y i)) := (Set.finite_range _).bddAbove
      exact le_ciSup_of_le hb 0 (by simp [y])
  have place_norm_bound : ∀ w : InfinitePlace K, 1 ≤ infinite_place_sup_norm_height_and_lattice_definitions w y ∧ infinite_place_sup_norm_height_and_lattice_definitions w y ≤ B := by
    intro w
    unfold infinite_place_sup_norm_height_and_lattice_definitions
    constructor
    · have hb : BddAbove (Set.range fun i => w (y i)) := (Set.finite_range _).bddAbove
      exact le_ciSup_of_le hb 0 (by simp [y])
    · apply ciSup_le
      intro i
      refine Fin.cases ?_ (fun i => ?_) i
      · simpa [y] using hB
      · simpa [y] using hinf w i
  have hfp : (∏ᶠ v : FinitePlace K, finite_place_sup_norm v y) = 1 := by
    simp only [nonlattice_tuple_shift, finprod_one]
  have hrel : height_product_height_and_lattice_definitions y ≤ B ^ Module.finrank ℚ K := by
    unfold height_product_height_and_lattice_definitions
    rw [hfp, mul_one, ← InfinitePlace.sum_mult_eq, ← Finset.prod_pow_eq_pow_sum]
    have hnn : ∀ w : InfinitePlace K, 0 ≤ infinite_place_sup_norm_height_and_lattice_definitions w y := fun w => by linarith [(place_norm_bound w).1]
    gcongr with w hw <;>
      first | exact (place_norm_bound w).2 | exact hnn w | (intro i _; exact pow_nonneg (hnn i) _)
  have h_height_pos : 0 < height_product_height_and_lattice_definitions y := by
    unfold height_product_height_and_lattice_definitions
    rw [hfp, mul_one]
    exact Finset.prod_pos (fun w _ => pow_pos (by linarith [(place_norm_bound w).1]) _)
  have hd : (0 : ℝ) < Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos
  rw [div_le_iff₀ hd]
  calc Real.log (height_product_height_and_lattice_definitions y) ≤ Real.log (B ^ Module.finrank ℚ K) := Real.log_le_log h_height_pos hrel
    _ = Module.finrank ℚ K * Real.log B := Real.log_pow _ _
    _ = Real.log B * Module.finrank ℚ K := mul_comm _ _

private theorem element_height_bound {K : Type} [Field K] [NumberField K] (x : K)
    (hfin : ∀ v : FinitePlace K, v x ≤ 1) {B : ℝ} (hB : 1 ≤ B)
    (hinf : ∀ w : InfinitePlace K, w x ≤ B) : log_height_single_element x ≤ Real.log B :=
  vector_height_bound ![x] (fun v i => by fin_cases i; simpa using hfin v) hB
    (fun w i => by fin_cases i; simpa using hinf w)

private theorem determinant_height_bound_height_and_lattice_definitions_3 {K : Type} [Field K] [NumberField K] {k : ℕ}
    (A : Matrix (Fin k) (Fin k) K) (hint : ∀ i j, IsIntegral ℤ (A i j)) {c : ℝ} (hc : 1 ≤ c)
    (hw : ∀ (w : InfinitePlace K) i j, w (A i j) ≤ c) :
    log_height_single_element A.det ≤ Real.log (k.factorial * c ^ k) := by
  classical
  apply element_height_bound
  · intro v
    apply integral_element_finite_place_bound_height_and_lattice_definitions
    let matrix_def_3 : Matrix (Fin k) (Fin k) (integralClosure ℤ K) := fun i j =>
      ⟨A i j, (mem_integralClosure_iff ℤ K).2 (hint i j)⟩
    have hA : A = (algebraMap (integralClosure ℤ K) K).mapMatrix matrix_def_3 := by
      ext i j
      rfl
    rw [hA, ← RingHom.map_det]
    exact (mem_integralClosure_iff ℤ K).1 (matrix_def_3.det).2
  · have h1 : (1 : ℝ) ≤ k.factorial := by exact_mod_cast Nat.factorial_pos k
    exact one_le_mul_of_one_le_of_one_le h1 (one_le_pow₀ hc)
  · intro w
    have h := Matrix.det_le (abv := w.1) (fun i j => hw w i j)
    rw [Fintype.card_fin, nsmul_eq_mul] at h
    exact h

private theorem log_factorial_power_bound (k : ℕ) {H : ℝ} (hH : 0 ≤ H) :
    Real.log (k.factorial * ((H + 1) ^ k) ^ k) ≤ k ^ 2 * (H + 1) := by
  have h1 : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  have h2 : (0 : ℝ) < ((H + 1) ^ k) ^ k := by positivity
  rw [Real.log_mul h1.ne' h2.ne', ← pow_mul, Real.log_pow]
  have hf : Real.log k.factorial ≤ k * k := by
    calc Real.log k.factorial ≤ Real.log ((k : ℝ) ^ k) :=
          Real.log_le_log h1 (by exact_mod_cast Nat.factorial_le_pow k)
      _ = k * Real.log k := Real.log_pow _ _
      _ ≤ k * k := mul_le_mul_of_nonneg_left (Real.log_le_self (Nat.cast_nonneg k))
          (Nat.cast_nonneg k)
  have hl : Real.log (H + 1) ≤ H := by
    linarith [Real.log_le_sub_one_of_pos (show 0 < H + 1 by linarith)]
  have hk : (0 : ℝ) ≤ k * k := by positivity
  have := mul_le_mul_of_nonneg_left hl hk
  push_cast
  nlinarith

private theorem minimal_poly_monic_degree {k : ℕ} (a : Fin k → ℤ) :
    (characteristic_polynomial_height_and_lattice_definitions a).Monic ∧ (characteristic_polynomial_height_and_lattice_definitions a).natDegree = k := by
  have hlt := degree_sum_fin_lt (fun i : Fin k => (a i : ℚ))
  refine ⟨monic_X_pow_sub hlt, ?_⟩
  unfold characteristic_polynomial_height_and_lattice_definitions
  apply natDegree_eq_of_degree_eq_some
  rw [degree_sub_eq_left_of_degree_lt (by rwa [degree_X_pow]), degree_X_pow]

theorem skolem_mahler_lempel_solution_main : skolem_mahler_lempel_solution := by
  intro k H a u hu
  classical
  obtain ⟨hrec, hsep, h0, ha, hu0⟩ := hu
  set f := characteristic_polynomial_height_and_lattice_definitions a with hf
  obtain ⟨hfm, h_eq_aeval⟩ := minimal_poly_monic_degree a
  have rational_in_zmultiples_implies_zero : f ≠ 0 := hfm.ne_zero
  have hsplit : (f.map (algebraMap ℚ ℂ)).Splits := IsAlgClosed.splits _
  let M : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ (f.rootSet ℂ)
  have h_finite_dim_field : IsSplittingField ℚ M f := IntermediateField.adjoin_rootSet_isSplittingField hsplit
  have : FiniteDimensional ℚ M := IsSplittingField.finiteDimensional M f
  have : NumberField M := NumberField.mk
  have hcard : Fintype.card (f.rootSet ℂ) = k := (card_rootSet_eq_natDegree hsep hsplit).trans h_eq_aeval
  have total_coeff_degree : Module.finrank ℚ M ≤ k.factorial := by
    have : Fact ((f.map (algebraMap ℚ ℂ)).Splits) := ⟨hsplit⟩
    rw [(IsSplittingField.algEquiv M f).toLinearEquiv.finrank_eq,
      ← Polynomial.Gal.card_of_separable hsep]
    calc Nat.card f.Gal ≤ Nat.card (Equiv.Perm (f.rootSet ℂ)) :=
          Nat.card_le_card_of_injective _ (Polynomial.Gal.galActionHom_injective f ℂ)
      _ = (Nat.card (f.rootSet ℂ)).factorial := Nat.card_perm
      _ = k.factorial := by rw [Nat.card_eq_fintype_card, hcard]
  let e : Fin k ≃ f.rootSet ℂ := (Fintype.equivFinOfCardEq hcard).symm
  have h_normalization_spec : ∀ j, (e j : ℂ) ∈ M := fun j => IntermediateField.subset_adjoin ℚ _ (e j).2
  let β : Fin k → M := fun j => ⟨e j, h_normalization_spec j⟩
  have h_root_poly_eq : ∀ z ∈ f.rootSet ℂ, z ^ k = ∑ i : Fin k, (a i : ℂ) * z ^ (i : ℕ) := by
    intro z hz
    have h := (mem_rootSet.1 hz).2
    simp only [hf, characteristic_polynomial_height_and_lattice_definitions, map_intCast, aeval_sub, map_pow, aeval_X, map_sum,
      map_mul] at h
    exact sub_eq_zero.1 h
  have bounded_integral_power_and_root : ∀ j, β j ^ k = ∑ i : Fin k, (a i : M) * β j ^ (i : ℕ) := by
    intro j
    apply Subtype.ext
    push_cast
    exact h_root_poly_eq _ (e j).2
  have hinj : Function.Injective β := by
    intro i j h
    exact e.injective (Subtype.ext (congrArg (fun x : M => (x : ℂ)) h))
  have kernel_nonzero : ∀ j, β j ≠ 0 := by
    intro j hj
    have hz : (e j : ℂ) = 0 := congrArg Subtype.val hj
    have h := (mem_rootSet.1 (e j).2).2
    rw [hz, aeval_def, eval₂_at_zero] at h
    exact h0 ((algebraMap ℚ ℂ).injective (by simpa using h))
  have complex_sign_to_zmod2 : ∀ x : M, ((aeval x f : M) : ℂ) = aeval (x : ℂ) f := fun x =>
    (Polynomial.aeval_algHom_apply (IntermediateField.val M) x f).symm
  have hrange : Set.range β = f.rootSet M := by
    ext x
    constructor
    · rintro ⟨j, rfl⟩
      rw [mem_rootSet]
      refine ⟨rational_in_zmultiples_implies_zero, ?_⟩
      apply Subtype.ext
      rw [complex_sign_to_zmod2, IntermediateField.coe_zero]
      exact (mem_rootSet.1 (e j).2).2
    · intro hx
      rw [mem_rootSet] at hx
      have hxC : (x : ℂ) ∈ f.rootSet ℂ := by
        rw [mem_rootSet]
        refine ⟨rational_in_zmultiples_implies_zero, ?_⟩
        have h := congrArg Subtype.val hx.2
        rwa [complex_sign_to_zmod2, IntermediateField.coe_zero] at h
      refine ⟨e.symm ⟨x, hxC⟩, ?_⟩
      apply Subtype.ext
      simp [β]
  have hadj : IntermediateField.adjoin ℚ (Set.range β) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have h := IsSplittingField.adjoin_rootSet M f
    have hx : x ∈ Algebra.adjoin ℚ (f.rootSet M) := by rw [h]; exact Algebra.mem_top
    rw [hrange]
    exact IntermediateField.algebra_adjoin_le_adjoin ℚ _ hx
  let c : ℂ →ₐ[ℚ] ℂ := (starRingEnd ℂ).toRatAlgHom
  have hconj : ∀ x ∈ M, starRingEnd ℂ x ∈ M := by
    intro x hx
    have is_unit_preserved_under_ring_map : M.map c ≤ M := by
      change (IntermediateField.adjoin ℚ (f.rootSet ℂ)).map c ≤ _
      rw [IntermediateField.adjoin_map]
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨z, hz, rfl⟩
      apply IntermediateField.subset_adjoin
      rw [mem_rootSet] at hz ⊢
      refine ⟨rational_in_zmultiples_implies_zero, ?_⟩
      rw [Polynomial.aeval_algHom_apply, hz.2, map_zero]
    exact is_unit_preserved_under_ring_map ⟨x, hx, rfl⟩
  let σ : M →+* ℂ := (IntermediateField.val M).toRingHom
  let τ : M →+* M := ((starRingEnd ℂ).comp σ).codRestrict M (fun x => hconj _ x.2)
  have hστ : ∀ x, σ (τ x) = starRingEnd ℂ (σ x) := fun x => rfl
  set B : ℝ := (H : ℝ) + 1 with b_def
  have h_alg_indep_apply : (0 : ℝ) ≤ H := Nat.cast_nonneg H
  have hB1 : 1 ≤ B := by linarith
  have log_b_nonneg : Real.log B ≤ H := by
    linarith [Real.log_le_sub_one_of_pos (show 0 < B by linarith)]
  have h_beta_w_in_lattice : ∀ (w : InfinitePlace M) j, w (β j) ≤ B := by
    intro w j
    rw [← InfinitePlace.norm_embedding_eq]
    apply root_norm_bound_height_and_lattice_definitions a ha
    have h := congrArg w.embedding (bounded_integral_power_and_root j)
    simpa [map_sum, map_pow, map_mul, map_intCast] using h
  have product_in_ideal_2 : ∀ j, IsIntegral ℤ (β j) := by
    intro j
    refine ⟨X ^ k - ∑ i : Fin k, C (a i) * X ^ (i : ℕ), monic_X_pow_sub (degree_sum_fin_lt _), ?_⟩
    rw [eval₂_sub, eval₂_X_pow, eval₂_finsetSum]
    simp only [eval₂_mul, eval₂_C, eval₂_X_pow, algebraMap_int_eq, Int.coe_castRingHom]
    rw [← bounded_integral_power_and_root j, sub_self]
  have quot_bound : ∀ j, log_height_single_element (β j) ≤ H := fun j =>
    (element_height_bound _ (fun v => integral_element_finite_place_bound_height_and_lattice_definitions v (product_in_ideal_2 j)) hB1
      (fun w => h_beta_w_in_lattice w j)).trans log_b_nonneg
  have group_convolution_form : height_with_unity_prepended β ≤ k * H := by
    rcases Nat.eq_zero_or_pos k with hk | hk
    · have h := vector_height_bound β (fun v j => absurd j.2 (by omega)) le_rfl
        (fun w j => absurd j.2 (by omega))
      rw [Real.log_one] at h
      have transition_matrix_existence : (k : ℝ) = 0 := by exact_mod_cast hk
      rw [transition_matrix_existence, zero_mul]
      exact h
    · have h := (vector_height_bound β (fun v j => integral_element_finite_place_bound_height_and_lattice_definitions v (product_in_ideal_2 j)) hB1
        (fun w j => h_beta_w_in_lattice w j)).trans log_b_nonneg
      have from_membership : (1 : ℝ) ≤ k := by exact_mod_cast hk
      nlinarith
  let V : Matrix (Fin k) (Fin k) M := Matrix.of fun m j => β j ^ (m : ℕ)
  have det_bound_divisibility : V.det ≠ 0 := by
    have hV : V = (Matrix.vandermonde β).transpose := by
      ext m j
      simp [V, Matrix.vandermonde]
    rw [hV, Matrix.det_transpose]
    exact Matrix.det_vandermonde_ne_zero_iff.2 hinj
  let b : Fin k → M := fun m => (u m : M)
  let γ : Fin k → M := fun j => (V.det)⁻¹ * V.cramer b j
  have v_gamma_zero : V.mulVec γ = b := by
    have hγ : γ = (V.det)⁻¹ • V.cramer b := by
      ext j
      simp [γ, smul_eq_mul]
    rw [hγ, Matrix.mulVec_smul, Matrix.mulVec_cramer, smul_smul, inv_mul_cancel₀ det_bound_divisibility, one_smul]
  have hbase : ∀ m < k, (u m : M) = ∑ j, γ j * β j ^ m := by
    intro m hm
    have h := congrFun v_gamma_zero ⟨m, hm⟩
    simp only [Matrix.mulVec, dotProduct, V, Matrix.of_apply, b] at h
    rw [← h]
    exact Finset.sum_congr rfl (fun j _ => mul_comm _ _)
  have cubic_diophantine_bound_for_helper_fn : ∀ m, (u m : M) = ∑ j, γ j * β j ^ m := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      by_cases hm : m < k
      · exact hbase m hm
      · obtain ⟨n, rfl⟩ : ∃ n, m = n + k := ⟨m - k, by omega⟩
        rw [hrec n]
        push_cast
        have reduce_polynomial_identity_to_S : ∀ i : Fin k, ((u (n + i) : ℤ) : M) = ∑ j, γ j * β j ^ (n + (i : ℕ)) :=
          fun i => ih _ (by omega)
        simp only [reduce_polynomial_identity_to_S, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [pow_add, bounded_integral_power_and_root j, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [pow_add]
        ring
  have hentry : ∀ (w : InfinitePlace M) (m j : Fin k), w (V m j) ≤ B ^ k := by
    intro w m j
    simp only [V, Matrix.of_apply, map_pow]
    calc w (β j) ^ (m : ℕ) ≤ B ^ (m : ℕ) := pow_le_pow_left₀ (by positivity) (h_beta_w_in_lattice w j) _
      _ ≤ B ^ k := pow_le_pow_right₀ hB1 m.2.le
  have h_is_integral_12 : ∀ m j, IsIntegral ℤ (V m j) := fun m j => (product_in_ideal_2 j).pow _
  have hbw : ∀ (w : InfinitePlace M) (m : Fin k), w (b m) ≤ B ^ k := by
    intro w m
    rw [← InfinitePlace.norm_embedding_eq]
    simp only [b, map_intCast, Complex.norm_intCast]
    have h1 : |((u m : ℤ) : ℝ)| ≤ H := by exact_mod_cast hu0 m m.2
    calc |((u m : ℤ) : ℝ)| ≤ B := by linarith
      _ ≤ B ^ k := le_self_pow₀ hB1 (by have := m.2; omega)
  have h_linear_comb_integral : ∀ m, IsIntegral ℤ (b m) := by
    intro m
    simp only [b]
    rw [← eq_intCast (algebraMap ℤ M)]
    exact isIntegral_algebraMap
  have hb_cast_k : 1 ≤ B ^ k := one_le_pow₀ hB1
  have diag_det_is_unit := determinant_height_bound_height_and_lattice_definitions_3 V h_is_integral_12 hb_cast_k hentry
  have h_house_bound_7 : ∀ j, log_height_single_element (γ j) ≤ bound_k_H k H := by
    intro j
    have hcol := determinant_height_bound_height_and_lattice_definitions_3 (V.updateCol j b)
      (fun m l => by
        rw [Matrix.updateCol_apply]
        split_ifs
        · exact h_linear_comb_integral m
        · exact h_is_integral_12 m l) hb_cast_k
      (fun w m l => by
        rw [Matrix.updateCol_apply]
        split_ifs
        · exact hbw w m
        · exact hentry w m l)
    have hmul := (height_subadditivity_from_normalization height_normalization_conjecture_theorem M (V.det)⁻¹ (V.updateCol j b).det).1
    have hinv := height_power_multiplicativity_from_normalization height_normalization_conjecture_theorem M V.det (-1)
    rw [zpow_neg_one] at hinv
    have hinv' : log_height_single_element (V.det)⁻¹ = log_height_single_element V.det := by rw [hinv]; norm_num
    have nonvanishing_log_representation : Real.log (k.factorial * (B ^ k) ^ k) ≤ k ^ 2 * B := log_factorial_power_bound k h_alg_indep_apply
    have h_gamma_applied : γ j = (V.det)⁻¹ * (V.updateCol j b).det := by simp [γ, Matrix.cramer_apply]
    have k_at_least_three : (k : ℝ) ^ 2 ≤ k ^ 3 := by
      rcases Nat.eq_zero_or_pos k with hk | hk
      · simp [hk]
      · exact pow_le_pow_right₀ (by exact_mod_cast hk) (by norm_num)
    have hB0 : (0 : ℝ) ≤ B := by linarith
    have h3 := mul_le_mul_of_nonneg_right k_at_least_three hB0
    have h4 : 0 ≤ (k : ℝ) ^ 3 * B := by positivity
    rw [h_gamma_applied]
    unfold bound_k_H
    push_cast
    rw [← b_def]
    linarith
  exact ⟨M, inferInstance, inferInstance, σ, τ, β, γ, total_coeff_degree, hστ, hinj, kernel_nonzero, hadj, quot_bound, group_convolution_form, h_house_bound_7,
    cubic_diophantine_bound_for_helper_fn⟩

end bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
