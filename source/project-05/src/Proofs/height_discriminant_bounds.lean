module
public import Proofs.binary_form_height_bound
public import Proofs.valuation_height_properties
public import Proofs.valuation_height_decay
public import Proofs.height_extension_invariance_2
public import Proofs.fiber_height_one_primes
public import Proofs.root_in_number_field
public import Proofs.height_mobius_bound
public import Proofs.homogenized_polynomial_valuation
public import Proofs.height_discriminant_bounds_2

@[expose] public section

namespace computable_height_bounds_2

open NumberField IsDedekindDomain Module Polynomial diophantine_approximation_height_bounds valuation_height_bounds_4 IntermediateField

private noncomputable def height_bound_expression_computable_height_bounds_2 (d n : ℕ) : ℝ :=
  2 * d * n ^ 4 * ((d * n ^ 3 + 1) * (n + 2) + 1)

private theorem height_bound_nonneg_computable_height_bounds_2 (d n : ℕ) : 0 ≤ height_bound_expression_computable_height_bounds_2 d n := by
  unfold height_bound_expression_computable_height_bounds_2
  positivity

private theorem discriminant_log_nonneg_valuation_height_bounds_5 (K : Type) [Field K] [NumberField K] :
    0 ≤ Real.log |(discr K : ℝ)| := by
  apply Real.log_nonneg
  have h := Int.one_le_abs (discr_ne_zero K)
  exact_mod_cast h

private theorem height_bound_via_degree {F K Ω : Type} [Field F] [NumberField F] [Field K] [NumberField K]
    [Field Ω] [Algebra F Ω] (φ : F →+* K) (ι : K →+* Ω) (hι : ι.comp φ = algebraMap F Ω)
    {f : F[X]} (hf : f ≠ 0) {n : ℕ} (bilinear_form_neg_left : f.natDegree ≤ n) {x : K} (hx : aeval (ι x) f = 0) :
    ht x ≤ (n + 2) * (1 + poly_height f) := by
  let : Algebra F K := φ.toAlgebra
  have hlc : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hf
  have hxf : aeval x f = 0 := by
    apply ι.injective
    rw [map_zero, aeval_def, hom_eval₂, RingHom.algebraMap_toAlgebra, hι, ← aeval_def, hx]
  have hxg : aeval x (f * C f.leadingCoeff⁻¹) = 0 := by
    rw [map_mul, hxf, zero_mul]
  have h1 := height_of_algebraic_integer_bound_valuation_height_bounds_5 (monic_mul_leadingCoeff_inv hf) hxg
  have house_nonneg_house_function_and_theta_polynomials : ∀ i, 0 ≤ ht (f.coeff i) := fun i => height_elem_nonneg _
  have hS0 : 0 ≤ poly_height f := Finset.sum_nonneg fun i _ => house_nonneg_house_function_and_theta_polynomials i
  have hlead : ht f.leadingCoeff ≤ poly_height f :=
    Finset.single_le_sum (fun i _ => house_nonneg_house_function_and_theta_polynomials i) (Finset.self_mem_range_succ _)
  have h2 : poly_height (f * C f.leadingCoeff⁻¹) ≤
      poly_height f + (f.natDegree + 1) * ht f.leadingCoeff := by
    unfold poly_height
    rw [natDegree_mul_C (inv_ne_zero hlc)]
    calc ∑ i ∈ Finset.range (f.natDegree + 1), ht ((f * C f.leadingCoeff⁻¹).coeff i)
        ≤ ∑ i ∈ Finset.range (f.natDegree + 1), (ht (f.coeff i) + ht f.leadingCoeff) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [coeff_mul_C]
          calc ht (f.coeff i * f.leadingCoeff⁻¹) ≤ ht (f.coeff i) + ht f.leadingCoeff⁻¹ :=
                height_mul_le_add_height_bound_algebraic_independence _ _
            _ = ht (f.coeff i) + ht f.leadingCoeff := by rw [height_inv_eq_height_bound_algebraic_independence]
      _ = _ := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          push_cast
          ring
  have total_coeff_degree : (f.natDegree : ℝ) + 1 ≤ n + 1 := by
    have : (f.natDegree : ℝ) ≤ n := by exact_mod_cast bilinear_form_neg_left
    linarith
  have h_last_bound : 0 ≤ ht f.leadingCoeff := height_elem_nonneg _
  have h3 : (f.natDegree + 1 : ℝ) * ht f.leadingCoeff ≤ (n + 1) * poly_height f :=
    mul_le_mul total_coeff_degree hlead h_last_bound (by positivity)
  have nonvanishing_log_representation : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9
    linarith
  have quadratic_form_real_part_nonnegativity : (0 : ℝ) ≤ n := n.cast_nonneg
  nlinarith

private theorem adjoin_simple_is_number_field {K Ω : Type} [Field K] [NumberField K] [Field Ω] [Algebra K Ω]
    {α : Ω} (hα : IsIntegral K α) : NumberField K⟮α⟯ := by
  have : FiniteDimensional K K⟮α⟯ := adjoin.finiteDimensional hα
  have : CharZero K⟮α⟯ := charZero_of_injective_algebraMap (algebraMap K K⟮α⟯).injective
  have : FiniteDimensional ℚ K⟮α⟯ := Module.Finite.trans K K⟮α⟯
  exact ⟨⟩

private theorem adjoin_simple_gen_spans_top {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (α : Ω) :
    adjoin K ({AdjoinSimple.gen K α} : Set K⟮α⟯) = ⊤ := by
  apply lift_injective
  rw [lift_adjoin_simple, lift_top, AdjoinSimple.coe_gen]

private theorem discriminant_bound_simple_extension (hD : discriminant_bound_adjoin) {K Ω : Type} [Field K] [NumberField K] [Field Ω]
    [Algebra K Ω] {d n : ℕ} {S : ℝ} (hS : 0 ≤ S) {g : K[X]} (hg : g ≠ 0) (hgn : g.natDegree ≤ n)
    {α : Ω} (hα : aeval α g = 0) [NumberField K⟮α⟯] (h_log_le_linear : finrank ℚ K ≤ d * n ^ 2)
    (h_approx_bound_12 : ht (AdjoinSimple.gen K α) ≤ (n + 2) * (1 + S)) :
    finrank K K⟮α⟯ ≤ n ∧
      Real.log |(discr K⟮α⟯ : ℝ)| ≤ n * Real.log |(discr K : ℝ)| + height_bound_expression_computable_height_bounds_2 d n * (1 + S) := by
  have hint : IsIntegral K α := (show IsAlgebraic K α from ⟨g, hg, hα⟩).isIntegral
  have hm : finrank K K⟮α⟯ ≤ n := by
    rw [adjoin.finrank hint]
    exact (natDegree_le_of_dvd (minpoly.dvd K α hα) hg).trans hgn
  refine ⟨hm, ?_⟩
  have h := hD K K⟮α⟯ (AdjoinSimple.gen K α) (adjoin_simple_gen_spans_top α)
  have hD0 := discriminant_log_nonneg_valuation_height_bounds_5 K
  have height_bound_with_discriminant_height_and_lattice_definitions : 0 ≤ ht (AdjoinSimple.gen K α) := height_elem_nonneg _
  have h_abs_m_eq : (finrank K K⟮α⟯ : ℝ) ≤ n := by exact_mod_cast hm
  have hdR : (finrank ℚ K : ℝ) ≤ d * n ^ 2 := by exact_mod_cast h_log_le_linear
  have quadratic_form_real_part_nonnegativity : (0 : ℝ) ≤ n := n.cast_nonneg
  have moller_character_formula : (0 : ℝ) ≤ d := d.cast_nonneg
  have h1 : (1 : ℝ) ≤ 1 + S := by linarith
  have key : (d * n ^ 2 * n + 1) * ((n + 2) * (1 + S)) + 1 ≤
      ((d * n ^ 3 + 1) * ((n : ℝ) + 2) + 1) * (1 + S) := by
    have e : (d * (n : ℝ) ^ 2 * n + 1) * ((n + 2) * (1 + S)) =
        (d * n ^ 3 + 1) * ((n : ℝ) + 2) * (1 + S) := by ring
    rw [e]
    nlinarith
  calc Real.log |(discr K⟮α⟯ : ℝ)|
      ≤ finrank K K⟮α⟯ * Real.log |(discr K : ℝ)| +
          2 * finrank ℚ K * (finrank K K⟮α⟯ : ℝ) ^ 2 *
            ((finrank ℚ K * finrank K K⟮α⟯ + 1) * ht (AdjoinSimple.gen K α) + 1) := h
    _ ≤ n * Real.log |(discr K : ℝ)| +
          2 * (d * n ^ 2) * (n : ℝ) ^ 2 * ((d * n ^ 2 * n + 1) * ((n + 2) * (1 + S)) + 1) := by
        gcongr
    _ ≤ n * Real.log |(discr K : ℝ)| +
          2 * (d * n ^ 2) * (n : ℝ) ^ 2 * (((d * n ^ 3 + 1) * ((n : ℝ) + 2) + 1) * (1 + S)) := by
        gcongr
    _ = n * Real.log |(discr K : ℝ)| + height_bound_expression_computable_height_bounds_2 d n * (1 + S) := by
        unfold height_bound_expression_computable_height_bounds_2
        ring

private theorem existence_of_three_independent_roots (hD : discriminant_bound_adjoin) (d n : ℕ) : ∃ C : ℝ,
    C = (n : ℝ) ^ 3 + ((n : ℝ) ^ 2 + n + 1) * height_bound_expression_computable_height_bounds_2 d n + (n + 2) ∧ 0 ≤ C ∧
    ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ f : F[X], f.natDegree ≤ n → 3 ≤ root_count_with_degree_correction (AlgebraicClosure F) n f →
      (∀ i, IsIntegral ℤ (f.coeff i)) →
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra F L) (p q : Fin 3 → L),
      finrank ℚ L ≤ d * n ^ 3 ∧
      Real.log |(discr L : ℝ)| ≤ C * (1 + poly_height f + Real.log |(discr F : ℝ)|) ∧
      (∀ i, ht (p i) + ht (q i) ≤ C * (1 + poly_height f)) ∧
      (∀ i j, i ≠ j → p i * q j - p j * q i ≠ 0) ∧
      (∀ i, (q i = 1 ∧ (f.map (algebraMap F L)).IsRoot (p i)) ∨
        (p i = 1 ∧ q i = 0 ∧ f.natDegree < n)) := by
  classical
  refine ⟨(n : ℝ) ^ 3 + ((n : ℝ) ^ 2 + n + 1) * height_bound_expression_computable_height_bounds_2 d n + (n + 2), rfl,
    add_nonneg (add_nonneg (by positivity) (mul_nonneg (by positivity) (height_bound_nonneg_computable_height_bounds_2 d n)))
      (by positivity), ?_⟩
  intro F _ _ hd f bilinear_form_neg_left h_factorization_7 _
  have hf : f ≠ 0 := by
    rintro rfl
    unfold root_count_with_degree_correction at h_factorization_7
    rw [rootSet_zero, Set.ncard_empty, natDegree_zero] at h_factorization_7
    split_ifs at h_factorization_7 <;> omega
  have hS : 0 ≤ poly_height f := Finset.sum_nonneg fun i _ => height_elem_nonneg _
  obtain ⟨a, ha, P, Q, hPQ, hdist⟩ : ∃ a : Fin 3 → AlgebraicClosure F, (∀ i, aeval (a i) f = 0) ∧
      ∃ P Q : Fin 3 → AlgebraicClosure F,
        (∀ i, (Q i = 1 ∧ P i = a i) ∨ (P i = 1 ∧ Q i = 0 ∧ f.natDegree < n)) ∧
        ∀ i j, i ≠ j → P i * Q j - P j * Q i ≠ 0 := by
    have hfin : (f.rootSet (AlgebraicClosure F)).Finite := rootSet_finite f _
    have hmem : ∀ x ∈ f.rootSet (AlgebraicClosure F), aeval x f = 0 :=
      fun x hx => (mem_rootSet.1 hx).2
    unfold root_count_with_degree_correction at h_factorization_7
    by_cases h3 : 2 < (f.rootSet (AlgebraicClosure F)).ncard
    · obtain ⟨x, y, z, hx, hy, hz, hxy, hxz, hyz⟩ := (Set.two_lt_ncard_iff hfin).1 h3
      refine ⟨![x, y, z], ?_, ![x, y, z], fun _ => 1, fun i => Or.inl ⟨rfl, rfl⟩, ?_⟩
      · intro i
        fin_cases i <;> simp [hmem x hx, hmem y hy, hmem z hz]
      · intro i j hij
        fin_cases i <;> fin_cases j <;>
          simp_all [sub_eq_zero, hxy.symm, hxz.symm, hyz.symm]
    · have hlt : f.natDegree < n := by
        by_contra h
        simp only [h, ↓reduceIte, add_zero] at h_factorization_7
        omega
      have h2 : 1 < (f.rootSet (AlgebraicClosure F)).ncard := by
        simp only [hlt, ↓reduceIte] at h_factorization_7
        omega
      obtain ⟨x, y, hx, hy, hxy⟩ := (Set.one_lt_ncard_iff hfin).1 h2
      refine ⟨![x, y, x], ?_, ![x, y, 1], ![1, 1, 0], ?_, ?_⟩
      · intro i
        fin_cases i <;> simp [hmem x hx, hmem y hy]
      · intro i
        fin_cases i <;> simp [hlt]
      · intro i j hij
        fin_cases i <;> fin_cases j <;> simp_all [sub_eq_zero, hxy.symm]
  have hn : 1 ≤ n := (natDegree_pos_of_aeval_root hf (ha 0)
    (fun x hx => (algebraMap F (AlgebraicClosure F)).injective (by rw [hx, map_zero]))).trans_le bilinear_form_neg_left
  have hint : ∀ i, IsIntegral F (a i) :=
    fun i => (show IsAlgebraic F (a i) from ⟨f, hf, ha i⟩).isIntegral
  have hdn : ∀ k : ℕ, k ≤ 2 → d * n ^ k ≤ d * n ^ 2 := fun k hk =>
    Nat.mul_le_mul_left d (Nat.pow_le_pow_right hn hk)
  set K₁ : IntermediateField F (AlgebraicClosure F) := F⟮a 0⟯
  have : NumberField K₁ := adjoin_simple_is_number_field (hint 0)
  set g₁ : K₁[X] := f.map (algebraMap F K₁) with hg₁
  have h_g1_pos : g₁ ≠ 0 := Polynomial.map_ne_zero hf
  have h_g1_nat_degree_le : g₁.natDegree ≤ n := by rw [hg₁, natDegree_map]; exact bilinear_form_neg_left
  have h_aeval_g_one_zero : ∀ i, aeval (a i) g₁ = 0 := fun i => by rw [hg₁, aeval_map_algebraMap]; exact ha i
  set K₂ : IntermediateField K₁ (AlgebraicClosure F) := adjoin K₁ {a 1}
  have : NumberField K₂ := adjoin_simple_is_number_field (IsIntegral.tower_top (A := K₁) (hint 1))
  set g₂ : K₂[X] := g₁.map (algebraMap K₁ K₂) with hg₂
  have g_nonneg_2 : g₂ ≠ 0 := Polynomial.map_ne_zero h_g1_pos
  have nat_degree_le_n : g₂.natDegree ≤ n := by rw [hg₂, natDegree_map]; exact h_g1_nat_degree_le
  have aeval_g2_zero : ∀ i, aeval (a i) g₂ = 0 := fun i => by rw [hg₂, aeval_map_algebraMap]; exact h_aeval_g_one_zero i
  set K₃ : IntermediateField K₂ (AlgebraicClosure F) := adjoin K₂ {a 2}
  have : NumberField K₃ :=
    adjoin_simple_is_number_field (IsIntegral.tower_top (A := K₂) (IsIntegral.tower_top (A := K₁) (hint 2)))
  let φ₁ : F →+* K₁ := algebraMap F K₁
  let φ₂ : F →+* K₂ := (algebraMap K₁ K₂).comp φ₁
  let φ₃ : F →+* K₃ := (algebraMap K₂ K₃).comp φ₂
  have hφ₁ : (algebraMap K₁ (AlgebraicClosure F)).comp φ₁ = algebraMap F (AlgebraicClosure F) :=
    RingHom.ext fun _ => rfl
  have hφ₂ : (algebraMap K₂ (AlgebraicClosure F)).comp φ₂ = algebraMap F (AlgebraicClosure F) :=
    RingHom.ext fun _ => rfl
  have alg_map_comp_eq : (algebraMap K₃ (AlgebraicClosure F)).comp φ₃ = algebraMap F (AlgebraicClosure F) :=
    RingHom.ext fun _ => rfl
  have h_approx_bound_12 : ∀ {K : Type} [Field K] [NumberField K] (φ : F →+* K) (ι : K →+* AlgebraicClosure F),
      ι.comp φ = algebraMap F (AlgebraicClosure F) → ∀ x : K, (∃ i, ι x = a i) →
        ht x ≤ (n + 2) * (1 + poly_height f) := by
    rintro K _ _ φ ι hι x ⟨i, hx⟩
    exact height_bound_via_degree φ ι hι hf bilinear_form_neg_left (by rw [hx]; exact ha i)
  obtain ⟨hm₁, obtain_extra⟩ := discriminant_bound_simple_extension (d := d) hD hS hf bilinear_form_neg_left (ha 0) (by rw [hd]; simpa using hdn 0 (by norm_num))
    (h_approx_bound_12 φ₁ _ hφ₁ _ ⟨0, AdjoinSimple.algebraMap_gen F (a 0)⟩)
  have hd₁ : finrank ℚ K₁ ≤ d * n := by
    rw [← Module.finrank_mul_finrank ℚ F K₁, hd]
    exact Nat.mul_le_mul_left d hm₁
  obtain ⟨hm₂, d_bound⟩ := discriminant_bound_simple_extension (d := d) hD hS h_g1_pos h_g1_nat_degree_le (h_aeval_g_one_zero 1)
    (hd₁.trans (by simpa using hdn 1 (by norm_num)))
    (h_approx_bound_12 φ₂ _ hφ₂ _ ⟨1, AdjoinSimple.algebraMap_gen K₁ (a 1)⟩)
  have hd₂ : finrank ℚ K₂ ≤ d * n ^ 2 := by
    have : Module.Free K₁ K₂ := Module.Free.of_divisionRing K₁ K₂
    rw [← Module.finrank_mul_finrank ℚ K₁ K₂, pow_two, ← mul_assoc]
    exact Nat.mul_le_mul hd₁ hm₂
  obtain ⟨h_common_multiple, h_cardinality_bound⟩ := discriminant_bound_simple_extension (d := d) hD hS g_nonneg_2 nat_degree_le_n (aeval_g2_zero 2) hd₂
    (h_approx_bound_12 φ₃ _ alg_map_comp_eq _ ⟨2, AdjoinSimple.algebraMap_gen K₂ (a 2)⟩)
  have hd₃ : finrank ℚ K₃ ≤ d * n ^ 3 := by
    have : Module.Free K₂ K₃ := Module.Free.of_divisionRing K₂ K₃
    rw [← Module.finrank_mul_finrank ℚ K₂ K₃, pow_succ, ← mul_assoc]
    exact Nat.mul_le_mul hd₂ h_common_multiple
  have hmem : ∀ i, a i ∈ K₃ := by
    intro i
    fin_cases i
    · exact K₃.algebraMap_mem ⟨a 0, K₂.algebraMap_mem ⟨a 0, mem_adjoin_simple_self F (a 0)⟩⟩
    · exact K₃.algebraMap_mem ⟨a 1, mem_adjoin_simple_self K₁ (a 1)⟩
    · exact mem_adjoin_simple_self K₂ (a 2)
  have p_mem_prime : ∀ i, P i ∈ K₃ := fun i => by
    rcases hPQ i with ⟨-, h⟩ | ⟨h, -, -⟩ <;> rw [h]
    · exact hmem i
    · exact K₃.one_mem
  have h_comap_iff : ∀ i, Q i ∈ K₃ := fun i => by
    rcases hPQ i with ⟨h, -⟩ | ⟨-, h, -⟩ <;> rw [h]
    · exact K₃.one_mem
    · exact K₃.zero_mem
  have hE := height_bound_nonneg_computable_height_bounds_2 d n
  have quadratic_form_real_part_nonnegativity : (0 : ℝ) ≤ n := n.cast_nonneg
  have hC : (n : ℝ) + 2 ≤ (n : ℝ) ^ 3 + ((n : ℝ) ^ 2 + n + 1) * height_bound_expression_computable_height_bounds_2 d n + (n + 2) := by
    have : 0 ≤ ((n : ℝ) ^ 2 + n + 1) * height_bound_expression_computable_height_bounds_2 d n := mul_nonneg (by positivity) hE
    nlinarith [pow_nonneg quadratic_form_real_part_nonnegativity 3]
  refine ⟨K₃, inferInstance, inferInstance, φ₃.toAlgebra, fun i => ⟨P i, p_mem_prime i⟩,
    fun i => ⟨Q i, h_comap_iff i⟩, hd₃, ?_, ?_, ?_, ?_⟩
  · have h0 := discriminant_log_nonneg_valuation_height_bounds_5 F
    have e₂ := d_bound.trans (add_le_add (mul_le_mul_of_nonneg_left obtain_extra quadratic_form_real_part_nonnegativity) le_rfl)
    have e₃ := h_cardinality_bound.trans (add_le_add (mul_le_mul_of_nonneg_left e₂ quadratic_form_real_part_nonnegativity) le_rfl)
    refine e₃.trans (le_of_sub_nonneg ?_)
    have key : ((n : ℝ) ^ 3 + ((n : ℝ) ^ 2 + n + 1) * height_bound_expression_computable_height_bounds_2 d n + (n + 2)) *
          (1 + poly_height f + Real.log |(discr F : ℝ)|) -
        (n * (n * (n * Real.log |(discr F : ℝ)| + height_bound_expression_computable_height_bounds_2 d n * (1 + poly_height f)) +
          height_bound_expression_computable_height_bounds_2 d n * (1 + poly_height f)) + height_bound_expression_computable_height_bounds_2 d n * (1 + poly_height f)) =
        (n : ℝ) ^ 3 * (1 + poly_height f) +
          ((n : ℝ) ^ 2 + n + 1) * height_bound_expression_computable_height_bounds_2 d n * Real.log |(discr F : ℝ)| +
          (n + 2) * (1 + poly_height f + Real.log |(discr F : ℝ)|) := by
      ring
    rw [key]
    positivity
  · intro i
    dsimp only
    have hC' : ((n : ℝ) + 2) * (1 + poly_height f) ≤
        ((n : ℝ) ^ 3 + ((n : ℝ) ^ 2 + n + 1) * height_bound_expression_computable_height_bounds_2 d n + (n + 2)) * (1 + poly_height f) :=
      mul_le_mul_of_nonneg_right hC (by linarith)
    rcases hPQ i with ⟨hQ, hP⟩ | ⟨hP, hQ, -⟩
    · have hq : (⟨Q i, h_comap_iff i⟩ : K₃) = 1 := Subtype.ext hQ
      rw [hq, height_one_height_bound_algebraic_independence, add_zero]
      exact (h_approx_bound_12 φ₃ _ alg_map_comp_eq _ ⟨i, hP⟩).trans hC'
    · have hp : (⟨P i, p_mem_prime i⟩ : K₃) = 1 := Subtype.ext hP
      have hq : (⟨Q i, h_comap_iff i⟩ : K₃) = 0 := Subtype.ext hQ
      rw [hp, hq, height_one_height_bound_algebraic_independence, height_zero_height_bound_algebraic_independence, add_zero]
      exact (mul_nonneg (by linarith) (by linarith)).trans hC'
  · intro i j hij h
    apply hdist i j hij
    simpa using congrArg Subtype.val h
  · intro i
    dsimp only
    rcases hPQ i with ⟨hQ, hP⟩ | ⟨hP, hQ, hlt⟩
    · refine Or.inl ⟨Subtype.ext hQ, ?_⟩
      rw [IsRoot.def]
      apply (algebraMap K₃ (AlgebraicClosure F)).injective
      rw [map_zero, eval_map, hom_eval₂, RingHom.algebraMap_toAlgebra, alg_map_comp_eq, ← aeval_def]
      change aeval (P i) f = 0
      rw [hP]
      exact ha i
    · exact Or.inr ⟨Subtype.ext hP, Subtype.ext hQ, hlt⟩

def explicit_constant_bound_computable_height_bounds_2 (d n : ℕ) : ℕ :=
  n ^ 3 + (n ^ 2 + n + 1) * (2 * d * n ^ 4 * ((d * n ^ 3 + 1) * (n + 2) + 1)) + (n + 2)

theorem three_independent_roots_explicit_bound (d n : ℕ) (F : Type) [Field F] [NumberField F]
    (hd : finrank ℚ F = d) (f : F[X]) (bilinear_form_neg_left : f.natDegree ≤ n)
    (hroots : 3 ≤ root_count_with_degree_correction (AlgebraicClosure F) n f) (h_deg : ∀ i, IsIntegral ℤ (f.coeff i)) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra F L) (p q : Fin 3 → L),
      finrank ℚ L ≤ d * n ^ 3 ∧
      Real.log |(discr L : ℝ)| ≤
        explicit_constant_bound_computable_height_bounds_2 d n * (1 + poly_height f + Real.log |(discr F : ℝ)|) ∧
      (∀ i, ht (p i) + ht (q i) ≤ explicit_constant_bound_computable_height_bounds_2 d n * (1 + poly_height f)) ∧
      (∀ i j, i ≠ j → p i * q j - p j * q i ≠ 0) ∧
      (∀ i, (q i = 1 ∧ (f.map (algebraMap F L)).IsRoot (p i)) ∨
        (p i = 1 ∧ q i = 0 ∧ f.natDegree < n)) := by
  obtain ⟨C, hCe, -, hC⟩ := existence_of_three_independent_roots discriminant_bound_for_field_adjoin d n
  have e : (explicit_constant_bound_computable_height_bounds_2 d n : ℝ) = C := by
    rw [hCe, explicit_constant_bound_computable_height_bounds_2, height_bound_expression_computable_height_bounds_2]
    push_cast
    ring
  rw [e]
  exact hC F hd f bilinear_form_neg_left hroots h_deg

private theorem with_zero_exp_le_exp_neg_one {γ : WithZero (Multiplicative ℤ)} (h : γ < 1) : γ ≤ WithZero.exp (-1) := by
  rcases eq_or_ne γ 0 with rfl | h0
  · exact zero_le
  · rw [← WithZero.exp_log h0] at h ⊢
    rw [← WithZero.exp_zero, WithZero.exp_lt_exp] at h
    rw [WithZero.exp_le_exp]
    omega

private theorem valuation_bound_of_polynomial_eval {L : Type} [Field L] [NumberField L]
    (v : HeightOneSpectrum (𝓞 L)) (n : ℕ) {g : L[X]} (hg : ∀ i, v.valuation L (g.coeff i) ≤ 1)
    {x z : L} (hx : v.valuation L x ≤ 1) (hz : v.valuation L z ≤ 1) :
    v.valuation L (eval_two_var_poly n g x z) ≤ 1 := by
  unfold eval_two_var_poly
  refine Valuation.map_sum_le _ fun i _ => ?_
  rw [map_mul, map_mul, map_pow, map_pow]
  exact mul_le_one' (mul_le_one' (hg i) (pow_le_one' hx _)) (pow_le_one' hz _)

open Classical in
theorem height_ratio_bound_computable_height_bounds_2 {L : Type} [Field L] [NumberField L] {ε A : ℝ}
    (hA : ∀ y : L, y ≠ 0 → y ≠ 1 →
      ht y ≤ (1 + ε) * normalized_varying_places_height y + A * (1 + Real.log |(discr L : ℝ)|))
    (hε : 0 ≤ ε) {n : ℕ} {g : L[X]} (hg : g.natDegree ≤ n)
    (h_deg : ∀ i, IsIntegral ℤ (g.coeff i)) (p q : Fin 3 → L)
    (hD : ∀ i j, i ≠ j → p i * q j - p j * q i ≠ 0)
    (existence_special_eigenvector : ∀ i, (q i = 1 ∧ g.IsRoot (p i)) ∨ (p i = 1 ∧ q i = 0 ∧ g.natDegree < n))
    (S : Finset (HeightOneSpectrum (𝓞 L))) (μ w x z : L) (hμ : μ ≠ 0) (hw : unit_outside_set S w)
    (hz : z ≠ 0) (hx : integral_outside_set S x) (h_witness_3 : integral_outside_set S z)
    (hF : eval_two_var_poly n g x z = μ * w) :
    ht (x / z) ≤ (1 + ε) * (sum_log_abs_norm_valuation_height_bounds_5 S + ht μ) +
      (1 + ε) * (8 * ∑ i, (ht (p i) + ht (q i)) + 6) +
      A * (1 + Real.log |(discr L : ℝ)|) + 5 * ∑ i, (ht (p i) + ht (q i)) + 5 := by
  obtain ⟨D, hd_def⟩ : ∃ D : Fin 3 → Fin 3 → L, D = fun i j => p i * q j - p j * q i := ⟨_, rfl⟩
  obtain ⟨ℓ, h_lift_sum⟩ : ∃ ℓ : Fin 3 → L, ℓ = fun i => q i * x - p i * z := ⟨_, rfl⟩
  have h_d_nonempty : ∀ i j, i ≠ j → D i j ≠ 0 := fun i j h => by simpa [hd_def] using hD i j h
  have w_ne_zero : w ≠ 0 := hw.1
  have h_all_nonzero : ∀ i, ℓ i ≠ 0 := by
    intro i
    rcases existence_special_eigenvector i with ⟨hq, hr⟩ | ⟨hp, hq, -⟩
    · intro h0
      have hxz : x / z = p i := by
        have : x = p i * z := by simpa [h_lift_sum, hq, sub_eq_zero] using h0
        rw [this, mul_div_cancel_right₀ _ hz]
      have := homogenized_field_formula hg x hz
      rw [hxz, hr.eq_zero, mul_zero, hF] at this
      exact mul_ne_zero hμ w_ne_zero this
    · simpa [h_lift_sum, hp, hq] using hz
  set set_matrix := (support_finset μ).filter (· ∉ S) with hTμ
  set B := support_finset (p 0) ∪ support_finset (p 1) ∪ support_finset (p 2) ∪
    support_finset (D 1 2) ∪ support_finset (D 2 0) ∪ support_finset (D 0 1) with hB
  set T := S ∪ set_matrix ∪ B with hT
  have hint : ∀ (v : HeightOneSpectrum (𝓞 L)) i, v.valuation L (g.coeff i) ≤ 1 :=
    fun v i => valuation_integral_element_bounded v (h_deg i)
  have hunit : ∀ {y : L} (v : HeightOneSpectrum (𝓞 L)), y ≠ 0 → v ∉ support_finset y →
      v.valuation L y = 1 := fun {y} v hy boolean_component_weight => by
    by_contra h
    exact boolean_component_weight ((mem_support_iff_valuation_ne_one hy).2 h)
  have hle : ∀ {y : L} (v : HeightOneSpectrum (𝓞 L)), v ∉ support_finset y →
      v.valuation L y ≤ 1 := fun {y} v boolean_component_weight => by
    rcases eq_or_ne y 0 with rfl | hy
    · simp
    · exact (hunit v hy boolean_component_weight).le
  have h_split_eval_ne_zero : ∀ v ∉ T, ∀ i, v.valuation L (ℓ i) = 1 := by
    intro v boolean_component_weight i
    have h_mem_set_4 : v ∉ S := fun h => boolean_component_weight (by simp [hT, h])
    have v_comp_mu_eq : v ∉ set_matrix := fun h => boolean_component_weight (by simp [hT, h])
    have hp0 : v ∉ support_finset (p 0) := fun h => boolean_component_weight (by simp [hT, hB, h])
    have hp1 : v ∉ support_finset (p 1) := fun h => boolean_component_weight (by simp [hT, hB, h])
    have hp2 : v ∉ support_finset (p 2) := fun h => boolean_component_weight (by simp [hT, hB, h])
    have h_val_lt_one_10 : v.valuation L μ = 1 := by
      refine hunit v hμ fun h => v_comp_mu_eq ?_
      simp [hTμ, h, h_mem_set_4]
    have h_f_2 : v.valuation L (eval_two_var_poly n g x z) = 1 := by
      rw [hF, map_mul, h_val_lt_one_10, hw.2 v h_mem_set_4, one_mul]
    have h_selector_def : ∀ j, v.valuation L (p j) ≤ 1 := by
      intro j
      fin_cases j
      · exact hle v hp0
      · exact hle v hp1
      · exact hle v hp2
    rcases existence_special_eigenvector i with ⟨hq, hr⟩ | ⟨hp, hq, hlt⟩
    · simpa [h_lift_sum, hq] using
        valuation_root_approximation_valuation_height_bounds_5_3 v hg (hint v) hr (h_selector_def i) (hx v h_mem_set_4) (h_witness_3 v h_mem_set_4) h_f_2
    · simpa [h_lift_sum, hp, hq] using
        valuation_z_is_unit v hlt (hint v) (hx v h_mem_set_4) (h_witness_3 v h_mem_set_4) h_f_2
  have h_etale_chart_2 : ∀ v ∉ T, v.valuation L (D 1 2) = 1 ∧ v.valuation L (D 2 0) = 1 ∧
      v.valuation L (D 0 1) = 1 := by
    intro v boolean_component_weight
    have h12 : v ∉ support_finset (D 1 2) := fun h => boolean_component_weight (by simp [hT, hB, h])
    have h_pow_le_pow_6 : v ∉ support_finset (D 2 0) := fun h => boolean_component_weight (by simp [hT, hB, h])
    have height_zero_one_bound : v ∉ support_finset (D 0 1) := fun h => boolean_component_weight (by simp [hT, hB, h])
    exact ⟨hunit v (h_d_nonempty 1 2 (by decide)) h12, hunit v (h_d_nonempty 2 0 (by decide)) h_pow_le_pow_6,
      hunit v (h_d_nonempty 0 1 (by decide)) height_zero_one_bound⟩
  have hN : -(D 1 2 * ℓ 0) ≠ 0 := neg_ne_zero.2 (mul_ne_zero (h_d_nonempty 1 2 (by decide)) (h_all_nonzero 0))
  have h_clearable_product : D 2 0 * ℓ 1 ≠ 0 := mul_ne_zero (h_d_nonempty 2 0 (by decide)) (h_all_nonzero 1)
  have hdiff : -(D 1 2 * ℓ 0) - D 2 0 * ℓ 1 = D 0 1 * ℓ 2 := by
    simp only [hd_def, h_lift_sum]
    ring
  have h_cast_nonneg_2 : -(D 1 2 * ℓ 0) / (D 2 0 * ℓ 1) ≠ 0 := div_ne_zero hN h_clearable_product
  have anti_holomorphic_deriv_ne_one : -(D 1 2 * ℓ 0) / (D 2 0 * ℓ 1) ≠ 1 := by
    rw [Ne, div_eq_one_iff_eq h_clearable_product]
    intro h
    rw [h, sub_self] at hdiff
    exact mul_ne_zero (h_d_nonempty 0 1 (by decide)) (h_all_nonzero 2) hdiff.symm
  have ratio_identity : -(D 1 2 * ℓ 0) / (D 2 0 * ℓ 1) - 1 = D 0 1 * ℓ 2 / (D 2 0 * ℓ 1) := by
    rw [div_sub_one h_clearable_product, hdiff]
  have h_normalized_height_2 : normalized_varying_places_height (-(D 1 2 * ℓ 0) / (D 2 0 * ℓ 1)) ≤ sum_log_abs_norm_valuation_height_bounds_5 T := by
    refine height_le_sum_valuations_compl T fun v boolean_component_weight => ⟨?_, ?_⟩
    · rw [map_div₀, Valuation.map_neg, map_mul, map_mul, (h_etale_chart_2 v boolean_component_weight).1, (h_etale_chart_2 v boolean_component_weight).2.1,
        h_split_eval_ne_zero v boolean_component_weight 0, h_split_eval_ne_zero v boolean_component_weight 1]
      simp
    · rw [ratio_identity, map_div₀, map_mul, map_mul, (h_etale_chart_2 v boolean_component_weight).2.1, (h_etale_chart_2 v boolean_component_weight).2.2, h_split_eval_ne_zero v boolean_component_weight 1,
        h_split_eval_ne_zero v boolean_component_weight 2]
      simp
  have h_height_bound_2 : sum_log_abs_norm_valuation_height_bounds_5 set_matrix ≤ ht μ := by
    have h := card_support_times_m_le_height hμ set_matrix 1 fun v boolean_component_weight => by
      rw [hTμ, Finset.mem_filter] at boolean_component_weight
      have kernel_nonzero : v.valuation L μ ≠ 1 := (mem_support_iff_valuation_ne_one hμ).1 boolean_component_weight.1
      have h_in_weight_submodule_3 := valuation_bound_of_polynomial_eval v n (hint v) (hx v boolean_component_weight.2) (h_witness_3 v boolean_component_weight.2)
      rw [hF, map_mul, hw.2 v boolean_component_weight.2, mul_one] at h_in_weight_submodule_3
      simpa using with_zero_exp_le_exp_neg_one (lt_of_le_of_ne h_in_weight_submodule_3 kernel_nonzero)
    simpa using h
  have b_le_g_sub_u : sum_log_abs_norm_valuation_height_bounds_5 B ≤ 2 * (ht (p 0) + ht (p 1) + ht (p 2) + ht (D 1 2) + ht (D 2 0) +
      ht (D 0 1)) := by
    have u1 := union_le_x (support_finset (p 0) ∪ support_finset (p 1) ∪ support_finset (p 2) ∪
      support_finset (D 1 2) ∪ support_finset (D 2 0)) (support_finset (D 0 1))
    have primrec_snd_unpair := union_le_x (support_finset (p 0) ∪ support_finset (p 1) ∪ support_finset (p 2) ∪
      support_finset (D 1 2)) (support_finset (D 2 0))
    have witt_vector_generator_root_height_bounds_3_2 := union_le_x (support_finset (p 0) ∪ support_finset (p 1) ∪
      support_finset (p 2)) (support_finset (D 1 2))
    have u4 := union_le_x (support_finset (p 0) ∪ support_finset (p 1)) (support_finset (p 2))
    have h_snd_bound := union_le_x (support_finset (p 0)) (support_finset (p 1))
    have s0 := support_sum_le_two_height (p 0)
    have s1 := support_sum_le_two_height (p 1)
    have s2 := support_sum_le_two_height (p 2)
    have main_theorem_chain_2_main_implication_chains := support_sum_le_two_height (D 1 2)
    have main_theorem_chain_3_main_implication_chains := support_sum_le_two_height (D 2 0)
    have hypotheses_implication_chain := support_sum_le_two_height (D 0 1)
    rw [hB]
    linarith
  have h_t_upper_bound : sum_log_abs_norm_valuation_height_bounds_5 T ≤ sum_log_abs_norm_valuation_height_bounds_5 S + ht μ + sum_log_abs_norm_valuation_height_bounds_5 B := by
    have u1 := union_le_x (S ∪ set_matrix) B
    have primrec_snd_unpair := union_le_x S set_matrix
    rw [hT]
    linarith
  have h_derivative_extension : ∀ i j, ht (D i j) ≤ ht (p i) + ht (q j) + ht (p j) + ht (q i) + Real.log 2 := by
    intro i j
    have h1 := ht_sub_le (p i * q j) (p j * q i)
    have h2 := height_mul_le_add_height_bound_algebraic_independence (p i) (q j)
    have h3 := height_mul_le_add_height_bound_algebraic_independence (p j) (q i)
    rw [hd_def]
    linarith
  have linear_le_tower : Real.log 2 ≤ 1 := Real.log_two_lt_d9.le.trans (by norm_num)
  have h_log_two : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have det_bound_divisibility : -(D 1 2 * q 0) * -(D 2 0 * p 1) - D 1 2 * p 0 * (D 2 0 * q 1) ≠ 0 := by
    have h : -(D 1 2 * q 0) * -(D 2 0 * p 1) - D 1 2 * p 0 * (D 2 0 * q 1) =
        D 1 2 * D 2 0 * D 1 0 := by
      simp only [hd_def]
      ring
    rw [h]
    exact mul_ne_zero (mul_ne_zero (h_d_nonempty 1 2 (by decide)) (h_d_nonempty 2 0 (by decide)))
      (h_d_nonempty 1 0 (by decide))
  have symplectic_eta_identity := height_mobius_transformation_bound (-(D 1 2 * q 0)) (D 1 2 * p 0) (D 2 0 * q 1)
    (-(D 2 0 * p 1)) x z det_bound_divisibility
  have h_ratio_eq : (-(D 1 2 * q 0) * x + D 1 2 * p 0 * z) / (D 2 0 * q 1 * x + -(D 2 0 * p 1) * z) =
      -(D 1 2 * ℓ 0) / (D 2 0 * ℓ 1) := by
    congr 1 <;> (simp only [h_lift_sum]; ring)
  rw [h_ratio_eq, height_neg_eq_height_bound_algebraic_independence, height_neg_eq_height_bound_algebraic_independence] at symplectic_eta_identity
  have m1 := height_mul_le_add_height_bound_algebraic_independence (D 1 2) (q 0)
  have double_poly_map := height_mul_le_add_height_bound_algebraic_independence (D 1 2) (p 0)
  have implication_chain_3 := height_mul_le_add_height_bound_algebraic_independence (D 2 0) (q 1)
  have galois_division_valuation := height_mul_le_add_height_bound_algebraic_independence (D 2 0) (p 1)
  have habc := hA _ h_cast_nonneg_2 anti_holomorphic_deriv_ne_one
  have measurable_pair_projections := h_derivative_extension 1 2
  have h_eval := h_derivative_extension 2 0
  have derivative_nonzero := h_derivative_extension 0 1
  have hp0 := height_elem_nonneg (p 0)
  have hp1 := height_elem_nonneg (p 1)
  have hp2 := height_elem_nonneg (p 2)
  have zero_character_bounded_denominator := height_elem_nonneg (q 0)
  have integral_valued_implies_bounded_denominator := height_elem_nonneg (q 1)
  have norm_inv_two_rat_le_one := height_elem_nonneg (q 2)
  simp only [Fin.sum_univ_three]
  have h_det_norm_lower_bound : normalized_varying_places_height (-(D 1 2 * ℓ 0) / (D 2 0 * ℓ 1)) ≤ sum_log_abs_norm_valuation_height_bounds_5 S + ht μ +
      (8 * (ht (p 0) + ht (q 0) + (ht (p 1) + ht (q 1)) + (ht (p 2) + ht (q 2))) + 6) := by
    linarith
  have := mul_le_mul_of_nonneg_left h_det_norm_lower_bound (by linarith : (0 : ℝ) ≤ 1 + ε)
  nlinarith

end computable_height_bounds_2
