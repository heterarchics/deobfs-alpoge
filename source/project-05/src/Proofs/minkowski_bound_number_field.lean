module
public import Proofs.schwarz_lemma_approximation
public import Proofs.degree_bound_functions

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
open NumberField NumberField.mixedEmbedding

namespace minkowski_bound

variable {K : Type} [Field K] [NumberField K]

theorem discriminant_abs_ge_one : 1 ≤ |(discr K : ℝ)| := by
  rw [← Int.cast_abs]
  exact_mod_cast Int.one_le_abs (discr_ne_zero K)

def minkowski_bound_real (K : Type) [Field K] [NumberField K] : ℝ := (minkowskiBound K 1).toReal

def minkowski_constant (K : Type) [Field K] [NumberField K] : ℝ :=
  (minkowski_bound_real K + 1) / (convexBodyLTFactor K : ℝ)

theorem minkowski_bound_real_formula : minkowski_bound_real K =
    (2⁻¹ : ℝ) ^ InfinitePlace.nrComplexPlaces K * √|(discr K : ℝ)| * 2 ^ Module.finrank ℚ K := by
  rw [minkowski_bound_real, minkowskiBound, volume_fundamentalDomain_fractionalIdealLatticeBasis,
    volume_fundamentalDomain_latticeBasis, mixedEmbedding.finrank]
  simp [ENNReal.toReal_mul, ENNReal.toReal_pow, Int.norm_eq_abs]

theorem minkowski_bound_le_sqrt_disc : minkowski_bound_real K ≤ 2 ^ Module.finrank ℚ K * √|(discr K : ℝ)| := by
  rw [minkowski_bound_real_formula]
  have h1 : (2⁻¹ : ℝ) ^ InfinitePlace.nrComplexPlaces K ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  calc (2⁻¹ : ℝ) ^ InfinitePlace.nrComplexPlaces K * √|(discr K : ℝ)| * 2 ^ Module.finrank ℚ K
      ≤ 1 * √|(discr K : ℝ)| * 2 ^ Module.finrank ℚ K := by gcongr
    _ = 2 ^ Module.finrank ℚ K * √|(discr K : ℝ)| := by ring

theorem minkowski_bound_nonneg : 0 ≤ minkowski_bound_real K := ENNReal.toReal_nonneg

theorem convex_body_lt_factor_pos : 0 < (convexBodyLTFactor K : ℝ) := by
  have := convexBodyLTFactor_ne_zero K
  positivity

theorem minkowski_constant_pos : 0 < minkowski_constant K := by
  unfold minkowski_constant
  have := convex_body_lt_factor_pos (K := K)
  have := minkowski_bound_nonneg (K := K)
  positivity

theorem minkowski_constant_exp_bound : minkowski_constant K ≤
    Real.exp (((Module.finrank ℚ K : ℝ) + 1) * (1 + Real.log |(discr K : ℝ)|)) := by
  have hD1 := discriminant_abs_ge_one (K := K)
  set D := |(discr K : ℝ)| with hD
  set e := Module.finrank ℚ K with he
  have hfac : (1 : ℝ) ≤ (convexBodyLTFactor K : ℝ) := by
    exact_mod_cast one_le_convexBodyLTFactor K
  have hm0 := minkowski_bound_nonneg (K := K)
  have hL : 0 ≤ Real.log D := Real.log_nonneg hD1
  have hsq : √D ≤ D := by
    calc √D ≤ √(D ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = D := Real.sqrt_sq (by linarith)
  have hp : (1 : ℝ) ≤ 2 ^ e := one_le_pow₀ (by norm_num)
  have h1 : minkowski_constant K ≤ minkowski_bound_real K + 1 := div_le_self (by linarith) hfac
  have h2 : minkowski_bound_real K + 1 ≤ 2 ^ (e + 1) * D := by
    have := minkowski_bound_le_sqrt_disc (K := K)
    rw [pow_succ]
    nlinarith [mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ 2 ^ e)]
  have h3 : (2 : ℝ) ^ (e + 1) ≤ Real.exp ((e : ℝ) + 1) := by
    have h2_applied : (2 : ℝ) ≤ Real.exp 1 := by
      have := Real.add_one_le_exp (1 : ℝ)
      linarith
    calc (2 : ℝ) ^ (e + 1) ≤ Real.exp 1 ^ (e + 1) := pow_le_pow_left₀ (by norm_num) h2_applied _
      _ = Real.exp ((e : ℝ) + 1) := by
          rw [← Real.exp_nat_mul]
          push_cast
          ring_nf
  have h4 : D ≤ Real.exp (((e : ℝ) + 1) * Real.log D) := by
    calc D = Real.exp (Real.log D) := (Real.exp_log (by linarith)).symm
      _ ≤ Real.exp (((e : ℝ) + 1) * Real.log D) := by
          apply Real.exp_le_exp.mpr
          have : (0 : ℝ) ≤ e := Nat.cast_nonneg e
          nlinarith
  calc minkowski_constant K ≤ 2 ^ (e + 1) * D := h1.trans h2
    _ ≤ Real.exp ((e : ℝ) + 1) * Real.exp (((e : ℝ) + 1) * Real.log D) :=
        mul_le_mul h3 h4 (by linarith) (Real.exp_pos _).le
    _ = Real.exp (((e : ℝ) + 1) * (1 + Real.log D)) := by
        rw [← Real.exp_add]
        ring_nf

theorem minkowski_bound_unitary_ideal_scaling (I : (FractionalIdeal (nonZeroDivisors (𝓞 K)) K)ˣ) :
    minkowskiBound K I = ENNReal.ofReal
      (FractionalIdeal.absNorm (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℝ) *
        minkowskiBound K 1 := by
  unfold minkowskiBound
  rw [volume_fundamentalDomain_fractionalIdealLatticeBasis,
    volume_fundamentalDomain_fractionalIdealLatticeBasis]
  simp [mul_assoc]

theorem fractional_ideal_abs_norm_pos (I : (FractionalIdeal (nonZeroDivisors (𝓞 K)) K)ˣ) :
    0 < (FractionalIdeal.absNorm (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℝ) := by
  have h1 : FractionalIdeal.absNorm (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) ≠ 0 :=
    (map_ne_zero _).mpr I.ne_zero
  have h2 := FractionalIdeal.absNorm_nonneg (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K)
  have : (0 : ℚ) < FractionalIdeal.absNorm (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) :=
    lt_of_le_of_ne h2 (Ne.symm h1)
  exact_mod_cast this

theorem exists_elem_bounded_by_places (I : (FractionalIdeal (nonZeroDivisors (𝓞 K)) K)ˣ)
    (f : InfinitePlace K → NNReal)
    (h : (FractionalIdeal.absNorm (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℝ) *
        (minkowski_bound_real K + 1) ≤ (convexBodyLTFactor K : ℝ) * ∏ w, (f w : ℝ) ^ w.mult) :
    ∃ a ∈ (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K), a ≠ 0 ∧
      ∀ w : InfinitePlace K, w a < f w := by
  apply exists_ne_zero_mem_ideal_lt
  rw [minkowski_bound_unitary_ideal_scaling, convexBodyLT_volume]
  have hfin : minkowskiBound K 1 = ENNReal.ofReal (minkowski_bound_real K) :=
    (ENNReal.ofReal_toReal (minkowskiBound_lt_top K 1).ne).symm
  have hN := fractional_ideal_abs_norm_pos I
  rw [hfin, ← ENNReal.ofReal_mul hN.le]
  rw [show (convexBodyLTFactor K : ENNReal) * ((∏ w, f w ^ w.mult : NNReal) : ENNReal) =
      ENNReal.ofReal ((convexBodyLTFactor K : ℝ) * ∏ w, (f w : ℝ) ^ w.mult) by
    rw [show (convexBodyLTFactor K : ℝ) * ∏ w, (f w : ℝ) ^ w.mult =
        ((convexBodyLTFactor K * ∏ w, f w ^ w.mult : NNReal) : ℝ) by push_cast; ring,
      ENNReal.ofReal_coe_nnreal]
    simp [ENNReal.coe_mul, convexBodyLTFactor]]
  have hlt : (FractionalIdeal.absNorm (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℝ) *
      minkowski_bound_real K <
      (FractionalIdeal.absNorm (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℝ) *
        (minkowski_bound_real K + 1) := by nlinarith
  rw [ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt' h (lt_of_le_of_lt (by
    have := minkowski_bound_nonneg (K := K); positivity) hlt))]
  exact lt_of_lt_of_le hlt h

theorem exists_elem_weighted_bound (I : (FractionalIdeal (nonZeroDivisors (𝓞 K)) K)ˣ)
    (g : InfinitePlace K → ℝ) (hg : ∀ w, 0 < g w) :
    ∃ a ∈ (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K), a ≠ 0 ∧ ∀ w : InfinitePlace K,
      w a * g w < (minkowski_constant K *
        (FractionalIdeal.absNorm (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℝ) *
          ∏ w, g w ^ w.mult) ^ ((Module.finrank ℚ K : ℝ)⁻¹) := by
  set X := minkowski_constant K *
    (FractionalIdeal.absNorm (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℝ) *
      ∏ w, g w ^ w.mult with hX
  have hN := fractional_ideal_abs_norm_pos I
  have hK := minkowski_constant_pos (K := K)
  have hG : 0 < ∏ w, g w ^ w.mult := Finset.prod_pos (fun w _ => pow_pos (hg w) _)
  have h_pos_x : 0 < X := mul_pos (mul_pos hK hN) hG
  set ρ := X ^ ((Module.finrank ℚ K : ℝ)⁻¹) with h_rho_def_2
  have hρ : 0 < ρ := Real.rpow_pos_of_pos h_pos_x _
  have hd : Module.finrank ℚ K ≠ 0 := Module.finrank_pos.ne'
  have h_rho_cond : ρ ^ Module.finrank ℚ K = X := Real.rpow_inv_natCast_pow h_pos_x.le hd
  have h_nilpotent_3 : (FractionalIdeal.absNorm (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℝ) *
      (minkowski_bound_real K + 1) ≤
      (convexBodyLTFactor K : ℝ) * ∏ w, (((ρ / g w).toNNReal : NNReal) : ℝ) ^ w.mult := by
    have H_product_rule : ∏ w, (((ρ / g w).toNNReal : NNReal) : ℝ) ^ w.mult =
        minkowski_constant K *
          (FractionalIdeal.absNorm (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℝ) := by
      simp_rw [Real.coe_toNNReal _ (div_pos hρ (hg _)).le, div_pow]
      rw [Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq, h_rho_cond, hX]
      field_simp
    rw [H_product_rule]
    apply le_of_eq
    have := convex_body_lt_factor_pos (K := K)
    unfold minkowski_constant
    field_simp
  obtain ⟨a, ha, ha0, hw⟩ := exists_elem_bounded_by_places I (fun w => (ρ / g w).toNNReal) h_nilpotent_3
  refine ⟨a, ha, ha0, fun w => ?_⟩
  have := hw w
  rw [Real.coe_toNNReal _ (div_pos hρ (hg w)).le] at this
  rwa [lt_div_iff₀ (hg w)] at this

theorem exists_elem_bounded_norm (I : (FractionalIdeal (nonZeroDivisors (𝓞 K)) K)ˣ) :
    ∃ a ∈ (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K), a ≠ 0 ∧
      |((Algebra.norm ℚ a : ℚ) : ℝ)| ≤ minkowski_constant K *
        (FractionalIdeal.absNorm (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℝ) := by
  obtain ⟨a, ha, ha0, hw⟩ := exists_elem_weighted_bound I (fun _ => 1) (fun _ => one_pos)
  refine ⟨a, ha, ha0, ?_⟩
  simp only [one_pow, Finset.prod_const_one, mul_one] at hw
  have hN := fractional_ideal_abs_norm_pos I
  have hK := minkowski_constant_pos (K := K)
  have hd : Module.finrank ℚ K ≠ 0 := Module.finrank_pos.ne'
  have h1 : ∏ w : InfinitePlace K, w a ^ w.mult ≤
      ∏ w : InfinitePlace K, ((minkowski_constant K *
        (FractionalIdeal.absNorm (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℝ)) ^
          ((Module.finrank ℚ K : ℝ)⁻¹)) ^ w.mult :=
    Finset.prod_le_prod₀ (fun w _ => pow_nonneg (apply_nonneg w a) _)
      (fun w _ => pow_le_pow_left₀ (apply_nonneg w a) (hw w).le _)
  rw [InfinitePlace.prod_eq_abs_norm, Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq,
    Real.rpow_inv_natCast_pow (mul_pos hK hN).le hd] at h1
  rw [← Rat.cast_abs]
  exact h1

theorem span_finset_mem_iff {n : ℕ} (x : Fin n → K) (z : K) :
    z ∈ FractionalIdeal.spanFinset (𝓞 K) Finset.univ x ↔
      ∃ c : Fin n → 𝓞 K, ∑ i, c i • x i = z := by
  rw [← Submodule.mem_span_range_iff_exists_fun]
  show z ∈ Submodule.span (𝓞 K) (x '' ↑(Finset.univ : Finset (Fin n))) ↔ _
  rw [Finset.coe_univ, Set.image_univ]

theorem span_finset_contains_element {n : ℕ} (x : Fin n → K) (i : Fin n) :
    x i ∈ FractionalIdeal.spanFinset (𝓞 K) Finset.univ x :=
  (span_finset_mem_iff x _).2 ⟨Pi.single i 1, by simp [Pi.single_apply]⟩

theorem span_finset_nonzero {n : ℕ} (x : Fin n → K) (hx : x ≠ 0) :
    FractionalIdeal.spanFinset (𝓞 K) Finset.univ x ≠ 0 := by
  rw [Ne, FractionalIdeal.spanFinset_eq_zero]
  intro h
  exact hx (funext fun i => h i (Finset.mem_univ i))

omit [NumberField K] in
theorem infinite_place_max_positive {n : ℕ} (w : InfinitePlace K) (x : Fin n → K) (hx : x ≠ 0) :
    0 < infinite_place_sup_norm_height_and_lattice_definitions w x := by
  obtain ⟨j, hj⟩ : ∃ j, x j ≠ 0 := Function.ne_iff.mp hx
  exact lt_of_lt_of_le (w.pos_iff.2 hj)
    (le_ciSup (f := fun i => w (x i)) (Set.finite_range _).bddAbove j)

omit [NumberField K] in
theorem infinite_place_max_smul {n : ℕ} (w : InfinitePlace K) (x : Fin n → K) (t : K) :
    infinite_place_sup_norm_height_and_lattice_definitions w (t • x) = w t * infinite_place_sup_norm_height_and_lattice_definitions w x := by
  unfold infinite_place_sup_norm_height_and_lattice_definitions
  rw [Real.mul_iSup_of_nonneg (apply_nonneg _ _)]
  simp only [Pi.smul_apply, smul_eq_mul, map_mul]

theorem finite_place_max_smul {n : ℕ} (v : FinitePlace K) (x : Fin n → K) (t : K) :
    finite_place_sup_norm v (t • x) = v t * finite_place_sup_norm v x := by
  unfold finite_place_sup_norm
  rw [Real.mul_iSup_of_nonneg (apply_nonneg _ _)]
  simp only [Pi.smul_apply, smul_eq_mul, map_mul]

theorem finite_place_max_nonneg_minkowski_bound_3 {n : ℕ} (v : FinitePlace K) (x : Fin n → K) : 0 ≤ finite_place_sup_norm v x :=
  Real.iSup_nonneg (fun _ => apply_nonneg v _)

theorem finite_place_max_ge_component {n : ℕ} (v : FinitePlace K) (x : Fin n → K) (i : Fin n) : v (x i) ≤ finite_place_sup_norm v x :=
  le_ciSup (f := fun i => v (x i)) (Set.finite_range _).bddAbove i

theorem finite_place_ring_int_le_one (v : FinitePlace K) (c : 𝓞 K) : v (algebraMap (𝓞 K) K c) ≤ 1 := by
  rw [← FinitePlace.norm_embedding_eq]
  exact FinitePlace.norm_le_one K v.maximalIdeal c

theorem finite_place_max_ge_linear_comb {n : ℕ} (v : FinitePlace K) (x : Fin n → K) (c : Fin n → 𝓞 K) :
    v (∑ i, c i • x i) ≤ finite_place_sup_norm v x := by
  classical
  have key : ∀ s : Finset (Fin n), v (∑ i ∈ s, c i • x i) ≤ finite_place_sup_norm v x := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [finite_place_max_nonneg_minkowski_bound_3]
    | insert j s hj ih =>
      rw [Finset.sum_insert hj]
      refine le_trans (FinitePlace.add_le v _ _) (max_le ?_ ih)
      rw [Algebra.smul_def, map_mul]
      calc v (algebraMap (𝓞 K) K (c j)) * v (x j) ≤ 1 * v (x j) :=
            mul_le_mul_of_nonneg_right (finite_place_ring_int_le_one v _) (apply_nonneg _ _)
        _ = v (x j) := one_mul _
        _ ≤ finite_place_sup_norm v x := finite_place_max_ge_component v x j
  exact key Finset.univ

theorem finite_place_max_finite_support {n : ℕ} (x : Fin n → K) (hx : x ≠ 0) :
    Function.HasFiniteMulSupport (fun v : FinitePlace K => finite_place_sup_norm v x) := by
  obtain ⟨j, hj⟩ : ∃ j, x j ≠ 0 := Function.ne_iff.mp hx
  have hsub : Function.mulSupport (fun v : FinitePlace K => finite_place_sup_norm v x) ⊆
      ⋃ i : {i : Fin n // x i ≠ 0}, Function.mulSupport (fun v : FinitePlace K => v (x i.1)) := by
    intro v boolean_component_weight
    by_contra hnot
    simp only [Set.mem_iUnion, Function.mem_mulSupport, not_exists, not_not] at hnot
    apply boolean_component_weight
    have h1 : ∀ i, v (x i) ≤ 1 := by
      intro i
      by_cases hi : x i = 0
      · rw [hi, map_zero]; exact zero_le_one
      · exact (hnot ⟨i, hi⟩).le
    apply le_antisymm (Real.iSup_le h1 zero_le_one)
    rw [← hnot ⟨j, hj⟩]
    exact finite_place_max_ge_component v x j
  exact Set.Finite.subset (Set.finite_iUnion (fun i => FinitePlace.hasFiniteMulSupport i.2)) hsub

theorem norm_product_formula_bound {n : ℕ} (x : Fin n → K) (c : Fin n → 𝓞 K)
    (hz : ∑ i, c i • x i ≠ 0) :
    1 ≤ |((Algebra.norm ℚ (∑ i, c i • x i) : ℚ) : ℝ)| * ∏ᶠ v : FinitePlace K, finite_place_sup_norm v x := by
  have hx : x ≠ 0 := by
    rintro rfl
    simp at hz
  have hpf := prod_abs_eq_one hz
  rw [InfinitePlace.prod_eq_abs_norm] at hpf
  rw [← hpf, Rat.cast_abs]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  exact finprod_le_finprod₀ (FinitePlace.hasFiniteMulSupport hz) (fun v => apply_nonneg v _)
    (finite_place_max_finite_support x hx) (fun v => finite_place_max_ge_linear_comb v x c)

theorem exists_scaling_integral_bounded {n : ℕ} (x : Fin n → K) (hx : x ≠ 0) :
    ∃ μ : K, μ ≠ 0 ∧ (∀ i, IsIntegral ℤ (μ * x i)) ∧ (∀ w : InfinitePlace K,
      w μ * infinite_place_sup_norm_height_and_lattice_definitions w x ≤ (minkowski_constant K ^ 2 * height_product_height_and_lattice_definitions x) ^ ((Module.finrank ℚ K : ℝ)⁻¹)) ∧
      0 < height_product_height_and_lattice_definitions x := by
  set a := FractionalIdeal.spanFinset (𝓞 K) Finset.univ x with ha
  have ha0 : a ≠ 0 := span_finset_nonzero x hx
  set property_N : (FractionalIdeal (nonZeroDivisors (𝓞 K)) K)ˣ := Units.mk0 a ha0 with hau
  set commutator_N_a_j : ℝ := (FractionalIdeal.absNorm a : ℝ) with h_comm_norm_def
  have norm_eq_a : 0 < commutator_N_a_j := fractional_ideal_abs_norm_pos property_N
  set P : ℝ := ∏ᶠ v : FinitePlace K, finite_place_sup_norm v x with h_p_def_3
  have hP : 0 ≤ P := finprod_nonneg (fun v => finite_place_max_nonneg_minkowski_bound_3 v x)
  set m : InfinitePlace K → ℝ := fun w => infinite_place_sup_norm_height_and_lattice_definitions w x with h_m_def
  have hm : ∀ w, 0 < m w := fun w => infinite_place_max_positive w x hx
  have hG : 0 < ∏ w, m w ^ w.mult := Finset.prod_pos (fun w _ => pow_pos (hm w) _)
  have hK := minkowski_constant_pos (K := K)
  have h1 : 1 ≤ minkowski_constant K * commutator_N_a_j * P := by
    obtain ⟨z, hz, norm_nonneg_z, h_kappa_in_set⟩ := exists_elem_bounded_norm property_N
    obtain ⟨c, rfl⟩ := (span_finset_mem_iff x z).1 hz
    exact (norm_product_formula_bound x c norm_nonneg_z).trans (mul_le_mul_of_nonneg_right h_kappa_in_set hP)
  have hq_inv : 0 < P := pos_of_mul_pos_right (lt_of_lt_of_le one_pos h1) (mul_pos hK norm_eq_a).le
  have l_maps_to_zero : height_product_height_and_lattice_definitions x = (∏ w, m w ^ w.mult) * P := rfl
  obtain ⟨t, ht, height_of_finite_family_nonneg, h_const_apply⟩ := exists_elem_weighted_bound property_N⁻¹ m hm
  have h_norm_inv_eq_one : (FractionalIdeal.absNorm
      ((property_N⁻¹ : (FractionalIdeal (nonZeroDivisors (𝓞 K)) K)ˣ) :
        FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℝ) = commutator_N_a_j⁻¹ := by
    rw [Units.val_inv_eq_inv_val, map_inv₀, Rat.cast_inv]
    rfl
  rw [h_norm_inv_eq_one] at h_const_apply
  set X := minkowski_constant K * commutator_N_a_j⁻¹ * ∏ w, m w ^ w.mult with hX
  have h_pos_x : 0 < X := mul_pos (mul_pos hK (inv_pos.2 norm_eq_a)) hG
  have h_max_bound_2 : X ≤ minkowski_constant K ^ 2 * height_product_height_and_lattice_definitions x := by
    rw [l_maps_to_zero]
    have hinv : commutator_N_a_j⁻¹ ≤ minkowski_constant K * P := by
      rw [inv_eq_one_div, div_le_iff₀ norm_eq_a]
      calc 1 ≤ minkowski_constant K * commutator_N_a_j * P := h1
        _ = minkowski_constant K * P * commutator_N_a_j := by ring
    calc X = minkowski_constant K * (∏ w, m w ^ w.mult) * commutator_N_a_j⁻¹ := by rw [hX]; ring
      _ ≤ minkowski_constant K * (∏ w, m w ^ w.mult) * (minkowski_constant            K * P) :=
          mul_le_mul_of_nonneg_left hinv (mul_pos hK hG).le
      _ = minkowski_constant K ^ 2 * ((∏ w, m w ^ w.mult) * P) := by ring
  have hint : ∀ i, IsIntegral ℤ (t * x i) := by
    intro i
    have hmem : t * x i ∈ ((property_N⁻¹ : (FractionalIdeal (nonZeroDivisors (𝓞 K)) K)ˣ) :
        FractionalIdeal (nonZeroDivisors (𝓞 K)) K) *
          (property_N : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) :=
      FractionalIdeal.mul_mem_mul ht (span_finset_contains_element x i)
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one] at hmem
    obtain ⟨c, hc⟩ := (FractionalIdeal.mem_one_iff _).1 hmem
    rw [← hc]
    exact RingOfIntegers.isIntegral_coe c
  refine ⟨t, height_of_finite_family_nonneg, hint, fun w => ?_, by rw [l_maps_to_zero]; exact mul_pos hG hq_inv⟩
  exact (h_const_apply w).le.trans (Real.rpow_le_rpow h_pos_x.le h_max_bound_2 (by positivity))

end minkowski_bound

theorem integral_scaling_bound_height_and_lattice_definitions_3 : integral_scaling_bound_height_and_lattice_definitions_2 two_d_plus_two := by
  intro n d K _ _ hd x hx
  subst hd
  obtain ⟨μ, hμ0, hint, hw, hR⟩ := minkowski_bound.exists_scaling_integral_bounded x hx
  set s : ℝ := 1 + Real.log |(discr K : ℝ)| with hs
  set κ := minkowski_bound.minkowski_constant K with kappa_def
  have h_nonneg_expression : 0 < κ := minkowski_bound.minkowski_constant_pos
  have hD1 := minkowski_bound.discriminant_abs_ge_one (K := K)
  have hs0 : 0 ≤ s := by
    have := Real.log_nonneg hD1
    rw [hs]
    linarith
  have h_kappa_2 : κ ≤ Real.exp (((Module.finrank ℚ K : ℝ) + 1) * s) :=
    minkowski_bound.minkowski_constant_exp_bound
  have hC : ((two_d_plus_two (Module.finrank ℚ K) : ℕ) : ℝ) * s =
      ((Module.finrank ℚ K : ℝ) + 1) * s + ((Module.finrank ℚ K : ℝ) + 1) * s := by
    simp only [two_d_plus_two]
    push_cast
    ring
  have h_softplus_cont_diff : κ ^ 2 ≤ Real.exp ((two_d_plus_two (Module.finrank ℚ K) : ℝ) * s) := by
    rw [hC, Real.exp_add, sq]
    exact mul_le_mul h_kappa_2 h_kappa_2 h_nonneg_expression.le (Real.exp_pos _).le
  have fourier_parity : 1 ≤ Real.exp ((two_d_plus_two (Module.finrank ℚ K) : ℝ) * s) :=
    Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) hs0)
  have moller_column_decomposition : (1 : ℝ) ≤ (Module.finrank ℚ K : ℝ) := Nat.one_le_cast.mpr Module.finrank_pos
  refine ⟨μ, hμ0, hint, fun w => ?_, ?_⟩
  · rw [minkowski_bound.infinite_place_max_smul, Real.exp_add]
    have h_obtained_triple : height_product_height_and_lattice_definitions x ^ ((Module.finrank ℚ K : ℝ)⁻¹) = Real.exp (degree_weight_finsupp x) := by
      rw [Real.rpow_def_of_pos hR]
      unfold degree_weight_finsupp
      rw [div_eq_mul_inv]
    have h_step_result_4 : (κ ^ 2) ^ ((Module.finrank ℚ K : ℝ)⁻¹) ≤
        Real.exp ((two_d_plus_two (Module.finrank ℚ K) : ℝ) * s) := by
      calc (κ ^ 2) ^ ((Module.finrank ℚ K : ℝ)⁻¹)
          ≤ (Real.exp ((two_d_plus_two (Module.finrank ℚ K) : ℝ) * s)) ^
              ((Module.finrank ℚ K : ℝ)⁻¹) :=
            Real.rpow_le_rpow (by positivity) h_softplus_cont_diff (by positivity)
        _ ≤ (Real.exp ((two_d_plus_two (Module.finrank ℚ K) : ℝ) * s)) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le fourier_parity (inv_le_one_of_one_le₀ moller_column_decomposition)
        _ = Real.exp ((two_d_plus_two (Module.finrank ℚ K) : ℝ) * s) := Real.rpow_one _
    calc w μ * infinite_place_sup_norm_height_and_lattice_definitions w x ≤ (κ ^ 2 * height_product_height_and_lattice_definitions x) ^ ((Module.finrank ℚ K : ℝ)⁻¹) := hw w
      _ = height_product_height_and_lattice_definitions x ^ ((Module.finrank ℚ K : ℝ)⁻¹) * (κ ^ 2) ^ ((Module.finrank ℚ K : ℝ)⁻¹) := by
          rw [Real.mul_rpow (by positivity) hR.le, mul_comm]
      _ ≤ Real.exp (degree_weight_finsupp x) * Real.exp ((two_d_plus_two (Module.finrank ℚ K) : ℝ) * s) :=
          mul_le_mul (le_of_eq h_obtained_triple) h_step_result_4 (by positivity) (Real.exp_pos _).le
  · have hfin : ∏ᶠ v : FinitePlace K, finite_place_sup_norm v (μ • x) =
        (∏ᶠ v : FinitePlace K, v μ) * ∏ᶠ v : FinitePlace K, finite_place_sup_norm v x := by
      simp_rw [minkowski_bound.finite_place_max_smul]
      exact finprod_mul_distrib (f := fun v : FinitePlace K => v μ)
        (g := fun v : FinitePlace K => finite_place_sup_norm v x) (FinitePlace.hasFiniteMulSupport hμ0)
        (minkowski_bound.finite_place_max_finite_support x hx)
    have hpf := prod_abs_eq_one hμ0
    have h_min_spec : 0 < ∏ w : InfinitePlace K, infinite_place_sup_norm_height_and_lattice_definitions w x ^ w.mult :=
      Finset.prod_pos fun w _ => pow_pos (minkowski_bound.infinite_place_max_positive w x hx) _
    have hP0 : 0 ≤ ∏ᶠ v : FinitePlace K, finite_place_sup_norm v x :=
      finprod_nonneg fun v => minkowski_bound.finite_place_max_nonneg_minkowski_bound_3 v x
    have zero_character_bounded_denominator : 0 ≤ ∏ᶠ v : FinitePlace K, v μ := finprod_nonneg fun v => apply_nonneg v μ
    have height_product_eq : height_product_height_and_lattice_definitions x = (∏ w : InfinitePlace K, infinite_place_sup_norm_height_and_lattice_definitions w x ^ w.mult) *
        ∏ᶠ v : FinitePlace K, finite_place_sup_norm v x := rfl
    have three_n_le_gn : (∏ w : InfinitePlace K, w μ ^ w.mult) * ∏ w : InfinitePlace K, infinite_place_sup_norm_height_and_lattice_definitions w x ^ w.mult ≤
        κ ^ 2 * height_product_height_and_lattice_definitions x := by
      calc (∏ w : InfinitePlace K, w μ ^ w.mult) * ∏ w : InfinitePlace K, infinite_place_sup_norm_height_and_lattice_definitions w x ^ w.mult
          = ∏ w : InfinitePlace K, (w μ * infinite_place_sup_norm_height_and_lattice_definitions w x) ^ w.mult := by
            rw [← Finset.prod_mul_distrib]
            simp_rw [mul_pow]
        _ ≤ ∏ w : InfinitePlace K, ((κ ^ 2 * height_product_height_and_lattice_definitions x) ^ ((Module.finrank ℚ K : ℝ)⁻¹)) ^ w.mult :=
            Finset.prod_le_prod₀
              (fun w _ => pow_nonneg (mul_nonneg (apply_nonneg _ _)
                (minkowski_bound.infinite_place_max_positive w x hx).le) _)
              (fun w _ => pow_le_pow_left₀ (mul_nonneg (apply_nonneg _ _)
                (minkowski_bound.infinite_place_max_positive w x hx).le) (hw w) _)
        _ = κ ^ 2 * height_product_height_and_lattice_definitions x := by
            rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq,
              Real.rpow_inv_natCast_pow (mul_pos (pow_pos h_nonneg_expression 2) hR).le Module.finrank_pos.ne']
    have h_factorial_bound_2 : ∏ w : InfinitePlace K, w μ ^ w.mult ≤ κ ^ 2 * ∏ᶠ v : FinitePlace K, finite_place_sup_norm v x := by
      refine le_of_mul_le_mul_right ?_ h_min_spec
      calc (∏ w : InfinitePlace K, w μ ^ w.mult) * ∏ w : InfinitePlace K, infinite_place_sup_norm_height_and_lattice_definitions w x ^ w.mult
          ≤ κ ^ 2 * height_product_height_and_lattice_definitions x := three_n_le_gn
        _ = κ ^ 2 * (∏ᶠ v : FinitePlace K, finite_place_sup_norm v x) *
            ∏ w : InfinitePlace K, infinite_place_sup_norm_height_and_lattice_definitions w x ^ w.mult := by rw [height_product_eq]; ring
    have hE : Real.exp (-((two_d_plus_two (Module.finrank ℚ K) : ℝ) * s)) * κ ^ 2 ≤ 1 := by
      rw [Real.exp_neg]
      calc (Real.exp ((two_d_plus_two (Module.finrank ℚ K) : ℝ) * s))⁻¹ * κ ^ 2
          ≤ (Real.exp ((two_d_plus_two (Module.finrank ℚ K) : ℝ) * s))⁻¹ *
              Real.exp ((two_d_plus_two (Module.finrank ℚ K) : ℝ) * s) :=
            mul_le_mul_of_nonneg_left h_softplus_cont_diff (inv_nonneg.2 (Real.exp_pos _).le)
        _ = 1 := inv_mul_cancel₀ (Real.exp_pos _).ne'
    rw [hfin]
    calc Real.exp (-((two_d_plus_two (Module.finrank ℚ K) : ℝ) * s))
        = Real.exp (-((two_d_plus_two (Module.finrank ℚ K) : ℝ) * s)) *
            ((∏ w : InfinitePlace K, w μ ^ w.mult) * ∏ᶠ v : FinitePlace K, v μ) := by
          rw [hpf, mul_one]
      _ ≤ Real.exp (-((two_d_plus_two (Module.finrank ℚ K) : ℝ) * s)) *
            (κ ^ 2 * (∏ᶠ v : FinitePlace K, finite_place_sup_norm v x) * ∏ᶠ v : FinitePlace K, v μ) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h_factorial_bound_2 zero_character_bounded_denominator) (Real.exp_pos _).le
      _ = (Real.exp (-((two_d_plus_two (Module.finrank ℚ K) : ℝ) * s)) * κ ^ 2) *
            ((∏ᶠ v : FinitePlace K, finite_place_sup_norm v x) * ∏ᶠ v : FinitePlace K, v μ) := by ring
      _ ≤ 1 * ((∏ᶠ v : FinitePlace K, finite_place_sup_norm v x) * ∏ᶠ v : FinitePlace K, v μ) :=
          mul_le_mul_of_nonneg_right hE (mul_nonneg hP0 zero_character_bounded_denominator)
      _ = (∏ᶠ v : FinitePlace K, v μ) * ∏ᶠ v : FinitePlace K, finite_place_sup_norm v x := by ring

end bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
