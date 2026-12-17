module
public import Proofs.two_times_cube_bound

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
open NumberField Module

variable {F : Type} [Field F] [NumberField F]

private theorem matrix_determinant_norm_bound_height_and_lattice_definitions {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ)
    {x : ℝ} (hx : ∀ i j, ‖A i j‖ ≤ x) :
    ‖A.det‖ ≤ (Fintype.card ι).factorial * x ^ Fintype.card ι := by
  have h0 : ∀ σ : Equiv.Perm ι,
      ‖(Equiv.Perm.sign σ • ∏ i, A (σ i) i : ℂ)‖ ≤ x ^ Fintype.card ι := by
    intro σ
    have hs : ‖(Equiv.Perm.sign σ • ∏ i, A (σ i) i : ℂ)‖ = ∏ i, ‖A (σ i) i‖ := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;>
        simp [h, Units.smul_def, norm_prod]
    rw [hs, ← Finset.card_univ, ← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) (fun i _ => hx _ _)
  calc ‖A.det‖ = ‖∑ σ : Equiv.Perm ι, Equiv.Perm.sign σ • ∏ i, A (σ i) i‖ := by
        rw [Matrix.det_apply]
    _ ≤ ∑ σ : Equiv.Perm ι, ‖(Equiv.Perm.sign σ • ∏ i, A (σ i) i : ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ _σ : Equiv.Perm ι, x ^ Fintype.card ι := Finset.sum_le_sum fun σ _ => h0 σ
    _ = (Fintype.card ι).factorial * x ^ Fintype.card ι := by
        simp [Fintype.card_perm]

private theorem discriminant_divisibility_height_and_lattice_definitions {ι : Type} [Fintype ι] [DecidableEq ι]
    (b : Basis ι ℚ F) (hb : ∀ i, IsIntegral ℤ (b i)) :
    |(discr F : ℚ)| ≤ |Algebra.discr ℚ b| := by
  let e := (integralBasis F).indexEquiv b
  let e_base_sequence := (integralBasis F).reindex e
  let Q : Matrix ι ι ℤ := fun i j =>
    (RingOfIntegers.basis F).repr (⟨b j, hb j⟩ : 𝓞 F) (e.symm i)
  have hP : e_base_sequence.toMatrix b = Q.map (algebraMap ℤ ℚ) := by
    ext i j
    rw [Basis.toMatrix_apply, Basis.repr_reindex_apply, Matrix.map_apply]
    exact integralBasis_repr_apply (K := F) ⟨b j, hb j⟩ (e.symm i)
  have h1 := Algebra.discr_of_matrix_vecMul (A := ℚ) (⇑e_base_sequence) (e_base_sequence.toMatrix b)
  rw [e_base_sequence.toMatrix_map_vecMul b] at h1
  have h2 : Algebra.discr ℚ e_base_sequence = (discr F : ℚ) := by
    rw [coe_discr, Basis.coe_reindex, Algebra.discr_reindex]
  have det_bound_divisibility : (e_base_sequence.toMatrix b).det = (Q.det : ℚ) := by
    rw [hP, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    rfl
  have hQ : Q.det ≠ 0 := by
    intro h0
    apply Algebra.discr_not_zero_of_basis ℚ b
    rw [h1, h2, det_bound_divisibility, h0]
    simp
  rw [h1, h2, det_bound_divisibility]
  have hk : (1 : ℚ) ≤ (Q.det : ℚ) ^ 2 := by
    have h3 : (1 : ℚ) ≤ |(Q.det : ℚ)| := by exact_mod_cast Int.one_le_abs hQ
    nlinarith [sq_abs (Q.det : ℚ), abs_nonneg (Q.det : ℚ)]
  rw [abs_mul, abs_of_nonneg (sq_nonneg (Q.det : ℚ))]
  exact le_mul_of_one_le_left (abs_nonneg _) hk

private theorem basis_discriminant_upper_bound {ι : Type} [Fintype ι] [DecidableEq ι] (b : Basis ι ℚ F)
    {x : ℝ} (hx : ∀ (τ : F →ₐ[ℚ] ℂ) i, ‖τ (b i)‖ ≤ x) :
    |((Algebra.discr ℚ b : ℚ) : ℝ)| ≤ ((Fintype.card ι).factorial * x ^ Fintype.card ι) ^ 2 := by
  have hcard : Fintype.card ι = Fintype.card (F →ₐ[ℚ] ℂ) := by
    rw [AlgHom.card, Module.finrank_eq_card_basis b]
  let e : ι ≃ (F →ₐ[ℚ] ℂ) := Fintype.equivOfCardEq hcard
  have h := Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two ℚ ℂ b e
  have hn : ‖algebraMap ℚ ℂ (Algebra.discr ℚ b)‖ = |((Algebra.discr ℚ b : ℚ) : ℝ)| := by
    rw [eq_ratCast, Complex.norm_ratCast]
  rw [← hn, h, norm_pow]
  gcongr
  exact matrix_determinant_norm_bound_height_and_lattice_definitions _ fun i j => by
    simpa [Algebra.embeddingsMatrixReindex, Algebra.embeddingsMatrix] using hx (e j) i

private def place_conductor_norm (v : FinitePlace F) : ℕ := Ideal.absNorm v.maximalIdeal.asIdeal

private theorem finite_place_residue_norm_gt_one (v : FinitePlace F) : 1 < place_conductor_norm v :=
  NumberField.HeightOneSpectrum.one_lt_absNorm (v := v.maximalIdeal)

private theorem finite_place_residue_norm_gt_one_real (v : FinitePlace F) : 1 < (place_conductor_norm v : ℝ) := by
  exact_mod_cast finite_place_residue_norm_gt_one v

private theorem finite_place_value_is_power_of_residue (v : FinitePlace F) {x : F} (hx : x ≠ 0) :
    ∃ k : ℤ, v x = (place_conductor_norm v : ℝ) ^ k := by
  rw [← FinitePlace.norm_embedding_eq, FinitePlace.norm_embedding',
    WithZeroMulInt.toNNReal_neg_apply _ ((Valuation.ne_zero_iff _).mpr hx)]
  have key : ∀ z : ℤ, (((Ideal.absNorm v.maximalIdeal.asIdeal : NNReal) ^ z : NNReal) : ℝ) =
      (place_conductor_norm v : ℝ) ^ z := fun z => by
    rw [NNReal.coe_zpow, NNReal.coe_natCast]
    rfl
  exact ⟨_, key _⟩

private theorem finite_place_natural_bound (v : FinitePlace F) (m : ℕ) : v (m : F) ≤ 1 := by
  rw [← FinitePlace.norm_embedding_eq, FinitePlace.norm_embedding]
  exact NumberField.HeightOneSpectrum.adicAbv_natCast_le_one (K := F) (v := v.maximalIdeal) m

private theorem finite_place_residue_norm_valuation (v : FinitePlace F) :
    v (place_conductor_norm v : F) ≤ (place_conductor_norm v : ℝ)⁻¹ := by
  have hmem : ((place_conductor_norm v : ℕ) : 𝓞 F) ∈ v.maximalIdeal.asIdeal := Ideal.absNorm_mem _
  have hlt : v (place_conductor_norm v : F) < 1 := by
    have := (FinitePlace.norm_lt_one_iff_mem (K := F) (v := v.maximalIdeal) _).mpr hmem
    rw [FinitePlace.norm_embedding_eq, map_natCast] at this
    exact this
  have hq := finite_place_residue_norm_gt_one_real v
  have kernel_nonzero : (place_conductor_norm v : F) ≠ 0 := Nat.cast_ne_zero.mpr (by have := finite_place_residue_norm_gt_one v; omega)
  obtain ⟨k, hk⟩ := finite_place_value_is_power_of_residue v kernel_nonzero
  rw [hk] at hlt ⊢
  have hk' : k < 0 := by
    by_contra h
    have := one_le_zpow₀ hq.le (not_lt.mp h)
    linarith
  calc (place_conductor_norm v : ℝ) ^ k ≤ (place_conductor_norm v : ℝ) ^ (-1 : ℤ) := zpow_le_zpow_right₀ hq.le (by omega)
    _ = _ := zpow_neg_one _

private theorem bounded_valuation_implies_integral_height_and_lattice_definitions_3 {y : F} (hy : ∀ v : FinitePlace F, v y ≤ 1) :
    IsIntegral ℤ y := by
  obtain ⟨z, rfl⟩ := IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one
    (R := 𝓞 F) (K := F) y fun v => by
      have h := hy (FinitePlace.mk v)
      rw [FinitePlace.mk_apply, FinitePlace.norm_embedding'] at h
      exact (WithZeroMulInt.toNNReal_le_one_iff
        (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal (v := v))).mp (by exact_mod_cast h)
  exact RingOfIntegers.isIntegral_coe z

private theorem sup_valuation_lower_bound (v : FinitePlace F) {n : ℕ} (α : Fin n → F) :
    1 ≤ finite_place_sup_norm v (Fin.cons 1 α : Fin (n + 1) → F) := by
  have := le_ciSup (Set.finite_range fun i => v ((Fin.cons 1 α : Fin (n + 1) → F) i)).bddAbove 0
  simpa [finite_place_sup_norm] using this

private theorem finite_place_max_ge_component (v : FinitePlace F) {n : ℕ} (α : Fin n → F) (i : Fin n) :
    v (α i) ≤ finite_place_sup_norm v (Fin.cons 1 α : Fin (n + 1) → F) := by
  have := le_ciSup (Set.finite_range fun i => v ((Fin.cons 1 α : Fin (n + 1) → F) i)).bddAbove
    i.succ
  simpa [finite_place_sup_norm] using this

private theorem exists_nat_exponent_bound (v : FinitePlace F) (y : ℝ) :
    ∃ e : ℕ, y ≤ (place_conductor_norm v : ℝ) ^ e :=
  (pow_unbounded_of_one_lt y (finite_place_residue_norm_gt_one_real v)).imp fun _ h => h.le

private def minimal_exponent {n : ℕ} (α : Fin n → F) (v : FinitePlace F) : ℕ := by
  classical
  exact Nat.find (exists_nat_exponent_bound v (finite_place_sup_norm v (Fin.cons 1 α : Fin (n + 1) → F)))

private theorem minimal_exponent_upper_bound (v : FinitePlace F) {n : ℕ} (α : Fin n → F) :
    finite_place_sup_norm v (Fin.cons 1 α : Fin (n + 1) → F) ≤ (place_conductor_norm v : ℝ) ^ minimal_exponent α v := by
  unfold minimal_exponent
  exact Nat.find_spec (exists_nat_exponent_bound v _)

private theorem strict_bound_below_minimal_exponent (v : FinitePlace F) {n : ℕ} (α : Fin n → F) {k : ℕ}
    (hk : k < minimal_exponent α v) : (place_conductor_norm v : ℝ) ^ k < finite_place_sup_norm v (Fin.cons 1 α : Fin (n + 1) → F) := by
  unfold minimal_exponent at hk
  exact not_le.mp (Nat.find_min _ hk)

private theorem minimal_exponent_lower_bound (v : FinitePlace F) {n : ℕ} (α : Fin n → F) {k : ℕ}
    (hk : finite_place_sup_norm v (Fin.cons 1 α : Fin (n + 1) → F) ≤ (place_conductor_norm v : ℝ) ^ k) : minimal_exponent α v ≤ k := by
  unfold minimal_exponent
  exact Nat.find_min' _ hk

private theorem minimal_exponent_lower_bound_val (v : FinitePlace F) {n : ℕ} (α : Fin n → F) :
    (place_conductor_norm v : ℝ) ^ minimal_exponent α v ≤ finite_place_sup_norm v (Fin.cons 1 α : Fin (n + 1) → F) := by
  have hq := finite_place_residue_norm_gt_one_real v
  rcases hk : minimal_exponent α v with _ | k
  · simpa using sup_valuation_lower_bound v α
  · have exists_orthogonal_nilpotent_element := strict_bound_below_minimal_exponent v α (k := k) (by omega)
    obtain ⟨j, hj⟩ :=
      exists_eq_ciSup_of_finite (f := fun i => v ((Fin.cons 1 α : Fin (n + 1) → F) i))
    have hj' : finite_place_sup_norm v (Fin.cons 1 α : Fin (n + 1) → F) = v ((Fin.cons 1 α : Fin (n + 1) → F) j) :=
      hj.symm
    rw [hj'] at exists_orthogonal_nilpotent_element ⊢
    have hpos : (Fin.cons 1 α : Fin (n + 1) → F) j ≠ 0 := by
      intro h0
      rw [h0, map_zero] at exists_orthogonal_nilpotent_element
      linarith [pow_pos (by linarith : (0 : ℝ) < place_conductor_norm v) k]
    obtain ⟨z, hz⟩ := finite_place_value_is_power_of_residue v hpos
    rw [hz] at exists_orthogonal_nilpotent_element ⊢
    rw [← zpow_natCast] at exists_orthogonal_nilpotent_element ⊢
    have h_k_lt_z : (k : ℤ) < z := (zpow_lt_zpow_iff_right₀ hq).mp exists_orthogonal_nilpotent_element
    exact zpow_le_zpow_right₀ hq.le (by push_cast; omega)

private theorem finite_support_abs_val {n : ℕ} (α : Fin n → F) :
    (Function.mulSupport fun v : FinitePlace F =>
      finite_place_sup_norm v (Fin.cons 1 α : Fin (n + 1) → F)).Finite := by
  have hfin : (⋃ i : Fin n, {v : FinitePlace F | 1 < v (α i)}).Finite := by
    refine Set.finite_iUnion fun i => ?_
    by_cases h : α i = 0
    · refine Set.Finite.subset Set.finite_empty fun v boolean_component_weight => ?_
      simp only [h, map_zero, Set.mem_ofPred_eq] at boolean_component_weight
      linarith
    · exact Set.Finite.subset (FinitePlace.hasFiniteMulSupport h) fun v boolean_component_weight => ne_of_gt boolean_component_weight
  refine hfin.subset fun v boolean_component_weight => ?_
  have h1 : 1 < finite_place_sup_norm v (Fin.cons 1 α : Fin (n + 1) → F) :=
    lt_of_le_of_ne (sup_valuation_lower_bound v α) (Ne.symm boolean_component_weight)
  obtain ⟨j, hj⟩ :=
    exists_eq_ciSup_of_finite (f := fun i => v ((Fin.cons 1 α : Fin (n + 1) → F) i))
  unfold finite_place_sup_norm at h1
  rw [← hj] at h1
  refine Set.mem_iUnion.mpr ?_
  cases j using Fin.cases with
  | zero => simp at h1
  | succ i => exact ⟨i, by simpa using h1⟩

private def wronskian_denominator {n : ℕ} (α : Fin n → F) : ℕ :=
  ∏ v ∈ (finite_support_abs_val α).toFinset, place_conductor_norm v ^ minimal_exponent α v

private theorem denominator_bound_pos_height_and_lattice_definitions {n : ℕ} (α : Fin n → F) : 0 < wronskian_denominator α :=
  Finset.prod_pos fun v _ => pow_pos (by have := finite_place_residue_norm_gt_one v; omega) _

private theorem denominator_bound_le_prod_abs {n : ℕ} (α : Fin n → F) :
    (wronskian_denominator α : ℝ) ≤ ∏ᶠ v : FinitePlace F, finite_place_sup_norm v (Fin.cons 1 α : Fin (n + 1) → F) := by
  rw [finprod_eq_prod_of_mulSupport_subset _ (s := (finite_support_abs_val α).toFinset)
    (by simp)]
  unfold wronskian_denominator
  push_cast
  exact Finset.prod_le_prod₀ (fun v _ => by positivity) (fun v _ => minimal_exponent_lower_bound_val v α)

private theorem local_bound_times_denom (v : FinitePlace F) {n : ℕ} (α : Fin n → F) :
    v (wronskian_denominator α : F) * (place_conductor_norm v : ℝ) ^ minimal_exponent α v ≤ 1 := by
  classical
  by_cases boolean_component_weight : v ∈ (finite_support_abs_val α).toFinset
  · obtain ⟨c', hc'⟩ : ∃ c' : ℕ, wronskian_denominator α = place_conductor_norm v ^ minimal_exponent α v * c' :=
      ⟨_, by unfold wronskian_denominator; rw [← Finset.mul_prod_erase _ _ boolean_component_weight]⟩
    rw [hc', Nat.cast_mul, Nat.cast_pow, map_mul, map_pow]
    have h1 := finite_place_residue_norm_valuation v
    have h2 := finite_place_natural_bound v c'
    have hq := finite_place_residue_norm_gt_one_real v
    have h0 : 0 ≤ v (place_conductor_norm v : F) := apply_nonneg v _
    calc v (place_conductor_norm v : F) ^ minimal_exponent α v * v (c' : F) * (place_conductor_norm v : ℝ) ^ minimal_exponent α v
        ≤ ((place_conductor_norm v : ℝ)⁻¹) ^ minimal_exponent α v * 1 * (place_conductor_norm v : ℝ) ^ minimal_exponent α v := by
          gcongr
      _ = 1 := by
          rw [mul_one, inv_pow, inv_mul_cancel₀ (by positivity)]
  · have hn : finite_place_sup_norm v (Fin.cons 1 α : Fin (n + 1) → F) = 1 := by
      simpa [Set.Finite.mem_toFinset, Function.mem_mulSupport] using boolean_component_weight
    have he : minimal_exponent α v = 0 := by
      have := minimal_exponent_lower_bound v α (k := 0) (by simp [hn])
      omega
    rw [he, pow_zero, mul_one]
    exact finite_place_natural_bound v _

private theorem denom_mul_alpha_integral {n : ℕ} (α : Fin n → F) (i : Fin n) :
    IsIntegral ℤ ((wronskian_denominator α : F) * α i) := by
  apply bounded_valuation_implies_integral_height_and_lattice_definitions_3
  intro v
  rw [map_mul]
  have h1 := local_bound_times_denom v α
  have h2 : v (α i) ≤ (place_conductor_norm v : ℝ) ^ minimal_exponent α v :=
    (finite_place_max_ge_component v α i).trans (minimal_exponent_upper_bound v α)
  calc v (wronskian_denominator α : F) * v (α i) ≤ v (wronskian_denominator α : F) * (place_conductor_norm v : ℝ) ^ minimal_exponent α v :=
        mul_le_mul_of_nonneg_left h2 (apply_nonneg v _)
    _ ≤ 1 := h1

omit [NumberField F] in
private theorem infinite_place_abs_val_ge_one (w : InfinitePlace F) {n : ℕ} (α : Fin n → F) :
    1 ≤ infinite_place_sup_norm_height_and_lattice_definitions w (Fin.cons 1 α : Fin (n + 1) → F) := by
  have := le_ciSup (Set.finite_range fun i => w ((Fin.cons 1 α : Fin (n + 1) → F) i)).bddAbove 0
  simpa [infinite_place_sup_norm_height_and_lattice_definitions] using this

omit [NumberField F] in
private theorem alpha_le_infinite_place_abs_val (w : InfinitePlace F) {n : ℕ} (α : Fin n → F) (i : Fin n) :
    w (α i) ≤ infinite_place_sup_norm_height_and_lattice_definitions w (Fin.cons 1 α : Fin (n + 1) → F) := by
  have := le_ciSup (Set.finite_range fun i => w ((Fin.cons 1 α : Fin (n + 1) → F) i)).bddAbove
    i.succ
  simpa [infinite_place_sup_norm_height_and_lattice_definitions] using this

private theorem infinite_place_le_prod_pow (w₀ : InfinitePlace F) {n : ℕ} (α : Fin n → F) :
    infinite_place_sup_norm_height_and_lattice_definitions w₀ (Fin.cons 1 α : Fin (n + 1) → F) ≤
      ∏ w : InfinitePlace F, infinite_place_sup_norm_height_and_lattice_definitions w (Fin.cons 1 α : Fin (n + 1) → F) ^ w.mult := by
  classical
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ w₀)]
  have h1 : (1 : ℝ) ≤ ∏ w ∈ Finset.univ.erase w₀,
      infinite_place_sup_norm_height_and_lattice_definitions w (Fin.cons 1 α : Fin (n + 1) → F) ^ w.mult := by
    calc (1 : ℝ) = ∏ _w ∈ Finset.univ.erase w₀, (1 : ℝ) := by simp
      _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => zero_le_one)
          (fun w _ => one_le_pow₀ (infinite_place_abs_val_ge_one w α))
  have h0 := infinite_place_abs_val_ge_one w₀ α
  calc infinite_place_sup_norm_height_and_lattice_definitions w₀ (Fin.cons 1 α : Fin (n + 1) → F)
      ≤ infinite_place_sup_norm_height_and_lattice_definitions w₀ (Fin.cons 1 α : Fin (n + 1) → F) ^ w₀.mult :=
        le_self_pow₀ h0 InfinitePlace.mult_ne_zero
    _ ≤ _ := le_mul_of_one_le_right (zero_le_one.trans (one_le_pow₀ h0)) h1

private theorem adelic_product_at_least_one {n : ℕ} (α : Fin n → F) :
    1 ≤ ∏ w : InfinitePlace F, infinite_place_sup_norm_height_and_lattice_definitions w (Fin.cons 1 α : Fin (n + 1) → F) ^ w.mult :=
  calc (1 : ℝ) = ∏ _w : InfinitePlace F, (1 : ℝ) := by simp
    _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => zero_le_one) (fun w _ => one_le_pow₀ (infinite_place_abs_val_ge_one w α))

private theorem house_bound_via_infinite_place (τ : F →ₐ[ℚ] ℂ) {n : ℕ} (α : Fin n → F) :
    (wronskian_denominator α : ℝ) * infinite_place_sup_norm_height_and_lattice_definitions (InfinitePlace.mk τ.toRingHom) (Fin.cons 1 α : Fin (n + 1) → F) ≤
      height_product_height_and_lattice_definitions (Fin.cons 1 α : Fin (n + 1) → F) := by
  unfold height_product_height_and_lattice_definitions
  rw [mul_comm]
  exact mul_le_mul (infinite_place_le_prod_pow _ α) (denominator_bound_le_prod_abs α) (Nat.cast_nonneg _)
    (zero_le_one.trans (adelic_product_at_least_one α))

private theorem mahler_measure_ge_one {n : ℕ} (α : Fin n → F) :
    1 ≤ height_product_height_and_lattice_definitions (Fin.cons 1 α : Fin (n + 1) → F) := by
  unfold height_product_height_and_lattice_definitions
  have h1 := adelic_product_at_least_one α
  have h2 : (1 : ℝ) ≤ ∏ᶠ v : FinitePlace F, finite_place_sup_norm v (Fin.cons 1 α : Fin (n + 1) → F) :=
    le_trans (Nat.one_le_cast.mpr (denominator_bound_pos_height_and_lattice_definitions α)) (denominator_bound_le_prod_abs α)
  nlinarith

private def products_of_at_most_k {n : ℕ} (α : Fin n → F) (k : ℕ) : Set F :=
  {x | ∃ l : List (Fin n), l.length ≤ k ∧ x = (l.map α).prod}

private theorem norm_of_product_bounded_by_mahler_measure (τ : F →ₐ[ℚ] ℂ) {n : ℕ} (α : Fin n → F) (l : List (Fin n)) :
    ‖τ (l.map α).prod‖ ≤
      infinite_place_sup_norm_height_and_lattice_definitions (InfinitePlace.mk τ.toRingHom) (Fin.cons 1 α : Fin (n + 1) → F) ^ l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons, map_mul, norm_mul, List.length_cons, pow_succ']
    have ha : ‖τ (α a)‖ ≤ infinite_place_sup_norm_height_and_lattice_definitions (InfinitePlace.mk τ.toRingHom) (Fin.cons 1 α : Fin (n + 1) → F) :=
      calc ‖τ (α a)‖ = (InfinitePlace.mk τ.toRingHom) (α a) := by rw [InfinitePlace.apply]; rfl
        _ ≤ _ := alpha_le_infinite_place_abs_val _ α a
    exact mul_le_mul ha ih (norm_nonneg _) (zero_le_one.trans (infinite_place_abs_val_ge_one _ α))

private theorem scaled_product_is_integral {n : ℕ} (α : Fin n → F) (l : List (Fin n)) :
    IsIntegral ℤ ((wronskian_denominator α : F) ^ l.length * (l.map α).prod) := by
  induction l with
  | nil => simpa using isIntegral_one
  | cons a l ih =>
    have h : (wronskian_denominator α : F) ^ (a :: l).length * ((a :: l).map α).prod =
        ((wronskian_denominator α : F) * α a) * ((wronskian_denominator α : F) ^ l.length * (l.map α).prod) := by
      simp only [List.length_cons, List.map_cons, List.prod_cons, pow_succ]
      ring
    rw [h]
    exact (denom_mul_alpha_integral α a).mul ih

private theorem products_span_when_adjoin_top {n : ℕ} (α : Fin n → F)
    (hα : Algebra.adjoin ℚ (Set.range α) = ⊤) :
    Submodule.span ℚ (products_of_at_most_k α (Module.finrank ℚ F - 1)) = ⊤ := by
  set W : ℕ → Submodule ℚ F := fun k => Submodule.span ℚ (products_of_at_most_k α k) with hW
  have hmono : ∀ k, W k ≤ W (k + 1) := fun k =>
    Submodule.span_mono fun x ⟨l, hl, hx⟩ => ⟨l, by omega, hx⟩
  have house_one_le_one_house_function_and_theta_polynomials : ∀ k, (1 : F) ∈ W k := fun k => Submodule.subset_span ⟨[], by simp, by simp⟩
  have hmul : ∀ k i, ∀ x ∈ W k, α i * x ∈ W (k + 1) := by
    intro k i x hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨l, hl, rfl⟩ := hy
      exact Submodule.subset_span ⟨i :: l, by simp; omega, by simp⟩
    | zero => simp
    | add y z _ _ hy hz => rw [mul_add]; exact add_mem hy hz
    | smul r y _ hy => rw [mul_smul_comm]; exact Submodule.smul_mem _ r hy
  have h_patch : ∀ k, W (k + 1) = W k → W k = ⊤ := by
    intro k hk
    have key : ∀ y ∈ Algebra.adjoin ℚ (Set.range α), ∀ x ∈ W k, y * x ∈ W k := by
      intro y hy
      induction hy using Algebra.adjoin_induction with
      | mem y hy =>
        obtain ⟨i, rfl⟩ := hy
        intro x hx
        rw [← hk]
        exact hmul k i x hx
      | algebraMap r =>
        intro x hx
        rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
        exact Submodule.smul_mem _ r hx
      | add y z _ _ hy hz =>
        intro x hx
        rw [add_mul]
        exact add_mem (hy x hx) (hz x hx)
      | mul y z _ _ hy hz =>
        intro x hx
        rw [mul_assoc]
        exact hy _ (hz x hx)
    rw [eq_top_iff]
    intro y _
    have hy : y ∈ Algebra.adjoin ℚ (Set.range α) := hα ▸ Algebra.mem_top
    simpa using key y hy 1 (house_one_le_one_house_function_and_theta_polynomials k)
  have hrank : ∀ k, W k = ⊤ ∨ k + 1 ≤ Module.finrank ℚ (W k) := by
    intro k
    induction k with
    | zero =>
      right
      have kernel_nonzero : W 0 ≠ ⊥ := (Submodule.ne_bot_iff _).mpr ⟨1, house_one_le_one_house_function_and_theta_polynomials 0, one_ne_zero⟩
      have : Module.finrank ℚ (W 0) ≠ 0 := fun h => kernel_nonzero (Submodule.finrank_eq_zero.mp h)
      omega
    | succ k ih =>
      by_cases htop : W k = ⊤
      · left
        exact top_le_iff.mp (htop ▸ hmono k)
      rcases ih with h | h
      · exact absurd h htop
      by_cases heq : W (k + 1) = W k
      · exact absurd (h_patch k heq) htop
      right
      have hlt : W k < W (k + 1) := lt_of_le_of_ne (hmono k) (Ne.symm heq)
      have := Submodule.finrank_lt_finrank_of_lt hlt
      omega
  have hd : 0 < Module.finrank ℚ F := Module.finrank_pos
  rcases hrank (Module.finrank ℚ F - 1) with h | h
  · exact h
  · apply Submodule.eq_top_of_finrank_eq
    have h1 := Submodule.finrank_le (W (Module.finrank ℚ F - 1))
    have h2 : Module.finrank ℚ F - 1 + 1 = Module.finrank ℚ F := Nat.sub_add_cancel hd
    refine le_antisymm h1 ?_
    calc Module.finrank ℚ F = Module.finrank ℚ F - 1 + 1 := h2.symm
      _ ≤ _ := h

theorem uniform_discriminant_bound_height_and_lattice_definitions_2 : uniform_discriminant_bound_height_and_lattice_definitions_3 two_times_cube := by
  intro n d F _ _ hd α hα
  classical
  have moller_character_formula : 0 < d := hd ▸ Module.finrank_pos
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
  have hadj : Algebra.adjoin ℚ (Set.range α) = ⊤ := by
    rw [← IntermediateField.adjoin_toSubalgebra_of_isAlgebraic
      (fun x _ => Algebra.IsAlgebraic.isAlgebraic x), hα, IntermediateField.top_toSubalgebra]
  have m_zero_bound : Submodule.span ℚ (products_of_at_most_k α m) = ⊤ := by
    have := products_span_when_adjoin_top α hadj
    rwa [hd, Nat.add_sub_cancel] at this
  obtain ⟨s, hs, h_deformation, hli⟩ := exists_linearIndependent ℚ (products_of_at_most_k α m)
  have h_b_prime : ⊤ ≤ Submodule.span ℚ (Set.range ((↑) : s → F)) := by
    rw [Subtype.range_coe, h_deformation, m_zero_bound]
  let B := Basis.mk hli h_b_prime
  haveI : Fintype s := @Fintype.ofFinite _ (Module.Finite.finite_basis B)
  have hcard : Fintype.card s = m + 1 := by rw [← hd, Module.finrank_eq_card_basis B]
  have hc : ((wronskian_denominator α : ℚ)) ^ m ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (denominator_bound_pos_height_and_lattice_definitions α).ne')
  let B' := B.isUnitSMul (w := fun _ => (wronskian_denominator α : ℚ) ^ m) (fun _ => hc.isUnit)
  have hB' : ∀ i, B' i = (wronskian_denominator α : F) ^ m * (i : F) := by
    intro i
    simp [B', B, Basis.isUnitSMul_apply, Basis.mk_apply, Algebra.smul_def]
  have hint : ∀ i, IsIntegral ℤ (B' i) := by
    intro i
    rw [hB']
    obtain ⟨l, hl, hx⟩ := hs i.2
    rw [hx, show m = (m - l.length) + l.length by omega, pow_add, mul_assoc]
    exact ((isIntegral_natCast _).pow _).mul (scaled_product_is_integral α l)
  set H := height_product_height_and_lattice_definitions (Fin.cons 1 α : Fin (n + 1) → F) with h_height_def_2
  have hH : 1 ≤ H := mahler_measure_ge_one α
  have h_j_bound_2 : ∀ (τ : F →ₐ[ℚ] ℂ) i, ‖τ (B' i)‖ ≤ H ^ m := by
    intro τ i
    rw [hB']
    obtain ⟨l, hl, hx⟩ := hs i.2
    rw [hx, map_mul, map_pow, map_natCast, norm_mul, norm_pow, Complex.norm_natCast]
    have hR := infinite_place_abs_val_ge_one (InfinitePlace.mk τ.toRingHom) α
    calc (wronskian_denominator α : ℝ) ^ m * ‖τ (l.map α).prod‖
        ≤ (wronskian_denominator α : ℝ) ^ m *
            infinite_place_sup_norm_height_and_lattice_definitions (InfinitePlace.mk τ.toRingHom) (Fin.cons 1 α : Fin (n + 1) → F) ^ m := by
          gcongr
          exact (norm_of_product_bounded_by_mahler_measure τ α l).trans (pow_le_pow_right₀ hR hl)
      _ = ((wronskian_denominator α : ℝ) *
            infinite_place_sup_norm_height_and_lattice_definitions (InfinitePlace.mk τ.toRingHom) (Fin.cons 1 α : Fin (n + 1) → F)) ^ m :=
          (mul_pow _ _ _).symm
      _ ≤ H ^ m := pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans hR))
          (house_bound_via_infinite_place τ α) m
  have h1 := discriminant_divisibility_height_and_lattice_definitions B' hint
  have h2 := basis_discriminant_upper_bound B' h_j_bound_2
  rw [hcard] at h2
  have hD : (0 : ℝ) < |(discr F : ℝ)| := abs_pos.mpr (by exact_mod_cast discr_ne_zero F)
  have h3 : |(discr F : ℝ)| ≤ (((m + 1).factorial : ℝ) * (H ^ m) ^ (m + 1)) ^ 2 := by
    have h4 := h1
    rw [← Rat.cast_le (K := ℝ)] at h4
    push_cast at h4
    exact h4.trans h2
  have h_alg_indep_apply : 0 < H := zero_lt_one.trans_le hH
  have nonvanishing_log_representation : Real.log |(discr F : ℝ)| ≤
      2 * (Real.log ((m + 1).factorial : ℝ) + ((m + 1 : ℝ) * m) * Real.log H) := by
    calc Real.log |(discr F : ℝ)|
        ≤ Real.log ((((m + 1).factorial : ℝ) * (H ^ m) ^ (m + 1)) ^ 2) := Real.log_le_log hD h3
      _ = _ := by
        rw [Real.log_pow, Real.log_mul (by positivity) (pow_pos (pow_pos h_alg_indep_apply _) _).ne',
          Real.log_pow, Real.log_pow]
        push_cast
        ring
  have hL : 0 ≤ Real.log H := Real.log_nonneg hH
  have hfac : Real.log ((m + 1).factorial : ℝ) ≤ (m + 1 : ℝ) * m := by
    have h4 : ((m + 1).factorial : ℝ) ≤ ((m + 1 : ℕ) : ℝ) ^ (m + 1) := by
      exact_mod_cast Nat.factorial_le_pow (m + 1)
    have h5 : Real.log ((m + 1).factorial : ℝ) ≤ ((m + 1 : ℕ) : ℝ) * Real.log ((m + 1 : ℕ) : ℝ) := by
      rw [← Real.log_pow]
      exact Real.log_le_log (by positivity) h4
    have reduction_coordinate_height_dichotomy : Real.log ((m + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by
      have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < ((m + 1 : ℕ) : ℝ))
      push_cast at this ⊢
      linarith
    push_cast at h5 reduction_coordinate_height_dichotomy ⊢
    have hm : (0 : ℝ) ≤ m + 1 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left reduction_coordinate_height_dichotomy hm]
  have hh : height_with_unity_prepended α = Real.log H / (m + 1 : ℝ) := by
    simp only [height_with_unity_prepended, degree_weight_finsupp, hd, h_height_def_2]
    push_cast
    rfl
  rw [hh]
  unfold two_times_cube
  push_cast
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have v_le_bound_expr : (2 : ℝ) * (m + 1) ^ 3 * (1 + Real.log H / (m + 1)) =
      2 * (m + 1) ^ 3 + 2 * (m + 1) ^ 2 * Real.log H := by
    field_simp
  rw [v_le_bound_expr]
  have hA : ((m + 1 : ℝ) * m) * Real.log H ≤ (m + 1) ^ 2 * Real.log H :=
    mul_le_mul_of_nonneg_right (by nlinarith) hL
  have hB : (m + 1 : ℝ) * m ≤ (m + 1) ^ 3 := by nlinarith
  linarith

end bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
