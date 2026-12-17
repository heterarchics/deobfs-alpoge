module
public import Proofs.height_axioms_bundle

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
open NumberField Matrix

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

private theorem infinite_place_max_nonneg_height_and_lattice_definitions_2 (w : InfinitePlace K) (x : Fin n → K) : 0 ≤ infinite_place_sup_norm_height_and_lattice_definitions w x :=
  Real.iSup_nonneg fun i => apply_nonneg w (x i)

private theorem finite_place_max_nonneg_height_and_lattice_definitions_2 (v : FinitePlace K) (x : Fin n → K) : 0 ≤ finite_place_sup_norm v x :=
  Real.iSup_nonneg fun i => apply_nonneg v (x i)

private theorem infinite_place_component_le_max (w : InfinitePlace K) (x : Fin n → K) (i : Fin n) : w (x i) ≤ infinite_place_sup_norm_height_and_lattice_definitions w x :=
  le_ciSup (Finite.bddAbove_range fun i => w (x i)) i

private theorem finite_place_component_le_max (v : FinitePlace K) (x : Fin n → K) (i : Fin n) : v (x i) ≤ finite_place_sup_norm v x :=
  le_ciSup (Finite.bddAbove_range fun i => v (x i)) i

private theorem infinite_place_max_scalar_mul (w : InfinitePlace K) (x : Fin n → K) (μ : K) :
    infinite_place_sup_norm_height_and_lattice_definitions w (μ • x) = w μ * infinite_place_sup_norm_height_and_lattice_definitions w x := by
  unfold infinite_place_sup_norm_height_and_lattice_definitions
  rw [Real.mul_iSup_of_nonneg (apply_nonneg w μ)]
  simp only [Pi.smul_apply, smul_eq_mul, map_mul]

private theorem finite_place_norm_smul (v : FinitePlace K) (x : Fin n → K) (μ : K) :
    finite_place_sup_norm v (μ • x) = v μ * finite_place_sup_norm v x := by
  unfold finite_place_sup_norm
  rw [Real.mul_iSup_of_nonneg (apply_nonneg v μ)]
  simp only [Pi.smul_apply, smul_eq_mul, map_mul]

private theorem infinite_place_norm_pos (w : InfinitePlace K) {x : Fin n → K} (hx : x ≠ 0) : 0 < infinite_place_sup_norm_height_and_lattice_definitions w x := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  exact lt_of_lt_of_le (InfinitePlace.pos_iff.mpr hi) (infinite_place_component_le_max w x i)

private theorem finite_place_norm_pos_height_and_lattice_definitions (v : FinitePlace K) {x : Fin n → K} (hx : x ≠ 0) : 0 < finite_place_sup_norm v x := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  exact lt_of_lt_of_le (FinitePlace.pos_iff.mpr hi) (finite_place_component_le_max v x i)

private theorem finite_place_max_finite_support {x : Fin n → K} (hx : x ≠ 0) :
    (fun v : FinitePlace K => finite_place_sup_norm v x).HasFiniteMulSupport := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
  have hS : (⋃ i ∈ {i : Fin n | x i ≠ 0},
      Function.mulSupport fun v : FinitePlace K => v (x i)).Finite :=
    Set.Finite.biUnion (Set.toFinite _) fun i hi => FinitePlace.hasFiniteMulSupport hi
  refine hS.subset ?_
  intro v boolean_component_weight
  by_contra h
  simp only [Set.mem_iUnion, Set.mem_setOf_eq, Function.mem_mulSupport, not_exists,
    not_not] at h
  apply boolean_component_weight
  refine le_antisymm (Real.iSup_le (fun i => ?_) zero_le_one) ((h i₀ hi₀).symm.le.trans
    (finite_place_component_le_max v x i₀))
  by_cases hi : x i = 0
  · simp [hi]
  · exact (h i hi).le

private theorem height_pos_height_and_lattice_definitions_2 {x : Fin n → K} (hx : x ≠ 0) : 0 < height_product_height_and_lattice_definitions x := by
  unfold height_product_height_and_lattice_definitions
  refine mul_pos (Finset.prod_pos fun w _ => pow_pos (infinite_place_norm_pos w hx) _) ?_
  exact finprod_induction (fun t : ℝ => 0 < t) zero_lt_one (fun _ _ => mul_pos)
    fun v => finite_place_norm_pos_height_and_lattice_definitions v hx

private theorem height_smul_invariant_height_and_lattice_definitions {x : Fin n → K} {μ : K} (hμ : μ ≠ 0) (hx : x ≠ 0) :
    height_product_height_and_lattice_definitions (μ • x) = height_product_height_and_lattice_definitions x := by
  have hI : ∀ w : InfinitePlace K, infinite_place_sup_norm_height_and_lattice_definitions w (μ • x) = w μ * infinite_place_sup_norm_height_and_lattice_definitions w x := fun w => infinite_place_max_scalar_mul w x μ
  have hF : ∀ v : FinitePlace K, finite_place_sup_norm v (μ • x) = v μ * finite_place_sup_norm v x := fun v => finite_place_norm_smul v x μ
  unfold height_product_height_and_lattice_definitions
  simp_rw [hI, hF, mul_pow, Finset.prod_mul_distrib]
  rw [finprod_mul_distrib (FinitePlace.hasFiniteMulSupport hμ) (finite_place_max_finite_support hx)]
  have hP := prod_abs_eq_one hμ
  calc _ = ((∏ w : InfinitePlace K, w μ ^ w.mult) * ∏ᶠ v : FinitePlace K, v μ) *
        ((∏ w : InfinitePlace K, infinite_place_sup_norm_height_and_lattice_definitions w x ^ w.mult) * ∏ᶠ v : FinitePlace K, finite_place_sup_norm v x) := by ring
    _ = _ := by rw [hP, one_mul]

private theorem max_norm_smul_invariant (x : Fin n → K) {μ : K} (hμ : μ ≠ 0) : degree_weight_finsupp (μ • x) = degree_weight_finsupp x := by
  by_cases hx : x = 0
  · rw [hx, smul_zero]
  · unfold degree_weight_finsupp
    rw [height_smul_invariant_height_and_lattice_definitions hμ hx]

private theorem height_lower_bound_unit_entry (x : Fin n → K) (i₀ : Fin n) (h1 : x i₀ = 1) : 1 ≤ height_product_height_and_lattice_definitions x := by
  unfold height_product_height_and_lattice_definitions
  have hI : ∀ w : InfinitePlace K, 1 ≤ infinite_place_sup_norm_height_and_lattice_definitions w x := fun w => by
    simpa [h1] using infinite_place_component_le_max w x i₀
  have hF : ∀ v : FinitePlace K, 1 ≤ finite_place_sup_norm v x := fun v => by
    simpa [h1] using finite_place_component_le_max v x i₀
  exact one_le_mul_of_one_le_of_one_le
    (Finset.one_le_prod₀ fun w _ => one_le_pow₀ (hI w)) (one_le_finprod hF)

private theorem max_norm_nonneg {x : Fin n → K} (hx : x ≠ 0) : 0 ≤ degree_weight_finsupp x := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
  rw [← max_norm_smul_invariant x (inv_ne_zero hi₀)]
  unfold degree_weight_finsupp
  refine div_nonneg (Real.log_nonneg (height_lower_bound_unit_entry _ i₀ ?_)) (Nat.cast_nonneg _)
  exact inv_mul_cancel₀ hi₀

private theorem max_norm_embedding_le {m : ℕ} (x : Fin n → K) (e : Fin m ↪ Fin n)
    (hy : (fun i => x (e i)) ≠ 0) : degree_weight_finsupp (fun i => x (e i)) ≤ degree_weight_finsupp x := by
  have hx : x ≠ 0 := by
    rintro rfl
    exact hy rfl
  have hI : ∀ w : InfinitePlace K, infinite_place_sup_norm_height_and_lattice_definitions w (fun i => x (e i)) ≤ infinite_place_sup_norm_height_and_lattice_definitions w x := fun w =>
    Real.iSup_le (fun i => infinite_place_component_le_max w x (e i)) (infinite_place_max_nonneg_height_and_lattice_definitions_2 w x)
  have hF : ∀ v : FinitePlace K, finite_place_sup_norm v (fun i => x (e i)) ≤ finite_place_sup_norm v x := fun v =>
    Real.iSup_le (fun i => finite_place_component_le_max v x (e i)) (finite_place_max_nonneg_height_and_lattice_definitions_2 v x)
  have hR : height_product_height_and_lattice_definitions (fun i => x (e i)) ≤ height_product_height_and_lattice_definitions x := by
    unfold height_product_height_and_lattice_definitions
    refine mul_le_mul (Finset.prod_le_prod₀ (fun w _ => pow_nonneg (infinite_place_max_nonneg_height_and_lattice_definitions_2 w _) _)
      fun w _ => pow_le_pow_left₀ (infinite_place_max_nonneg_height_and_lattice_definitions_2 w _) (hI w) _) ?_
      (finprod_nonneg fun v => finite_place_max_nonneg_height_and_lattice_definitions_2 v _)
      (Finset.prod_nonneg fun w _ => pow_nonneg (infinite_place_max_nonneg_height_and_lattice_definitions_2 w x) _)
    exact finprod_le_finprod₀ (finite_place_max_finite_support hy) (fun v => finite_place_max_nonneg_height_and_lattice_definitions_2 v _)
      (finite_place_max_finite_support hx) hF
  unfold degree_weight_finsupp
  exact div_le_div_of_nonneg_right (Real.log_le_log (height_pos_height_and_lattice_definitions_2 hy) hR) (Nat.cast_nonneg _)

private theorem height_bound_by_house_height_and_lattice_definitions {x : Fin n → K} {h : ℝ} (hx : x ≠ 0)
    (hint : ∀ j, IsIntegral ℤ (x j)) (hh : ∀ j, house (x j) ≤ Real.exp h) : degree_weight_finsupp x ≤ h := by
  have hI : ∀ w : InfinitePlace K, infinite_place_sup_norm_height_and_lattice_definitions w x ≤ Real.exp h := fun w =>
    Real.iSup_le (fun i => ((InfinitePlace.norm_embedding_eq w (x i)).symm.le.trans
      (norm_embedding_le_house (x i) w.embedding)).trans (hh i)) (Real.exp_pos h).le
  have hF : ∀ v : FinitePlace K, finite_place_sup_norm v x ≤ 1 := fun v => by
    refine Real.iSup_le (fun i => ?_) zero_le_one
    let a : 𝓞 K := ⟨x i, hint i⟩
    have ha : v (a : K) ≤ 1 := by
      rw [← FinitePlace.norm_embedding_eq]
      exact FinitePlace.norm_le_one K v.maximalIdeal a
    exact ha
  have hd : (0 : ℝ) < (Module.finrank ℚ K : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  have hR : height_product_height_and_lattice_definitions x ≤ Real.exp ((Module.finrank ℚ K : ℝ) * h) := by
    unfold height_product_height_and_lattice_definitions
    have h1 : ∏ᶠ v : FinitePlace K, finite_place_sup_norm v x ≤ 1 :=
      (finprod_induction (fun t : ℝ => 0 ≤ t ∧ t ≤ 1) ⟨zero_le_one, le_rfl⟩
        (fun _ _ ha hb => ⟨mul_nonneg ha.1 hb.1, mul_le_one₀ ha.2 hb.1 hb.2⟩)
        fun v => ⟨finite_place_max_nonneg_height_and_lattice_definitions_2 v x, hF v⟩).2
    have h2 : ∏ w : InfinitePlace K, infinite_place_sup_norm_height_and_lattice_definitions w x ^ w.mult ≤
        ∏ w : InfinitePlace K, Real.exp h ^ w.mult :=
      Finset.prod_le_prod₀ (fun w _ => pow_nonneg (infinite_place_max_nonneg_height_and_lattice_definitions_2 w x) _)
        fun w _ => pow_le_pow_left₀ (infinite_place_max_nonneg_height_and_lattice_definitions_2 w x) (hI w) _
    have h3 : ∏ w : InfinitePlace K, Real.exp h ^ w.mult =
        Real.exp ((Module.finrank ℚ K : ℝ) * h) := by
      rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq, Real.exp_nat_mul]
    calc _ ≤ (∏ w : InfinitePlace K, Real.exp h ^ w.mult) * 1 :=
          mul_le_mul h2 h1 (finprod_nonneg fun v => finite_place_max_nonneg_height_and_lattice_definitions_2 v x)
            (Finset.prod_nonneg fun w _ => pow_nonneg (Real.exp_pos h).le _)
      _ = _ := by rw [mul_one, h3]
  unfold degree_weight_finsupp
  rw [div_le_iff₀ hd]
  have := (Real.log_le_iff_le_exp (height_pos_height_and_lattice_definitions_2 hx)).mpr hR
  linarith

private theorem log_discriminant_nonneg_height_and_lattice_definitions_2 : 0 ≤ Real.log |(discr K : ℝ)| := by
  apply Real.log_nonneg
  have h : (1 : ℤ) ≤ |discr K| := Int.one_le_abs (discr_ne_zero (K := K))
  rw [← Int.cast_abs]
  exact_mod_cast h

private theorem finite_place_product_ge_one (T : Finset (FinitePlace K)) : 1 ≤ product_abs_norms_finite_places T := by
  unfold product_abs_norms_finite_places
  refine Finset.prod_induction _ (fun t : ℝ => 1 ≤ t)
    (fun _ _ ha hb => one_le_mul_of_one_le_of_one_le ha hb) le_rfl ?_
  intro v _
  have h : Ideal.absNorm v.maximalIdeal.asIdeal ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]
    exact v.maximalIdeal.ne_bot
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr h

private theorem lattice_quantity_nonneg (l : Fin n → K) : 0 ≤ height_with_unity_prepended l := by
  unfold height_with_unity_prepended
  refine max_norm_nonneg fun h => ?_
  have h0 := congr_fun h 0
  simp at h0

private theorem height_decomposition_pos {R : ℕ} {L : Fin R → Fin n → K} {T : Finset (FinitePlace K)}
    {h_infinite_place : InfinitePlace K → Fin n → Fin R} {main_upper_bound_expression : FinitePlace K → Fin n → Fin R}
    (hF : pair_nonvanishing_indexed_family L T h_infinite_place main_upper_bound_expression) (b : InfinitePlace K → Fin n → ℝ) {z : Fin n → K} (hz : z ≠ 0) :
    0 < archimedean_height (zeta_function_structure.mk_place_matrix_data L T h_infinite_place main_upper_bound_expression) b z := by
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace K))
  have hu : IsUnit (Matrix.of fun i j => L (h_infinite_place w i) j) :=
    Matrix.linearIndependent_rows_iff_isUnit.mp (hF.1 w)
  have hM : (Matrix.of fun i j => L (h_infinite_place w i) j) *ᵥ z ≠ 0 := fun h =>
    hz (Matrix.mulVec_injective_iff_isUnit.mpr hu (h.trans (Matrix.mulVec_zero _).symm))
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hM
  have hpos : 0 < Real.exp (-b w i) * w (((Matrix.of fun i j => L (h_infinite_place w i) j) *ᵥ z) i) :=
    mul_pos (Real.exp_pos _) (InfinitePlace.pos_iff.mpr hi)
  unfold archimedean_height
  refine lt_of_lt_of_le hpos ?_
  refine le_ciSup_of_le (Finite.bddAbove_range _) w ?_
  exact le_ciSup (Finite.bddAbove_range fun i =>
    Real.exp (-b w i) * w (((zeta_function_structure.mk_place_matrix_data L T h_infinite_place main_upper_bound_expression).inf w *ᵥ z) i)) i

theorem main_result_height_axioms_conjunction : height_axioms_conjunction_height_and_lattice_definitions := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro K _ _ n x μ hμ
    exact max_norm_smul_invariant x hμ
  · intro K _ _ n R L T h_infinite_place main_upper_bound_expression x μ hμ
    have hI : ∀ (w : InfinitePlace K) (i : Fin n),
        w (L (h_infinite_place w i) ⬝ᵥ (μ • x)) / infinite_place_sup_norm_height_and_lattice_definitions w (μ • x) = w (L (h_infinite_place w i) ⬝ᵥ x) / infinite_place_sup_norm_height_and_lattice_definitions w x := by
      intro w i
      rw [infinite_place_max_scalar_mul, dotProduct_smul, smul_eq_mul, map_mul]
      exact mul_div_mul_left _ _ (InfinitePlace.pos_iff.mpr hμ).ne'
    have hF : ∀ (v : FinitePlace K) (i : Fin n),
        v (L (main_upper_bound_expression v i) ⬝ᵥ (μ • x)) / finite_place_sup_norm v (μ • x) = v (L (main_upper_bound_expression v i) ⬝ᵥ x) / finite_place_sup_norm v x := by
      intro v i
      rw [finite_place_norm_smul, dotProduct_smul, smul_eq_mul, map_mul]
      exact mul_div_mul_left _ _ (FinitePlace.pos_iff.mpr hμ).ne'
    unfold lhs
    simp_rw [hI, hF]
  · intro K _ _ n x hx
    exact ⟨height_pos_height_and_lattice_definitions_2 hx, max_norm_nonneg hx⟩
  · intro K _ _ m n x e hy
    exact max_norm_embedding_le x e hy
  · intro K _ _ n x h hx hint hh
    exact height_bound_by_house_height_and_lattice_definitions hx hint hh
  · intro K _ _ n R L r hr
    refine ⟨?_, le_ciSup (Finite.bddAbove_range fun r => height_with_unity_prepended (L r)) r⟩
    have hc : (fun i => (Fin.cons 1 (L r) : Fin (n + 1) → K) (Fin.succEmb n i)) = L r := by
      funext i
      simp
    have := max_norm_embedding_le (Fin.cons 1 (L r) : Fin (n + 1) → K) (Fin.succEmb n)
      (by rw [hc]; exact hr)
    rw [hc] at this
    exact this
  · intro K _ _ n R L T
    have h1 : 0 ≤ Real.log |(discr K : ℝ)| := log_discriminant_nonneg_height_and_lattice_definitions_2
    have h2 : 0 ≤ Real.log (product_abs_norms_finite_places T) := Real.log_nonneg (finite_place_product_ge_one T)
    have h3 : 0 ≤ sup_height_over_rows L := Real.iSup_nonneg fun r => lattice_quantity_nonneg (L r)
    refine ⟨h1, h2, h3, ?_⟩
    unfold place_product_bound
    linarith
  · intro K _ _ n R L T h_infinite_place main_upper_bound_expression hF a b x lam hS
    obtain ⟨hli, cubic_diophantine_bound_for_helper_fn⟩ := hS
    refine ⟨fun k => ?_, fun k k' hk => ?_⟩
    · rw [(cubic_diophantine_bound_for_helper_fn k).2.1]
      exact height_decomposition_pos hF b (hli.ne_zero k)
    · rw [(cubic_diophantine_bound_for_helper_fn k').2.1]
      refine (cubic_diophantine_bound_for_helper_fn k).2.2 (x k') (cubic_diophantine_bound_for_helper_fn k').1 ?_
      exact hli.notMem_span_image (s := {j : Fin n | j.val < k.val}) (Nat.not_lt.mpr hk)

end bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
