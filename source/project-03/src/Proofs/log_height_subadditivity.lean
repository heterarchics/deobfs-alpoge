module

public import Proofs.root_of_unity_height_approx
public import Proofs.height_normalization

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
open NumberField

variable {K : Type} [Field K] [NumberField K]

private lemma finrank_K_positive : (0 : ℝ) < (Module.finrank ℚ K : ℝ) := by
  exact_mod_cast Module.finrank_pos

private lemma eq_logHeight_times_finrank (x : K) :
    (Module.finrank ℚ K : ℝ) * log_height_single_element x = Height.logHeight₁ x := by
  have hd := (finrank_K_positive (K := K)).ne'
  rw [height_normalization_conjecture_theorem.1 K x]
  field_simp

private lemma log_n_le_n_log2 (n : ℕ) : Real.log n ≤ n * Real.log 2 := by
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · simp [h0]
  · rw [← Real.log_pow]
    exact Real.log_le_log (by exact_mod_cast h0) (by exact_mod_cast (Nat.lt_two_pow_self).le)

private lemma sum_bound_height_and_lattice_definitions (ι : Type) (S : Finset ι) (x : ι → K) :
    log_height_single_element (∑ i ∈ S, x i) ≤ ∑ i ∈ S, log_height_single_element (x i) + S.card * Real.log 2 := by
  have hd := finrank_K_positive (K := K)
  have h := Height.logHeight₁_sum_le S x
  rw [totalWeight_eq_finrank K] at h
  refine le_of_mul_le_mul_left ?_ hd
  rw [eq_logHeight_times_finrank]
  calc Height.logHeight₁ (∑ i ∈ S, x i)
      ≤ (Module.finrank ℚ K : ℝ) * Real.log S.card + ∑ i ∈ S, Height.logHeight₁ (x i) := h
    _ = (Module.finrank ℚ K : ℝ) * (Real.log S.card + ∑ i ∈ S, log_height_single_element (x i)) := by
        simp_rw [← eq_logHeight_times_finrank, mul_add, Finset.mul_sum]
    _ ≤ _ := by
        have := log_n_le_n_log2 S.card
        exact mul_le_mul_of_nonneg_left (by linarith) hd.le

private lemma log_subadditive_finset_prod (ι : Type) (S : Finset ι) (x : ι → K) :
    log_height_single_element (∏ i ∈ S, x i) ≤ ∑ i ∈ S, log_height_single_element (x i) := by
  refine le_of_mul_le_mul_left ?_ (finrank_K_positive (K := K))
  rw [eq_logHeight_times_finrank, Finset.mul_sum]
  simp_rw [eq_logHeight_times_finrank]
  exact Height.logHeight₁_prod_le S x

private lemma log_absval_nonneg (x : K) : 0 ≤ log_height_single_element x := by
  rw [height_normalization_conjecture_theorem.1 K x]
  exact div_nonneg (Height.zero_le_logHeight₁ x) (finrank_K_positive (K := K)).le

private lemma finite_place_int_le_one_integral_point_heights (v : FinitePlace K) (z : ℤ) : v (z : K) ≤ 1 := by
  rw [← FinitePlace.mk_maximalIdeal v, FinitePlace.mk_apply, map_intCast]
  exact IsUltrametricDist.norm_intCast_le_one _ z

private lemma log_absval_int_bound (z : ℤ) : log_height_single_element (z : K) ≤ Real.log (|(z : ℝ)| + 1) := by
  have hd := finrank_K_positive (K := K)
  have hfin : ∑ᶠ v : FinitePlace K, Real.posLog (v (z : K)) = 0 := by
    refine finsum_eq_zero_of_forall_eq_zero fun v => ?_
    rw [Real.posLog_eq_zero_iff, abs_of_nonneg (apply_nonneg v _)]
    exact finite_place_int_le_one_integral_point_heights v z
  have hinf : ∀ w : InfinitePlace K, w (z : K) = |(z : ℝ)| := fun w => by
    rw [InfinitePlace.map_intCast, Int.norm_eq_abs]
  refine le_of_mul_le_mul_left ?_ hd
  rw [eq_logHeight_times_finrank, logHeight₁_eq, hfin, add_zero]
  simp_rw [hinf]
  rw [← Finset.sum_mul, ← Nat.cast_sum, InfinitePlace.sum_mult_eq]
  refine mul_le_mul_of_nonneg_left ?_ hd.le
  rw [add_comm]
  exact Real.posLog_le_log_one_add (abs_nonneg _)

private lemma ring_hom_bijective (τ : K →+* K) : Function.Bijective τ :=
  Algebra.IsAlgebraic.algHom_bijective τ.toRatAlgHom

omit [NumberField K] in
private lemma comap_comap_eq_id (e : K ≃+* K) (w : InfinitePlace K) :
    (w.comap (e : K →+* K)).comap (e.symm : K →+* K) = w := by
  ext x
  simp

omit [NumberField K] in
private lemma comap_comap_eq_id_rev (e : K ≃+* K) (w : InfinitePlace K) :
    (w.comap (e.symm : K →+* K)).comap (e : K →+* K) = w := by
  ext x
  simp

private def infinite_place_equiv (e : K ≃+* K) : InfinitePlace K ≃ InfinitePlace K where
  toFun w := w.comap (e : K →+* K)
  invFun w := w.comap (e.symm : K →+* K)
  left_inv w := comap_comap_eq_id e w
  right_inv w := comap_comap_eq_id_rev e w

omit [NumberField K] in
private lemma comap_mult_invariant (e : K ≃+* K) (w : InfinitePlace K) :
    (w.comap (e : K →+* K)).mult = w.mult := by
  refine le_antisymm (InfinitePlace.mult_comap_le _ w) ?_
  calc w.mult = ((w.comap (e : K →+* K)).comap (e.symm : K →+* K)).mult := by
        rw [comap_comap_eq_id]
    _ ≤ _ := InfinitePlace.mult_comap_le _ _

private lemma abs_norm_ideal_equiv_invariant (e : 𝓞 K ≃+* 𝓞 K) (I : Ideal (𝓞 K)) :
    (I.map e).absNorm = I.absNorm := by
  rw [Ideal.absNorm_apply, Ideal.absNorm_apply, Submodule.cardQuot_apply,
    Submodule.cardQuot_apply]
  exact Nat.card_congr (Ideal.quotientEquiv I (I.map e) e rfl).toEquiv.symm

private lemma mul_height_product_formula (y : Fin 2 → 𝓞 K) (hy : y ≠ 0) :
    Height.mulHeight (fun i => (y i : K)) * ((Ideal.span (Set.range y)).absNorm : ℝ) =
      ∏ w : InfinitePlace K, (⨆ i, w (y i)) ^ w.mult := by
  have hy' : (fun i => (y i : K)) ≠ 0 := fun h =>
    hy (funext fun i => by simpa using congrFun h i)
  rw [mulHeight_eq hy', mul_assoc, mul_comm (∏ᶠ _ : FinitePlace K, _),
    absNorm_mul_finprod_finitePlace_eq_one hy, mul_one]

private lemma mul_height_one_equiv_invariant (e : K ≃+* K) (x : K) :
    Height.mulHeight₁ (e x) = Height.mulHeight₁ x := by
  obtain ⟨n, hn, a, ha, -⟩ := exists_nat_ne_zero_exists_integer_mul_eq_and_absNorm_span_eq_pow x
  set e_maps_into_O := RingOfIntegers.mapRingEquiv e with h_derivation_2
  set y : Fin 2 → 𝓞 K := ![a, (n : 𝓞 K)] with h_y_def_2
  have n_cast_ne_zero : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have y_hyp : (fun i => (y i : K)) = (n : K) • ![x, 1] := by
    ext i
    fin_cases i <;> simp [y, ha]
  have z_in_closed_ball : (fun i => ((e_maps_into_O (y i) : 𝓞 K) : K)) = (n : K) • ![e x, 1] := by
    ext i
    fin_cases i <;> simp [y, e_maps_into_O, RingOfIntegers.mapRingEquiv_apply, ← ha]
  have hy : y ≠ 0 := fun h => n_cast_ne_zero (by simpa [y] using congrArg (fun f => ((f 1 : 𝓞 K) : K)) h)
  have hz : (fun i => e_maps_into_O (y i)) ≠ 0 := fun h =>
    n_cast_ne_zero (by simpa [y, e_maps_into_O, RingOfIntegers.mapRingEquiv_apply] using
                    congrArg   (fun f => ((f 1 : 𝓞 K) : K)) h)
  have hN : ((Ideal.span (Set.range y)).absNorm : ℝ) ≠ 0 :=
    left_ne_zero_of_mul_eq_one (absNorm_mul_finprod_finitePlace_eq_one hy)
  have h_deformation : Ideal.span (Set.range fun i => e_maps_into_O (y i)) = (Ideal.span (Set.range y)).map e_maps_into_O := by
    rw [Ideal.map_span, ← Set.range_comp]
    rfl
  rw [Height.mulHeight₁_eq_mulHeight, Height.mulHeight₁_eq_mulHeight,
    ← Height.mulHeight_smul_eq_mulHeight ![e x, 1] n_cast_ne_zero,
    ← Height.mulHeight_smul_eq_mulHeight ![x, 1] n_cast_ne_zero, ← y_hyp, ← z_in_closed_ball]
  refine mul_right_cancel₀ hN ?_
  rw [mul_height_product_formula y hy, ← abs_norm_ideal_equiv_invariant e_maps_into_O, ← h_deformation,
    mul_height_product_formula _ hz]
  refine Fintype.prod_equiv (infinite_place_equiv e) _ _ fun w => ?_
  simp [infinite_place_equiv, comap_mult_invariant, e_maps_into_O, RingOfIntegers.mapRingEquiv_apply]

private lemma log_absval_ring_hom_invariant (τ : K →+* K) (x : K) : log_height_single_element (τ x) = log_height_single_element x := by
  set e := RingEquiv.ofBijective τ (ring_hom_bijective τ)
  have hτ : τ x = e x := rfl
  rw [hτ, height_normalization_conjecture_theorem.1 K, height_normalization_conjecture_theorem.1 K x, Height.logHeight₁_eq_log_mulHeight₁,
    Height.logHeight₁_eq_log_mulHeight₁, mul_height_one_equiv_invariant]

private lemma embedding_norm_bound (σ : K →+* ℂ) (x : K) :
    ‖σ x‖ ≤ Real.exp (Module.finrank ℚ K * log_height_single_element x) := by
  rw [eq_logHeight_times_finrank, logHeight₁_eq]
  set w := InfinitePlace.mk σ
  have hw : w x = ‖σ x‖ := InfinitePlace.apply σ x
  have h1 : Real.posLog (w x) ≤ ∑ v : InfinitePlace K, (v.mult : ℝ) * Real.posLog (v x) := by
    calc Real.posLog (w x) ≤ (w.mult : ℝ) * Real.posLog (w x) :=
          le_mul_of_one_le_left Real.posLog_nonneg InfinitePlace.one_le_mult
      _ ≤ _ := Finset.single_le_sum
          (f := fun v : InfinitePlace K => (v.mult : ℝ) * Real.posLog (v x))
          (fun v _ => mul_nonneg (Nat.cast_nonneg _) Real.posLog_nonneg) (Finset.mem_univ w)
  have h2 : 0 ≤ ∑ᶠ v : FinitePlace K, Real.posLog (v x) :=
    finsum_nonneg fun _ => Real.posLog_nonneg
  calc ‖σ x‖ ≤ max 1 ‖σ x‖ := le_max_right _ _
    _ = Real.exp (Real.posLog (w x)) := by
        rw [hw, Real.posLog_eq_log_max_one (norm_nonneg _), Real.exp_log (by positivity)]
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith)

theorem height_axioms_height_and_lattice_definitions_2 : height_axioms_height_and_lattice_definitions_3 := fun _ _ _ =>
  ⟨sum_bound_height_and_lattice_definitions, log_subadditive_finset_prod, log_absval_nonneg, log_absval_int_bound,
    log_absval_ring_hom_invariant, embedding_norm_bound⟩

end bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
