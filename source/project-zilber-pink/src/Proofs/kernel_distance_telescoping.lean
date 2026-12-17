module

public import Proofs.kernel_orthogonality_distance_bounds

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace entropy_decomposition_determinant.measure_minkowski_constructions.kernel_distance_bounds
open ultrafilter_growth_data cone_framework inductive_step_and_zeta_orthogonality

variable {R : ultrafilter_growth_data} (W : cone_framework R) {σ : Type} [Fintype σ]

theorem k_bound_squared {Z : σ → indexed_integer_family_abbrev} (h : compatible_family_truncated_gauge_approximation R Z) (o : σ → Fin R.n) {t : σ → ℝ≥0}
    {b : ℝ} (ht : ∀ α, (t α : ℝ) ≤ b) :
    p_adic_norm_formula (W.K Z (indicator_offset_lift o t)) ^ 2 ≤ Fintype.card σ * (b ^ 2 * W.total_scale) := by
  classical
  rw [normed_lattice_class.norm_sq_of_G_eq_j_times_v, kernel_inner_product_formula_indexed_family_kernel W h, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  refine Finset.sum_le_sum fun α _ => ?_
  obtain ⟨z, hz⟩ := h.1 α
  have s : ∑ j : Fin R.n, ∑ j' : Fin R.n, (indicator_offset_lift o t (α, j) : ℝ) * indicator_offset_lift o t (α, j') *
      ((min (j : ℕ) j' + 1) * W.κ) = (t α : ℝ) ^ 2 * ((o α + 1) * W.κ) := by
    simp [indicator_offset_lift, character_existence_on_fiber, Finset.sum_ite_eq', apply_ite, pow_two, mul_assoc]
  rw [s, ← squared_indexed_family_kernel W hz]
  refine (pow_le_pow_left₀ dist_nonneg (bound_indexed_family_kernel W hz _) 2).trans ?_
  rw [mul_pow, Real.sq_sqrt (nonneg_variance_bound W)]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (t α).2 (ht α) 2) (nonneg_variance_bound W)

variable [DecidableEq σ] {𝔖 : Set (ℕ → ℝ)} {P : ℕ → ℕ} {z : σ → ℕ → ℝ} {A C : σ → indexed_integer_family_abbrev}

theorem update_distance_bound_kernel_distance_bounds (hP : ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.holds_for_small_eta i) (hg : W.good_function_structure_probabilistic_independence_bounds 𝔖 P)
    (hz : ∀ α, flat_sequence R 𝔖 (z α)) (o : σ → Fin R.n) (k : σ → ℕ) (h : R.indexed_family_independence A z) {α : σ}
    {X : indexed_integer_family_abbrev} (h' : R.indexed_family_independence (Function.update A α X) z)
    (hc : R.SubmoduleRelation (fun i => P i ^ k α) (A α) X) {δ N : ℝ} (h_delta_nonneg_3 : 0 ≤ δ)
    (hδ : (32 * R.n * k α + 64 * R.n ^ 2) * W.total_scale ≤ δ ^ 2)
    (hN : p_adic_norm_formula (W.K A (indicator_offset_lift o fun α => k α)) ≤ N) :
    dist (W.ν (.fin P) (W.K A (indicator_offset_lift o fun α => k α)))
      (W.ν (.fin P) (W.K (Function.update A α X) (indicator_offset_lift o fun α => k α))) ^ 2 ≤
      8 * δ * N + 4 * δ ^ 2 := by
  have hX := h'.sum_satisfies α
  rw [Function.update_self] at hX
  have hd := (dist_squared_bound_from_pair W (o α) hP hg (hz α) (h.sum_satisfies α) hX (k α) hc).trans hδ
  have := single_update_distance_squared_bound W (fin_seq_membership hP) hg.1 (fun β => sequence_in_set_kernel_distance_bounds (hz β)) α h h'
    (indicator_offset_lift o fun α => k α) (t := k α) (fun _ => rfl)
    ((pow_le_pow_iff_left₀ dist_nonneg h_delta_nonneg_3 two_ne_zero).1 hd)
  nlinarith

theorem telescoping_distance_bound_kernel_distance_bounds_3 {𝔭 : transcendental_witness} (a : σ × Fin R.n → ℝ≥0) {e : ℝ}
    (step : ∀ (s : Finset σ) (α : σ), α ∉ s →
      dist (W.ν 𝔭 (W.K (s.piecewise C A) a)) (W.ν 𝔭 (W.K ((insert α s).piecewise C A) a)) ≤ e) :
    dist (W.ν 𝔭 (W.K A a)) (W.ν 𝔭 (W.K C a)) ≤ Fintype.card σ * e := by
  have key (s : Finset σ) :
      dist (W.ν 𝔭 (W.K A a)) (W.ν 𝔭 (W.K (s.piecewise C A) a)) ≤ s.card * e := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert α s hα ih =>
      rw [Finset.card_insert_of_notMem hα, Nat.cast_succ]
      linarith [dist_triangle (W.ν 𝔭 (W.K A a)) (W.ν 𝔭 (W.K (s.piecewise C A) a))
        (W.ν 𝔭 (W.K ((insert α s).piecewise C A) a)), step s α hα]
  simpa using key Finset.univ

theorem dist_bound_via_exponent_weighted_kernels (hP : ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.holds_for_small_eta i) (hg : W.good_function_structure_probabilistic_independence_bounds 𝔖 P)
    (hz : ∀ α, flat_sequence R 𝔖 (z α)) (o : σ → Fin R.n) (k : σ → ℕ)
    (h : ∀ s : Finset σ, R.indexed_family_independence (s.piecewise C A) z)
    (hc : ∀ α, R.SubmoduleRelation (fun i => P i ^ k α) (A α) (C α)) {b δ e : ℝ} (hk : ∀ α, (k α : ℝ) ≤ b)
    (h_delta_nonneg_3 : 0 ≤ δ) (hδ : (32 * R.n * b + 64 * R.n ^ 2) * W.total_scale ≤ δ ^ 2) (he0 : 0 ≤ e)
    (he : 8 * δ * √(Fintype.card σ * (b ^ 2 * W.total_scale)) + 4 * δ ^ 2 ≤ e ^ 2) :
    dist (W.ν (.fin P) (W.K A (indicator_offset_lift o fun α => k α)))
      (W.ν (.fin P) (W.K C (indicator_offset_lift o fun α => k α))) ≤ Fintype.card σ * e := by
  refine telescoping_distance_bound_kernel_distance_bounds_3 W _ fun s α hα => ?_
  have h' := h (insert α s)
  rw [Finset.piecewise_insert] at h' ⊢
  have hc' : R.SubmoduleRelation (fun i => P i ^ k α) (s.piecewise C A α) (C α) := by
    rw [Finset.piecewise_eq_of_notMem _ _ _ hα]; exact hc α
  have hN := (le_abs_self _).trans (Real.abs_le_sqrt
    (k_bound_squared W (compatible_family_truncated_gauge_approximation.locally_orthogonal_of_pointwise (h s)) o (t := fun α => k α) hk))
  refine (pow_le_pow_iff_left₀ dist_nonneg he0 two_ne_zero).1
    ((update_distance_bound_kernel_distance_bounds W hP hg hz o k (h s) h' hc' h_delta_nonneg_3 ?_ hN).trans he)
  nlinarith [mul_le_mul_of_nonneg_right (hk α) (mul_nonneg R.n.cast_nonneg (nonneg_variance_bound W))]

theorem exists_delta_quadratic_bound (c c' : ℝ) {M η : ℝ} (hM : 0 ≤ M) (hη : 0 < η) :
    ∀ᶠ r : ℕ in atTop, ∃ δ, 0 ≤ δ ∧ c * r + c' ≤ δ ^ 2 ∧
      8 * δ * (M * r) + 4 * δ ^ 2 ≤ (η * r) ^ 2 := by
  set A := |c| + |c'| + 1
  set T := (8 * M * √A + 4 * A) / η ^ 2 + 1
  refine eventually_atTop.2 ⟨⌈T ^ 2⌉₊, fun r hr => ?_⟩
  have hA : 0 ≤ A := by positivity
  have hr' : T ≤ √(r : ℝ) := Real.le_sqrt_of_sq_le (Nat.ceil_le.1 hr)
  have hu : 1 ≤ √(r : ℝ) := (le_add_of_nonneg_left (by positivity)).trans hr'
  have hs := Real.sq_sqrt r.cast_nonneg
  set u := √(r : ℝ)
  have h5 : √A ^ 2 * u ^ 2 = A * r := by rw [Real.sq_sqrt hA, hs]
  refine ⟨√A * u, by positivity, ?_, ?_⟩
  · nlinarith [mul_le_mul_of_nonneg_right (le_abs_self c) r.cast_nonneg, le_abs_self c',
      le_mul_of_one_le_right (abs_nonneg c') (show (1 : ℝ) ≤ r by nlinarith)]
  have : 8 * M * √A + 4 * A ≤ η ^ 2 * u := by
    have := mul_le_mul_of_nonneg_left hr' (sq_nonneg η)
    rw [mul_add, mul_div_cancel₀ _ (by positivity)] at this; nlinarith
  rw [← hs]
  nlinarith [mul_le_mul_of_nonneg_right this (pow_nonneg (zero_le_one.trans hu) 3),
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hu (show 2 ≤ 3 by norm_num)) hA]

end entropy_decomposition_determinant.measure_minkowski_constructions.kernel_distance_bounds
