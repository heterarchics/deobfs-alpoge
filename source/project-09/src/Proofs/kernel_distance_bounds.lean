module

public import Proofs.kernel_distance_bounds_2

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace entropy_decomposition_determinant.measure_minkowski_constructions.kernel_distance_bounds
open ultrafilter_growth_data cone_framework inductive_step_and_zeta_orthogonality

variable {R : ultrafilter_growth_data} (W : cone_framework R) {σ : Type} [Fintype σ]

theorem kernel_quadratic_bound {Z : σ → indexed_integer_family_abbrev} (h : good_tuple_structure_truncated_gauge_approximation R Z) (o : σ → Fin R.n) {t : σ → ℝ≥0} {b : ℝ}
    (ht : ∀ α, (t α : ℝ) ≤ b) : norm_from_origin (W.K Z (lifted_indicator o t)) ^ 2 ≤ Fintype.card σ * (b ^ 2 * W.total_scale) := by
  rw [normed_lattice_class.rep_norm_squared, W.K_inner_product_formula h, ← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun α _ => ?_
  have block : ∑ j : Fin R.n, ∑ j' : Fin R.n, (lifted_indicator o t (α, j) : ℝ) * lifted_indicator o t (α, j') *
      ((min (j : ℕ) j' + 1) * W.κ) = t α ^ 2 * ((((o α : ℕ) + 1 : ℕ) : ℝ) * W.κ) := by
    simp [lifted_indicator, indicator_at_index_measure_minkowski_constructions, apply_ite NNReal.toReal, sq]
  have hκ := W.kappa_pos_2.le
  have hb : 0 ≤ b := (t α).coe_nonneg.trans (ht α)
  rw [block, total_scale]
  gcongr
  exacts [ht α, (o α).2]

variable [DecidableEq σ] {𝔖 : Set (ℕ → ℝ)} {P : ℕ → ℕ} {z : σ → ℕ → ℝ} {A C : σ → indexed_integer_family_abbrev}

theorem single_coordinate_update_distance_bound (hP : ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.shift_join i) (hg : W.good_function_structure_probabilistic_independence_bounds 𝔖 P) (hz : ∀ α, tower_data_probabilistic_independence_bounds R 𝔖 (z α))
    (o : σ → Fin R.n) (k : σ → ℕ) (h : R.indexed_family_independence A z) {α : σ} {X : indexed_integer_family_abbrev} (h' : R.indexed_family_independence (Function.update A α X) z)
    (hc : R.sub_module_monotone_structure (fun i => P i ^ k α) (A α) X) {δ N : ℝ} (h_delta_nonneg : 0 ≤ δ)
    (hδ : (32 * R.n * k α + 64 * R.n ^ 2) * W.total_scale ≤ δ ^ 2) (hN : norm_from_origin (W.K A (lifted_indicator o fun α => k α)) ≤ N) :
    dist (W.ν (.fin P) (W.K A (lifted_indicator o fun α => k α)))
      (W.ν (.fin P) (W.K (Function.update A α X) (lifted_indicator o fun α => k α))) ^ 2 ≤ 8 * δ * N + 4 * δ ^ 2 := by
  have hX : R.distribution_approximation X (z α) := by simpa only [Function.update_self] using h'.implies_pointwise α
  have z_sub_x_ne_zero := (dist_squared_bound_fin_P W (o α) hP hg (hz α) (h.implies_pointwise α) hX (k α) hc).trans hδ
  refine (W.update_K_distance_squared_bound (o := o α) (finite_partition_membership hP) hg.1 (fun β => sequence_membership (hz β)) α h h' _ (fun _ => rfl)
    (le_of_sq_le_sq z_sub_x_ne_zero h_delta_nonneg)).trans ?_
  gcongr

theorem telescoping_distance_bound_kernel_distance_bounds_2 {𝔭 : place_type_measure_minkowski_constructions} (a : σ × Fin R.n → ℝ≥0) {e : ℝ}
    (step : ∀ (s : Finset σ) (α : σ), α ∉ s →
      dist (W.ν 𝔭 (W.K (s.piecewise C A) a)) (W.ν 𝔭 (W.K ((insert α s).piecewise C A) a)) ≤ e) :
    dist (W.ν 𝔭 (W.K A a)) (W.ν 𝔭 (W.K C a)) ≤ Fintype.card σ * e := by
  have chain : ∀ s : Finset σ, dist (W.ν 𝔭 (W.K A a)) (W.ν 𝔭 (W.K (s.piecewise C A) a)) ≤ s.card * e := fun s => by
    induction s using Finset.induction_on with
    | empty => simp
    | insert α s hα ih =>
      rw [Finset.card_insert_of_notMem hα, Nat.cast_succ, add_one_mul]
      exact (dist_triangle _ _ _).trans (add_le_add ih (step s α hα))
  simpa only [Finset.piecewise_univ, Finset.card_univ] using chain Finset.univ

theorem composite_distance_bound (hP : ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.shift_join i) (hg : W.good_function_structure_probabilistic_independence_bounds 𝔖 P)
    (hz : ∀ α, tower_data_probabilistic_independence_bounds R 𝔖 (z α)) (o : σ → Fin R.n) (k : σ → ℕ) (h : ∀ s : Finset σ, R.indexed_family_independence (s.piecewise C A) z)
    (hc : ∀ α, R.sub_module_monotone_structure (fun i => P i ^ k α) (A α) (C α)) {b δ e : ℝ} (hk : ∀ α, (k α : ℝ) ≤ b) (h_delta_nonneg : 0 ≤ δ)
    (hδ : (32 * R.n * b + 64 * R.n ^ 2) * W.total_scale ≤ δ ^ 2) (he0 : 0 ≤ e)
    (he : 8 * δ * √(Fintype.card σ * (b ^ 2 * W.total_scale)) + 4 * δ ^ 2 ≤ e ^ 2) :
    dist (W.ν (.fin P) (W.K A (lifted_indicator o fun α => k α))) (W.ν (.fin P) (W.K C (lifted_indicator o fun α => k α))) ≤
      Fintype.card σ * e := by
  refine telescoping_distance_bound_kernel_distance_bounds_2 W _ fun s α hα => le_of_sq_le_sq (le_trans ?_ he) he0
  have h' := h (insert α s)
  rw [Finset.piecewise_insert] at h' ⊢
  refine single_coordinate_update_distance_bound W hP hg hz o k (h s) h' ?_ h_delta_nonneg (le_trans ?_ hδ)
    (Real.le_sqrt_of_sq_le (kernel_quadratic_bound W (.is_good_family_intro (h s)) o hk))
  · rw [Finset.piecewise_eq_of_notMem _ _ _ hα]
    exact hc α
  · have := smul_power_nonnegativity W
    gcongr
    exact hk α

theorem asymptotic_delta_existence (c c' : ℝ) {M η : ℝ} (hM : 0 ≤ M) (hη : 0 < η) :
    ∀ᶠ r : ℕ in atTop, ∃ δ, 0 ≤ δ ∧ c * r + c' ≤ δ ^ 2 ∧ 8 * δ * (M * r) + 4 * δ ^ 2 ≤ (η * r) ^ 2 := by
  set θ := min 1 (η ^ 2 / (8 * M + 4)) with hθ
  have theta_nonvanishing_teichmuller_lift_congruence : 0 < θ := by positivity
  have h_lift_indep : θ ≤ 1 := min_le_left _ _
  have orthogonality_eta : θ * (8 * M + 4) ≤ η ^ 2 := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (1 : ℝ),
    tendsto_natCast_atTop_atTop.eventually_ge_atTop ((|c| + |c'|) / θ ^ 2)] with r h1 hr
  rw [div_le_iff₀ (by positivity)] at hr
  refine ⟨θ * r, by positivity, ?_, ?_⟩
  · have hc' : c' ≤ |c'| * r := (le_abs_self c').trans (le_mul_of_one_le_right (abs_nonneg _) h1)
    calc c * r + c' ≤ |c| * r + |c'| * r := add_le_add (by gcongr; exact le_abs_self c) hc'
      _ = (|c| + |c'|) * r := by ring
      _ ≤ r * θ ^ 2 * r := by gcongr
      _ = (θ * r) ^ 2 := by ring
  · calc 8 * (θ * r) * (M * r) + 4 * (θ * r) ^ 2 = θ * (8 * M + 4 * θ) * r ^ 2 := by ring
      _ ≤ θ * (8 * M + 4 * 1) * r ^ 2 := by gcongr
      _ ≤ η ^ 2 * r ^ 2 := by rw [mul_one]; gcongr
      _ = (η * r) ^ 2 := by ring

end entropy_decomposition_determinant.measure_minkowski_constructions.kernel_distance_bounds
