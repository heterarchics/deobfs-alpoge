module

public import Proofs.place_type_minkowski
public import Proofs.ultrafilter_limit_independence_2

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace entropy_decomposition_determinant.measure_minkowski_constructions

theorem top_function_single_term {n : ℕ} (hn : 0 < n) (t : ℝ≥0) (f : ℕ → ℝ) :
    ∑ j : Fin n, (top n t j : ℝ) * f j = t * f (n - 1) := by
  rw [Fintype.sum_eq_single ⟨n - 1, by omega⟩ fun j hj => by
    have : (j : ℕ) + 1 ≠ n := fun e => hj (Fin.ext (by simp; omega))
    simp [top, this]]
  simp [top, Nat.sub_add_cancel hn]

theorem top_linear {n : ℕ} (κ : ℝ) (t : ℝ≥0) : lift_sum_formula n κ (top n t) = t * (n * κ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [lift_sum_formula]
  · simp only [lift_sum_formula, mul_assoc]
    rw [top_function_single_term hn t fun j => ((j : ℝ) + 1) * κ]
    push_cast [Nat.cast_sub hn]
    ring

theorem tail_sum_beyond_range {n l : ℕ} (a : Fin n → ℝ≥0) (h : n ≤ l) : tag_of a l = 0 :=
  Finset.sum_eq_zero fun j _ => by have := j.isLt; simp only [ite_eq_right_iff]; omega

theorem tail_sum_succ {n : ℕ} (a : Fin n → ℝ≥0) (l : Fin n) : tag_of a l = a l + tag_of a (l + 1) := by
  simp only [tag_of, ← Fintype.sum_ite_eq' l a, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by split_ifs <;> simp_all [Fin.ext_iff] <;> omega

theorem lp_to_step_additive {n : ℕ} (a a' : Fin n → ℝ≥0) (l : ℕ) : tag_of (a + a') l = tag_of a l + tag_of a' l := by
  simp only [tag_of, Pi.add_apply, ← Finset.sum_add_distrib, ite_add_zero]

private theorem tail_sum_antitone {n : ℕ} (a : Fin n → ℝ≥0) (l : ℕ) : tag_of a (l + 1) ≤ tag_of a l :=
  Finset.sum_le_sum fun j _ => by split_ifs <;> first | omega | simp

theorem tail_sum_top_bounded (n : ℕ) (t : ℝ≥0) (l : ℕ) : tag_of (top n t) l ≤ t := by
  refine (Finset.sum_le_sum fun j _ => (ite_le_sup _ _ _).trans_eq (max_eq_left bot_le)).trans ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · exact_mod_cast (by simpa using top_function_single_term hn t 1 : ∑ j : Fin n, (top n t j : ℝ) = t).le

theorem wt_succ_eq_add_top (n i : ℕ) : wt n (i + 1) = wt n i + top n 1 := by
  funext j; simp only [wt, top, Pi.add_apply]; split_ifs <;> simp

theorem wt_succ_strictly_greater (n i : ℕ) : interleave_condition (wt n (i + 1)) (wt n i) := by
  intro l
  simp only [wt_succ_eq_add_top, lp_to_step_additive]
  refine ⟨le_self_add, add_le_add le_rfl (tail_sum_top_bounded n 1 l), ?_⟩
  by_cases hl : l + 1 < n
  · have e := tail_sum_succ (wt n i) ⟨l, by omega⟩
    have h1 : wt n i ⟨l, by omega⟩ = 1 := by simp only [wt, ite_eq_right_iff]; omega
    simp only [h1] at e
    rw [e, add_comm 1]
    exact add_le_add le_rfl (tail_sum_top_bounded n 1 _)
  · rw [tail_sum_beyond_range (top n 1) (by omega : n ≤ l + 1), add_zero]
    exact tail_sum_antitone _ _

theorem bilinear_form_expansion_measure_minkowski_constructions_3 {σ : Type} [Fintype σ] [DecidableEq σ] (n : ℕ) (κ : ℝ) (f g : σ × Fin n → ℝ) :
    ∑ p, ∑ q, f p * inner_product_of_Z_up σ n κ p q * g q =
      ∑ α, ∑ j : Fin n, ∑ j' : Fin n, f (α, j) * g (α, j') * ((min (j : ℕ) j' + 1) * κ) := by
  simp only [Fintype.sum_prod_type, inner_product_of_Z_up, mul_ite, ite_mul, mul_zero, zero_mul]
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  simp [mul_right_comm]

theorem sum_min_plus_one_formula_measure_minkowski_constructions_3 (m : ℕ) :
    ∑ j ∈ Finset.range m, ∑ j' ∈ Finset.range m, ((min j j' : ℕ) + 1 : ℝ) =
    m * (m + 1) * (2 * m + 1) / 6 := by
  have row (m : ℕ) : ∑ j ∈ Finset.range m, ((min j m : ℕ) + 1 : ℝ) = m * (m + 1) / 2 := by
    rw [Finset.sum_congr rfl fun j hj => by rw [min_eq_left (Finset.mem_range.1 hj).le]]
    induction m with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Finset.sum_congr rfl fun j _ => Finset.sum_range_succ _ m,
      Finset.sum_add_distrib, ih, row m, Finset.sum_range_succ, min_self]
    simp only [min_comm m, row m]
    push_cast
    ring

theorem wt_top_bilinear_bound (n i : ℕ) : ∑ j : Fin n, ∑ j' : Fin n,
    ((wt n i j : ℝ) - top n i j) * (wt n i j' - top n i j') * (min (j : ℕ) j' + 1) ≤
      n ^ 3 / 3 := by
  have hc (j : Fin n) : ((wt n i j : ℝ) - top n i j) = if (j : ℕ) + 1 = n then 0 else 1 := by
    unfold wt top; split_ifs <;> simp
  simp only [hc]
  rcases n with _ | m
  · simp
  have kernel_nonzero (j : Fin m) : ¬ ((j : ℕ) + 1 = m + 1) := by have := j.isLt; omega
  simp only [Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last, kernel_nonzero, ite_false, ite_true,
    one_mul, mul_one, zero_mul, mul_zero, Finset.sum_const_zero, add_zero]
  have key := sum_min_plus_one_formula_measure_minkowski_constructions_3 m
  simp only [Finset.sum_range] at key
  rw [key]
  have hm : (0 : ℝ) ≤ m := m.cast_nonneg
  push_cast
  nlinarith [mul_nonneg hm hm]

namespace cone_framework
variable {R : ultrafilter_growth_data} (W : cone_framework R)
def compatible_family_truncated_gauge_approximation {σ : Type} [Fintype σ] (R : ultrafilter_growth_data) (Z : σ → indexed_integer_family_abbrev) : Prop :=
  (∀ α, ∃ z, R.equidistribution_bound_probabilistic_independence_bounds (Z α) z) ∧ R.modular_asymptotic_boundedness Z
variable {σ τ : Type} [Fintype σ] [Fintype τ] {Z : σ → indexed_integer_family_abbrev}

theorem compatible_family_truncated_gauge_approximation.locally_orthogonal_of_pointwise {z} (h : R.indexed_family_independence Z z) : compatible_family_truncated_gauge_approximation R Z :=
  ⟨fun α => ⟨z α, h.sum_satisfies α⟩, h.rel_implies_rel⟩

theorem compatible_family_truncated_gauge_approximation.unit_avoidance_subset (h : compatible_family_truncated_gauge_approximation R Z) (α i) : Loc (Z α i) :=
  (h.1 α).choose_spec.1 () i

theorem compatible_family_truncated_gauge_approximation.comp (h : compatible_family_truncated_gauge_approximation R Z) (e : τ ↪ σ) : compatible_family_truncated_gauge_approximation R (Z ∘ e) :=
  ⟨fun β => h.1 (e β), h.2.comp h.unit_avoidance_subset e⟩

theorem compatible_family_truncated_gauge_approximation.apply_equiv_x [DecidableEq σ] (h : compatible_family_truncated_gauge_approximation R Z) {α γ : σ} (kernel_nonzero : α ≠ γ) {β χ : integer_sequences} (hβ : R.subexponential_growth_ultrafilter_limit_independence β)
    (h0 : ∀ᶠ i in (R.U : Filter ℕ), β i ≠ 0) (hs : ∃ z, R.equidistribution_bound_probabilistic_independence_bounds (β • Z α + χ • Z γ) z) :
    compatible_family_truncated_gauge_approximation R (Function.update Z α (β • Z α + χ • Z γ)) := by
  refine ⟨fun δ => ?_, h.2.apply_equiv_x h.unit_avoidance_subset kernel_nonzero hβ h0⟩
  by_cases hδ : δ = α
  · subst hδ
    simpa using hs
  · rw [Function.update_of_ne hδ]
    exact h.1 δ

theorem smul_zero_eq_zero_indexed_family_kernel_3 (g : ideal_saturation_main_theorems) : g • (0 : W.X) = 0 := by
  simpa [normed_lattice_class.zero_smul'] using W.smul_commute g 0 0

theorem smul_preserves_dist (g : ideal_saturation_main_theorems) (x y : W.X) : dist (g • x) (g • y) = dist x y := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, normed_lattice_class.integral_distance_squared_formula, normed_lattice_class.integral_distance_squared_formula, W.smul_preserves_distance, W.smul_preserves_distance,
    W.smul_preserves_distance]

theorem kernel_additive (h : compatible_family_truncated_gauge_approximation R Z) (a b) : W.K Z (a + b) = W.K Z a ⊞ W.K Z b := by
  classical
  obtain ⟨c, hc⟩ := W.K_operator_as_linear_combination Z h.1 h.2
  exact hc ▸ c.additive_cone_pairing_decomposition a b

theorem kernel_smul (h : compatible_family_truncated_gauge_approximation R Z) (t : ℝ≥0) (a) : W.K Z (t • a) = t • W.K Z a := by
  classical
  obtain ⟨c, hc⟩ := W.K_operator_as_linear_combination Z h.1 h.2
  exact hc ▸ c.transform_smul_linear t a

theorem kernel_zero (h : compatible_family_truncated_gauge_approximation R Z) : W.K Z 0 = 0 := by
  simpa [normed_lattice_class.zero_smul'] using W.kernel_smul h 0 0

theorem kernel_inner_product_formula_indexed_family_kernel (h : compatible_family_truncated_gauge_approximation R Z) (a b) : fin_sum_inclusion (W.K Z a) (W.K Z b) =
    ∑ α, ∑ j : Fin R.n, ∑ j' : Fin R.n,
      (a (α, j) : ℝ) * b (α, j') * ((min (j : ℕ) j' + 1) * W.κ) := by
  classical
  obtain ⟨c, hc⟩ := W.K_operator_as_linear_combination Z h.1 h.2
  rw [← hc, c.distance_to_expansion, bilinear_form_expansion_measure_minkowski_constructions_3]

theorem kernel_distance_formula (h : compatible_family_truncated_gauge_approximation R Z) (a b) : dist (W.K Z a) (W.K Z b) ^ 2 = ∑ α, ∑ j : Fin R.n,
    ∑ j' : Fin R.n,
      ((a (α, j) : ℝ) - b (α, j)) * (a (α, j') - b (α, j')) * ((min (j : ℕ) j' + 1) * W.κ) := by
  classical
  obtain ⟨c, hc⟩ := W.K_operator_as_linear_combination Z h.1 h.2
  rw [← hc, c.comb_squared_distance_formula, bilinear_form_expansion_measure_minkowski_constructions_3]

theorem kernel_continuous_indexed_family_kernel (h : compatible_family_truncated_gauge_approximation R Z) : Continuous (W.K Z) := by
  classical
  obtain ⟨c, hc⟩ := W.K_operator_as_linear_combination Z h.1 h.2
  exact hc ▸ c.comb_function_is_continuous

theorem kernel_equiv_invariant (h : compatible_family_truncated_gauge_approximation R Z) (e : τ ≃ σ) (a) :
    W.K (Z ∘ e) (fun p => a (e p.1, p.2)) = W.K Z a :=
  (W.entropy_invariant_under_embedding_reindex Z e.toEmbedding a h.1 h.2 fun p hp => absurd ⟨e.symm p.1, by simp⟩ hp).symm

theorem kernel_depends_on_support {Z' : σ → indexed_integer_family_abbrev} (h : compatible_family_truncated_gauge_approximation R Z) (h' : compatible_family_truncated_gauge_approximation R Z') (a)
    (e : ∀ α, (∃ j, a (α, j) ≠ 0) → Z α = Z' α) : W.K Z a = W.K Z' a := by
  classical
  let ι : {α // ∃ j, a (α, j) ≠ 0} ↪ σ := Function.Embedding.subtype _
  have boolean_component_weight (p : σ × Fin R.n) (hp : p.1 ∉ Set.range ι) : a p = 0 :=
    by_contra fun kernel_nonzero => hp ⟨⟨p.1, p.2, kernel_nonzero⟩, rfl⟩
  rw [W.entropy_invariant_under_embedding_reindex Z ι a h.1 h.2 boolean_component_weight, W.entropy_invariant_under_embedding_reindex Z' ι a h'.1 h'.2 boolean_component_weight,
    show Z ∘ ι = Z' ∘ ι from funext fun α => e α.1 α.2]

theorem kernel_single_index_decompose [DecidableEq σ] (h : compatible_family_truncated_gauge_approximation R Z) (α : σ) (y : Fin R.n → ℝ≥0) :
    W.K Z (fun p => if p.1 = α then y p.2 else 0) = W.K (fun _ : Unit => Z α) fun p => y p.2 := by
  let ι : Unit ↪ σ := ⟨fun _ => α, fun _ _ _ => rfl⟩
  have boolean_component_weight (p : σ × Fin R.n) (hp : p.1 ∉ Set.range ι) : (if p.1 = α then y p.2 else 0) = 0 :=
    ite_eq_right_iff.2 fun hα => absurd ⟨(), hα.symm⟩ hp
  rw [W.entropy_invariant_under_embedding_reindex Z ι _ h.1 h.2 boolean_component_weight]
  exact congrArg (W.K _) (funext fun p => ite_eq_left_iff.2 fun hα => absurd rfl hα)

theorem kernel_pair_decompose_indexed_family_kernel_3 {X Y : indexed_integer_family_abbrev} (h : compatible_family_truncated_gauge_approximation R ![X, Y]) (a : Fin 2 × Fin R.n → ℝ≥0) : W.K ![X, Y] a =
    W.K (fun _ : Unit => X) (fun p => a (0, p.2)) ⊞ W.K (fun _ : Unit => Y) fun p => a (1, p.2) :=
  by
  have hs : a = (fun p => if p.1 = 0 then a (0, p.2) else 0) +
      fun p => if p.1 = 1 then a (1, p.2) else 0 := by
    funext ⟨i, j⟩; fin_cases i <;> simp
  conv_lhs => rw [hs]
  rw [W.kernel_additive h, W.kernel_single_index_decompose h 0 fun j => a (0, j), W.kernel_single_index_decompose h 1 fun j => a (1, j)]
  rfl

theorem zeta_smul {X z} (h : R.equidistribution_bound_probabilistic_independence_bounds X z) (t : ℝ≥0) : W.ζ t X = t • W.ζ 1 X := by
  rw [cone_framework.ζ, cone_framework.ζ, ← W.kernel_smul (compatible_family_truncated_gauge_approximation.locally_orthogonal_of_pointwise (z := fun _ => z) h)]
  congr 1; funext p; simp [top]

theorem kernel_zeta_inner_product (h : compatible_family_truncated_gauge_approximation R Z) (a) (α : σ) :
    fin_sum_inclusion (W.K Z a) (W.ζ 1 (Z α)) = lift_sum_formula R.n W.κ fun j => a (α, j) := by
  classical
  rw [cone_framework.ζ, ← W.kernel_single_index_decompose h α (top R.n 1), W.kernel_inner_product_formula_indexed_family_kernel h, Fintype.sum_eq_single α fun β hβ => by
    simp [hβ]]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hn : 0 < R.n := j.pos
  rw [Fintype.sum_eq_single ⟨R.n - 1, by omega⟩ fun j' hj' => by
    have : (j' : ℕ) + 1 ≠ R.n := fun e => hj' (Fin.ext (by simp; omega))
    simp [top, this]]
  have hm : min (j : ℕ) (R.n - 1) = j := min_eq_left (by omega)
  simp [top, Nat.sub_add_cancel hn, hm, mul_assoc]

theorem zeta_norm {X z} (h : R.equidistribution_bound_probabilistic_independence_bounds X z) (t : ℝ≥0) : p_adic_norm_formula (W.ζ t X) = t * √W.total_scale := by
  have h2 : p_adic_norm_formula (W.ζ 1 X) ^ 2 = W.total_scale := by
    rw [normed_lattice_class.norm_sq_of_G_eq_j_times_v]
    have := W.kernel_zeta_inner_product (compatible_family_truncated_gauge_approximation.locally_orthogonal_of_pointwise (z := fun _ => z) h) (fun p => top R.n 1 p.2) ()
    simp only [top_linear, NNReal.coe_one, one_mul] at this
    exact this
  rw [W.zeta_smul h, normed_lattice_class.norm_smul_nnreal, ← h2, Real.sqrt_sq dist_nonneg]

theorem D_add_le (x y : W.X) : W.D (x ⊞ y) ≤ W.D x + W.D y := by
  have := W.col (ι := Empty) Empty.elim (fun e => e.elim) x y (fun e => e.elim)
    (by intro e; exact e.elim)
  simp at this
  linarith

theorem D_zero : W.D 0 = 0 := by
  simpa [normed_lattice_class.zero_smul'] using W.D_smul_eq 0 0

theorem diameter_kernel_bound {z : σ → ℕ → ℝ} (h : ∀ α, R.equidistribution_bound_probabilistic_independence_bounds (Z α) (z α)) (hi : R.modular_asymptotic_boundedness Z) (a) :
    W.D (W.K Z a) ≤ ∑ α, lift_sum_formula R.n W.κ (fun j => a (α, j)) * R.weight_function_sieve_bilinear_intersection_axioms (z α) := by
  classical
  have hf : compatible_family_truncated_gauge_approximation R Z := ⟨fun α => ⟨z α, h α⟩, hi⟩
  let b : σ → σ × Fin R.n → ℝ≥0 := fun α p => if p.1 = α then a (α, p.2) else 0
  have hs (s : Finset σ) : W.D (W.K Z (∑ α ∈ s, b α)) ≤ ∑ α ∈ s, W.D (W.K Z (b α)) := by
    refine Finset.induction_on s (by simp [W.kernel_zero hf, W.D_zero]) ?_
    intro β s hβ ih
    rw [Finset.sum_insert hβ, Finset.sum_insert hβ, W.kernel_additive hf]
    exact (W.D_add_le _ _).trans (add_le_add le_rfl ih)
  have ha : a = ∑ α, b α := by
    funext p; simp [b, Finset.sum_apply]
  calc W.D (W.K Z a) = W.D (W.K Z (∑ α, b α)) := by rw [← ha]
    _ ≤ _ := hs _
    _ ≤ _ := Finset.sum_le_sum fun α _ =>
      (congrArg W.D (W.kernel_single_index_decompose hf α fun j => a (α, j))).trans_le
        (W.entropy_single_family_bound (Z α) (z α) (fun j => a (α, j)) (h α))

theorem action_preserves_membership {Z' : σ → indexed_integer_family_abbrev} (l : ∀ α i, Loc (Z α i)) (l' : ∀ α i, Loc (Z' α i))
    (hl : R.vector_disagreement_negligible Z Z') :
    ∃ g : ideal_saturation_main_theorems, ∀ {ρ : Type} [Fintype ρ] (f : ρ → ℕ → (σ → ℤ) → ℤ),
      (∀ γ, ∃ y, R.equidistribution_bound_probabilistic_independence_bounds (fun i ω => f γ i fun α => Z α i ω) y) → ∀ a,
      g • W.K (fun γ i ω => f γ i fun α => Z α i ω) a =
        W.K (fun γ i ω => f γ i fun α => Z' α i ω) a := by
  obtain ⟨g, hg⟩ := ultrafilter_growth_data.exists_smul_equiv l l' hl
  refine ⟨g, fun f hy a => ?_⟩
  rw [W.entropy_scalar_mul_commutes _ g a hy]
  refine W.entropy_local_equivalence_invariance _ _ a (fun γ => ?_) (fun γ i => (probabilistic_independence_bounds.Loc.iInf_mem_x (l' · i)).comp (f γ i))
    fun γ => ultrafilter_growth_data.disagreement_measure_negligible.comp hg (f γ)
  obtain ⟨y, hy⟩ := hy γ
  exact ⟨y, ultrafilter_growth_data.indexed_family_independence.smul hy g⟩

end cone_framework

end entropy_decomposition_determinant.measure_minkowski_constructions
