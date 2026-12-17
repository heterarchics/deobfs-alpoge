import Proofs.prime_join_defect
import Proofs.lattice_distance_structure_2

namespace multivariate_polynomial_homogeneous.gaussian_prime_sum_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space valued_lattice

theorem full_series_bound_conclusion : full_series_bound_property := by
  intro A d U U' hU hU'
  have h := d.deg_submodular_inequality hU hU'
  rw [Fintype.card_unit, Nat.cast_one] at h
  have hs := d.nonpos _ (adelic_structure.vanishing_sup hU hU')
  have hi := d.nonpos _ (adelic_structure.vanishing_inter hU hU')
  have h0 : 0 ≤ full_log_series A U U' :=
    tsum_nonneg fun _ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
  unfold full_log_series at h0 ⊢
  exact ⟨h0, by linarith, by linarith, by linarith⟩

theorem tree_degree_bound_conclusion : tree_degree_bound_property := by
  intro A d α f D x hx
  induction x with
  | atom a =>
    obtain ⟨q_coeff_base, ha⟩ := hx
    refine ⟨q_coeff_base, ?_⟩
    change -d.deg (f a) + 4 ≤ ((1 : ℕ) : ℝ) * (D + 4)
    rw [Nat.cast_one, one_mul]
    linarith
  | sup y z ih ih' =>
    obtain ⟨weight_value_nonzero_at, vanishing_on_invertible_R_matrices⟩ := ih hx.1
    obtain ⟨wz, decode_integer_from_nat⟩ := ih' hx.2
    obtain ⟨-, -, h, -⟩ := full_series_bound_conclusion A d _ _ weight_value_nonzero_at wz
    refine ⟨adelic_structure.vanishing_sup weight_value_nonzero_at wz, ?_⟩
    change -d.deg (y.eval f ⊔ z.eval f) + 4 ≤ ((tree_leaf_count_gaussian_prime_sum_bounds y + tree_leaf_count_gaussian_prime_sum_bounds z : ℕ) : ℝ) * (D + 4)
    push_cast
    linarith
  | inf y z ih ih' =>
    obtain ⟨weight_value_nonzero_at, vanishing_on_invertible_R_matrices⟩ := ih hx.1
    obtain ⟨wz, decode_integer_from_nat⟩ := ih' hx.2
    obtain ⟨-, -, -, h⟩ := full_series_bound_conclusion A d _ _ weight_value_nonzero_at wz
    refine ⟨adelic_structure.vanishing_inter weight_value_nonzero_at wz, ?_⟩
    change -d.deg (y.eval f ⊓ z.eval f) + 4 ≤ ((tree_leaf_count_gaussian_prime_sum_bounds y + tree_leaf_count_gaussian_prime_sum_bounds z : ℕ) : ℝ) * (D + 4)
    push_cast
    linarith

private theorem log_two_le_log_prime_gaussian_prime_sum_bounds (P : Nat.Primes) : Real.log 2 ≤ Real.log (P : ℕ) :=
  Real.log_le_log two_pos (mod_cast P.2.two_le)

private theorem eta_times_log_two_le_log_prime_times_f {f : Nat.Primes → ℝ} {η : ℝ} (hη : 0 < η) (P : Nat.Primes)
    (h : η < f P) : η * Real.log 2 ≤ Real.log (P : ℕ) * f P := by
  rw [mul_comm η]
  exact mul_le_mul (log_two_le_log_prime_gaussian_prime_sum_bounds P) h.le hη.le (Real.log_natCast_nonneg _)

theorem prime_subset_bound_equivalence : prime_subset_bound := by
  classical
  intro s f X η hf hX hη
  refine ⟨s.filter (η < f ·), Finset.filter_subset _ _, ?_, fun P hPs hP => ?_⟩
  · rw [le_div_iff₀ (mul_pos hη (Real.log_pos one_lt_two)), ← nsmul_eq_mul, ← Finset.sum_const]
    refine (Finset.sum_le_sum fun P hP => eta_times_log_two_le_log_prime_times_f hη P (Finset.mem_filter.1 hP).2).trans
      (le_trans ?_ hX)
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun P hP _ =>
      mul_nonneg (Real.log_natCast_nonneg _) (hf P hP)
  · exact not_lt.1 fun h => hP (Finset.mem_filter.2 ⟨hPs, h⟩)

theorem prime_sum_small_tail_equivalence : prime_sum_small_tail := by
  intro f X η hf hs hX hη
  have hc : 0 < η * Real.log 2 := mul_pos hη (Real.log_pos one_lt_two)
  have hfin : {P : Nat.Primes | η < f P}.Finite :=
    (Filter.eventually_cofinite.1 (hs.tendsto_cofinite_zero.eventually (gt_mem_nhds hc))).subset
      fun P hP => not_lt.2 (eta_times_log_two_le_log_prime_times_f hη P hP)
  obtain ⟨B, -, hB, hP⟩ := prime_subset_bound_equivalence hfin.toFinset f X η (fun P _ => hf P)
    ((hs.sum_le_tsum _ fun P _ => mul_nonneg (Real.log_natCast_nonneg _) (hf P)).trans hX) hη
  exact ⟨B, hB, fun P theta_in_nonunits => not_lt.1 fun h => not_lt.2 (hP P (hfin.mem_toFinset.2 h) theta_in_nonunits) h⟩

private theorem satisfies_implies_nonempty {α : Type} {q : α → Prop} : ∀ {x : boolean_formula α}, x.holds_free_lattice_evaluation q → ∃ a, q a
  | .atom a, h => ⟨a, h⟩
  | .sup x _, h => satisfies_implies_nonempty (x := x) h.1
  | .inf x _, h => satisfies_implies_nonempty (x := x) h.1

private theorem prime_bound_for_sum (A : adelic_structure) (d : entropy_structure A) {α : Type} (f : α → A.M.Sub Unit)
    (D η N : ℝ) (hη : 0 < η) (hD : 0 ≤ D + 4) (y z : boolean_formula α)
    (hy : y.holds_free_lattice_evaluation (fun a => A.sub_module_closure_inductive (f a) ∧ -D ≤ d.deg (f a)))
    (hz : z.holds_free_lattice_evaluation (fun a => A.sub_module_closure_inductive (f a) ∧ -D ≤ d.deg (f a)))
    (hN : ((tree_leaf_count_gaussian_prime_sum_bounds y + tree_leaf_count_gaussian_prime_sum_bounds z : ℕ) : ℝ) ≤ N)
    (ihy : (tree_leaf_count_gaussian_prime_sum_bounds y : ℝ) ≤ N → ∃ B : Finset Nat.Primes,
      (B.card : ℝ) ≤ ((tree_leaf_count_gaussian_prime_sum_bounds y : ℝ) - 1) * ((4 + N * (D + 4)) / (η * Real.log 2)) ∧
      ∀ P, P ∉ B → tree_pairwise_interaction A P f y ≤ ((tree_leaf_count_gaussian_prime_sum_bounds y : ℝ) - 1) * η)
    (ihz : (tree_leaf_count_gaussian_prime_sum_bounds z : ℝ) ≤ N → ∃ B : Finset Nat.Primes,
      (B.card : ℝ) ≤ ((tree_leaf_count_gaussian_prime_sum_bounds z : ℝ) - 1) * ((4 + N * (D + 4)) / (η * Real.log 2)) ∧
      ∀ P, P ∉ B → tree_pairwise_interaction A P f z ≤ ((tree_leaf_count_gaussian_prime_sum_bounds z : ℝ) - 1) * η) :
    ∃ B : Finset Nat.Primes, (B.card : ℝ) ≤
        (((tree_leaf_count_gaussian_prime_sum_bounds y + tree_leaf_count_gaussian_prime_sum_bounds z : ℕ) : ℝ) - 1) * ((4 + N * (D + 4)) / (η * Real.log 2)) ∧
      ∀ P, P ∉ B → tree_pairwise_interaction A P f y + tree_pairwise_interaction A P f z +
        A.prime_join_defect P (y.eval f) (z.eval f) ≤ (((tree_leaf_count_gaussian_prime_sum_bounds y + tree_leaf_count_gaussian_prime_sum_bounds z : ℕ) : ℝ) - 1) * η := by
  push_cast at hN ⊢
  have ny : (0 : ℝ) ≤ tree_leaf_count_gaussian_prime_sum_bounds y := Nat.cast_nonneg _
  have nz : (0 : ℝ) ≤ tree_leaf_count_gaussian_prime_sum_bounds z := Nat.cast_nonneg _
  obtain ⟨h_inductive_bound, eval_ne_zero, hy'⟩ := ihy (by linarith)
  obtain ⟨compatible_homomorphism_data, h_fiber_eq, hz'⟩ := ihz (by linarith)
  obtain ⟨weight_value_nonzero_at, vanishing_on_invertible_R_matrices⟩ := tree_degree_bound_conclusion A d α f D y hy
  obtain ⟨wz, decode_integer_from_nat⟩ := tree_degree_bound_conclusion A d α f D z hz
  obtain ⟨-, hi, -, -⟩ := full_series_bound_conclusion A d _ _ weight_value_nonzero_at wz
  have h_nonneg_product_4 := mul_le_mul_of_nonneg_right hN hD
  obtain ⟨top_element_construction_elements_and_measures, h_ball_open, ho⟩ := prime_sum_small_tail_equivalence (fun P => A.prime_join_defect P (y.eval f) (z.eval f))
    (4 + N * (D + 4)) η (fun P => ENNReal.toReal_nonneg) (translated_relation_scaled_measure.prime_log_weighted_summable d weight_value_nonzero_at wz)
    (by unfold full_log_series at hi; linarith) hη
  refine ⟨h_inductive_bound ∪ compatible_homomorphism_data ∪ top_element_construction_elements_and_measures, ?_, fun P hP => ?_⟩
  · have hc : ((h_inductive_bound ∪ compatible_homomorphism_data ∪ top_element_construction_elements_and_measures).card : ℝ) ≤ h_inductive_bound.card + compatible_homomorphism_data.card + top_element_construction_elements_and_measures.card := by
      exact_mod_cast (Finset.card_union_le _ _).trans
        (Nat.add_le_add_right (Finset.card_union_le _ _) _)
    linarith
  · simp only [Finset.mem_union, not_or] at hP
    linarith [hy' P hP.1.1, hz' P hP.1.2, ho P hP.2]

private theorem prime_bound_single_element (A : adelic_structure) (d : entropy_structure A) {α : Type}
    (f : α → A.M.Sub Unit) (D η N : ℝ) (hη : 0 < η) (hD : 0 ≤ D + 4) (x : boolean_formula α)
    (hx : x.holds_free_lattice_evaluation (fun a => A.sub_module_closure_inductive (f a) ∧ -D ≤ d.deg (f a))) (hN : (tree_leaf_count_gaussian_prime_sum_bounds x : ℝ) ≤ N) :
    ∃ B : Finset Nat.Primes,
      (B.card : ℝ) ≤ ((tree_leaf_count_gaussian_prime_sum_bounds x : ℝ) - 1) * ((4 + N * (D + 4)) / (η * Real.log 2)) ∧
      ∀ P, P ∉ B → tree_pairwise_interaction A P f x ≤ ((tree_leaf_count_gaussian_prime_sum_bounds x : ℝ) - 1) * η := by
  induction x with
  | atom a => exact ⟨∅, by simp [tree_leaf_count_gaussian_prime_sum_bounds], fun P _ => by simp [tree_leaf_count_gaussian_prime_sum_bounds, tree_pairwise_interaction]⟩
  | sup y z ih ih' =>
    exact prime_bound_for_sum A d f D η N hη hD y z hx.1 hx.2 hN (ih hx.1) (ih' hx.2)
  | inf y z ih ih' =>
    exact prime_bound_for_sum A d f D η N hη hD y z hx.1 hx.2 hN (ih hx.1) (ih' hx.2)

theorem reduction_exceptional_primes_equivalence : reduction_exceptional_primes := by
  intro A d α f D η x hx hη
  obtain ⟨a, q_coeff_base, ha⟩ := satisfies_implies_nonempty hx
  have hD : 0 ≤ D := by linarith [d.nonpos _ q_coeff_base]
  obtain ⟨B, hB, hP⟩ :=
    prime_bound_single_element A d f D η _ hη (by linarith) x hx le_rfl
  have hn : (0 : ℝ) ≤ tree_leaf_count_gaussian_prime_sum_bounds x := Nat.cast_nonneg _
  have hK : 0 ≤ (4 + (tree_leaf_count_gaussian_prime_sum_bounds x : ℝ) * (D + 4)) / (η * Real.log 2) :=
    div_nonneg (by positivity) (mul_pos hη (Real.log_pos one_lt_two)).le
  refine ⟨B, ?_, fun P h => (hP P h).trans (by linarith)⟩
  rw [mul_div_assoc]
  linarith

end multivariate_polynomial_homogeneous.gaussian_prime_sum_bounds
