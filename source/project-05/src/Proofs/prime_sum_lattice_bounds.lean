module

public import Proofs.gaussian_step_distance_bounds

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace bounded_height_framework.E.strong_approximation_and_wronskian_axioms_bundle
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space valued_lattice

theorem full_sum_bounds_and_degree_inequality_result : full_sum_bounds_and_degree_inequality := by
  intro A d U U' hU hU'
  have sup := d.deg_submodular_inequality hU hU'
  rw [Fintype.card_unit, Nat.cast_one] at sup
  have h0 : 0 ≤ ∑' ℓ : Nat.Primes, Real.log ℓ * A.prime_join_defect ℓ U U' :=
    tsum_nonneg fun _ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
  have hs := d.nonpos _ (adelic_structure.vanishing_sup hU hU')
  have hi := d.nonpos _ (adelic_structure.vanishing_inter hU hU')
  unfold full_log_weighted_sum
  exact ⟨h0, by linarith, by linarith, by linarith⟩

theorem decomposition_main_hypotheses_result : decomposition_implies_sum_bounds := by
  intro hI A d α f D x hx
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
    obtain ⟨-, -, h, -⟩ := hI A d _ _ weight_value_nonzero_at wz
    refine ⟨adelic_structure.vanishing_sup weight_value_nonzero_at wz, ?_⟩
    change -d.deg (y.eval f ⊔ z.eval f) + 4 ≤ ((tree_leaf_count_rational_projection_lattice_bounds y + tree_leaf_count_rational_projection_lattice_bounds z : ℕ) : ℝ) * (D + 4)
    push_cast
    linarith
  | inf y z ih ih' =>
    obtain ⟨weight_value_nonzero_at, vanishing_on_invertible_R_matrices⟩ := ih hx.1
    obtain ⟨wz, decode_integer_from_nat⟩ := ih' hx.2
    obtain ⟨-, -, -, h⟩ := hI A d _ _ weight_value_nonzero_at wz
    refine ⟨adelic_structure.vanishing_inter weight_value_nonzero_at wz, ?_⟩
    change -d.deg (y.eval f ⊓ z.eval f) + 4 ≤ ((tree_leaf_count_rational_projection_lattice_bounds y + tree_leaf_count_rational_projection_lattice_bounds z : ℕ) : ℝ) * (D + 4)
    push_cast
    linarith

private theorem log_two_le_log_prime_rational_projection_lattice_bounds (P : Nat.Primes) : Real.log 2 ≤ Real.log (P : ℕ) :=
  Real.log_le_log two_pos (by exact_mod_cast P.2.two_le)

private theorem eta_log_two_le_log_prime_mul_f {f : Nat.Primes → ℝ} {η : ℝ} (hη : 0 < η) (P : Nat.Primes) (h : η < f P) :
    η * Real.log 2 ≤ Real.log (P : ℕ) * f P := by
  rw [mul_comm η]
  exact mul_le_mul (log_two_le_log_prime_rational_projection_lattice_bounds P) h.le hη.le ((Real.log_pos one_lt_two).le.trans (log_two_le_log_prime_rational_projection_lattice_bounds P))

theorem integral_basis_existence_result_rational_projection_lattice_bounds : integral_extension_automorphism := by
  intro f X η hf hs hX hη
  have hc : 0 < η * Real.log 2 := mul_pos hη (Real.log_pos one_lt_two)
  have ev := hs.tendsto_cofinite_zero.eventually (gt_mem_nhds hc)
  have hfin : {P : Nat.Primes | η < f P}.Finite :=
    (Filter.eventually_cofinite.1 ev).subset fun P hP => not_lt.2 (eta_log_two_le_log_prime_mul_f hη P hP)
  refine ⟨hfin.toFinset, ?_, fun P hP => ?_⟩
  · rw [le_div_iff₀ hc]
    calc (hfin.toFinset.card : ℝ) * (η * Real.log 2) = ∑ P ∈ hfin.toFinset, η * Real.log 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ P ∈ hfin.toFinset, Real.log (P : ℕ) * f P :=
          Finset.sum_le_sum fun P hP => eta_log_two_le_log_prime_mul_f hη P (hfin.mem_toFinset.1 hP)
      _ ≤ ∑' P : Nat.Primes, Real.log (P : ℕ) * f P :=
          hs.sum_le_tsum _ fun P _ => mul_nonneg ((Real.log_pos one_lt_two).le.trans (log_two_le_log_prime_rational_projection_lattice_bounds P)) (hf P)
      _ ≤ X := hX
  · by_contra h
    exact hP (hfin.mem_toFinset.2 (not_le.1 h))

theorem finite_prime_sum_large_values_bound_rational_projection_lattice_bounds_2 : finite_prime_sum_large_values_bound_rational_projection_lattice_bounds_3 := by
  classical
  intro s f X η hf hX hη
  have hc : 0 < η * Real.log 2 := mul_pos hη (Real.log_pos one_lt_two)
  refine ⟨s.filter fun P => η < f P, Finset.filter_subset _ _, ?_, fun P hPs hP => ?_⟩
  · rw [le_div_iff₀ hc]
    calc ((s.filter fun P => η < f P).card : ℝ) * (η * Real.log 2)
          = ∑ P ∈ s.filter fun P => η < f P, η * Real.log 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ P ∈ s.filter fun P => η < f P, Real.log (P : ℕ) * f P :=
          Finset.sum_le_sum fun P hP => eta_log_two_le_log_prime_mul_f hη P (Finset.mem_filter.1 hP).2
      _ ≤ ∑ P ∈ s, Real.log (P : ℕ) * f P :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun P hP _ =>
            mul_nonneg ((Real.log_pos one_lt_two).le.trans (log_two_le_log_prime_rational_projection_lattice_bounds P)) (hf P hP)
      _ ≤ X := hX
  · by_contra h
    exact hP (Finset.mem_filter.2 ⟨hPs, not_le.1 h⟩)

private theorem satisfies_implies_nonempty {α : Type} {q : α → Prop} : ∀ {x : boolean_formula α}, x.holds_free_lattice_evaluation q → ∃ a, q a
  | .atom a, h => ⟨a, h⟩
  | .sup x _, h => satisfies_implies_nonempty (x := x) h.1
  | .inf x _, h => satisfies_implies_nonempty (x := x) h.1

private theorem prime_set_cardinality_bound_rational_projection_lattice_bounds (kt_bound : integral_extension_automorphism) (hI : full_sum_bounds_and_degree_inequality) (hW : tree_eval_degree_bound) (A : adelic_structure) (d : entropy_structure A) {α : Type}
    (f : α → A.M.Sub Unit) (D η N : ℝ) (hη : 0 < η) (hD : 0 ≤ D + 4) (x : boolean_formula α)
    (hx : x.holds_free_lattice_evaluation (fun a => A.sub_module_closure_inductive (f a) ∧ -D ≤ d.deg (f a))) (hN : (tree_leaf_count_rational_projection_lattice_bounds x : ℝ) ≤ N) :
    ∃ B : Finset Nat.Primes, (B.card : ℝ) ≤ ((tree_leaf_count_rational_projection_lattice_bounds x : ℝ) - 1) * ((4 + N * (D + 4)) / (η * Real.log 2)) ∧
      ∀ P, P ∉ B → tree_local_correction_sum A P f x ≤ ((tree_leaf_count_rational_projection_lattice_bounds x : ℝ) - 1) * η := by
  classical
  induction x with
  | atom a =>
    refine ⟨∅, ?_, fun P _ => ?_⟩
    · change ((∅ : Finset Nat.Primes).card : ℝ) ≤ (((1 : ℕ) : ℝ) - 1) * _
      simp
    · change (0 : ℝ) ≤ (((1 : ℕ) : ℝ) - 1) * η
      simp
  | sup y z ih ih' =>
    have en : ((tree_leaf_count_rational_projection_lattice_bounds (boolean_formula.sup y z) : ℕ) : ℝ) = tree_leaf_count_rational_projection_lattice_bounds y + tree_leaf_count_rational_projection_lattice_bounds z := by
      change ((tree_leaf_count_rational_projection_lattice_bounds y + tree_leaf_count_rational_projection_lattice_bounds z : ℕ) : ℝ) = _
      push_cast; rfl
    have hN' : (tree_leaf_count_rational_projection_lattice_bounds y : ℝ) + tree_leaf_count_rational_projection_lattice_bounds z ≤ N := en ▸ hN
    have leaf_count_nonneg : (0 : ℝ) ≤ tree_leaf_count_rational_projection_lattice_bounds y := Nat.cast_nonneg _
    have trivial_property_of_type_with_witness : (0 : ℝ) ≤ tree_leaf_count_rational_projection_lattice_bounds z := Nat.cast_nonneg _
    obtain ⟨h_inductive_bound, eval_ne_zero, hy⟩ := ih hx.1 (by linarith)
    obtain ⟨compatible_homomorphism_data, h_fiber_eq, hz⟩ := ih' hx.2 (by linarith)
    obtain ⟨weight_value_nonzero_at, vanishing_on_invertible_R_matrices⟩ := hW A d α f D y hx.1
    obtain ⟨wz, decode_integer_from_nat⟩ := hW A d α f D z hx.2
    obtain ⟨-, hi, -, -⟩ := hI A d _ _ weight_value_nonzero_at wz
    unfold full_log_weighted_sum at hi
    have h_nonneg_product_11 : ((tree_leaf_count_rational_projection_lattice_bounds y : ℝ) + tree_leaf_count_rational_projection_lattice_bounds z) * (D + 4) ≤ N * (D + 4) := mul_le_mul_of_nonneg_right hN' hD
    obtain ⟨top_element_construction_elements_and_measures, h_ball_open, ho⟩ := kt_bound (fun P => A.prime_join_defect P (y.eval f) (z.eval f)) (4 + N * (D + 4)) η
      (fun P => ENNReal.toReal_nonneg) (translated_relation_scaled_measure.prime_log_weighted_summable d weight_value_nonzero_at wz) (by
        show ∑' P : Nat.Primes, Real.log (P : ℕ) * A.prime_join_defect P (y.eval f) (z.eval f) ≤ _
        linarith) hη
    refine ⟨h_inductive_bound ∪ compatible_homomorphism_data ∪ top_element_construction_elements_and_measures, ?_, fun P hP => ?_⟩
    · have c1 := Finset.card_union_le (h_inductive_bound ∪ compatible_homomorphism_data) top_element_construction_elements_and_measures
      have c2 := Finset.card_union_le h_inductive_bound compatible_homomorphism_data
      have hc : ((h_inductive_bound ∪ compatible_homomorphism_data ∪ top_element_construction_elements_and_measures).card : ℝ) ≤ h_inductive_bound.card + compatible_homomorphism_data.card + top_element_construction_elements_and_measures.card := by
        exact_mod_cast c1.trans (Nat.add_le_add_right c2 _)
      rw [en]
      linarith
    · simp only [Finset.mem_union, not_or] at hP
      have e1 := hy P hP.1.1
      have e2 := hz P hP.1.2
      have eval_rename_sum_inr_eq_aeval_map : A.prime_join_defect P (y.eval f) (z.eval f) ≤ η := ho P hP.2
      change tree_local_correction_sum A P f y + tree_local_correction_sum A P f z + A.prime_join_defect P (y.eval f) (z.eval f) ≤ _
      rw [en]
      linarith
  | inf y z ih ih' =>
    have en : ((tree_leaf_count_rational_projection_lattice_bounds (boolean_formula.inf y z) : ℕ) : ℝ) = tree_leaf_count_rational_projection_lattice_bounds y + tree_leaf_count_rational_projection_lattice_bounds z := by
      change ((tree_leaf_count_rational_projection_lattice_bounds y + tree_leaf_count_rational_projection_lattice_bounds z : ℕ) : ℝ) = _
      push_cast; rfl
    have hN' : (tree_leaf_count_rational_projection_lattice_bounds y : ℝ) + tree_leaf_count_rational_projection_lattice_bounds z ≤ N := en ▸ hN
    have leaf_count_nonneg : (0 : ℝ) ≤ tree_leaf_count_rational_projection_lattice_bounds y := Nat.cast_nonneg _
    have trivial_property_of_type_with_witness : (0 : ℝ) ≤ tree_leaf_count_rational_projection_lattice_bounds z := Nat.cast_nonneg _
    obtain ⟨h_inductive_bound, eval_ne_zero, hy⟩ := ih hx.1 (by linarith)
    obtain ⟨compatible_homomorphism_data, h_fiber_eq, hz⟩ := ih' hx.2 (by linarith)
    obtain ⟨weight_value_nonzero_at, vanishing_on_invertible_R_matrices⟩ := hW A d α f D y hx.1
    obtain ⟨wz, decode_integer_from_nat⟩ := hW A d α f D z hx.2
    obtain ⟨-, hi, -, -⟩ := hI A d _ _ weight_value_nonzero_at wz
    unfold full_log_weighted_sum at hi
    have h_nonneg_product_11 : ((tree_leaf_count_rational_projection_lattice_bounds y : ℝ) + tree_leaf_count_rational_projection_lattice_bounds z) * (D + 4) ≤ N * (D + 4) := mul_le_mul_of_nonneg_right hN' hD
    obtain ⟨top_element_construction_elements_and_measures, h_ball_open, ho⟩ := kt_bound (fun P => A.prime_join_defect P (y.eval f) (z.eval f)) (4 + N * (D + 4)) η
      (fun P => ENNReal.toReal_nonneg) (translated_relation_scaled_measure.prime_log_weighted_summable d weight_value_nonzero_at wz) (by
        show ∑' P : Nat.Primes, Real.log (P : ℕ) * A.prime_join_defect P (y.eval f) (z.eval f) ≤ _
        linarith) hη
    refine ⟨h_inductive_bound ∪ compatible_homomorphism_data ∪ top_element_construction_elements_and_measures, ?_, fun P hP => ?_⟩
    · have c1 := Finset.card_union_le (h_inductive_bound ∪ compatible_homomorphism_data) top_element_construction_elements_and_measures
      have c2 := Finset.card_union_le h_inductive_bound compatible_homomorphism_data
      have hc : ((h_inductive_bound ∪ compatible_homomorphism_data ∪ top_element_construction_elements_and_measures).card : ℝ) ≤ h_inductive_bound.card + compatible_homomorphism_data.card + top_element_construction_elements_and_measures.card := by
        exact_mod_cast c1.trans (Nat.add_le_add_right c2 _)
      rw [en]
      linarith
    · simp only [Finset.mem_union, not_or] at hP
      have e1 := hy P hP.1.1
      have e2 := hz P hP.1.2
      have eval_rename_sum_inr_eq_aeval_map : A.prime_join_defect P (y.eval f) (z.eval f) ≤ η := ho P hP.2
      change tree_local_correction_sum A P f y + tree_local_correction_sum A P f z + A.prime_join_defect P (y.eval f) (z.eval f) ≤ _
      rw [en]
      linarith

theorem lifting_from_hypotheses_rational_projection_lattice_bounds : full_chain_implication_rational_projection_lattice_bounds := by
  intro kt_bound hI hW A d α f D η x hx hη
  obtain ⟨a, q_coeff_base, ha⟩ := satisfies_implies_nonempty hx
  have hD : 0 ≤ D := by linarith [d.nonpos _ q_coeff_base]
  obtain ⟨B, hB, hP⟩ := prime_set_cardinality_bound_rational_projection_lattice_bounds kt_bound hI hW A d f D η (tree_leaf_count_rational_projection_lattice_bounds x) hη (by linarith) x hx le_rfl
  have hn : (0 : ℝ) ≤ tree_leaf_count_rational_projection_lattice_bounds x := Nat.cast_nonneg _
  have hK : 0 ≤ (4 + (tree_leaf_count_rational_projection_lattice_bounds x : ℝ) * (D + 4)) / (η * Real.log 2) :=
    div_nonneg (add_nonneg (by norm_num) (mul_nonneg hn (by linarith)))
      (mul_pos hη (Real.log_pos one_lt_two)).le
  refine ⟨B, ?_, fun P h => (hP P h).trans (by linarith)⟩
  rw [mul_div_assoc]
  linarith

end bounded_height_framework.E.strong_approximation_and_wronskian_axioms_bundle
