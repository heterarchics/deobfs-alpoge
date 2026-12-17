module

public import Proofs.coprime_log_sum_bounds
public import Proofs.matrix_filtration_eigenvalue
public import Proofs.node_energy_heights
public import Proofs.arithmetic_existence_coprime

@[expose] public section

noncomputable section

namespace spectral_character_approximation.arithmetic_geometry_heights.coprime_edge_log_sum_bounds

open entropy_decomposition_determinant entropy_decomposition_determinant.matroid_structure_entropy_decomposition_determinant_3 entropy_decomposition_determinant.matrix_step_filtration_foundations Matrix Polynomial normed_smul_metric_space spectral_character_approximation.arithmetic_geometry_heights

variable {A : matroid_structure_entropy_decomposition_determinant_3} {k : ℕ} (F : labeled_edge_structure A k)

theorem log_product_formula_coprime_edge_log_sum_bounds {a : ℕ} (ha : 1 ≤ a) (hu : ∀ w v, F.u a w v ≠ 0) (c : Fin k) (n : ℕ) :
    Real.log (F.weighted_product_definition a c n) = ((2 * n + 1 - n / k : ℕ) : ℝ) * Real.log a +
      ∑ m ∈ (Finset.range n).filter (fun m => F.fin_cyclic_shift c m ≠ F.fin_cyclic_shift c n),
        Real.log |((F.node (F.fin_cyclic_shift c n) - F.node (F.fin_cyclic_shift c m) : ℤ) : ℝ)| -
      ((2 * F.pair_relation_def : ℕ) : ℝ) * ∑ v, Real.log |((F.u a (F.fin_cyclic_shift c n) v : ℤ) : ℝ)| := by
  have hne1 : ∀ m ∈ (Finset.range n).filter (fun m => F.fin_cyclic_shift c m ≠ F.fin_cyclic_shift c n),
      |((F.node (F.fin_cyclic_shift c n) - F.node (F.fin_cyclic_shift c m) : ℤ) : ℝ)| ≠ 0 := fun m hm => by
    have h := (Finset.mem_filter.1 hm).2
    have : F.node (F.fin_cyclic_shift c n) ≠ F.node (F.fin_cyclic_shift c m) := fun e => h (F.inj e).symm
    exact abs_ne_zero.2 (Int.cast_ne_zero.2 (sub_ne_zero.2 this))
  have hne2 : ∀ v, |((F.u a (F.fin_cyclic_shift c n) v : ℤ) : ℝ)| ≠ 0 := fun v =>
    abs_ne_zero.2 (Int.cast_ne_zero.2 (hu _ v))
  have ha0 : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  unfold labeled_edge_structure.weighted_product_definition
  rw [Real.log_mul (mul_ne_zero (pow_ne_zero _ ha0) (Finset.prod_ne_zero_iff.2 hne1))
      (Finset.prod_ne_zero_iff.2 fun v _ => zpow_ne_zero _ (hne2 v)),
    Real.log_mul (pow_ne_zero _ ha0) (Finset.prod_ne_zero_iff.2 hne1), Real.log_pow,
    Real.log_prod hne1, Real.log_prod (fun v _ => zpow_ne_zero _ (hne2 v))]
  simp only [Real.log_zpow, Finset.mul_sum]
  push_cast
  simp only [neg_mul, Finset.sum_neg_distrib]
  ring

theorem weighted_log_product_inequality (d : entropy_structure A) {a : ℕ} (ha : 1 ≤ a) (hu : ∀ w v, F.u a w v ≠ 0) (c : Fin k)
    (n : Fin (k * (2 * F.pair_relation_def))) :
    ((2 * (n : ℕ) + 1 - (n : ℕ) / k : ℕ) : ℝ) * F.E.density_x (k * (2 * F.pair_relation_def) - n) * Real.log a +
        F.E.density_x (k * (2 * F.pair_relation_def) - n) * ∑ m ∈ (Finset.range n).filter (fun m => F.fin_cyclic_shift c m ≠ F.fin_cyclic_shift c n),
          Real.log |((F.node (F.fin_cyclic_shift c n) - F.node (F.fin_cyclic_shift c m) : ℤ) : ℝ)| -
        ∑ v, Real.log |((F.u a (F.fin_cyclic_shift c n) v : ℤ) : ℝ)| * F.f_i v n ≤
      F.E.density_x (k * (2 * F.pair_relation_def) - n) * Real.log (F.weighted_product_definition a c n) +
        A.delta_i (row_vector_from_pair (F.def_height_bounds_and_constructions_3 a (F.fin_cyclic_shift c n)) (k * (2 * F.pair_relation_def) - n)) (F.E.step_infimum_submodule (k * (2 * F.pair_relation_def) - n)) := by
  have he1 : 1 ≤ k * (2 * F.pair_relation_def) - (n : ℕ) := by have := n.2; omega
  have e2_intertwining : k * (2 * F.pair_relation_def) - (n : ℕ) ≤ 2 * F.E.total_rank_sum :=
    calc k * (2 * F.pair_relation_def) - (n : ℕ) ≤ k * (2 * F.pair_relation_def) := Nat.sub_le _ _
      _ = 2 * F.E.total_rank_sum := by rw [e_equals_k_times_f]; ring
  obtain ⟨cc, hc1, -, hc3⟩ := arithmetic_background_existence d F.E (coprime_pair_from_projective_construction F a (F.fin_cyclic_shift c n))
    (E_nonvanishing F ha hu (F.fin_cyclic_shift c n)) he1 e2_intertwining
  have hρ : (F.E.make_bound_element (k * (2 * F.pair_relation_def) - n)).rank_in_subset = F.E.density_x (k * (2 * F.pair_relation_def) - n) :=
    F.E.tomatrix_step_function_data_structure.eq_step_submodule_rank_defects _
  have hlu : ∀ v, 0 ≤ Real.log |((F.u a (F.fin_cyclic_shift c n) v : ℤ) : ℝ)| := fun v =>
    Real.log_nonneg (by exact_mod_cast Int.one_le_abs (hu _ v))
  have h_s_c_ne_zero : ∀ v, ((2 * F.pair_relation_def : ℕ) : ℝ) * F.E.density_x (k * (2 * F.pair_relation_def) - n) - F.f_i v n ≤ cc v := fun v => by
    have h := hc1 v
    rw [F.r_formula_explicit_invariants v, hρ] at h
    simp only [labeled_edge_structure.f_i]
    rw [hρ]
    push_cast
    linarith
  have hsum : ∑ v, Real.log |((F.u a (F.fin_cyclic_shift c n) v : ℤ) : ℝ)| *
      (((2 * F.pair_relation_def : ℕ) : ℝ) * F.E.density_x (k * (2 * F.pair_relation_def) - n) - F.f_i v n) ≤
      A.delta_i (row_vector_from_pair (F.def_height_bounds_and_constructions_3 a (F.fin_cyclic_shift c n)) (k * (2 * F.pair_relation_def) - n)) (F.E.step_infimum_submodule (k * (2 * F.pair_relation_def) - n)) := by
    refine le_trans (Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (h_s_c_ne_zero v) (hlu v)) ?_
    simpa only [u_composition_identity] using hc3
  have hsplit : ∑ v, Real.log |((F.u a (F.fin_cyclic_shift c n) v : ℤ) : ℝ)| *
      (((2 * F.pair_relation_def : ℕ) : ℝ) * F.E.density_x (k * (2 * F.pair_relation_def) - n) - F.f_i v n) =
      ((2 * F.pair_relation_def : ℕ) : ℝ) * F.E.density_x (k * (2 * F.pair_relation_def) - n) * ∑ v, Real.log |((F.u a (F.fin_cyclic_shift c n) v : ℤ) : ℝ)| -
        ∑ v, Real.log |((F.u a (F.fin_cyclic_shift c n) v : ℤ) : ℝ)| * F.f_i v n := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun v _ => by ring
  rw [log_product_formula_coprime_edge_log_sum_bounds F ha hu c n]
  rw [hsplit] at hsum
  linarith

def auxiliary_weighted_sum (a n : ℕ) (w : Fin k) : ℝ :=
  ((2 * n + 1 - n / k : ℕ) : ℝ) * F.E.density_x (k * (2 * F.pair_relation_def) - n) * Real.log a +
    ((n : ℝ) / k - 1) * F.E.density_x (k * (2 * F.pair_relation_def) - n) * F.fiber_weighted_sum w -
    ∑ v ∈ Finset.univ.erase w, (Real.log a + Real.log |((F.node w - F.node v : ℤ) : ℝ)| +
      1 / |((F.node w - F.node v : ℤ) : ℝ)|) * F.f_i v n

theorem auxiliary_sum_upper_bound (d : entropy_structure A) {a : ℕ} (ha : 1 ≤ a) (hu : ∀ w v, F.u a w v ≠ 0) (c : Fin k)
    (n : Fin (k * (2 * F.pair_relation_def))) :
    auxiliary_weighted_sum F a n (F.fin_cyclic_shift c n) ≤
      F.E.density_x (k * (2 * F.pair_relation_def) - n) * Real.log (F.weighted_product_definition a c n) +
        A.delta_i (row_vector_from_pair (F.def_height_bounds_and_constructions_3 a (F.fin_cyclic_shift c n)) (k * (2 * F.pair_relation_def) - n)) (F.E.step_infimum_submodule (k * (2 * F.pair_relation_def) - n)) := by
  have height_bound_bilinear := weighted_log_product_inequality F d ha hu c n
  set w := F.fin_cyclic_shift c n with hw
  have h_delta_bound_3 : 0 ≤ F.E.density_x (k * (2 * F.pair_relation_def) - n) := nonneg_exponent_under_edge F (E_nonvanishing F ha hu w) _
  have hi : ((n : ℝ) / k - 1) * F.fiber_weighted_sum w ≤ ∑ m ∈ (Finset.range n).filter (fun m => F.fin_cyclic_shift c m ≠ w),
      Real.log |((F.node w - F.node (F.fin_cyclic_shift c m) : ℤ) : ℝ)| := by
    rw [log_sum_expansion, Finset.mul_sum, ← Finset.sum_fiberwise_of_maps_to (t := Finset.univ.erase w)
      (g := fun m => F.fin_cyclic_shift c m) (fun m hm => Finset.mem_erase.2 ⟨(Finset.mem_filter.1 hm).2, Finset.mem_univ _⟩)]
    refine Finset.sum_le_sum fun y hy => ?_
    have hyw : y ≠ w := Finset.ne_of_mem_erase hy
    have kernel_nonzero_2 : F.node w ≠ F.node y := fun h => hyw (F.inj h).symm
    have hl : 0 ≤ Real.log |((F.node w - F.node y : ℤ) : ℝ)| :=
      Real.log_nonneg (by exact_mod_cast Int.one_le_abs (sub_ne_zero.2 kernel_nonzero_2))
    rw [Finset.sum_congr rfl (g := fun _ => Real.log |((F.node w - F.node y : ℤ) : ℝ)|)
      (fun m hm => by rw [(Finset.mem_filter.1 hm).2]), Finset.sum_const, nsmul_eq_mul]
    have hcard : (((Finset.range n).filter (fun m => F.fin_cyclic_shift c m ≠ w)).filter (fun m => F.fin_cyclic_shift c m = y)).card =
        ((Finset.range n).filter (fun m => F.fin_cyclic_shift c m = y)).card := by
      congr 1
      ext m
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨⟨h1, _⟩, h3⟩
        exact ⟨h1, h3⟩
      · rintro ⟨h1, h3⟩
        exact ⟨⟨h1, fun e => hyw (h3.symm.trans e)⟩, h3⟩
    rw [hcard]
    exact mul_le_mul_of_nonneg_right (F.F_fiber_lower_bound c n y) hl
  have hii : ∑ v, Real.log |((F.u a w v : ℤ) : ℝ)| * F.f_i v n ≤
      ∑ v ∈ Finset.univ.erase w, (Real.log a + Real.log |((F.node w - F.node v : ℤ) : ℝ)| +
        1 / |((F.node w - F.node v : ℤ) : ℝ)|) * F.f_i v n := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ w)]
    have h1 : F.u a w w = 1 := by simp [labeled_edge_structure.u]
    rw [h1]
    simp only [Int.cast_one, abs_one, Real.log_one, zero_mul, zero_add]
    exact Finset.sum_le_sum fun v boolean_component_weight =>
      mul_le_mul_of_nonneg_right (F.log_u_upper_bound ha (Finset.ne_of_mem_erase boolean_component_weight).symm) (F.entropy_bound_nonneg v n)
  have hi' := mul_le_mul_of_nonneg_left hi h_delta_bound_3
  unfold auxiliary_weighted_sum
  linarith

end spectral_character_approximation.arithmetic_geometry_heights.coprime_edge_log_sum_bounds
