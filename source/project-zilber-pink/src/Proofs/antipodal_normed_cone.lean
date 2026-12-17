module

public import Proofs.normed_cone_structure

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
universe u

namespace normed_smul_metric_space
variable {X : Type*} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X] {n n' x y z : X}

private theorem dist_midpoint_triangle (z x y : X) : fin_sum_inclusion x z + fin_sum_inclusion y z ≤ fin_sum_inclusion (x ⊞₂ y) z := by
  simpa only [hermitian_trace_form_symmetric _ z] using normed_smul_metric_space.additive_pairing z x y

private theorem norm_sq_eq_imp_eq {x y : X} (h : p_adic_norm_formula x ^ 2 = p_adic_norm_formula y ^ 2) : p_adic_norm_formula x = p_adic_norm_formula y :=
  (pow_left_inj₀ (norm_nonneg_normed_cone_structure_3 _) (norm_nonneg_normed_cone_structure_3 _) two_ne_zero).1 h

theorem antipodal_properties (h : n ⊞₂ n' = 0) :
    p_adic_norm_formula n' = p_adic_norm_formula n ∧ fin_sum_inclusion n n' = -p_adic_norm_formula n ^ 2 ∧ dist n n' = 2 * p_adic_norm_formula n := by
  have h1 : p_adic_norm_formula n' = p_adic_norm_formula n := by rw [← dist_op_right n n', h]; rfl
  have h2 : fin_sum_inclusion n n' = -p_adic_norm_formula n ^ 2 := by
    have e := norm_sq_expansion n n'
    norm_num [h, h1] at e; linarith
  refine ⟨h1, h2, (pow_left_inj₀ dist_nonneg (by linarith [norm_nonneg_normed_cone_structure_3 n]) two_ne_zero).1 ?_⟩
  rw [dist_sq_expansion_normed_cone_structure, h1, h2]; ring

theorem antipodal_converse (h : p_adic_norm_formula n' = p_adic_norm_formula n) (h' : fin_sum_inclusion n n' ≤ -p_adic_norm_formula n ^ 2) : n ⊞₂ n' = 0 := by
  refine (op_characterization (w := 0) (by simp [norm_nonneg_normed_cone_structure_3]) ?_).symm
  rw [zero_cone_shift_subtraction_properties, zero_cone_shift_subtraction_properties, norm_sq_expansion, h]; linarith

theorem antipodal_smul (h : n ⊞₂ n' = 0) (a : ℝ≥0) : a • n ⊞₂ a • n' = 0 := by
  rw [← box_equivariant, h, smul_zero_eq_zero_normed_cone_structure_3]

theorem antipodal_inner_product_nonpos (h : n ⊞₂ n' = 0) (z : X) : fin_sum_inclusion z n + fin_sum_inclusion z n' ≤ 0 := by
  simpa [h] using normed_smul_metric_space.additive_pairing z n n'

theorem valid_params_probabilistic_independence_bounds.symm (h : valid_params_probabilistic_independence_bounds n n' z) : valid_params_probabilistic_independence_bounds n' n z := (add_comm _ _).trans h

theorem relation_at_zero (n n' : X) : valid_params_probabilistic_independence_bounds n n' 0 := by simp [valid_params_probabilistic_independence_bounds]

theorem zero_mem_congruence_set_proved (h : n ⊞₂ n' = 0) : valid_params_probabilistic_independence_bounds n n' n := by
  simp [valid_params_probabilistic_independence_bounds, norm_sq_eq_sq_norm, (antipodal_properties h).2.1]

theorem valid_params_probabilistic_independence_bounds.smul (hz : valid_params_probabilistic_independence_bounds n n' z) (a : ℝ≥0) : valid_params_probabilistic_independence_bounds n n' (a • z) := by
  simp_all [valid_params_probabilistic_independence_bounds, inner_smul_left_nnreal, ← mul_add]

theorem valid_params_probabilistic_independence_bounds.relation_smul_left (hz : valid_params_probabilistic_independence_bounds n n' z) (a : ℝ≥0) : valid_params_probabilistic_independence_bounds (a • n) (a • n') z := by
  simp_all [valid_params_probabilistic_independence_bounds, inner_smul_right_normed_cone_structure, ← mul_add]

theorem valid_params_probabilistic_independence_bounds.box (h : n ⊞₂ n' = 0) (hx : valid_params_probabilistic_independence_bounds n n' x) (hy : valid_params_probabilistic_independence_bounds n n' y) : valid_params_probabilistic_independence_bounds n n' (x ⊞₂ y) := by
  unfold valid_params_probabilistic_independence_bounds at *
  linarith [dist_midpoint_triangle n x y, dist_midpoint_triangle n' x y, antipodal_inner_product_nonpos h (x ⊞₂ y)]

theorem relation_set_is_closed (n n' : X) : IsClosed {z | valid_params_probabilistic_independence_bounds n n' z} :=
  isClosed_eq ((continuous_inner_product_identities_2.comp (.prodMk_left n)).add (continuous_inner_product_identities_2.comp (.prodMk_left n')))
    continuous_const

theorem relation_set_is_compact (h : n ⊞₂ n' = 0) : katet_metric_space.closed_convex_nonempty {z | valid_params_probabilistic_independence_bounds n n' z} :=
  ⟨relation_set_is_closed n n',
    convex_cone_closed_under_midpoint_sum (fun a _ hz => valid_params_probabilistic_independence_bounds.smul hz a) (fun _ hx _ hy => valid_params_probabilistic_independence_bounds.box h hx hy),
    ⟨0, relation_at_zero n n'⟩⟩

theorem valid_params_probabilistic_independence_bounds.bilinear_addition_formula (h : n ⊞₂ n' = 0) (hx : valid_params_probabilistic_independence_bounds n n' x) (hy : valid_params_probabilistic_independence_bounds n n' y) :
    fin_sum_inclusion n (x ⊞₂ y) = fin_sum_inclusion n x + fin_sum_inclusion n y := by
  have h_frame_integral := hx.box h hy
  unfold valid_params_probabilistic_independence_bounds at *
  rw [hermitian_trace_form_symmetric n (x ⊞₂ y), hermitian_trace_form_symmetric n x, hermitian_trace_form_symmetric n y]
  linarith [dist_midpoint_triangle n x y, dist_midpoint_triangle n' x y]

theorem valid_params_probabilistic_independence_bounds.of_stab (h : n ⊞₂ n' = 0) (hx : valid_params_probabilistic_independence_bounds n n' x) : x ⊞₂ n ⊞₂ n' = x := by
  have h' : n' ⊞₂ n = 0 := op_commutativity n n' ▸ h
  obtain ⟨h_red, hnn, -⟩ := antipodal_properties h
  have e := valid_params_probabilistic_independence_bounds.bilinear_addition_formula h' hx.symm (zero_mem_congruence_set_proved h).symm
  unfold valid_params_probabilistic_independence_bounds at hx
  have sq : p_adic_norm_formula (x ⊞₂ n ⊞₂ n') ^ 2 = p_adic_norm_formula x ^ 2 := by
    rw [norm_sq_expansion, norm_sq_expansion, h_red]; linarith [hermitian_trace_form_symmetric (x ⊞₂ n) n', hermitian_trace_form_symmetric n' x, hermitian_trace_form_symmetric n' n]
  refine (op_characterization (norm_sq_eq_imp_eq sq).ge ?_).symm
  rw [sq]; linarith [normed_smul_metric_space.additive_pairing x x n, norm_sq_eq_sq_norm x]

theorem valid_params_probabilistic_independence_bounds.additive_pairing (h : n ⊞₂ n' = 0) (hx : valid_params_probabilistic_independence_bounds n n' x) (hz : valid_params_probabilistic_independence_bounds n n' z) :
    fin_sum_inclusion z (x ⊞₂ n) = fin_sum_inclusion z x + fin_sum_inclusion z n := by
  have c := normed_smul_metric_space.additive_pairing z (x ⊞₂ n) n'
  rw [hx.of_stab h] at c
  unfold valid_params_probabilistic_independence_bounds at hz
  linarith [normed_smul_metric_space.additive_pairing z x n]

theorem valid_params_probabilistic_independence_bounds.shift_preserves_distance_orthogonal_shift_algebra (h : n ⊞₂ n' = 0) (hx : valid_params_probabilistic_independence_bounds n n' x) (hy : valid_params_probabilistic_independence_bounds n n' y) :
    dist (x ⊞₂ n) (y ⊞₂ n) = dist x y := by
  refine le_antisymm (by simpa using normed_smul_metric_space.shift_preserves_distance_orthogonal_shift_algebra x n y n) ?_
  simpa [hx.of_stab h, hy.of_stab h] using normed_smul_metric_space.shift_preserves_distance_orthogonal_shift_algebra (x ⊞₂ n) n' (y ⊞₂ n) n'

theorem valid_params_probabilistic_independence_bounds.shift_associativity (h : n ⊞₂ n' = 0) (hx : valid_params_probabilistic_independence_bounds n n' x) (hy : valid_params_probabilistic_independence_bounds n n' y) :
    x ⊞₂ y ⊞₂ n = x ⊞₂ (y ⊞₂ n) := by
  have e1 := valid_params_probabilistic_independence_bounds.bilinear_addition_formula h hx hy
  have e2 := valid_params_probabilistic_independence_bounds.additive_pairing h hy hx
  have := norm_sq_expansion (x ⊞₂ y) n
  have := norm_sq_expansion x y
  have := hermitian_trace_form_symmetric (x ⊞₂ y) n
  have := hermitian_trace_form_symmetric n x
  have := hermitian_trace_form_symmetric n y
  have sq : p_adic_norm_formula (x ⊞₂ y ⊞₂ n) ^ 2 = p_adic_norm_formula (x ⊞₂ (y ⊞₂ n)) ^ 2 := by
    linarith [norm_sq_expansion x (y ⊞₂ n), norm_sq_expansion y n]
  refine op_characterization (norm_sq_eq_imp_eq sq).le ?_
  rw [← sq]
  linarith [hermitian_trace_form_symmetric (x ⊞₂ y ⊞₂ n) x, normed_smul_metric_space.additive_pairing x (x ⊞₂ y) n, normed_smul_metric_space.additive_pairing x x y, norm_sq_eq_sq_norm x,
    hermitian_trace_form_symmetric (x ⊞₂ y ⊞₂ n) (y ⊞₂ n), normed_smul_metric_space.additive_pairing (y ⊞₂ n) (x ⊞₂ y) n, normed_smul_metric_space.additive_pairing (y ⊞₂ n) x y,
    hermitian_trace_form_symmetric (y ⊞₂ n) x, hermitian_trace_form_symmetric (y ⊞₂ n) y, normed_smul_metric_space.additive_pairing y y n, norm_sq_eq_sq_norm y,
    hermitian_trace_form_symmetric (y ⊞₂ n) n, normed_smul_metric_space.additive_pairing n y n, norm_sq_eq_sq_norm n]

theorem valid_params_probabilistic_independence_bounds.scalar_multiple_compatibility (h : n ⊞₂ n' = 0) (hx : valid_params_probabilistic_independence_bounds n n' x) (a b : ℝ≥0) :
    x ⊞₂ a • n ⊞₂ b • n = x ⊞₂ (a + b) • n ∧ x ⊞₂ (a + b) • n ⊞₂ b • n' = x ⊞₂ a • n := by
  have hb := antipodal_smul h b
  have hxb : valid_params_probabilistic_independence_bounds (b • n) (b • n') x := hx.relation_smul_left b
  have hab : valid_params_probabilistic_independence_bounds (b • n) (b • n') (a • n) := ((zero_mem_congruence_set_proved h).smul a).relation_smul_left b
  have first : x ⊞₂ a • n ⊞₂ b • n = x ⊞₂ (a + b) • n := by
    rw [hxb.shift_associativity hb hab, op_smul_add]
  exact ⟨first, first ▸ (hxb.box hb hab).of_stab hb⟩

theorem relation_pair_compatibility {m m' : X} (h : n ⊞₂ n' = 0) (hm : m ⊞₂ m' = 0) (h₁ : valid_params_probabilistic_independence_bounds n n' m)
    (h₂ : valid_params_probabilistic_independence_bounds n n' m') :
    (m ⊞₂ n) ⊞₂ (m' ⊞₂ n') = 0 ∧ ∀ z, valid_params_probabilistic_independence_bounds n n' z → valid_params_probabilistic_independence_bounds m m' z → valid_params_probabilistic_independence_bounds (m ⊞₂ n) (m' ⊞₂ n') z := by
  have h' : n' ⊞₂ n = 0 := op_commutativity n n' ▸ h
  have hn := zero_mem_congruence_set_proved h
  obtain ⟨nn, star_dot_self_ne_zero, -⟩ := antipodal_properties h
  obtain ⟨mm, h_dist_zero_witness, -⟩ := antipodal_properties hm
  have k : fin_sum_inclusion n m + fin_sum_inclusion n m' = 0 := by rw [← valid_params_probabilistic_independence_bounds.bilinear_addition_formula h h₁ h₂, hm, inner_zero_right_normed_cone_structure_3]
  have e₁ : fin_sum_inclusion m n + fin_sum_inclusion m n' = 0 := h₁
  have e₂ : fin_sum_inclusion m' n + fin_sum_inclusion m' n' = 0 := h₂
  have sq : p_adic_norm_formula (m' ⊞₂ n') ^ 2 = p_adic_norm_formula (m ⊞₂ n) ^ 2 := by
    rw [norm_sq_expansion, norm_sq_expansion, nn, mm]; linarith [hermitian_trace_form_symmetric m' n, hermitian_trace_form_symmetric n m]
  have f1 := valid_params_probabilistic_independence_bounds.additive_pairing h h₁ h₂
  have f2 := valid_params_probabilistic_independence_bounds.additive_pairing h' h₂.symm (h₁.box h hn).symm
  have l_fixes_vector_c := valid_params_probabilistic_independence_bounds.bilinear_addition_formula h' h₁.symm hn.symm
  refine ⟨antipodal_converse (norm_sq_eq_imp_eq sq) ?_, ?_⟩
  · linarith [norm_sq_expansion m n, hermitian_trace_form_symmetric (m ⊞₂ n) m', hermitian_trace_form_symmetric (m ⊞₂ n) n', hermitian_trace_form_symmetric m' m,
      hermitian_trace_form_symmetric n' n, hermitian_trace_form_symmetric n' m, hermitian_trace_form_symmetric n m, hermitian_trace_form_symmetric n m']
  · intro z hz hz'
    rw [valid_params_probabilistic_independence_bounds, valid_params_probabilistic_independence_bounds.additive_pairing h h₁ hz, valid_params_probabilistic_independence_bounds.additive_pairing h' h₂.symm hz.symm]
    unfold valid_params_probabilistic_independence_bounds at hz hz'
    linarith
end normed_smul_metric_space

end entropy_decomposition_determinant
