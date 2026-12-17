module

public import Proofs.equivalence_relation_bounds
public import Proofs.integral_height_compactness

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.equivalence_relation_transfer_bounds
variable {V : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]

section cost_difference_function
variable {P : Type}

def cost_difference_function (F : valuation_class_entropy_decomposition_determinant_2 P) (ℓ : ℕ) (G : ℝ) (T : (∀ v, X v) → ℚ) (y : V → P) : ℝ := F.val (mk_valuation_data_entropy_decomposition_determinant T y) - epsilon_closure F ℓ G T y

variable {F : valuation_class_entropy_decomposition_determinant_2 P} {ℓ : ℕ} {G : ℝ} {y : V → P} (hℓ : ℓ.Prime) (hG : F.g y ≤ G) (h_min_spec : 0 < G)
  {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ}
include hℓ hG h_min_spec

theorem cost_difference_invariance_under_equal_params (h : equiv_relation_entropy_decomposition_determinant S T) (hT : T ≠ 0) : cost_difference_function F ℓ G S y = cost_difference_function F ℓ G T y := by
  rw [cost_difference_function, cost_difference_function, F.congr h,
    le_antisymm (val_mono_of_divides hℓ hG h_min_spec h.1 (relation_nonzero_left h hT)) (val_mono_of_divides hℓ hG h_min_spec h.2 hT)]

theorem cost_difference_monotonicity_bound (hS : S ≠ 0) (hT : T ≠ 0) (hint : Integral T) :
    cost_difference_function F ℓ G S y ≤ cost_difference_function F ℓ G (add_params S T) y := by
  rw [cost_difference_function, cost_difference_function, F.mul _ _ y hS hT]
  linarith [val_subadditive hℓ hG h_min_spec hS hT, limit_height_le_a hℓ hG h_min_spec hint hT]

theorem pointwise_bound_over_finite_family {ι : Type} [Fintype ι] [DecidableEq ι] {z : ι → finite_cover_data V} {w : finite_cover_data V}
    (hw : equiv_relation_entropy_decomposition_determinant w.to_function (indexed_mul fun i => (z i).to_function)) (hS : S ≠ 0) (i : ι) :
    cost_difference_function F ℓ G (add_params S (z i).to_function) y ≤ cost_difference_function F ℓ G (add_params S w.to_function) y := by
  let r := indexed_mul fun k : {k // k ≠ i} => (z k).to_function
  have hr : r ≠ 0 := tensor_product_nonzero_entropy_decomposition_determinant fun k => (z k).to_function_ne_zero
  have hsplit : equiv_relation_entropy_decomposition_determinant (indexed_mul fun i => (z i).to_function) (add_params (z i).to_function r) :=
    equiv_relation_entropy_decomposition_determinant.equiv_of_pointwise_equiv (fun _ => Equiv.piSplitAt i _) fun _ => Fintype.prod_eq_mul_prod_subtype_ne _ i
  have he : equiv_relation_entropy_decomposition_determinant (add_params (add_params S (z i).to_function) r) (add_params S w.to_function) := equiv_relation_transitive (tensor_associative_equiv ..)
    (relation_product_compat ⟨integer_representable.Le_refl S, integer_representable.Le_refl S⟩ (relation_symm_equivalence_relation_transfer_bounds (equiv_relation_transitive hw hsplit)))
  rw [← cost_difference_invariance_under_equal_params hℓ hG h_min_spec he (mul_ne_zero_2 hS w.to_function_ne_zero)]
  exact cost_difference_monotonicity_bound hℓ hG h_min_spec (mul_ne_zero_2 hS (z i).to_function_ne_zero) hr (Integral.indexed_mul fun k => (z k).to_function_integral)

end cost_difference_function

theorem flat_functionals_agree_on_construction (F G : Flat) (z : finite_cover_data V) (y : V → euclidean_plane) : F.val (mk_valuation_data_entropy_decomposition_determinant z.to_function y) = G.val (mk_valuation_data_entropy_decomposition_determinant z.to_function y) := by
  rw [finite_cover_data.to_function, F.indexed_mul _ fun _ => basis_element_nonzero_entropy_decomposition_determinant _, G.indexed_mul _ fun _ => basis_element_nonzero_entropy_decomposition_determinant _]
  refine sum_congr rfl fun i _ => ?_
  rw [F.val_subset_eq_g_times_log_card, G.val_subset_eq_g_times_log_card]
  rcases isEmpty_or_nonempty (z.S i) with hS | hS
  · rw [valuation_class_entropy_decomposition_determinant_2.g, valuation_class_entropy_decomposition_determinant_2.g, F.main_conclusion_from_eleven_hypotheses_integral_section_main _ _ fun u => hS.elim u, G.main_conclusion_from_eleven_hypotheses_integral_section_main _ _ fun u => hS.elim u]
  · rw [F.f_g_eq, G.f_g_eq]

private theorem asymptotic_linear_inequality_equivalence_relation_transfer_bounds {a b c : ℝ} (h : ∀ᶠ n : ℕ in atTop, n * a ≤ n * b + c) : a ≤ b := by
  by_contra! hab
  have hlim : Tendsto (fun n : ℕ => (n : ℝ) * (a - b)) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const (sub_pos.2 hab)
  obtain ⟨n, h1, h2⟩ := (h.and (hlim.eventually_gt_atTop c)).exists
  linarith

private theorem le_of_forall_delta {D L c : ℝ} (h : ∀ κ ∈ Set.Ioo (0 : ℝ) 1, (1 - κ) * (D - κ * L) ≤ c) : D ≤ c := by
  have hlim : Tendsto (fun κ : ℝ => (1 - κ) * (D - κ * L)) (𝓝[>] 0) (𝓝 ((1 - 0) * (D - 0 * L))) :=
    tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto (by fun_prop) 0)
  simpa using le_of_tendsto hlim (mem_of_superset (Ioo_mem_nhdsGT one_pos) h)

private theorem lagrange_decomposition_existence {x : ℝ} (hx : 0 ≤ x) :
    ∃ R : ℕ, 0 < R ∧ x ≤ Real.log R ∧ Real.log R ≤ x + Real.log 2 := by
  have h1 := Nat.le_ceil (Real.exp x)
  have h2 := (Nat.ceil_lt_add_one (Real.exp_pos x).le).le
  have hpos : (0 : ℝ) < ⌈Real.exp x⌉₊ := (Real.exp_pos x).trans_le h1
  refine ⟨⌈Real.exp x⌉₊, by exact_mod_cast hpos, (Real.le_log_iff_exp_le hpos).2 h1,
    (Real.log_le_iff_le_exp hpos).2 ?_⟩
  rw [Real.exp_add, Real.exp_log two_pos]
  linarith [Real.one_le_exp hx]

section oriented
variable {is_integer_matrix_integer_matrix_properties Wo : V → Type} [∀ v, Fintype (is_integer_matrix_integer_matrix_properties v)] [∀ v, Fintype (Wo v)] {O : (∀ v, is_integer_matrix_integer_matrix_properties v × Wo v) → ℚ}
  {y : V → euclidean_plane} {ord : V → ℕ} {h_complexity_nn h j c G : ℝ}

private def arrow_prod_equiv (n : ℕ) (v : V) : (Fin n → is_integer_matrix_integer_matrix_properties v) × (Fin n → Wo v) ≃ (Fin n → is_integer_matrix_integer_matrix_properties v × Wo v) :=
  (Equiv.arrowProdEquivProdArrow _ _ _).symm

omit [Fintype V] [DecidableEq V] [∀ v, Fintype (is_integer_matrix_integer_matrix_properties v)] [∀ v, Fintype (Wo v)] in
private theorem n_fold_construction_rewrite_via_product_arrow (n : ℕ) (x) : n_fold_product_function n O x = power_2 n O fun v => arrow_prod_equiv n v (x v) := rfl

private theorem linear_scaling_of_op (F : valuation_class_entropy_decomposition_determinant_2 euclidean_plane) (n : ℕ) : F.val (mk_valuation_data_entropy_decomposition_determinant (n_fold_product_function n O) y) = n * F.val (mk_valuation_data_entropy_decomposition_determinant O y) := by
  rw [F.congr (equiv_relation_entropy_decomposition_determinant.equiv_of_pointwise_equiv _ (n_fold_construction_rewrite_via_product_arrow n)), F.pow]

private theorem scaled_bound_propagation {F : valuation_class_entropy_decomposition_determinant_2 euclidean_plane} (h0 : O ≠ 0) (h_nonneg_14 : 0 < h_complexity_nn) (h_log_height_bound_3 : section_data O y (F.val (mk_valuation_data_entropy_decomposition_determinant O y) - h_complexity_nn) c)
    {n : ℕ} (hn : 1 ≤ n) : section_data (n_fold_product_function n O) y (F.val (mk_valuation_data_entropy_decomposition_determinant (n_fold_product_function n O) y) - h_complexity_nn) (n * c) := by
  intro G hG
  refine relation_equiv_transfer _ (n_fold_construction_rewrite_via_product_arrow n) ((h_log_height_bound_3 G ?_).power_2 h0 n)
  rw [linear_scaling_of_op, linear_scaling_of_op] at hG
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  by_contra! hlt
  nlinarith

omit [DecidableEq V] in
private theorem measure_of_function_type_scales_linearly (n : ℕ) : log_card_sum_2 (fun v => Fin n → Wo v) = n * log_card_sum_2 Wo := by
  simp [log_card_sum_2, mul_sum]

variable (C : minimal_flat_with_liouville_property) [Nonempty V] (hO : Integral O) (h0 : O ≠ 0) (hh : has_bounded_moments O ord h) (h_nonneg_14 : 0 < h_complexity_nn)
  (hj : 0 ≤ j) (h_log_height_bound_3 : section_data O y (C.F.val (mk_valuation_data_entropy_decomposition_determinant O y) - h_complexity_nn) (log_card_sum_2 Wo - j)) (hG : Flat.eval_subst_valuation y ≤ G) (h_min_spec : 0 < G)
  {S : Finset ℕ} (hS : ∀ ℓ ∈ S, ℓ.Prime)
include hO h0 hh h_nonneg_14 hj h_log_height_bound_3 hG h_min_spec hS

private theorem asymptotic_sum_bound_equivalence_relation_transfer_bounds {κ η : ℝ} (hκ : κ ∈ Set.Ioo (0 : ℝ) 1) (hη : Flat.eval_subst_valuation y * Real.log 4 < κ * η) :
    ∀ᶠ n : ℕ in atTop, (1 - κ) * ∑ ℓ ∈ S, Real.log ℓ * (n * (cost_difference_function C.F.tovaluation_class_entropy_decomposition_determinant_2 ℓ G O y - κ) - η) ≤
      n * (h + j) + Real.log 2 := by
  have hg : C.F.g y ≤ G := (C.F.f_g_eq y).trans_le hG
  have cubic_diophantine_bound_for_helper_fn := (eventually_all_finset S).2 fun ℓ hℓ => indexed_norm_entropy_fiber.approximation_existence_indexed_norm_entropy_fiber (hS ℓ hℓ) hg h_min_spec hO h0 hκ.1
  filter_upwards [cubic_diophantine_bound_for_helper_fn, eventually_ge_atTop 1] with n hn hn1
  choose! b U hU jacobian_eq hb complex_sign_to_zmod2 using fun ℓ hℓ => hn ℓ hℓ η
  obtain ⟨R, hR, ideal_restriction_norm_bound, bound_monotone_exponent⟩ := lagrange_decomposition_existence (mul_nonneg n.cast_nonneg hj)
  have he := equiv_relation_entropy_decomposition_determinant.equiv_of_pointwise_equiv _ (n_fold_construction_rewrite_via_product_arrow (O := O) n)
  have core := integral_height_bound_indexed_norm_entropy_fiber C (he.1.to_function_integral (hO.power_2 n)) (relation_nonzero_left he (tensor_power_nonzero_in_good_family h0 n)) y (hh.n_fold_product_function n) h_nonneg_14
    (scaled_bound_propagation h0 h_nonneg_14 h_log_height_bound_3 hn1) hR ((measure_of_function_type_scales_linearly n).trans_le (by linarith)) S hS
    (fun ℓ x => U ℓ fun v => arrow_prod_equiv n v (x v)) b (η := η)
    (fun ℓ hℓ => ⟨fun _ => hU ℓ hℓ _, fun _ => jacobian_eq ℓ hℓ _, fun kernel_nonzero => ?_⟩) hκ hη
  · have hsum : ∑ ℓ ∈ S, Real.log ℓ * (n * (cost_difference_function C.F.tovaluation_class_entropy_decomposition_determinant_2 ℓ G O y - κ) - η) ≤ ∑ ℓ ∈ S, b ℓ * Real.log ℓ :=
      sum_le_sum fun ℓ hℓ => (mul_le_mul_of_nonneg_left (hb ℓ hℓ) (Real.log_natCast_nonneg ℓ)).trans_eq (mul_comm ..)
    linarith [mul_le_mul_of_nonneg_left hsum (sub_pos.2 hκ.2).le]
  · have hU' : equiv_relation_entropy_decomposition_determinant (fun x => U ℓ fun v => arrow_prod_equiv n v (x v)) (U ℓ) := equiv_relation_entropy_decomposition_determinant.equiv_of_pointwise_equiv _ fun _ => rfl
    rw [C.F.congr hU', linear_scaling_of_op]
    exact complex_sign_to_zmod2 ℓ hℓ (hU'.1.project_x.ne_zero_of_equiv kernel_nonzero)

private theorem log_weighted_sum_bound : ∑ ℓ ∈ S, Real.log ℓ * cost_difference_function C.F.tovaluation_class_entropy_decomposition_determinant_2 ℓ G O y ≤ h + j := by
  refine le_of_forall_delta (L := ∑ ℓ ∈ S, Real.log ℓ) fun κ hκ => ?_
  let η := (Flat.eval_subst_valuation y * Real.log 4 + 1) / κ
  have hη : Flat.eval_subst_valuation y * Real.log 4 < κ * η := by
    rw [mul_div_cancel₀ _ hκ.1.ne']
    exact lt_add_one _
  refine asymptotic_linear_inequality_equivalence_relation_transfer_bounds (c := Real.log 2 + (1 - κ) * (η * ∑ ℓ ∈ S, Real.log ℓ))
    ((asymptotic_sum_bound_equivalence_relation_transfer_bounds C hO h0 hh h_nonneg_14 hj h_log_height_bound_3 hG h_min_spec hS hκ hη).mono fun n hn => ?_)
  have hsum : ∑ ℓ ∈ S, Real.log ℓ * (n * (cost_difference_function C.F.tovaluation_class_entropy_decomposition_determinant_2 ℓ G O y - κ) - η) =
      n * (∑ ℓ ∈ S, Real.log ℓ * cost_difference_function C.F.tovaluation_class_entropy_decomposition_determinant_2 ℓ G O y - κ * ∑ ℓ ∈ S, Real.log ℓ) -
        η * ∑ ℓ ∈ S, Real.log ℓ := by
    simp only [mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun ℓ _ => by ring
  rw [hsum] at hn
  linarith

end oriented

theorem decomposition_existence_equivalence_relation_transfer_bounds.log_weighted_sum_bound (C : minimal_flat_with_liouville_property) [Nonempty V] {T : (∀ v, X v) → ℚ} (hT : Integral T)
    (h0 : T ≠ 0) {y : V → euclidean_plane} {ord : V → ℕ} {h_complexity_nn h j G : ℝ} (h_nonneg_14 : 0 < h_complexity_nn) (hj : 0 ≤ j) (hG : Flat.eval_subst_valuation y ≤ G)
    (h_min_spec : 0 < G) (neg_low_s : decomposition_existence_equivalence_relation_transfer_bounds T y ord h j {F | C.F.val (mk_valuation_data_entropy_decomposition_determinant T y) - h_complexity_nn ≤ F.val (mk_valuation_data_entropy_decomposition_determinant T y)})
    {S : Finset ℕ} (hS : ∀ ℓ ∈ S, ℓ.Prime) : ∑ ℓ ∈ S, Real.log ℓ * cost_difference_function C.F.tovaluation_class_entropy_decomposition_determinant_2 ℓ G T y ≤ h + j := by
  obtain ⟨is_integer_matrix_integer_matrix_properties, Wo, _, _, O, he, hh, h_log_height_bound_3⟩ := neg_low_s
  have log_height_from_proj : section_data O y (C.F.val (mk_valuation_data_entropy_decomposition_determinant O y) - h_complexity_nn) (log_card_sum_2 Wo - j) := fun F hF =>
    h_log_height_bound_3 F (by rwa [C.F.congr he, F.congr he] at hF)
  refine le_of_eq_of_le (sum_congr rfl fun ℓ hℓ => ?_)
    (equivalence_relation_transfer_bounds.log_weighted_sum_bound C (he.1.to_function_integral hT) (relation_nonzero_left he h0) hh h_nonneg_14 hj log_height_from_proj hG h_min_spec hS)
  rw [cost_difference_invariance_under_equal_params (hS ℓ hℓ) ((C.F.f_g_eq y).trans_le hG) h_min_spec he h0]

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.equivalence_relation_transfer_bounds
