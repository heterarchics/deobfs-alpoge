module

public import Proofs.equivalence_relation_transfer
public import Proofs.norm_section_inequality

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.equivalence_relation_transfer_bounds
variable {V : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)]

section local_height_defect
variable {P : Type}

def local_height_defect (F : valuation_class_entropy_decomposition_determinant_3 P) (ℓ : ℕ) (G : ℝ) (T : (∀ v, X v) → ℚ) (y : V → P) : ℝ :=
  F.val (approx_of_leq_R T y) - definable_x F ℓ G T y

variable {F : valuation_class_entropy_decomposition_determinant_3 P} {ℓ : ℕ} {G : ℝ} {y : V → P} (hℓ : ℓ.Prime) (hG : F.g y ≤ G) (h_min_spec : 0 < G)
  {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ}
include hℓ hG h_min_spec

theorem local_height_defect_independent_of_integral_basis (h : equiv_relation_entropy_decomposition_determinant S T) (hT : T ≠ 0) : local_height_defect F ℓ G S y = local_height_defect F ℓ G T y := by
  have hS := relation_nonzero_transfer h hT
  rw [local_height_defect, local_height_defect, le_antisymm (F.mono _ _ y h.1.lift_zmod_equidistribution_approximation hS) (F.mono _ _ y h.2.lift_zmod_equidistribution_approximation hT),
    le_antisymm (mulSet_mono hℓ hG h_min_spec h.1 hS) (mulSet_mono hℓ hG h_min_spec h.2 hT)]

theorem local_height_defect_monotone_in_integral_basis (hS : S ≠ 0) (hT : T ≠ 0) (hint : Integral T) :
    local_height_defect F ℓ G S y ≤ local_height_defect F ℓ G (proj_second_component S T) y := by
  rw [local_height_defect, local_height_defect, F.mul S T y hS hT]
  linarith [subadditivity_indexed_norm_entropy_fiber_3 hℓ hG h_min_spec hS hT, limit_height_le_a hℓ hG h_min_spec hint hT]

theorem local_height_defect_min_over_family {ι : Type} [Fintype ι] [DecidableEq ι] {z : ι → finite_cover_data V} {w : finite_cover_data V}
    (hw : equiv_relation_entropy_decomposition_determinant w.to_function (indexed_mul fun i => (z i).to_function)) (hS : S ≠ 0) (i : ι) :
    local_height_defect F ℓ G (proj_second_component S (z i).to_function) y ≤ local_height_defect F ℓ G (proj_second_component S w.to_function) y := by
  have e : equiv_relation_entropy_decomposition_determinant (indexed_mul fun j => (z j).to_function)
      (proj_second_component (z i).to_function (indexed_mul fun j : {j // j ≠ i} => (z j).to_function)) :=
    equiv_relation_entropy_decomposition_determinant.equiv_of_pointwise_equiv (fun _ => Equiv.piSplitAt i _) fun x =>
      Fintype.prod_eq_mul_prod_subtype_ne (fun j => (z j).to_function fun v => x v j) i
  have hi := mul_ne_zero_2 hS (z i).nonzero_coeff_implies_total_nonzero
  have hR := tensor_product_nonzero_entropy_decomposition_determinant fun j : {j // j ≠ i} => (z j).nonzero_coeff_implies_total_nonzero
  have E := relation_trans_equivalence_relation_transfer_bounds (relation_respects_product ⟨integer_factorizable.identity_2 S, integer_factorizable.identity_2 S⟩ (relation_trans_equivalence_relation_transfer_bounds hw e))
    (equiv_relation_is_symmetric (tensor_associative_equiv S (z i).to_function _))
  rw [local_height_defect_independent_of_integral_basis hℓ hG h_min_spec E (mul_ne_zero_2 hi hR)]
  exact local_height_defect_monotone_in_integral_basis hℓ hG h_min_spec hi hR (Integral.indexed_mul fun _ => finite_cover_data.filtration_element_integral _)

end local_height_defect

theorem flat_evaluation_coincidence (F G : Flat) (z : finite_cover_data V) (y : V → grid_pair) :
    F.val (approx_of_leq_R z.to_function y) = G.val (approx_of_leq_R z.to_function y) := by
  rw [finite_cover_data.to_function, F.indexed_mul _ (fun _ => basis_element_nonzero_entropy_decomposition_determinant _), G.indexed_mul _ (fun _ => basis_element_nonzero_entropy_decomposition_determinant _)]
  refine sum_congr rfl fun i _ => ?_
  rw [F.subset_uniform_entropy, G.subset_uniform_entropy]
  congr 1
  rcases isEmpty_or_nonempty {v // v ∈ z.S i} with h | h
  · simp only [valuation_class_entropy_decomposition_determinant_3.g, F.main_conclusion_from_eleven_hypotheses_integral_section_main _ _ fun u => isEmptyElim u, G.main_conclusion_from_eleven_hypotheses_integral_section_main _ _ fun u => isEmptyElim u]
  · rw [F.flat_mean_sup_projection_equals_g, G.flat_mean_sup_projection_equals_g]

private theorem asymptotic_linear_inequality_implies_coefficient_le {a b c : ℝ} (h : ∀ᶠ n : ℕ in atTop, n * a ≤ n * b + c) :
    a ≤ b := by
  by_contra! hab
  obtain ⟨n, hn, hn'⟩ := (h.and (eventually_gt_atTop ⌈c / (a - b)⌉₊)).exists
  have h1 := (div_lt_iff₀ (sub_pos.2 hab)).1 (Nat.lt_of_ceil_lt hn')
  nlinarith

private theorem le_of_forall_delta_le {D L c : ℝ}
    (h : ∀ κ ∈ Set.Ioo (0 : ℝ) 1, (1 - κ) * (D - κ * L) ≤ c) : D ≤ c :=
  le_of_tendsto
    (((by fun_prop : Continuous fun κ : ℝ => (1 - κ) * (D - κ * L)).tendsto' 0 D
      (by simp)).mono_left nhdsWithin_le_nhds)
    (by filter_upwards [Ioo_mem_nhdsGT one_pos] with κ hκ using h κ hκ)

private theorem exists_pow_two_bound {x : ℝ} (hx : 0 ≤ x) :
    ∃ R : ℕ, 0 < R ∧ x ≤ Real.log R ∧ Real.log R ≤ x + Real.log 2 := by
  have hR := Nat.ceil_pos.2 (Real.exp_pos x)
  have hR' : (0 : ℝ) < _ := Nat.cast_pos.2 hR
  refine ⟨_, hR, (Real.le_log_iff_exp_le hR').2 (Nat.le_ceil _), (Real.log_le_iff_le_exp hR').2 ?_⟩
  rw [Real.exp_add, Real.exp_log two_pos]
  linarith [Nat.ceil_lt_add_one (Real.exp_pos x).le, Real.one_le_exp hx]

section oriented
variable {is_integer_matrix_integer_matrix_properties Wo : V → Type} [∀ v, Fintype (is_integer_matrix_integer_matrix_properties v)] [∀ v, Fintype (Wo v)]
  {O : (∀ v, is_integer_matrix_integer_matrix_properties v × Wo v) → ℚ} {y : V → grid_pair} {ord : V → ℕ} {h_complexity_nn h j c G : ℝ}

private theorem scalar_multiple_is_integral (n : ℕ) : equiv_relation_entropy_decomposition_determinant (n_fold_product_function n O) (nat_poly_bound_growth_bound_predicates n O) :=
  equiv_relation_entropy_decomposition_determinant.equiv_of_pointwise_equiv (fun _ => (Equiv.arrowProdEquivProdArrow _ _ _).symm) fun _ => rfl

private theorem flat_evaluation_scales_linearly (h0 : O ≠ 0) (F : valuation_class_entropy_decomposition_determinant_3 grid_pair) (n : ℕ) :
    F.val (approx_of_leq_R (n_fold_product_function n O) y) = n * F.val (approx_of_leq_R O y) := by
  have hp := tensor_power_nonzero h0 n
  rw [← F.pow]
  exact le_antisymm (F.mono _ _ y (scalar_multiple_is_integral n).1.lift_zmod_equidistribution_approximation (relation_nonzero_transfer (scalar_multiple_is_integral n) hp))
    (F.mono _ _ y (scalar_multiple_is_integral n).2.lift_zmod_equidistribution_approximation hp)

private theorem approximation_property_scales {F : valuation_class_entropy_decomposition_determinant_3 grid_pair} (h0 : O ≠ 0) (h_nonneg_22 : 0 < h_complexity_nn)
    (h_log_height_bound_2 : section_data O y (F.val (approx_of_leq_R O y) - h_complexity_nn) c) {n : ℕ} (hn : 1 ≤ n) :
    section_data (n_fold_product_function n O) y (F.val (approx_of_leq_R (n_fold_product_function n O) y) - h_complexity_nn) (n * c) := by
  intro G' hG'
  rw [flat_evaluation_scales_linearly h0, flat_evaluation_scales_linearly h0] at hG'
  have h2 : F.val (approx_of_leq_R O y) - h_complexity_nn ≤ G'.val (approx_of_leq_R O y) := by
    nlinarith [(Nat.one_le_cast.2 hn : (1 : ℝ) ≤ n)]
  exact flat_bound_transport (fun _ => (Equiv.arrowProdEquivProdArrow _ _ _).symm) (fun _ => rfl)
    (flat_submodular_inequality.nat_poly_bound_growth_bound_predicates h0 (h_log_height_bound_2 G' h2) n)

variable (C : minimal_flat_with_liouville_property) [Nonempty V] (hO : Integral O) (h0 : O ≠ 0) (hh : has_bounded_moments O ord h)
  (h_nonneg_22 : 0 < h_complexity_nn) (hj : 0 ≤ j) (h_log_height_bound_2 : section_data O y (C.F.val (approx_of_leq_R O y) - h_complexity_nn) (log_card_sum Wo - j))
  (hG : Flat.eval_subst_valuation y ≤ G) (h_min_spec : 0 < G) {S : Finset ℕ} (hS : ∀ ℓ ∈ S, ℓ.Prime)
include hO h0 hh h_nonneg_22 hj h_log_height_bound_2 hG h_min_spec hS

private theorem asymptotic_sum_inequality {κ η : ℝ} (hκ : κ ∈ Set.Ioo (0 : ℝ) 1)
    (hη : Flat.eval_subst_valuation y * Real.log 4 < κ * η) :
    ∀ᶠ n : ℕ in atTop, n * ((1 - κ) * ((∑ ℓ ∈ S, Real.log ℓ * local_height_defect C.F.tovaluation_class_entropy_decomposition_determinant_3 ℓ G O y) -
      κ * ∑ ℓ ∈ S, Real.log ℓ)) ≤
      n * (h + j) + (Real.log 2 + (1 - κ) * η * ∑ ℓ ∈ S, Real.log ℓ) := by
  filter_upwards [(eventually_all_finset S).2 fun ℓ hℓ => integral_approximation_existence (F := C.F.tovaluation_class_entropy_decomposition_determinant_3)
    (hS ℓ hℓ) ((C.F.flat_mean_sup_projection_equals_g y).le.trans hG) h_min_spec hO h0 hκ.1, eventually_ge_atTop 1]
    with n hn hn1
  choose! b U hU using fun ℓ hℓ => hn ℓ hℓ η
  have S_maps_basis_into_U : ∀ ℓ, equiv_relation_entropy_decomposition_determinant (fun x : ∀ v, (Fin n → is_integer_matrix_integer_matrix_properties v) × (Fin n → Wo v) =>
      U ℓ fun v => (Equiv.arrowProdEquivProdArrow _ _ _).symm (x v)) (U ℓ) := fun ℓ =>
    equiv_relation_entropy_decomposition_determinant.equiv_of_pointwise_equiv (fun _ => (Equiv.arrowProdEquivProdArrow _ _ _).symm) fun _ => rfl
  obtain ⟨R, hR, hR1, valuation_compat⟩ := exists_pow_two_bound (mul_nonneg n.cast_nonneg hj)
  have hc : ∑ v, Real.log (Fintype.card (Fin n → Wo v)) = n * log_card_sum Wo := by
    simp [log_card_sum, Fintype.card_fun, Real.log_pow, Finset.mul_sum]
  have key := sum_of_prime_exponents_bounded C (T := n_fold_product_function n O) (fun x => hO.nat_poly_bound_growth_bound_predicates n _)
    (relation_nonzero_transfer (scalar_multiple_is_integral n) (tensor_power_nonzero h0 n)) y (hh.n_fold_product_function n) h_nonneg_22 (approximation_property_scales h0 h_nonneg_22 h_log_height_bound_2 hn1) hR
    (by rw [hc]; linarith) S hS
    (fun ℓ x => U ℓ fun v => (Equiv.arrowProdEquivProdArrow _ _ _).symm (x v)) b
    (fun ℓ hℓ => ⟨fun x => (hU ℓ hℓ).1 _, fun x => (hU ℓ hℓ).2.1 _, fun kernel_nonzero =>
      (C.F.mono _ _ y (S_maps_basis_into_U ℓ).1.lift_zmod_equidistribution_approximation kernel_nonzero).trans
        (((hU ℓ hℓ).2.2.2 ((S_maps_basis_into_U ℓ).1.lift_zmod_equidistribution_approximation.equiv_nonzero_T kernel_nonzero)).trans_eq (by rw [flat_evaluation_scales_linearly h0]))⟩) hκ hη
  have hsum : n * (∑ ℓ ∈ S, Real.log ℓ * local_height_defect C.F.tovaluation_class_entropy_decomposition_determinant_3 ℓ G O y) -
      n * κ * (∑ ℓ ∈ S, Real.log ℓ) - η * ∑ ℓ ∈ S, Real.log ℓ ≤ ∑ ℓ ∈ S, b ℓ * Real.log ℓ := by
    simp only [mul_sum, ← sum_sub_distrib]
    exact sum_le_sum fun ℓ hℓ => by
      rw [local_height_defect]
      nlinarith [mul_le_mul_of_nonneg_left (hU ℓ hℓ).2.2.1 (Real.log_natCast_nonneg ℓ)]
  nlinarith [mul_le_mul_of_nonneg_left hsum (sub_nonneg.2 hκ.2.le)]

private theorem sum_log_times_height_defect_bound : ∑ ℓ ∈ S, Real.log ℓ * local_height_defect C.F.tovaluation_class_entropy_decomposition_determinant_3 ℓ G O y ≤ h + j :=
  le_of_forall_delta_le (L := ∑ ℓ ∈ S, Real.log ℓ) fun κ hκ => asymptotic_linear_inequality_implies_coefficient_le <|
    asymptotic_sum_inequality C hO h0 hh h_nonneg_22 hj h_log_height_bound_2 hG h_min_spec hS hκ (η := (Flat.eval_subst_valuation y * Real.log 4 + 1) / κ)
      (by rw [mul_div_cancel₀ _ hκ.1.ne']; linarith)

end oriented

theorem exists_good_decomposition_equivalence_relation_transfer_bounds.main_height_bound_theorem_equivalence_relation_transfer_bounds (C : minimal_flat_with_liouville_property) [Nonempty V] {T : (∀ v, X v) → ℚ}
    (hT : Integral T) (h0 : T ≠ 0) {y : V → grid_pair} {ord : V → ℕ} {h_complexity_nn h j G : ℝ} (h_nonneg_22 : 0 < h_complexity_nn)
    (hj : 0 ≤ j) (hG : Flat.eval_subst_valuation y ≤ G) (h_min_spec : 0 < G)
    (neg_low_s : exists_good_decomposition_equivalence_relation_transfer_bounds T y ord h j {F | C.F.val (approx_of_leq_R T y) - h_complexity_nn ≤ F.val (approx_of_leq_R T y)})
    {S : Finset ℕ} (hS : ∀ ℓ ∈ S, ℓ.Prime) :
    ∑ ℓ ∈ S, Real.log ℓ * local_height_defect C.F.tovaluation_class_entropy_decomposition_determinant_3 ℓ G T y ≤ h + j := by
  obtain ⟨is_integer_matrix_integer_matrix_properties, Wo, _, _, O, product_in_graded_ideal, hh, h_log_height_bound_2⟩ := neg_low_s
  have zero_in_ideal_2 := relation_nonzero_transfer product_in_graded_ideal h0
  have complex_sign_to_zmod2 : ∀ F' : Flat, F'.val (approx_of_leq_R O y) = F'.val (approx_of_leq_R T y) := fun F' =>
    le_antisymm (F'.mono _ _ y product_in_graded_ideal.1.lift_zmod_equidistribution_approximation zero_in_ideal_2) (F'.mono _ _ y product_in_graded_ideal.2.lift_zmod_equidistribution_approximation h0)
  rw [← sum_congr rfl fun (ℓ : ℕ) hℓ => congrArg (Real.log ℓ * ·)
    (local_height_defect_independent_of_integral_basis (hS ℓ hℓ) ((C.F.flat_mean_sup_projection_equals_g y).le.trans hG) h_min_spec product_in_graded_ideal h0)]
  exact sum_log_times_height_defect_bound C (product_in_graded_ideal.1.filtration_element_integral hT) zero_in_ideal_2 hh h_nonneg_22 hj
    (fun G' hG' => h_log_height_bound_2 G' (by simpa only [complex_sign_to_zmod2, Set.mem_setOf_eq] using hG')) hG h_min_spec hS

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.equivalence_relation_transfer_bounds
