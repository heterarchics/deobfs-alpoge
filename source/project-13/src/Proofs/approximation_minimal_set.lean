module

public import Proofs.ultrafilter_energy_states
public import Proofs.entropy_partition_subadditivity
public import Proofs.supported_path_algebra
public import Proofs.delta_encoding_pushforward

@[expose] public section

open Finset Filter Topology MeasureTheory
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.delta_kernel_encoding

variable {I I' : Finset Nat_index_type} {x x' : path_x Nat_index_type} {j : ℕ} {E E' : Finset ℝ}

private theorem approximation_erase_element (h : eventually_constant_on_set x E) (h' : eventually_constant_on_set x E') {e : ℝ} (he : e ∉ E') :
    eventually_constant_on_set x (E.erase e) := by
  refine ⟨fun u hu => h.1 u (mem_of_mem_erase hu), fun s t hs hst H => ?_⟩
  have hE : ∀ u ∈ E, u ≠ e → u < s ∨ t ≤ u := fun u hu kernel_nonzero => H u (mem_erase.2 ⟨kernel_nonzero, hu⟩)
  by_cases opaque_X_property_from_group_data : e < s ∨ t ≤ e
  · exact h.2 s t hs hst fun u hu => if hu' : u = e then hu' ▸ opaque_X_property_from_group_data else hE u hu hu'
  obtain ⟨orthogonal_bracket_yields_scalar, het⟩ : s ≤ e ∧ e < t := by simpa [not_or] using opaque_X_property_from_group_data
  obtain ⟨e', coroot_commutes_with_other_e, exists_orthogonal_nilpotent_element⟩ := exists_min_image ((insert t E').filter (e < ·)) id ⟨t, by simp [het]⟩
  have hee' : e < e' := (mem_filter.1 coroot_commutes_with_other_e).2
  have h_le_t : e' ≤ t := exists_orthogonal_nilpotent_element t (by simp [het])
  have h₁ : x s = x e := h.2 s e hs orthogonal_bracket_yields_scalar fun u hu =>
    if hu' : u = e then .inr hu'.ge else (hE u hu hu').imp_right (het.le.trans ·)
  have h₂ : x e = x e' := h'.2 e e' (hs.trans_le orthogonal_bracket_yields_scalar) hee'.le fun u hu =>
    (lt_or_gt_of_ne fun H : u = e => he (H ▸ hu)).imp_right fun H => exists_orthogonal_nilpotent_element u (by simp [hu, H])
  have h₃ : x e' = x t := h.2 e' t (hs.trans_le (orthogonal_bracket_yields_scalar.trans hee'.le)) h_le_t fun u hu =>
    if hu' : u = e then .inl (hu' ▸ hee') else (hE u hu hu').imp_left (·.trans_le (orthogonal_bracket_yields_scalar.trans hee'.le))
  exact h₁.trans (h₂.trans h₃)

open Classical in
private theorem approximation_filter_intersection (E : Finset ℝ) (h : eventually_constant_on_set x E) :
    eventually_constant_on_set x (E.filter fun e => ∀ E', eventually_constant_on_set x E' → e ∈ E') := by
  induction E using Finset.strongInduction with
  | H E ih =>
    by_cases cubic_diophantine_bound_for_helper_fn : ∀ e ∈ E, ∀ E', eventually_constant_on_set x E' → e ∈ E'
    · rwa [filter_true_of_mem cubic_diophantine_bound_for_helper_fn]
    push Not at cubic_diophantine_bound_for_helper_fn
    obtain ⟨e, heE, E', h_k_exists, he⟩ := cubic_diophantine_bound_for_helper_fn
    have := ih (E.erase e) (erase_ssubset heE) (approximation_erase_element h h_k_exists he)
    rwa [filter_erase, erase_eq_of_notMem] at this
    exact fun H => he ((mem_filter.1 H).2 E' h_k_exists)

theorem approximation_minimal_set (h : eventually_constant_on_set x E) : eventually_constant_on_set x (common_energy_set_of_element x) := by
  have h' : ∃ E, eventually_constant_on_set x E := ⟨E, h⟩
  rw [common_energy_set_of_element, dite_eq_left h']
  exact approximation_filter_intersection _ h'.choose_spec

theorem opaque_theorem_2 (hx : x.exact_normal_structure) : eventually_constant_on_set x (common_energy_set_of_element x) := approximation_minimal_set (exists_finset_witness hx).choose_spec

theorem minimal_set_subset (h : eventually_constant_on_set x E) : common_energy_set_of_element x ⊆ E := by
  classical
  intro e he
  rw [common_energy_set_of_element, dite_eq_left ⟨E, h⟩] at he
  exact (mem_filter.1 he).2 E h

theorem minimal_set_positive {e : ℝ} (he : e ∈ common_energy_set_of_element x) : 0 < e := by
  by_cases h : ∃ E, eventually_constant_on_set x E
  · exact (approximation_minimal_set h.choose_spec).1 e he
  · simp [common_energy_set_of_element, dite_eq_right h] at he

theorem valuation_is_top_on_positive_reals {t : ℝ} (ht : 0 < t) : (path_x.zero_2 : path_x Nat_index_type) t = ⊤ := by
  simp [path_x.zero_2, path_x.F, ht.not_ge]

theorem minimal_set_empty_for_valuation : common_energy_set_of_element path_x.zero_2 = ∅ :=
  subset_empty.1 (minimal_set_subset ⟨by simp, fun _ _ hs hst _ => by rw [valuation_is_top_on_positive_reals hs, valuation_is_top_on_positive_reals (hs.trans_le hst)]⟩)

theorem vanishing_on_empty_index : scaled_entropy_integral path_x.zero_2 I j = 0 := by
  rw [scaled_entropy_integral, setIntegral_congr_fun (g := fun _ => 0) measurableSet_Ioi fun t ht => by
    simp only [valuation_is_top_on_positive_reals ht, top_is_zero_indexed_norm_entropy_fiber]]
  simp

private theorem scaling_preserves_membership_delta_kernel_encoding (h : eventually_constant_on_set x E) {y : ℝ} (hy : 0 < y) :
    eventually_constant_on_set (x.loc_scale y) (E.image (y * ·)) := by
  refine ⟨fun u hu => ?_, fun s t hs hst H => ?_⟩
  · obtain ⟨e, he, rfl⟩ := mem_image.1 hu
    exact mul_pos hy (h.1 e he)
  · refine h.2 _ _ (div_pos hs hy) (by gcongr) fun e he => ?_
    rw [lt_div_iff₀' hy, div_le_iff₀' hy]
    exact H _ (mem_image_of_mem _ he)

theorem scaled_membership_iff (hx : x.exact_normal_structure) {y : ℝ} (hy : 0 < y) {e : ℝ} : y * e ∈ common_energy_set_of_element (x.loc_scale y) ↔ e ∈ common_energy_set_of_element x := by
  have h₁ := scaling_preserves_membership_delta_kernel_encoding (opaque_theorem_2 hx) hy
  have h₂ := scaling_preserves_membership_delta_kernel_encoding (approximation_minimal_set h₁) (inv_pos.2 hy)
  have hx' : (x.loc_scale y).loc_scale y⁻¹ = x := funext fun t => by
    rw [path_x.loc_scale, path_x.loc_scale, div_inv_eq_mul, mul_div_cancel_right₀ _ hy.ne']
  rw [hx'] at h₂
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨e', coroot_commutes_with_other_e, h'⟩ := mem_image.1 (minimal_set_subset h₁ h)
    exact mul_left_cancel₀ hy.ne' h' ▸ coroot_commutes_with_other_e
  · obtain ⟨e', coroot_commutes_with_other_e, rfl⟩ := mem_image.1 (minimal_set_subset h₂ h)
    rwa [mul_inv_cancel_left₀ hy.ne']

theorem scaling_homogeneity_delta_kernel_encoding {y : ℝ} (hy : 0 < y) : scaled_entropy_integral (x.loc_scale y) I j = y * scaled_entropy_integral x I j := by
  have h := integral_comp_mul_right_Ioi (fun t => entropy_of_partition (x t) I j) 0 (inv_pos.2 hy)
  simp only [zero_mul, inv_inv, smul_eq_mul] at h
  simp only [scaled_entropy_integral, path_x.loc_scale, div_eq_mul_inv _ y, h]
  ring

theorem sorted_enumeration_exists (hE : ∀ e ∈ E, 0 < e) : ∃ (n : ℕ) (e : Fin (n + 1) → ℝ), StrictMono e ∧ e 0 = 0 ∧
    univ.image (fun α : Fin n => e α.succ) = E := by
  refine ⟨#E, Fin.cons 0 (E.orderEmbOfFin rfl), ?_, rfl, ?_⟩
  · exact Fin.strictMono_cons.2 ⟨fun α => hE _ (E.orderEmbOfFin_mem rfl α), (E.orderEmbOfFin rfl).strictMono⟩
  · simp only [Fin.cons_succ]
    exact E.image_orderEmbOfFin_univ rfl

theorem positivity_entropy_determinant_bounds (j : ℕ) : 0 < eval_option_pl_u j := by unfold eval_option_pl_u; positivity

theorem sq_eq_two_pow_neg (j : ℕ) : eval_option_pl_u j ^ 2 = 2 / 2 ^ j := Real.sq_sqrt (by positivity)

theorem times_n_tends_to_zero : Tendsto (fun j : ℕ => eval_option_pl_u j * (j + 1)) atTop (𝓝 0) := by
  have h := (tendsto_pow_const_div_const_pow_of_one_lt 2 (one_lt_two (α := ℝ))).comp (tendsto_add_atTop_nat 1)
  have h' := (h.const_mul 4).sqrt
  rw [mul_zero, Real.sqrt_zero] at h'
  refine h'.congr fun j => ?_
  rw [Real.sqrt_eq_iff_mul_self_eq (by simp only [Function.comp]; positivity) (by have := positivity_entropy_determinant_bounds j; positivity),
    ← sq, mul_pow, sq_eq_two_pow_neg]
  simp only [Function.comp]
  push_cast
  field_simp
  ring

theorem tendsto_second_component_zero : Tendsto eval_option_pl_u atTop (𝓝 0) :=
  squeeze_zero (fun j => (positivity_entropy_determinant_bounds j).le)
    (fun j => le_mul_of_one_le_right (positivity_entropy_determinant_bounds j).le (le_add_of_nonneg_left j.cast_nonneg)) times_n_tends_to_zero

theorem add_is_infimum {t : ℝ} (ht : 0 < t) : x.add x' t = x t ⊓ x' t := ite_eq_right ht.not_ge

theorem subadditivity_error_bound (hd : Disjoint I I') (hx : is_valid_indexed_element I x) (hx' : is_valid_indexed_element I' x') : ∃ C : ℝ, ∀ j, #(I ∪ I') ≤ j →
    |scaled_entropy_integral (x.add x') (I ∪ I') j - (scaled_entropy_integral x I j + scaled_entropy_integral x' I' j)| ≤ C * (eval_option_pl_u j * (j + 1)) := by
  obtain ⟨C, hC⟩ := subadditivity_bound_indexed_norm_entropy_fiber I I' hd
  have hp := (hx.add hx').1.1
  have hE : ∀ e ∈ common_energy_set_of_element x ∪ common_energy_set_of_element x' ∪ common_energy_set_of_element (x.add x'), 0 < e := fun e he => by
    simp only [mem_union] at he
    rcases he with (he | he) | he <;> exact minimal_set_positive he
  obtain ⟨n, e, he, h0, sorted_enumeration_tail⟩ := sorted_enumeration_exists hE
  refine ⟨(∑ α : Fin n, (e α.succ - e α.castSucc)) * C / 2, fun j hj => ?_⟩
  rw [partition_formula hp e he h0 (sorted_enumeration_tail ▸ (opaque_theorem_2 hp).mono subset_union_right hE),
    partition_formula hx.1.1 e he h0 (sorted_enumeration_tail ▸ (opaque_theorem_2 hx.1.1).mono (subset_union_left.trans subset_union_left) hE),
    partition_formula hx'.1.1 e he h0
      (sorted_enumeration_tail ▸ (opaque_theorem_2 hx'.1.1).mono (subset_union_right.trans subset_union_left) hE),
    ← mul_add, ← mul_sub, ← sum_add_distrib, ← sum_sub_distrib, abs_mul, abs_of_pos (half_pos (positivity_entropy_determinant_bounds j))]
  calc _ ≤ eval_option_pl_u j / 2 * ∑ α : Fin n, (e α.succ - e α.castSucc) * (C * (j + 1)) := by
        refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun α _ => ?_))
          (half_pos (positivity_entropy_determinant_bounds j)).le
        have hα : 0 < e α.succ := h0 ▸ he α.succ_pos
        have reduce_polynomial_identity_to_S : 0 ≤ e α.succ - e α.castSucc := sub_nonneg.2 (he α.castSucc_lt_succ).le
        obtain ⟨h₁, h₂⟩ := hC j hj _ _ (hx.2.pos _ hα) (hx'.2.pos _ hα)
        rw [← mul_add, ← mul_sub, abs_mul, abs_of_nonneg reduce_polynomial_identity_to_S, add_is_infimum hα, abs_sub_comm,
          abs_of_nonneg (sub_nonneg.2 h₁)]
        exact mul_le_mul_of_nonneg_left (by linarith) reduce_polynomial_identity_to_S
    _ = _ := by rw [← sum_mul]; ring

theorem has_property_one (I : Finset Nat_index_type) (j : ℕ) (x : path_x Nat_index_type) (E : Finset ℝ) :
    delta_function_structure (extended_state_with_energy_construction I j x E) fun ω => Option.rec ω fun e => ω.approximation_step_frobenius_approximation_convergence (x e) where
  one _ := by classical exact ite_eq_left ⟨rfl, fun _ => rfl⟩
  zero _ _ h := by
    classical
    refine ite_eq_right fun H => h (funext ?_)
    rintro (_ | e)
    exacts [H.1, H.2 e]
  wt _ _ := rfl

theorem norm_of_two_element_vector (a : ℝ) : ‖(!₂[a, 0] : euclidean_plane)‖ = |a| := by
  simp [EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs]

theorem bound_by_R {R : ℝ} (hR : 0 ≤ R) (h : ∀ e ∈ E, |e| ≤ R) : (extended_state_with_energy_construction I j x E).max_distance ≤ R * eval_option_pl_u j := by
  refine Real.iSup_le ?_ (mul_nonneg hR (positivity_entropy_determinant_bounds j).le)
  rintro (_ | e)
  · exact norm_zero.trans_le (mul_nonneg hR (positivity_entropy_determinant_bounds j).le)
  · refine (norm_of_two_element_vector _).trans_le ?_
    rw [abs_mul, abs_of_pos (positivity_entropy_determinant_bounds j)]
    exact mul_le_mul_of_nonneg_right (h e e.2) (positivity_entropy_determinant_bounds j).le

theorem opaque_theorem_9 (I : Finset Nat_index_type) (x : path_x Nat_index_type) :
    Tendsto (fun j => (canonical_energy_state I j x).max_distance) atTop (𝓝 0) := by
  have h := tendsto_second_component_zero.const_mul (∑ e ∈ common_energy_set_of_element x, |e|)
  rw [mul_zero] at h
  exact squeeze_zero (fun j => weighted_family.norm_nonneg_tensor_product_filtration _) (fun j => bound_by_R (sum_nonneg fun _ _ => abs_nonneg _)
    fun e he => single_le_sum (f := fun e : ℝ => |e|) (fun _ _ => abs_nonneg _) he) h

private theorem trivial_element_is_zero {e : weighted_family (evaluation_continuity_factorization I j)} {ψ} (he : delta_function_structure e ψ) (hd : ∀ l, e.d l = 0) (hw : e.kronecker_delta_index = 0)
    (l₀ : e.L) (h₀ : ∀ ω ω', ψ ω l₀ = ψ ω' l₀ → ω = ω') : e.multivariate_polynomial_data_witt_vector_valuation_filtration_3 :=
  ⟨delta_dominates he (delta_function_structure.delta_family _) (fun l => .inl (hd l)) (fun l _ _ h => by rw [h () (hd l).symm]) hw.le,
    delta_dominates (delta_function_structure.delta_family _) he (fun _ => .inl rfl) (fun _ _ _ h => h₀ _ _ (h l₀ (hd l₀))) hw.ge⟩

theorem zero_element_is_zero : (canonical_energy_state I j path_x.zero_2).multivariate_polynomial_data_witt_vector_valuation_filtration_3 := by
  refine trivial_element_is_zero (has_property_one _ _ _ _) ?_ (neg_eq_zero.2 vanishing_on_empty_index) none fun _ _ h => h
  rintro (_ | ⟨e, he⟩)
  · rfl
  · simp [minimal_set_empty_for_valuation] at he

theorem eqv_reflexive : (canonical_energy_state I j x).rmk_dual.Eqv (canonical_energy_state I j x) := by
  have hd : ∀ l, (canonical_energy_state I j x).rmk_dual.d l = (canonical_energy_state I j x).d l := by
    rintro (_ | e) <;> ext i <;> fin_cases i <;> simp [weighted_family.rmk_dual, canonical_energy_state, extended_state_with_energy_construction, negate_second_coord]
  exact ⟨delta_dominates (has_property_one _ _ _ _).rmk_dual (has_property_one _ _ _ _) (fun l => .inr ⟨l, (hd l).symm⟩)
      (fun l _ _ h => h l (hd l).symm) le_rfl,
    delta_dominates (has_property_one _ _ _ _) (has_property_one _ _ _ _).rmk_dual (fun l => .inr ⟨l, hd l⟩) (fun l _ _ h => h l (hd l)) le_rfl⟩

theorem opaque_theorem_8 (hx : x.exact_normal_structure) {y : ℝ} (hy : 0 ≤ y) : (canonical_energy_state I j (truncated_shift x y)).Eqv ((canonical_energy_state I j x).loc_scale y) := by
  rcases hy.eq_or_lt with rfl | hy
  · have h : ((canonical_energy_state I j x).loc_scale 0).multivariate_polynomial_data_witt_vector_valuation_filtration_3 :=
      trivial_element_is_zero ((has_property_one _ _ _ _).loc_scale 0) (fun l => zero_smul ℝ _) (zero_mul _) none fun _ _ h => h
    rw [truncated_shift, ite_eq_left le_rfl]
    exact ⟨zero_element_is_zero.1.trans h.2, h.1.trans zero_element_is_zero.2⟩
  rw [truncated_shift, ite_eq_right hy.not_ge]
  have hw : (canonical_energy_state I j (x.loc_scale y)).kronecker_delta_index = ((canonical_energy_state I j x).loc_scale y).kronecker_delta_index :=
    (congrArg Neg.neg (scaling_homogeneity_delta_kernel_encoding hy)).trans (mul_neg _ _).symm
  have hd : ∀ (e : common_energy_set_of_element x) (e' : common_energy_set_of_element (x.loc_scale y)), y * e = e' →
      ((canonical_energy_state I j x).loc_scale y).d (some e) = (canonical_energy_state I j (x.loc_scale y)).d (some e') := fun e e' h => by
    ext i
    fin_cases i <;> simp [weighted_family.loc_scale, canonical_energy_state, extended_state_with_energy_construction, ← h, mul_assoc]
  have hx' : ∀ (e e' : ℝ), y * e = e' → x.loc_scale y e' = x e := fun e e' h => by
    rw [← h, path_x.loc_scale, mul_div_cancel_left₀ _ hy.ne']
  have h₀ : ((canonical_energy_state I j x).loc_scale y).d none = 0 := smul_zero y
  have down : ∀ e' : common_energy_set_of_element (x.loc_scale y), ∃ e : common_energy_set_of_element x, y * e = e' := fun e' =>
    have h : y * (e' / y) = e' := mul_div_cancel₀ _ hy.ne'
    ⟨⟨e' / y, (scaled_membership_iff hx hy).1 (h.symm ▸ e'.2)⟩, h⟩
  refine ⟨delta_dominates (has_property_one _ _ _ _) ((has_property_one _ _ _ _).loc_scale y) ?_ ?_ hw.le,
    delta_dominates ((has_property_one _ _ _ _).loc_scale y) (has_property_one _ _ _ _) ?_ ?_ hw.ge⟩
  · rintro (_ | e')
    · exact .inl rfl
    · exact .inr ⟨some _, hd _ _ (down e').choose_spec⟩
  · rintro (_ | e') ω ω' h
    · exact h none h₀
    · obtain ⟨e, he⟩ := down e'
      change ω.approximation_step_frobenius_approximation_convergence (x.loc_scale y e') = ω'.approximation_step_frobenius_approximation_convergence (x.loc_scale y e')
      rw [hx' _ _ he]
      exact h (some e) (hd _ _ he)
  · rintro (_ | e)
    · exact .inl h₀
    · exact .inr ⟨some ⟨_, (scaled_membership_iff hx hy).2 e.2⟩, (hd _ _ rfl).symm⟩
  · rintro (_ | e) ω ω' h
    · exact h none h₀.symm
    · change ω.approximation_step_frobenius_approximation_convergence (x e) = ω'.approximation_step_frobenius_approximation_convergence (x e)
      rw [← hx' e _ rfl]
      exact h (some ⟨_, (scaled_membership_iff hx hy).2 e.2⟩) (hd _ _ rfl).symm

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.delta_kernel_encoding
