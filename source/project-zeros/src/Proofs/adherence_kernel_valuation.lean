module

public import Proofs.energy_state_construction
public import Proofs.entropy_partition_bounds_2
public import Proofs.path_support_pairing_algebra
public import Proofs.delta_function_encoding

@[expose] public section

open Finset Filter Topology MeasureTheory
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.delta_kernel_encoding

variable {I I' : Finset Nat_index_type} {x x' : path_x Nat_index_type} {j : ℕ} {E E' : Finset ℝ}

private theorem membership_preserved_under_erase (h : eventually_constant_on_set x E) (h' : eventually_constant_on_set x E') {e : ℝ} (he : e ∉ E') :
    eventually_constant_on_set x (E.erase e) := by
  refine ⟨fun f hf => h.1 f (mem_of_mem_erase hf), fun s t hs hst hE => ?_⟩
  by_cases hout : e < s ∨ t ≤ e
  · refine h.2 s t hs hst fun f hf => ?_
    by_cases hfe : f = e
    · exact hfe ▸ hout
    · exact hE f (mem_erase.2 ⟨hfe, hf⟩)
  push Not at hout
  obtain ⟨e', coroot_commutes_with_other_e, exists_orthogonal_nilpotent_element⟩ := ((insert t E').filter (e < ·)).exists_min_image id
    ⟨t, mem_filter.2 ⟨mem_insert_self _ _, hout.2⟩⟩
  obtain ⟨h_coroot_commutes, hee'⟩ := mem_filter.1 coroot_commutes_with_other_e
  have h_le_t_4 : e' ≤ t := exists_orthogonal_nilpotent_element t (mem_filter.2 ⟨mem_insert_self _ _, hout.2⟩)
  have h1 : x s = x e := h.2 s e hs hout.1 fun f hf => by
    by_cases hfe : f = e
    · exact Or.inr hfe.ge
    · exact (hE f (mem_erase.2 ⟨hfe, hf⟩)).imp_right fun htf => hout.2.le.trans htf
  have h2 : x e = x e' := h'.2 e e' (hs.trans_le hout.1) hee'.le fun f hf => by
    rcases lt_or_gt_of_ne (ne_of_mem_of_not_mem hf he) with hfe | hfe
    · exact Or.inl hfe
    · exact Or.inr (exists_orthogonal_nilpotent_element f (mem_filter.2 ⟨mem_insert_of_mem hf, hfe⟩))
  have h3 : x e' = x t := h.2 e' t (hs.trans_le (hout.1.trans hee'.le)) h_le_t_4 fun f hf => by
    by_cases hfe : f = e
    · exact Or.inl (hfe ▸ hee')
    · exact (hE f (mem_erase.2 ⟨hfe, hf⟩)).imp_left fun bilinear_form_sub_left => bilinear_form_sub_left.trans_le (hout.1.trans hee'.le)
  rw [h1, h2, h3]

open Classical in
private theorem filter_preserves_adherence (E : Finset ℝ) (h : eventually_constant_on_set x E) :
    eventually_constant_on_set x (E.filter fun e => ∀ E', eventually_constant_on_set x E' → e ∈ E') := by
  induction E using Finset.strongInduction with
  | H E ih =>
    by_cases cubic_diophantine_bound_for_helper_fn : ∀ e ∈ E, ∀ E', eventually_constant_on_set x E' → e ∈ E'
    · rwa [filter_true_of_mem cubic_diophantine_bound_for_helper_fn]
    push Not at cubic_diophantine_bound_for_helper_fn
    obtain ⟨e, heE, E', h_k_exists_2, he⟩ := cubic_diophantine_bound_for_helper_fn
    have := ih _ (erase_ssubset heE) (membership_preserved_under_erase h h_k_exists_2 he)
    have kernel_nonzero_2 : e ∉ E.filter fun e => ∀ E', eventually_constant_on_set x E' → e ∈ E' :=
      fun hm => he ((mem_filter.1 hm).2 E' h_k_exists_2)
    rwa [filter_erase, erase_eq_of_notMem kernel_nonzero_2] at this

theorem kernel_in_adherence (h : eventually_constant_on_set x E) : eventually_constant_on_set x (common_energy_set_of_element x) := by
  have hex : ∃ E, eventually_constant_on_set x E := ⟨E, h⟩
  rw [common_energy_set_of_element, dite_eq_left_of_eq_true (eq_true hex)]
  exact filter_preserves_adherence _ hex.choose_spec

theorem x_has_min_set (hx : x.is_admissible_path_admissible_path_inner_product) : eventually_constant_on_set x (common_energy_set_of_element x) :=
  kernel_in_adherence (exists_energy_set hx).choose_spec

open Classical in
theorem min_set_subset (h : eventually_constant_on_set x E) : common_energy_set_of_element x ⊆ E := by
  intro e he
  rw [common_energy_set_of_element, dite_eq_left_of_eq_true (eq_true ⟨E, h⟩)] at he
  exact (mem_filter.1 he).2 E h

open Classical in
theorem kernel_elements_positive {e : ℝ} (he : e ∈ common_energy_set_of_element x) : 0 < e := by
  rw [common_energy_set_of_element] at he
  split_ifs at he with h
  · exact h.choose_spec.1 e (mem_filter.1 he).1
  · simp at he

theorem valuation_is_top_at_positive_t {t : ℝ} (ht : 0 < t) : (path_x.zero_2 : path_x Nat_index_type) t = ⊤ := by
  simp [path_x.zero_2, path_x.F, not_le.2 ht]

theorem kernel_of_specific_is_empty : common_energy_set_of_element path_x.zero_2 = ∅ :=
  subset_empty.1 <| min_set_subset ⟨by simp, fun s t hs hst _ => by
    rw [valuation_is_top_at_positive_t hs, valuation_is_top_at_positive_t (hs.trans_le hst)]⟩

theorem weighted_integral_of_top_path_is_zero : weighted_integral path_x.zero_2 I j = 0 := by
  rw [weighted_integral, setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) => by
    rw [valuation_is_top_at_positive_t ht, top_element_measure_zero]]
  simp

private theorem scaling_preserves_adherence (h : eventually_constant_on_set x E) {y : ℝ} (hy : 0 < y) :
    eventually_constant_on_set (x.scaling y) (E.image (y * ·)) := by
  refine ⟨by simpa using fun e he => mul_pos hy (h.1 e he), fun s t hs hst hE => ?_⟩
  refine h.2 (s / y) (t / y) (div_pos hs hy) (div_le_div_of_nonneg_right hst hy.le) fun e he => ?_
  rcases hE (y * e) (mem_image_of_mem _ he) with h' | h'
  · exact Or.inl ((lt_div_iff₀' hy).2 h')
  · exact Or.inr ((div_le_iff₀' hy).2 h')

theorem kernel_scaling_equiv (hx : x.is_admissible_path_admissible_path_inner_product) {y : ℝ} (hy : 0 < y) {e : ℝ} :
    y * e ∈ common_energy_set_of_element (x.scaling y) ↔ e ∈ common_energy_set_of_element x := by
  have hb := scaling_preserves_adherence (x_has_min_set hx) hy
  have h_rk_apply : (x.scaling y).scaling y⁻¹ = x := by
    funext t
    simp only [path_x.scaling, div_inv_eq_mul, mul_div_assoc, div_self hy.ne', mul_one]
  constructor
  · intro he
    obtain ⟨f, hf, hfe⟩ := mem_image.1 (min_set_subset hb he)
    rwa [mul_left_cancel₀ hy.ne' hfe] at hf
  · intro he
    have hb' := scaling_preserves_adherence (kernel_in_adherence hb) (inv_pos.2 hy)
    rw [h_rk_apply] at hb'
    obtain ⟨f, hf, hfe⟩ := mem_image.1 (min_set_subset hb' he)
    rwa [← hfe, mul_inv_cancel_left₀ hy.ne']

theorem seminorm_scaling {y : ℝ} (hy : 0 < y) : weighted_integral (x.scaling y) I j = y * weighted_integral x I j := by
  have := integral_comp_mul_right_Ioi (fun t => entropy_of_partition (x t) I j) 0 (inv_pos.2 hy)
  simp only [zero_mul, inv_inv, smul_eq_mul] at this
  simp only [weighted_integral, path_x.scaling, div_eq_mul_inv, this]
  ring

theorem isometric_Lp_embedding (hE : ∀ e ∈ E, 0 < e) : ∃ (n : ℕ) (e : Fin (n + 1) → ℝ),
    StrictMono e ∧ e 0 = 0 ∧ univ.image (fun α : Fin n => e α.succ) = E := by
  refine ⟨_, Fin.cons 0 (E.orderEmbOfFin rfl), Fin.strictMono_cons.2
    ⟨fun α => hE _ (orderEmbOfFin_mem _ _ _), (E.orderEmbOfFin rfl).strictMono⟩, rfl, ?_⟩
  simp [image_orderEmbOfFin_univ]

theorem positivity_entropy_determinant_bounds (j : ℕ) : 0 < log_ratio_expr j := Real.sqrt_pos.2 (by positivity)

theorem sq_eq_two_pow_neg (j : ℕ) : log_ratio_expr j ^ 2 = 2 / 2 ^ j := Real.sq_sqrt (by positivity)

theorem times_succ_tends_zero : Tendsto (fun j : ℕ => log_ratio_expr j * (j + 1)) atTop (𝓝 0) := by
  have h := ((tendsto_pow_const_div_const_pow_of_one_lt 2 one_lt_two).comp
    (tendsto_add_atTop_nat 1)).const_mul 4
  rw [mul_zero] at h
  have h' := (Real.continuous_sqrt.tendsto 0).comp h
  rw [Real.sqrt_zero] at h'
  refine h'.congr fun j => ?_
  simp only [Function.comp_apply]
  rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by have := positivity_entropy_determinant_bounds j; positivity), mul_pow, sq_eq_two_pow_neg]
  push_cast
  rw [pow_succ]
  field_simp
  ring

theorem tends_zero : Tendsto log_ratio_expr atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds times_succ_tends_zero
    (fun j => (positivity_entropy_determinant_bounds j).le) fun j => le_mul_of_one_le_right (positivity_entropy_determinant_bounds j).le (by simp)

theorem add_eval_equals_pointwise_inf {t : ℝ} (ht : 0 < t) : x.add x' t = x t ⊓ x' t :=
  by simp [path_x.add, not_le.2 ht]

theorem seminorm_add_error_bound (hd : Disjoint I I') (hx : is_valid_indexed_element I x) (hx' : is_valid_indexed_element I' x') : ∃ C : ℝ, ∀ j,
    #(I ∪ I') ≤ j → |weighted_integral (x.add x') (I ∪ I') j - (weighted_integral x I j + weighted_integral x' I' j)| ≤
      C * (log_ratio_expr j * (j + 1)) := by
  obtain ⟨C, hC⟩ := entropy_union_disjoint_bounds I I' hd
  have hp : (x.add x').is_admissible_path_admissible_path_inner_product := ⟨_, (hx.add hx').2⟩
  have hpos : ∀ e ∈ common_energy_set_of_element x ∪ common_energy_set_of_element x' ∪ common_energy_set_of_element (x.add x'), 0 < e := by
    simp only [mem_union]
    rintro e ((h | h) | h) <;> exact kernel_elements_positive h
  obtain ⟨n, e, hmono, h0, h_zero_locus_prop⟩ := isometric_Lp_embedding hpos
  have hb : ∀ z : path_x Nat_index_type, z.is_admissible_path_admissible_path_inner_product → common_energy_set_of_element z ⊆ common_energy_set_of_element x ∪ common_energy_set_of_element x' ∪ common_energy_set_of_element (x.add x') →
      eventually_constant_on_set z (univ.image fun α : Fin n => e α.succ) := fun z hz hs =>
    h_zero_locus_prop ▸ (x_has_min_set hz).mono hs hpos
  have hxp : x.is_admissible_path_admissible_path_inner_product := ⟨I, hx.2⟩
  have u_eval : x'.is_admissible_path_admissible_path_inner_product := ⟨I', hx'.2⟩
  refine ⟨(∑ α : Fin n, (e α.succ - e α.castSucc)) * C / 2, fun j hj => ?_⟩
  rw [partition_sum_formula hp e hmono h0 (hb _ hp (by intro; simp +contextual)),
    partition_sum_formula hxp e hmono h0 (hb _ hxp (by intro; simp +contextual)),
    partition_sum_formula u_eval e hmono h0 (hb _ u_eval (by intro; simp +contextual)),
    ← mul_add, ← mul_sub, ← sum_add_distrib, ← sum_sub_distrib, abs_mul,
    abs_of_pos (by have := positivity_entropy_determinant_bounds j; positivity)]
  have reduce_polynomial_identity_to_S : ∀ α : Fin n, 0 ≤ e α.succ - e α.castSucc := fun α =>
    sub_nonneg.2 (hmono.monotone (Fin.castSucc_le_succ α))
  refine (mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun α _ =>
    (?_ : _ ≤ (e α.succ - e α.castSucc) * (C * (j + 1)))))
      (by have := positivity_entropy_determinant_bounds j; positivity)).trans_eq (by rw [← sum_mul]; ring)
  have he0 : 0 < e α.succ := h0 ▸ hmono (Fin.succ_pos α)
  rw [← mul_add, ← mul_sub, abs_mul, abs_of_nonneg (reduce_polynomial_identity_to_S α), add_eval_equals_pointwise_inf he0]
  obtain ⟨h1, h2⟩ := hC j hj _ _ (hx.2.pos _ he0) (hx'.2.pos _ he0)
  exact mul_le_mul_of_nonneg_left (abs_le.2 ⟨by linarith, by linarith⟩) (reduce_polynomial_identity_to_S α)

theorem option_rec (I : Finset Nat_index_type) (j : ℕ) (x : path_x Nat_index_type) (E : Finset ℝ) :
    delta_function_structure (extended_state_with_energy_construction I j x E) fun ω => Option.rec ω fun e => ω.approximation_step_frobenius_approximation_convergence (x e) := by
  refine ⟨fun ω => by simp [extended_state_with_energy_construction], fun ω z hz => ?_, fun _ _ => rfl⟩
  simp only [extended_state_with_energy_construction, ite_eq_right_iff, one_ne_zero, imp_false, not_and]
  refine fun h1 h2 => hz (funext fun o => ?_)
  cases o with
  | none => exact h1
  | some e => exact h2 e

theorem norm_of_two_element_vector (a : ℝ) : ‖(!₂[a, 0] : euclidean_plane)‖ = |a| := by
  simp [EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs]

theorem norm_bound_by_radius_times_scale {R : ℝ} (hR : 0 ≤ R) (h : ∀ e ∈ E, |e| ≤ R) :
    (extended_state_with_energy_construction I j x E).max_distance ≤ R * log_ratio_expr j := by
  have hw := positivity_entropy_determinant_bounds j
  refine Real.iSup_le (fun l => ?_) (by positivity)
  rcases l with _ | ⟨e, he⟩
  · simp [extended_state_with_energy_construction, mul_nonneg hR hw.le]
  · simp only [extended_state_with_energy_construction, Option.elim_some, norm_of_two_element_vector, abs_mul, abs_of_pos hw]
    exact mul_le_mul_of_nonneg_right (h e he) hw.le

theorem tendsto_norm_zero_x (I : Finset Nat_index_type) (x : path_x Nat_index_type) :
    Tendsto (fun j => (canonical_energy_state I j x).max_distance) atTop (𝓝 0) := by
  have hR : 0 ≤ ∑ e ∈ common_energy_set_of_element x, |e| := sum_nonneg fun _ _ => abs_nonneg _
  have h := tends_zero.const_mul (∑ e ∈ common_energy_set_of_element x, |e|)
  rw [mul_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun j => Real.iSup_nonneg fun _ => norm_nonneg _) fun j => norm_bound_by_radius_times_scale hR fun e he => ?_
  exact single_le_sum (f := fun e => |e|) (fun _ _ => abs_nonneg _) he

private theorem measurable_shift_preserves {A : Type} {e : weighted_family A} {ψ} (he : delta_function_structure e ψ) (t : ℝ) : delta_function_structure (e.scaling t) ψ :=
  ⟨he.one, he.zero, fun l z => by simp [weighted_family.scaling, he.wt l z]⟩

private theorem zero_deriv_implies_constant {e : weighted_family (evaluation_continuity_factorization I j)} {ψ} (he : delta_function_structure e ψ) (hd : ∀ l, e.d l = 0)
    (hw : e.kronecker_delta_index = 0) (l₀ : e.L) (h₀ : ∀ ω ω', ψ ω l₀ = ψ ω' l₀ → ω = ω') : e.witt_vector_construction :=
  ⟨relation_from_weight_and_data he (delta_function_structure.pair_bounded _) (fun l => Or.inl (hd l))
      (fun l β β' h => by rw [h () (hd l).symm]) hw.le,
    relation_from_weight_and_data (delta_function_structure.pair_bounded _) he (fun _ => Or.inl rfl)
      (fun _ β β' h => h₀ β β' (h l₀ (hd l₀))) hw.ge⟩

theorem triple_has_property : (canonical_energy_state I j path_x.zero_2).witt_vector_construction := by
  refine zero_deriv_implies_constant (option_rec I j _ _) (fun l => ?_) (by simp [canonical_energy_state, extended_state_with_energy_construction, weighted_integral_of_top_path_is_zero]) none
    fun _ _ h => h
  rcases l with _ | ⟨e, he⟩
  · rfl
  · simp [kernel_of_specific_is_empty] at he

theorem equiv_reflexive_delta_kernel_encoding : (canonical_energy_state I j x).rmk_dual.Eqv (canonical_energy_state I j x) := by
  have hd : ∀ l, negate_second_coord ((canonical_energy_state I j x).d l) = (canonical_energy_state I j x).d l := by
    rintro (_ | e) <;> ext i <;> fin_cases i <;> simp [canonical_energy_state, extended_state_with_energy_construction, negate_second_coord]
  have he := option_rec I j x (common_energy_set_of_element x)
  have hf : delta_function_structure (canonical_energy_state I j x).rmk_dual fun ω => Option.rec ω fun e => ω.approximation_step_frobenius_approximation_convergence (x e) :=
    ⟨he.one, he.zero, he.wt⟩
  exact ⟨relation_from_weight_and_data hf he (fun l => Or.inr ⟨l, (hd l).symm⟩) (fun l _ _ h => h l (hd l).symm) le_rfl,
    relation_from_weight_and_data he hf (fun l => Or.inr ⟨l, hd l⟩) (fun l _ _ h => h l (hd l)) le_rfl⟩

theorem equiv_shift_commutes (hx : x.is_admissible_path_admissible_path_inner_product) {y : ℝ} (hy : 0 ≤ y) :
    (canonical_energy_state I j (supported_smul x y)).Eqv ((canonical_energy_state I j x).scaling y) := by
  have hs := measurable_shift_preserves (option_rec I j x (common_energy_set_of_element x)) y
  rcases hy.eq_or_lt with rfl | hy
  · have h0 : ((canonical_energy_state I j x).scaling 0).witt_vector_construction :=
      zero_deriv_implies_constant hs (fun _ => zero_smul _ _) (zero_mul _) none fun _ _ h => h
    rw [show supported_smul x 0 = path_x.zero_2 by simp [supported_smul]]
    exact ⟨Relation.ReflTransGen.trans triple_has_property.1 h0.2,
      Relation.ReflTransGen.trans h0.1 triple_has_property.2⟩
  rw [show supported_smul x y = x.scaling y by simp [supported_smul, not_le.2 hy]]
  have hA := option_rec I j (x.scaling y) (common_energy_set_of_element (x.scaling y))
  have hm : ∀ f ∈ common_energy_set_of_element (x.scaling y), f / y ∈ common_energy_set_of_element x := fun f hf =>
    (kernel_scaling_equiv hx hy).1 (by rwa [mul_div_cancel₀ _ hy.ne'])
  have hw : (canonical_energy_state I j (x.scaling y)).kronecker_delta_index = ((canonical_energy_state I j x).scaling y).kronecker_delta_index := by
    simp [canonical_energy_state, extended_state_with_energy_construction, weighted_family.scaling, seminorm_scaling hy]
  refine ⟨relation_from_weight_and_data hA hs ?_ ?_ hw.le, relation_from_weight_and_data hs hA ?_ ?_ hw.ge⟩
  · rintro (_ | ⟨f, hf⟩)
    · exact Or.inl rfl
    · refine Or.inr ⟨some ⟨f / y, hm f hf⟩, ?_⟩
      ext i; fin_cases i <;> simp [canonical_energy_state, extended_state_with_energy_construction, weighted_family.scaling]; field_simp
  · rintro (_ | ⟨f, hf⟩) β β' h
    · exact h none (by simp [canonical_energy_state, extended_state_with_energy_construction, weighted_family.scaling])
    · have := h (some ⟨f / y, hm f hf⟩) (by
        ext i; fin_cases i <;> simp [canonical_energy_state, extended_state_with_energy_construction, weighted_family.scaling]; field_simp)
      exact this
  · rintro (_ | ⟨e, he⟩)
    · exact Or.inl (by simp [canonical_energy_state, extended_state_with_energy_construction, weighted_family.scaling])
    · refine Or.inr ⟨some ⟨y * e, (kernel_scaling_equiv hx hy).2 he⟩, ?_⟩
      ext i; fin_cases i <;> simp [canonical_energy_state, extended_state_with_energy_construction, weighted_family.scaling]; ring
  · rintro (_ | ⟨e, he⟩) β β' h
    · exact h none (by simp [canonical_energy_state, extended_state_with_energy_construction, weighted_family.scaling])
    · have := h (some ⟨y * e, (kernel_scaling_equiv hx hy).2 he⟩) (by
        ext i; fin_cases i <;> simp [canonical_energy_state, extended_state_with_energy_construction, weighted_family.scaling]; ring)
      simp only [path_x.scaling, mul_div_cancel_left₀ _ hy.ne'] at this
      exact this

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.delta_kernel_encoding
