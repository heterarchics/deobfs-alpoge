module
public import Proofs.graded_ideal_height_weights

@[expose] public section

noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {m : ℕ} {N : ℝ} (c : natural_params_struct)

section
omit [CharP K p]
variable {ι : Type} {dep : ι → ℕ} {ω : ι → ℝ} {γ γ' : ℝ} {Q : main_hypotheses_bundle_automorphic_transfer_framework_2 K dep}

private theorem strict_threshold_monotonicity (h : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω γ) (hγ : γ < γ') : Q ∈ weight_lt_submodule_graded_ideal_witt_constructions_2 p dep K ω γ' :=
  mem_open_sublevel_iff.2 fun a ha => (mem_closed_sublevel_iff.1 h a ha).trans_lt hγ
private theorem nonstrict_threshold_monotonicity (h : Q ∈ weight_lt_submodule_graded_ideal_witt_constructions_2 p dep K ω γ) (hγ : γ ≤ γ') : Q ∈ weight_lt_submodule_graded_ideal_witt_constructions_2 p dep K ω γ' :=
  mem_open_sublevel_iff.2 fun a ha => (mem_open_sublevel_iff.1 h a ha).trans_le hγ
end

omit [CharP K p] in
private theorem atom_eval_infimum_identity (z : module_map_teichmuller.triplet_structure ℤ) (T : Finset (Fin 7)) (θ : ℝ) :
    coannihilator_map_to_series p _ K N ((boolean_formula.atom (move_type.t z T θ)).eval (submodule_map_from_constructors p K m N)) =
      comap_submodule_graded_ideal_witt_constructions _ K (int_to_witt_vector p K z) (coefficients_small_mod_p T) (θ * N) ⊓ forall_D_t_T_o_m_x_R p _ K N := annihilator_of_image_eq_meet _

omit [CharP K p] in
private theorem eval_atom_meets_bound_instance (ω : Fin 7 → NNReal) (γ : ℝ) :
    coannihilator_map_to_series p _ K N ((boolean_formula.atom (move_type.c ω γ)).eval (submodule_map_from_constructors p K m N)) =
      weight_lt_submodule_graded_ideal_witt_constructions_2 p _ K (fun l => (ω l : ℝ)) (γ * N) ⊓ forall_D_t_T_o_m_x_R p _ K N := annihilator_of_image_eq_meet _

private theorem eval_preserves_lattice_ops {α L : Type} [Lattice L] (f : α → L) (x y : boolean_formula α) :
    (x ⊔ y).eval f = x.eval f ⊔ y.eval f ∧ (x ⊓ y).eval f = x.eval f ⊓ y.eval f := ⟨rfl, rfl⟩

theorem eval_singleton_offset_meets_bound {γ : ℝ} :
    coannihilator_map_to_series p _ K N ((natural_params_struct.o γ).eval (submodule_map_from_constructors p K m N)) = weight_gt_submodule p _ K (coefficients_small_mod_p {6}) (γ * N) ⊓ forall_D_t_T_o_m_x_R p _ K N := by
  rw [natural_params_struct.o, atom_eval_infimum_identity, zero_coefficients_graded_ideal_witt_constructions, weighted_ideal_at_zero]

theorem lower_bound_eval_a (v : Fin 3) (e : ℕ) :
    submodule_inf_intersection p K m v e (5 * c.θ * N) ⊓ forall_D_t_T_o_m_x_R p _ K N ≤ coannihilator_map_to_series p _ K N ((c.a v e).eval (submodule_map_from_constructors p K m N)) := by
  rintro Q ⟨h1, h2⟩
  simp only [submodule_inf_intersection, SetLike.mem_coe, Submodule.mem_iInf] at h1
  rw [natural_params_struct.a, mem_discriminant_set_insert_iff]
  refine ⟨by rw [atom_eval_infimum_identity]; exact ⟨h1 0, h2⟩, fun x hx => ?_⟩
  obtain ⟨z, -, rfl⟩ := List.mem_map.1 hx
  rw [atom_eval_infimum_identity]; exact ⟨h1 z, h2⟩

theorem lower_bound_eval_d (v : Fin 3) :
    submodule_inf_two_index p K m v (3 * (c.θ * N)) ⊓ forall_D_t_T_o_m_x_R p _ K N ≤ coannihilator_map_to_series p _ K N ((c.d v).eval (submodule_map_from_constructors p K m N)) := by
  rintro Q ⟨h1, h2⟩
  simp only [submodule_inf_two_index, SetLike.mem_coe, Submodule.mem_iInf] at h1
  rw [natural_params_struct.d, mem_discriminant_set_insert_iff]
  refine ⟨by rw [atom_eval_infimum_identity, mul_assoc]; exact ⟨h1 0, h2⟩, fun x hx => ?_⟩
  obtain ⟨z, -, rfl⟩ := List.mem_map.1 hx
  rw [atom_eval_infimum_identity, mul_assoc]; exact ⟨h1 z, h2⟩

theorem product_in_eval_k1 {l T s ρ : ℝ} (hθ : 0 ≤ c.θ * N) (ha : c.nonneg_real_field ≤ 1) (hb : c.transition_from_sum_type ≤ 1)
    (hT : 0 ≤ T * (l + s))
    (hg : ∀ e : ℕ, 1 ≤ e → e ≤ c.r₀ ^ 2 →
      (c.g e + 4 * c.θ) * N + 5 * c.θ * N + (e + m + 1) * (5 * c.θ * N) + 1 ≤
      T * ((e - 1) * l - s * e))
    (hγ : (c.nonneg_real_field + c.transition_from_sum_type) * (T * (l + s)) + 4 * (c.θ * N) < c.γ₁ * N)
    (hN : ((c.r₀ ^ 2 : ℕ) + 1) * (2 * (T * (l + s))) + ρ < N)
    {P : main_hypotheses_bundle_automorphic_transfer_framework_2 K (const_fin_fun 2 (m + 1))} (hP : P ∈ expressible_by_small_circuit p K m (c.r₀ ^ 2) l T s) {R : main_hypotheses_bundle_automorphic_transfer_framework_2 K (special_index_seq (m + 1))}
    (h1 : R ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 ρ) (h2 : R ∈ weight_lt_submodule_graded_ideal_witt_constructions_2 p _ K (coefficients_small_mod_p {4, 5, 6}) (c.θ * N))
    (h3 : R ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K (coefficients_small_mod_p {0, 1}) (4 * (c.θ * N))) :
    pair_shift p K m P * R ∈ coannihilator_map_to_series p _ K N (c.k₁.eval (submodule_map_from_constructors p K m N)) := by
  have hP1 := (membership_two_variable_characterization.1 hP).1
  have hr : 0 ≤ ((c.r₀ ^ 2 : ℕ) : ℝ) * (T * (l + s)) := mul_nonneg (Nat.cast_nonneg _) hT
  have product_in_graded_ideal : pair_shift p K m P * R ∈ forall_D_t_T_o_m_x_R p _ K N := strict_threshold_monotonicity (mem_set_mul_add_grade (maps_into_target_set (ω := 1)
    (by convert weighted_poly_set_bound_by_height hP using 2; ext i; fin_cases i <;> rfl)) h1) (by nlinarith)
  have hW : pair_shift p K m P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K (fun l => (c.w₁ l : ℝ)) ((c.nonneg_real_field + c.transition_from_sum_type) * (T * (l + s))) := by
    refine maps_into_target_set (mem_closed_sublevel_iff.2 fun a ha => ?_)
    have h0 := mem_closed_sublevel_iff.1 (hP1 0) a ha; have h_coeff_eq_15 := mem_closed_sublevel_iff.1 (hP1 1) a ha
    rw [linear_decomposition]
    simp only [natural_params_struct.w₁, Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith [NNReal.coe_nonneg c.nonneg_real_field, NNReal.coe_nonneg c.transition_from_sum_type]
  have h_intro_var_35 : R ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K (fun l => (c.w₁ l : ℝ)) (4 * (c.θ * N)) := mem_closed_sublevel_iff.2 fun a ha =>
    (valuation_ring_monotone_in_bound (fun l => by fin_cases l <;> simp [natural_params_struct.w₁, coefficients_small_mod_p] <;> assumption_mod_cast) a).trans
      (mem_closed_sublevel_iff.1 h3 a ha)
  rw [natural_params_struct.k₁, mem_discriminant_set_insert_iff, (eval_preserves_lattice_ops _ _ _).1, annihilator_sup_eq_meet]
  refine ⟨⟨?_, ?_⟩, fun x hx => ?_⟩
  · rw [natural_params_struct.h, eval_atom_meets_bound_instance, weight_eq_explicit]; exact Submodule.mem_inf.2 ⟨by
      simpa only [zero_add] using (mem_set2_mul_add_grade (maps_into_target_set (ω := coefficients_small_mod_p {4, 5, 6})
      (γ := 0) (mem_closed_sublevel_iff.2 fun a _ => by rw [linear_decomposition]; simp [coefficients_small_mod_p])) h2), product_in_graded_ideal⟩
  · rw [eval_atom_meets_bound_instance]; exact ⟨strict_threshold_monotonicity (mem_set_mul_add_grade hW h_intro_var_35) hγ, product_in_graded_ideal⟩
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx
  rw [Finset.mem_toList, natural_params_struct.types, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hq
  obtain ⟨⟨-, he1, e2_intertwining⟩, -⟩ := hq
  have he : (q.2 : ℝ) ≤ ((c.r₀ ^ 2 : ℕ) : ℝ) := by exact_mod_cast e2_intertwining
  rw [(eval_preserves_lattice_ops _ _ _).2, annihilator_meet_eq_sup]
  exact SetLike.le_def.1 (sup_le_sup (lower_bound_eval_a c q.1 q.2) eval_singleton_offset_meets_bound.ge) (eval_product_intersection_bound he1
    ((membership_two_variable_characterization.1 hP).2 q.1 q.2 he1 e2_intertwining) (weighted_poly_set_bound_by_height hP) h1 (by linarith) (hg q.2 he1 e2_intertwining)
    (by nlinarith [mul_le_mul_of_nonneg_right he (by linarith : (0 : ℝ) ≤ 2 * (T * (l + s)))]))

theorem product_in_eval_k2 {l T s : ℝ} {h : MvPolynomial (Fin 2) K} {δ G G' : ℕ}
    (h0 : h ≠ 0) (hh : h.IsHomogeneous δ)
    (hδ : δ ≤ G') (hG : δ + G ≤ 2 * G') (hc : conjugate_tau p _ K h ∈ span_product_submodule p K m (c.r₀ ^ 2) l T s δ)
    (hθ : 0 ≤ c.θ * N) (ha : c.nonneg_real_field ≤ 3 / 5) (hb : c.transition_from_sum_type ≤ 3 / 5) (hT : 0 ≤ T * (l + s))
    (hg : ∀ e : ℕ, 1 ≤ e → e ≤ c.r₀ ^ 2 →
      (c.g e + 4 * c.θ) * N + 5 * c.θ * N + (e + m + 1) * (5 * c.θ * N) + 1 ≤
      T * ((e - 1) * l - s * e))
    (hγ : (c.nonneg_real_field + c.transition_from_sum_type) * (T * (l + s)) + 4 * (c.θ * N) < c.γ₁ * N)
    (hN : ((c.r₀ ^ 2 : ℕ) + 1) * (2 * (T * (l + s))) + (2 * G' + c.θ * N) < N)
    (hg₂ : (c.g₂ + 2 * c.θ) * N + 3 * (c.θ * N) < G) (h_gamma_bound_11 : 3 / 5 * (2 * G') + c.θ * N ≤ c.γ₂ * N)
    {Q : main_hypotheses_bundle_automorphic_transfer_framework_2 K (special_index_seq (m + 1))} (hQ : Q ∈ weight_lt_submodule_graded_ideal_witt_constructions_2 p _ K 1 (c.θ * N)) :
    combined_map_def p K m G' * Q ∈ coannihilator_map_to_series p _ K N (c.k₂.eval (submodule_map_from_constructors p K m N)) := by
  have hr : 0 ≤ ((c.r₀ ^ 2 : ℕ) : ℝ) * (T * (l + s)) := mul_nonneg (Nat.cast_nonneg _) hT
  have ha' : (c.nonneg_real_field : ℝ) ≤ 3 / 5 := by exact_mod_cast ha
  have hb' : (c.transition_from_sum_type : ℝ) ≤ 3 / 5 := by exact_mod_cast hb
  have hQ' : ∀ ω : Fin 7 → ℝ, (∀ l, ω l ≤ 1) → Q ∈ weight_lt_submodule_graded_ideal_witt_constructions_2 p _ K ω (c.θ * N) := fun ω hω =>
    mem_open_sublevel_iff.2 fun a ha => (valuation_ring_monotone_in_bound hω a).trans_lt (mem_open_sublevel_iff.1 hQ a ha)
  have product_in_graded_ideal : combined_map_def p K m G' * Q ∈ forall_D_t_T_o_m_x_R p _ K N :=
    nonstrict_threshold_monotonicity (mem_set2_mul_add_grade (auxiliary_poly_valuation_bound (ω := 1) (τ := 1) G' le_rfl le_rfl) hQ) (by nlinarith)
  rw [natural_params_struct.k₂, mem_discriminant_set_insert_iff, (eval_preserves_lattice_ops _ _ _).1, annihilator_sup_eq_meet]
  refine ⟨⟨?_, ?_⟩, fun x hx => ?_⟩
  · rw [natural_params_struct.h, eval_atom_meets_bound_instance, weight_eq_explicit]; exact Submodule.mem_inf.2 ⟨by
      simpa only [zero_mul, zero_add] using (mem_set2_mul_add_grade (auxiliary_poly_valuation_bound
      (ω := coefficients_small_mod_p {4, 5, 6}) (τ := 0) G' (by simp [coefficients_small_mod_p]) (by simp [coefficients_small_mod_p]))
      (hQ' _ fun l => by simp only [coefficients_small_mod_p]; split_ifs <;> norm_num)), product_in_graded_ideal⟩
  · rw [eval_atom_meets_bound_instance]; refine ⟨nonstrict_threshold_monotonicity (mem_set2_mul_add_grade (auxiliary_poly_valuation_bound (τ := 3 / 5) G' (by simpa [natural_params_struct.w₂] using ha')
      (by simpa [natural_params_struct.w₂] using hb')) (hQ' _ fun l => ?_)) h_gamma_bound_11, product_in_graded_ideal⟩
    fin_cases l <;> simp [natural_params_struct.w₂] <;> linarith
  obtain ⟨v, boolean_component_weight, rfl⟩ := List.mem_map.1 hx
  have cons_le_sum_pairs : v ≠ 0 := by rintro rfl; simp at boolean_component_weight
  rw [(eval_preserves_lattice_ops _ _ _).2, (eval_preserves_lattice_ops _ _ _).2, annihilator_meet_eq_sup, annihilator_meet_eq_sup]
  exact SetLike.le_def.1 (sup_le_sup (sup_le_sup le_rfl (lower_bound_eval_d c v)) eval_singleton_offset_meets_bound.ge)
    (auxiliary_main_theorem (μ := 2 * (T * (l + s))) (g := (c.g₂ + 2 * c.θ) * N) cons_le_sum_pairs h0 hh hδ hG hθ
      (by linarith) weighted_poly_set_bound_by_height hc (fun P hP R h1 h2 h3 => product_in_eval_k1 c hθ
        (by exact_mod_cast ha'.trans (by norm_num)) (by exact_mod_cast hb'.trans (by norm_num))
        hT hg hγ hN hP h1 h2 h3) hg₂ (by nlinarith) hQ)

omit [CharP K p] in
theorem finrank_bound_by_dimension {b : Submodule K (filtration_dual p (special_index_seq (m + 1)) K N)} {F : main_hypotheses_bundle_automorphic_transfer_framework_2 K (special_index_seq (m + 1))}
    {y : triplet_structure p (Fin 7) K} {θ : ℝ}
    (hF : ev K _ y F ≠ 0) (hb : ∀ Q ∈ weight_lt_submodule_graded_ideal_witt_constructions_2 p _ K 1 θ, F * Q ∈ coannihilator_map_to_series p _ K N b) :
    (Module.finrank K (weight_lt_submodule_graded_ideal_witt_constructions_2 p (special_index_seq (m + 1)) K 1 θ) : ℝ) ≤
      relative_rank_complement (dual_annihilator_of_submodule p _ K N (comap_submodule_graded_ideal_witt_constructions _ K y (coefficients_small_mod_p Finset.univ) θ)) b := by
  have hF0 : F ≠ 0 := fun h => hF (by rw [h, map_zero])
  have hinj : Function.Injective (LinearMap.mulLeft K F) := fun x y h => mul_left_cancel₀ hF0 h
  simp only [relative_rank_complement]
  rw [le_sub_iff_add_le, (Submodule.equivMapOfInjective _ hinj (weight_lt_submodule_graded_ideal_witt_constructions_2 p _ K 1 θ)).finrank_eq]
  norm_cast
  refine finrank_bound_disjoint_annihilator (fun _ ⟨Q, hQ, e⟩ => e ▸ hb Q hQ) (Submodule.disjoint_def.2 ?_)
  rintro _ ⟨Q, hQ, rfl⟩ h
  rw [annihilator_of_image_eq_meet] at h
  have e1 : coefficients_small_mod_p (Finset.univ : Finset (Fin 7)) = 1 := funext fun l => by simp [coefficients_small_mod_p]
  have h2 := divisibility_membership_transfer_nonvanishing hF (by rw [← e1]; exact h.1)
  have h4 : transpose_2 _ K y Q = 0 :=
    MvPolynomial.support_eq_empty.1 (Finset.eq_empty_of_forall_notMem fun a ha => lt_asymm
      (mem_open_sublevel_iff.1 (mem_set2_mul_preserves_grade (fun _ => zero_le_one) y hQ) a ha)
      (mem_open_superlevel_iff.1 (id h2 : _ ∈ weight_gt_submodule p _ K 1 θ) a ha))
  have h5 := congrArg (transpose_2 _ K (-y)) h4
  rw [← ahs_additive, neg_add_cancel, one_zero_id, AlgHom.id_apply, map_zero] at h5
  simp [h5]

end entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions
