module

public import Proofs.path_support_pairing_algebra
public import Proofs.submodule_valuation_norm
public import Proofs.antitone_integral_bounds_2

@[expose] public section

open Finset
open scoped NNReal ENNReal
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.mixed_sub_approximation_convergence
open matroid_structure_entropy_decomposition_determinant_4 matroid_structure_entropy_decomposition_determinant_4.Sub

variable {r : finite_generation_bound (path_x Nat_index_type) (path_x Nat_index_type)} {I : Finset Nat_index_type} {A : indexed_extension_data r I}
  {ι σ : Type} [Fintype ι] [Fintype σ] [DecidableEq σ]

theorem eval_zero_eq_default (x : path_x Nat_index_type) : supported_smul x 0 = path_x.integrable_zero_2 := by
  simp [supported_smul]

private theorem pc_at_zero_eq_default y (_ : Bool) : A.pc (supported_smul y 0) = A.pc path_x.integrable_zero_2 := by
  rw [eval_zero_eq_default]

private theorem proj_onto_set y (_ : Bool) : A.pr (supported_smul y 0) = A.pr path_x.integrable_zero_2 := by
  rw [eval_zero_eq_default]

theorem pair_eval_property (h : compatible_relation r) (A : indexed_extension_data r I) {x : path_x Nat_index_type} (hx : is_valid_indexed_element I x) :
    gaussian_embedding_chernoff A.r (fun (_ : Bool) y => A.pc (supported_smul x y)) (fun _ y => A.pr (supported_smul x y))
      fun _ _ => path_x.pairing_formula_via_coefficients I x x :=
  let ⟨q, ξ, r', hF, hg, hN⟩ := h.chain I (fun _ => x) (fun _ => hx.1) hx.supported_self_pairing
  ⟨q, ξ, r', hF, hg, fun b a m => by
    rw [← hN]
    exact A.agree (fun k => ⟨supported_smul x (b k).2.1, (b k).2.2⟩) (fun i => ⟨supported_smul x (a i).2.1, (a i).2.2⟩)
      m (fun _ => hx.supported_smul _) fun _ => hx.supported_smul _⟩

abbrev kernel_sub (ρ : relation_data_indexed_norm_entropy_fiber A.r) : ρ.Sub Unit := ρ.K ⟨A.pr path_x.integrable_zero_2, 0⟩
abbrev upper_sub (ρ : relation_data_indexed_norm_entropy_fiber A.r) (c : ℝ) : ρ.Sub Unit := ρ.U ⟨A.pc path_x.integrable_zero_2, c⟩
abbrev mixed_sub (ρ : relation_data_indexed_norm_entropy_fiber A.r) (x : path_x Nat_index_type) (c b : ℝ) : ρ.Sub Unit :=
  ρ.predicate_monotone_in_radius_v2 ⟨A.pr path_x.integrable_zero_2, 0⟩ (fun y => A.pc (supported_smul x y)) c b
def is_valid_center (A : indexed_extension_data r I) (u : A.C) : Prop :=
  u = A.pc path_x.integrable_zero_2 ∨ ∃ x b, is_valid_indexed_element I x ∧ 0 < indexed_norm I x ∧ u = A.trace_zero_sl2_subalgebra x b

section cut
variable {C R : Type} {r : finite_generation_bound C R} (ρ : relation_data_indexed_norm_entropy_fiber r) (k₀ : Tag R) (γ : ℝ → C) (c b : ℝ)

theorem comparison_via_construction : ρ.K k₀ ≤ ρ.predicate_monotone_in_radius_v2 k₀ γ c b :=
  (ρ.glb_characterization_of k₀ γ c b).2 fun _ ⟨_, _, e⟩ => e ▸ le_sup_right

theorem le_each_member {y : ℝ} (hy : 0 ≤ y) : ρ.predicate_monotone_in_radius_v2 k₀ γ c b ≤ ρ.U ⟨γ y, c - y * b⟩ ⊔ ρ.K k₀ :=
  (ρ.glb_characterization_of k₀ γ c b).1 ⟨y, hy, rfl⟩

theorem rho_upper_bound_mixed_sub_approximation_convergence : ρ.predicate_monotone_in_radius_v2 k₀ γ c b ≤ ρ.U ⟨γ 0, c⟩ ⊔ ρ.K k₀ := by
  simpa using le_each_member ρ k₀ γ c b le_rfl
end cut

theorem indicator_zero_or_one (b : ℝ) : gaussian_tail_probability_indexed_norm_entropy_fiber 0 b = if b ≤ 0 then 1 else 0 := by
  unfold gaussian_tail_probability_indexed_norm_entropy_fiber; split_ifs <;> simp [*]

variable (ρ : relation_data_indexed_norm_entropy_fiber A.r)

theorem mixed_le_upper_join_kernel_v (x : path_x Nat_index_type) (c b : ℝ) : mixed_sub ρ x c b ≤ upper_sub ρ c ⊔ kernel_sub ρ := by
  simpa only [eval_zero_eq_default] using rho_upper_bound_mixed_sub_approximation_convergence ρ ⟨A.pr path_x.integrable_zero_2, 0⟩ (fun y => A.pc (supported_smul x y)) c b

theorem rho_eval_dichotomy (h : compatible_relation r) {x : path_x Nat_index_type} (hx : is_valid_indexed_element I x) (b : ℝ) :
    (∃ u, is_valid_center A u ∧ ∀ c, mixed_sub ρ x c b = ρ.U ⟨u, c⟩ ⊔ kernel_sub ρ) ∨ ∀ c, mixed_sub ρ x c b = kernel_sub ρ := by
  have hF := pair_eval_property h A hx
  rcases lt_or_ge 0 (indexed_norm I x) with hs | hs
  · exact Or.inl ⟨A.trace_zero_sl2_subalgebra x b, Or.inr ⟨x, b, hx, hs, rfl⟩, fun c =>
      (hF.U_join_K_eq_pc_halfspace (pc_at_zero_eq_default x) (proj_onto_set x) ρ A.integral_scaling_preserves_relation true (Real.sqrt_pos.1 hs) (A.source x b hx hs)
        c).symm⟩
  have h0 : √(path_x.pairing_formula_via_coefficients I x x) = 0 := le_antisymm hs (Real.sqrt_nonneg _)
  have hrel := fun c => hF.measure_rel_pc_base (pc_at_zero_eq_default x) (proj_onto_set x) ρ true c b
  by_cases hb : b ≤ 0 <;> simp only [h0, indicator_zero_or_one, hb, ↓reduceIte] at hrel
  · refine Or.inl ⟨A.pc path_x.integrable_zero_2, Or.inl rfl, fun c =>
      le_antisymm (mixed_le_upper_join_kernel_v ρ x c b) (ρ.M.strict ?_)⟩
    have hU : ρ.M.rel (upper_sub ρ c ⊔ kernel_sub ρ) (kernel_sub ρ) = ENNReal.ofReal (Real.exp c) := by
      rw [distance_structure_entropy_decomposition_determinant.rel_sup_right_eq_submodule_relation_properties, relation_data_indexed_norm_entropy_fiber.rel_U_K_eq_n]
      congr 1
      simpa [eval_zero_eq_default] using hF.ev_z_ratio_formula (pc_at_zero_eq_default x) (proj_onto_set x) true le_rfl c 0
    have := ρ.M.rel_add (comparison_via_construction ρ _ _ c b) (mixed_le_upper_join_kernel_v ρ x c b)
    rw [hU, hrel c, mul_one] at this
    exact (ENNReal.add_left_inj ENNReal.ofReal_ne_top).1 (by rw [zero_add]; exact this.symm)
  · exact Or.inr fun c => le_antisymm
      (ρ.M.strict (by simp [hrel])) (comparison_via_construction ρ _ _ c b)

omit [DecidableEq σ] in
theorem rho_eval_valuation_match (h : compatible_relation r) {x : path_x Nat_index_type} (hx : is_valid_indexed_element I x) (b : ℝ) (v : σ → ℚ) :
    ∃ u w, is_valid_center A u ∧ ∀ c, vec_single_of_vanishing v (mixed_sub ρ x c b) ⊔ pow σ (kernel_sub ρ) =
      vec_single_of_vanishing w (ρ.U ⟨u, c⟩) ⊔ pow σ (kernel_sub ρ) := by
  rcases rho_eval_dichotomy ρ h hx b with ⟨u, hu, he⟩ | he
  · exact ⟨u, v, hu, fun c => by rw [he, valuation_preserves_sup, sup_assoc, sup_eq_right.2 (sub_vector_le_pow v _)]⟩
  · exact ⟨A.pc path_x.integrable_zero_2, fun _ => 0, Or.inl rfl, fun c => by
      rw [he, sup_eq_right.2 (sub_vector_le_pow v _), valuation_of_zero_is_bot, bot_sup_eq]⟩

theorem rel_equals_N_submodule_rank_relation_3 {C R : Type} [Preorder C] [Preorder R] {r : matrix_norm_structure_indexed_norm_entropy_fiber C R} (ρ : relation_data_indexed_norm_entropy_fiber r) (k : R)
    (a : ι → C) (w : Matrix σ ι ℚ) :
    ρ.M.rel (growth_from_cols w (ρ.U ∘ a) ⊔ pow σ (ρ.K k)) (pow σ (ρ.K k)) = r.N (fun _ : σ => k) a w := by
  rw [distance_structure_entropy_decomposition_determinant.rel_sup_right_eq_submodule_relation_properties, ← identity_matrix_pow_eq]
  exact (ρ.rel_eq a (fun _ => k) 1 w).trans (by rw [Matrix.one_mul])

def pair_bounded (ρ : relation_data_indexed_norm_entropy_fiber A.r) (σ : Type) [Fintype σ] (c : ℝ) : ρ.Sub σ := pow σ (upper_sub ρ c ⊔ kernel_sub ρ)

def weighted_upper_sub (ρ : relation_data_indexed_norm_entropy_fiber A.r) (u : ι → A.C) (w : Matrix σ ι ℚ) (c : ℝ) : ρ.Sub σ :=
  growth_from_cols w (ρ.U ∘ fun i => ⟨u i, c⟩) ⊔ pow σ (kernel_sub ρ)

section weighted_upper_sub
variable (u : ι → A.C) (w : Matrix σ ι ℚ)

theorem rel_exp_formula (c : ℝ) : ρ.M.rel (weighted_upper_sub ρ u w c) (pow σ (kernel_sub ρ)) =
    ENNReal.ofReal
      (Real.exp c * A.r.N (fun _ : σ => ⟨A.pr path_x.integrable_zero_2, 0⟩) (fun i => ⟨u i, 0⟩) w) := by
  have := A.integral_scaling_preserves_relation.col (fun _ : σ => (⟨A.pr path_x.integrable_zero_2, 0⟩ : Tag A.R)) (fun i => ⟨u i, 0⟩) w c
  simp only [Function.comp_def, Tag.up, zero_add] at this
  rw [weighted_upper_sub, rel_equals_N_submodule_rank_relation_3, ← this, ENNReal.ofReal_coe_nnreal]

theorem rel_exp_difference_formula (hu : ∀ i, is_valid_center A (u i)) {c c' : ℝ} (hc : c' ≤ c) :
    ρ.M.rel (weighted_upper_sub ρ u w c ⊔ pair_bounded ρ σ c') (pow σ (kernel_sub ρ)) =
      ENNReal.ofReal ((Real.exp c - Real.exp c') *
        A.r.N (fun _ : σ => ⟨A.pr path_x.integrable_zero_2, 0⟩) (fun i => ⟨u i, 0⟩) w +
          Real.exp c' * Fintype.card σ) := by
  have e : weighted_upper_sub ρ u w c ⊔ pair_bounded ρ σ c' = growth_from_cols (Matrix.fromCols w 1)
      (ρ.U ∘ Sum.elim (fun i => ⟨u i, c⟩) fun _ : σ => ⟨A.pc path_x.integrable_zero_2, c'⟩) ⊔ pow σ (kernel_sub ρ) := by
    rw [Sum.comp_elim, span_fromCols_sup, weighted_upper_sub, pair_bounded, pow_sup_distrib_submodule_lattice_operations, sup_sup_sup_comm, sup_idem]
    congr 2
    exact (identity_span_eq _).symm
  have hs := A.integral_scaling_preserves_relation.col (fun _ : σ => (⟨A.pr path_x.integrable_zero_2, 0⟩ : Tag A.R))
    (Sum.elim (fun i => (⟨u i, c - c'⟩ : Tag A.C)) fun _ : σ => ⟨A.pc path_x.integrable_zero_2, 0⟩)
    (Matrix.fromCols w 1) c'
  rw [A.column_norm_nonneg u w (c - c') (sub_nonneg.2 hc) hu, Sum.comp_elim] at hs
  simp only [Function.comp_def, Tag.up, sub_add_cancel, add_sub_cancel, zero_add, add_zero] at hs
  rw [e, rel_equals_N_submodule_rank_relation_3, ← ENNReal.ofReal_coe_nnreal, hs,
    show Real.exp c = Real.exp (c - c') * Real.exp c' by rw [← Real.exp_add, sub_add_cancel]]
  congr 1
  ring
end weighted_upper_sub

variable (v : Matrix σ ι ℚ) (x : ι → path_x Nat_index_type) (β₀ : ι → ℝ)

def min_remainder (β c : ℝ) : ρ.Sub σ := (growth_from_cols v fun i => mixed_sub ρ (x i) c (β - β₀ i)) ⊔ pow σ (kernel_sub ρ)

def approximation_weight (β : ℝ) : ℝ := (ρ.M.rel (min_remainder ρ v x β₀ β 0) (pow σ (kernel_sub ρ))).toReal

omit [DecidableEq σ] in
theorem f_monotone_in_x {β β' c c' : ℝ} (hβ : β' ≤ β) (hc : c ≤ c') :
    min_remainder ρ v x β₀ β c ≤ min_remainder ρ v x β₀ β' c' :=
  sup_le_sup_right (matrix_norm_monotone_mixed_sub_approximation_convergence v fun _ => ρ.monotonicity_of_fiber_count_bounds _ _ hc (sub_le_sub_right hβ _)) _

omit [DecidableEq σ] in
theorem f_bounded_by_threshold (β c : ℝ) : min_remainder ρ v x β₀ β c ≤ pair_bounded ρ σ c :=
  sup_le (matrix_norm_bounded_by_pow v fun _ => mixed_le_upper_join_kernel_v ρ _ c _) (sub_pow_mono le_sup_right)

variable {x}

omit [DecidableEq σ] in
theorem equals_mixed_sub_approximation_convergence (h : compatible_relation r) (hx : ∀ i, is_valid_indexed_element I (x i)) (β : ℝ) :
    ∃ (u : ι → A.C) (w : Matrix σ ι ℚ), (∀ i, is_valid_center A (u i)) ∧
      ∀ c, min_remainder ρ v x β₀ β c = weighted_upper_sub ρ u w c := by
  choose u w hu he using fun i => rho_eval_valuation_match ρ h (hx i) (β - β₀ i) fun m => v m i
  exact ⟨u, fun m i => w i m, hu, fun c => matrix_norm_join_congruence fun i => he i c⟩

theorem interleave_map (h : compatible_relation r) (hx : ∀ i, is_valid_indexed_element I (x i)) :
    measure_structure_mixed_sub_approximation_convergence (pow σ (kernel_sub ρ)) (min_remainder ρ v x β₀) (pair_bounded ρ σ) (approximation_weight ρ v x β₀) := by
  have hrel : ∀ β c, ρ.M.rel (min_remainder ρ v x β₀ β c) (pow σ (kernel_sub ρ)) =
      ENNReal.ofReal (Real.exp c * approximation_weight ρ v x β₀ β) := fun β c => by
    obtain ⟨u, w, -, he⟩ := equals_mixed_sub_approximation_convergence ρ v β₀ h hx β
    simp only [approximation_weight, he, rel_exp_formula, Real.exp_zero, one_mul, ENNReal.ofReal_coe_nnreal,
      ENNReal.coe_toReal]
  refine ⟨fun _ _ => le_sup_right, f_monotone_in_x ρ v x β₀, fun c c' hc =>
      sub_pow_mono (sup_le_sup_right (ρ.monotone_map_2 (a := ⟨_, c⟩) (b := ⟨_, c'⟩) ⟨rfl, hc⟩) _),
    f_bounded_by_threshold ρ v x β₀, fun a b hab => ENNReal.toReal_mono (by simp [hrel])
      (ρ.M.rel_mono_left_modular_lattice_metric_3 (f_monotone_in_x ρ v x β₀ hab le_rfl) _), fun _ => ENNReal.toReal_nonneg,
    hrel, fun β {c c'} hc => ?_⟩
  obtain ⟨u, w, hu, he⟩ := equals_mixed_sub_approximation_convergence ρ v β₀ h hx β
  have h2 := rel_exp_difference_formula ρ u w hu (le_refl c')
  rw [sub_self, zero_mul, zero_add,
    sup_eq_right.2 ((he c').symm.trans_le (f_bounded_by_threshold ρ v x β₀ β c'))] at h2
  have h3 := ρ.M.rel_add (A := weighted_upper_sub ρ u w c ⊔ pair_bounded ρ σ c') (B := pair_bounded ρ σ c')
    (sub_pow_mono le_sup_right) le_sup_right
  rw [rel_exp_difference_formula ρ u w hu hc, distance_structure_entropy_decomposition_determinant.rel_sup_right_eq_submodule_relation_properties, ← he, h2,
    ENNReal.ofReal_add (mul_nonneg (sub_nonneg.2 (Real.exp_le_exp.2 hc)) (NNReal.coe_nonneg _))
      (by positivity)] at h3
  rw [approximation_weight, he 0, rel_exp_formula, Real.exp_zero, one_mul, ENNReal.ofReal_coe_nnreal,
    ENNReal.coe_toReal]
  exact (ENNReal.add_left_inj ENNReal.ofReal_ne_top).1 h3.symm

def scaled_approximating_set (ρ : relation_data_indexed_norm_entropy_fiber A.r) (v : Matrix σ ι ℚ) (x : ι → path_x Nat_index_type) (β₀ : ι → ℝ) (a : ℝ) : ρ.Sub σ :=
  growth_from_cols v (ρ.U ∘ fun i => ⟨A.pc (supported_smul (x i) a), a * β₀ i⟩) ⊔ pow σ (kernel_sub ρ)

omit [DecidableEq σ] in
theorem scaled_bound_mixed_sub_approximation_convergence {a : ℝ} (ha : 0 < a) (β : ℝ) :
    min_remainder ρ v x β₀ β (a * β) ≤ scaled_approximating_set ρ v x β₀ a := by
  rw [min_remainder, scaled_approximating_set]
  refine sup_le (Finset.sup_le fun i _ => ?_) le_sup_right
  have h1 := le_each_member ρ ⟨A.pr path_x.integrable_zero_2, 0⟩ (fun y => A.pc (supported_smul (x i) y)) (a * β) (β - β₀ i) ha.le
  rw [mul_sub, sub_sub_cancel] at h1
  have h2 := column_valuation_bounded_by_matrix_norm v (ρ.U ∘ fun i => (⟨A.pc (supported_smul (x i) a), a * β₀ i⟩ : Tag A.C)) i
  exact (image_monotone_subset _ h1).trans ((valuation_join_bound _ _ _).trans (sup_le_sup_right h2 _))

omit [DecidableEq σ] in
theorem finite_sup_approximation (h : compatible_relation r) (hx : ∀ i, is_valid_indexed_element I (x i)) {a : ℝ} (ha : 0 < a) {ε : ℝ≥0∞}
    (hε : 0 < ε) :
    ∃ B : Finset ℝ, ρ.M.rel (scaled_approximating_set ρ v x β₀ a)
      ((B.sup fun β => min_remainder ρ v x β₀ β (a * β)) ⊔ pow σ (kernel_sub ρ)) ≤ ε := by
  obtain ⟨δ, hδ, hsum⟩ := ENNReal.exists_pos_sum_of_countable' hε.ne' ι
  choose B hB using fun i =>
    (pair_eval_property h A (hx i)).approximation_pc_finite_sup (pc_at_zero_eq_default (x i)) (proj_onto_set (x i)) ρ true ha (a * β₀ i) (hδ i)
  refine ⟨univ.biUnion fun i => (B i).image (β₀ i + ·), (rel_subadditive _ _ _ _).trans
    (add_le_of_le_of_nonpos ((rel_matrix_weighted_sum_bound _ v _ _ fun i => (valuation_join_bound _ _ _).trans
      (sup_le ?_ le_sup_right)).trans ((sum_le_sum fun i _ => hB i).trans
        ((ENNReal.sum_le_tsum _).trans hsum.le))) (ρ.M.rel_zero_of_le le_sup_right).le)⟩
  refine Finset.sup_induction (p := fun Y => vec_single_of_vanishing (fun m => v m i) Y ≤ _)
    ((sub_vector_le_pow _ _).trans ((sub_pow_mono bot_le).trans le_sup_right))
    (fun _ h₁ _ h₂ => (valuation_preserves_sup _ _ _).trans_le (sup_le h₁ h₂)) fun b hb => ?_
  have := column_valuation_bounded_by_matrix_norm v (fun j => mixed_sub ρ (x j) (a * (β₀ i + b)) (β₀ i + b - β₀ j)) i
  simp only [add_sub_cancel_left] at this
  simp only [← mul_add]
  exact this.trans (le_sup_left.trans ((Finset.le_sup (f := fun β => min_remainder ρ v x β₀ β (a * β))
    (mem_biUnion.2 ⟨i, mem_univ _, mem_image_of_mem _ hb⟩)).trans le_sup_left))

theorem eq_sum_products (h : compatible_relation r) (hx : ∀ i, is_valid_indexed_element I (x i)) {a : ℝ} (ha : 0 < a) :
    (MeasureTheory.Integrable fun β => a * Real.exp (a * β) * approximation_weight ρ v x β₀ β) ∧
    (A.r.N (fun _ : σ => ⟨A.pr path_x.integrable_zero_2, 0⟩) (fun i => ⟨A.pc (supported_smul (x i) a), a * β₀ i⟩) v : ℝ) =
      ∫ β, a * Real.exp (a * β) * approximation_weight ρ v x β₀ β :=
  (interleave_map ρ v β₀ h hx).integrability_and_equality_from_spanning ha (scaled_bound_mixed_sub_approximation_convergence ρ v β₀ ha) (NNReal.coe_nonneg _)
    (by rw [scaled_approximating_set, rel_equals_N_submodule_rank_relation_3, ENNReal.ofReal_coe_nnreal]) fun _ => finite_sup_approximation ρ v β₀ h hx ha

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.mixed_sub_approximation_convergence
