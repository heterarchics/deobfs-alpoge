module

public import Proofs.supported_path_algebra
public import Proofs.submodule_valuation_bounds
public import Proofs.exp_integral_antitone_bounds

@[expose] public section

open Finset
open scoped NNReal ENNReal
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.mixed_sub_approximation_convergence
open matroid_structure_entropy_decomposition_determinant_2 matroid_structure_entropy_decomposition_determinant_2.Sub

variable {r : tagged_rmk (path_x Nat_index_type) (path_x Nat_index_type)} {I : Finset Nat_index_type} {A : indexed_extension_data r I}
  {ι σ : Type} [Fintype ι] [Fintype σ] [DecidableEq σ]

theorem add_zero_identity_mixed_sub_approximation_convergence (x : path_x Nat_index_type) : truncated_shift x 0 = path_x.zero_2 := ite_eq_left le_rfl

theorem pc_pr_decomposition (h : compatible_relation r) (A : indexed_extension_data r I) {x : path_x Nat_index_type} (hx : is_valid_indexed_element I x) :
    gaussian_embedding_chernoff A.r (fun (_ : Bool) y => A.pc (truncated_shift x y)) (fun _ y => A.pr (truncated_shift x y))
      fun _ _ => path_x.step_repr_inner_product_formula I x x := by
  obtain ⟨q, ξ, r', hr', hξ, hN⟩ := h.chain I (fun _ => x) (fun _ => hx.1) hx.supported_implies_self_comparable
  refine ⟨q, ξ, r', hr', hξ, fun b a m => (A.agree (fun k => ⟨truncated_shift x (b k).2.1, (b k).2.2⟩)
    (fun i => ⟨truncated_shift x (a i).2.1, (a i).2.2⟩) m (fun _ => hx.truncated_shift _) fun _ => hx.truncated_shift _).trans (hN b a m)⟩

abbrev kernel_sub (ρ : relation_data_indexed_norm_entropy_fiber A.r) : ρ.Sub Unit := ρ.K ⟨A.pr path_x.zero_2, 0⟩
abbrev upper_sub (ρ : relation_data_indexed_norm_entropy_fiber A.r) (c : ℝ) : ρ.Sub Unit := ρ.U ⟨A.pc path_x.zero_2, c⟩
abbrev mixed_sub (ρ : relation_data_indexed_norm_entropy_fiber A.r) (x : path_x Nat_index_type) (c b : ℝ) : ρ.Sub Unit :=
  ρ.step_indicator_diff_orthogonal_pair_lattice_steps ⟨A.pr path_x.zero_2, 0⟩ (fun y => A.pc (truncated_shift x y)) c b
def is_valid_center (A : indexed_extension_data r I) (u : A.C) : Prop :=
  u = A.pc path_x.zero_2 ∨ ∃ x b, is_valid_indexed_element I x ∧ 0 < indexed_norm I x ∧ u = A.value_group_s x b

section cut
variable {C R : Type} {r : tagged_rmk C R} (ρ : relation_data_indexed_norm_entropy_fiber r) (k₀ : Tag R) (γ : ℝ → C) (c b : ℝ)

theorem k_bound_le : ρ.K k₀ ≤ ρ.step_indicator_diff_orthogonal_pair_lattice_steps k₀ γ c b :=
  (ρ.is_glb_fiber_count_bounds k₀ γ c b).2 (by rintro _ ⟨y, -, rfl⟩; exact le_sup_right)

theorem le_each_member {y : ℝ} (hy : 0 ≤ y) : ρ.step_indicator_diff_orthogonal_pair_lattice_steps k₀ γ c b ≤ ρ.U ⟨γ y, c - y * b⟩ ⊔ ρ.K k₀ :=
  (ρ.is_glb_fiber_count_bounds k₀ γ c b).1 ⟨y, hy, rfl⟩

theorem mixed_le_upper_zero_join_kernel : ρ.step_indicator_diff_orthogonal_pair_lattice_steps k₀ γ c b ≤ ρ.U ⟨γ 0, c⟩ ⊔ ρ.K k₀ := by
  simpa only [zero_mul, sub_zero] using le_each_member ρ k₀ γ c b le_rfl
end cut

theorem gaussian_tail_at_zero_is_zero_or_one (b : ℝ) : gaussian_tail_probability_indexed_norm_entropy_fiber 0 b = if b ≤ 0 then 1 else 0 := by
  rw [gaussian_tail_probability_indexed_norm_entropy_fiber]
  split_ifs with hb <;> simp [hb]

variable (ρ : relation_data_indexed_norm_entropy_fiber A.r)

theorem mixed_le_upper_join_kernel_v (x : path_x Nat_index_type) (c b : ℝ) : mixed_sub ρ x c b ≤ upper_sub ρ c ⊔ kernel_sub ρ := by
  simpa only [add_zero_identity_mixed_sub_approximation_convergence] using mixed_le_upper_zero_join_kernel ρ ⟨A.pr path_x.zero_2, 0⟩ (fun y => A.pc (truncated_shift x y)) c b

theorem mixed_decomposition_dichotomy (h : compatible_relation r) {x : path_x Nat_index_type} (hx : is_valid_indexed_element I x) (b : ℝ) :
    (∃ u, is_valid_center A u ∧ ∀ c, mixed_sub ρ x c b = ρ.U ⟨u, c⟩ ⊔ kernel_sub ρ) ∨ ∀ c, mixed_sub ρ x c b = kernel_sub ρ := by
  have hc : ∀ _ : Bool, A.pc (truncated_shift x 0) = A.pc path_x.zero_2 := fun _ => by rw [add_zero_identity_mixed_sub_approximation_convergence]
  have hr : ∀ _ : Bool, A.pr (truncated_shift x 0) = A.pr path_x.zero_2 := fun _ => by rw [add_zero_identity_mixed_sub_approximation_convergence]
  rcases (self_inner_nonneg I x).eq_or_lt with h₀ | h₀
  · have len : ∀ c, ρ.M.rel (mixed_sub ρ x c b) (kernel_sub ρ) = ENNReal.ofReal (Real.exp c * if b ≤ 0 then 1 else 0) :=
      fun c => by rw [(pc_pr_decomposition h A hx).rel_measure_single hc hr ρ true c b, ← h₀, Real.sqrt_zero, gaussian_tail_at_zero_is_zero_or_one]
    by_cases hb : b ≤ 0
    · refine .inl ⟨_, .inl rfl, fun c => le_antisymm (mixed_le_upper_join_kernel_v ρ x c b) (ρ.M.strict ?_)⟩
      have e := ρ.M.rel_add (k_bound_le ρ _ _ c b) (mixed_le_upper_join_kernel_v ρ x c b)
      have one := (pc_pr_decomposition h A hx).one_eq_mk_zero_zero_gamma_ordered_group_construction hc hr true le_rfl c 0
      rw [add_zero_identity_mixed_sub_approximation_convergence] at one
      rw [ρ.M.rel_sup_right, ρ.rel_U_K_eq, one, len, ite_eq_left hb] at e
      simp only [sub_zero, mul_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, zero_div,
        add_zero] at e
      exact (ENNReal.add_left_inj ENNReal.ofReal_ne_top).1 (e.symm.trans (zero_add _).symm)
    · refine .inr fun c => le_antisymm (ρ.M.strict ?_) (k_bound_le ρ _ _ c b)
      rw [len, ite_eq_right hb, mul_zero, ENNReal.ofReal_zero]
  · have hs : 0 < indexed_norm I x := Real.sqrt_pos.2 h₀
    exact .inl ⟨_, .inr ⟨x, b, hx, hs, rfl⟩, fun c =>
      ((pc_pr_decomposition h A hx).U_join_K_equals_gaussian hc hr ρ A.commutation_preserves_relation true h₀ (A.source x b hx hs) c).symm⟩

omit [DecidableEq σ] in
theorem existence_small (h : compatible_relation r) {x : path_x Nat_index_type} (hx : is_valid_indexed_element I x) (b : ℝ) (v : σ → ℚ) : ∃ u w, is_valid_center A u ∧
    ∀ c, Sub_scaled v (mixed_sub ρ x c b) ⊔ pow σ (kernel_sub ρ) = Sub_scaled w (ρ.U ⟨u, c⟩) ⊔ pow σ (kernel_sub ρ) := by
  rcases mixed_decomposition_dichotomy ρ h hx b with ⟨u, hu, e⟩ | e
  · refine ⟨u, v, hu, fun c => ?_⟩
    rw [e, vector_image_sup, sup_assoc, sup_eq_right.2 (valuation_le_pow_mixed_sub_approximation_convergence _ _)]
  · refine ⟨_, fun _ => 0, .inl rfl, fun c => ?_⟩
    rw [e, valuation_zero_eq_bot, bot_sup_eq, sup_eq_right.2 (valuation_le_pow_mixed_sub_approximation_convergence _ _)]

theorem rel_equals_N_submodule_rank_relation_2 {C R : Type} [Preorder C] [Preorder R] {r : norm_structure_indexed_norm_entropy_fiber C R} (ρ : relation_data_indexed_norm_entropy_fiber r) (k : R) (a : ι → C)
    (w : Matrix σ ι ℚ) : ρ.M.rel (sup_map_matrix w (ρ.U ∘ a) ⊔ pow σ (ρ.K k)) (pow σ (ρ.K k)) = r.N (fun _ : σ => k) a w := by
  rw [ρ.M.rel_sup_right, ← identity_matrix_kernel_eq_pow]
  exact (ρ.rel_eq a (fun _ => k) 1 w).trans (by rw [Matrix.one_mul])

def delta_family (ρ : relation_data_indexed_norm_entropy_fiber A.r) (σ : Type) [Fintype σ] (c : ℝ) : ρ.Sub σ := pow σ (upper_sub ρ c ⊔ kernel_sub ρ)

def weighted_upper_sub (ρ : relation_data_indexed_norm_entropy_fiber A.r) (u : ι → A.C) (w : Matrix σ ι ℚ) (c : ℝ) : ρ.Sub σ :=
  sup_map_matrix w (ρ.U ∘ fun i => ⟨u i, c⟩) ⊔ pow σ (kernel_sub ρ)

section weighted_upper_sub
variable (u : ι → A.C) (w : Matrix σ ι ℚ)

theorem weighted_upper_rel_exp (c : ℝ) : ρ.M.rel (weighted_upper_sub ρ u w c) (pow σ (kernel_sub ρ)) =
    ENNReal.ofReal (Real.exp c * A.r.N (fun _ : σ => ⟨A.pr path_x.zero_2, 0⟩) (fun i => ⟨u i, 0⟩) w) := by
  rw [weighted_upper_sub, rel_equals_N_submodule_rank_relation_2, ← A.commutation_preserves_relation.col, ENNReal.ofReal_coe_nnreal]
  simp only [Function.comp_def, Tag.up, zero_add]

theorem rel_measure_explicit_formula (hu : ∀ i, is_valid_center A (u i)) {c c' : ℝ} (hc : c' ≤ c) :
    ρ.M.rel (weighted_upper_sub ρ u w c ⊔ delta_family ρ σ c') (pow σ (kernel_sub ρ)) = ENNReal.ofReal ((Real.exp c - Real.exp c') *
      A.r.N (fun _ : σ => ⟨A.pr path_x.zero_2, 0⟩) (fun i => ⟨u i, 0⟩) w + Real.exp c' * Fintype.card σ) := by
  have e : weighted_upper_sub ρ u w c ⊔ delta_family ρ σ c' = sup_map_matrix (Matrix.fromCols w 1)
      (ρ.U ∘ Sum.elim (fun i => ⟨u i, c⟩) fun _ : σ => ⟨A.pc path_x.zero_2, c'⟩) ⊔ pow σ (kernel_sub ρ) := by
    rw [weighted_upper_sub, delta_family, pow_sup_eq, Sum.comp_elim, fromCols_sup, ← sup_sup_distrib_right, ← id_eq_id_x (upper_sub ρ c')]
    rfl
  have tags : (Sum.elim (fun i => ⟨u i, c⟩) fun _ : σ => ⟨A.pc path_x.zero_2, c'⟩ : ι ⊕ σ → Tag A.C) =
      Tag.up c' ∘ Sum.elim (fun i => ⟨u i, c - c'⟩) fun _ : σ => ⟨A.pc path_x.zero_2, 0⟩ := by
    funext i
    cases i <;> simp [Tag.up]
  rw [e, rel_equals_N_submodule_rank_relation_2, ← ENNReal.ofReal_coe_nnreal, tags, A.commutation_preserves_relation.col, A.valid_c_implies_N_property u w _ (sub_nonneg.2 hc) hu,
    Real.exp_sub]
  congr 1
  field_simp
end weighted_upper_sub

variable (v : Matrix σ ι ℚ) (x : ι → path_x Nat_index_type) (β₀ : ι → ℝ)

def approximating_set (β c : ℝ) : ρ.Sub σ := (sup_map_matrix v fun i => mixed_sub ρ (x i) c (β - β₀ i)) ⊔ pow σ (kernel_sub ρ)

def approximation_weight (β : ℝ) : ℝ := (ρ.M.rel (approximating_set ρ v x β₀ β 0) (pow σ (kernel_sub ρ))).toReal

omit [DecidableEq σ] in
theorem step_monotonicity_helper {β β' c c' : ℝ} (hβ : β' ≤ β) (hc : c ≤ c') : approximating_set ρ v x β₀ β c ≤ approximating_set ρ v x β₀ β' c' :=
  sup_le_sup_right (matrix_valuation_mono _ fun _ => ρ.monotone_fiber_count_bounds _ _ hc (sub_le_sub_right hβ _)) _

omit [DecidableEq σ] in
theorem val_inf_step_sub_ineq (β c : ℝ) : approximating_set ρ v x β₀ β c ≤ delta_family ρ σ c :=
  sup_le (matrix_valuation_le_pow _ fun _ => mixed_le_upper_join_kernel_v ρ _ _ _) (submodule_unit_pow_mono le_sup_right)

variable {x}

omit [DecidableEq σ] in
theorem approximating_set_rational_representation (h : compatible_relation r) (hx : ∀ i, is_valid_indexed_element I (x i)) (β : ℝ) : ∃ (u : ι → A.C) (w : Matrix σ ι ℚ),
    (∀ i, is_valid_center A (u i)) ∧ ∀ c, approximating_set ρ v x β₀ β c = weighted_upper_sub ρ u w c := by
  choose u w hu e using fun i => existence_small ρ h (hx i) (β - β₀ i) fun m => v m i
  exact ⟨u, Matrix.of fun m i => w i m, hu, fun c => matrix_valuation_join_congr fun i => e i c⟩

theorem approximation_convergence (h : compatible_relation r) (hx : ∀ i, is_valid_indexed_element I (x i)) :
    structure_with_relation_axioms (pow σ (kernel_sub ρ)) (approximating_set ρ v x β₀) (delta_family ρ σ) (approximation_weight ρ v x β₀) := by
  choose u w hu e using approximating_set_rational_representation ρ v β₀ h hx
  have len : ∀ β, approximation_weight ρ v x β₀ β = A.r.N (fun _ : σ => ⟨A.pr path_x.zero_2, 0⟩) (fun i => ⟨u β i, 0⟩) (w β) :=
    fun β => by rw [approximation_weight, e, weighted_upper_rel_exp, Real.exp_zero, one_mul, ENNReal.toReal_ofReal (NNReal.coe_nonneg _)]
  have rel : ∀ β c, ρ.M.rel (approximating_set ρ v x β₀ β c) (pow σ (kernel_sub ρ)) =
      ENNReal.ofReal (Real.exp c * approximation_weight ρ v x β₀ β) := fun β c => by rw [len, e, weighted_upper_rel_exp]
  refine ⟨fun _ _ => le_sup_right, step_monotonicity_helper ρ v x β₀, fun c c' hc => ?_, val_inf_step_sub_ineq ρ v x β₀, fun β β' hβ => ?_,
    fun _ => ENNReal.toReal_nonneg, rel, fun β c c' hc => ?_⟩
  · exact submodule_unit_pow_mono (sup_le_sup_right (ρ.monotone_map_x (show (⟨_, c⟩ : Tag A.C) ≤ ⟨_, c'⟩ from ⟨rfl, hc⟩)) _)
  · exact ENNReal.toReal_mono (rel β 0 ▸ ENNReal.ofReal_ne_top)
      (ρ.M.rel_mono_left_modular_lattice_metric_2 (step_monotonicity_helper ρ v x β₀ hβ le_rfl) _)
  · have low := rel_measure_explicit_formula ρ (u β) (w β) (hu β) (le_refl c')
    rw [← e, sup_eq_right.2 (val_inf_step_sub_ineq ρ v x β₀ β c'), sub_self, zero_mul, zero_add] at low
    have join := rel_measure_explicit_formula ρ (u β) (w β) (hu β) hc
    have h₁ : 0 ≤ Real.exp c - Real.exp c' := sub_nonneg.2 (Real.exp_le_exp.2 hc)
    rw [← e, ρ.M.rel_add (B := delta_family ρ σ c') (submodule_unit_pow_mono le_sup_right) le_sup_right, ρ.M.rel_sup_right, low,
      ENNReal.ofReal_add (by positivity) (by positivity), ← len] at join
    exact (ENNReal.add_left_inj ENNReal.ofReal_ne_top).1 join

def scaled_approximating_set (ρ : relation_data_indexed_norm_entropy_fiber A.r) (v : Matrix σ ι ℚ) (x : ι → path_x Nat_index_type) (β₀ : ι → ℝ) (a : ℝ) : ρ.Sub σ :=
  sup_map_matrix v (ρ.U ∘ fun i => ⟨A.pc (truncated_shift (x i) a), a * β₀ i⟩) ⊔ pow σ (kernel_sub ρ)

omit [DecidableEq σ] in
theorem scaled_set_dominates_approximating {a : ℝ} (ha : 0 < a) (β : ℝ) : approximating_set ρ v x β₀ β (a * β) ≤ scaled_approximating_set ρ v x β₀ a := by
  refine sup_le (Finset.sup_le fun i _ => ?_) le_sup_right
  have e : a * β - a * (β - β₀ i) = a * β₀ i := by ring
  refine (valuation_mono_sub _ (le_each_member ρ _ _ _ _ ha.le)).trans ((valuation_sup_le_join_pow _ _ _).trans (sup_le_sup_right ?_ _))
  rw [e]
  exact column_valuation_le_matrix_valuation v (ρ.U ∘ fun i => ⟨A.pc (truncated_shift (x i) a), a * β₀ i⟩) i

omit [DecidableEq σ] in
theorem scaled_set_measure_small (h : compatible_relation r) (hx : ∀ i, is_valid_indexed_element I (x i)) {a : ℝ} (ha : 0 < a) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ B : Finset ℝ, ρ.M.rel (scaled_approximating_set ρ v x β₀ a)
      ((B.sup fun β => approximating_set ρ v x β₀ β (a * β)) ⊔ pow σ (kernel_sub ρ)) ≤ ε := by
  classical
  obtain ⟨δ, hδ, hsum⟩ := ENNReal.exists_pos_sum_of_countable' hε.ne' ι
  choose B hB using fun i => (pc_pr_decomposition h A (hx i)).rel_U_covered_by_small_measure (fun _ => by rw [add_zero_identity_mixed_sub_approximation_convergence]) (fun _ => by rw [add_zero_identity_mixed_sub_approximation_convergence])
    ρ true ha (a * β₀ i) (hδ i)
  refine ⟨univ.biUnion fun i => (B i).image (β₀ i + ·), ?_⟩
  rw [scaled_approximating_set]
  refine (rel_join_le_add _ _ _ _).trans ?_
  rw [ρ.M.rel_eq_zero_of_le_modular_lattice_metric le_sup_right, add_zero]
  refine (rel_matrix_sum_bound _ v _ _ fun i => ?_).trans
    ((sum_le_sum fun i _ => hB i).trans ((tsum_fintype δ).ge.trans hsum.le))
  refine (valuation_sup_le_join_pow _ _ _).trans (sup_le_sup_right (submodule_map_le_comap_iff.2 (Finset.sup_le fun b hb => ?_)) _)
  refine submodule_map_le_comap_iff.1 (le_trans ?_ (le_sup (f := fun β => approximating_set ρ v x β₀ β (a * β))
    (mem_biUnion.2 ⟨i, mem_univ i, mem_image_of_mem _ hb⟩)))
  refine le_sup_of_le_left (le_trans (le_of_eq ?_) (column_valuation_le_matrix_valuation v _ i))
  rw [add_sub_cancel_left, mul_add]
  rfl

theorem coloring_product_expansion (h : compatible_relation r) (hx : ∀ i, is_valid_indexed_element I (x i)) {a : ℝ} (ha : 0 < a) :
    (MeasureTheory.Integrable fun β => a * Real.exp (a * β) * approximation_weight ρ v x β₀ β) ∧
    (A.r.N (fun _ : σ => ⟨A.pr path_x.zero_2, 0⟩) (fun i => ⟨A.pc (truncated_shift (x i) a), a * β₀ i⟩) v : ℝ) =
      ∫ β, a * Real.exp (a * β) * approximation_weight ρ v x β₀ β :=
  (approximation_convergence ρ v β₀ h hx).rel_eq_integral_exp_iff ha (scaled_set_dominates_approximating ρ v β₀ ha) (NNReal.coe_nonneg _)
    ((rel_equals_N_submodule_rank_relation_2 ρ _ _ v).trans ENNReal.ofReal_coe_nnreal.symm) fun _ => scaled_set_measure_small ρ v β₀ h hx ha

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.mixed_sub_approximation_convergence
