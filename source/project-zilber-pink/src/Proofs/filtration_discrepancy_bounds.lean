module

public import Proofs.matrix_norm_span_bounds

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
namespace filtration_discrepancy_bounds
open matroid_structure_entropy_decomposition_determinant_4 matroid_structure_entropy_decomposition_determinant_4.Sub

theorem integral_bound_antitone {h g : ℝ → ℝ} (hh : Integrable h) (hg : Antitone g)
    (g_at_base : ∀ a, 0 ≤ g a)
    {c δ : ℝ} (hδ : 0 ≤ δ) (h₁ : ∀ a, a ≤ c → h a ≤ 0) (h₂ : ∀ a, c < a → h a ≤ g (a - δ) - g a) :
    ∫ a, h a ≤ δ * g (c - δ) := by
  have homogeneous_poly_eval_bound_galois_valuation_analytic_structure : ∀ T, c ≤ T → ∫ a in c..T, h a ≤ δ * g (c - δ) := fun T hT => by
    have hgs : IntervalIntegrable (fun a => g (a - δ)) volume c T :=
      (hg.comp_monotone fun _ _ hab => sub_le_sub_right hab δ).intervalIntegrable
    refine (intervalIntegral.integral_mono_on_of_le_Ioo hT hh.intervalIntegrable
      (hgs.sub hg.intervalIntegrable) fun a ha => h₂ a ha.1).trans ?_
    rw [intervalIntegral.integral_sub hgs hg.intervalIntegrable,
      intervalIntegral.integral_comp_sub_right g δ,
      intervalIntegral.integral_interval_sub_interval_comm hg.intervalIntegrable
        hg.intervalIntegrable hg.intervalIntegrable]
    have h1 := intervalIntegral.integral_mono_on (μ := volume) (sub_le_self c hδ)
      hg.intervalIntegrable intervalIntegrable_const fun a (ha : a ∈ Set.Icc (c - δ) c) => hg ha.1
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_sub_cancel] at h1
    linarith [intervalIntegral.integral_nonneg (μ := volume) (sub_le_self T hδ) fun a _ => g_at_base a]
  rw [← integral_add_compl (s := Set.Iic c) measurableSet_Iic hh, Set.compl_Iic]
  linarith [setIntegral_nonpos (μ := volume) measurableSet_Iic h₁, le_of_tendsto
    (intervalIntegral_tendsto_integral_Ioi c hh.integrableOn tendsto_id)
    (Filter.eventually_atTop.2 ⟨c, homogeneous_poly_eval_bound_galois_valuation_analytic_structure⟩)]
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} {ρ κ : Type} [Fintype ρ] [Fintype κ]

def scaled_y0_plus_theta (v : Matrix ρ κ ℤ) (y : κ → M.F) (β : κ → ℝ) (a : ℝ) : M.Sub ρ :=
  matrix_image (matrix_map_int_to_ring K v) fun i => (y i).step (a - β i)

theorem volume_function_step_formula (v : Matrix ρ κ ℤ) (y : κ → M.F) (β : κ → ℝ) (a : ℝ) :
    counting_function_with_offset v y β a = finite_strict_complete_distance.theta_log_map (scaled_y0_plus_theta v y β a) - if a < 0 then (Fintype.card ρ : ℝ) else 0 := by
  unfold counting_function_with_offset scaled_y0_plus_theta
  rw [weighted_sup_submodule_matrix_identity]
theorem counting_function_antitone (v : Matrix ρ κ ℤ) (y : κ → M.F) (β : κ → ℝ) : Antitone (scaled_y0_plus_theta v y β) := by
  exact fun a a' h_idempotent_11 => monotone_matrix_sub _ fun i => (y i).anti (by linarith)
theorem step_bound_by (v : Matrix ρ κ ℤ) (y : κ → M.F) (β : κ → ℝ) (a : ℝ) (i : κ) :
    ((y i).step (a - β i)).vec_single_of_vanishing (fun j => (v j i : K)) ≤ scaled_y0_plus_theta v y β a := by
  exact column_bound_single (M := M.tomatroid_structure_entropy_decomposition_determinant_4) (matrix_map_int_to_ring K v) (fun i => (y i).step (a - β i)) i
theorem ratio_bound_eight [DecidableEq ρ] (hm : M.lift_sum_formula = 1) {v : Matrix ρ κ ℤ} (boolean_component_weight : has_standard_column_property v)
    {y : κ → M.F}
    {β sh : κ → ℝ} (h_approx_cond_3 : ∀ β', integrated_counting_function v y β + ∑ i, sh i * (β' i - β i) ≤ integrated_counting_function v y β') (k : κ) {g : ℝ → ℝ}
    (hg : Antitone g) (g_at_base : ∀ a, 0 ≤ g a) {c δ : ℝ} (hδ : 0 < δ)
    (h₁ : ∀ a, a ≤ c → ((y k).step (a - δ - β k)).vec_single_of_vanishing (fun j => (v j k : K)) ≤ scaled_y0_plus_theta v y β a)
    (h₂ : ∀ a, c < a → finite_strict_complete_distance.theta_log_map (M := M)
      (scaled_y0_plus_theta v y β a ⊔ ((y k).step (a - δ - β k)).vec_single_of_vanishing fun j => (v j k : K)) -
      finite_strict_complete_distance.theta_log_map (scaled_y0_plus_theta v y β a) ≤ g (a - δ) - g a) : sh k ≤ g (c - δ) := by
  classical
  obtain ⟨β', hβ'⟩ : ∃ β' : κ → ℝ, β' = β + Pi.single k δ := ⟨_, rfl⟩
  have hs : ∀ a, finite_strict_complete_distance.theta_log_map (scaled_y0_plus_theta v y β' a) ≤
      finite_strict_complete_distance.theta_log_map (scaled_y0_plus_theta v y β a ⊔ ((y k).step (a - δ - β k)).vec_single_of_vanishing fun j => (v j k : K)) := fun a =>
    finite_strict_complete_distance.val_strictMono_x.monotone <| span_t_le_R_one fun i => by
      by_cases hi : i = k
      · rw [hi, show a - β' k = a - δ - β k by rw [hβ', Pi.add_apply, Pi.single_eq_same]; ring]
        exact le_sup_right
      · rw [show β' i = β i by simp [hβ', hi]]
        exact (step_bound_by v y β a i).trans le_sup_left
  have hi := integral_bound_antitone
    ((integrable_of hm boolean_component_weight y β').sub (integrable_of hm boolean_component_weight y β)) hg g_at_base hδ.le
    (fun a ha => by
      have := hs a
      rw [sup_eq_left.2 (h₁ a ha)] at this
      simp only [Pi.sub_apply, volume_function_step_formula]; linarith)
    (fun a ha => by simp only [Pi.sub_apply, volume_function_step_formula]; linarith [hs a, h₂ a ha])
  rw [integral_sub' (integrable_of hm boolean_component_weight y β') (integrable_of hm boolean_component_weight y β)] at hi
  have := h_approx_cond_3 β'
  rw [show ∑ i, sh i * (β' i - β i) = sh k * δ by simp [hβ', Pi.single_apply, mul_ite]] at this
  unfold integrated_counting_function at this
  exact le_of_mul_le_mul_right (by linarith) hδ
structure filtration_structure_filtration_discrepancy_bounds [DecidableEq ρ] {n : ℕ} (y : ρ → M.F) (b : ρ → ℝ) (v : Matrix ρ (Fin n) ℤ)
    (S : ℕ → M.Sub ρ) : Prop where
  zero : S 0 = matrix_image 1 fun j => (y j).step (b j)
  succ : ∀ i : Fin n, S (i + 1) = S i ⊔ vec_single_of_vanishing (fun j => (v j i : K)) ⊤
  last : S n = ⊤

def scaled_filtration_vectors (n : ℕ) (y : ρ → M.F) (ξ : ℝ≥0) : ρ ⊕ Fin n → M.F := Sum.elim (fun j => ξ • y j) fun _ => 0

def theta_bound_existence (n : ℕ) (b : ρ → ℝ) (ξ ϑ : ℝ) : ρ ⊕ Fin n → ℝ :=
  Sum.elim (fun j => -(ξ * b j)) fun i => -(ϑ * ((i : ℕ) + 1))

omit [Fintype ρ] [Fintype κ] in
theorem from_cols_preserves_condition [DecidableEq ρ] (v : Matrix ρ κ ℤ) :
    has_standard_column_property (Matrix.fromCols (1 : Matrix ρ ρ ℤ) v) := by
  exact fun j => ⟨.inl j, fun j' => by simp [Matrix.one_apply]⟩
omit [Fintype ρ] [Fintype κ] in
theorem fromCols_id_col_eq_id_col [DecidableEq ρ] (v : Matrix ρ κ ℤ) (j : ρ) :
    (fun j' => ((Matrix.fromCols (1 : Matrix ρ ρ ℤ) v j' (.inl j) : ℤ) : K)) =
      fun j' => (1 : Matrix ρ ρ K) j' j := by
  funext j'
  simp [Matrix.one_apply]
namespace filtration_structure_filtration_discrepancy_bounds
variable [DecidableEq ρ] {n : ℕ} {y : ρ → M.F} {b : ρ → ℝ} {v : Matrix ρ (Fin n) ℤ}
  {S : ℕ → M.Sub ρ}
  (h : filtration_structure_filtration_discrepancy_bounds y b v S) {ξ : ℝ≥0} (hξ : ξ ≠ 0) {ϑ : ℝ} (h_threshold_pos : 0 < ϑ)
include h

theorem partial_sums_monotone_step (i : Fin n) : S i ≤ S (i + 1) := by
  rw [h.succ i]; exact le_sup_left
theorem mono {i k : ℕ} (hik : i ≤ k) (hk : k ≤ n) : S i ≤ S k := by
  induction k, hik using Nat.le_induction with
  | base => exact le_rfl
  | succ m _ ih => exact (ih (by omega)).trans (h.partial_sums_monotone_step ⟨m, by omega⟩)
theorem span_le_submodule (i : Fin n) : vec_single_of_vanishing (fun j => (v j i : K)) ⊤ ≤ S (i + 1) := by
  rw [h.succ i]; exact le_sup_right
theorem sum_steps_eq_card (hm : M.lift_sum_formula = 1) :
    ∑ k, Sum.elim (fun j => finite_strict_complete_distance.theta_log_map ((y j).step (b j)))
      (fun i : Fin n => finite_strict_complete_distance.theta_log_map (S (i + 1)) - finite_strict_complete_distance.theta_log_map (S i)) k = Fintype.card ρ := by
  have e := Finset.sum_range_sub (fun i => finite_strict_complete_distance.theta_log_map (S i)) n
  rw [h.last, finite_strict_complete_distance.rank_top_formula, hm, mul_one, h.zero, rank_span_identity_eq_sum, ← Fin.sum_univ_eq_sum_range] at e
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  linarith
include hξ h_threshold_pos

theorem partial_sum_lower_bound_via_matrix_construction {k : ℕ} (hk : k ≤ n) {a : ℝ} (ha : a ≤ -(ϑ * k)) :
    S k ≤ scaled_y0_plus_theta (Matrix.fromCols 1 v) (scaled_filtration_vectors n y ξ) (theta_bound_existence n b ξ ϑ) a := by
  induction k with
  | zero =>
    refine h.zero.le.trans (span_t_le_R_one fun j => ?_)
    have hj := step_bound_by (Matrix.fromCols 1 v) (scaled_filtration_vectors n y ξ) (theta_bound_existence n b ξ ϑ) a (.inl j)
    rw [fromCols_id_col_eq_id_col] at hj
    simp only [scaled_filtration_vectors, theta_bound_existence, Sum.elim_inl, step_function_structure_entropy_decomposition_determinant.smul_step_eq_apply hξ] at hj
    refine (image_monotone_subset _ ((y j).anti ?_)).trans hj
    rw [div_le_iff₀ (mod_cast pos_iff_ne_zero.2 hξ)]
    linarith [show a ≤ 0 by simpa using ha]
  | succ m ih =>
    have hm' : m < n := by omega
    refine (h.succ ⟨m, hm'⟩).le.trans
      (sup_le (ih (by omega) (ha.trans (by push_cast; linarith))) ?_)
    have hc := step_bound_by (Matrix.fromCols 1 v) (scaled_filtration_vectors n y ξ) (theta_bound_existence n b ξ ϑ) a (.inr ⟨m, hm'⟩)
    have hz : a - theta_bound_existence n b ξ ϑ (.inr ⟨m, hm'⟩) ≤ 0 := by
      simp only [theta_bound_existence, Sum.elim_inr, Fin.val_mk]; push_cast at ha; linarith
    rwa [show scaled_filtration_vectors n y ξ (.inr ⟨m, hm'⟩) = 0 from rfl, step_function_structure_entropy_decomposition_determinant.zero_step_in_distinguished_subset, if_pos hz] at hc
variable (hm : M.lift_sum_formula = 1) {sh : ρ ⊕ Fin n → ℝ}
  (h_approx_cond_3 : ∀ β', integrated_counting_function (Matrix.fromCols 1 v) (scaled_filtration_vectors n y ξ) (theta_bound_existence n b ξ ϑ) +
      ∑ i, sh i * (β' i - theta_bound_existence n b ξ ϑ i) ≤
    integrated_counting_function (Matrix.fromCols 1 v) (scaled_filtration_vectors n y ξ) β')
include hm h_approx_cond_3

theorem sh_inr_le_step_diff (i : Fin n) : sh (.inr i) ≤ finite_strict_complete_distance.theta_log_map (S (i + 1)) - finite_strict_complete_distance.theta_log_map (S i) := by
  have hD0 : 0 ≤ finite_strict_complete_distance.theta_log_map (S (i + 1)) - finite_strict_complete_distance.theta_log_map (S i) :=
    sub_nonneg.2 (finite_strict_complete_distance.val_strictMono_x.monotone (h.partial_sums_monotone_step i))
  refine (ratio_bound_eight
    (g := fun a => if a ≤ -(ϑ * ((i : ℕ) + 1)) then finite_strict_complete_distance.theta_log_map (S (i + 1)) - finite_strict_complete_distance.theta_log_map (S i) else 0)
    (c := -(ϑ * ((i : ℕ) + 1))) hm (from_cols_preserves_condition v) h_approx_cond_3 (.inr i)
    (fun a a' _ => by beta_reduce; split_ifs <;> linarith)
    (fun a => by beta_reduce; split_ifs <;> linarith)
    h_threshold_pos (fun a ha => (image_monotone_subset _ le_top).trans ((h.span_le_submodule i).trans
      (h.partial_sum_lower_bound_via_matrix_construction hξ h_threshold_pos (k := (i : ℕ) + 1) i.isLt (by push_cast; linarith)))) fun a ha => ?_).trans
    (by rw [if_pos (by linarith)])
  beta_reduce
  by_cases ha' : a ≤ -(ϑ * (i : ℕ))
  · rw [if_pos (by linarith), if_neg (not_le.2 ha)]
    exact (sub_le_sub_right
      (finite_strict_complete_distance.val_strictMono_x.monotone (sup_le_sup_left (image_monotone_subset _ le_top) _)) _).trans
      ((rank_increment_antitone (h.partial_sum_lower_bound_via_matrix_construction hξ h_threshold_pos i.isLt.le ha') (vec_single_of_vanishing (fun j => (v j i : K)) ⊤)).trans_eq
        (by rw [← h.succ i, sub_zero]))
  · push_neg at ha'
    have hz : ¬ (a - ϑ - theta_bound_existence n b ξ ϑ (.inr i) ≤ 0) := by
      simp only [theta_bound_existence, Sum.elim_inr]; push_neg; linarith
    rw [if_neg (not_le.2 (by linarith)), if_neg (not_le.2 ha),
      show scaled_filtration_vectors n y ξ (.inr i) = 0 from rfl, step_function_structure_entropy_decomposition_determinant.zero_step_in_distinguished_subset, if_neg hz,
      sup_eq_left.2 ((image_monotone_subset _ bot_le).trans
        (step_bound_by (Matrix.fromCols 1 v) (scaled_filtration_vectors n y ξ) (theta_bound_existence n b ξ ϑ) a (.inr i)))]
    simp
theorem sh_inl_le_step (j : ρ) : sh (.inl j) ≤ finite_strict_complete_distance.theta_log_map ((y j).step (b j - (ϑ * n + 1) / ξ)) := by
  refine (ratio_bound_eight (g := fun a => finite_strict_complete_distance.theta_log_map ((y j).step ((a - theta_bound_existence n b ξ ϑ (.inl j)) / ξ)))
    (c := -(ϑ * n)) (δ := 1) hm (from_cols_preserves_condition v) h_approx_cond_3 (.inl j)
    (fun a a' h_idempotent_11 => finite_strict_complete_distance.val_strictMono_x.monotone ((y j).anti (by gcongr)))
    (fun a => finite_strict_complete_distance.rank_nonneg_matrix_rank_submodule _) one_pos
    (fun a ha => le_top.trans (h.last.symm.le.trans (h.partial_sum_lower_bound_via_matrix_construction hξ h_threshold_pos le_rfl ha)))
    fun a _ => ?_).trans
    (le_of_eq ?_)
  · have hb := step_bound_by (Matrix.fromCols 1 v) (scaled_filtration_vectors n y ξ) (theta_bound_existence n b ξ ϑ) a (.inl j)
    simp only [scaled_filtration_vectors, Sum.elim_inl, step_function_structure_entropy_decomposition_determinant.smul_step_eq_apply hξ] at hb ⊢
    exact rank_increment_bound_by_span _ ((y j).anti (by gcongr; linarith)) hb
  · congr 2
    simp only [theta_bound_existence, Sum.elim_inl]
    field_simp
    ring
end filtration_structure_filtration_discrepancy_bounds

theorem step_tendsto_atTop (y : M.F) (b : ℝ) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun t : ℝ => finite_strict_complete_distance.theta_log_map (y.step (b - c / Real.exp t))) atTop
      (𝓝 (finite_strict_complete_distance.theta_log_map (y.step b))) := by
  have hanti : Antitone fun t : ℝ => y.step (b - c / Real.exp t) := fun s t hst =>
    y.anti (by gcongr)
  have e : ⨅ t : ℝ, y.step (b - c / Real.exp t) = y.step b := by
    refine le_antisymm ?_ (le_iInf fun t => y.anti (by linarith [div_pos hc (Real.exp_pos t)]))
    rw [y.left b]
    refine le_iInf₂ fun b' hb' => iInf_le_of_le (Real.log (c / (b - b'))) (y.anti ?_)
    rw [Real.exp_log (div_pos hc (sub_pos.2 hb')), div_div_cancel₀ hc.ne']
    linarith
  have := valued_complete_lattice.antitone_val_tendsto_iInf hanti
  rwa [e] at this
end filtration_discrepancy_bounds
end entropy_decomposition_determinant
