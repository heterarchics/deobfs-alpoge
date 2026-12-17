module

public import Proofs.subobject_lattice_measure

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.gaussian_measure_step_approximation

def masked_perturbed_ratio_flat_main_constructions (c b x : ℝ) : ℝ≥0∞ := if b ≤ x then ENNReal.ofReal (Real.exp c) else 0

def iterative_join (φ : ℝ → ℝ) (B : Finset ℝ) (x : ℝ) : ℝ≥0∞ := B.sup fun b => masked_perturbed_ratio_flat_main_constructions (φ b) b x

section iterative_join
variable {φ : ℝ → ℝ}

theorem step_function_exp_measurable (c b : ℝ) : Measurable (masked_perturbed_ratio_flat_main_constructions c b) :=
  Measurable.ite measurableSet_Ici measurable_const measurable_const

theorem lintegral_step_function_exp (μ : Measure ℝ) (c b : ℝ) :
    ∫⁻ x, masked_perturbed_ratio_flat_main_constructions c b x ∂μ = ENNReal.ofReal (Real.exp c) * μ (Ici b) := by
  rw [← lintegral_indicator_const measurableSet_Ici]
  rfl

theorem sup_step_function_insert (b : ℝ) (B : Finset ℝ) (x : ℝ) : iterative_join φ (insert b B) x = masked_perturbed_ratio_flat_main_constructions (φ b) b x ⊔ iterative_join φ B x :=
  Finset.sup_insert

theorem sup_step_function_measurable (B : Finset ℝ) : Measurable (iterative_join φ B) := by
  induction B using Finset.induction_on with
  | empty => exact measurable_const
  | insert b B _ ih => exact funext (sup_step_function_insert b B) ▸ (step_function_exp_measurable _ _).sup ih

theorem step_function_exp_bound (hφ : Monotone φ) (B : Finset ℝ) (x : ℝ) : iterative_join φ B x ≤ ENNReal.ofReal (Real.exp (φ x)) :=
  Finset.sup_le fun b _ => by
    unfold masked_perturbed_ratio_flat_main_constructions
    split_ifs with hb
    · exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (hφ hb))
    · exact zero_le

theorem step_function_meet_last_element (hφ : Monotone φ) {B : Finset ℝ} {b b' : ℝ} (hb' : b' ∈ B) (last : ∀ c ∈ B, c ≤ b')
    (hb : b' ≤ b) (x : ℝ) : masked_perturbed_ratio_flat_main_constructions (φ b) b x ⊓ iterative_join φ B x = masked_perturbed_ratio_flat_main_constructions (φ b') b x := by
  by_cases hx : b ≤ x
  · have top : iterative_join φ B x = ENNReal.ofReal (Real.exp (φ b')) := by
      refine le_antisymm (Finset.sup_le fun c hc => ?_) (Finset.le_sup_of_le hb' (ite_eq_left (hb.trans hx)).ge)
      rw [masked_perturbed_ratio_flat_main_constructions, ite_eq_left (((last c hc).trans hb).trans hx)]
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (hφ (last c hc)))
    rw [top, masked_perturbed_ratio_flat_main_constructions, masked_perturbed_ratio_flat_main_constructions, ite_eq_left hx, ite_eq_left hx,
      inf_eq_right.2 (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (hφ hb)))]
  · simp [masked_perturbed_ratio_flat_main_constructions, hx]

theorem exp_integral_as_sup_of_step_functions (hφ : Continuous φ) (μ : Measure ℝ) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (φ x)) ∂μ ≤ ⨆ t : Finset ℚ, ∫⁻ x, iterative_join φ (t.image (↑)) x ∂μ := by
  have mono : Monotone fun t : Finset ℚ => iterative_join φ (t.image (↑)) :=
    fun _ _ hst _ => Finset.sup_mono (Finset.image_subset_image hst)
  rw [← lintegral_iSup_directed_of_measurable (fun _ => sup_step_function_measurable _) mono.directed_le]
  refine lintegral_mono fun x => ?_
  obtain ⟨u, -, lt, lim⟩ := Real.exists_seq_rat_strictMono_tendsto x
  have cont : Continuous fun y => ENNReal.ofReal (Real.exp (φ y)) := ENNReal.continuous_ofReal.comp (by fun_prop)
  refine le_of_tendsto' ((cont.tendsto x).comp lim) fun n => le_iSup_of_le {u n} ?_
  simp [iterative_join, masked_perturbed_ratio_flat_main_constructions, (lt n).le]

end iterative_join

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {r : tagged_rmk E E}

def step_sub_sup (ρ : relation_data_indexed_norm_entropy_fiber r) (e : E) (φ : ℝ → ℝ) (B : Finset ℝ) : ρ.Sub Unit :=
  (B.sup fun b => ρ.index_var e b ⟨0, φ b⟩) ⊔ ρ.K ⟨0, 0⟩

theorem step_sub_insert (ρ : relation_data_indexed_norm_entropy_fiber r) (e : E) (φ : ℝ → ℝ) (b : ℝ) (B : Finset ℝ) :
    step_sub_sup ρ e φ (insert b B) = ρ.index_var e b ⟨0, φ b⟩ ⊔ step_sub_sup ρ e φ B := by
  rw [step_sub_sup, Finset.sup_insert, sup_assoc, step_sub_sup]

theorem step_sub_ge_K (ρ : relation_data_indexed_norm_entropy_fiber r) (e : E) (φ : ℝ → ℝ) (B : Finset ℝ) : ρ.K ⟨0, 0⟩ ≤ step_sub_sup ρ e φ B := le_sup_right

theorem step_sub_ge_generator (ρ : relation_data_indexed_norm_entropy_fiber r) (e : E) (φ : ℝ → ℝ) {b : ℝ} {B : Finset ℝ} (hb : b ∈ B) :
    ρ.index_var e b ⟨0, φ b⟩ ≤ step_sub_sup ρ e φ B :=
  le_sup_of_le_left (Finset.le_sup (f := fun b => ρ.index_var e b ⟨0, φ b⟩) hb)

variable (h : gaussian_space_structure r) {ρ : relation_data_indexed_norm_entropy_fiber r} (W : parameter_conditions ρ) {φ : ℝ → ℝ}
include h

theorem rel_single_generator_eq_integral (e : E) (b c : ℝ) :
    ρ.M.rel (ρ.index_var e b ⟨0, c⟩) (ρ.K ⟨0, 0⟩) = ∫⁻ x, masked_perturbed_ratio_flat_main_constructions c b x ∂(step_three h W e).C_measure_equals := by
  rw [lintegral_step_function_exp, h.rho_rel_exp_scaling, ← rel_measure_of_real_eq h, ← real_Ici_equals h W, ofReal_measureReal]

theorem step_sub_meet_generator_last (hφ : Monotone φ) (e : E) {B : Finset ℝ} {b b' : ℝ} (hb' : b' ∈ B) (last : ∀ c ∈ B, c ≤ b')
    (hb : b' ≤ b) : ρ.index_var e b ⟨0, φ b⟩ ⊓ step_sub_sup ρ e φ B = ρ.index_var e b ⟨0, φ b'⟩ := by
  refine le_antisymm (le_trans (inf_le_inf_left _ ?_) (h.rho_inf_U_K_le_rho ρ e b _ ⟨0, φ b'⟩))
    (le_inf (gaussian_integral_antitone_in_interval ρ e (hφ hb) le_rfl) ((gaussian_integral_antitone_in_interval ρ e le_rfl hb).trans (step_sub_ge_generator ρ e φ hb')))
  refine sup_le (Finset.sup_le fun c hc => (gaussian_integral_antitone_in_interval ρ e (hφ (last c hc)) le_rfl).trans ?_) le_sup_right
  exact fiber_count_zero_upper_bound ρ e c _

theorem rel_step_sub_eq_integral (hφ : Monotone φ) (e : E) (B : Finset ℝ) :
    ρ.M.rel (step_sub_sup ρ e φ B) (ρ.K ⟨0, 0⟩) = ∫⁻ x, iterative_join φ B x ∂(step_three h W e).C_measure_equals := by
  induction B using Finset.induction_on_max with
  | empty => simp [step_sub_sup, iterative_join, ρ.M.rel_self_zero_submodule_relation_properties]
  | insert b B hB ih =>
    rcases B.eq_empty_or_nonempty with rfl | ne
    · simp [step_sub_sup, iterative_join, ρ.M.rel_sup_right, rel_single_generator_eq_integral h W]
    have hb' := B.max'_mem ne
    have def_nu_bounds := rel_modular_law_pair (lower_bound_gaussian_measure_step_approximation ρ e b ⟨0, φ b⟩) (step_sub_ge_K ρ e φ B)
    rw [← step_sub_insert, step_sub_meet_generator_last h hφ e hb' B.le_max' (hB _ hb').le, ih, rel_single_generator_eq_integral h W e b (φ b),
      ← lintegral_add_left (step_function_exp_measurable _ _)] at def_nu_bounds
    refine (ENNReal.add_left_inj (rel_finite h ρ e b (φ (B.max' ne)))).1 (def_nu_bounds.trans ?_)
    rw [rel_single_generator_eq_integral h W, ← lintegral_add_left (sup_step_function_measurable _)]
    refine lintegral_congr fun x => ?_
    rw [sup_step_function_insert, ← step_function_meet_last_element hφ hb' B.le_max' (hB _ hb').le, max_add_min]

theorem rel_limit_eq_exp_integral (hφ : Monotone φ) (hφ' : Continuous φ) (e : E) {T : ρ.Sub Unit} (hK : ρ.K ⟨0, 0⟩ ≤ T)
    (below : ∀ b, ρ.index_var e b ⟨0, φ b⟩ ≤ T) (span : ∀ ε > (0 : ℝ≥0∞), ∃ B, ρ.M.rel T (step_sub_sup ρ e φ B) ≤ ε) :
    ρ.M.rel T (ρ.K ⟨0, 0⟩) = ∫⁻ x, ENNReal.ofReal (Real.exp (φ x)) ∂(step_three h W e).C_measure_equals := by
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) ?_
  · obtain ⟨B, hB⟩ := span ε (by exact_mod_cast hε)
    refine (ρ.M.rel_triangle_inequality_modular_lattice_metric_3 T (step_sub_sup ρ e φ B) _).trans ?_
    rw [add_comm, rel_step_sub_eq_integral h W hφ]
    exact add_le_add (lintegral_mono (step_function_exp_bound hφ B)) hB
  · refine (exp_integral_as_sup_of_step_functions hφ' _).trans (iSup_le fun t => ?_)
    rw [← rel_step_sub_eq_integral h W hφ]
    exact ρ.M.rel_mono_left_modular_lattice_metric_2 (sup_le (Finset.sup_le fun b _ => below b) hK) _

theorem gaussian_integral_exp_gaussian_measure_step_approximation_2 (e : E) :
    ∫⁻ x, ENNReal.ofReal (Real.exp x) ∂(step_three h W e).C_measure_equals = ENNReal.ofReal (Real.exp (‖e‖ ^ 2 / 2)) := by
  have := rel_limit_eq_exp_integral h W (φ := fun b => 0 + b) (fun _ _ hb => by simpa using hb) (by fun_prop) e
    le_sup_right (fun b => fiber_count_shifted_upper_bound ρ e b 0) fun ε hε => by
      obtain ⟨B, hB⟩ := h.rho_finite_cover_bound ρ e 0 hε
      refine ⟨B, le_trans ?_ hB⟩
      simpa only [step_sub_sup, sup_assoc, sup_idem] using
        ρ.M.rel_join_le (ρ.U ⟨e, 0⟩) (step_sub_sup ρ e (fun b => 0 + b) B) (ρ.K ⟨0, 0⟩)
  simpa only [rel_measure_exp_formula_gaussian_measure_step_approximation h, zero_add] using this.symm

theorem approximation_by_generators (e : E) (c : ℝ) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ b, ρ.M.rel (ρ.U ⟨0, c⟩ ⊔ ρ.K ⟨0, 0⟩) (ρ.index_var e b ⟨0, c⟩) ≤ ε := by
  have lim : Tendsto (fun b => ENNReal.ofReal (Real.exp c * (Real.exp (‖e‖ ^ 2 / 2) * Real.exp b))) atBot (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal
      ((Real.tendsto_exp_atBot.const_mul (Real.exp (‖e‖ ^ 2 / 2))).const_mul (Real.exp c))
  obtain ⟨b, hb⟩ := (lim.eventually (ge_mem_nhds hε)).exists
  refine ⟨b, le_trans ?_ hb⟩
  have add := ρ.M.rel_add (lower_bound_gaussian_measure_step_approximation ρ e b ⟨0, c⟩) (fiber_count_zero_upper_bound ρ e b c)
  rw [rel_measure_exp_formula_gaussian_measure_step_approximation h, h.rho_rel_exp_scaling, ← rel_measure_of_real_eq h, ← ENNReal.ofReal_mul (Real.exp_pos c).le] at add
  rw [ENNReal.eq_sub_of_add_eq ENNReal.ofReal_ne_top add.symm,
    ← ENNReal.ofReal_sub _ (mul_nonneg (Real.exp_pos c).le (gaussian_rel_value_nonneg ρ e b))]
  refine ENNReal.ofReal_le_ofReal ?_
  have := mul_le_mul_of_nonneg_left (one_minus_le_exp_mul_exp h ρ e b) (Real.exp_pos c).le
  simpa [mul_sub] using this

theorem rel_max_exp_integral (ξ : E) (β β' : ℝ) : ρ.M.rel (ρ.U ⟨ξ, β⟩ ⊔ ρ.U ⟨0, β'⟩) (ρ.K ⟨0, 0⟩) =
    ∫⁻ x, ENNReal.ofReal (Real.exp (max (x + β) β')) ∂(step_three h W ξ).C_measure_equals := by
  rw [← ρ.M.rel_sup_right]
  refine rel_limit_eq_exp_integral h W (φ := fun x => max (x + β) β')
    (fun _ _ hb => max_le_max_right _ (by simpa using hb)) (by fun_prop) ξ le_sup_right (fun b => ?_) fun ε hε => ?_
  · rcases le_total (b + β) β' with hb | hb
    · rw [max_eq_right hb]
      exact (fiber_count_zero_upper_bound ρ ξ b β').trans (sup_le_sup_right le_sup_right _)
    · rw [max_eq_left hb, add_comm]
      exact (fiber_count_shifted_upper_bound ρ ξ b β).trans (sup_le_sup_right le_sup_left _)
  obtain ⟨B, hB⟩ := h.rho_finite_cover_bound ρ ξ β (ENNReal.half_pos hε.ne')
  obtain ⟨b, hb⟩ := approximation_by_generators h (ρ := ρ) ξ β' (ENNReal.half_pos hε.ne')
  refine ⟨insert b B, ?_⟩
  set φ : ℝ → ℝ := fun x => max (x + β) β'
  have h₁ : ρ.M.rel (ρ.U ⟨ξ, β⟩) (step_sub_sup ρ ξ φ (insert b B)) ≤ ε / 2 := by
    refine (ρ.M.rel_antimono_right _ (sup_le (Finset.sup_le fun c hc => ?_) (step_sub_ge_K ρ ξ φ _))).trans hB
    exact (gaussian_integral_antitone_in_interval ρ ξ ((add_comm β c).trans_le (le_max_left _ _)) le_rfl).trans
      (step_sub_ge_generator ρ ξ φ (Finset.mem_insert_of_mem hc))
  have h₂ : ρ.M.rel (ρ.U ⟨0, β'⟩ ⊔ ρ.K ⟨0, 0⟩) (step_sub_sup ρ ξ φ (insert b B)) ≤ ε / 2 :=
    (ρ.M.rel_antimono_right _ ((gaussian_integral_antitone_in_interval ρ ξ (le_max_right _ _) le_rfl).trans
      (step_sub_ge_generator ρ ξ φ (Finset.mem_insert_self b B)))).trans hb
  rw [sup_assoc, ← ENNReal.add_halves ε]
  exact (rel_join_le_add _ _ _).trans (add_le_add h₁ h₂)

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.gaussian_measure_step_approximation
