module

public import Proofs.joint_step_measure

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal
noncomputable section
namespace entropy_decomposition_determinant.step_function_convergence
open valued_lattice step_function_structure_entropy_decomposition_determinant
variable {L : Type*} [valued_complete_lattice L]

theorem step_function_map_characterization {x y : step_function_structure_entropy_decomposition_determinant L} {φ : ℝ → ℝ} (hφ : Measurable φ)
    (h : ∀ b, ((∀ s, b ≤ φ s) ∧ y.step b = ⊤) ∨ ((∀ s, φ s < b) ∧ y.step b = ⊥) ∨
      ∃ c, (∀ s, b ≤ φ s ↔ c ≤ s) ∧ y.step b = x.step c) :
    joint_step_measure x y = x.pushforward_measure.map fun s => (s, φ s) := by
  refine step_function_structure_entropy_decomposition_determinant.joint_measure_uniqueness x y fun a b => ?_
  rw [measureReal_def, Measure.map_apply (by fun_prop)
    (measurableSet_Ici.prod measurableSet_Ici), mk_preimage_prod, preimage_id']
  rcases h b with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨c, h1, h2⟩
  · simp [(eq_univ_of_forall h1 : φ ⁻¹' Ici b = univ), h2, ← step_function_structure_entropy_decomposition_determinant.real_icI_eq_val_step, measureReal_def]
  · simp [(eq_empty_of_forall_notMem fun s => (h1 s).not_ge : φ ⁻¹' Ici b = ∅), h2, valued_complete_lattice.val_bot]
  · rw [show φ ⁻¹' Ici b = Ici c from ext h1, Ici_inter_Ici, h2, ← x.anti.map_sup, ← step_function_structure_entropy_decomposition_determinant.real_icI_eq_val_step,
      measureReal_def]

def extract_lattice_config (A δ s : ℝ) : ℝ := max (-A) (min A (δ * ⌊s / δ⌋))

theorem measurable_step_function_convergence (A δ : ℝ) : Measurable (extract_lattice_config A δ) := by
  unfold extract_lattice_config
  fun_prop

theorem step_function_pairing_identity (x : step_function_structure_entropy_decomposition_determinant L) (A : ℝ≥0) {δ : ℝ} (hδ : 0 < δ) :
    joint_step_measure x ((x.quantize_step δ 0 hδ).is_rat_trunc A) = x.pushforward_measure.map fun s => (s, extract_lattice_config A δ s) := by
  refine step_function_map_characterization (measurable_step_function_convergence _ _) fun b => ?_
  have key (s : ℝ) : b ≤ δ * ⌊s / δ⌋ ↔ δ * ⌈b / δ⌉ ≤ s := by
    rw [← div_le_iff₀' hδ, ← Int.ceil_le, Int.le_floor, le_div_iff₀' hδ]
  simp only [step_function_structure_entropy_decomposition_determinant.restrict_step_eq_ite, step_function_structure_entropy_decomposition_determinant.ceil_shift_step_eq, zero_add, sub_zero]
  split_ifs with h1 h2
  · exact Or.inl ⟨fun s => h1.trans (le_max_left _ _), rfl⟩
  · exact Or.inr (Or.inr ⟨_, fun s => by simp [extract_lattice_config, h1, h2, key], rfl⟩)
  · exact Or.inr (Or.inl ⟨fun s => by simp [extract_lattice_config, not_le.1 h1, not_le.1 h2], rfl⟩)

theorem soft_threshold_error_bound {A δ : ℝ} (hA : 0 ≤ A) (hδ : 0 < δ) (s : ℝ) :
    |s - extract_lattice_config A δ s| ≤ δ + max (|s| - A) 0 := by
  have h1 : δ * ⌊s / δ⌋ ≤ s := (le_div_iff₀' hδ).1 (Int.floor_le _)
  have h2 := (div_lt_iff₀' hδ).1 (Int.lt_floor_add_one (s / δ))
  rw [abs_le, extract_lattice_config]
  simp only [max_def, min_def]
  split_ifs <;> constructor <;> linarith [le_abs_self s, neg_abs_le s]

theorem soft_threshold_L2_convergence {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : MemLp (fun s : ℝ => s) 2 μ) :
    Tendsto (fun n : ℕ => ∫ s, (s - extract_lattice_config n (1 / (n + 1)) s) ^ 2 ∂μ) atTop (𝓝 0) := by
  have hb (n : ℕ) (s : ℝ) : |s - extract_lattice_config n (1 / (n + 1)) s| ≤ 1 / (n + 1) + max (|s| - n) 0 :=
    soft_threshold_error_bound n.cast_nonneg (by positivity) s
  simpa using tendsto_integral_of_dominated_convergence (μ := μ) (f := fun _ => 0)
    (F := fun (n : ℕ) s => (s - extract_lattice_config n (1 / (n + 1)) s) ^ 2) (fun s => 2 + 2 * s ^ 2)
    (fun n => ((measurable_id.sub (measurable_step_function_convergence _ _)).pow_const 2).aestronglyMeasurable)
    ((integrable_const 2).add (hμ.integrable_sq.const_mul 2))
    (fun n => .of_forall fun s => by
      have h : |s - extract_lattice_config n (1 / (n + 1)) s| ≤ 1 + |s| := (hb n s).trans (add_le_add
        (div_le_one_of_le₀ (by simp) (by positivity)) (max_le (by simp) (abs_nonneg s)))
      simp only [norm_pow, Real.norm_eq_abs]
      nlinarith [abs_nonneg (s - extract_lattice_config n (1 / (n + 1)) s), sq_abs s, sq_nonneg (|s| - 1)])
    (.of_forall fun s => by
      have h := squeeze_zero (fun _ => abs_nonneg _) (hb · s) (by
        simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).add
          (tendsto_nhds_of_eventually_eq
            (((tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop |s|).mono
              fun n hn => max_eq_right (sub_nonpos.2 hn))))
      simpa using h.pow 2)

theorem step_function_sq_norm_integral (x : step_function_structure_entropy_decomposition_determinant L) (A : ℝ≥0) {δ : ℝ} (hδ : 0 < δ) :
    symmetric_distance_orthogonal_pair_lattice_steps x ((x.quantize_step δ 0 hδ).is_rat_trunc A) ^ 2 = ∫ s, (s - extract_lattice_config A δ s) ^ 2 ∂x.pushforward_measure := by
  rw [sq_eq_integral_diff_sq, step_function_pairing_identity x A hδ]
  exact integral_map (measurable_id.prodMk (measurable_step_function_convergence _ _)).aemeasurable (by fun_prop)

theorem step_function_finite_range (x : step_function_structure_entropy_decomposition_determinant L) {δ : ℝ} (hδ : 0 < δ) (A : ℝ≥0) :
    (range ((x.quantize_step δ 0 hδ).is_rat_trunc A).step).Finite := by
  refine (({⊤, ⊥} : Set L).toFinite.union
    ((Set.finite_Icc ⌈-(A : ℝ) / δ⌉ ⌈(A : ℝ) / δ⌉).image fun k : ℤ => x.step (δ * k))).subset ?_
  rintro _ ⟨b, rfl⟩
  simp only [step_function_structure_entropy_decomposition_determinant.restrict_step_eq_ite, step_function_structure_entropy_decomposition_determinant.ceil_shift_step_eq, zero_add, sub_zero]
  split_ifs with h1 h2 <;> simp
  exact Or.inr ⟨_, ⟨Int.ceil_mono (by gcongr; linarith), Int.ceil_mono (by gcongr)⟩, rfl⟩

theorem dense_step_approximation_step_function_convergence (x : step_function_structure_entropy_decomposition_determinant L) {ε : ℝ} (hε : 0 < ε) : ∃ y : step_function_structure_entropy_decomposition_determinant L, (range y.step).Finite ∧
    (∀ a, y.step a = ⊤ ∨ y.step a = ⊥ ∨ ∃ b, y.step a = x.step b) ∧ symmetric_distance_orthogonal_pair_lattice_steps x y < ε := by
  obtain ⟨n, hn⟩ := ((soft_threshold_L2_convergence (step_function_structure_entropy_decomposition_determinant.identity_memLp_two x)).eventually
    (gt_mem_nhds (by positivity : 0 < ε ^ 2))).exists
  have hδ : (0 : ℝ) < 1 / (n + 1) := by positivity
  refine ⟨(x.quantize_step _ 0 hδ).is_rat_trunc n, step_function_finite_range x hδ _, fun a => ?_, ?_⟩
  · simp only [step_function_structure_entropy_decomposition_determinant.restrict_step_eq_ite]
    split_ifs <;> simp
  · exact lt_of_pow_lt_pow_left₀ 2 hε.le (by rwa [step_function_sq_norm_integral, NNReal.coe_natCast])

end entropy_decomposition_determinant.step_function_convergence
