module

public import Proofs.orthogonal_family_decomposition
public import Proofs.bounded_vector_construction
public import Proofs.row_update_decay
import Proofs.independence_perturbation
import Proofs.asymptotic_modular_distribution

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace entropy_decomposition_determinant.module_map_teichmuller.adjugate_partial_update
open measure_minkowski_constructions measure_minkowski_constructions.ultrafilter_growth_data

section Frames
variable {n : ℕ}

theorem zero_eq_id (Z : dimension_parameters n → indexed_integer_family_abbrev) : derivation_wronskian_property_transfer (0 : valuation_ring_structure integer_sequences) Z = Z := by
  funext ⟨β, b⟩
  cases b <;> simp [derivation_wronskian_property_transfer]

def transcendence_basis_preservation (s : Finset (partition_block n)) (y : valuation_ring_structure integer_sequences) (Z : dimension_parameters n → indexed_integer_family_abbrev) : dimension_parameters n → indexed_integer_family_abbrev
  | (β, false) => if β ∈ s then Z (β, false) + y β.fst_2 • Z (β, true) else Z (β, false)
  | (β, true) => Z (β, true)

theorem partial_update_empty_eq_id (y : valuation_ring_structure integer_sequences) (Z : dimension_parameters n → indexed_integer_family_abbrev) : transcendence_basis_preservation ∅ y Z = Z := by
  funext ⟨β, b⟩
  cases b <;> simp [transcendence_basis_preservation]

theorem partial_update_univ_eq (y : valuation_ring_structure integer_sequences) (Z : dimension_parameters n → indexed_integer_family_abbrev) : transcendence_basis_preservation Finset.univ y Z = derivation_wronskian_property_transfer y Z := by
  funext ⟨β, b⟩
  cases b <;> simp [transcendence_basis_preservation, derivation_wronskian_property_transfer]

theorem insert_step_decomposition {s : Finset (partition_block n)} {β : partition_block n} (hβ : β ∉ s) (y : valuation_ring_structure integer_sequences) (Z : dimension_parameters n → indexed_integer_family_abbrev) :
    transcendence_basis_preservation (insert β s) y Z = row_update_decay.upper_unipotent_3x3 (β, false) (β, true) (y β.fst_2) (transcendence_basis_preservation s y Z) := by
  funext ⟨γ, b⟩
  cases b
  · by_cases hγ : γ = β
    · simp [transcendence_basis_preservation, row_update_decay.upper_unipotent_3x3, hγ, hβ]
    · simp [transcendence_basis_preservation, row_update_decay.upper_unipotent_3x3, hγ]
  · simp [transcendence_basis_preservation, row_update_decay.upper_unipotent_3x3]

theorem induction_on_update {P : (dimension_parameters n → indexed_integer_family_abbrev) → Prop} {y : valuation_ring_structure integer_sequences} {Z : dimension_parameters n → indexed_integer_family_abbrev} (base : P Z)
    (step : ∀ V β, P V → P (row_update_decay.upper_unipotent_3x3 (β, false) (β, true) (y β.fst_2) V)) : P (derivation_wronskian_property_transfer y Z) := by
  rw [← partial_update_univ_eq]
  induction (Finset.univ : Finset (partition_block n)) using Finset.induction_on with
  | empty => rwa [partial_update_empty_eq_id]
  | insert β s hβ ih => exact insert_step_decomposition hβ y Z ▸ step _ β ih

def adjugate_matrix_additive_endomorphism {A : Type} [CommRing A] (y : valuation_ring_structure A) : (dimension_parameters n → A) →+ (dimension_parameters n → A) where
  toFun := derivation_wronskian_property_transfer y
  map_zero' := by
    funext ⟨β, b⟩
    cases b <;> simp [derivation_wronskian_property_transfer]
  map_add' v w := by
    funext ⟨β, b⟩
    cases b
    · simp only [derivation_wronskian_property_transfer, Pi.add_apply, smul_eq_mul]
      ring
    · rfl

theorem step_additive_hom_surjective {A : Type} [CommRing A] (y : valuation_ring_structure A) : Function.Surjective (adjugate_matrix_additive_endomorphism (n := n) y) := fun v =>
  ⟨derivation_wronskian_property_transfer (-y) v, by
    funext ⟨β, b⟩
    cases b <;> simp [adjugate_matrix_additive_endomorphism, derivation_wronskian_property_transfer]⟩

end Frames

section Weights
variable {n : ℕ}

theorem index_six_iff_none {β : partition_block n} : β.fst_2 = 6 ↔ β = none := by
  rcases β with _ | ⟨l, j⟩
  · simp [partition_block.fst_2]
  · simpa [partition_block.fst_2] using (Fin.castSucc_lt_last l).ne

theorem index_bounded_by_n_transference_main (hn : 0 < n) (β : partition_block n) : β.snd_2 < n := by
  rcases β with _ | ⟨l, j⟩
  exacts [hn, j.2]

def to_fin_conversion (hn : 0 < n) (β : partition_block n) : Fin n := ⟨β.snd_2, index_bounded_by_n_transference_main hn β⟩

def swap_zero_eval (s t : partition_block n → ℝ≥0) (α : dimension_parameters n) : ℝ≥0 := if α.2 then t α.1 else s α.1

theorem wt_as (hn : 0 < n) (s t : partition_block n → ℝ≥0) : wt s t = lifted_indicator (fun α => to_fin_conversion hn α.1) (swap_zero_eval s t) := by
  funext q
  simp [wt, lifted_indicator, nonsingular_root_derivative_nonzero, to_fin_conversion, swap_zero_eval, Fin.ext_iff]

theorem wt_false_case (hn : 0 < n) (s t : partition_block n → ℝ≥0) (β : partition_block n) (j : Fin n) :
    wt s t ((β, false), j) = nonsingular_root_derivative_nonzero (to_fin_conversion hn β) (s β) j := by
  simp [wt_as hn, lifted_indicator, swap_zero_eval]

theorem wt_true_case (hn : 0 < n) (s t : partition_block n → ℝ≥0) (β : partition_block n) (j : Fin n) :
    wt s t ((β, true), j) = nonsingular_root_derivative_nonzero (to_fin_conversion hn β) (t β) j := by
  simp [wt_as hn, lifted_indicator, swap_zero_eval]

theorem wt_additive_transference_main (s s' t t' : partition_block n → ℝ≥0) : wt (s + s') (t + t') = wt s t + wt s' t' := by
  funext q
  simp only [wt, Pi.add_apply]
  split_ifs <;> simp

theorem wt_smul_transference_main (ξ : ℝ≥0) (s t : partition_block n → ℝ≥0) : wt (ξ • s) (ξ • t) = ξ • wt s t := by
  funext q
  simp only [wt, Pi.smul_apply]
  split_ifs <;> simp

theorem wt_eq_zero_iff_transference_main (hn : 0 < n) {s t : partition_block n → ℝ≥0} : wt s t = 0 ↔ s = 0 ∧ t = 0 := by
  refine ⟨fun h => ⟨funext fun β => ?_, funext fun β => ?_⟩, ?_⟩
  · simpa [wt_false_case hn, nonsingular_root_derivative_nonzero] using congrFun h ((β, false), to_fin_conversion hn β)
  · simpa [wt_true_case hn, nonsingular_root_derivative_nonzero] using congrFun h ((β, true), to_fin_conversion hn β)
  · rintro ⟨rfl, rfl⟩
    funext q
    simp [wt]

theorem wt_indicator_none (hn : 0 < n) {s : partition_block n → ℝ≥0} (hs : ∀ β, s β = if partition_block.fst_2 β = 6 then 1 else 0) :
    wt s 0 = fun p => if p.1 = (none, false) then nonsingular_root_derivative_nonzero (to_fin_conversion hn none) 1 p.2 else 0 := by
  funext ⟨⟨β, b⟩, j⟩
  cases b
  · by_cases hβ : β = none <;> simp [wt_false_case hn, hs, index_six_iff_none, hβ, nonsingular_root_derivative_nonzero]
  · simp [wt]

end Weights

theorem K_vanishes_without_solution {R : ultrafilter_growth_data} (W : cone_framework R) {σ : Type} [Fintype σ] {Z : σ → indexed_integer_family_abbrev} (h : cone_framework.good_tuple_structure_truncated_gauge_approximation R Z)
    {a : σ × Fin R.n → ℝ≥0} (e : W.K Z a = 0) : a = 0 := by
  have sum := W.K_inner_product_formula h a a
  rw [e, normed_lattice_class.inner_zero_right_inner_product_identities_2_2, eq_comm] at sum
  have κ := W.kappa_pos_2
  funext ⟨α, j⟩
  have h₁ := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => by positivity).1 sum α (Finset.mem_univ _)
  have h₂ := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => by positivity).1 h₁ j (Finset.mem_univ _)
  have h₃ := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => by positivity).1 h₂ j (Finset.mem_univ _)
  have h₄ := (mul_eq_zero.1 h₃).resolve_right (by positivity)
  simpa using h₄

variable {R : ultrafilter_growth_data}

theorem ratio_over_J_tendsto_zero_adjugate_partial_update_2 : Tendsto (fun i => R.log_J_squared i / R.J i) (R.U : Filter ℕ) (𝓝 0) :=
  (Real.isLittleO_pow_log_id_atTop (n := 2)).tendsto_div_nhds_zero.comp ultrafilter_J_tendsto_atTop

theorem scaled_J_ratio_tendsto_t (t : ℝ) : Tendsto (fun i => t * R.J i / R.J i) (R.U : Filter ℕ) (𝓝 t) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [ultrafilter_J_tendsto_atTop.eventually_gt_atTop 0] with i left_kernel_of_one_minus_eps
  rw [mul_div_cancel_right₀ _ left_kernel_of_one_minus_eps.ne']

theorem and_of_adjugate_partial_update : R.sequence_growth_bounds R.log_J_squared ∧ R.S_bound R.log_J_squared = 0 :=
  characterize_by_limit (Eventually.of_forall fun _ => le_rfl) two_pos ratio_over_J_tendsto_zero_adjugate_partial_update_2

theorem and_of_scaled_J {t : ℝ} (h0 : 0 < t) (h2 : t < 2) :
    R.sequence_growth_bounds (fun i => t * R.J i) ∧ R.S_bound (fun i => t * R.J i) = t := by
  refine characterize_by_limit ?_ h2 (scaled_J_ratio_tendsto_t t)
  filter_upwards [ratio_over_J_tendsto_zero_adjugate_partial_update_2.eventually_le_const h0, ultrafilter_J_tendsto_atTop.eventually_gt_atTop 0] with i hi left_kernel_of_one_minus_eps
  rwa [div_le_iff₀ left_kernel_of_one_minus_eps] at hi

theorem log_abs_u_over_J_tendsto_limit_adjugate_partial_update_2 {u : integer_sequences} (h : R.subexponential_growth_ultrafilter_limit_independence u) : Tendsto (fun i => Real.log (max 1 |(u i : ℝ)|) / R.J i)
    (R.U : Filter ℕ) (𝓝 (R.S_bound fun i => Real.log (max 1 |(u i : ℝ)|))) := by
  have e : ∀ i, Real.log (max 1 |(u i : ℝ)|) = Real.log ((u i).natAbs : ℕ) := fun i => by
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    rcases (u i).natAbs.eq_zero_or_pos with h0 | h0
    · simp [h0]
    · rw [max_eq_right (by exact_mod_cast h0)]
  simp only [e]
  obtain ⟨C, hC⟩ := h
  exact (subexponential_growth_ultrafilter_limit_independence.tendsto_log_approximation ⟨C, hC.mono fun i hi => by simpa using hi⟩).1

theorem log_abs_int_over_J_tendsto_zero (c : ℤ) :
    Tendsto (fun i => Real.log (max 1 |(c : ℝ)|) / R.J i) (R.U : Filter ℕ) (𝓝 0) :=
  tendsto_const_nhds.div_atTop ultrafilter_J_tendsto_atTop

theorem eventually_J_abs_u_exp_le_exp_tJ {u : integer_sequences} {r t : ℝ}
    (h : Tendsto (fun i => Real.log (max 1 |(u i : ℝ)|) / R.J i) (R.U : Filter ℕ) (𝓝 r)) (ht : r < t) :
    ∀ᶠ i in (R.U : Filter ℕ), R.J i * |(u i : ℝ)| * Real.exp (R.log_J_squared i) ≤ Real.exp (t * R.J i) := by
  have lim := (transport_measure_bounds.log_over_J_tends_to_zero.add h).add ratio_over_J_tendsto_zero_adjugate_partial_update_2
  rw [zero_add, add_zero] at lim
  filter_upwards [lim.eventually_le_const ht, ultrafilter_J_tendsto_atTop.eventually_gt_atTop 0] with i hi left_kernel_of_one_minus_eps
  rw [← add_div, ← add_div, div_le_iff₀ left_kernel_of_one_minus_eps] at hi
  refine le_trans ?_ (Real.exp_le_exp.2 hi)
  rw [Real.exp_add, Real.exp_add, Real.exp_log left_kernel_of_one_minus_eps, Real.exp_log (one_pos.trans_le (le_max_left _ _))]
  gcongr
  exact le_max_right _ _

theorem scalar_mul_preserves_adjugate_partial_update {X : indexed_integer_family_abbrev} (h : R.distribution_approximation X R.log_J_squared) (c : ℤ) : R.choice_admissibility ((c : integer_sequences) • X) := fun ε hε => by
  refine row_update_decay.decay_preserved_under_scalar_mult h.fin_le_prefix _ ?_
  filter_upwards [eventually_J_abs_u_exp_le_exp_tJ (u := c) (log_abs_int_over_J_tendsto_zero c) hε, ultrafilter_J_tendsto_atTop.eventually_ge_atTop 1] with i hi left_kernel_of_one_minus_eps
  refine le_trans ?_ hi
  rw [mul_assoc]
  exact le_mul_of_one_le_left (by positivity) left_kernel_of_one_minus_eps

theorem independence_of_distinct_coordinates {σ : Type} [Fintype σ] {Z : σ → indexed_integer_family_abbrev} {z} (h : R.indexed_family_independence Z z) {α γ : σ} (kernel_nonzero : γ ≠ α)
    (u : integer_sequences) : R.negligible_vs_inverse_J fun i => instance_transfer (valuation_adic_condition.map fun ω => (Z α i ω, (u • Z γ) i ω))
      ((valuation_adic_condition.map (Z α i)).prod (valuation_adic_condition.map ((u • Z γ) i))) :=
  inductive_step_and_zeta_orthogonality.ratio_expression_property (V := fun _ : Unit => u • Z γ) (h.1 α) (fun _ i => (h.1 γ i).comp (u i * ·))
    ((h.implies_independent α (fun _ : Unit => γ) fun _ => kernel_nonzero).comp (h.1 α) (fun _ => h.1 γ) fun _ i x => u i * x ()) ()

end entropy_decomposition_determinant.module_map_teichmuller.adjugate_partial_update
