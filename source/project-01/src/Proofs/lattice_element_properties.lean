import Proofs.property_transference_main

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework_2.G
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions
open entropy_decomposition_determinant.module_map_teichmuller (galois_setting bounded_poly_property ultrafilter_limit_structure_reduction_valuation_roth)

namespace lattice_element_properties
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

theorem indep_exists_block {l : ι} (hl : 0 < dep l) : ∃ β : partition_block dep, partition_block.fst_2 β = l := ⟨⟨(l, 0), hl⟩, rfl⟩

theorem pi_single_ne_zero_lattice_element_properties (β : partition_block dep) : (Pi.single β 1 : partition_block dep → ℝ≥0) ≠ 0 := by
  intro h
  have := congrFun h β
  simp at this

theorem reindex_nonzero_function (hd : ∀ l, 0 < dep l) {ω : ι → ℝ≥0} {l : ι} (hl : ω l ≠ 0) :
    (fun β : partition_block dep => ω (partition_block.fst_2 β)) ≠ 0 := by
  obtain ⟨β, hβ⟩ := indep_exists_block (dep := dep) (hd l)
  intro h
  have := congrFun h β
  simp only [Pi.zero_apply] at this
  rw [hβ] at this
  exact hl this

theorem finset_univ_toList_nonempty [Nonempty ι] (hd : ∀ l, 0 < dep l) : (Finset.univ : Finset (partition_block dep)).toList ≠ [] := by
  obtain ⟨l⟩ := ‹Nonempty ι›
  obtain ⟨β, -⟩ := indep_exists_block (dep := dep) (hd l)
  intro h
  have : β ∈ (Finset.univ : Finset (partition_block dep)).toList := Finset.mem_toList.2 (Finset.mem_univ β)
  rw [h] at this
  simp at this

theorem at_zero_holds {R : ultrafilter_growth_data} {τ : ι → ℝ≥0} (hτ : ∀ l, 0 < τ l) : pos_def_separated_adjoint_bounded R τ 0 := by
  intro l
  refine ⟨⟨0, Filter.Eventually.of_forall fun i => by simp⟩, ?_⟩
  have e : (fun i => Real.log (max 1 |(((0 : ι → integer_sequences) l i : ℤ) : ℝ)|)) = fun _ => 0 := by
    funext i
    simp
  rw [e]
  have e' : R.weight_function_sieve_bilinear_intersection_axioms (fun _ => (0 : ℝ)) = 0 := by
    simp only [ultrafilter_growth_data.weight_function_sieve_bilinear_intersection_axioms, ultrafilter_growth_data.limsup_ratio, zero_div]
    exact tendsto_const_nhds.limUnder_eq
  rw [e']
  exact_mod_cast hτ l

section All
variable (s : ultrafilter_limit_structure_reduction_valuation_roth) {R : ultrafilter_growth_data} {τ : ι → ℝ≥0}

theorem M_property [Nonempty ι] (hd : ∀ l, 0 < dep l) (h0 : pos_def_separated_adjoint_bounded R τ 0) :
    (ultrafilter_limit_structure_reduction_valuation_roth.M dep s (V := ι → integer_sequences)).holds_free_lattice_evaluation fun a => pos_def_separated_adjoint_bounded R τ a.y ∧ a.transcendence_setup_transcendence_approximation_main := by
  have kernel_nonzero := finset_univ_toList_nonempty (dep := dep) hd
  unfold ultrafilter_limit_structure_reduction_valuation_roth.M
  split
  · rename_i h
    exact absurd h kernel_nonzero
  · rename_i β l h
    refine (galois_setting.holds_for_append_iff _ _ _).2 ⟨⟨⟨h0, Or.inl (pi_single_ne_zero_lattice_element_properties _)⟩, h0, Or.inr (pi_single_ne_zero_lattice_element_properties _)⟩, ?_⟩
    refine List.forall_mem_map.2 fun β' _ => ?_
    exact ⟨⟨h0, Or.inl (pi_single_ne_zero_lattice_element_properties β')⟩, h0, Or.inr (pi_single_ne_zero_lattice_element_properties β')⟩

theorem property_lattice_element_properties [Nonempty ι] (hd : ∀ l, 0 < dep l) (h0 : pos_def_separated_adjoint_bounded R τ 0) :
    (ultrafilter_limit_structure_reduction_valuation_roth.computable_with_exp_bound dep s (V := ι → integer_sequences)).holds_free_lattice_evaluation fun a => pos_def_separated_adjoint_bounded R τ a.y ∧ a.transcendence_setup_transcendence_approximation_main := by
  obtain ⟨l⟩ := ‹Nonempty ι›
  refine ⟨M_property s hd h0, (galois_setting.list_operation_preserves_predicate _ _ _).2 ⟨⟨h0, Or.inr ?_⟩, ?_⟩⟩
  · exact reindex_nonzero_function (ω := 1) (l := l) hd one_ne_zero
  · exact List.forall_mem_map.2 fun β _ => ⟨h0, Or.inl (pi_single_ne_zero_lattice_element_properties β)⟩

theorem S_property [Nonempty ι] (hd : ∀ l, 0 < dep l) (h0 : pos_def_separated_adjoint_bounded R τ 0) {V : Type} {Y : V → ι → integer_sequences}
    (hY : ∀ v, pos_def_separated_adjoint_bounded R τ (Y v)) {k : ℕ} {a : move_type ι V} (ha : a.density_condition_good_points_density k) :
    (ultrafilter_limit_structure_reduction_valuation_roth.S dep s (map_3 Y a)).holds_free_lattice_evaluation fun a => pos_def_separated_adjoint_bounded R τ a.y ∧ a.transcendence_setup_transcendence_approximation_main := by
  cases a with
  | t z T θ =>
    obtain ⟨⟨l, hl⟩, -⟩ := ha
    refine ⟨⟨M_property s hd h0, hY z, Or.inl ?_⟩, property_lattice_element_properties s hd h0⟩
    exact reindex_nonzero_function (ω := fun l => if l ∈ T then 1 else 0) (l := l) hd (by simp [hl])
  | c ω γ =>
    obtain ⟨-, ⟨l, hl⟩, -⟩ := ha
    refine ⟨⟨M_property s hd h0, h0, Or.inr ?_⟩, property_lattice_element_properties s hd h0⟩
    exact reindex_nonzero_function (l := l) hd (lt_of_lt_of_le one_half_pos hl).ne'

end All

section Map
variable (s : ultrafilter_limit_structure_reduction_valuation_roth) {V V' : Type} [Zero V] [Zero V'] (f : V → V') (hf : f 0 = 0)
include hf

theorem map_M_unit_to_V : (ultrafilter_limit_structure_reduction_valuation_roth.M dep s (V := V)).map (step_data_transference_main.map f) = ultrafilter_limit_structure_reduction_valuation_roth.M dep s := by
  unfold ultrafilter_limit_structure_reduction_valuation_roth.M
  generalize (Finset.univ : Finset (partition_block dep)).toList = L
  cases L with
  | nil => simp only [galois_setting.map, galois_setting.bind_atom, step_data_transference_main.map, hf]
  | cons β l =>
    simp only [galois_setting.map, galois_setting.append_map, List.map_map, Function.comp_def, galois_setting.bind_inf, galois_setting.bind_atom, step_data_transference_main.map,
      ultrafilter_limit_structure_reduction_valuation_roth.atom_beta_pair, ultrafilter_limit_structure_reduction_valuation_roth.atom_2, hf]
    rfl

theorem map_unit_to_V : (ultrafilter_limit_structure_reduction_valuation_roth.computable_with_exp_bound dep s (V := V)).map (step_data_transference_main.map f) = ultrafilter_limit_structure_reduction_valuation_roth.computable_with_exp_bound dep s := by
  have hM := map_M_unit_to_V (dep := dep) s f hf
  simp only [galois_setting.map] at hM
  simp only [ultrafilter_limit_structure_reduction_valuation_roth.computable_with_exp_bound, galois_setting.map, galois_setting.bind_inf, hM]
  simp only [galois_setting.cons_map_x, List.map_map, Function.comp_def, galois_setting.bind_atom, step_data_transference_main.map, ultrafilter_limit_structure_reduction_valuation_roth.atom_2, ultrafilter_limit_structure_reduction_valuation_roth.step_indicator_diff_orthogonal_pair_lattice_steps, hf]

theorem scalar_map_commutes_with_f (b : move_type ι V) : (ultrafilter_limit_structure_reduction_valuation_roth.S dep s b).map (step_data_transference_main.map f) = ultrafilter_limit_structure_reduction_valuation_roth.S dep s (map_3 f b) := by
  have hM := map_M_unit_to_V (dep := dep) s f hf
  have hO := map_unit_to_V (dep := dep) s f hf
  simp only [galois_setting.map] at hM hO
  cases b with
  | t z T θ =>
    simp only [ultrafilter_limit_structure_reduction_valuation_roth.S, map_3, galois_setting.map, galois_setting.bind_sup, galois_setting.bind_inf, hM, hO]
    rfl
  | c ω γ =>
    simp only [ultrafilter_limit_structure_reduction_valuation_roth.S, map_3, galois_setting.map, galois_setting.bind_sup, galois_setting.bind_inf, hM, hO]
    simp only [galois_setting.bind_atom, step_data_transference_main.map, ultrafilter_limit_structure_reduction_valuation_roth.step_indicator_diff_orthogonal_pair_lattice_steps, hf]

end Map

theorem finset_sum_map_scalar_commutes (s : ultrafilter_limit_structure_reduction_valuation_roth) {U V V' : Type} [Zero V] [Zero V'] (f : V → V') (hf : f 0 = 0) (Y : U → V)
    (x : galois_setting (move_type ι U)) :
    (x.G_bind fun a => ultrafilter_limit_structure_reduction_valuation_roth.S dep s (map_3 Y a)).map (step_data_transference_main.map f) =
      x.G_bind fun a => ultrafilter_limit_structure_reduction_valuation_roth.S dep s (map_3 (fun v => f (Y v)) a) := by
  rw [galois_setting.map, galois_setting.bind_bind_x]
  refine congrArg (galois_setting.G_bind · x) (funext fun a => ?_)
  have e : map_3 (fun v => f (Y v)) a = map_3 f (map_3 Y a) := by cases a <;> rfl
  rw [e, ← scalar_map_commutes_with_f s f hf]
  rfl

theorem coeff_vanishes_at_zero (i m : ℕ) : residue_tuple i m (0 : ι → integer_sequences) = 0 := by
  funext l
  simp [residue_tuple]

theorem eval_approximation_eventual_bound {X : bounded_poly_property} {R : ultrafilter_growth_data} {τ : ι → ℝ≥0} (W : main_structure_transference_main dep X R τ) (s : ultrafilter_limit_structure_reduction_valuation_roth) [Nonempty ι]
    (hd : ∀ l, 0 < dep l) (h0 : pos_def_separated_adjoint_bounded R τ 0) {V : Type} {Y : V → ι → integer_sequences} (hY : ∀ v, pos_def_separated_adjoint_bounded R τ (Y v)) {k : ℕ}
    {q : galois_setting (move_type ι V) × galois_setting (move_type ι V)} (hq : q.1.holds_free_lattice_evaluation (move_type.density_condition_good_points_density k) ∧ q.2.holds_free_lattice_evaluation (move_type.density_condition_good_points_density k)) {δ : ℝ}
    (hδ : 0 < δ) :
    ∀ᶠ p in R.density_zero_filter_primes, |valued_lattice.rel (W.eval s Y q.1) (W.eval s Y q.2) -
      valued_lattice.rel (eval_mod_p s (W.ζ p) (W.E p) (W.σ p) (fun v l => Y v l p.1) q.1)
        (eval_mod_p s (W.ζ p) (W.E p) (W.σ p) (fun v l => Y v l p.1) q.2)| ≤ δ := by
  have h_main_bound_3 := W.red (q.1.G_bind fun a => ultrafilter_limit_structure_reduction_valuation_roth.S dep s (map_3 Y a)) (q.2.G_bind fun a => ultrafilter_limit_structure_reduction_valuation_roth.S dep s (map_3 Y a))
    (hq.1.G_bind fun _ ha => S_property s hd h0 hY ha) (hq.2.G_bind fun _ ha => S_property s hd h0 hY ha)
  filter_upwards [Metric.tendsto_nhds.1 h_main_bound_3 δ hδ] with p hp
  rw [finset_sum_map_scalar_commutes s _ (coeff_vanishes_at_zero _ _), finset_sum_map_scalar_commutes s _ (coeff_vanishes_at_zero _ _), Real.dist_eq, abs_sub_comm] at hp
  exact hp.le

end lattice_element_properties

open lattice_element_properties in
theorem property_holds_transference_main (X : bounded_poly_property) : G_property_transference_main_6 X := by
  intro hD R ι _ _ dep τ W k V Y 𝒲 η kernel_nonzero not_indep_x hτ hY h_9 hη
  have hd : ∀ l, 0 < dep l := fun l => (not_indep_x l).1
  have h0 : pos_def_separated_adjoint_bounded R τ 0 := at_zero_holds hτ
  obtain ⟨s, v₀, σ₀, hv₀, h_hs_result⟩ := hD dep R.n k 𝒲 (η / 2) kernel_nonzero not_indep_x h_9 (half_pos hη)
  refine ⟨s, ?_⟩
  have h_main_bound_3 := (eventually_all_finite 𝒲.finite_toSet).2 fun q hq =>
    eval_approximation_eventual_bound W s hd h0 hY (h_9 q hq) (mul_pos (half_pos hη) hv₀)
  filter_upwards [h_main_bound_3, W.ex, W.sigma_tendsto_at_top.eventually_ge_atTop σ₀, W.small 1] with p hp hex h_det_norm_lower_bound h_j_bound_4
  obtain ⟨hℓ, h_approx_bound_6⟩ := h_hs_result p.2 (W.W p.2) (W.ζ p) (W.σ p) (W.E p) (fun v l => Y v l p.1) hex.1 hex.2 h_det_norm_lower_bound
    (by simpa using h_j_bound_4)
  refine ⟨_, hv₀.trans_le hℓ, fun q hq => ?_⟩
  refine (abs_sub_le _ _ _).trans ((add_le_add (hp q hq) (h_approx_bound_6 q hq)).trans ?_)
  nlinarith [mul_le_mul_of_nonneg_left hℓ (half_pos hη).le]
