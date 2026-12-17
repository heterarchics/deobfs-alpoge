import Proofs.property_transference_main

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework_2.G
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions
open entropy_decomposition_determinant.module_map_teichmuller (galois_setting bounded_poly_property ultrafilter_limit_structure_reduction_valuation_roth)

namespace good_element_properties
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

def trivial_flag_extended_graph {A : Type} [Zero A] (x : step_data_transference_main dep A) : Prop := x.y = 0 ∧ x.s ≤ x.t ∧ x.transcendence_setup_transcendence_approximation_main

section Fix
variable (s : ultrafilter_limit_structure_reduction_valuation_roth) {A : Type} [Zero A]

theorem scaled_element_is_good_good_element_properties (β : partition_block dep) (α : ℝ) : trivial_flag_extended_graph (ultrafilter_limit_structure_reduction_valuation_roth.atom_2 dep β α : step_data_transference_main dep A) :=
  ⟨rfl, le_rfl, .inl (by simp [ultrafilter_limit_structure_reduction_valuation_roth.atom_2])⟩

theorem sup_is_good (β : partition_block dep) : (ultrafilter_limit_structure_reduction_valuation_roth.atom_beta_pair dep s β : galois_setting (step_data_transference_main dep A)).holds_free_lattice_evaluation trivial_flag_extended_graph :=
  ⟨scaled_element_is_good_good_element_properties .., rfl, by simp [Pi.le_def], .inr (by simp)⟩

theorem weighted_element_is_good {ω : ι → ℝ≥0} {l : ι} (hl : ω l ≠ 0) (hd : 0 < dep l) (γ : ℝ) :
    trivial_flag_extended_graph (ultrafilter_limit_structure_reduction_valuation_roth.step_indicator_diff_orthogonal_pair_lattice_steps dep s ω γ : step_data_transference_main dep A) := by
  exact ⟨rfl, by simp [ultrafilter_limit_structure_reduction_valuation_roth.step_indicator_diff_orthogonal_pair_lattice_steps, Pi.le_def], .inr fun e => hl (congrFun e ⟨(l, 0), hd⟩ :)⟩

theorem M_is_good (β₀ : partition_block dep) : (ultrafilter_limit_structure_reduction_valuation_roth.M dep s : galois_setting (step_data_transference_main dep A)).holds_free_lattice_evaluation trivial_flag_extended_graph := by
  have hm := Finset.mem_toList.2 (Finset.mem_univ β₀)
  unfold bounded_height_framework_2.G.ultrafilter_limit_structure_reduction_valuation_roth.M
  split
  · rename_i h
    rw [h] at hm
    simp at hm
  · exact (galois_setting.holds_for_append_iff ..).2 ⟨sup_is_good .., List.forall_mem_map.2 fun _ _ => sup_is_good ..⟩

theorem v_is_good (β₀ : partition_block dep) : (ultrafilter_limit_structure_reduction_valuation_roth.computable_with_exp_bound dep s : galois_setting (step_data_transference_main dep A)).holds_free_lattice_evaluation trivial_flag_extended_graph :=
  ⟨M_is_good s β₀, (galois_setting.list_operation_preserves_predicate ..).2 ⟨weighted_element_is_good s (l := partition_block.fst_2 β₀) (by simp) (Nat.lt_of_le_of_lt (Nat.zero_le _) β₀.2) 1,
    List.forall_mem_map.2 fun _ _ => scaled_element_is_good_good_element_properties ..⟩⟩
end Fix

theorem fin_relation_symm {R : ultrafilter_growth_data} {u v : ℕ → ℕ} (h : (place_type_measure_minkowski_constructions.fin u).preserves_linear_independence_valuative_field_extensions R (.fin v)) : (place_type_measure_minkowski_constructions.fin v).preserves_linear_independence_valuative_field_extensions R (.fin u) := by
  show ∀ᶠ i in (R.U : Filter ℕ), Nat.Coprime (v i) (u i)
  exact (show ∀ᶠ i in (R.U : Filter ℕ), Nat.Coprime (u i) (v i) from h).mono fun _ hc => hc.symm

theorem fin_sum_eq_list_map_sum_good_element_properties {α : Type} (F : α → ℝ) : ∀ l : List α, ∑ i : Fin l.length, F l[i] = (l.map F).sum
  | [] => by simp
  | a :: l => by
    show ∑ i : Fin (l.length + 1), F (a :: l)[(i : ℕ)] = _
    rw [Fin.sum_univ_succ, List.map_cons, List.sum_cons, ← fin_sum_eq_list_map_sum_good_element_properties F l]; simp

section sieve_data_bundle
variable {X : bounded_poly_property} {R : ultrafilter_growth_data} {τ : ι → ℝ≥0} (W : main_structure_transference_main dep X R τ) (s : ultrafilter_limit_structure_reduction_valuation_roth)

theorem ev_eq_z {V : Type} (Y : V → ι → integer_sequences) (x : galois_setting (move_type ι V)) :
    W.eval s Y x = x.eval fun a => W.eval s Y (.atom a) := galois_setting.eval_bind_one_eq_ev_compose _ _ _

theorem eventually_c_le_t {V : Type} (Y : V → ι → integer_sequences) (z : V) (T : Finset ι) (θ : ℝ) :
    W.eval s Y (.atom (.t z T θ)) = (ultrafilter_limit_structure_reduction_valuation_roth.M dep s (V := ι → integer_sequences)).eval W.val ⊓
      W.val (ultrafilter_limit_structure_reduction_valuation_roth.of_target dep s (Y z) T θ) ⊔ (ultrafilter_limit_structure_reduction_valuation_roth.computable_with_exp_bound dep s (V := ι → integer_sequences)).eval W.val := rfl

theorem eval_bounded_by_M {V : Type} (Y : V → ι → integer_sequences) (x : galois_setting (move_type ι V)) :
    W.eval s Y x ≤ (ultrafilter_limit_structure_reduction_valuation_roth.M dep s (V := ι → integer_sequences)).eval W.val := by
  induction x with
  | atom a => cases a <;> exact sup_le inf_le_left inf_le_left
  | sup x y ih ih' => exact sup_le ih ih'
  | inf x y ih _ => exact inf_le_left.trans ih

theorem eval_pi_single_le_val (β : partition_block dep) :
    (ultrafilter_limit_structure_reduction_valuation_roth.M dep s (V := ι → integer_sequences)).eval W.val ≤ W.val ⟨0, 0, Pi.single β 1, 0⟩ := by
  have hm := Finset.mem_toList.2 (Finset.mem_univ β)
  unfold bounded_height_framework_2.G.ultrafilter_limit_structure_reduction_valuation_roth.M
  split
  · rename_i h
    rw [h] at hm
    simp at hm
  · rename_i β' l h
    rw [h] at hm
    have key := (galois_setting.append_eval_le_iff W.val).1
      (le_refl ((galois_setting.infList (ultrafilter_limit_structure_reduction_valuation_roth.atom_beta_pair dep s β') (l.map (ultrafilter_limit_structure_reduction_valuation_roth.atom_beta_pair dep s))).eval W.val))
    rcases List.mem_cons.1 hm with rfl | hl
    · exact key.1.trans inf_le_right
    · exact (key.2 _ (List.mem_map_of_mem hl)).trans inf_le_right

theorem eval_nonneg_vector_le_val (t : partition_block dep → ℝ≥0) : (ultrafilter_limit_structure_reduction_valuation_roth.M dep s (V := ι → integer_sequences)).eval W.val ≤ W.val ⟨0, 0, t, 0⟩ :=
  W.corner t _ fun β => eval_pi_single_le_val W s β

theorem eval_mem_tight {z} (hz : pos_def_separated_adjoint_bounded R τ z) {x : galois_setting (step_data_transference_main dep (ι → integer_sequences))} (hx : x.holds_free_lattice_evaluation trivial_flag_extended_graph) :
    x.eval W.val ∈ W.Tight z := by
  refine galois_setting.holds_free_lattice_evaluation.holds_for_eval_mem _ (W.tight_sup_closed z hz) (W.inf_closed_tight z hz) (hx.mono ?_)
  rintro ⟨y, σ, t, β⟩ ⟨rfl, hst, hp⟩
  rw [← W.val_inv z σ t β hz hst]
  exact W.val_in ⟨z, σ, t, β⟩ hz hp

theorem has_property_good_element_properties {z : ι → integer_sequences} {T : Finset ι} {l : ι} (hl : l ∈ T) (hd : 0 < dep l) (θ : ℝ) :
    (ultrafilter_limit_structure_reduction_valuation_roth.of_target dep s z T θ).transcendence_setup_transcendence_approximation_main :=
  .inl fun e => by
    have h1 : (if l ∈ T then (1 : ℝ≥0) else 0) = 0 := congrFun e ⟨(l, 0), hd⟩
    rw [if_pos hl] at h1
    exact one_ne_zero h1

theorem val_mem_tight {z : ι → integer_sequences} (hz : pos_def_separated_adjoint_bounded R τ z) {T : Finset ι} {l : ι} (hl : l ∈ T) (hd : 0 < dep l) (θ : ℝ) :
    W.val (ultrafilter_limit_structure_reduction_valuation_roth.of_target dep s z T θ) ∈ W.Tight z :=
  W.val_in _ hz (has_property_good_element_properties s hl hd θ)

section extended_index_type_sieve_bilinear_intersection_axioms
variable {W} {u : ℕ → ℕ} {g : ℝ} (hu : (place_type_measure_minkowski_constructions.fin u).density_condition_good_points_density R) (hg : 0 ≤ g)
include hu hg

theorem antitone_left {S S' : W.𝔏} (h : S ≤ S') : W.index_reindexing_map u g S S' ≤ 0 := by
  simpa only [valued_lattice.rel_eq_zero_of_le_modular_lattice_metric h, mul_zero] using W.upper_bound_sieve_tower_construction u g S S' hu hg

theorem monotone_left {S₁ S₂ : W.𝔏} (h : S₁ ≤ S₂) (S' : W.𝔏) : W.index_reindexing_map u g S₁ S' ≤ W.index_reindexing_map u g S₂ S' := by
  linarith [W.triangle_inequality_sieve_tower_construction_2 u g S₁ S₂ S' hu hg, antitone_left hu hg h]

theorem antitone_right (S : W.𝔏) {S₁ S₂ : W.𝔏} (h : S₁ ≤ S₂) : W.index_reindexing_map u g S S₂ ≤ W.index_reindexing_map u g S S₁ := by
  linarith [W.triangle_inequality_sieve_tower_construction_2 u g S S₁ S₂ hu hg, antitone_left hu hg h]
end extended_index_type_sieve_bilinear_intersection_axioms

theorem atom_bound {V : Type} (Y : V → ι → integer_sequences) (z o : V) {ϖ : ι} (not_indep_x : dep ϖ = 1) (β₀ : partition_block dep)
    (h0 : pos_def_separated_adjoint_bounded R τ 0) (ho : Y o = 0) {u : ℕ → ℕ} {g : ℝ} (θ : ℝ) (hu : (place_type_measure_minkowski_constructions.fin u).density_condition_good_points_density R)
    (hd : 0 < (place_type_measure_minkowski_constructions.fin u).depth R) (h2 : 2 * (place_type_measure_minkowski_constructions.fin u).depth R < τ ϖ) (hg : 0 ≤ g) (hz : pos_def_separated_adjoint_bounded R τ (Y z))
    (e : Y z ϖ = const_nat_is_pred u) :
    W.index_reindexing_map u (g * s.N) (W.eval s Y (.atom (.t z {ϖ} θ))) (W.eval s Y (.atom (.t o {ϖ} (g + θ)))) ≤ 0 := by
  have hG : 0 ≤ g * s.N := mul_nonneg hg s.ratio_pos_x.le
  have hϖ : 0 < dep ϖ := by omega
  have h_varpi_mem : ϖ ∈ ({ϖ} : Finset ι) := Finset.mem_singleton_self ϖ
  have steps : W.index_reindexing_map u (g * s.N) (W.val (ultrafilter_limit_structure_reduction_valuation_roth.of_target dep s (Y z) {ϖ} θ))
      (W.val (ultrafilter_limit_structure_reduction_valuation_roth.of_target dep s 0 {ϖ} (g + θ))) ≤ 0 := by
    have := W.con u (g * s.N) (Y z) (fun β => if partition_block.fst_2 β ∈ ({ϖ} : Finset ι) then 1 else 0)
      ((count_in_set dep {ϖ} : ℝ) * s.A - θ * s.N) ϖ not_indep_x hu hd h2 hG hz e fun β => by simp only [Finset.mem_singleton]
    rwa [show (count_in_set dep {ϖ} : ℝ) * s.A - θ * s.N - g * s.N = count_in_set dep {ϖ} * s.A - (g + θ) * s.N by ring] at this
  rw [eventually_c_le_t W s, eventually_c_le_t W s, ho]
  have M_component : ∀ {w}, pos_def_separated_adjoint_bounded R τ w → (ultrafilter_limit_structure_reduction_valuation_roth.M dep s (V := ι → integer_sequences)).eval W.val ∈ W.Tight w :=
    fun hw => eval_mem_tight W hw (M_is_good s β₀)
  have h_flat_case_cond : ∀ {w}, pos_def_separated_adjoint_bounded R τ w → (ultrafilter_limit_structure_reduction_valuation_roth.computable_with_exp_bound dep s (V := ι → integer_sequences)).eval W.val ∈ W.Tight w :=
    fun hw => eval_mem_tight W hw (v_is_good s β₀)
  set M := (ultrafilter_limit_structure_reduction_valuation_roth.M dep s (V := ι → integer_sequences)).eval W.val
  set O := (ultrafilter_limit_structure_reduction_valuation_roth.computable_with_exp_bound dep s (V := ι → integer_sequences)).eval W.val
  set w_val_3 := W.val (ultrafilter_limit_structure_reduction_valuation_roth.of_target dep s (Y z) {ϖ} θ)
  set Y' := W.val (ultrafilter_limit_structure_reduction_valuation_roth.of_target dep s 0 {ϖ} (g + θ))
  have split := W.sup_subadditivity_sieve_tower_construction u _ (Y z) (M ⊓ Y' ⊔ O) hu hG hz (M ⊓ w_val_3)
    (W.inf_closed_tight _ hz _ (M_component hz) _ (val_mem_tight W s hz h_varpi_mem hϖ θ)) O (h_flat_case_cond hz)
  have meet := W.inf_subadditivity u _ 0 (M ⊓ w_val_3) hu hG h0 M (M_component h0) Y' (val_mem_tight W s h0 h_varpi_mem hϖ _)
  linarith [antitone_left hu hG (le_sup_right : O ≤ M ⊓ Y' ⊔ O), antitone_left hu hG (inf_le_left : M ⊓ w_val_3 ≤ M),
    antitone_right hu hG (M ⊓ w_val_3) (le_sup_left : M ⊓ Y' ≤ M ⊓ Y' ⊔ O),
    monotone_left hu hG (inf_le_right : M ⊓ w_val_3 ≤ w_val_3) Y']

theorem var_selector {V : Type} (Y : V → ι → integer_sequences) (z o : V) {ϖ : ι} (not_indep_x : dep ϖ = 1) (β₀ : partition_block dep)
    (h0 : pos_def_separated_adjoint_bounded R τ 0) (ho : Y o = 0) {u : ℕ → ℕ} {g : ℝ} (θ : ℝ) (hu : (place_type_measure_minkowski_constructions.fin u).density_condition_good_points_density R)
    (hd : 0 < (place_type_measure_minkowski_constructions.fin u).depth R) (h2 : 2 * (place_type_measure_minkowski_constructions.fin u).depth R < τ ϖ) (hg : 0 ≤ g) (hz : pos_def_separated_adjoint_bounded R τ (Y z))
    (e : Y z ϖ = const_nat_is_pred u) {S P K : W.𝔏} (eval_zero_iff : P ∈ W.Tight 0)
    (h_flat_case_cond : W.eval s Y (.atom (.t o {ϖ} (g + θ))) ∈ W.Tight 0)
    (dynamical_system_iterate_cone : P ⊓ W.eval s Y (.atom (.t o {ϖ} (g + θ))) ≤ K) :
    W.index_reindexing_map u (g * s.N) S K ≤
      (place_type_measure_minkowski_constructions.fin u).depth R * (g * s.N) * (valued_lattice.rel S P + valued_lattice.rel S (W.eval s Y (.atom (.t z {ϖ} θ)))) := by
  have hG : 0 ≤ g * s.N := mul_nonneg hg s.ratio_pos_x.le
  have con := atom_bound W s Y z o not_indep_x β₀ h0 ho θ hu hd h2 hg hz e
  linarith [antitone_right hu hG S dynamical_system_iterate_cone, W.inf_subadditivity u _ 0 S hu hG h0 P eval_zero_iff _ h_flat_case_cond, W.upper_bound_sieve_tower_construction u _ S P hu hG,
    W.triangle_inequality_sieve_tower_construction_2 u _ S (W.eval s Y (.atom (.t z {ϖ} θ))) (W.eval s Y (.atom (.t o {ϖ} (g + θ)))) hu hG,
    W.upper_bound_sieve_tower_construction u _ S (W.eval s Y (.atom (.t z {ϖ} θ))) hu hG]
end sieve_data_bundle
end good_element_properties

theorem holds_transference_main_3 (X : bounded_poly_property) : sieve_main_bounds X := by
  intro R ι _ _ dep τ W s k V Y o small r kernel_nonzero not_indep_x hτ hadm log_height_nonneg_5 h_j_bound_4 hS hK hω intertwining_structured_decomposition_partition_3 h_submodule_pow_le
  have h_depends_on_nonzero : ∀ l, 0 < dep l := fun l => (not_indep_x l).1
  obtain ⟨l₀⟩ := kernel_nonzero
  have β₀ : partition_block dep := ⟨(l₀, 0), h_depends_on_nonzero l₀⟩
  have h0 : pos_def_separated_adjoint_bounded R τ 0 := by rw [← log_height_nonneg_5]; exact hadm o
  have hN := s.ratio_pos_x
  have h_convex_comb_3 : ∀ a : move_type ι V, a.density_condition_good_points_density k → a.closure_under_ops_analytic_closure_operations small → W.eval s Y (.atom a) ∈ W.Tight 0 := by
    rintro (⟨v, T, θ⟩ | ⟨ω, γ⟩) ok opaque_X_property_from_group_data
    · obtain ⟨⟨l, hl⟩, -, -⟩ := ok
      rw [good_element_properties.eventually_c_le_t W s]
      exact W.tight_sup_closed 0 h0 _ (W.inf_closed_tight 0 h0 _ (good_element_properties.eval_mem_tight W h0 (good_element_properties.M_is_good s β₀)) _
        (W.val_in_tight_set_zero (ultrafilter_limit_structure_reduction_valuation_roth.of_target dep s (Y v) T θ) (h_j_bound_4 v opaque_X_property_from_group_data) (good_element_properties.has_property_good_element_properties s hl (h_depends_on_nonzero l) θ))) _
        (good_element_properties.eval_mem_tight W h0 (good_element_properties.v_is_good s β₀))
    · obtain ⟨-, ⟨l, hl⟩, -, -⟩ := ok
      have h_last_bound_2 : ω l ≠ 0 := fun e => by rw [e] at hl; norm_num at hl
      exact good_element_properties.eval_mem_tight W h0 (x := ultrafilter_limit_structure_reduction_valuation_roth.S dep s (map_3 Y (.c ω γ)))
        ⟨⟨good_element_properties.M_is_good s β₀, good_element_properties.weighted_element_is_good s h_last_bound_2 (h_depends_on_nonzero l) γ⟩, good_element_properties.v_is_good s β₀⟩
  have scaled_product_as_nonneg_real : ∀ x : galois_setting (move_type ι V), x.holds_free_lattice_evaluation (fun a => a.density_condition_good_points_density k ∧ a.closure_under_ops_analytic_closure_operations small) → W.eval s Y x ∈ W.Tight 0 :=
    fun x hx => by
      rw [good_element_properties.ev_eq_z W s Y x]
      exact galois_setting.holds_free_lattice_evaluation.holds_for_eval_mem _ (W.tight_sup_closed 0 h0) (W.inf_closed_tight 0 h0) (hx.mono fun a ha => h_convex_comb_3 a ha.1 ha.2)
  obtain ⟨hKc, k_log_pos⟩ := (galois_setting.list_operation_preserves_predicate _ _ _).1 hK
  obtain ⟨-, ⟨witness_pair_4, h_inner⟩, h_diag_bound_2, -⟩ := hKc.1
  have omega_ne_zero_x : r.ω ≠ 0 := fun e => by rw [e] at h_inner; norm_num at h_inner
  obtain ⟨⟨h_lattice_le_t, h_u_exists⟩, -, -⟩ := hS
  have hz := hadm r.z
  have tsum_power_series : W.eval s Y r.S ∈ W.Tight (Y r.z) := by
    show W.eval s Y (.atom (.t r.z r.T r.θ)) ∈ _
    rw [good_element_properties.eventually_c_le_t W s]
    exact W.tight_sup_closed _ hz _ (W.inf_closed_tight _ hz _ (good_element_properties.eval_mem_tight W hz (good_element_properties.M_is_good s β₀)) _
      (good_element_properties.val_mem_tight W s hz h_u_exists (h_depends_on_nonzero h_lattice_le_t) _)) _ (good_element_properties.eval_mem_tight W hz (good_element_properties.v_is_good s β₀))
  have hsup := (galois_setting.cons_eval_le_iff_free_lattice_evaluation_2 (fun a => W.eval s Y (.atom a)) (x₀ := galois_setting.atom (move_type.c r.ω r.γ))
    (l := r.pl.map fun f => f.P ⊓ galois_setting.atom (move_type.t o {f.ϖ} (f.g + r.θ)))
    (b := (r.K o).eval fun a => W.eval s Y (.atom a))).1 le_rfl
  have hc : W.eval s Y (.atom (.c r.ω r.γ)) ≤ W.eval s Y (r.K o) := by
    rw [good_element_properties.ev_eq_z W s Y (r.K o)]
    exact hsup.1
  have eval_val_bound : (W.eval s Y r.S ⊔ W.eval s Y (r.K o)) ⊓ W.val ⟨0, 0, fun β => r.ω (partition_block.fst_2 β), r.γ * s.N⟩ ≤
      W.eval s Y (r.K o) :=
    ((inf_le_inf_right _ (sup_le (good_element_properties.eval_bounded_by_M W s Y _) (good_element_properties.eval_bounded_by_M W s Y _))).trans
      (le_sup_left : _ ≤ W.eval s Y (.atom (.c r.ω r.γ)))).trans hc
  have disjoint_spans_preserved : Pairwise fun f f' : Fin r.pl.length =>
      (place_type_measure_minkowski_constructions.fin (G_toNat_extraction Y r.z r.pl[f].ϖ)).preserves_linear_independence_valuative_field_extensions R (.fin (G_toNat_extraction Y r.z r.pl[f'].ϖ)) := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact List.pairwise_iff_getElem.1 h_submodule_pow_le i j i.2 j.2 h
    · exact good_element_properties.fin_relation_symm (List.pairwise_iff_getElem.1 h_submodule_pow_le j i j.2 i.2 h)
  have L := W.valuation_pairing_sum_bound (κ := Fin r.pl.length) (fun f => G_toNat_extraction Y r.z r.pl[f].ϖ)
    (fun f => r.pl[f].g * s.N) (Y r.z) r.ω (r.γ * s.N) (W.eval s Y r.S) (W.eval s Y (r.K o))
    (fun f => ⟨(intertwining_structured_decomposition_partition_3 _ (List.getElem_mem f.2)).2.2.2.1, mul_nonneg (intertwining_structured_decomposition_partition_3 _ (List.getElem_mem f.2)).2.1 hN.le⟩)
    disjoint_spans_preserved hz hω omega_ne_zero_x (mul_nonneg h_diag_bound_2 hN.le) tsum_power_series (scaled_product_as_nonneg_real _ hK)
    ((good_element_properties.eval_bounded_by_M W s Y _).trans (good_element_properties.eval_nonneg_vector_le_val W s _)) eval_val_bound
  have option_eval_helper : ∀ f : Fin r.pl.length, W.index_reindexing_map (G_toNat_extraction Y r.z r.pl[f].ϖ) (r.pl[f].g * s.N) (W.eval s Y r.S) (W.eval s Y (r.K o)) ≤
      (place_type_measure_minkowski_constructions.fin (G_toNat_extraction Y r.z r.pl[f].ϖ)).depth R * (r.pl[f].g * s.N) *
        (valued_lattice.rel (W.eval s Y r.S) (W.eval s Y r.pl[f].P) +
          valued_lattice.rel (W.eval s Y r.S) (W.eval s Y (.atom (.t r.z {r.pl[f].ϖ} r.θ)))) := by
    intro f
    have mem : r.pl[f] ∈ r.pl := List.getElem_mem f.2
    obtain ⟨moller_column_decomposition, hg, hpos, h_theta_param, h_decomp_witness, h2⟩ := intertwining_structured_decomposition_partition_3 _ mem
    have h_prime_ideal := k_log_pos _ (List.mem_map_of_mem mem)
    have e : Y r.z r.pl[f].ϖ = const_nat_is_pred (G_toNat_extraction Y r.z r.pl[f].ϖ) :=
      funext fun i => (Int.toNat_of_nonneg (hpos i).le).symm
    have dynamical_system_iterate_cone : W.eval s Y r.pl[f].P ⊓ W.eval s Y (.atom (.t o {r.pl[f].ϖ} (r.pl[f].g + r.θ))) ≤ W.eval s Y (r.K o) := by
      rw [good_element_properties.ev_eq_z W s Y r.pl[f].P, good_element_properties.ev_eq_z W s Y (r.K o)]
      exact hsup.2 _ (List.mem_map_of_mem mem)
    exact good_element_properties.var_selector W s Y r.z o moller_column_decomposition β₀ h0 log_height_nonneg_5 r.θ h_theta_param h_decomp_witness h2 hg hz e (scaled_product_as_nonneg_real _ h_prime_ideal.1) (scaled_product_as_nonneg_real _ h_prime_ideal.2) dynamical_system_iterate_cone
  have L2 := L.trans (Finset.sum_le_sum fun f _ => option_eval_helper f)
  have e1 : ∑ f : Fin r.pl.length, (place_type_measure_minkowski_constructions.fin (G_toNat_extraction Y r.z r.pl[f].ϖ)).depth R * (r.pl[f].g * s.N) =
      (r.pl.map fun f => (place_type_measure_minkowski_constructions.fin (G_toNat_extraction Y r.z f.ϖ)).depth R * f.g).sum * s.N := by
    rw [← good_element_properties.fin_sum_eq_list_map_sum_good_element_properties (fun f => (place_type_measure_minkowski_constructions.fin (G_toNat_extraction Y r.z f.ϖ)).depth R * f.g) r.pl, Finset.sum_mul]
    exact Finset.sum_congr rfl fun f _ => by ring
  have e2 : ∑ f : Fin r.pl.length, (place_type_measure_minkowski_constructions.fin (G_toNat_extraction Y r.z r.pl[f].ϖ)).depth R * (r.pl[f].g * s.N) *
        (valued_lattice.rel (W.eval s Y r.S) (W.eval s Y r.pl[f].P) +
          valued_lattice.rel (W.eval s Y r.S) (W.eval s Y (.atom (.t r.z {r.pl[f].ϖ} r.θ)))) =
      (r.pl.map fun f => (place_type_measure_minkowski_constructions.fin (G_toNat_extraction Y r.z f.ϖ)).depth R * f.g *
        (valued_lattice.rel (W.eval s Y r.S) (W.eval s Y f.P) +
          valued_lattice.rel (W.eval s Y r.S) (W.eval s Y (.atom (.t r.z {f.ϖ} r.θ))))).sum * s.N := by
    rw [← good_element_properties.fin_sum_eq_list_map_sum_good_element_properties (fun f => (place_type_measure_minkowski_constructions.fin (G_toNat_extraction Y r.z f.ϖ)).depth R * f.g *
        (valued_lattice.rel (W.eval s Y r.S) (W.eval s Y f.P) +
          valued_lattice.rel (W.eval s Y r.S) (W.eval s Y (.atom (.t r.z {f.ϖ} r.θ))))) r.pl, Finset.sum_mul]
    exact Finset.sum_congr rfl fun f _ => by ring
  rw [e1, e2] at L2
  refine le_of_mul_le_mul_right ?_ hN
  linarith

end bounded_height_framework_2.G
