module

public import Proofs.measurable_band_sets
public import Proofs.teichmuller_filtration_lift
import Proofs.zeta_subgroup_relations
import Proofs.refined_measurable_space
import Proofs.cell_lp_function

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
set_option linter.unusedSectionVars false
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup
open finite_strict_complete_distance matroid_structure_entropy_decomposition_determinant_4
open normed_smul_metric_space entropy_decomposition_determinant.probabilistic_independence_bounds
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {n : ℕ} {ζ : measure_minkowski_constructions.greedy_basis_inductive W n} {κ : ℝ}
  {σ : Type} [Fintype σ] [DecidableEq σ] {j : σ → ℕ} {E : σ × Bool → saturation_set → ZMod (p ^ n)}

def shifted_basis (z : σ → ℤ) (E : σ × Bool → saturation_set → ZMod (p ^ n)) : σ × Bool → saturation_set → ZMod (p ^ n)
  | (β, false) => E (β, false) + (z β : ZMod (p ^ n)) • E (β, true)
  | (β, true) => E (β, true)
def sparse_weight_function (n : ℕ) (j : σ → ℕ) (s t : σ → ℝ≥0) : (σ × Bool) × Fin n → ℝ≥0 := fun q =>
  if (q.2 : ℕ) = j q.1.1 then (if q.1.2 then t q.1.1 else s q.1.1) else 0
def construct_M_F (ζ : measure_minkowski_constructions.greedy_basis_inductive W n) (j : σ → ℕ) (E : σ × Bool → saturation_set → ZMod (p ^ n)) (z : σ → ℤ)
    (s t : σ → ℝ≥0) : W.M.F :=
  ζ (shifted_basis z E) (sparse_weight_function n j s t)
private theorem construct_M_F_unfold (z : σ → ℤ) (s t : σ → ℝ≥0) :
    construct_M_F ζ j E z s t = ζ (shifted_basis z E) (sparse_weight_function n j s t) := rfl
structure quaternion_structure (ζ : measure_minkowski_constructions.greedy_basis_inductive W n) (κ : ℝ) (j : σ → ℕ) (E : σ × Bool → saturation_set → ZMod (p ^ n)) where
  ex : global_zeta_properties ζ κ
  lt : ∀ β, j β < n
  equiv_extension_preserves_injectivity : proper_analytic_action_data fun ω α => E α ω
  b : multi_block_zeta_structure ζ κ j E

theorem coprime_special_subgroups {m : ℕ} {Ω : finite_strict_complete_distance.{0} (positive_valuation_set p)} (X : equivariant_zeta_structure m Ω κ) :
    step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (X.ζ (height_inv_real_le_two (single_finsupp_probabilistic_independence_bounds 1) (m + 1))) (X.ζ (hyp 1 1)) := by
  rw [succ_eq_span_singleton_module_map_teichmuller_3]
  exact (X.f_prime_additive.tozeta_modular_properties.span_hyp_zeta_relation 1).weight_inverse_exists 1
section integral_data
variable {m : ℕ}
private theorem span_single_is_compl (v : localization_at_prime_derivation_existence_localization p m) : fg_or_eventually (.span _ {v} : theta_function_properties_trace_identities_and_valuation_bounds p m) :=
  .inl (Submodule.fg_span_singleton _)
private theorem hypotenuse_vector_generates_subspace (l : ℕ) : fg_or_eventually (hyp 1 l : theta_function_properties_trace_identities_and_valuation_bounds p m) := .inr (hyp_satisfies_property 1 l)
private theorem in_hyp_one {l l' : ℕ} (ne : l ≠ l') : single_finsupp_probabilistic_independence_bounds l ∈ (hyp 1 l' : theta_function_properties_trace_identities_and_valuation_bounds p m) :=
  Submodule.subset_span ⟨l, ne, rfl⟩
private theorem submodule_g_compl_2 (w : ZMod (p ^ (m + 1))) :
    IsCompl (.span _ {single_finsupp_probabilistic_independence_bounds 0 + w • single_finsupp_probabilistic_independence_bounds 1} : theta_function_properties_trace_identities_and_valuation_bounds p m) (hyp 1 0) := by
  have c : IsCompl (.span _ {single_finsupp_probabilistic_independence_bounds 0} : theta_function_properties_trace_identities_and_valuation_bounds p m) (hyp 1 0) := isCompl_span_singleton_hyp 1 0
  have h1 : w • single_finsupp_probabilistic_independence_bounds 1 ∈ (hyp 1 0 : theta_function_properties_trace_identities_and_valuation_bounds p m) := Submodule.smul_mem _ w (in_hyp_one one_ne_zero)
  refine ⟨Submodule.disjoint_def.2 fun _ boolean_component_weight hv' => ?_, codisjoint_iff.2 (top_unique ?_)⟩
  · obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 boolean_component_weight
    have := c.disjoint.le_bot ⟨Submodule.smul_mem _ a (Submodule.mem_span_singleton_self _),
      by simpa using Submodule.sub_mem _ hv' (Submodule.smul_mem _ a h1)⟩
    simp at this; simp [this]
  · rw [← c.sup_eq_top]
    refine sup_le ((Submodule.span_singleton_le_iff_mem _ _).2 ?_) le_sup_right
    have := Submodule.sub_mem _
      (Submodule.mem_sup_left (Submodule.mem_span_singleton_self (single_finsupp_probabilistic_independence_bounds 0 + w • single_finsupp_probabilistic_independence_bounds 1)))
      (Submodule.mem_sup_right (S := (.span _ {single_finsupp_probabilistic_independence_bounds 0 + w • single_finsupp_probabilistic_independence_bounds 1} : theta_function_properties_trace_identities_and_valuation_bounds p m)) h1)
    simpa using this
end integral_data

namespace quaternion_structure
variable (d : quaternion_structure ζ κ j E)
def lw_from_8 (β : σ) (z : ZMod (p ^ (j β + 1))) : filtration_pair W.M := ((d.b.X β).lift_additivity_formula z).map (d.b.theta_log_map β)
def lex_surjective (β : σ) : filtration_pair W.M := filtration_pair.map (d.b.theta_log_map β) ⟨_, _, coprime_special_subgroups (d.b.X β)⟩
structure cell_structure (C : measure_cell_structure (OpSubgroupStructure σ) (W.M.Sub Unit)) : Prop where
  cell_step_eq : ∀ β a, C.cell {ω | a ≤ (ω β).1} = (d.lw_from_8 β 0).up.step a
  cell_partition : ∀ β a, C.cell {ω | a ≤ -(ω β).1} = (d.lw_from_8 β 0).bounded_of_succ.step a
  cell_characterization : ∀ β a, C.cell {ω | a ≤ (ω β).2} = (d.lex_surjective β).up.step a
  cell_eq_step : ∀ β a, C.cell {ω | a ≤ -(ω β).2} = (d.lex_surjective β).bounded_of_succ.step a
  transitive_via : ∀ S, (∀ β, (d.lw_from_8 β 0).is_orthogonal_at_level S ∧ (d.lex_surjective β).is_orthogonal_at_level S) → C.is_orthogonal_at_level S

private abbrev Z (β : σ) (N : theta_function_properties_trace_identities_and_valuation_bounds p (j β)) : W.M.F := transported_element (d.b.theta_log_map β) ((d.b.X β).ζ N)

private theorem lift_up_of_zmod_element (β : σ) (w : ZMod (p ^ (j β + 1))) :
    (d.lw_from_8 β w).up = d.Z β (.span _ {single_finsupp_probabilistic_independence_bounds 0 + w • single_finsupp_probabilistic_independence_bounds 1}) := by
  change transported_element (d.b.theta_log_map β) ((d.b.X β).lift_additivity_formula w).up = _
  rw [equivariant_zeta_structure.up_lift_formula, succ_eq_span_singleton_module_map_teichmuller_3]
private theorem lift_up_of_zero (β : σ) : (d.lw_from_8 β 0).up = d.Z β (.span _ {single_finsupp_probabilistic_independence_bounds 0}) := by
  simp [lift_up_of_zmod_element]
private theorem down_of_mapped_generator (β : σ) (w : ZMod (p ^ (j β + 1))) : (d.lw_from_8 β w).bounded_of_succ = d.Z β (hyp 1 0) := rfl
private theorem up_equals_Z_span_v1 (β : σ) : (d.lex_surjective β).up = d.Z β (.span _ {single_finsupp_probabilistic_independence_bounds 1}) := by
  change transported_element (d.b.theta_log_map β) ((d.b.X β).ζ (height_inv_real_le_two (single_finsupp_probabilistic_independence_bounds 1) (j β + 1))) = _
  rw [succ_eq_span_singleton_module_map_teichmuller_3]
private theorem equals_Z_hyp (β : σ) : (d.lex_surjective β).bounded_of_succ = d.Z β (hyp 1 1) := rfl
private theorem Z_preserves_ordering {β : σ} {A A' N : theta_function_properties_trace_identities_and_valuation_bounds p (j β)} (o : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair ((d.b.X β).ζ A) ((d.b.X β).ζ A'))
    (h : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate ((d.b.X β).ζ A) ((d.b.X β).ζ A') ((d.b.X β).ζ N)) :
    step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (d.Z β A) (d.Z β A') (d.Z β N) := by
  refine ((finite_strict_complete_distance.map_preserves_relation_matroid_filtration_valuation _ _ o).bilinear_form_tau_equivalence _).2 ?_
  rw [finite_strict_complete_distance.map_preserves_distance_matroid_filtration_valuation, finite_strict_complete_distance.map_preserves_distance_matroid_filtration_valuation]
  exact (o.bilinear_form_tau_equivalence _).1 h
private theorem Z_cross_index_coprime {β β' : σ} (ne : β ≠ β') {A A' : theta_function_properties_trace_identities_and_valuation_bounds p (j β)} {N : theta_function_properties_trace_identities_and_valuation_bounds p (j β')}
    (hA : fg_or_eventually A) (hA' : fg_or_eventually A') (hN : fg_or_eventually N) (o : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (d.Z β A) (d.Z β A')) :
    step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (d.Z β A) (d.Z β A') (d.Z β' N) := by
  refine (o.bilinear_form_tau_equivalence _).2 ?_
  rw [hermitian_trace_form_symmetric, d.b.multidim_character_sum β β' A N ne hA hN, hermitian_trace_form_symmetric, d.b.multidim_character_sum β β' A' N ne hA' hN, add_zero]
private theorem coprime_cross_index {β β' : σ} (ne : β ≠ β') (w : ZMod (p ^ (j β + 1)))
    {N : theta_function_properties_trace_identities_and_valuation_bounds p (j β')} (hN : fg_or_eventually N) :
    (d.lw_from_8 β w).good_matrix_predicate (d.Z β' N) := by
  exact d.Z_cross_index_coprime ne (span_single_is_compl _) (hypotenuse_vector_generates_subspace 0) hN (d.lw_from_8 β w).weight_inverse_exists
private theorem same_index (β : σ) (w : ZMod (p ^ (j β + 1))) {N : theta_function_properties_trace_identities_and_valuation_bounds p (j β)} (hN : fg_or_eventually N)
    (e : N ≤ hyp 1 0 ∨ single_finsupp_probabilistic_independence_bounds 0 + w • single_finsupp_probabilistic_independence_bounds 1 ∈ N) : (d.lw_from_8 β w).good_matrix_predicate (d.Z β N) := by
  have c := submodule_g_compl_2 w
  have one_point_weighted_sum_probabilistic_independence_bounds := (d.b.X β).f_prime_additive.tozeta_modular_properties
  change step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (d.lw_from_8 β w).up (d.lw_from_8 β w).bounded_of_succ _
  rw [lift_up_of_zmod_element, down_of_mapped_generator]
  refine d.Z_preserves_ordering (one_point_weighted_sum_probabilistic_independence_bounds.weight_inverse_exists (span_single_is_compl _) (hypotenuse_vector_generates_subspace 0) c) ?_
  exact e.elim (fun e => one_point_weighted_sum_probabilistic_independence_bounds.zeta_triple_ordering_one (Submodule.fg_span_singleton _) (hyp_satisfies_property 1 0) c hN (.inr e))
    fun e => one_point_weighted_sum_probabilistic_independence_bounds.zeta_triple_ordering_two (Submodule.fg_span_singleton _) (hyp_satisfies_property 1 0) c hN
      (.inl ((Submodule.span_singleton_le_iff_mem _ _).2 e))
private theorem special_perm_commutes_with_product : step_function_structure_entropy_decomposition_determinant.pairwise_orthogonality (fun α : σ × Bool => d.Z α.1 (.span _ {single_finsupp_probabilistic_independence_bounds α.2.toNat}))
    fun α => d.Z α.1 (hyp 1 α.2.toNat) := by
  refine ⟨fun α => finite_strict_complete_distance.map_preserves_relation_matroid_filtration_valuation _ _ (((d.b.X α.1).f_prime_additive.tozeta_modular_properties.span_hyp_zeta_relation 1).weight_inverse_exists _),
    fun ⟨β, b⟩ ⟨β', b'⟩ => ?_⟩
  have k := (d.b.X β).f_prime_additive.tozeta_modular_properties.span_hyp_zeta_relation 1
  rcases eq_or_ne β β' with rfl | ne
  · exact ⟨d.Z_preserves_ordering (k.weight_inverse_exists b.toNat) (k.transitive_via _ b'.toNat).1,
      d.Z_preserves_ordering (k.weight_inverse_exists b.toNat) (k.transitive_via _ b'.toNat).2⟩
  · have o := finite_strict_complete_distance.map_preserves_relation_matroid_filtration_valuation (d.b.φ β) (d.b.theta_log_map β Unit) (k.weight_inverse_exists b.toNat)
    exact ⟨d.Z_cross_index_coprime ne (span_single_is_compl _) (hypotenuse_vector_generates_subspace _) (span_single_is_compl _) o,
      d.Z_cross_index_coprime ne (span_single_is_compl _) (hypotenuse_vector_generates_subspace _) (hypotenuse_vector_generates_subspace _) o⟩
theorem exists_C : ∃ C, d.cell_structure C := by
  obtain ⟨C₀, coord, transitive_via⟩ := d.special_perm_commutes_with_product.exists_C
  let π : (σ × Bool → ℝ) → OpSubgroupStructure σ := fun q β => (q (β, false), q (β, true))
  have hπ : Measurable π := measurable_pi_iff.2 fun β => by fun_prop
  refine ⟨C₀.preimage_2 π hπ, fun β a => ?_, fun β a => (coord (β, false) a).2, fun β a => ?_,
    fun β a => (coord (β, true) a).2, fun S hS E hE => transitive_via S (fun ⟨β, b⟩ => ?_) _ (hπ hE)⟩
  · rw [lift_up_of_zero]; exact (coord (β, false) a).1
  · rw [up_equals_Z_span_v1]; exact (coord (β, true) a).1
  · cases b
    exacts [by simpa [filtration_pair.is_orthogonal_at_level, lift_up_of_zero, down_of_mapped_generator] using (hS β).1,
      by simpa [filtration_pair.is_orthogonal_at_level, up_equals_Z_span_v1, equals_Z_hyp] using (hS β).2]
def C : measure_cell_structure (OpSubgroupStructure σ) (W.M.Sub Unit) := d.exists_C.choose
theorem d_is_finite_measure : d.cell_structure d.C := d.exists_C.choose_spec
include d in
theorem measurable_indicator_function (z : σ → ℤ) : proper_analytic_action_data fun ω α => shifted_basis z E α ω := by
  let e : (σ × Bool → ZMod (p ^ n)) ≃ _ :=
    { toFun := fun v α => if α.2 then v α else v α + z α.1 * v (α.1, true)
      invFun := fun v α => if α.2 then v α else v α - z α.1 * v (α.1, true)
      left_inv := fun v => funext fun ⟨β, b⟩ => by cases b <;> simp
      right_inv := fun v => funext fun ⟨β, b⟩ => by cases b <;> simp }
  have h : (fun ω α => shifted_basis z E α ω) = fun ω => e (fun α => E α ω) := by
    funext ω ⟨β, b⟩; cases b <;> simp [e, shifted_basis]
  rw [h]
  exact ⟨d.equiv_extension_preserves_injectivity.1.imp fun _ hI _ _ h => congrArg e (hI h), fun c => by
    simp only [Equiv.apply_eq_iff_eq_symm_apply]; exact d.equiv_extension_preserves_injectivity.2 _⟩
private theorem single_pair_evaluation (z : σ → ℤ) (β : σ) (b : Bool) {s t : σ → ℝ≥0}
    (e : ∀ α : σ × Bool, (if α.2 then t α.1 else s α.1) = if α = (β, b) then 1 else 0) :
    construct_M_F ζ j E z s t = ζ (fun _ : Unit => shifted_basis z E (β, b)) (Pi.single ((), ⟨j β, d.lt β⟩) 1) := by
  obtain ⟨_, _, hz⟩ := d.ex.zeta
  have hw : sparse_weight_function n j s t = Pi.single ((β, b), (⟨j β, d.lt β⟩ : Fin n)) 1 := by
    funext ⟨α, i⟩; simp only [sparse_weight_function, e]
    by_cases h : α = (β, b) <;> simp [Pi.single_apply, h, Fin.ext_iff]
  rw [construct_M_F_unfold, hw]
  refine (hz.sub (shifted_basis z E) ⟨fun _ : Unit => (β, b), fun _ _ _ => rfl⟩ _ (d.measurable_indicator_function z)
    fun q hq => ?_).trans ?_
  · rw [Pi.single_apply, if_neg]; rintro rfl; exact hq ⟨(), rfl⟩
  · congr 1; funext ⟨⟨⟩, i⟩; simp [Pi.single_apply]; exact if_congr (and_iff_right rfl) rfl rfl
theorem left_single_evaluation (z : σ → ℤ) (β : σ) : construct_M_F ζ j E z (Pi.single β 1) 0 = (d.lw_from_8 β (z β)).up := by
  have hr : truncated_composition_in_kernel p (j β + 1) ((z β : ℤ) : ZMod (p ^ n)) = ((z β : ℤ) : ZMod (p ^ (j β + 1))) := by
    rw [equals_cast_hom (d.lt β), map_intCast]
  rw [d.single_pair_evaluation z β false (s := Pi.single β 1) (t := 0) fun ⟨β', c⟩ => by
    cases c <;> simp [Pi.single_apply], lift_up_of_zmod_element, ← succ_eq_span_singleton_module_map_teichmuller_3, ← hr]
  exact (d.b.h_index_le_j β _ ⟨j β, d.lt β⟩ le_rfl).symm
theorem right_single_evaluation (z : σ → ℤ) (β : σ) : construct_M_F ζ j E z 0 (Pi.single β 1) = (d.lex_surjective β).up := by
  rw [d.single_pair_evaluation z β true (s := 0) (t := Pi.single β 1) fun ⟨β', c⟩ => by
    cases c <;> simp [Pi.single_apply]]
  exact (d.b.pair_element_is_X β ⟨j β, d.lt β⟩ le_rfl).symm
include d in
theorem additivity_in_s_and_t (z : σ → ℤ) (s t s' t' : σ → ℝ≥0) :
    construct_M_F ζ j E z (s + s') (t + t') = construct_M_F ζ j E z s t ⊞₂ construct_M_F ζ j E z s' t' := by
  obtain ⟨_, _, hz⟩ := d.ex.zeta
  simp only [construct_M_F_unfold]
  rw [← hz.add _ _ _ (d.measurable_indicator_function z)]
  congr 1
  funext q
  simp only [sparse_weight_function, Pi.add_apply]
  split_ifs <;> simp
include d in
private theorem homogeneity_in_s_and_t (z : σ → ℤ) (c : ℝ≥0) (s t : σ → ℝ≥0) :
    construct_M_F ζ j E z (c • s) (c • t) = c • construct_M_F ζ j E z s t := by
  obtain ⟨_, _, hz⟩ := d.ex.zeta
  simp only [construct_M_F_unfold]
  rw [← hz.smul _ _ _ (d.measurable_indicator_function z)]
  congr 1
  funext q
  simp only [sparse_weight_function, Pi.smul_apply]
  split_ifs <;> simp
private theorem characterization_by_base_cases (z : σ → ℤ) {P : (σ → ℝ≥0) → (σ → ℝ≥0) → W.M.F → Prop} (zero : P 0 0 0)
    (add : ∀ s t y s' t' y', P s t y → P s' t' y' → P (s + s') (t + t') (y ⊞₂ y'))
    (left : ∀ β c, P (Pi.single β c) 0 (c • (d.lw_from_8 β (z β)).up))
    (right : ∀ β c, P 0 (Pi.single β c) (c • (d.lex_surjective β).up)) (s t : σ → ℝ≥0) :
    P s t (construct_M_F ζ j E z s t) := by
  have h0 : construct_M_F ζ j E z 0 0 = 0 := by simpa using d.homogeneity_in_s_and_t z 0 0 0
  have k := Finset.sum_induction (s := Finset.univ)
    (fun β => (Pi.single β (s β), Pi.single β (t β)))
    (fun q => P q.1 q.2 (construct_M_F ζ j E z q.1 q.2))
    (fun a b ha hb => by simpa [d.additivity_in_s_and_t] using add _ _ _ _ _ _ ha hb) (by simpa [h0] using zero)
    fun β _ => by
      simpa [← Pi.single_smul', ← d.homogeneity_in_s_and_t, ← d.additivity_in_s_and_t, ← d.left_single_evaluation z β, ← d.right_single_evaluation z β]
        using add _ _ _ _ _ _ (left β (s β)) (right β (t β))
  simpa [Prod.fst_sum, Prod.snd_sum, Finset.univ_sum_single] using k
theorem implies_block_move_decomposition (β : σ) (w : ZMod (p ^ (j β + 1))) (z : σ → ℤ) {s t : σ → ℝ≥0} (hs : s β = 0) :
    (d.lw_from_8 β w).good_matrix_predicate (construct_M_F ζ j E z s t) := by
  have o := (d.lw_from_8 β w).weight_inverse_exists
  refine (o.bilinear_form_tau_equivalence _).2 (d.characterization_by_base_cases z
    (P := fun s t y => s β = 0 → normed_smul_metric_space.valid_params_probabilistic_independence_bounds (d.lw_from_8 β w).up (d.lw_from_8 β w).bounded_of_succ y)
    (fun _ => relation_at_zero _ _) (fun s t y s' t' y' h h' e => ?_) (fun β' c e => ?_)
    (fun β' c _ => .smul ?_ c) s t hs)
  · have e' : s β + s' β = 0 := e
    exact normed_smul_metric_space.valid_params_probabilistic_independence_bounds.box o (h (add_eq_zero.1 e').1) (h' (add_eq_zero.1 e').2)
  · rcases eq_or_ne β β' with rfl | ne
    · simp only [Pi.single_eq_same] at e; subst e; simpa using relation_at_zero _ _
    · exact .smul ((o.bilinear_form_tau_equivalence _).1 (d.coprime_cross_index ne w (span_single_is_compl _))) c
  · refine (o.bilinear_form_tau_equivalence _).1 ?_
    rw [up_equals_Z_span_v1]
    rcases eq_or_ne β β' with rfl | ne
    · exact d.same_index β w (span_single_is_compl _)
        (.inl ((Submodule.span_singleton_le_iff_mem _ _).2 (in_hyp_one one_ne_zero)))
    · exact d.coprime_cross_index ne w (span_single_is_compl _)
theorem distinct_coordinates_orthogonality {β β' : σ} (h : β ≠ β') (w w') :
    (d.lw_from_8 β w).good_matrix_predicate (d.lw_from_8 β' w').up ∧ (d.lw_from_8 β w).good_matrix_predicate (d.lw_from_8 β' w').bounded_of_succ := by
  rw [lift_up_of_zmod_element, down_of_mapped_generator]
  exact ⟨d.coprime_cross_index h w (span_single_is_compl _), d.coprime_cross_index h w (hypotenuse_vector_generates_subspace 0)⟩
private theorem exists_chain_coefficient_vector : ∃ f g : σ → Lp ℝ 2 d.C.ν, ∀ β,
    ((f β =ᵐ[d.C.ν] fun ω => (ω β).1) ∧ d.C.tag_of (f β) = (d.lw_from_8 β 0).up ∧
      d.C.tag_of (-f β) = (d.lw_from_8 β 0).bounded_of_succ) ∧
      (g β =ᵐ[d.C.ν] fun ω => (ω β).2) ∧ d.C.tag_of (g β) = (d.lex_surjective β).up ∧
      d.C.tag_of (-g β) = (d.lex_surjective β).bounded_of_succ := by
  have c := d.d_is_finite_measure
  choose f hf using fun β => measurable_filtration_measure.exists_lp_function_matching_cell_decomposition d.C
    ((measurable_pi_apply β).fst) fun a => ⟨c.cell_step_eq β a, c.cell_partition β a⟩
  choose g hg using fun β => measurable_filtration_measure.exists_lp_function_matching_cell_decomposition d.C
    ((measurable_pi_apply β).snd) fun a => ⟨c.cell_characterization β a, c.cell_eq_step β a⟩
  exact ⟨f, g, fun β => ⟨hf β, hg β⟩⟩
private theorem cell_of_threshold_set (β : σ) (a : ℝ) :
    d.C.cell {ω | a ≤ abs_ev ω β} = (d.Z β (.span _ {single_finsupp_probabilistic_independence_bounds 0} ⊔ .span _ {single_finsupp_probabilistic_independence_bounds 1})).step a ∧
      d.C.cell {ω | a ≤ -abs_ev ω β} = (d.Z β (hyp 1 0 ⊓ hyp 1 1)).step a := by
  obtain ⟨f, g, h⟩ := d.exists_chain_coefficient_vector
  obtain ⟨⟨hf, f1, f2⟩, hg, g1, g2⟩ := h β
  have disjoint_complement_and_subgroup : Disjoint (.span _ {single_finsupp_probabilistic_independence_bounds 0} : theta_function_properties_trace_identities_and_valuation_bounds p (j β)) (.span _ {single_finsupp_probabilistic_independence_bounds 1}) :=
    (isCompl_span_singleton_hyp 1 1).disjoint.symm.mono_left
      ((Submodule.span_singleton_le_iff_mem _ _).2 (in_hyp_one zero_ne_one))
  have e := (Lp.coeFn_add (f β) (g β)).trans (hf.add hg)
  have m : Measurable fun ω : OpSubgroupStructure σ => abs_ev ω β := (measurable_pi_apply β).comp measurable_real_valued_map
  refine ⟨(d.C.step_function_eq_cell_ae _ m e a).symm.trans ?_,
    (d.C.step_function_eq_cell_ae _ m.neg ((Lp.coeFn_neg _).trans e.neg) a).symm.trans ?_⟩
  · rw [d.C.lp_to_step_additive, f1, g1, lift_up_of_zero, up_equals_Z_span_v1, ← finite_strict_complete_distance.map_preserves_addition_matroid_filtration_valuation,
      (d.b.X β).f_prime_additive.zeta_disjoint_join (span_single_is_compl _) (span_single_is_compl _) disjoint_complement_and_subgroup]
  · rw [neg_add, d.C.lp_to_step_additive, f2, g2, down_of_mapped_generator, equals_Z_hyp, ← finite_strict_complete_distance.map_preserves_addition_matroid_filtration_valuation,
      (d.b.X β).f_prime_additive.zeta_codisjoint_meet (hypotenuse_vector_generates_subspace 0) (hypotenuse_vector_generates_subspace 1)
        ((isCompl_span_singleton_hyp 1 1).codisjoint.mono_left
          ((Submodule.span_singleton_le_iff_mem _ _).2 (in_hyp_one one_ne_zero)))]
theorem measurable_preimage_cell (β : σ) (w : ZMod (p ^ (j β + 1))) {F : Set (σ → ℝ)} (hF : MeasurableSet F) :
    (d.lw_from_8 β w).is_orthogonal_at_level (d.C.cell (abs_ev ⁻¹' F)) := by
  refine (d.lw_from_8 β w).weight_inverse_exists.measurable_set_from_relation.preimage_cell_measurable d.C measurable_real_valued_map (fun β' a => ?_)
    (fun β' a => ?_) hF <;> simp only [d.cell_of_threshold_set] <;> rcases eq_or_ne β β' with rfl | ne
  exacts [d.same_index β w ((span_single_is_compl _).height_sup_le_bounded_arithmetic_instances_3 (span_single_is_compl _)) (.inr
      (add_mem (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))
      (Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))))) a,
    d.coprime_cross_index ne w ((span_single_is_compl _).height_sup_le_bounded_arithmetic_instances_3 (span_single_is_compl _)) a,
    d.same_index β w ((hypotenuse_vector_generates_subspace 0).good_map_inter (hypotenuse_vector_generates_subspace 1)) (.inl inf_le_left) a,
    d.coprime_cross_index ne w ((hypotenuse_vector_generates_subspace 0).good_map_inter (hypotenuse_vector_generates_subspace 1)) a]
theorem step_of_zero_z_evaluation (s t : σ → ℝ≥0) (c : ℝ) :
    (construct_M_F ζ j E 0 s t).step c = d.C.cell {ω | c ≤ linear_combination_of_evaluations s t ω} := by
  obtain ⟨f, g, h⟩ := d.exists_chain_coefficient_vector
  obtain ⟨F, hF, e⟩ :=
    d.characterization_by_base_cases 0 (P := fun s t y => ∃ F : Lp ℝ 2 d.C.ν, F =ᵐ[d.C.ν] linear_combination_of_evaluations s t ∧ d.C.tag_of F = y)
      ⟨0, (Lp.coeFn_zero ..).trans (.of_forall fun ω => by simp [linear_combination_of_evaluations]), d.C.lp_to_step_zero⟩
      (fun s t y s' t' y' ⟨F, hF, e⟩ ⟨F', hF', e'⟩ => ⟨F + F', (Lp.coeFn_add F F').trans
        ((hF.add hF').trans (.of_forall fun ω => by
          simp only [linear_combination_of_evaluations, Pi.add_apply, NNReal.coe_add, add_mul, Finset.sum_add_distrib]; ring)),
        by rw [d.C.lp_to_step_additive, e, e']⟩)
      (fun β c => ⟨(c : ℝ) • f β, (Lp.coeFn_smul _ _).trans (((h β).1.1.const_smul _).trans
        (.of_forall fun ω => by
          rw [linear_combination_of_evaluations, Finset.sum_eq_single β (fun x _ ne => by simp [Pi.single_eq_of_ne ne]) (by simp)]
          simp)), by rw [d.C.embedding_preserves_scalar_mult, (h β).1.2.1]; simp⟩)
      (fun β c => ⟨(c : ℝ) • g β, (Lp.coeFn_smul _ _).trans (((h β).2.1.const_smul _).trans
        (.of_forall fun ω => by
          rw [linear_combination_of_evaluations, Finset.sum_eq_single β (fun x _ ne => by simp [Pi.single_eq_of_ne ne]) (by simp)]
          simp)), by rw [d.C.embedding_preserves_scalar_mult, (h β).2.2.1]⟩) s t
  rw [← e, d.C.step_function_eq_cell_ae F (measurable_pair_nnreal_function s t) hF c]
include d in
private theorem invariance_under_z_shift_when_s_le_t (z : σ → ℤ) (β : σ) (c : ℤ) {s t : σ → ℝ≥0} (h : s β ≤ t β) :
    construct_M_F ζ j E (z + Pi.single β c) s t = construct_M_F ζ j E z s t := by
  obtain ⟨_, _, hz⟩ := d.ex.zeta
  simp only [construct_M_F_unfold]
  convert hz.apply_equiv_x (shifted_basis z E) (sparse_weight_function n j s t) (β, false) (β, true) 1 c (by simp) isUnit_one
    (d.measurable_indicator_function z)
    (fun m => by
      unfold measure_minkowski_constructions.tag_of
      exact Finset.sum_le_sum fun i _ => by simp only [sparse_weight_function]; split_ifs <;> simp_all) using 2
  funext ⟨β', b⟩ ω
  rcases eq_or_ne β' β with rfl | ne
  · cases b <;> simp [shifted_basis] <;> ring
  · cases b <;> simp [shifted_basis, ne]
include d in
theorem span_implies (z : σ → ℤ) {s t : σ → ℝ≥0} (h : s ≤ t) : construct_M_F ζ j E z s t = construct_M_F ζ j E 0 s t := by
  have key : ∀ T : Finset σ, construct_M_F ζ j E (∑ β ∈ T, Pi.single β (z β)) s t = construct_M_F ζ j E 0 s t := by
    intro T
    induction T using Finset.induction_on with
    | empty => rw [Finset.sum_empty]
    | insert β T hβ ih => rw [Finset.sum_insert hβ, add_comm, d.invariance_under_z_shift_when_s_le_t _ β _ (h β), ih]
  simpa [Finset.univ_sum_single] using key Finset.univ
include d in
theorem move (z : σ → ℤ) : ∃ g : W.M.Sub Unit ≃o W.M.Sub Unit, (∀ S, theta_log_map (g S) = theta_log_map S) ∧
    ∀ s t c, g ((construct_M_F ζ j E 0 s t).step c) = (construct_M_F ζ j E z s t).step c := by
  obtain ⟨_, _, hz⟩ := d.ex.zeta
  have u0 := d.measurable_indicator_function 0
  have frobenius_good_unit_preserved := d.measurable_indicator_function z
  obtain ⟨g, hg⟩ := conj' u0.1 frobenius_good_unit_preserved.1 fun c => (u0.2 c).trans (frobenius_good_unit_preserved.2 c).symm
  let b : finite_strict_complete_distance.group_action_on_matroid (exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) W.M := ⟨W.act, W.log_bound_invariant⟩
  refine ⟨(group_to_order_iso_sub b g).1, (group_to_order_iso_sub b g).2, fun s t c => ?_⟩
  change (g • construct_M_F ζ j E 0 s t).step c = _
  have e : (fun α => loc_action g (shifted_basis 0 E α)) = shifted_basis z E :=
    funext fun α => funext fun ω => congrFun (congrFun hg ω) α
  rw [construct_M_F_unfold, construct_M_F_unfold, hz.r_equivariance_under_sl2z _ _ g u0, e]
end quaternion_structure

end entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup
