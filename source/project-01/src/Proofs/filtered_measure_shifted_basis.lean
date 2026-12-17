module

public import Proofs.measurable_band_sets
public import Proofs.witt_filtration_zeta_map
import Proofs.zeta_map_complementary_subgroups
import Proofs.cell_measurable_space
import Proofs.measurable_cell_lp2

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
set_option linter.unusedSectionVars false
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup
open finite_strict_complete_distance matroid_structure_entropy_decomposition_determinant_2
open normed_smul_metric_space entropy_decomposition_determinant.probabilistic_independence_bounds
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {n : ℕ} {ζ : measure_minkowski_constructions.greedy_basis_inductive W n} {κ : ℝ}
  {σ : Type} [Fintype σ] [DecidableEq σ] {j : σ → ℕ} {E : σ × Bool → product_finite_type → ZMod (p ^ n)}

def shifted_basis (z : σ → ℤ) (E : σ × Bool → product_finite_type → ZMod (p ^ n)) : σ × Bool → product_finite_type → ZMod (p ^ n)
  | (β, false) => E (β, false) + (z β : ZMod (p ^ n)) • E (β, true)
  | (β, true) => E (β, true)
def sparse_weight_function (n : ℕ) (j : σ → ℕ) (s t : σ → ℝ≥0) : (σ × Bool) × Fin n → ℝ≥0 := fun q =>
  if (q.2 : ℕ) = j q.1.1 then (if q.1.2 then t q.1.1 else s q.1.1) else 0
def filtered_measure (ζ : measure_minkowski_constructions.greedy_basis_inductive W n) (j : σ → ℕ) (E : σ × Bool → product_finite_type → ZMod (p ^ n)) (z : σ → ℤ) (s t : σ → ℝ≥0) : W.M.F :=
  ζ (shifted_basis z E) (sparse_weight_function n j s t)
private theorem filtered_measure_unfold (z : σ → ℤ) (s t : σ → ℝ≥0) : filtered_measure ζ j E z s t = ζ (shifted_basis z E) (sparse_weight_function n j s t) := rfl

structure enriched_data (ζ : measure_minkowski_constructions.greedy_basis_inductive W n) (κ : ℝ) (j : σ → ℕ) (E : σ × Bool → product_finite_type → ZMod (p ^ n)) where
  ex : compatible_shift_sequences ζ κ
  lt : ∀ β, j β < n
  bool_generator : proper_analytic_action_data fun ω α => E α ω
  b : multi_block_zeta_structure ζ κ j E

theorem zeta_evaluation_equality_at_shifted_root {m : ℕ} {Ω : finite_strict_complete_distance.{0} (alg_closure p)} (X : equivariant_zeta_structure m Ω κ) : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (X.ζ (linear_form_shift (single_finsupp_probabilistic_independence_bounds 1) (m + 1))) (X.ζ (hyp 1 1)) :=
  succ_eq_span_singleton_module_map_teichmuller_2 (p := p) (single_finsupp_probabilistic_independence_bounds 1) ▸ (X.f_is_additive.tozeta_modular_properties.zeta_span_hyperplane_monotone_sequence 1).H_dominates_image 1

section integral_data
variable {m : ℕ}
private theorem span_of_single_vector_is_subspace (v : localization_at_prime_derivation_existence_localization p m) : fg_or_eventually (.span _ {v} : cost_structure p m) := .inl (Submodule.fg_span_singleton v)
private theorem hypotenuse_vector_generates_subspace (l : ℕ) : fg_or_eventually (hyp 1 l : cost_structure p m) := .inr (hyp_preserves_fg 1 l)
private theorem in_hyp_one {l l' : ℕ} (ne : l ≠ l') : single_finsupp_probabilistic_independence_bounds l ∈ (hyp 1 l' : cost_structure p m) :=
  Submodule.subset_span ⟨l, ne, rfl⟩
private theorem span_compl_with_level_two (w : ZMod (p ^ (m + 1))) :
    IsCompl (.span _ {single_finsupp_probabilistic_independence_bounds 0 + w • single_finsupp_probabilistic_independence_bounds 1} : cost_structure p m) (hyp 1 0) := by
  obtain ⟨g, zero, off, -⟩ := exists_row_operation (1 : transfer_structure_congruence p m) w
  have equiv_centers : hyp g 0 = hyp 1 0 := congrArg (Submodule.span _) (Set.image_congr off)
  have := span_compl_hyp g 0
  rwa [zero, equiv_centers] at this
end integral_data

namespace enriched_data
variable (d : enriched_data ζ κ j E)
def mapped_generator (β : σ) (z : ZMod (p ^ (j β + 1))) : filtration_pair W.M := ((d.b.X β).half_module z).map (d.b.r_log_bound β)
def mapped_secondary_generator (β : σ) : filtration_pair W.M := filtration_pair.map (d.b.r_log_bound β) ⟨_, _, zeta_evaluation_equality_at_shifted_root (d.b.X β)⟩
structure cell_structure (C : measure_cell_structure (growth_parameters σ) (W.M.Sub Unit)) : Prop where
  cell_step_eq : ∀ β a, C.cell {ω | a ≤ (ω β).1} = (d.mapped_generator β 0).up.step a
  cell_partition : ∀ β a, C.cell {ω | a ≤ -(ω β).1} = (d.mapped_generator β 0).eval_composed_with_w_nonzero.step a
  cell_characterization : ∀ β a, C.cell {ω | a ≤ (ω β).2} = (d.mapped_secondary_generator β).up.step a
  cell_eq_step : ∀ β a, C.cell {ω | a ≤ -(ω β).2} = (d.mapped_secondary_generator β).eval_composed_with_w_nonzero.step a
  lift_preserves : ∀ S, (∀ β, (d.mapped_generator β 0).is_orthogonal_at_level S ∧ (d.mapped_secondary_generator β).is_orthogonal_at_level S) → C.is_orthogonal_at_level S

private abbrev Z (β : σ) (N : cost_structure p (j β)) : W.M.F := map_field_element (d.b.r_log_bound β) ((d.b.X β).ζ N)

private theorem up_of_mapped_generator (β : σ) (w : ZMod (p ^ (j β + 1))) :
    (d.mapped_generator β w).up = d.Z β (.span _ {single_finsupp_probabilistic_independence_bounds 0 + w • single_finsupp_probabilistic_independence_bounds 1}) := by
  rw [← succ_eq_span_singleton_module_map_teichmuller_2]
  exact congrArg (map_field_element (d.b.r_log_bound β)) ((d.b.X β).element_up_equals_zeta w)
private theorem up_of_mapped_generator_zero (β : σ) : (d.mapped_generator β 0).up = d.Z β (.span _ {single_finsupp_probabilistic_independence_bounds 0}) := by
  rw [up_of_mapped_generator, zero_smul, add_zero]
private theorem down_of_mapped_generator (β : σ) (w : ZMod (p ^ (j β + 1))) : (d.mapped_generator β w).eval_composed_with_w_nonzero = d.Z β (hyp 1 0) := rfl
private theorem up_of_secondary_generator (β : σ) : (d.mapped_secondary_generator β).up = d.Z β (.span _ {single_finsupp_probabilistic_independence_bounds 1}) := by
  rw [← succ_eq_span_singleton_module_map_teichmuller_2]
  rfl
private theorem down_of_secondary_generator (β : σ) : (d.mapped_secondary_generator β).eval_composed_with_w_nonzero = d.Z β (hyp 1 1) := rfl

private theorem orthogonality_preserved_under_Z {β : σ} {A A' N : cost_structure p (j β)} (o : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair ((d.b.X β).ζ A) ((d.b.X β).ζ A'))
    (h : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate ((d.b.X β).ζ A) ((d.b.X β).ζ A') ((d.b.X β).ζ N)) :
    step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (d.Z β A) (d.Z β A') (d.Z β N) := by
  refine ((finite_strict_complete_distance.isometry_preserves_relation_iff _ _ o).step_decomposition_iff _).2 ?_
  rw [finite_strict_complete_distance.isometry_preserves_distance_matroid_filtration_valuation, finite_strict_complete_distance.isometry_preserves_distance_matroid_filtration_valuation]
  exact (o.step_decomposition_iff _).1 h

private theorem cross_index_orthogonality {β β' : σ} (ne : β ≠ β') {A A' : cost_structure p (j β)} {N : cost_structure p (j β')} (hA : fg_or_eventually A)
    (hA' : fg_or_eventually A') (hN : fg_or_eventually N) (o : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (d.Z β A) (d.Z β A')) :
    step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (d.Z β A) (d.Z β A') (d.Z β' N) := by
  refine (o.step_decomposition_iff _).2 ?_
  rw [d.b.greedy_orthogonal_outside β' β N A ne.symm hN hA, d.b.greedy_orthogonal_outside β' β N A' ne.symm hN hA', add_zero]

private theorem mapped_generator_orthogonal_to_cross_Z {β β' : σ} (ne : β ≠ β') (w : ZMod (p ^ (j β + 1))) {N : cost_structure p (j β')} (hN : fg_or_eventually N) :
    (d.mapped_generator β w).good_matrix_predicate (d.Z β' N) := by
  have o := (d.mapped_generator β w).H_dominates_image
  rw [filtration_pair.good_matrix_predicate, up_of_mapped_generator, down_of_mapped_generator] at *
  exact d.cross_index_orthogonality ne (span_of_single_vector_is_subspace _) (hypotenuse_vector_generates_subspace 0) hN o

private theorem mapped_generator_orthogonal_to_same_Z (β : σ) (w : ZMod (p ^ (j β + 1))) {N : cost_structure p (j β)} (hN : fg_or_eventually N)
    (e : N ≤ hyp 1 0 ∨ single_finsupp_probabilistic_independence_bounds 0 + w • single_finsupp_probabilistic_independence_bounds 1 ∈ N) : (d.mapped_generator β w).good_matrix_predicate (d.Z β N) := by
  have f_is_additive := (d.b.X β).f_is_additive.tozeta_modular_properties
  have fg := Submodule.fg_span_singleton (R := ZMod (p ^ (j β + 1))) (single_finsupp_probabilistic_independence_bounds 0 + w • single_finsupp_probabilistic_independence_bounds 1 : localization_at_prime_derivation_existence_localization p (j β))
  rw [filtration_pair.good_matrix_predicate, up_of_mapped_generator, down_of_mapped_generator]
  refine d.orthogonality_preserved_under_Z (f_is_additive.H_dominates_image (.inl fg) (hypotenuse_vector_generates_subspace 0) (span_compl_with_level_two w)) ?_
  rcases e with e | e
  · exact f_is_additive.zeta_map_compl_le_sup fg (hyp_preserves_fg 1 0) (span_compl_with_level_two w) hN (.inr e)
  · exact f_is_additive.zeta_map_compl_dual fg (hyp_preserves_fg 1 0) (span_compl_with_level_two w) hN
      (.inl ((Submodule.span_singleton_le_iff_mem _ _).2 e))

private theorem independent_family_Z : step_function_structure_entropy_decomposition_determinant.pairwise_orthogonality (fun α : σ × Bool => d.Z α.1 (.span _ {single_finsupp_probabilistic_independence_bounds α.2.toNat}))
    fun α => d.Z α.1 (hyp 1 α.2.toNat) := by
  have frame := fun β => (d.b.X β).f_is_additive.tozeta_modular_properties.zeta_span_hyperplane_monotone_sequence 1
  have H_dominates_image := fun α : σ × Bool => finite_strict_complete_distance.isometry_preserves_relation_iff _ (d.b.r_log_bound α.1 Unit) ((frame α.1).H_dominates_image α.2.toNat)
  refine ⟨H_dominates_image, fun ⟨β, b⟩ ⟨β', b'⟩ => ?_⟩
  rcases eq_or_ne β β' with rfl | ne
  · exact ((frame β).lift_preserves b.toNat b'.toNat).imp (d.orthogonality_preserved_under_Z ((frame β).H_dominates_image _)) (d.orthogonality_preserved_under_Z ((frame β).H_dominates_image _))
  · exact ⟨d.cross_index_orthogonality ne (span_of_single_vector_is_subspace _) (hypotenuse_vector_generates_subspace _) (span_of_single_vector_is_subspace _) (H_dominates_image (β, b)),
      d.cross_index_orthogonality ne (span_of_single_vector_is_subspace _) (hypotenuse_vector_generates_subspace _) (hypotenuse_vector_generates_subspace _) (H_dominates_image (β, b))⟩

theorem pairing_extension : ∃ C, d.cell_structure C := by
  obtain ⟨C, coord, lift_preserves⟩ := d.independent_family_Z.pairing_extension
  let π : (σ × Bool → ℝ) → growth_parameters σ := fun x β => (x (β, false), x (β, true))
  have image_measurable_set : Measurable π := by fun_prop
  refine ⟨C.reindex_T π image_measurable_set, fun β a => ?_, fun β a => (coord (β, false) a).2, fun β a => ?_,
    fun β a => (coord (β, true) a).2, fun S hS E hE => lift_preserves S (fun ⟨β, b⟩ => ?_) _ (image_measurable_set hE)⟩
  · exact d.up_of_mapped_generator_zero β ▸ (coord (β, false) a).1
  · exact d.up_of_secondary_generator β ▸ (coord (β, true) a).1
  · have eval_with_bound := hS β
    rw [filtration_pair.is_orthogonal_at_level, filtration_pair.is_orthogonal_at_level, up_of_mapped_generator_zero, up_of_secondary_generator] at eval_with_bound
    cases b
    exacts [eval_with_bound.1, eval_with_bound.2]
def C : measure_cell_structure (growth_parameters σ) (W.M.Sub Unit) := d.pairing_extension.choose
theorem product_measure_property_witt_vector_measure : d.cell_structure d.C := d.pairing_extension.choose_spec

include d in
theorem eval_is_measurable_witt_vector_measure (z : σ → ℤ) : proper_analytic_action_data fun ω α => shifted_basis z E α ω := by
  let shear_map : (σ → ℤ) → (σ × Bool → ZMod (p ^ n)) → σ × Bool → ZMod (p ^ n) := fun z x α =>
    if α.2 then x α else x α + z α.1 * x (α.1, true)
  have inv : ∀ z z' x, z + z' = 0 → shear_map z (shear_map z' x) = x := fun z z' x e => funext fun ⟨β, b⟩ => by
    have : (z β : ZMod (p ^ n)) + z' β = 0 := by rw [← Int.cast_add, ← Pi.add_apply, e, Pi.zero_apply, Int.cast_zero]
    cases b
    · simp only [shear_map, Bool.false_eq_true, ite_false, ite_true]
      linear_combination x (β, true) * this
    · simp [shear_map]
  let e : (σ × Bool → ZMod (p ^ n)) ≃ (σ × Bool → ZMod (p ^ n)) :=
    ⟨shear_map z, shear_map (-z), fun x => inv _ _ x (neg_add_cancel z), fun x => inv _ _ x (add_neg_cancel z)⟩
  convert d.bool_generator.comp (equiv_preserves_independence_probabilistic_independence_bounds e) using 1
  ext ω ⟨β, b⟩
  cases b <;> simp [shifted_basis, e, shear_map]

private theorem single_point_indicator_reduction (z : σ → ℤ) (β : σ) (b : Bool) {s t : σ → ℝ≥0}
    (e : ∀ α : σ × Bool, (if α.2 then t α.1 else s α.1) = if α = (β, b) then 1 else 0) :
    filtered_measure ζ j E z s t = ζ (fun _ : Unit => shifted_basis z E (β, b)) (Pi.single ((), ⟨j β, d.lt β⟩) 1) := by
  obtain ⟨_, _, zeta⟩ := d.ex.zeta
  let i : Unit ↪ σ × Bool := ⟨fun _ => (β, b), fun _ _ _ => rfl⟩
  rw [filtered_measure_unfold, zeta.sub _ i _ (d.eval_is_measurable_witt_vector_measure z) fun q hq => ?_]
  · refine congrArg _ (funext fun ⟨⟨⟩, k⟩ => ?_)
    change sparse_weight_function n j s t ((β, b), k) = _
    rw [sparse_weight_function, e, ite_eq_left rfl]
    simp only [Pi.single_apply, Prod.mk.injEq, Fin.ext_iff, true_and]
  · have ne : q.1 ≠ (β, b) := fun h => hq ⟨(), h.symm⟩
    simp only [sparse_weight_function, e, ite_eq_right ne, ite_self]

theorem transform_single_left (z : σ → ℤ) (β : σ) : filtered_measure ζ j E z (Pi.single β 1) 0 = (d.mapped_generator β (z β)).up := by
  have line := d.b.h_index_le_j β (z β) ⟨j β, d.lt β⟩ le_rfl
  rw [cast_zmod_eq_cast_hom (d.lt β), map_intCast, succ_eq_span_singleton_module_map_teichmuller_2] at line
  rw [d.single_point_indicator_reduction z β false fun ⟨β', b⟩ => by cases b <;> simp [Pi.single_apply], up_of_mapped_generator]
  exact line.symm
theorem transform_single_right (z : σ → ℤ) (β : σ) : filtered_measure ζ j E z 0 (Pi.single β 1) = (d.mapped_secondary_generator β).up := by
  rw [d.single_point_indicator_reduction z β true fun ⟨β', b⟩ => by cases b <;> simp [Pi.single_apply]]
  exact (d.b.pair_element_is_X β ⟨j β, d.lt β⟩ le_rfl).symm
include d in
theorem transform_additive_witt_vector_measure (z : σ → ℤ) (s t s' t' : σ → ℝ≥0) :
    filtered_measure ζ j E z (s + s') (t + t') = filtered_measure ζ j E z s t ⊞₂ filtered_measure ζ j E z s' t' := by
  obtain ⟨_, _, zeta⟩ := d.ex.zeta
  rw [filtered_measure_unfold, filtered_measure_unfold, filtered_measure_unfold, ← zeta.add _ _ _ (d.eval_is_measurable_witt_vector_measure z)]
  refine congrArg _ (funext fun q => ?_)
  simp only [sparse_weight_function, Pi.add_apply]
  split_ifs <;> simp
include d in
private theorem transform_homogeneous (z : σ → ℤ) (c : ℝ≥0) (s t : σ → ℝ≥0) :
    filtered_measure ζ j E z (c • s) (c • t) = c • filtered_measure ζ j E z s t := by
  obtain ⟨_, _, zeta⟩ := d.ex.zeta
  rw [filtered_measure_unfold, filtered_measure_unfold, ← zeta.smul _ _ _ (d.eval_is_measurable_witt_vector_measure z)]
  refine congrArg _ (funext fun q => ?_)
  simp only [sparse_weight_function, Pi.smul_apply]
  split_ifs <;> simp

private theorem transform_uniqueness_by_induction (z : σ → ℤ) {P : (σ → ℝ≥0) → (σ → ℝ≥0) → W.M.F → Prop} (zero : P 0 0 0)
    (add : ∀ s t y s' t' y', P s t y → P s' t' y' → P (s + s') (t + t') (y ⊞₂ y'))
    (left : ∀ β c, P (Pi.single β c) 0 (c • (d.mapped_generator β (z β)).up))
    (right : ∀ β c, P 0 (Pi.single β c) (c • (d.mapped_secondary_generator β).up)) (s t : σ → ℝ≥0) : P s t (filtered_measure ζ j E z s t) := by
  have origin : filtered_measure ζ j E z 0 0 = 0 := by simpa using d.transform_homogeneous z 0 0 0
  have sum : ∀ s t s' t', P s t (filtered_measure ζ j E z s t) → P s' t' (filtered_measure ζ j E z s' t') →
      P (s + s') (t + t') (filtered_measure ζ j E z (s + s') (t + t')) := fun s t s' t' h h' =>
    d.transform_additive_witt_vector_measure z s t s' t' ▸ add _ _ _ _ _ _ h h'
  have left' : P s 0 (filtered_measure ζ j E z s 0) := by
    induction s using Pi.single_induction with
    | zero => rwa [origin]
    | add s s' h h' => simpa only [add_zero] using sum _ _ _ _ h h'
    | single β c =>
      have := left β c
      rwa [← d.transform_single_left z β, ← d.transform_homogeneous, _root_.smul_zero, ← Pi.single_smul, smul_eq_mul, mul_one] at this
  have right' : P 0 t (filtered_measure ζ j E z 0 t) := by
    induction t using Pi.single_induction with
    | zero => rwa [origin]
    | add t t' h h' => simpa only [add_zero] using sum _ _ _ _ h h'
    | single β c =>
      have := right β c
      rwa [← d.transform_single_right z β, ← d.transform_homogeneous, _root_.smul_zero, ← Pi.single_smul, smul_eq_mul, mul_one] at this
  simpa only [add_zero, zero_add] using sum _ _ _ _ left' right'

theorem transform_vanishes_when_s_zero (β : σ) (w : ZMod (p ^ (j β + 1))) (z : σ → ℤ) {s t : σ → ℝ≥0} (hs : s β = 0) :
    (d.mapped_generator β w).good_matrix_predicate (filtered_measure ζ j E z s t) := by
  have o := (d.mapped_generator β w).H_dominates_image
  refine d.transform_uniqueness_by_induction z (P := fun s _ y => s β = 0 → (d.mapped_generator β w).good_matrix_predicate y) (fun _ => o.mirror_const 0)
    (fun s _ _ s' _ _ h h' e => ?_) (fun β' c e => ?_) (fun β' c _ => o.mirror_smul_x ?_ c) s t hs
  · obtain ⟨e₁, e₂⟩ := add_eq_zero.1 e
    exact o.mirror_add (h e₁) (h' e₂)
  · rcases eq_or_ne β β' with rfl | ne
    · obtain rfl : c = 0 := by simpa using e
      rw [normed_smul_metric_space.zero_smul_eq_zero_normed_cone_structure_2]
      exact o.mirror_const 0
    · exact o.mirror_smul_x (d.up_of_mapped_generator β' _ ▸ d.mapped_generator_orthogonal_to_cross_Z ne w (span_of_single_vector_is_subspace _)) c
  · rw [up_of_secondary_generator]
    rcases eq_or_ne β β' with rfl | ne
    · exact d.mapped_generator_orthogonal_to_same_Z β w (span_of_single_vector_is_subspace _)
        (.inl ((Submodule.span_singleton_le_iff_mem _ _).2 (in_hyp_one one_ne_zero)))
    · exact d.mapped_generator_orthogonal_to_cross_Z ne w (span_of_single_vector_is_subspace _)
theorem distinct_coordinates_orthogonal {β β' : σ} (h : β ≠ β') (w w') :
    (d.mapped_generator β w).good_matrix_predicate (d.mapped_generator β' w').up ∧ (d.mapped_generator β w).good_matrix_predicate (d.mapped_generator β' w').eval_composed_with_w_nonzero :=
  ⟨d.up_of_mapped_generator β' w' ▸ d.mapped_generator_orthogonal_to_cross_Z h w (span_of_single_vector_is_subspace _), d.mapped_generator_orthogonal_to_cross_Z h w (hypotenuse_vector_generates_subspace 0)⟩

private theorem exists_set_with_prescribed_sizes : ∃ f g : σ → Lp ℝ 2 d.C.ν, ∀ β,
    ((f β =ᵐ[d.C.ν] fun ω => (ω β).1) ∧ d.C.tag_of (f β) = (d.mapped_generator β 0).up ∧ d.C.tag_of (-f β) = (d.mapped_generator β 0).eval_composed_with_w_nonzero) ∧
      (g β =ᵐ[d.C.ν] fun ω => (ω β).2) ∧ d.C.tag_of (g β) = (d.mapped_secondary_generator β).up ∧ d.C.tag_of (-g β) = (d.mapped_secondary_generator β).eval_composed_with_w_nonzero := by
  choose f hf using fun β => measurable_filtration_measure.exists_Lp2_function_matching_cells d.C (g := fun ω => (ω β).1) (by fun_prop)
    fun a => ⟨d.product_measure_property_witt_vector_measure.cell_step_eq β a, d.product_measure_property_witt_vector_measure.cell_partition β a⟩
  choose g hg using fun β => measurable_filtration_measure.exists_Lp2_function_matching_cells d.C (g := fun ω => (ω β).2) (by fun_prop)
    fun a => ⟨d.product_measure_property_witt_vector_measure.cell_characterization β a, d.product_measure_property_witt_vector_measure.cell_eq_step β a⟩
  exact ⟨f, g, fun β => ⟨hf β, hg β⟩⟩

private theorem cell_of_halfspace (β : σ) (a : ℝ) :
    d.C.cell {ω | a ≤ second_projection_is_family ω β} = (d.Z β (.span _ {single_finsupp_probabilistic_independence_bounds 0} ⊔ .span _ {single_finsupp_probabilistic_independence_bounds 1})).step a ∧
      d.C.cell {ω | a ≤ -second_projection_is_family ω β} = (d.Z β (hyp 1 0 ⊓ hyp 1 1)).step a := by
  obtain ⟨f, g, h⟩ := d.exists_set_with_prescribed_sizes
  obtain ⟨⟨integer_valued_index_function, cross_product_pair_polynomial_degree_height_tower, fd⟩, eg, unit_determinant_in_group, gt_implies_trivial_gt⟩ := h β
  have f_is_additive := (d.b.X β).f_is_additive.tozeta_modular_properties
  have image_measurable_set : Measurable fun ω : growth_parameters σ => second_projection_is_family ω β := (measurable_pi_apply β).comp measurable_unitary_approximation_setup
  have e : ⇑(f β + g β) =ᵐ[d.C.ν] fun ω => second_projection_is_family ω β := (Lp.coeFn_add _ _).trans (integer_valued_index_function.add eg)
  have le : (.span _ {single_finsupp_probabilistic_independence_bounds 1} : cost_structure p (j β)) ≤ hyp 1 0 :=
    (Submodule.span_singleton_le_iff_mem _ _).2 (in_hyp_one one_ne_zero)
  have le' : (.span _ {single_finsupp_probabilistic_independence_bounds 0} : cost_structure p (j β)) ≤ hyp 1 1 :=
    (Submodule.span_singleton_le_iff_mem _ _).2 (in_hyp_one zero_ne_one)
  constructor
  · rw [← d.C.to_stepFunction_ae_eq _ image_measurable_set e, d.C.to_stepFunction_add, cross_product_pair_polynomial_degree_height_tower, unit_determinant_in_group, up_of_mapped_generator_zero, up_of_secondary_generator, ← finite_strict_complete_distance.isometry_preserves_addition_matroid_filtration_valuation,
      f_is_additive.zeta_map_disjoint_add (span_of_single_vector_is_subspace (single_finsupp_probabilistic_independence_bounds 0)) (span_of_single_vector_is_subspace _) ((span_compl_hyp 1 0).disjoint.mono_right le)]
  · rw [← d.C.to_stepFunction_ae_eq _ image_measurable_set.fun_neg ((Lp.coeFn_neg _).trans e.neg), neg_add, d.C.to_stepFunction_add, fd, gt_implies_trivial_gt, down_of_mapped_generator, down_of_secondary_generator,
      ← finite_strict_complete_distance.isometry_preserves_addition_matroid_filtration_valuation, f_is_additive.zeta_map_codisjoint_add (hypotenuse_vector_generates_subspace 0) (hypotenuse_vector_generates_subspace 1)
        ((span_compl_hyp 1 0).codisjoint.symm.mono_right le')]

theorem cell_of_measurable_set_orthogonality (β : σ) (w : ZMod (p ^ (j β + 1))) {F : Set (σ → ℝ)} (hF : MeasurableSet F) :
    (d.mapped_generator β w).is_orthogonal_at_level (d.C.cell (second_projection_is_family ⁻¹' F)) := by
  have half_module : ∀ β', fg_or_eventually (.span _ {single_finsupp_probabilistic_independence_bounds 0} ⊔ .span _ {single_finsupp_probabilistic_independence_bounds 1} : cost_structure p (j β')) := fun _ => (span_of_single_vector_is_subspace _).sup_2 (span_of_single_vector_is_subspace _)
  have epsilon_index : ∀ β', fg_or_eventually (hyp 1 0 ⊓ hyp 1 1 : cost_structure p (j β')) := fun _ => (hypotenuse_vector_generates_subspace 0).combine_x (hypotenuse_vector_generates_subspace 1)
  refine (d.mapped_generator β w).H_dominates_image.measurable_set_nonempty_entropy_decomposition_determinant.preimage_cell_membership d.C measurable_unitary_approximation_setup (fun β' a => ?_) (fun β' a => ?_) hF
  · rw [(d.cell_of_halfspace β' a).1]
    rcases eq_or_ne β β' with rfl | ne
    · exact d.mapped_generator_orthogonal_to_same_Z β w (half_module β) (.inr (Submodule.add_mem_sup (Submodule.mem_span_singleton_self _)
        (Submodule.smul_mem _ w (Submodule.mem_span_singleton_self _)))) a
    · exact d.mapped_generator_orthogonal_to_cross_Z ne w (half_module β') a
  · rw [(d.cell_of_halfspace β' a).2]
    rcases eq_or_ne β β' with rfl | ne
    · exact d.mapped_generator_orthogonal_to_same_Z β w (epsilon_index β) (.inl inf_le_left) a
    · exact d.mapped_generator_orthogonal_to_cross_Z ne w (epsilon_index β') a
theorem step_of_transform_equals_cell (s t : σ → ℝ≥0) (c : ℝ) : (filtered_measure ζ j E 0 s t).step c = d.C.cell {ω | c ≤ linear_map_preserves_reduction s t ω} := by
  obtain ⟨f, g, h⟩ := d.exists_set_with_prescribed_sizes
  have level : ∃ u : Lp ℝ 2 d.C.ν, u =ᵐ[d.C.ν] linear_map_preserves_reduction s t ∧ d.C.tag_of u = filtered_measure ζ j E 0 s t := by
    refine d.transform_uniqueness_by_induction 0 (P := fun s t y => ∃ u : Lp ℝ 2 d.C.ν, u =ᵐ[d.C.ν] linear_map_preserves_reduction s t ∧ d.C.tag_of u = y)
      ⟨0, (Lp.coeFn_zero ..).trans (.of_forall fun ω => by simp [linear_map_preserves_reduction]), d.C.to_stepFunction_zero⟩ ?_ (fun β c => ?_)
      (fun β c => ?_) s t
    · rintro s t _ s' t' _ ⟨u, exists_derivative_operator, rfl⟩ ⟨u', derivative_witness, rfl⟩
      refine ⟨u + u', ((Lp.coeFn_add _ _).trans (exists_derivative_operator.add derivative_witness)).trans (.of_forall fun ω => ?_), d.C.to_stepFunction_add u u'⟩
      simp only [linear_map_preserves_reduction, Pi.add_apply, NNReal.coe_add, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun β _ => by ring
    · refine ⟨(c : ℝ) • f β, ?_, by rw [d.C.to_stepFunction_smul, (h β).1.2.1, Pi.zero_apply, Int.cast_zero]⟩
      filter_upwards [Lp.coeFn_smul (c : ℝ) (f β), (h β).1.1] with ω e e'
      simp [e, e', linear_map_preserves_reduction, Pi.single_apply, apply_ite NNReal.toReal]
    · refine ⟨(c : ℝ) • g β, ?_, by rw [d.C.to_stepFunction_smul, (h β).2.2.1]⟩
      filter_upwards [Lp.coeFn_smul (c : ℝ) (g β), (h β).2.1] with ω e e'
      simp [e, e', linear_map_preserves_reduction, Pi.single_apply, apply_ite NNReal.toReal]
  obtain ⟨u, exists_derivative_operator, hu⟩ := level
  rw [← hu, d.C.to_stepFunction_ae_eq u (measurable_pair_of_nnreal_functions s t) exists_derivative_operator]

include d in
private theorem transform_invariant_under_shift (z : σ → ℤ) (β : σ) (c : ℤ) {s t : σ → ℝ≥0} (h : s β ≤ t β) :
    filtered_measure ζ j E (z + Pi.single β c) s t = filtered_measure ζ j E z s t := by
  obtain ⟨_, _, zeta⟩ := d.ex.zeta
  rw [filtered_measure_unfold, filtered_measure_unfold, ← zeta.shear_map (shifted_basis z E) _ (β, false) (β, true) 1 c (by simp) isUnit_one (d.eval_is_measurable_witt_vector_measure z) fun m => ?_]
  · refine congrArg (ζ · _) (funext fun ⟨β', b⟩ => funext fun ω => ?_)
    cases b
    · rcases eq_or_ne β' β with rfl | ne
      · simp [shifted_basis, add_mul, add_assoc]
      · simp [shifted_basis, ne]
    · simp [shifted_basis]
  · refine Finset.sum_le_sum fun i _ => ?_
    simp only [sparse_weight_function, Bool.false_eq_true, ite_false, ite_true]
    split_ifs
    exacts [h, le_rfl, le_rfl]
include d in
theorem holds_operator_norm_indicator_properties (z : σ → ℤ) {s t : σ → ℝ≥0} (h : s ≤ t) : filtered_measure ζ j E z s t = filtered_measure ζ j E 0 s t := by
  have shift : ∀ z', filtered_measure ζ j E (z' + z) s t = filtered_measure ζ j E z' s t := by
    induction z using Pi.single_induction with
    | zero => simp
    | add z₁ z₂ h₁ h₂ => exact fun z' => by rw [← add_assoc, h₂, h₁]
    | single β c => exact fun z' => d.transform_invariant_under_shift z' β c (h β)
  simpa using shift 0
include d in
theorem move (z : σ → ℤ) : ∃ g : W.M.Sub Unit ≃o W.M.Sub Unit, (∀ S, r_log_bound (g S) = r_log_bound S) ∧
    ∀ s t c, g ((filtered_measure ζ j E 0 s t).step c) = (filtered_measure ζ j E z s t).step c := by
  obtain ⟨_, _, zeta⟩ := d.ex.zeta
  obtain ⟨g, hg⟩ := conj' (d.eval_is_measurable_witt_vector_measure 0).1 (d.eval_is_measurable_witt_vector_measure z).1 (independent_family_measure.sigma_finite_independence_unique (d.eval_is_measurable_witt_vector_measure 0) (d.eval_is_measurable_witt_vector_measure z))
  have frame : (fun α => loc_rename g (shifted_basis 0 E α)) = shifted_basis z E := funext fun α => funext fun ω => congrFun (congrFun hg ω) α
  refine ⟨(group_to_order_iso_hom ⟨W.act, W.log_bound_invariant⟩ g).1, W.log_bound_invariant g Unit, fun s t c => ?_⟩
  rw [filtered_measure_unfold, filtered_measure_unfold, ← frame, ← zeta.r_equivariance_under_sl2z _ _ g (d.eval_is_measurable_witt_vector_measure 0)]
  rfl
end enriched_data

end entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup
