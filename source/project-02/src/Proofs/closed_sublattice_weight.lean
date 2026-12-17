module

public import Proofs.empty_module_placeholder_4
public import Proofs.submodule_pow_relations
public import Proofs.isometric_lattice_embedding

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace entropy_decomposition_determinant
namespace closed_sub_lattice_presentation
open matroid_structure_entropy_decomposition_determinant_2 matroid_structure_entropy_decomposition_determinant_2.Sub ring_like_structure_on_relation
variable {T : ring_like_structure_on_relation} {ι κ : Type} [Fintype ι] [Fintype κ] {S S' : T.Sub ι}

theorem relation_finite_under_power (hS : S ∈ T.C ι) (φ : ℝ) : T.rel S (T.power_2 φ (T.o.pow ι)) ≠ ∞ :=
  ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨rel_c_pow_finite hS, (T.fin _ (eval_of_le_member_in_le φ (T.T_o_in_C_unit ι))).2⟩)
    (T.rel_triangle_inequality_modular_lattice_metric_3 _ _ _)

theorem monotone_in_subset (hS' : S' ∈ T.C ι) (h : S ≤ S') (φ : ℝ) : T.cross_rel S φ ≤ T.cross_rel S' φ :=
  ENNReal.toReal_mono (relation_finite_under_power hS' φ) (T.rel_mono_left_modular_lattice_metric_2 h _)

theorem volume_monotone (hS' : S' ∈ T.C ι) (h : S ≤ S') : T.rank_in_subset S ≤ T.rank_in_subset S' := monotone_in_subset hS' h 1

theorem closure_of_valid_set_is_self (hS : T.approximation_data_structure_dual_basis_and_approximation S) : T.saturation_2 S = S :=
  le_antisymm (projection_le_any hS.1 hS le_rfl) (projection_properties_shift_lift_convexity hS.1 hS.2.1).2.1

theorem map_le_o_pow (t : Matrix κ ι ℤ) (h : S ≤ T.o.pow ι) : S.map t ≤ T.o.pow κ :=
  (sub_map_mono t h).trans (sub_pow_map_le t T.o)

theorem weight_triangle_inequality_closed_sub_lattice_presentation (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) (φ : ℝ) :
    T.cross_rel S φ ≤ (T.rel S (T.shift_join φ S')).toReal + T.cross_rel S' φ := by
  have h := T.rel_triangle_inequality_modular_lattice_metric_3 S (T.shift_join φ S') (T.power_2 φ (T.o.pow ι))
  rw [shift_join, T.rel_sup_right] at h
  have fin : T.rel S (T.shift_join φ S') ≠ ∞ :=
    ne_top_of_le_ne_top (relation_finite_under_power hS φ) (T.rel_antimono_right S le_sup_right)
  rw [cross_rel, cross_rel, ← ENNReal.toReal_add fin (relation_finite_under_power hS' φ)]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨fin, relation_finite_under_power hS' φ⟩) h

theorem limit_preserves_properties {α : Type} {l : Filter α} [l.NeBot] {A : α → T.Sub ι} (hA : ∀ x, T.approximation_data_structure_dual_basis_and_approximation (A x))
    (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) (h : ∀ φ, Tendsto (fun x => T.cross_rel (A x) φ) l (𝓝 (T.cross_rel S φ))) :
    T.approximation_data_structure_dual_basis_and_approximation S ∧ Tendsto (fun x => T.rank_in_subset (A x)) l (𝓝 (T.rank_in_subset S)) := by
  refine ⟨(linear_iff_weight_is_linear hS ho).2 fun φ hφ => tendsto_nhds_unique (h φ) ?_, h 1⟩
  exact ((h 1).const_mul φ).congr fun x => ((linear_iff_weight_is_linear (hA x).1 (hA x).2.1).1 (hA x) φ hφ).symm

theorem monotone_seq_has_sup_closed_sub_lattice_presentation {A : ℕ → T.Sub ι} (hA : ∀ n, T.approximation_data_structure_dual_basis_and_approximation (A n)) (mono : Monotone A) :
    ∃ S, T.approximation_data_structure_dual_basis_and_approximation S ∧ (∀ n, A n ≤ S) ∧ Tendsto (fun n => T.rank_in_subset (A n)) atTop (𝓝 (T.rank_in_subset S)) := by
  obtain ⟨⟨hS, le, lub⟩, lim⟩ := monotone_bounded_family_converges_to_sup (A := fun t : ℝ≥0 => A ⌊t⌋₊) (fun _ => (hA _).1)
    (mono.comp Nat.floor_mono) pow_in_class fun _ => (hA _).2.1
  set S := T.choose_largest_satisfying_sub (Set.range fun t : ℝ≥0 => A ⌊t⌋₊)
  have le' : ∀ n, A n ≤ S := fun n => le _ ⟨n, by simp⟩
  have ho : S ≤ T.o.pow ι := lub _ pow_in_class (by rintro _ ⟨t, rfl⟩; exact (hA _).2.1)
  refine (fun h => ⟨S, h.1, le', h.2⟩) (limit_preserves_properties hA hS ho fun φ => ?_)
  have lim' : Tendsto (fun n => (T.rel S (T.shift_join φ (A n))).toReal) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ((lim φ).comp tendsto_natCast_atTop_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using lim'.const_sub (T.cross_rel S φ)) tendsto_const_nhds
    (fun n => ?_) fun n => monotone_in_subset hS (le' n) φ
  exact sub_le_iff_le_add'.2 (weight_triangle_inequality_closed_sub_lattice_presentation hS (hA n).1 φ)

theorem antitone_seq_has_inf_closed_sub_lattice_presentation {A : ℕ → T.Sub ι} (hA : ∀ n, T.approximation_data_structure_dual_basis_and_approximation (A n)) (anti : Antitone A) :
    ∃ S, T.approximation_data_structure_dual_basis_and_approximation S ∧ (∀ n, S ≤ A n) ∧ Tendsto (fun n => T.rank_in_subset (A n)) atTop (𝓝 (T.rank_in_subset S)) := by
  obtain ⟨⟨hS, le, -⟩, lim⟩ := antitone_family_converges_to_sup (A := fun t : ℝ => A ⌊t⌋₊) (fun _ => (hA _).1)
    (anti.comp_monotone Nat.floor_mono)
  set S := T.sup_of_set_or_bot (Set.range fun t : ℝ => A ⌊t⌋₊)
  have le' : ∀ n, S ≤ A n := fun n => le _ ⟨n, by simp⟩
  refine (fun h => ⟨S, h.1, le', h.2⟩) (limit_preserves_properties hA hS ((le' 0).trans (hA 0).2.1) fun φ => ?_)
  have lim' : Tendsto (fun n => (T.rel (A n) (T.shift_join φ S)).toReal) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ((lim φ).comp tendsto_natCast_atTop_atTop)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (by simpa using lim'.add_const (T.cross_rel S φ))
    (fun n => monotone_in_subset (hA n).1 (le' n) φ) fun n => weight_triangle_inequality_closed_sub_lattice_presentation (hA n).1 hS φ

variable (T ι) in
def closed_sub : Type := {S : T.Sub ι // T.approximation_data_structure_dual_basis_and_approximation S}

def mk_closed_sub (S : T.Sub ι) (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) : closed_sub T ι := ⟨T.saturation_2 S, (projection_properties_shift_lift_convexity hS ho).1⟩

instance : SemilatticeInf (closed_sub T ι) := Subtype.semilatticeInf fun _ _ => approximation_data_structure_dual_basis_and_approximation.combine_2

theorem mk_closed_sub_le (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) : S ≤ (mk_closed_sub S hS ho).1 := (projection_properties_shift_lift_convexity hS ho).2.1

instance : Lattice (closed_sub T ι) where
  sup X Y := mk_closed_sub (X.1 ⊔ Y.1) ((T.C ι).sup_mem X.2.1 Y.2.1) (sup_le X.2.2.1 Y.2.2.1)
  le_sup_left _ _ := le_sup_left.trans (mk_closed_sub_le _ _)
  le_sup_right _ _ := le_sup_right.trans (mk_closed_sub_le _ _)
  sup_le X Y Z h h' := projection_le_any ((T.C ι).sup_mem X.2.1 Y.2.1) Z.2 (sup_le h h')
  __ := (inferInstance : SemilatticeInf (closed_sub T ι))

theorem rank_modular_law_complete_lattice_valuation_rank (X Y : closed_sub T ι) : T.rank_in_subset (X ⊔ Y).1 + T.rank_in_subset (X ⊓ Y).1 = T.rank_in_subset X.1 + T.rank_in_subset Y.1 := by
  have e := measure_inclusion_exclusion X.2.1 X.2.2.1 Y.2.1 Y.2.2.1
  rwa [closure_of_valid_set_is_self X.2, closure_of_valid_set_is_self Y.2, closure_of_valid_set_is_self (X.2.combine_2 Y.2)] at e

theorem rank_strict_mono_closed_sub_lattice_presentation : StrictMono fun X : closed_sub T ι => T.rank_in_subset X.1 := fun X Y h =>
  lt_of_not_ge fun h' => h.ne (Subtype.ext (X.2.coatom_maximality Y.2 h.le h'))

instance : valued_lattice (closed_sub T ι) where
  val X := T.rank_in_subset X.1
  val_add_lattice := rank_modular_law_complete_lattice_valuation_rank
  strict := rank_strict_mono_closed_sub_lattice_presentation
  up A h _ := (monotone_seq_has_sup_closed_sub_lattice_presentation (fun n => (A n).2) h).elim fun S hS => ⟨⟨S, hS.1⟩, hS.2⟩
  down A h _ := (antitone_seq_has_inf_closed_sub_lattice_presentation (fun n => (A n).2) h).elim fun S hS => ⟨⟨S, hS.1⟩, hS.2⟩

def map_closed_sub (t : Matrix κ ι ℤ) (X : closed_sub T ι) : closed_sub T κ :=
  mk_closed_sub (X.1.map t) (T.map_preserves t _ X.2.1) (map_le_o_pow t X.2.2.1)

theorem monotone_of_matrix_map (t : Matrix κ ι ℤ) : Monotone (map_closed_sub (T := T) t) := fun X Y h =>
  projection_le_any (T.map_preserves t _ X.2.1) (map_closed_sub t Y).2 ((sub_map_mono t h).trans (mk_closed_sub_le _ _))

theorem measure_decomposition_under_map (hS : T.approximation_data_structure_dual_basis_and_approximation S) (t : Matrix κ ι ℤ) :
    T.rank_in_subset S = T.rank_in_subset (T.saturation_2 (S.map t)) + T.rank_in_subset (S ⊓ reindex_T t ⊥) := by
  have e := measure_decomposition_via_map t hS.1 hS.2.1
  rwa [closure_of_valid_set_is_self hS, closure_of_valid_set_is_self (hS.inf_map_2 t bot_is_linear_with_zero.1)] at e

theorem distance_nonexpanding_under_map (t : Matrix κ ι ℤ) (X Y : closed_sub T ι) : valued_lattice.join_meet_val_diff (map_closed_sub t X) (map_closed_sub t Y) ≤ valued_lattice.join_meet_val_diff X Y := by
  refine valued_lattice.monotone_valuation_difference_bound (monotone_of_matrix_map t) (fun X Y h => ?_) X Y
  have h' : T.rank_in_subset (Y.1 ⊓ reindex_T t ⊥) ≤ T.rank_in_subset (X.1 ⊓ reindex_T t ⊥) :=
    volume_monotone (X.2.inf_map_2 t bot_is_linear_with_zero.1).1 (inf_le_inf_right _ h)
  change T.rank_in_subset (T.saturation_2 (X.1.map t)) - T.rank_in_subset (T.saturation_2 (Y.1.map t)) ≤ T.rank_in_subset X.1 - T.rank_in_subset Y.1
  linarith [measure_decomposition_under_map X.2 t, measure_decomposition_under_map Y.2 t]

end closed_sub_lattice_presentation
end entropy_decomposition_determinant
