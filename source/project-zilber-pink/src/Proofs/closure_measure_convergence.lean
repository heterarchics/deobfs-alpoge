module
public import Proofs.empty_module_placeholder_4
public import Proofs.pow_submodule_relation
public import Proofs.lipschitz_valuation_extension

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace entropy_decomposition_determinant
namespace closed_sub_lattice_presentation
open matroid_structure_entropy_decomposition_determinant_4 matroid_structure_entropy_decomposition_determinant_4.Sub ring_like_structure_on_relation
variable {T : ring_like_structure_on_relation} {ι κ : Type} [Fintype ι] [Fintype κ] {S S' : T.Sub ι}

theorem rel_finite_for_pow_element (hS : S ∈ T.C ι) (φ : ℝ) : T.rel S (T.nat_poly_bound_growth_bound_predicates φ (T.o.pow ι)) ≠ ∞ :=
  ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨rel_ne_infinity_submodule_lattice_lift hS, (le_iff_rel_pow_ne_infinity (T.power_in_span φ _ pow_in_class)).1 (eval_of_le_member_in_le φ
    ((le_iff_rel_pow_ne_infinity pow_in_class).2 (by rw [T.rel_self_zero_ultrafilter_limit_completeness]; exact ENNReal.zero_ne_top)))⟩) (T.rel_triangle_ineq S (T.o.pow ι) _)

theorem monotone_in_subset (hS' : S' ∈ T.C ι) (h : S ≤ S') (φ : ℝ) : T.cross_rel S φ ≤ T.cross_rel S' φ :=
  ENNReal.toReal_mono (rel_finite_for_pow_element hS' φ) (T.rel_mono_left_modular_lattice_metric_3 h _)

theorem rank_monotone_in_sub (hS' : S' ∈ T.C ι) (h : S ≤ S') : T.rank_in_subset S ≤ T.rank_in_subset S' := monotone_in_subset hS' h 1

theorem orbit_stabilizer_invariance_iff (hS : T.is_admissible_sub S) : T.theta_image_set S = S := le_antisymm (extreme_closure_le hS.1 hS le_rfl) (extreme_closure_properties hS.1 hS.2.1).2.1

theorem map_le_o_pow (t : Matrix κ ι ℤ) (h : S ≤ T.o.pow ι) : S.map t ≤ T.o.pow κ :=
  (sub_map_mono t h).trans (pow_map_le_pow_interval_module_maps t _)

theorem reduction_distance_bound_distance_integral_bounds (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) (φ : ℝ) :
    T.cross_rel S φ ≤ (T.rel S (T.holds_for_small_eta φ S')).toReal + T.cross_rel S' φ := by
  have h₁ : T.rel S (T.holds_for_small_eta φ S') ≠ ∞ :=
    ne_top_of_le_ne_top (rel_finite_for_pow_element hS φ) (T.rel_antitone_right_submodule_relation_properties S le_sup_right)
  unfold ring_like_structure_on_relation.cross_rel
  rw [← ENNReal.toReal_add h₁ (rel_finite_for_pow_element hS' φ)]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨h₁, rel_finite_for_pow_element hS' φ⟩) ?_
  exact (T.rel_triangle_ineq _ (T.holds_for_small_eta φ S') _).trans_eq (by rw [ring_like_structure_on_relation.holds_for_small_eta, T.rel_sup_right_eq_submodule_relation_properties])

theorem tendsto_implies_limit_membership_and_convergence {α : Type} {l : Filter α} [l.NeBot] {A : α → T.Sub ι} (hA : ∀ x, T.is_admissible_sub (A x))
    (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) (h : ∀ φ, Tendsto (fun x => T.cross_rel (A x) φ) l (𝓝 (T.cross_rel S φ))) :
    T.is_admissible_sub S ∧ Tendsto (fun x => T.rank_in_subset (A x)) l (𝓝 (T.rank_in_subset S)) := by
  have hr : Tendsto (fun x => T.rank_in_subset (A x)) l (𝓝 (T.rank_in_subset S)) := h 1
  refine ⟨(linear_iff_weight_is_linear hS ho).2 fun φ hφ => tendsto_nhds_unique (h φ) ?_, hr⟩
  have e : ∀ x, T.cross_rel (A x) φ = φ * T.rank_in_subset (A x) := fun x => (linear_iff_weight_is_linear (hA x).1 (hA x).2.1).1 (hA x) φ hφ
  simpa only [e] using hr.const_mul φ

theorem monotone_sequence_has_limit_measure {A : ℕ → T.Sub ι} (hA : ∀ n, T.is_admissible_sub (A n)) (mono : Monotone A) :
    ∃ S, T.is_admissible_sub S ∧ (∀ n, A n ≤ S) ∧ Tendsto (fun n => T.rank_in_subset (A n)) atTop (𝓝 (T.rank_in_subset S)) := by
  obtain ⟨⟨hS, up, least⟩, lim⟩ := monotone_chain_inf_and_limit (A := fun t : ℝ≥0 => A ⌊t⌋₊) (fun t => (hA _).1)
    (mono.comp Nat.floor_mono) pow_in_class fun t => (hA _).2.1
  set S := T.choose_largest_satisfying_sub (Set.range fun t : ℝ≥0 => A ⌊t⌋₊)
  have hA' : ∀ n, A n ≤ S := fun n => by simpa using up _ ⟨(n : ℝ≥0), rfl⟩
  have ho : S ≤ T.o.pow ι := least _ pow_in_class (by rintro _ ⟨t, rfl⟩; exact (hA _).2.1)
  refine (fun h => ⟨S, h.1, hA', h.2⟩) (tendsto_implies_limit_membership_and_convergence hA hS ho fun φ => ?_)
  have r : Tendsto (fun n : ℕ => (T.rel S (T.holds_for_small_eta φ (A n))).toReal) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ((lim φ).comp (tendsto_natCast_atTop_atTop (R := ℝ≥0)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa only [sub_zero] using tendsto_const_nhds.sub r)
    tendsto_const_nhds (fun n => by linarith [reduction_distance_bound_distance_integral_bounds hS (hA n).1 φ]) (fun n => monotone_in_subset hS (hA' n) φ)

theorem antitone_sequence_has_limit_measure {A : ℕ → T.Sub ι} (hA : ∀ n, T.is_admissible_sub (A n)) (anti : Antitone A) :
    ∃ S, T.is_admissible_sub S ∧ (∀ n, S ≤ A n) ∧ Tendsto (fun n => T.rank_in_subset (A n)) atTop (𝓝 (T.rank_in_subset S)) := by
  obtain ⟨⟨hS, low, -⟩, lim⟩ := antitone_chain_sup_and_limit (A := fun t : ℝ => A ⌊t⌋₊) (fun t => (hA _).1)
    (anti.comp_monotone Nat.floor_mono)
  set S := T.sup_of_set_or_bot (Set.range fun t : ℝ => A ⌊t⌋₊)
  have hA' : ∀ n, S ≤ A n := fun n => by simpa using low _ ⟨(n : ℝ), rfl⟩
  have ho : S ≤ T.o.pow ι := (hA' 0).trans (hA 0).2.1
  refine (fun h => ⟨S, h.1, hA', h.2⟩) (tendsto_implies_limit_membership_and_convergence hA hS ho fun φ => ?_)
  have r : Tendsto (fun n : ℕ => (T.rel (A n) (T.holds_for_small_eta φ S)).toReal) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ((lim φ).comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [zero_add] using r.add (tendsto_const_nhds (x := T.cross_rel S φ)))
    (fun n => monotone_in_subset (hA n).1 (hA' n) φ)
    (fun n => reduction_distance_bound_distance_integral_bounds (hA n).1 hS φ)

variable (T ι) in
def closed_sub : Type := {S : T.Sub ι // T.is_admissible_sub S}

def mk_closed_sub (S : T.Sub ι) (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) : closed_sub T ι := ⟨T.theta_image_set S, (extreme_closure_properties hS ho).1⟩

instance : SemilatticeInf (closed_sub T ι) := Subtype.semilatticeInf fun _ _ => is_admissible_sub.good_map_inter

theorem mk_closed_sub_le (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) : S ≤ (mk_closed_sub S hS ho).1 := (extreme_closure_properties hS ho).2.1

instance : Lattice (closed_sub T ι) where
  sup X Y := mk_closed_sub (X.1 ⊔ Y.1) ((T.C ι).sup_mem X.2.1 Y.2.1) (sup_le X.2.2.1 Y.2.2.1)
  le_sup_left _ _ := le_sup_left.trans (mk_closed_sub_le _ _)
  le_sup_right _ _ := le_sup_right.trans (mk_closed_sub_le _ _)
  sup_le X Y Z h h' := extreme_closure_le ((T.C ι).sup_mem X.2.1 Y.2.1) Z.2 (sup_le h h')
  __ := (inferInstance : SemilatticeInf (closed_sub T ι))

theorem measure_modular_identity (X Y : closed_sub T ι) : T.rank_in_subset (X ⊔ Y).1 + T.rank_in_subset (X ⊓ Y).1 = T.rank_in_subset X.1 + T.rank_in_subset Y.1 := by
  have := extreme_closure_modular_measure X.2.1 X.2.2.1 Y.2.1 Y.2.2.1
  rwa [orbit_stabilizer_invariance_iff X.2, orbit_stabilizer_invariance_iff Y.2, orbit_stabilizer_invariance_iff (X.2.good_map_inter Y.2)] at this

theorem measure_strictly_monotone : StrictMono fun X : closed_sub T ι => T.rank_in_subset X.1 := fun X Y h =>
  (rank_monotone_in_sub Y.2.1 h.le).lt_of_ne fun e => h.ne (Subtype.ext (X.2.antitone_eq_of_le Y.2 h.le e.ge))

instance : valued_lattice (closed_sub T ι) where
  val X := T.rank_in_subset X.1
  val_add_modular := measure_modular_identity
  strict := measure_strictly_monotone
  up A h _ := (monotone_sequence_has_limit_measure (fun n => (A n).2) h).elim fun S hS => ⟨⟨S, hS.1⟩, hS.2⟩
  down A h _ := (antitone_sequence_has_limit_measure (fun n => (A n).2) h).elim fun S hS => ⟨⟨S, hS.1⟩, hS.2⟩

def map_closed_sub (t : Matrix κ ι ℤ) (X : closed_sub T ι) : closed_sub T κ :=
  mk_closed_sub (X.1.map t) (T.map_preserves t _ X.2.1) (map_le_o_pow t X.2.2.1)

theorem monotone_of_matrix_map (t : Matrix κ ι ℤ) : Monotone (map_closed_sub (T := T) t) := fun X Y h =>
  extreme_closure_le (T.map_preserves t _ X.2.1) (map_closed_sub t Y).2 ((sub_map_mono t h).trans (mk_closed_sub_le _ _))

theorem measure_decomposition_via_matrix_map (hS : T.is_admissible_sub S) (t : Matrix κ ι ℤ) :
    T.rank_in_subset S = T.rank_in_subset (T.theta_image_set (S.map t)) + T.rank_in_subset (S ⊓ preimage_2 t ⊥) := by
  have := measure_decomposition_via_map t hS.1 hS.2.1
  rwa [orbit_stabilizer_invariance_iff hS, orbit_stabilizer_invariance_iff (hS.inf_map_2 t bottom_is_valid.1)] at this

theorem distance_decreases_under_linear_map (t : Matrix κ ι ℤ) (X Y : closed_sub T ι) : valued_lattice.D1_lt_d (map_closed_sub t X) (map_closed_sub t Y) ≤ valued_lattice.D1_lt_d X Y := by
  refine valued_lattice.monotone_lipschitz_distance_bound (monotone_of_matrix_map t) (fun a b h => ?_) X Y
  have hk : T.rank_in_subset (b.1 ⊓ preimage_2 t ⊥) ≤ T.rank_in_subset (a.1 ⊓ preimage_2 t ⊥) :=
    rank_monotone_in_sub (a.2.inf_map_2 t bottom_is_valid.1).1 (inf_le_inf_right _ h)
  show T.rank_in_subset (T.theta_image_set _) - T.rank_in_subset (T.theta_image_set _) ≤ T.rank_in_subset a.1 - T.rank_in_subset b.1
  linarith [measure_decomposition_via_matrix_map a.2 t, measure_decomposition_via_matrix_map b.2 t]

end closed_sub_lattice_presentation
end entropy_decomposition_determinant
