module
public import Proofs.unit_sub_shift_inequality
public import Proofs.shifted_measure_bounds
public import Proofs.measure_subtraction_identity
import Proofs.shift_monotone_convexity
import Proofs.coupling_measure_metric
import Proofs.submodule_lattice_operations_2
import Proofs.pow_submodule_relation

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal

noncomputable section

namespace spectral_character_approximation.matroid_extension.measure_shift_properties

open entropy_decomposition_determinant spectral_character_approximation.matroid_extension spectral_character_approximation.matroid_extension.ring_like_structure_on_relation

section rmk_exp_scaling

variable {L : Type*} [Lattice L] [shifted_valued_lattice L]

theorem shift_monotone_measure_shift_properties {a : L} (ha : ∀ s, 0 ≤ s → a ≤ shifted_valued_lattice.shift s a) :
    Monotone fun r : ℝ => shifted_valued_lattice.shift r a := by
  intro r r' hr
  show shifted_valued_lattice.shift r a ≤ shifted_valued_lattice.shift r' a
  have e : shifted_valued_lattice.shift r' a = shifted_valued_lattice.shift r (shifted_valued_lattice.shift (r' - r) a) := by
    rw [← shifted_valued_lattice.shift_add, show r + (r' - r) = r' by ring]
  rw [e]
  exact (shifted_valued_lattice.shift r).monotone (ha _ (sub_nonneg.2 hr))

theorem integrability_transfer_shift {p b c : L} {E : ℝ} (hb : ∀ s, 0 ≤ s → b ≤ shifted_valued_lattice.shift s b)
    (hcb : c ≤ shifted_valued_lattice.shift E b)
    (hi : IntegrableOn (fun r => valued_lattice.rel (shifted_valued_lattice.shift E p) (shifted_valued_lattice.shift r c)) (Set.Ioi 0)) :
    IntegrableOn (fun r => valued_lattice.rel p (shifted_valued_lattice.shift r b)) (Set.Ioi 0) := by
  refine MeasureTheory.Integrable.mono' hi ?_ (ae_of_all _ fun r => ?_)
  · have anti : Antitone fun r : ℝ => valued_lattice.rel p (shifted_valued_lattice.shift r b) :=
      fun r r' hr => valued_lattice.rel_antitone_right_submodule_relation_properties p (shift_monotone_measure_shift_properties hb hr)
    exact anti.measurable.aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_of_nonneg (valued_lattice.rel_nonneg_modular_lattice_metric_3 _ _)]
    calc valued_lattice.rel p (shifted_valued_lattice.shift r b)
        = valued_lattice.rel (shifted_valued_lattice.shift E p) (shifted_valued_lattice.shift E (shifted_valued_lattice.shift r b)) :=
          (shifted_valued_lattice.shift_preserves_relation_shift_action_properties E _ _).symm
      _ ≤ valued_lattice.rel (shifted_valued_lattice.shift E p) (shifted_valued_lattice.shift r c) := by
          refine valued_lattice.rel_antitone_right_submodule_relation_properties _ ?_
          rw [shifted_valued_lattice.shift_commute]
          exact (shifted_valued_lattice.shift r).monotone hcb

theorem integrability_transfer_shift_dual {p b c : L} {E : ℝ} (hp : ∀ s, 0 ≤ s → p ≤ shifted_valued_lattice.shift s p)
    (hbc : b ≤ shifted_valued_lattice.shift E c)
    (hi : IntegrableOn (fun r => valued_lattice.rel c (shifted_valued_lattice.shift r (shifted_valued_lattice.shift (-E) p))) (Set.Ioi 0)) :
    IntegrableOn (fun r => valued_lattice.rel b (shifted_valued_lattice.shift r p)) (Set.Ioi 0) := by
  refine MeasureTheory.Integrable.mono' hi ?_ (ae_of_all _ fun r => ?_)
  · have anti : Antitone fun r : ℝ => valued_lattice.rel b (shifted_valued_lattice.shift r p) :=
      fun r r' hr => valued_lattice.rel_antitone_right_submodule_relation_properties b (shift_monotone_measure_shift_properties hp hr)
    exact anti.measurable.aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_of_nonneg (valued_lattice.rel_nonneg_modular_lattice_metric_3 _ _)]
    calc valued_lattice.rel b (shifted_valued_lattice.shift r p) ≤ valued_lattice.rel (shifted_valued_lattice.shift E c) (shifted_valued_lattice.shift r p) :=
          valued_lattice.rel_monotone_left hbc _
      _ = valued_lattice.rel (shifted_valued_lattice.shift (-E) (shifted_valued_lattice.shift E c)) (shifted_valued_lattice.shift (-E) (shifted_valued_lattice.shift r p)) :=
          (shifted_valued_lattice.shift_preserves_relation_shift_action_properties (-E) _ _).symm
      _ = valued_lattice.rel c (shifted_valued_lattice.shift r (shifted_valued_lattice.shift (-E) p)) := by
          rw [shifted_valued_lattice.shift_neg_shift_cancel, shifted_valued_lattice.shift_commute]

end rmk_exp_scaling

variable {T : ring_like_structure_on_relation} {Λ : T.Sub Unit}

theorem pow_in_class : T.o ∈ T.C Unit := by
  have h := T.pointwise_bound Unit (T.o_in_C_unit Unit)
  rwa [entropy_decomposition_determinant.ring_like_structure_on_relation.sub_pow_unit_eq_id] at h

theorem shift_negation_identity (E : ℝ) (A : T.L Unit) : (T.shift E Unit A).1 = T.power_2 (-E) A.1 := by
  rw [T.h_power_shift (-E) A, neg_neg]

theorem relation_invariance_under_embedding (h : is_unit_sub T Λ) (a b : T.L Unit) :
    valued_lattice.rel (L := ↥((T.make_from_power Λ h).L Unit)) a b = valued_lattice.rel a b := by
  have e1 := admissible_lattice_structure_entropy_decomposition_determinant_3.rel_eq_ofReal_rel (N := (T.make_from_power Λ h).toadmissible_lattice_structure_entropy_decomposition_determinant_3) (ι := Unit) a b
  have e2 := admissible_lattice_structure_entropy_decomposition_determinant_3.rel_eq_ofReal_rel (N := T.toadmissible_lattice_structure_entropy_decomposition_determinant_3) (ι := Unit) a b
  exact (ENNReal.ofReal_eq_ofReal_iff (valued_lattice.rel_nonneg_modular_lattice_metric_3 _ _) (valued_lattice.rel_nonneg_modular_lattice_metric_3 _ _)).mp (e1.symm.trans e2)

theorem shift_invariance_under_embedding (h : is_unit_sub T Λ) (r : ℝ) (b : T.L Unit) :
    shifted_valued_lattice.shift (L := ↥(T.L Unit)) r b = shifted_valued_lattice.shift (L := ↥((T.make_from_power Λ h).L Unit)) r b :=
  (@id (shifted_valued_lattice.shift (L := ↥(T.L Unit)) r b = T.shift r Unit b) rfl).trans
    (@id (shifted_valued_lattice.shift (L := ↥((T.make_from_power Λ h).L Unit)) r b = T.shift r Unit b) rfl).symm

theorem rel_shift_invariance (h : is_unit_sub T Λ) (a b : T.L Unit) (r : ℝ) :
    valued_lattice.rel (L := ↥(T.L Unit)) a (shifted_valued_lattice.shift (L := ↥(T.L Unit)) r b) =
      valued_lattice.rel (L := ↥((T.make_from_power Λ h).L Unit)) a (shifted_valued_lattice.shift (L := ↥((T.make_from_power Λ h).L Unit)) r b) :=
  (congrArg (valued_lattice.rel (L := ↥(T.L Unit)) a) (shift_invariance_under_embedding h r b)).trans
    (relation_invariance_under_embedding h a (shifted_valued_lattice.shift (L := ↥((T.make_from_power Λ h).L Unit)) r b)).symm

theorem pow_le_shift_of_bound (h : is_unit_sub T Λ) {E : ℝ} (hb : T.main_estimates_and_descent Λ E) :
    (⟨Λ.pow Unit, pow_mem_lattice h Unit⟩ : T.L Unit) ≤ T.shift E Unit ⟨T.o.pow Unit, T.o_in_C_unit Unit⟩ := by
  show Λ.pow Unit ≤ (T.shift E Unit ⟨T.o.pow Unit, T.o_in_C_unit Unit⟩).1
  rw [shift_negation_identity]
  show Λ.pow Unit ≤ T.power_2 (-E) (T.o.pow Unit)
  rw [entropy_decomposition_determinant.ring_like_structure_on_relation.sub_pow_unit_eq_id, entropy_decomposition_determinant.ring_like_structure_on_relation.sub_pow_unit_eq_id]
  exact hb.2

theorem origin_le_shift_of_bound (h : is_unit_sub T Λ) {E : ℝ} (hb : T.main_estimates_and_descent Λ E) :
    (⟨T.o.pow Unit, T.o_in_C_unit Unit⟩ : T.L Unit) ≤ T.shift E Unit ⟨Λ.pow Unit, pow_mem_lattice h Unit⟩ := by
  show T.o.pow Unit ≤ (T.shift E Unit ⟨Λ.pow Unit, pow_mem_lattice h Unit⟩).1
  rw [shift_negation_identity]
  show T.o.pow Unit ≤ T.power_2 (-E) (Λ.pow Unit)
  rw [entropy_decomposition_determinant.ring_like_structure_on_relation.sub_pow_unit_eq_id, entropy_decomposition_determinant.ring_like_structure_on_relation.sub_pow_unit_eq_id]
  have h_valuation_eq : T.o ∈ T.C Unit := pow_in_class
  have lambda_in_t : Λ ∈ T.C Unit := T.pointwise_bound Unit h.1
  have e : T.power_2 (-E) (T.power_2 E T.o) = T.o := by
    rw [← entropy_decomposition_determinant.ring_like_structure_on_relation.add_apply_2 _ _ h_valuation_eq, neg_add_cancel, entropy_decomposition_determinant.ring_like_structure_on_relation.shift_zero_eq_id_shift_lift_convexity h_valuation_eq]
  calc T.o = T.power_2 (-E) (T.power_2 E T.o) := e.symm
    _ ≤ T.power_2 (-E) Λ := (entropy_decomposition_determinant.ring_like_structure_on_relation.strict_mono_iff (-E) (T.power_in_span_2 E _ h_valuation_eq) lambda_in_t).mpr hb.1

end spectral_character_approximation.matroid_extension.measure_shift_properties

namespace spectral_character_approximation.matroid_extension.ring_like_structure_on_relation

open entropy_decomposition_determinant spectral_character_approximation.matroid_extension.measure_shift_properties

variable {T : ring_like_structure_on_relation} {Λ : T.Sub Unit} {ι : Type} [Fintype ι]

def norm_cone_card_bound (h : is_unit_sub T Λ) : ℝ := max 0 h.2.choose

theorem nonneg_bound_nonneg (h : is_unit_sub T Λ) : 0 ≤ norm_cone_card_bound h := le_max_left _ _

theorem nonneg_bound_satisfies_condition (h : is_unit_sub T Λ) : T.main_estimates_and_descent Λ (norm_cone_card_bound h) := by
  have h_valuation_eq : T.o ∈ T.C Unit := pow_in_class
  obtain ⟨h1, h2⟩ := h.2.choose_spec
  exact And.intro ((entropy_decomposition_determinant.ring_like_structure_on_relation.antitone_in_time (le_max_right 0 _) h_valuation_eq).trans h1)
    (h2.trans (entropy_decomposition_determinant.ring_like_structure_on_relation.antitone_in_time (neg_le_neg (le_max_right 0 _)) h_valuation_eq))

theorem integrable_rel_shift_isomorphic (h : is_unit_sub T Λ) (x : (T.make_from_power Λ h).toadmissible_lattice_structure_entropy_decomposition_determinant_3.X) :
    IntegrableOn (fun r => valued_lattice.rel (⟨x.pt.1, x.pt.2⟩ : T.L Unit)
      (shifted_valued_lattice.shift r (shifted_valued_lattice.base : T.L Unit))) (Set.Ioi 0) ∧
    IntegrableOn (fun r => valued_lattice.rel (shifted_valued_lattice.base : T.L Unit)
      (shifted_valued_lattice.shift r (⟨x.pt.1, x.pt.2⟩ : T.L Unit))) (Set.Ioi 0) := by
  have hb := nonneg_bound_satisfies_condition h
  constructor
  · refine integrability_transfer_shift (E := norm_cone_card_bound h) (c := (shifted_valued_lattice.base : (T.make_from_power Λ h).L Unit))
      (fun s hs => shifted_valued_lattice.shift_ge_base s hs) (pow_le_shift_of_bound h hb) ?_
    exact (filtration_data_field_galois_approximation.shift_rel_integrable_on_Ioi (norm_cone_card_bound h) x).1.congr_fun (by intro r _; exact relation_invariance_under_embedding h _ _) measurableSet_Ioi
  · refine integrability_transfer_shift_dual (E := norm_cone_card_bound h) (c := (shifted_valued_lattice.base : (T.make_from_power Λ h).L Unit))
      (fun s hs => x.chain s hs) (origin_le_shift_of_bound h hb) ?_
    exact (filtration_data_field_galois_approximation.shift_rel_integrable_on_Ioi (-norm_cone_card_bound h) x).2.congr_fun (by intro r _; exact relation_invariance_under_embedding h _ _) measurableSet_Ioi

theorem integrable_rel_shift_original (h : is_unit_sub T Λ) (x : T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.X) :
    IntegrableOn (fun r => valued_lattice.rel (⟨x.pt.1, x.pt.2⟩ : (T.make_from_power Λ h).L Unit)
      (shifted_valued_lattice.shift r (shifted_valued_lattice.base : (T.make_from_power Λ h).L Unit))) (Set.Ioi 0) ∧
    IntegrableOn (fun r => valued_lattice.rel (shifted_valued_lattice.base : (T.make_from_power Λ h).L Unit)
      (shifted_valued_lattice.shift r (⟨x.pt.1, x.pt.2⟩ : (T.make_from_power Λ h).L Unit))) (Set.Ioi 0) := by
  have hb := nonneg_bound_satisfies_condition h
  constructor
  · refine integrability_transfer_shift (E := norm_cone_card_bound h) (c := (shifted_valued_lattice.base : T.L Unit))
      (fun s hs => shifted_valued_lattice.shift_ge_base s hs) (origin_le_shift_of_bound h hb) ?_
    exact (filtration_data_field_galois_approximation.shift_rel_integrable_on_Ioi (norm_cone_card_bound h) x).1.congr_fun (by intro r _; exact (relation_invariance_under_embedding h _ _).symm)
      measurableSet_Ioi
  · refine integrability_transfer_shift_dual (E := norm_cone_card_bound h) (c := (shifted_valued_lattice.base : T.L Unit))
      (fun s hs => x.chain s hs) (pow_le_shift_of_bound h hb) ?_
    exact (filtration_data_field_galois_approximation.shift_rel_integrable_on_Ioi (-norm_cone_card_bound h) x).2.congr_fun (by intro r _; exact (relation_invariance_under_embedding h _ _).symm)
      measurableSet_Ioi

def lift_to_isomorphic (h : is_unit_sub T Λ) (x : (T.make_from_power Λ h).toadmissible_lattice_structure_entropy_decomposition_determinant_3.X) : T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.X :=
  ⟨⟨x.pt.1, x.pt.2⟩, x.chain, (integrable_rel_shift_isomorphic h x).1, (integrable_rel_shift_isomorphic h x).2⟩

def project_to_original (h : is_unit_sub T Λ) (x : T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.X) : (T.make_from_power Λ h).toadmissible_lattice_structure_entropy_decomposition_determinant_3.X :=
  ⟨⟨x.pt.1, x.pt.2⟩, x.chain, (integrable_rel_shift_original h x).1, (integrable_rel_shift_original h x).2⟩

theorem lift_is_isometry (h : is_unit_sub T Λ) : Isometry (lift_to_isomorphic h) := by
  refine Isometry.of_dist_eq fun x y => ?_
  have key : ∀ (u v : (T.make_from_power Λ h).toadmissible_lattice_structure_entropy_decomposition_determinant_3.X) (r : ℝ),
      filtration_data_field_galois_approximation.cross_rel (lift_to_isomorphic h u) (lift_to_isomorphic h v) r = filtration_data_field_galois_approximation.cross_rel u v r := fun u v r =>
    calc filtration_data_field_galois_approximation.cross_rel (lift_to_isomorphic h u) (lift_to_isomorphic h v) r
        = valued_lattice.rel (L := ↥(T.L Unit)) (⟨u.pt.1, u.pt.2⟩ : T.L Unit)
            (shifted_valued_lattice.shift (L := ↥(T.L Unit)) r (⟨v.pt.1, v.pt.2⟩ : T.L Unit)) := rfl
      _ = valued_lattice.rel (L := ↥((T.make_from_power Λ h).L Unit)) (⟨u.pt.1, u.pt.2⟩ : T.L Unit)
            (shifted_valued_lattice.shift (L := ↥((T.make_from_power Λ h).L Unit)) r (⟨v.pt.1, v.pt.2⟩ : T.L Unit)) :=
          rel_shift_invariance h _ _ r
      _ = filtration_data_field_galois_approximation.cross_rel u v r := rfl
  rw [filtration_data_field_galois_approximation.dist_eq_integral_sqrt, filtration_data_field_galois_approximation.dist_eq_integral_sqrt]
  simp only [key]

theorem lift_preserves_first_component (h : is_unit_sub T Λ) (x : (T.make_from_power Λ h).toadmissible_lattice_structure_entropy_decomposition_determinant_3.X) : (lift_to_isomorphic h x).pt.1 = x.pt.1 :=
  congrArg Subtype.val (@id ((lift_to_isomorphic h x).pt = (⟨x.pt.1, x.pt.2⟩ : T.L Unit)) rfl)

theorem project_preserves_first_component (h : is_unit_sub T Λ) (x : T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.X) : (project_to_original h x).pt.1 = x.pt.1 :=
  congrArg Subtype.val (@id ((project_to_original h x).pt = (⟨x.pt.1, x.pt.2⟩ : (T.make_from_power Λ h).L Unit)) rfl)

theorem project_lift_left_inverse (h : is_unit_sub T Λ) (x : (T.make_from_power Λ h).toadmissible_lattice_structure_entropy_decomposition_determinant_3.X) : project_to_original h (lift_to_isomorphic h x) = x :=
  filtration_data_field_galois_approximation.ext (Subtype.ext ((project_preserves_first_component h (lift_to_isomorphic h x)).trans (lift_preserves_first_component h x)))

theorem lift_project_right_inverse (h : is_unit_sub T Λ) (x : T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.X) : lift_to_isomorphic h (project_to_original h x) = x :=
  filtration_data_field_galois_approximation.ext (Subtype.ext ((lift_preserves_first_component h (project_to_original h x)).trans (project_preserves_first_component h x)))

def application (h : is_unit_sub T Λ) : (T.make_from_power Λ h).toadmissible_lattice_structure_entropy_decomposition_determinant_3.X ≃ᵢ T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.X where
  toFun := lift_to_isomorphic h
  invFun := project_to_original h
  left_inv := project_lift_left_inverse h
  right_inv := lift_project_right_inverse h
  isometry_toFun := lift_is_isometry h

@[simp] theorem localization_map_fst (h : is_unit_sub T Λ) (x : (T.make_from_power Λ h).toadmissible_lattice_structure_entropy_decomposition_determinant_3.X) : (application h x).pt.1 = x.pt.1 :=
  congrArg Subtype.val (@id ((application h x).pt = (⟨x.pt.1, x.pt.2⟩ : T.L Unit)) rfl)

@[simp] theorem localization_map_symm_fst (h : is_unit_sub T Λ) (x : T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.X) : ((application h).symm x).pt.1 = x.pt.1 :=
  congrArg Subtype.val (@id (((application h).symm x).pt = (⟨x.pt.1, x.pt.2⟩ : (T.make_from_power Λ h).L Unit)) rfl)

theorem localization_map_base_fst (h : is_unit_sub T Λ) : (application h filtration_data_field_galois_approximation.o).pt.1 = Λ :=
  (localization_map_fst h filtration_data_field_galois_approximation.o).trans (entropy_decomposition_determinant.ring_like_structure_on_relation.sub_pow_unit_eq_id Λ)

def truncate_sub (h : is_unit_sub T Λ) (S : T.Sub ι) : T.Sub ι := Λ.pow ι ⊓ T.power_2 (-norm_cone_card_bound h) S

theorem truncate_sub_eq (h : is_unit_sub T Λ) {S : T.Sub ι} (hS : T.is_admissible_sub S) {E : ℝ} (hE : norm_cone_card_bound h ≤ E) :
    Λ.pow ι ⊓ T.power_2 (-E) S = truncate_sub h S := by
  have hSC : S ∈ T.C ι := hS.1
  have h_valuation_eq : T.o.pow ι ∈ T.C ι := T.pointwise_bound ι (T.o_in_C_unit ι)
  have hle : Λ.pow ι ≤ T.power_2 (-norm_cone_card_bound h) (T.o.pow ι) := by
    rw [entropy_decomposition_determinant.ring_like_structure_on_relation.translate_pow_commutes _ pow_in_class]
    exact entropy_decomposition_determinant.matroid_structure_entropy_decomposition_determinant_4.Sub.sub_pow_mono (nonneg_bound_satisfies_condition h).2
  have key : T.power_2 (-E) S ⊓ T.power_2 (-norm_cone_card_bound h) (T.o.pow ι) = T.power_2 (-norm_cone_card_bound h) S := by
    have e := congrArg (T.power_2 (-E)) (hS.2.2 (E - norm_cone_card_bound h) (sub_nonneg.2 hE))
    rw [entropy_decomposition_determinant.ring_like_structure_on_relation.inf_shift_lift_convexity _ hSC (T.power_in_span_2 _ _ h_valuation_eq), ← entropy_decomposition_determinant.ring_like_structure_on_relation.add_apply_2 _ _ h_valuation_eq, ← entropy_decomposition_determinant.ring_like_structure_on_relation.add_apply_2 _ _ hSC,
      show -E + (E - norm_cone_card_bound h) = -norm_cone_card_bound h by ring] at e
    exact e
  unfold truncate_sub
  calc Λ.pow ι ⊓ T.power_2 (-E) S = (Λ.pow ι ⊓ T.power_2 (-norm_cone_card_bound h) (T.o.pow ι)) ⊓ T.power_2 (-E) S := by
        rw [inf_eq_left.2 hle]
    _ = Λ.pow ι ⊓ (T.power_2 (-E) S ⊓ T.power_2 (-norm_cone_card_bound h) (T.o.pow ι)) := by
        rw [inf_assoc, inf_comm (T.power_2 (-norm_cone_card_bound h) (T.o.pow ι))]
    _ = Λ.pow ι ⊓ T.power_2 (-norm_cone_card_bound h) S := by rw [key]

theorem truncate_sub_monotone (h : is_unit_sub T Λ) {S S' : T.Sub ι} (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) (hle : S ≤ S') :
    truncate_sub h S ≤ truncate_sub h S' := by
  exact inf_le_inf_left _ ((entropy_decomposition_determinant.ring_like_structure_on_relation.strict_mono_iff _ hS hS').mpr hle)

theorem truncate_sub_properties (h : is_unit_sub T Λ) {S : T.Sub ι} (hS : T.is_admissible_sub S) :
    (T.make_from_power Λ h).is_admissible_sub (truncate_sub (T := T) h S) ∧ (T.make_from_power Λ h).rank_in_subset (truncate_sub (T := T) h S) = T.rank_in_subset S := by
  exact restricted_measure_properties h (nonneg_bound_nonneg h) (nonneg_bound_satisfies_condition h) hS

theorem truncate_sub_multiplicity (h : is_unit_sub T Λ) {S : T.Sub ι} (hS : T.is_admissible_sub S) {n : T.Sub Unit} (hn : n ∈ T.L Unit) :
    (T.make_from_power Λ h).limit_under_at_top_def (truncate_sub (T := T) h S) n = T.limit_under_at_top_def S n - T.limit_under_at_top_def S Λ := by
  exact measure_subtraction_identity h (nonneg_bound_nonneg h) (nonneg_bound_satisfies_condition h) hS hn

theorem truncate_sub_inter (h : is_unit_sub T Λ) {κ : Type} [Fintype κ] {S : T.Sub ι} {S' : T.Sub κ} (hS : T.is_admissible_sub S)
    (hS' : T.is_admissible_sub S') : truncate_sub h (S.sum_submodule S') = (truncate_sub h S).sum_submodule (truncate_sub h S') := by
  unfold truncate_sub
  rw [entropy_decomposition_determinant.ring_like_structure_on_relation.translate_preserves_operation _ hS.1 hS'.1, entropy_decomposition_determinant.matroid_structure_entropy_decomposition_determinant_4.Sub.pow_sum_decomp, entropy_decomposition_determinant.matroid_structure_entropy_decomposition_determinant_4.Sub.tensor_inf_distrib]

end spectral_character_approximation.matroid_extension.ring_like_structure_on_relation
