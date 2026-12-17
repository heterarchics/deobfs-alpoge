module
public import Proofs.submodule_tov_distance
public import Proofs.submodule_pow_filtration

@[expose] public section

open Filter Topology
open scoped ENNReal
noncomputable section
namespace entropy_decomposition_determinant.coeff_ratio_eq
open matroid_structure_entropy_decomposition_determinant_4 matroid_structure_entropy_decomposition_determinant_4.Sub
universe u
variable {R : Type} [CommRing R] {N : admissible_lattice_structure_entropy_decomposition_determinant_3.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

variable (N) in
def lift_to_extended_index (q : ℕ) : N.tomatroid_structure_entropy_decomposition_determinant_4.Sub Unit := N.shifted_tail q Unit

theorem antitone_filtration_submodule_transfer_3 : Antitone (lift_to_extended_index N) := fun _ _ hpq => shift_antitone_filtration_submodule_transfer (Nat.cast_le.2 hpq)

@[simp] theorem pow_eq_2 (q : ℕ) : (lift_to_extended_index N q).pow ι = N.shifted_tail q ι := shift_pow_unit_eq _

def decays_at_infinity_with_integrable_weight (B : N.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι) : Prop := Tendsto (fun q : ℕ => N.rel (N.shifted_tail q ι) B) atTop (𝓝 0)

theorem membership_implies_filtration_submodule_transfer (h : N.chain_and_tails_property) {B : N.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι} (hB : B ∈ N.L ι) : decays_at_infinity_with_integrable_weight B :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    ((h.tails B hB).comp tendsto_natCast_atTop_atTop) (fun _ => zero_le) fun _ => le_add_self

theorem decays_at_infinity_with_integrable_weight.preimage_2 {B : N.tomatroid_structure_entropy_decomposition_determinant_4.Sub κ} (hB : decays_at_infinity_with_integrable_weight B) (t : Matrix κ ι R) : decays_at_infinity_with_integrable_weight (B.preimage_2 t) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hB (fun _ => zero_le) fun q => ?_
  dsimp only
  rw [← N.rel_map, N.todistance_structure_entropy_decomposition_determinant.rel_sup_right_eq_submodule_relation_properties]
  exact N.todistance_structure_entropy_decomposition_determinant.rel_mono_left_modular_lattice_metric_3 (shift_map_le t _) B

theorem decays_at_infinity_with_integrable_weight.Z_satisfies_relation {B : N.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι} (hB : decays_at_infinity_with_integrable_weight B) : N.witt_congruence_pair atTop (fun q : ℕ => B ⊔ N.shifted_tail q ι) fun _ => B :=
  (distance_structure_entropy_decomposition_determinant.witt_congruence_pair.Le_antitone (.of_forall fun _ => le_rfl)).sup_subspace_bound (show N.witt_congruence_pair atTop (fun q : ℕ => N.shifted_tail q ι) _ from hB)

variable (r : structure_lt_m N.todistance_structure_entropy_decomposition_determinant (lift_to_extended_index N)) {A B : N.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι} {C : N.tomatroid_structure_entropy_decomposition_determinant_4.Sub κ}

def pair_shift (A : N.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι) : r.N.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι := r.lim fun _ => A

theorem transfer_bot_eq_bot : pair_shift r (⊥ : N.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι) = ⊥ := r.bot ι

theorem distributes_over_sup_filtration_submodule_transfer (A B : N.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι) : pair_shift r (A ⊔ B) = pair_shift r A ⊔ pair_shift r B :=
    r.sup antitone_const antitone_const

theorem commutes_with_map_filtration_submodule_transfer (t : Matrix κ ι R) (A : N.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι) : pair_shift r (A.map t) = (pair_shift r A).map t :=
    r.map t antitone_const

theorem transfer_monotone (h : A ≤ B) : pair_shift r A ≤ pair_shift r B := r.mono antitone_const antitone_const fun _ => h

private theorem distributes_over_finset_sup {J : Type} (s : Finset J) (f : J → N.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι) :
    pair_shift r (s.sup f) = s.sup fun j => pair_shift r (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sup_empty, Finset.sup_empty]; exact transfer_bot_eq_bot r
  | insert j s _ ih => rw [Finset.sup_insert, Finset.sup_insert, distributes_over_sup_filtration_submodule_transfer, ih]

theorem commutes_with_pow (U : N.tomatroid_structure_entropy_decomposition_determinant_4.Sub Unit) : pair_shift r (U.pow ι) = (pair_shift r U).pow ι := by
  rw [unit_submodule_pow_eq_sup, unit_submodule_pow_eq_sup, distributes_over_finset_sup]
  simp only [commutes_with_map_filtration_submodule_transfer]

theorem commutes_with_filtration_submodule_transfer (A : N.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι) (C : N.tomatroid_structure_entropy_decomposition_determinant_4.Sub κ) : pair_shift r (A.sum_submodule C) =
    (pair_shift r A).sum_submodule (pair_shift r C) := by
  classical
  rw [coproduct_map_sup, coproduct_map_sup, distributes_over_sup_filtration_submodule_transfer, commutes_with_map_filtration_submodule_transfer, commutes_with_map_filtration_submodule_transfer]

theorem approximation_tendsto_sup (A : N.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι) : AntitoneAboveFiltration (lift_to_extended_index N) fun q => A ⊔ (lift_to_extended_index N q).pow ι :=
  antitone_join_pow_is_filtration antitone_filtration_submodule_transfer_3 antitone_const

theorem transfer_eq_limit_approximation (A : N.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι) : pair_shift r A = r.lim fun q => A ⊔ (lift_to_extended_index N q).pow ι :=
  (r.lim_sup_pow_eq_lim antitone_filtration_submodule_transfer_3 antitone_const).symm

theorem rel_map_eq (A : N.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι) (hB : decays_at_infinity_with_integrable_weight B) : r.N.rel (pair_shift r A) (pair_shift r B) = N.rel A B := by
  simp only [pair_shift]
  rw [r.rel antitone_const antitone_const, level_bound]
  simp only [iInf_const, pow_eq_2]
  set S := ⨆ q : ℕ, N.rel A (B ⊔ N.shifted_tail q ι)
  refine le_antisymm (iSup_le fun _ => N.todistance_structure_entropy_decomposition_determinant.rel_antitone_right_submodule_relation_properties A le_sup_left) ?_
  have lim : Tendsto (fun q : ℕ => S + N.rel (B ⊔ N.shifted_tail q ι) B) atTop (𝓝 S) := by
    simpa only [add_zero] using (show Tendsto (fun q : ℕ => N.rel (B ⊔ N.shifted_tail q ι) B) atTop (𝓝 0) from hB.Z_satisfies_relation).const_add S
  exact ge_of_tendsto' lim fun q => (N.rel_triangle_ineq A (B ⊔ N.shifted_tail q ι) B).trans
    (add_le_add (le_iSup (fun q : ℕ => N.rel A (B ⊔ N.shifted_tail q ι)) q) le_rfl)

theorem map_le_iff_filtration_submodule_transfer (hB : decays_at_infinity_with_integrable_weight B) : pair_shift r A ≤ pair_shift r B ↔ A ≤ B :=
  ⟨fun hle => N.strict (by rw [← rel_map_eq r A hB]; exact r.N.rel_zero_of_le hle), transfer_monotone r⟩

theorem map_inf_eq_x (hA : decays_at_infinity_with_integrable_weight A) (hB : decays_at_infinity_with_integrable_weight B) : pair_shift r (A ⊓ B) = pair_shift r A ⊓ pair_shift r B := by
  refine le_antisymm (le_inf (transfer_monotone r inf_le_left) (transfer_monotone r inf_le_right)) ?_
  have hT := (approximation_tendsto_sup A).good_map_inter (approximation_tendsto_sup B)
  rw [transfer_eq_limit_approximation r A, transfer_eq_limit_approximation r B, ← r.inf (approximation_tendsto_sup A) (approximation_tendsto_sup B)]
  refine r.le_of_pointwise_limit hT.anti antitone_const fun q => ?_
  simp only [pow_eq_2]
  exact (hA.Z_satisfies_relation.good_map_inter hB.Z_satisfies_relation).mono (.of_forall fun _ => le_rfl) (.of_forall fun _ => le_sup_left)

theorem map_matrix_commute (t : Matrix κ ι R) (hC : decays_at_infinity_with_integrable_weight C) : pair_shift r (C.preimage_2 t) = (pair_shift r C).preimage_2 t := by
  have hT := (approximation_tendsto_sup C).preimage_2 t
  rw [transfer_eq_limit_approximation r C, ← r.comap t (approximation_tendsto_sup C)]
  refine le_antisymm (r.mono antitone_const hT.anti fun _ => sub_comap_mono t le_sup_left) ?_
  refine r.le_of_pointwise_limit hT.anti antitone_const fun q => ?_
  simp only [pow_eq_2]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hC.Z_satisfies_relation (fun _ => zero_le) fun q' => ?_
  dsimp only
  refine (N.todistance_structure_entropy_decomposition_determinant.rel_antitone_right_submodule_relation_properties _ le_sup_left).trans ?_
  rw [← N.rel_map]
  exact N.todistance_structure_entropy_decomposition_determinant.rel_mono_left_modular_lattice_metric_3 (sup_le (submodule_preimage_map_le t _) le_sup_left) _

variable (h : N.chain_and_tails_property)
include h

theorem image_inf_commutes_with_matrix_transform (t : Matrix κ ι R) (hA : A ∈ N.L ι) (hC : C ∈ N.L κ) :
    pair_shift r (A ⊓ C.preimage_2 t) = pair_shift r A ⊓ (pair_shift r C).preimage_2 t := by
  rw [map_inf_eq_x r (membership_implies_filtration_submodule_transfer h hA) ((membership_implies_filtration_submodule_transfer h hC).preimage_2 t), map_matrix_commute r t (membership_implies_filtration_submodule_transfer h hC)]

omit h in
theorem image_sup_closed : SupClosed (pair_shift r '' (N.L ι : Set (N.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι))) := by
  rintro _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩
  exact ⟨A ⊔ B, (N.L ι).sup_mem hA hB, distributes_over_sup_filtration_submodule_transfer r A B⟩

theorem image_inf_closed : InfClosed (pair_shift r '' (N.L ι : Set (N.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι))) := by
  rintro _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩
  exact ⟨A ⊓ B, (N.L ι).inf_mem hA hB, map_inf_eq_x r (membership_implies_filtration_submodule_transfer h hA) (membership_implies_filtration_submodule_transfer h hB)⟩

def image_sublattice (ι : Type) [Fintype ι] : Sublattice (r.N.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι) :=
  ⟨pair_shift r '' (N.L ι : Set (N.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι)), image_sup_closed r, image_inf_closed r h⟩

theorem mem_image_sublattice (hA : A ∈ N.L ι) : pair_shift r A ∈ image_sublattice r h ι := ⟨A, hA, rfl⟩

theorem map_surjective_filtration_submodule_transfer : Function.Surjective
    fun A : N.L ι => (⟨_, mem_image_sublattice r h A.2⟩ : image_sublattice r h ι) := by
  rintro ⟨_, A, hA, rfl⟩
  exact ⟨⟨A, hA⟩, rfl⟩

def order_iso (ι : Type) [Fintype ι] : N.L ι ≃o image_sublattice r h ι :=
  RelIso.ofSurjective (OrderEmbedding.ofMapLEIff
    (fun A : N.L ι => (⟨_, mem_image_sublattice r h A.2⟩ : image_sublattice r h ι))
    fun _ B => map_le_iff_filtration_submodule_transfer r (membership_implies_filtration_submodule_transfer h B.2)) (map_surjective_filtration_submodule_transfer r h)

@[simp] theorem order_iso_coe_eq_image (A : N.L ι) : (order_iso r h ι A).1 = pair_shift r A.1 := rfl

def shift_conjugated_by_iso (s : ℝ) (ι : Type) [Fintype ι] : image_sublattice r h ι ≃o image_sublattice r h ι :=
  ((order_iso r h ι).symm.trans (N.shift s ι)).trans (order_iso r h ι)

theorem shift_commutes_iso (s : ℝ) (A : N.L ι) : shift_conjugated_by_iso r h s ι (order_iso r h ι A) =
    order_iso r h ι (N.shift s ι A) := by
  rw [shift_conjugated_by_iso, OrderIso.trans_apply, OrderIso.trans_apply, OrderIso.symm_apply_apply]

theorem shift_underlying_eq (s : ℝ) {S : image_sublattice r h ι} (A : N.L ι) (e : S.1 = pair_shift r A.1) :
    (shift_conjugated_by_iso r h s ι S).1 = pair_shift r (N.shift s ι A).1 := by
  obtain rfl : S = order_iso r h ι A := Subtype.ext e
  rw [shift_commutes_iso, order_iso_coe_eq_image]

theorem limit_closed (S : ℕ → r.N.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι) (T : r.N.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι) (hS : ∀ n, S n ∈ image_sublattice r h ι)
    (lim : Tendsto (fun n => r.N.rel (S n) T + r.N.rel T (S n)) atTop (𝓝 0)) : T ∈ image_sublattice r h ι := by
  have hS' : ∀ n, ∃ A ∈ N.L ι, pair_shift r A = S n := hS
  choose a ha e using hS'
  have hrel : ∀ m n, N.rel (a m) (a n) ≤ r.N.rel (S m) T + r.N.rel T (S n) := fun m n => by
    rw [← rel_map_eq r (a m) (membership_implies_filtration_submodule_transfer h (ha n)), e, e]
    exact r.N.rel_triangle_ineq _ _ _
  obtain ⟨b, hb⟩ := existence_of_phi_good_function_structure (N := N) (fun n => ⟨a n, ha n⟩) fun ε hε => by
    obtain ⟨k, hk⟩ := eventually_atTop.1 (lim.eventually (gt_mem_nhds (ENNReal.half_pos hε.ne')))
    refine ⟨k, fun m hm n hn => ?_⟩
    show N.rel (a m) (a n) + N.rel (a n) (a m) < ε
    calc _ ≤ (r.N.rel (S m) T + r.N.rel T (S n)) + (r.N.rel (S n) T + r.N.rel T (S m)) :=
          add_le_add (hrel m n) (hrel n m)
      _ = (r.N.rel (S m) T + r.N.rel T (S m)) + (r.N.rel (S n) T + r.N.rel T (S n)) := by ring
      _ < ε / 2 + ε / 2 := ENNReal.add_lt_add (hk m hm) (hk n hn)
      _ = ε := ENNReal.add_halves ε
  have hb' : Tendsto (fun n => r.N.rel (S n) (pair_shift r b.1) + r.N.rel (pair_shift r b.1) (S n)) atTop (𝓝 0) :=
    hb.congr fun n => by rw [← e n, rel_map_eq r _ (membership_implies_filtration_submodule_transfer h b.2),
        rel_map_eq r _ (membership_implies_filtration_submodule_transfer h (ha n))]
  have hsum := lim.add hb'
  rw [add_zero] at hsum
  have integer_matrix_one : r.N.rel T (pair_shift r b.1) = 0 := le_antisymm (ge_of_tendsto' hsum fun n =>
    (r.N.rel_triangle_ineq T (S n) _).trans (add_le_add le_add_self le_self_add)) zero_le
  have total_scale : r.N.rel (pair_shift r b.1) T = 0 := le_antisymm (ge_of_tendsto' hsum fun n =>
    (r.N.rel_triangle_ineq _ (S n) T).trans ((add_le_add le_add_self le_self_add).trans_eq (add_comm _ _))) zero_le
  exact ⟨b.1, b.2, le_antisymm (r.N.strict total_scale) (r.N.strict integer_matrix_one)⟩

def norm : admissible_lattice_structure_entropy_decomposition_determinant_3.{u} R where
  tostrict_complete_distance := r.N
  o := pair_shift r N.o
  L ι _ := image_sublattice r h ι
  o_in_C_unit ι _ := ⟨_, N.o_in_C_unit ι, commutes_with_pow r N.o⟩
  fin := by
    rintro ι _ _ ⟨A, hA, rfl⟩
    rw [← commutes_with_pow, rel_map_eq r _ (membership_implies_filtration_submodule_transfer h hA), rel_map_eq r _ (membership_implies_filtration_submodule_transfer h (N.o_in_C_unit ι))]
    exact N.fin A hA
  Q_preserved_under_inf_preimage t := by
    rintro _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩
    exact ⟨_, N.Q_preserved_under_inf_preimage t A hA B hB, image_inf_commutes_with_matrix_transform r h t hA hB⟩
  map_sup_mem_2 t := by
    rintro _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩
    exact ⟨_, N.map_sup_mem_2 t A hA B hB, by rw [distributes_over_sup_filtration_submodule_transfer, commutes_with_map_filtration_submodule_transfer]⟩
  map_mem' t s height_one_spectrum_of_maximal := by
    constructor <;> rintro _ ⟨A, hA, rfl⟩
    exacts [⟨_, (N.map_mem' t s height_one_spectrum_of_maximal).1 A hA, commutes_with_map_filtration_submodule_transfer r t A⟩,
      ⟨_, (N.map_mem' t s height_one_spectrum_of_maximal).2 A hA, map_matrix_commute r s (membership_implies_filtration_submodule_transfer h hA)⟩]
  sum_submodule_mem := by
    rintro ι κ _ _ _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩
    exact ⟨_, N.sum_submodule_mem A hA B hB, commutes_with_filtration_submodule_transfer r A B⟩
  closed := limit_closed r h
  shift s ι _ := shift_conjugated_by_iso r h s ι
  shift_add s t ι _ S := by
    obtain ⟨A, rfl⟩ := (order_iso r h ι).surjective S
    rw [shift_commutes_iso, shift_commutes_iso, shift_commutes_iso, N.shift_add]
  rel_shift_invariant s ι _ S T := by
    obtain ⟨A, rfl⟩ := (order_iso r h ι).surjective S
    obtain ⟨B, rfl⟩ := (order_iso r h ι).surjective T
    simp only [shift_commutes_iso, order_iso_coe_eq_image]
    rw [rel_map_eq r _ (membership_implies_filtration_submodule_transfer h B.2), rel_map_eq r _ (membership_implies_filtration_submodule_transfer h (N.shift s ι B).2), N.rel_shift_invariant]
  shift_bound s ι _ hs := by
    rw [shift_underlying_eq r h s ⟨_, N.o_in_C_unit ι⟩ (commutes_with_pow r N.o).symm, ← commutes_with_pow,
        rel_map_eq r _ (membership_implies_filtration_submodule_transfer h (N.o_in_C_unit ι))]
    exact ⟨transfer_monotone r (N.shift_bound s ι hs).1, (N.shift_bound s ι hs).2⟩
  shift_commutes_with_ring_map s ι κ _ _ t S T := by
    obtain ⟨A, rfl⟩ := (order_iso r h ι).surjective S
    obtain ⟨B, rfl⟩ := (order_iso r h κ).surjective T
    rw [shift_underlying_eq r h s ⟨_, N.map_sup_mem_2 t A.1 A.2 B.1 B.2⟩
        (by dsimp only; rw [distributes_over_sup_filtration_submodule_transfer, commutes_with_map_filtration_submodule_transfer]; rfl), N.shift_commutes_with_ring_map,
      distributes_over_sup_filtration_submodule_transfer, commutes_with_map_filtration_submodule_transfer, shift_commutes_iso, shift_commutes_iso, order_iso_coe_eq_image, order_iso_coe_eq_image]
  norm_bound s ι κ _ _ t S T := by
    obtain ⟨A, rfl⟩ := (order_iso r h ι).surjective S
    obtain ⟨B, rfl⟩ := (order_iso r h κ).surjective T
    rw [shift_underlying_eq r h s ⟨_, N.Q_preserved_under_inf_preimage t A.1 A.2 B.1 B.2⟩ (image_inf_commutes_with_matrix_transform r h t A.2 B.2).symm,
        N.norm_bound,
      image_inf_commutes_with_matrix_transform r h t (N.shift s ι A).2 (N.shift s κ B).2, shift_commutes_iso, shift_commutes_iso, order_iso_coe_eq_image, order_iso_coe_eq_image]
  det_mul_swap s ι κ _ _ _ t t' h_norm_sq_nonneg S := by
    obtain ⟨A, rfl⟩ := (order_iso r h ι).surjective S
    rw [shift_underlying_eq r h s ⟨_, (N.map_mem' t t' h_norm_sq_nonneg).1 A.1 A.2⟩ (commutes_with_map_filtration_submodule_transfer r t A.1).symm,
      shift_underlying_eq r h s ⟨_, (N.map_mem' t t' h_norm_sq_nonneg).2 A.1 A.2⟩ (map_matrix_commute r t' (membership_implies_filtration_submodule_transfer h A.2)).symm,
      (N.det_mul_swap s t t' h_norm_sq_nonneg A).1, (N.det_mul_swap s t t' h_norm_sq_nonneg A).2, commutes_with_map_filtration_submodule_transfer,
      map_matrix_commute r t' (membership_implies_filtration_submodule_transfer h (N.shift s ι A).2), shift_commutes_iso, order_iso_coe_eq_image]
    exact ⟨rfl, rfl⟩
  norm_mul_2 s ι κ _ _ S T := by
    obtain ⟨A, rfl⟩ := (order_iso r h ι).surjective S
    obtain ⟨B, rfl⟩ := (order_iso r h κ).surjective T
    rw [shift_underlying_eq r h s ⟨_, N.sum_submodule_mem A.1 A.2 B.1 B.2⟩ (commutes_with_filtration_submodule_transfer r A.1 B.1).symm,
        N.norm_mul_2, commutes_with_filtration_submodule_transfer,
      shift_commutes_iso, shift_commutes_iso, order_iso_coe_eq_image, order_iso_coe_eq_image]

def lift_map_ring_equiv_compat : N.matroid_isomorphism (norm r h) where
  e ι _ := order_iso r h ι
  rel _ _ _ B := rel_map_eq r _ (membership_implies_filtration_submodule_transfer h B.2)
  o _ _ := Subtype.ext (commutes_with_pow r N.o)
  shift s _ _ A := (shift_commutes_iso r h s A).symm
  map t A _ _ := commutes_with_map_filtration_submodule_transfer r t A.1
  inf_map_2 t A B := image_inf_commutes_with_matrix_transform r h t A.2 B.2
  sum_submodule A B := commutes_with_filtration_submodule_transfer r A.1 B.1

end entropy_decomposition_determinant.coeff_ratio_eq
