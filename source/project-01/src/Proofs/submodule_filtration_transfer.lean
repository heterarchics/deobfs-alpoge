module

public import Proofs.submodule_filtration_metric
public import Proofs.filtration_submodule_transfer

@[expose] public section

open Filter Topology
open scoped ENNReal
noncomputable section
namespace entropy_decomposition_determinant.filtration_submodule_transfer
open matroid_structure_entropy_decomposition_determinant_2 matroid_structure_entropy_decomposition_determinant_2.Sub
universe u
variable {R : Type} [CommRing R] {N : norm_structure_entropy_decomposition_determinant.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

variable (N) in
def lift_to_extended_index (q : ℕ) : N.tomatroid_structure_entropy_decomposition_determinant_2.Sub Unit := N.shifted_tail q Unit

theorem sub_unit_antitone : Antitone (lift_to_extended_index N) := fun _ _ h => antitone_filtration_submodule_transfer_2 (Nat.cast_le.2 h)

@[simp] theorem sub_unit_pow_simp (q : ℕ) : (lift_to_extended_index N q).pow ι = N.shifted_tail q ι := unit_pow_eq q

def decays_at_infinity_with_integrable_weight (B : N.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι) : Prop := Tendsto (fun q : ℕ => N.rel (N.shifted_tail q ι) B) atTop (𝓝 0)

theorem basis_member_is_finite_support (h : N.chain_and_tails_property) {B : N.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι} (hB : B ∈ N.L ι) : decays_at_infinity_with_integrable_weight B :=
  distance_structure_entropy_decomposition_determinant.witt_congruence_pair.rel_tendsto_zero_of_domination ((h.tails B hB).comp tendsto_natCast_atTop_atTop) (.of_forall fun _ => le_add_self)

theorem decays_at_infinity_with_integrable_weight.reindex_T {B : N.tomatroid_structure_entropy_decomposition_determinant_2.Sub κ} (hB : decays_at_infinity_with_integrable_weight B) (t : Matrix κ ι R) : decays_at_infinity_with_integrable_weight (B.reindex_T t) :=
  distance_structure_entropy_decomposition_determinant.witt_congruence_pair.rel_tendsto_zero_of_domination hB (.of_forall fun q => by
    rw [← N.rel_map_adjunction]
    exact N.rel_mono_left_modular_lattice_metric_2 (map_le_filtration_submodule_transfer t q) B)

theorem decays_at_infinity_with_integrable_weight.of_target {B : N.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι} (hB : decays_at_infinity_with_integrable_weight B) : N.witt_congruence_pair atTop (fun q : ℕ => B ⊔ N.shifted_tail q ι) fun _ => B :=
  (distance_structure_entropy_decomposition_determinant.witt_congruence_pair.Le_antitone (.of_forall fun _ => le_rfl)).val_sup_cubic_bound hB

variable (r : homogeneous_eval_membership_relation N.todistance_structure_entropy_decomposition_determinant (lift_to_extended_index N)) {A B : N.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι} {C : N.tomatroid_structure_entropy_decomposition_determinant_2.Sub κ}

def pair_shift (A : N.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι) : r.N.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι := r.lim fun _ => A

theorem transfer_bot_eq_bot : pair_shift r (⊥ : N.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι) = ⊥ := r.bot ι

theorem transfer_sup_eq_sup (A B : N.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι) : pair_shift r (A ⊔ B) = pair_shift r A ⊔ pair_shift r B := r.sup antitone_const antitone_const

theorem transfer_map_eq_map (t : Matrix κ ι R) (A : N.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι) : pair_shift r (A.map t) = (pair_shift r A).map t := r.map t antitone_const

theorem transfer_monotone (h : A ≤ B) : pair_shift r A ≤ pair_shift r B := r.mono antitone_const antitone_const fun _ => h

theorem transfer_pow_eq_pow (U : N.tomatroid_structure_entropy_decomposition_determinant_2.Sub Unit) : pair_shift r (U.pow ι) = (pair_shift r U).pow ι := by
  rw [pow_eq_sup_of_map, pow_eq_sup_of_map, Finset.apply_sup_eq_sup_comp (pair_shift r) (transfer_sup_eq_sup r) (transfer_bot_eq_bot r)]
  exact Finset.sup_congr rfl fun j _ => transfer_map_eq_map r _ U

theorem transfer_quotient_eq_quotient (A : N.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι) (C : N.tomatroid_structure_entropy_decomposition_determinant_2.Sub κ) : pair_shift r (A.Sub_sum C) = (pair_shift r A).Sub_sum (pair_shift r C) := by
  classical
  rw [coproduct_map_sup, coproduct_map_sup, transfer_sup_eq_sup, transfer_map_eq_map, transfer_map_eq_map]

theorem approximation_tendsto_sup (A : N.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι) : AntitoneAboveFiltration (lift_to_extended_index N) fun q => A ⊔ (lift_to_extended_index N q).pow ι :=
  filtration_join_pow sub_unit_antitone antitone_const

theorem transfer_eq_limit_approximation (A : N.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι) : pair_shift r A = r.lim fun q => A ⊔ (lift_to_extended_index N q).pow ι :=
  (r.lim_sup_pow_eq_lim sub_unit_antitone antitone_const).symm

theorem transfer_rel_eq_rel (A : N.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι) (hB : decays_at_infinity_with_integrable_weight B) : r.N.rel (pair_shift r A) (pair_shift r B) = N.rel A B := by
  rw [pair_shift, pair_shift, r.rel antitone_const antitone_const, edge_length]
  simp only [iInf_const, sub_unit_pow_simp]
  refine le_antisymm (iSup_le fun q => N.rel_antimono_right A le_sup_left) ?_
  have lim := Tendsto.const_add (⨆ q : ℕ, N.rel A (B ⊔ N.shifted_tail q ι)) hB.of_target
  rw [add_zero] at lim
  exact ge_of_tendsto' lim fun q => (N.rel_triangle_inequality_modular_lattice_metric_3 A (B ⊔ N.shifted_tail q ι) B).trans
    (add_le_add (le_iSup (fun q : ℕ => N.rel A (B ⊔ N.shifted_tail q ι)) q) le_rfl)

theorem transfer_le_iff_le (hB : decays_at_infinity_with_integrable_weight B) : pair_shift r A ≤ pair_shift r B ↔ A ≤ B :=
  ⟨fun h => N.strict ((transfer_rel_eq_rel r A hB).symm.trans (r.N.rel_eq_zero_of_le_modular_lattice_metric h)), transfer_monotone r⟩

theorem transfer_inf_eq_inf (hA : decays_at_infinity_with_integrable_weight A) (hB : decays_at_infinity_with_integrable_weight B) : pair_shift r (A ⊓ B) = pair_shift r A ⊓ pair_shift r B := by
  refine le_antisymm (le_inf (transfer_monotone r inf_le_left) (transfer_monotone r inf_le_right)) ?_
  rw [transfer_eq_limit_approximation r A, transfer_eq_limit_approximation r B, ← r.inf (approximation_tendsto_sup A) (approximation_tendsto_sup B)]
  refine r.almost_leq_limit ((approximation_tendsto_sup A).combine_x (approximation_tendsto_sup B)).anti antitone_const fun q => ?_
  simp only [sub_unit_pow_simp]
  exact (hA.of_target.combine_x hB.of_target).mono (.of_forall fun _ => le_rfl) (.of_forall fun _ => le_sup_left)

theorem transfer_map_eq_map_finite (t : Matrix κ ι R) (hC : decays_at_infinity_with_integrable_weight C) : pair_shift r (C.reindex_T t) = (pair_shift r C).reindex_T t := by
  refine le_antisymm (sub_map_le_iff_le_comap.1 ((transfer_map_eq_map r t _).ge.trans (transfer_monotone r (sub_comap_map_le_submodule_lattice_operations t C)))) ?_
  rw [transfer_eq_limit_approximation r C, ← r.comap t (approximation_tendsto_sup C)]
  refine r.almost_leq_limit ((approximation_tendsto_sup C).reindex_T t).anti antitone_const fun q => ?_
  simp only [sub_unit_pow_simp]
  exact distance_structure_entropy_decomposition_determinant.witt_congruence_pair.rel_tendsto_zero_of_domination hC.of_target
    (.of_forall fun _ => (N.rel_antimono_right _ le_sup_left).trans (N.rel_comap_le_ultrafilter_limit_completeness_2 t _ _))

variable (h : N.chain_and_tails_property)
include h

theorem image_inf_commutes_with_matrix_transform (t : Matrix κ ι R) (hA : A ∈ N.L ι) (hC : C ∈ N.L κ) :
    pair_shift r (A ⊓ C.reindex_T t) = pair_shift r A ⊓ (pair_shift r C).reindex_T t := by
  rw [transfer_inf_eq_inf r (basis_member_is_finite_support h hA) ((basis_member_is_finite_support h hC).reindex_T t), transfer_map_eq_map_finite r t (basis_member_is_finite_support h hC)]

omit h in
theorem image_set_sup_closed : SupClosed (pair_shift r '' (N.L ι : Set (N.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι))) := by
  rintro _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩
  exact ⟨_, (N.L ι).supClosed hA hB, transfer_sup_eq_sup r A B⟩

theorem image_set_inf_closed : InfClosed (pair_shift r '' (N.L ι : Set (N.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι))) := by
  rintro _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩
  exact ⟨_, (N.L ι).infClosed hA hB, transfer_inf_eq_inf r (basis_member_is_finite_support h hA) (basis_member_is_finite_support h hB)⟩

def image_sublattice (ι : Type) [Fintype ι] : Sublattice (r.N.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι) :=
  ⟨pair_shift r '' (N.L ι : Set (N.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι)), image_set_sup_closed r, image_set_inf_closed r h⟩

theorem mem_image_sublattice (hA : A ∈ N.L ι) : pair_shift r A ∈ image_sublattice r h ι := ⟨A, hA, rfl⟩

theorem image_map_surjective : Function.Surjective fun A : N.L ι => (⟨_, mem_image_sublattice r h A.2⟩ : image_sublattice r h ι) := by
  rintro ⟨_, A, hA, rfl⟩
  exact ⟨⟨A, hA⟩, rfl⟩

def lattice_order_iso (ι : Type) [Fintype ι] : N.L ι ≃o image_sublattice r h ι :=
  RelIso.ofSurjective (OrderEmbedding.ofMapLEIff (fun A : N.L ι => (⟨_, mem_image_sublattice r h A.2⟩ : image_sublattice r h ι))
    fun _ B => transfer_le_iff_le r (basis_member_is_finite_support h B.2)) (image_map_surjective r h)

@[simp] theorem order_iso_coe_eq_image (A : N.L ι) : (lattice_order_iso r h ι A).1 = pair_shift r A.1 := rfl

def shift_conjugated_by_iso (s : ℝ) (ι : Type) [Fintype ι] : image_sublattice r h ι ≃o image_sublattice r h ι :=
  ((lattice_order_iso r h ι).symm.trans (N.shift s ι)).trans (lattice_order_iso r h ι)

theorem shift_commutes_with_iso (s : ℝ) (A : N.L ι) : shift_conjugated_by_iso r h s ι (lattice_order_iso r h ι A) = lattice_order_iso r h ι (N.shift s ι A) := by
  simp only [shift_conjugated_by_iso, OrderIso.trans_apply, OrderIso.symm_apply_apply]

theorem shift_on_subtype_element (s : ℝ) {S : image_sublattice r h ι} (A : N.L ι) (e : S.1 = pair_shift r A.1) :
    (shift_conjugated_by_iso r h s ι S).1 = pair_shift r (N.shift s ι A).1 := by
  rw [show S = lattice_order_iso r h ι A from Subtype.ext e, shift_commutes_with_iso, order_iso_coe_eq_image]

theorem image_sublattice_closed_under_limits (S : ℕ → r.N.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι) (T : r.N.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι) (hS : ∀ n, S n ∈ image_sublattice r h ι)
    (lim : Tendsto (fun n => r.N.rel (S n) T + r.N.rel T (S n)) atTop (𝓝 0)) : T ∈ image_sublattice r h ι := by
  choose a ha e using hS
  have fwd : r.N.witt_congruence_pair atTop S fun _ => T := .rel_tendsto_zero_of_domination lim (.of_forall fun _ => le_self_add)
  have sigma_is_unit : r.N.witt_congruence_pair atTop (fun _ => T) S := .rel_tendsto_zero_of_domination lim (.of_forall fun _ => le_add_self)
  obtain ⟨b, hb⟩ := bounded_seq_has_limit (fun n => (⟨a n, ha n⟩ : N.L ι)) fun ε hε => by
    obtain ⟨k, hk⟩ := eventually_atTop.1 (lim.eventually (gt_mem_nhds (ENNReal.half_pos hε.ne')))
    refine ⟨k, fun m hm n hn => ?_⟩
    rw [← transfer_rel_eq_rel r _ (basis_member_is_finite_support h (ha n)), ← transfer_rel_eq_rel r _ (basis_member_is_finite_support h (ha m)), e, e, ← ENNReal.add_halves ε]
    refine lt_of_le_of_lt ?_ (ENNReal.add_lt_add (hk m hm) (hk n hn))
    refine (add_le_add (r.N.rel_triangle_inequality_modular_lattice_metric_3 _ T _) (r.N.rel_triangle_inequality_modular_lattice_metric_3 _ T _)).trans_eq ?_
    ac_rfl
  have pow_preserves_relation_forward : r.N.witt_congruence_pair atTop S fun _ => pair_shift r b.1 := .rel_tendsto_zero_of_domination hb (.of_forall fun n => by
    rw [← e, transfer_rel_eq_rel r _ (basis_member_is_finite_support h b.2)]
    exact le_self_add)
  have witt_congruence : r.N.witt_congruence_pair atTop (fun _ => pair_shift r b.1) S := .rel_tendsto_zero_of_domination hb (.of_forall fun n => by
    rw [← e, transfer_rel_eq_rel r _ (basis_member_is_finite_support h (ha n))]
    exact le_add_self)
  exact ⟨b.1, b.2, le_antisymm (r.N.le_of_tendsto_const (witt_congruence.trans fwd)) (r.N.le_of_tendsto_const (sigma_is_unit.trans pow_preserves_relation_forward))⟩

def norm : norm_structure_entropy_decomposition_determinant.{u} R where
  tostrict_complete_distance := r.N
  o := pair_shift r N.o
  L ι _ := image_sublattice r h ι
  T_o_in_C_unit ι _ := ⟨_, N.T_o_in_C_unit ι, transfer_pow_eq_pow r N.o⟩
  fin := by
    rintro ι _ _ ⟨A, hA, rfl⟩
    rw [← transfer_pow_eq_pow, transfer_rel_eq_rel r _ (basis_member_is_finite_support h hA), transfer_rel_eq_rel r _ (basis_member_is_finite_support h (N.T_o_in_C_unit ι))]
    exact N.fin A hA
  inf_image_preserves_Q t := by
    rintro _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩
    exact ⟨_, N.inf_image_preserves_Q t A hA B hB, image_inf_commutes_with_matrix_transform r h t hA hB⟩
  map_sup_mem_2 t := by
    rintro _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩
    exact ⟨_, N.map_sup_mem_2 t A hA B hB, by rw [transfer_sup_eq_sup, transfer_map_eq_map]⟩
  map_mem' t s height_one_spectrum_of_maximal := by
    constructor <;> rintro _ ⟨A, hA, rfl⟩
    exacts [⟨_, (N.map_mem' t s height_one_spectrum_of_maximal).1 A hA, transfer_map_eq_map r t A⟩,
      ⟨_, (N.map_mem' t s height_one_spectrum_of_maximal).2 A hA, transfer_map_eq_map_finite r s (basis_member_is_finite_support h hA)⟩]
  sum_submodule_mem := by
    rintro ι κ _ _ _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩
    exact ⟨_, N.sum_submodule_mem A hA B hB, transfer_quotient_eq_quotient r A B⟩
  closed := image_sublattice_closed_under_limits r h
  shift s ι _ := shift_conjugated_by_iso r h s ι
  shift_add s t ι _ S := by
    obtain ⟨A, rfl⟩ := (lattice_order_iso r h ι).surjective S
    rw [shift_commutes_with_iso, shift_commutes_with_iso, shift_commutes_with_iso, N.shift_add]
  rel_shift_invariant s ι _ S T := by
    obtain ⟨A, rfl⟩ := (lattice_order_iso r h ι).surjective S
    obtain ⟨B, rfl⟩ := (lattice_order_iso r h ι).surjective T
    simp only [shift_commutes_with_iso, order_iso_coe_eq_image]
    rw [transfer_rel_eq_rel r _ (basis_member_is_finite_support h B.2), transfer_rel_eq_rel r _ (basis_member_is_finite_support h (N.shift s ι B).2), N.rel_shift_invariant]
  shift_bound s ι _ hs := by
    rw [shift_on_subtype_element r h s ⟨_, N.T_o_in_C_unit ι⟩ (transfer_pow_eq_pow r N.o).symm, ← transfer_pow_eq_pow, transfer_rel_eq_rel r _ (basis_member_is_finite_support h (N.T_o_in_C_unit ι))]
    exact ⟨transfer_monotone r (N.shift_bound s ι hs).1, (N.shift_bound s ι hs).2⟩
  shift_commutes_with_ring_map s ι κ _ _ t S T := by
    obtain ⟨A, rfl⟩ := (lattice_order_iso r h ι).surjective S
    obtain ⟨B, rfl⟩ := (lattice_order_iso r h κ).surjective T
    rw [shift_on_subtype_element r h s ⟨_, N.map_sup_mem_2 t A.1 A.2 B.1 B.2⟩ (by rw [transfer_sup_eq_sup, transfer_map_eq_map]; rfl), N.shift_commutes_with_ring_map,
      transfer_sup_eq_sup, transfer_map_eq_map, shift_commutes_with_iso, shift_commutes_with_iso, order_iso_coe_eq_image, order_iso_coe_eq_image]
  norm_bound s ι κ _ _ t S T := by
    obtain ⟨A, rfl⟩ := (lattice_order_iso r h ι).surjective S
    obtain ⟨B, rfl⟩ := (lattice_order_iso r h κ).surjective T
    rw [shift_on_subtype_element r h s ⟨_, N.inf_image_preserves_Q t A.1 A.2 B.1 B.2⟩ (image_inf_commutes_with_matrix_transform r h t A.2 B.2).symm, N.norm_bound,
      image_inf_commutes_with_matrix_transform r h t (N.shift s ι A).2 (N.shift s κ B).2, shift_commutes_with_iso, shift_commutes_with_iso, order_iso_coe_eq_image, order_iso_coe_eq_image]
  det_mul_swap s ι κ _ _ _ t t' h_norm_sq_nonneg S := by
    obtain ⟨A, rfl⟩ := (lattice_order_iso r h ι).surjective S
    rw [shift_on_subtype_element r h s ⟨_, (N.map_mem' t t' h_norm_sq_nonneg).1 A.1 A.2⟩ (transfer_map_eq_map r t A.1).symm,
      shift_on_subtype_element r h s ⟨_, (N.map_mem' t t' h_norm_sq_nonneg).2 A.1 A.2⟩ (transfer_map_eq_map_finite r t' (basis_member_is_finite_support h A.2)).symm,
      (N.det_mul_swap s t t' h_norm_sq_nonneg A).1, (N.det_mul_swap s t t' h_norm_sq_nonneg A).2, transfer_map_eq_map,
      transfer_map_eq_map_finite r t' (basis_member_is_finite_support h (N.shift s ι A).2), shift_commutes_with_iso, order_iso_coe_eq_image]
    exact ⟨rfl, rfl⟩
  norm_mul_2 s ι κ _ _ S T := by
    obtain ⟨A, rfl⟩ := (lattice_order_iso r h ι).surjective S
    obtain ⟨B, rfl⟩ := (lattice_order_iso r h κ).surjective T
    rw [shift_on_subtype_element r h s ⟨_, N.sum_submodule_mem A.1 A.2 B.1 B.2⟩ (transfer_quotient_eq_quotient r A.1 B.1).symm, N.norm_mul_2, transfer_quotient_eq_quotient,
      shift_commutes_with_iso, shift_commutes_with_iso, order_iso_coe_eq_image, order_iso_coe_eq_image]

def main_assembly : N.structure_sigma_decomposition_and_lattice (norm r h) where
  e ι _ := lattice_order_iso r h ι
  rel _ _ A B := transfer_rel_eq_rel r A.1 (basis_member_is_finite_support h B.2)
  o _ _ := Subtype.ext (transfer_pow_eq_pow r N.o)
  shift s _ _ A := (shift_commutes_with_iso r h s A).symm
  map t A _ _ := transfer_map_eq_map r t A.1
  inf_map_2 t A B := image_inf_commutes_with_matrix_transform r h t A.2 B.2
  Sub_sum A B := transfer_quotient_eq_quotient r A.1 B.1

end entropy_decomposition_determinant.filtration_submodule_transfer
