module

public import Proofs.submodule_filtration_transfer

@[expose] public section

open Filter Topology
open scoped ENNReal
noncomputable section
namespace entropy_decomposition_determinant.filtration_submodule_transfer
open matroid_structure_entropy_decomposition_determinant_2 matroid_structure_entropy_decomposition_determinant_2.Sub
variable {N : norm_structure_entropy_decomposition_determinant.{0} ℤ} {ι κ : Type} [Fintype ι] [Fintype κ]

variable (N ι) in
structure bounded_antitone_sequence where
  a : ℕ → N.L ι
  anti : Antitone a
  ge : ∀ q : ℕ, shifted_element N q ι ≤ a q

namespace bounded_antitone_sequence
variable (A B : bounded_antitone_sequence N ι) (C : bounded_antitone_sequence N κ)

theorem extract_antitone_from_bounded : AntitoneAboveFiltration (lift_to_extended_index N) fun q => (A.a q).1 := ⟨A.anti, fun q => (sub_unit_pow_simp q).trans_le (A.ge q)⟩

def mk_bounded_antitone (a : ℕ → N.L ι) (h : Antitone a) : bounded_antitone_sequence N ι where
  a q := a q ⊔ shifted_element N q ι
  anti _ _ hq := sup_le_sup (h hq) (antitone_filtration_submodule_transfer_2 (Nat.cast_le.2 hq))
  ge _ := le_sup_right

def app_bot : bounded_antitone_sequence N ι := ⟨fun q => shifted_element N q ι, fun _ _ hq => antitone_filtration_submodule_transfer_2 (Nat.cast_le.2 hq), fun _ => le_rfl⟩

def add_constant_to_bounded (D : N.L ι) : bounded_antitone_sequence N ι :=
  ⟨fun q => A.a q ⊔ D, fun _ _ hq => sup_le_sup_right (A.anti hq) D, fun q => (A.ge q).trans le_sup_left⟩

def lift_subsequence_to_bounded {s : ℕ → N.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι} (hs : AntitoneAboveFiltration (lift_to_extended_index N) s) (mem : ∀ q, s q ∈ N.L ι) : bounded_antitone_sequence N ι :=
  ⟨fun q => ⟨s q, mem q⟩, hs.anti, fun q => Subtype.coe_le_coe.1 ((sub_unit_pow_simp q).ge.trans (hs.ge q))⟩

theorem matrix_transform_antitone (t : Matrix κ ι ℤ) : AntitoneAboveFiltration (lift_to_extended_index N) fun q => (A.a q).1.map t ⊔ (C.a q).1 :=
  ⟨fun _ _ hq => sup_le_sup (sub_map_mono t (A.extract_antitone_from_bounded.anti hq)) (C.extract_antitone_from_bounded.anti hq),
    fun q => (C.extract_antitone_from_bounded.ge q).trans le_sup_right⟩

def matrix_transform_bounded_forward (t : Matrix κ ι ℤ) : bounded_antitone_sequence N κ :=
  lift_subsequence_to_bounded (A.matrix_transform_antitone C t) fun q => N.map_sup_mem_2 t _ (A.a q).2 _ (C.a q).2

def mixed_transform (t : Matrix κ ι ℤ) : bounded_antitone_sequence N ι :=
  lift_subsequence_to_bounded (A.extract_antitone_from_bounded.combine_x (C.extract_antitone_from_bounded.reindex_T t)) fun q => N.inf_image_preserves_Q t _ (A.a q).2 _ (C.a q).2

variable (r : homogeneous_eval_membership_relation N.todistance_structure_entropy_decomposition_determinant (lift_to_extended_index N))

def limit_of_bounded_antitone : r.N.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι := r.lim fun q => (A.a q).1

theorem limit_of_mk_bounded (a : ℕ → N.L ι) (h : Antitone a) : (mk_bounded_antitone a h).limit_of_bounded_antitone r = r.lim fun q => (a q).1 := by
  rw [← r.lim_sup_pow_eq_lim sub_unit_antitone (A := fun q => (a q).1) h]
  simp only [sub_unit_pow_simp]
  rfl

theorem bounded_antitone_step_decomposition_bottom : (app_bot : bounded_antitone_sequence N ι).limit_of_bounded_antitone r = ⊥ := by
  rw [← r.bot, ← r.lim_sup_pow_eq_lim sub_unit_antitone antitone_const]
  simp only [sub_unit_pow_simp, bot_sup_eq]
  rfl

theorem add_eval_eq_sup (D : N.L ι) : (A.add_constant_to_bounded D).limit_of_bounded_antitone r = A.limit_of_bounded_antitone r ⊔ pair_shift r D.1 := r.sup A.extract_antitone_from_bounded.anti antitone_const

theorem map_eval_eq_map_sup (t : Matrix κ ι ℤ) : (A.matrix_transform_bounded_forward C t).limit_of_bounded_antitone r = (A.limit_of_bounded_antitone r).map t ⊔ C.limit_of_bounded_antitone r := by
  rw [limit_of_bounded_antitone, limit_of_bounded_antitone, limit_of_bounded_antitone, ← r.map t A.extract_antitone_from_bounded.anti]
  exact r.sup (fun _ _ hq => sub_map_mono t (A.extract_antitone_from_bounded.anti hq)) C.extract_antitone_from_bounded.anti

theorem comap_eval_eq_inf (t : Matrix κ ι ℤ) : (A.mixed_transform C t).limit_of_bounded_antitone r = A.limit_of_bounded_antitone r ⊓ (C.limit_of_bounded_antitone r).reindex_T t := by
  rw [limit_of_bounded_antitone, limit_of_bounded_antitone, limit_of_bounded_antitone, ← r.comap t C.extract_antitone_from_bounded]
  exact r.inf A.extract_antitone_from_bounded (C.extract_antitone_from_bounded.reindex_T t)

theorem shift_antitone_bounded_antitone_constructions (s : ℝ) : Antitone fun q => N.shift s ι (A.a q) := fun _ _ hq => (N.shift s ι).monotone (A.anti hq)

def limit_shift_bounded_antitone_constructions (s : ℝ) : r.N.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι := r.lim fun q => (N.shift s ι (A.a q)).1

variable {A B} in
theorem limit_shift_monotone (s : ℝ) (h : A.limit_of_bounded_antitone r ≤ B.limit_of_bounded_antitone r) : A.limit_shift_bounded_antitone_constructions r s ≤ B.limit_shift_bounded_antitone_constructions r s := by
  refine r.almost_leq_limit (A.shift_antitone_bounded_antitone_constructions s) (B.shift_antitone_bounded_antitone_constructions s) fun q => ?_
  refine distance_structure_entropy_decomposition_determinant.witt_congruence_pair.rel_tendsto_zero_of_domination (r.lim_le_implies_tendsto_rel A.extract_antitone_from_bounded.anti B.extract_antitone_from_bounded.anti h q) (.of_forall fun q' => ?_)
  rw [B.extract_antitone_from_bounded.lim_sup_pow_eq_lim, ← N.rel_shift_invariant s]
  exact N.rel_antimono_right _ le_sup_left

theorem exists_sup_shift (D : N.L ι) : ∃ b ∈ N.L ι, pair_shift r b = A.limit_of_bounded_antitone r ⊔ pair_shift r D.1 := by
  obtain ⟨b, hb, le, lim⟩ := exists_upper_inf (fun q => ((A.add_constant_to_bounded D).a q).2) (A.add_constant_to_bounded D).extract_antitone_from_bounded.anti D fun _ => le_sup_right
  refine ⟨b, hb, ?_⟩
  rw [← add_eval_eq_sup]
  exact le_antisymm (r.mono antitone_const (A.add_constant_to_bounded D).extract_antitone_from_bounded.anti le)
    (r.almost_leq_limit (A.add_constant_to_bounded D).extract_antitone_from_bounded.anti antitone_const fun q =>
      distance_structure_entropy_decomposition_determinant.witt_congruence_pair.rel_tendsto_zero_of_domination lim (.of_forall fun _ => N.rel_antimono_right _ le_sup_left))

theorem rel_as_sup_iSup_bounded_antitone_constructions : r.N.rel (A.limit_of_bounded_antitone r) (B.limit_of_bounded_antitone r) = ⨆ φ : ℕ, r.N.rel (A.limit_of_bounded_antitone r) (B.limit_of_bounded_antitone r ⊔ pair_shift r (N.shifted_tail φ ι)) := by
  refine le_antisymm ?_ (iSup_le fun φ => r.N.rel_antimono_right _ le_sup_left)
  rw [limit_of_bounded_antitone, limit_of_bounded_antitone, r.rel A.extract_antitone_from_bounded.anti B.extract_antitone_from_bounded.anti]
  refine iSup_mono fun q => ?_
  rw [pair_shift, ← r.sup B.extract_antitone_from_bounded.anti antitone_const,
    r.rel A.extract_antitone_from_bounded.anti fun _ _ h => sup_le_sup_right (B.extract_antitone_from_bounded.anti h) _]
  refine le_iSup_of_le q (iInf_mono fun q' => N.rel_antimono_right _ ?_)
  simp only [sub_unit_pow_simp, sup_assoc, sup_idem, le_refl]
end bounded_antitone_sequence

variable (r : homogeneous_eval_membership_relation N.todistance_structure_entropy_decomposition_determinant (lift_to_extended_index N))

theorem eval_range_sup_closed : SupClosed (Set.range fun A : bounded_antitone_sequence N ι => A.limit_of_bounded_antitone r) := by
  classical
  rintro _ ⟨A, rfl⟩ _ ⟨B, rfl⟩
  exact ⟨A.matrix_transform_bounded_forward B 1, by simp only [bounded_antitone_sequence.map_eval_eq_map_sup, Sub.sub_map_one]⟩

theorem eval_range_inf_closed : InfClosed (Set.range fun A : bounded_antitone_sequence N ι => A.limit_of_bounded_antitone r) := by
  classical
  rintro _ ⟨A, rfl⟩ _ ⟨B, rfl⟩
  exact ⟨A.mixed_transform B 1, by simp only [bounded_antitone_sequence.comap_eval_eq_inf, sub_comap_one]⟩

def imC (ι : Type) [Fintype ι] : Sublattice (r.N.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι) :=
  ⟨Set.range fun A : bounded_antitone_sequence N ι => A.limit_of_bounded_antitone r, eval_range_sup_closed r, eval_range_inf_closed r⟩

theorem imC_map_closed (t : Matrix κ ι ℤ) {S : r.N.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι} (hS : S ∈ imC r ι) : S.map t ∈ imC r κ := by
  obtain ⟨A, rfl⟩ := hS
  exact ⟨A.matrix_transform_bounded_forward .app_bot t, by simp only [bounded_antitone_sequence.map_eval_eq_map_sup, bounded_antitone_sequence.bounded_antitone_step_decomposition_bottom, sup_bot_eq]⟩

open Classical in
def power_2 (t : ℝ) (S : r.N.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι) : r.N.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι :=
  if h : ∃ A : bounded_antitone_sequence N ι, A.limit_of_bounded_antitone r = S then h.choose.limit_shift_bounded_antitone_constructions r (-t) else S

theorem shift_sublattice_eval (t : ℝ) (A : bounded_antitone_sequence N ι) : power_2 r t (A.limit_of_bounded_antitone r) = A.limit_shift_bounded_antitone_constructions r (-t) := by
  have h : ∃ B : bounded_antitone_sequence N ι, B.limit_of_bounded_antitone r = A.limit_of_bounded_antitone r := ⟨A, rfl⟩
  rw [power_2, dite_eq_left h]
  exact le_antisymm (bounded_antitone_sequence.limit_shift_monotone r _ h.choose_spec.le) (bounded_antitone_sequence.limit_shift_monotone r _ h.choose_spec.ge)

theorem shift_sublattice_shift_elem (t : ℝ) (A : N.L ι) : power_2 r t (pair_shift r A.1) = pair_shift r (N.shift (-t) ι A).1 := by
  let B : bounded_antitone_sequence N ι := .mk_bounded_antitone (fun _ => A) antitone_const
  rw [show pair_shift r A.1 = B.limit_of_bounded_antitone r from (bounded_antitone_sequence.limit_of_mk_bounded r _ _).symm, shift_sublattice_eval]
  have e : ∀ q : ℕ, (N.shift (-t) ι (B.a q)).1 = (N.shift (-t) ι A).1 ⊔ N.shifted_tail (q - -t) ι :=
    fun q => shift_sup_shifted _ _ A
  refine le_antisymm (r.lim_le_of_pointwise_bound (B.shift_antitone_bounded_antitone_constructions _) antitone_const fun q => ⟨q + ⌈-t⌉₊, ?_⟩)
    (r.mono antitone_const (B.shift_antitone_bounded_antitone_constructions _) fun q => le_sup_left.trans (e q).ge)
  rw [e, sub_unit_pow_simp]
  refine sup_le_sup_left (antitone_filtration_submodule_transfer_2 ?_) _
  push_cast
  linarith [Nat.le_ceil (-t)]

theorem app_scaling_top (φ : ℝ) : power_2 r φ ((pair_shift r N.o).pow ι) = pair_shift r (N.shifted_tail φ ι) := by
  rw [← transfer_pow_eq_pow]
  exact shift_sublattice_shift_elem r φ ⟨_, N.T_o_in_C_unit ι⟩

theorem shift_sup_decomposition_filtration_submodule_transfer_2 (t φ : ℝ) (A : bounded_antitone_sequence N ι) :
    power_2 r t (A.limit_of_bounded_antitone r) ⊔ pair_shift r (N.shifted_tail φ ι) = power_2 r t (A.limit_of_bounded_antitone r ⊔ pair_shift r (N.shifted_tail (φ - t) ι)) := by
  rw [← shifted_element_val (φ - t), ← bounded_antitone_sequence.add_eval_eq_sup, shift_sublattice_eval, shift_sublattice_eval, bounded_antitone_sequence.limit_shift_bounded_antitone_constructions, bounded_antitone_sequence.limit_shift_bounded_antitone_constructions, pair_shift,
    ← r.sup (A := fun q => (N.shift (-t) ι (A.a q)).1) (A.shift_antitone_bounded_antitone_constructions _) antitone_const]
  refine congrArg _ (funext fun q => ?_)
  rw [show (A.add_constant_to_bounded (shifted_element N (φ - t) ι)).a q = A.a q ⊔ shifted_element N (φ - t) ι from rfl, shift_sup_shifted,
    show φ - t - -t = φ by ring]

variable (h : N.admissible_growth)
include h

theorem cone_covering_from_tower (S : ℕ → r.N.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι) (hS : ∀ n, S n ∈ image_sublattice r h ι)
    (step : ∀ n, S n = S (n + 1) ⊔ pair_shift r (N.shifted_tail n ι)) : ∃ T ∈ imC r ι, ∀ n : ℕ, T ⊔ pair_shift r (N.shifted_tail n ι) = S n := by
  choose a ha e using hS
  have chain_backward_step_eq_level_set : ∀ n, a n = a (n + 1) ⊔ N.shifted_tail n ι := fun n => by
    have e' : pair_shift r (a n) = pair_shift r (a (n + 1) ⊔ N.shifted_tail n ι) := by rw [transfer_sup_eq_sup, e, e, ← step]
    exact le_antisymm
      ((transfer_le_iff_le r (basis_member_is_finite_support h ((N.L ι).supClosed (ha _) (mem_L _)))).1 e'.le)
      ((transfer_le_iff_le r (basis_member_is_finite_support h (ha n))).1 e'.ge)
  have tow : AntitoneAboveFiltration (lift_to_extended_index N) a := ⟨antitone_nat_of_succ_le fun q => le_sup_left.trans (chain_backward_step_eq_level_set q).ge,
    fun q => (sub_unit_pow_simp q).le.trans (le_sup_right.trans (chain_backward_step_eq_level_set q).ge)⟩
  let A : bounded_antitone_sequence N ι := .lift_subsequence_to_bounded tow ha
  refine ⟨_, ⟨A, rfl⟩, fun n => ?_⟩
  rw [← shifted_element_val, ← bounded_antitone_sequence.add_eval_eq_sup, ← e]
  refine r.lim_eq_of_eventually_eq (A.add_constant_to_bounded _).extract_antitone_from_bounded.anti antitone_const n fun q hq => ?_
  change a q ⊔ N.shifted_tail n ι = a n
  induction q, hq using Nat.le_induction with
  | base => exact sup_eq_left.2 ((sub_unit_pow_simp n).ge.trans (tow.ge n))
  | succ q hq ih => rw [← ih, chain_backward_step_eq_level_set q, sup_assoc, sup_eq_right.2 (antitone_filtration_submodule_transfer_2 (Nat.cast_le.2 hq))]

def shift_flow_instance : ring_like_structure_on_relation where
  tonorm_structure_entropy_decomposition_determinant := norm r h
  C ι _ := imC r ι
  pointwise_bound ι _ := by
    rintro _ ⟨A, hA, rfl⟩
    exact ⟨.mk_bounded_antitone (fun _ => ⟨A, hA⟩) antitone_const, bounded_antitone_sequence.limit_of_mk_bounded r _ _⟩
  bot_mem' ι _ := ⟨.app_bot, bounded_antitone_sequence.bounded_antitone_step_decomposition_bottom r⟩
  map_preserves t _ := imC_map_closed r t
  inf_map_2 t := by
    rintro _ ⟨A, rfl⟩ _ ⟨B, rfl⟩
    exact ⟨A.mixed_transform B t, A.comap_eval_eq_inf B r t⟩
  sum_submodule_mem_2 S hS T hT := by
    classical
    rw [coproduct_map_sup]
    exact (imC r _).supClosed (imC_map_closed r _ hS) (imC_map_closed r _ hT)
  power_2 t _ _ := power_2 r t
  power_in_span t ι _ := by
    rintro _ ⟨A, rfl⟩
    exact ⟨.mk_bounded_antitone _ (A.shift_antitone_bounded_antitone_constructions (-t)), (bounded_antitone_sequence.limit_of_mk_bounded r _ _).trans (shift_sublattice_eval r t A).symm⟩
  h_power_shift t ι _ S := by
    obtain ⟨A, rfl⟩ := (lattice_order_iso r h ι).surjective S
    exact (shift_sublattice_shift_elem r t A).trans (shift_on_subtype_element r h (-t) A rfl).symm
  infl_bound_via t ht ι _ := by
    rintro _ ⟨A, rfl⟩
    refine (shift_sublattice_eval r t A).trans_le (r.mono (A.shift_antitone_bounded_antitone_constructions _) A.extract_antitone_from_bounded.anti fun q => ?_)
    have := h.chain t ht ι (N.shift (-t) ι (A.a q))
    rwa [← N.shift_add, add_neg_cancel, shift_zero_is_id] at this
  shift_sup_decomposition_filtration_submodule_transfer_2 t φ ι _ := by
    rintro _ ⟨A, rfl⟩
    exact (congrArg _ (app_scaling_top r φ)).trans ((shift_sup_decomposition_filtration_submodule_transfer_2 r t φ A).trans (congrArg (fun X => power_2 r t (_ ⊔ X)) (app_scaling_top r _).symm))
  sup_power_mem φ ι _ := by
    rintro _ ⟨A, rfl⟩
    obtain ⟨b, hb, e⟩ := A.exists_sup_shift r (shifted_element N φ ι)
    exact ⟨b, hb, e.trans (congrArg _ (app_scaling_top r φ).symm)⟩
  relation_power_formula := by
    rintro ι _ _ ⟨A, rfl⟩ _ ⟨B, rfl⟩
    refine (A.rel_as_sup_iSup_bounded_antitone_constructions B r).trans (iSup_congr fun φ => ?_)
    rw [← app_scaling_top, ← r.N.rel_sup_right, ← sup_assoc]
    rfl
  limit S hS step := by
    obtain ⟨T, hT, e⟩ := cone_covering_from_tower r h S hS fun n => (step n).trans (congrArg _ (app_scaling_top r n))
    exact ⟨T, hT, fun n => (congrArg _ (app_scaling_top r n)).trans (e n)⟩
  tails := by
    rintro ι _ _ ⟨A, hA, rfl⟩
    refine (h.tails A hA).congr fun φ => ?_
    rw [← transfer_rel_eq_rel r A (basis_member_is_finite_support h (mem_L _)), ← transfer_rel_eq_rel r _ (basis_member_is_finite_support h hA), ← app_scaling_top, ← app_scaling_top]
    rfl

end entropy_decomposition_determinant.filtration_submodule_transfer
