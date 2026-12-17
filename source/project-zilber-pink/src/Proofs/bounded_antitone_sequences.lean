module
public import Proofs.submodule_transfer_decay

@[expose] public section

open Filter Topology
open scoped ENNReal
noncomputable section
namespace entropy_decomposition_determinant.coeff_ratio_eq
open matroid_structure_entropy_decomposition_determinant_4 matroid_structure_entropy_decomposition_determinant_4.Sub
variable {N : admissible_lattice_structure_entropy_decomposition_determinant_3.{0} ℤ} {ι κ : Type} [Fintype ι] [Fintype κ]

private theorem rel_join_le_left {M : distance_structure_entropy_decomposition_determinant.{0} ℤ} (X Y Z : M.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι) : M.rel X (Y ⊔ Z) ≤ M.rel X Y := by
  simpa [M.rel_zero_of_le (le_sup_left : Y ≤ Y ⊔ Z)] using M.rel_triangle_ineq X Y (Y ⊔ Z)

variable (N ι) in
structure bounded_antitone_sequence where
  a : ℕ → N.L ι
  anti : Antitone a
  ge : ∀ q : ℕ, shifted_element N q ι ≤ a q

namespace bounded_antitone_sequence
variable (A B : bounded_antitone_sequence N ι) (C : bounded_antitone_sequence N κ)

theorem exists_bounded_family : AntitoneAboveFiltration (lift_to_extended_index N) fun q => (A.a q).1 :=
  ⟨fun _ _ h => A.anti h, fun q => (pow_eq_2 q).le.trans (A.ge q)⟩

def mk_bounded_antitone (a : ℕ → N.L ι) (h : Antitone a) : bounded_antitone_sequence N ι where
  a q := a q ⊔ shifted_element N q ι
  anti _ _ hq := sup_le_sup (h hq) (shift_antitone_filtration_submodule_transfer (Nat.cast_le.2 hq))
  ge _ := le_sup_right

def bot_2 : bounded_antitone_sequence N ι := ⟨fun q => shifted_element N q ι, fun _ _ hq => shift_antitone_filtration_submodule_transfer (Nat.cast_le.2 hq), fun _ => le_rfl⟩

def add_constant_to_bounded (D : N.L ι) : bounded_antitone_sequence N ι :=
  ⟨fun q => A.a q ⊔ D, fun _ _ hq => sup_le_sup_right (A.anti hq) D, fun q => (A.ge q).trans le_sup_left⟩

def lift_subsequence_to_bounded {s : ℕ → N.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι} (hs : AntitoneAboveFiltration (lift_to_extended_index N) s) (mem : ∀ q, s q ∈ N.L ι) : bounded_antitone_sequence N ι :=
  ⟨fun q => ⟨s q, mem q⟩, hs.anti, fun q => Subtype.coe_le_coe.1 ((pow_eq_2 q).ge.trans (hs.ge q))⟩

theorem exists_bounded_family_mapped (t : Matrix κ ι ℤ) : AntitoneAboveFiltration (lift_to_extended_index N) fun q => (A.a q).1.map t ⊔ (C.a q).1 :=
  ⟨fun _ _ h => sup_le_sup (sub_map_mono t (A.exists_bounded_family.anti h)) (C.exists_bounded_family.anti h), fun q => le_sup_of_le_right (C.exists_bounded_family.ge q)⟩

def matrix_transform_bounded_forward (t : Matrix κ ι ℤ) : bounded_antitone_sequence N κ :=
  lift_subsequence_to_bounded (A.exists_bounded_family_mapped C t) fun q => N.map_sup_mem_2 t _ (A.a q).2 _ (C.a q).2

def mixed_transform (t : Matrix κ ι ℤ) : bounded_antitone_sequence N ι :=
  lift_subsequence_to_bounded (A.exists_bounded_family.good_map_inter (C.exists_bounded_family.preimage_2 t)) fun q => N.Q_preserved_under_inf_preimage t _ (A.a q).2 _ (C.a q).2

variable (r : structure_lt_m N.todistance_structure_entropy_decomposition_determinant (lift_to_extended_index N))

def ultralimit : r.N.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι := r.lim fun q => (A.a q).1

theorem antitone_limit_eq_lim (a : ℕ → N.L ι) (h : Antitone a) : (mk_bounded_antitone a h).ultralimit r = r.lim fun q => (a q).1 := by
  have e := structure_lt_m.lim_sup_pow_eq_lim antitone_filtration_submodule_transfer_3 r (A := fun q => (a q).1) fun _ _ hq => h hq
  simp only [pow_eq_2] at e
  exact e

theorem bottom_limit_is_bot : (bot_2 : bounded_antitone_sequence N ι).ultralimit r = ⊥ := by
  have e := structure_lt_m.lim_sup_pow_eq_lim antitone_filtration_submodule_transfer_3 r (A := fun _ => (⊥ : N.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι)) antitone_const
  simp only [bot_sup_eq, pow_eq_2, r.bot] at e
  exact e

theorem limit_of_decomposition_bounded_antitone_constructions_2 (D : N.L ι) : (A.add_constant_to_bounded D).ultralimit r = A.ultralimit r ⊔ pair_shift r D.1 :=
  r.sup A.exists_bounded_family.anti antitone_const

theorem limit_of_decomposition_bounded_antitone_constructions_3 (t : Matrix κ ι ℤ) : (A.matrix_transform_bounded_forward C t).ultralimit r = (A.ultralimit r).map t ⊔ C.ultralimit r :=
  (r.sup (fun _ _ h => sub_map_mono t (A.exists_bounded_family.anti h)) C.exists_bounded_family.anti).trans
    (congrArg (· ⊔ C.ultralimit r) (r.map t A.exists_bounded_family.anti))

theorem limit_of_decomposition_bounded_antitone_constructions_4 (t : Matrix κ ι ℤ) : (A.mixed_transform C t).ultralimit r = A.ultralimit r ⊓ (C.ultralimit r).preimage_2 t :=
  (r.inf A.exists_bounded_family (C.exists_bounded_family.preimage_2 t)).trans (congrArg (A.ultralimit r ⊓ ·) (r.comap t C.exists_bounded_family))

theorem shift_preserves_antitone (s : ℝ) : Antitone fun q => N.shift s ι (A.a q) := (N.shift s ι).monotone.comp_antitone A.anti

def limit_shift_bounded_antitone_constructions (s : ℝ) : r.N.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι := r.lim fun q => (N.shift s ι (A.a q)).1

variable {A B} in
theorem le_imp_le (s : ℝ) (h : A.ultralimit r ≤ B.ultralimit r) : A.limit_shift_bounded_antitone_constructions r s ≤ B.limit_shift_bounded_antitone_constructions r s := by
  refine r.le_of_pointwise_limit (A.shift_preserves_antitone s) (B.shift_preserves_antitone s) fun q => ?_
  have t := r.tov_tendsto_of_lim_le A.exists_bounded_family.anti B.exists_bounded_family.anti h q
  rw [B.exists_bounded_family.lim_sup_pow_eq_lim q] at t
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds t (fun _ => bot_le) fun _ => ?_
  exact (rel_join_le_left _ _ _).trans (N.rel_shift_invariant s ι _ _).le

theorem exists_b_join (D : N.L ι) : ∃ b ∈ N.L ι, pair_shift r b = A.ultralimit r ⊔ pair_shift r D.1 := by
  have anti := (A.add_constant_to_bounded D).exists_bounded_family.anti
  obtain ⟨b, hb, le, lim⟩ :=
    exists_inf_of_dense_pair (fun n => ((A.add_constant_to_bounded D).a n).2) anti D fun _ => Subtype.coe_le_coe.2 le_sup_right
  refine ⟨b, hb, (le_antisymm (r.mono antitone_const anti le)
    (r.le_of_pointwise_limit anti antitone_const fun q => ?_)).trans (A.limit_of_decomposition_bounded_antitone_constructions_2 r D)⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim (fun _ => bot_le)
    fun _ => rel_join_le_left _ _ _

theorem rel_as_iSup : r.N.rel (A.ultralimit r) (B.ultralimit r) = ⨆ φ : ℕ, r.N.rel (A.ultralimit r) (B.ultralimit r ⊔ pair_shift r (N.shifted_tail φ ι)) := by
  refine le_antisymm ((r.rel A.exists_bounded_family.anti B.exists_bounded_family.anti).trans_le (iSup_le fun q => le_iSup_of_le q ?_))
    (iSup_le fun _ => rel_join_le_left _ _ _)
  have hB : Antitone fun q' => (B.a q').1 ⊔ N.shifted_tail q ι := fun _ _ h => sup_le_sup_right (B.exists_bounded_family.anti h) _
  have e : B.ultralimit r ⊔ pair_shift r (N.shifted_tail q ι) = r.lim fun q' => (B.a q').1 ⊔ N.shifted_tail q ι :=
    (r.sup B.exists_bounded_family.anti antitone_const).symm
  rw [e]
  refine le_of_le_of_eq (le_iSup_of_le q (le_of_eq ?_)) (r.rel A.exists_bounded_family.anti hB).symm
  beta_reduce
  rw [pow_eq_2, sup_assoc, sup_idem]
end bounded_antitone_sequence

variable (r : structure_lt_m N.todistance_structure_entropy_decomposition_determinant (lift_to_extended_index N))

theorem range_sup_closed : SupClosed (Set.range fun A : bounded_antitone_sequence N ι => A.ultralimit r) := by
  rintro _ ⟨A, rfl⟩ _ ⟨B, rfl⟩
  exact ⟨bounded_antitone_sequence.mk_bounded_antitone (fun q => A.a q ⊔ B.a q) fun _ _ h => sup_le_sup (A.anti h) (B.anti h),
    (bounded_antitone_sequence.antitone_limit_eq_lim r _ _).trans (r.sup A.exists_bounded_family.anti B.exists_bounded_family.anti)⟩

theorem range_inf_closed : InfClosed (Set.range fun A : bounded_antitone_sequence N ι => A.ultralimit r) := by
  rintro _ ⟨A, rfl⟩ _ ⟨B, rfl⟩
  exact ⟨⟨fun q => A.a q ⊓ B.a q, fun _ _ h => inf_le_inf (A.anti h) (B.anti h), fun q => le_inf (A.ge q) (B.ge q)⟩,
    r.inf A.exists_bounded_family B.exists_bounded_family⟩

def imC (ι : Type) [Fintype ι] : Sublattice (r.N.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι) :=
  ⟨Set.range fun A : bounded_antitone_sequence N ι => A.ultralimit r, range_sup_closed r, range_inf_closed r⟩

private theorem mem_imC (D : N.L ι) : pair_shift r D.1 ∈ imC r ι :=
  ⟨_, bounded_antitone_sequence.antitone_limit_eq_lim r (fun _ => D) antitone_const⟩

theorem map_preserves_imC (t : Matrix κ ι ℤ) {S : r.N.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι} (hS : S ∈ imC r ι) : S.map t ∈ imC r κ := by
  obtain ⟨A, rfl⟩ := hS
  exact ⟨A.matrix_transform_bounded_forward bounded_antitone_sequence.bot_2 t, (A.limit_of_decomposition_bounded_antitone_constructions_3 _ r t).trans (by rw [bounded_antitone_sequence.bottom_limit_is_bot, sup_bot_eq])⟩

open Classical in
def nat_poly_bound_growth_bound_predicates (t : ℝ) (S : r.N.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι) : r.N.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι :=
  if h : ∃ A : bounded_antitone_sequence N ι, A.ultralimit r = S then h.choose.limit_shift_bounded_antitone_constructions r (-t) else S

theorem neg_t (t : ℝ) (A : bounded_antitone_sequence N ι) : nat_poly_bound_growth_bound_predicates r t (A.ultralimit r) = A.limit_shift_bounded_antitone_constructions r (-t) := by
  have h : ∃ B : bounded_antitone_sequence N ι, B.ultralimit r = A.ultralimit r := ⟨A, rfl⟩
  simp only [nat_poly_bound_growth_bound_predicates, h, ↓reduceDIte]
  exact le_antisymm (bounded_antitone_sequence.le_imp_le r _ h.choose_spec.le) (bounded_antitone_sequence.le_imp_le r _ h.choose_spec.ge)

private theorem lim_shifted_seq_is_bot (c : ℝ) : r.lim (fun q : ℕ => N.shifted_tail (q - c) ι) = ⊥ := by
  refine le_bot_iff.1 ((r.lim_le_of_pointwise_bound (fun _ _ h => shift_antitone_filtration_submodule_transfer (sub_le_sub_right (Nat.cast_le.2 h) c))
    antitone_const fun q => ⟨q + ⌈c⌉₊, ?_⟩).trans_eq (r.bot ι))
  rw [bot_sup_eq, pow_eq_2]
  exact shift_antitone_filtration_submodule_transfer (show (q : ℝ) ≤ ((q + ⌈c⌉₊ : ℕ) : ℝ) - c by push_cast; linarith [Nat.le_ceil c])

theorem shift_filtration_submodule_transfer (t : ℝ) (A : N.L ι) : nat_poly_bound_growth_bound_predicates r t (pair_shift r A.1) = pair_shift r (N.shift (-t) ι A).1 := by
  have e : pair_shift r A.1 = (bounded_antitone_sequence.mk_bounded_antitone (fun _ => A) antitone_const).ultralimit r := (bounded_antitone_sequence.antitone_limit_eq_lim r _ _).symm
  rw [e, neg_t]
  refine (congrArg r.lim (funext fun q => shift_sup_decomposition_filtration_submodule_transfer_3 (-t) q A)).trans
    ((r.sup antitone_const fun _ _ h => shift_antitone_filtration_submodule_transfer (sub_le_sub_right (Nat.cast_le.2 h) _)).trans ?_)
  rw [lim_shifted_seq_is_bot, sup_bot_eq]
  rfl

theorem smul_pow_decomposition (φ : ℝ) : nat_poly_bound_growth_bound_predicates r φ ((pair_shift r N.o).pow ι) = pair_shift r (N.shifted_tail φ ι) := by
  rw [← commutes_with_pow]
  exact shift_filtration_submodule_transfer r φ ⟨_, N.o_in_C_unit ι⟩

theorem join_shift (t φ : ℝ) (A : bounded_antitone_sequence N ι) :
    nat_poly_bound_growth_bound_predicates r t (A.ultralimit r) ⊔ pair_shift r (N.shifted_tail φ ι) = nat_poly_bound_growth_bound_predicates r t (A.ultralimit r ⊔ pair_shift r (N.shifted_tail (φ - t) ι)) := by
  have e := A.limit_of_decomposition_bounded_antitone_constructions_2 r (shifted_element N (φ - t) ι)
  rw [shifted_element_val] at e
  rw [← e, neg_t, neg_t]
  refine (r.sup (A.shift_preserves_antitone (-t)) antitone_const).symm.trans (congrArg r.lim (funext fun q => ?_))
  refine Eq.trans ?_ (shift_sup_decomposition_filtration_submodule_transfer_3 (-t) (φ - t) (A.a q)).symm
  rw [sub_neg_eq_add, sub_add_cancel]

variable (h : N.chain_and_tails_property)
include h

theorem limit_exists_in_imC (S : ℕ → r.N.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι) (hS : ∀ n, S n ∈ image_sublattice r h ι)
    (step : ∀ n, S n = S (n + 1) ⊔ pair_shift r (N.shifted_tail n ι)) : ∃ T ∈ imC r ι, ∀ n : ℕ, T ⊔ pair_shift r (N.shifted_tail n ι) = S n := by
  choose D hD e using hS
  have key : ∀ n, D n = D (n + 1) ⊔ N.shifted_tail n ι := fun n => by
    have m := (N.L ι).sup_mem (hD (n + 1)) (mem_L (n : ℝ))
    have e' : pair_shift r (D n) = pair_shift r (D (n + 1) ⊔ N.shifted_tail n ι) := by rw [distributes_over_sup_filtration_submodule_transfer, e, e]; exact step n
    exact le_antisymm ((map_le_iff_filtration_submodule_transfer r (membership_implies_filtration_submodule_transfer h m)).1 e'.le) ((map_le_iff_filtration_submodule_transfer r (membership_implies_filtration_submodule_transfer h (hD n))).1 e'.ge)
  have ge : ∀ n : ℕ, N.shifted_tail n ι ≤ D n := fun n => by rw [key n]; exact le_sup_right
  have anti : Antitone D := antitone_nat_of_succ_le fun n => by rw [key n]; exact le_sup_left
  refine ⟨(bounded_antitone_sequence.lift_subsequence_to_bounded (s := D) ⟨anti, fun q => (pow_eq_2 q).trans_le (ge q)⟩ hD).ultralimit r, ⟨_, rfl⟩, fun n => ?_⟩
  have tail : ∀ q, n ≤ q → D q ⊔ N.shifted_tail n ι = D n := fun q hq => by
    induction q, hq using Nat.le_induction with
    | base => exact sup_eq_left.2 (ge n)
    | succ q hq ih =>
      rw [← ih, key q, sup_assoc, sup_eq_right.2 (shift_antitone_filtration_submodule_transfer (Nat.cast_le.2 hq) : N.shifted_tail q ι ≤ N.shifted_tail n ι)]
  rw [← e n]
  exact (r.sup anti antitone_const).symm.trans
    (r.tov_lim_eq_of_eventually_eq (fun _ _ hab => sup_le_sup_right (anti hab) _) antitone_const n tail)

def root_map_closed_map : ring_like_structure_on_relation where
  toadmissible_lattice_structure_entropy_decomposition_determinant_3 := norm r h
  C ι _ := imC r ι
  pointwise_bound ι _ := by
    rintro _ ⟨D, hD, rfl⟩
    exact mem_imC r ⟨D, hD⟩
  bot_mem' ι _ := ⟨bounded_antitone_sequence.bot_2, bounded_antitone_sequence.bottom_limit_is_bot r⟩
  map_preserves t _ := map_preserves_imC r t
  inf_map_2 t := by
    rintro _ ⟨A, rfl⟩ _ ⟨B, rfl⟩
    exact ⟨A.mixed_transform B t, A.limit_of_decomposition_bounded_antitone_constructions_4 B r t⟩
  sum_submodule_mem_2 S hS T hT := by
    classical
    rw [coproduct_map_sup]
    exact (imC r _).sup_mem (map_preserves_imC r _ hS) (map_preserves_imC r _ hT)
  nat_poly_bound_growth_bound_predicates t _ _ := nat_poly_bound_growth_bound_predicates r t
  power_in_span t ι _ := by
    rintro _ ⟨A, rfl⟩
    show nat_poly_bound_growth_bound_predicates r t (A.ultralimit r) ∈ imC r ι
    rw [neg_t]
    exact ⟨_, bounded_antitone_sequence.antitone_limit_eq_lim r _ (A.shift_preserves_antitone (-t))⟩
  h_power_shift t ι _ S := by
    obtain ⟨D, rfl⟩ := (order_iso r h ι).surjective S
    show nat_poly_bound_growth_bound_predicates r t (order_iso r h ι D).1 = (shift_conjugated_by_iso r h (-t) ι (order_iso r h ι D)).1
    rw [shift_commutes_iso, order_iso_coe_eq_image, order_iso_coe_eq_image]
    exact shift_filtration_submodule_transfer r t D
  infl_bound_via t ht ι _ := by
    rintro _ ⟨A, rfl⟩
    show nat_poly_bound_growth_bound_predicates r t (A.ultralimit r) ≤ A.ultralimit r
    rw [neg_t]
    exact r.mono (A.shift_preserves_antitone _) A.exists_bounded_family.anti fun q =>
      (h.chain t ht ι _).trans_eq (by rw [← N.shift_add, add_neg_cancel, shift_zero_eq_id_lattice_rank_shift_3])
  join_shift t φ ι _ := by
    rintro _ ⟨A, rfl⟩
    dsimp only [norm]
    rw [smul_pow_decomposition, smul_pow_decomposition]
    exact join_shift r t φ A
  sup_power_mem φ ι _ := by
    rintro _ ⟨A, rfl⟩
    obtain ⟨b, hb, e⟩ := A.exists_b_join r (shifted_element N φ ι)
    exact ⟨b, hb, e.trans (congrArg _ (smul_pow_decomposition r φ).symm)⟩
  rel_pow_join_formula := by
    rintro ι _ _ ⟨A, rfl⟩ _ ⟨B, rfl⟩
    show r.N.rel (A.ultralimit r) (B.ultralimit r) = ⨆ φ : ℕ, r.N.rel (A.ultralimit r ⊔ B.ultralimit r ⊔ nat_poly_bound_growth_bound_predicates r φ ((pair_shift r N.o).pow ι))
      (B.ultralimit r ⊔ nat_poly_bound_growth_bound_predicates r φ ((pair_shift r N.o).pow ι))
    refine (A.rel_as_iSup B r).trans (iSup_congr fun φ => ?_)
    rw [smul_pow_decomposition, sup_assoc, distance_structure_entropy_decomposition_determinant.rel_sup_right_eq_submodule_relation_properties]
  limit S hS step := by
    dsimp only [norm] at hS step ⊢
    simp only [smul_pow_decomposition] at step ⊢
    exact limit_exists_in_imC r h S hS step
  tails := by
    rintro ι _ _ ⟨D, hD, rfl⟩
    dsimp only [norm]
    refine Tendsto.congr (fun φ => ?_) (h.tails D hD)
    rw [smul_pow_decomposition, smul_pow_decomposition, rel_map_eq r _ (membership_implies_filtration_submodule_transfer h (mem_L _)), rel_map_eq r _ (membership_implies_filtration_submodule_transfer h hD)]

end entropy_decomposition_determinant.coeff_ratio_eq
