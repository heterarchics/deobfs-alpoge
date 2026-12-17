module

public import Proofs.modular_lattice_metric
public import Proofs.ultrafilter_limit_diagonalization

@[expose] public section

open Filter Topology
noncomputable section
namespace entropy_decomposition_determinant.ultrapower_asymptotic_quotient
open valued_lattice
universe u

variable {I : Type} (𝒰 : Ultrafilter I) (L : I → Type u) [∀ i, valued_complete_lattice (L i)]

def witt_congruence_pair (a b : ∀ i, L i) : Prop := Tendsto (fun i => join_meet_val_diff (a i) (b i)) 𝒰 (𝓝 0)

variable {𝒰 L}

theorem witt_congruence_pair.weight_dominate {a b : ∀ i, L i} {f : I → ℝ} (hf : Tendsto f 𝒰 (𝓝 0)) (h : ∀ i, join_meet_val_diff (a i) (b i) ≤ f i) :
    witt_congruence_pair 𝒰 L a b := squeeze_zero (fun _ => symmetric_rel_nonneg ..) h hf

theorem witt_congruence_pair.asymptotically_negligible_of_eventually_eq {a b : ∀ i, L i} (h : ∀ᶠ i in (𝒰 : Filter I), a i = b i) : witt_congruence_pair 𝒰 L a b :=
  tendsto_const_nhds.congr' (h.mono fun i hi => by simp only [hi, dist_self_eq_zero_modular_lattice_metric])

theorem witt_congruence_pair.symm {a b : ∀ i, L i} (h : witt_congruence_pair 𝒰 L a b) : witt_congruence_pair 𝒰 L b a := .weight_dominate h fun _ => (dist_comm_modular_lattice_metric_2 ..).le

theorem witt_congruence_pair.trans {a b c : ∀ i, L i} (h : witt_congruence_pair 𝒰 L a b) (h' : witt_congruence_pair 𝒰 L b c) : witt_congruence_pair 𝒰 L a c :=
  .weight_dominate (by simpa using Tendsto.add h h') fun i => triangle_inequality_relation _ (b i) _

theorem witt_congruence_pair.sup_2 {a a' b b' : ∀ i, L i} (h : witt_congruence_pair 𝒰 L a a') (h' : witt_congruence_pair 𝒰 L b b') : witt_congruence_pair 𝒰 L (a ⊔ b) (a' ⊔ b') := by
  have h₁ : witt_congruence_pair 𝒰 L (a ⊔ b) (a' ⊔ b) := .weight_dominate h fun _ => dist_sup_le_dist ..
  have h₂ : witt_congruence_pair 𝒰 L (b ⊔ a') (b' ⊔ a') := .weight_dominate h' fun _ => dist_sup_le_dist ..
  rw [sup_comm b, sup_comm b'] at h₂
  exact h₁.trans h₂

theorem witt_congruence_pair.combine_2 {a a' b b' : ∀ i, L i} (h : witt_congruence_pair 𝒰 L a a') (h' : witt_congruence_pair 𝒰 L b b') : witt_congruence_pair 𝒰 L (a ⊓ b) (a' ⊓ b') := by
  have h₁ : witt_congruence_pair 𝒰 L (a ⊓ b) (a' ⊓ b) := .weight_dominate h fun _ => dist_inf_le_dist ..
  have h₂ : witt_congruence_pair 𝒰 L (b ⊓ a') (b' ⊓ a') := .weight_dominate h' fun _ => dist_inf_le_dist ..
  rw [inf_comm b, inf_comm b'] at h₂
  exact h₁.trans h₂

variable (𝒰 L)

def asymptotic_setoid : Setoid (∀ i, L i) := ⟨witt_congruence_pair 𝒰 L, fun _ => .asymptotically_negligible_of_eventually_eq (.of_forall fun _ => rfl), .symm, .trans⟩

def asymptotic_quotient : Type u := Quotient (asymptotic_setoid 𝒰 L)

variable {L}

def asymptotic_quotient.mk (a : ∀ i, L i) : asymptotic_quotient 𝒰 L := Quotient.mk (asymptotic_setoid 𝒰 L) a

variable {𝒰}

theorem asymptotic_quotient.quotient_mk_surjective : Function.Surjective (asymptotic_quotient.mk 𝒰 (L := L)) := Quotient.mk_surjective

theorem asymptotic_quotient.equivFunOnFinite_symm_vecCons {a b : ∀ i, L i} : asymptotic_quotient.mk 𝒰 a = asymptotic_quotient.mk 𝒰 b ↔ witt_congruence_pair 𝒰 L a b := Quotient.eq

instance : Max (asymptotic_quotient 𝒰 L) := ⟨Quotient.map₂ (· ⊔ ·) fun _ _ h _ _ h' => witt_congruence_pair.sup_2 h h'⟩
instance : Min (asymptotic_quotient 𝒰 L) := ⟨Quotient.map₂ (· ⊓ ·) fun _ _ h _ _ h' => witt_congruence_pair.combine_2 h h'⟩

theorem asymptotic_quotient.quotient_mk_sup (a b : ∀ i, L i) : asymptotic_quotient.mk 𝒰 (a ⊔ b) = asymptotic_quotient.mk 𝒰 a ⊔ asymptotic_quotient.mk 𝒰 b := rfl
theorem asymptotic_quotient.quotient_mk_inf (a b : ∀ i, L i) : asymptotic_quotient.mk 𝒰 (a ⊓ b) = asymptotic_quotient.mk 𝒰 a ⊓ asymptotic_quotient.mk 𝒰 b := rfl

instance : Lattice (asymptotic_quotient 𝒰 L) :=
  Lattice.mk'
    (asymptotic_quotient.quotient_mk_surjective.forall₂.2 fun a b => congrArg (asymptotic_quotient.mk 𝒰) (sup_comm a b))
    (asymptotic_quotient.quotient_mk_surjective.forall₃.2 fun a b c => congrArg (asymptotic_quotient.mk 𝒰) (sup_assoc a b c))
    (asymptotic_quotient.quotient_mk_surjective.forall₂.2 fun a b => congrArg (asymptotic_quotient.mk 𝒰) (inf_comm a b))
    (asymptotic_quotient.quotient_mk_surjective.forall₃.2 fun a b c => congrArg (asymptotic_quotient.mk 𝒰) (inf_assoc a b c))
    (asymptotic_quotient.quotient_mk_surjective.forall₂.2 fun _ _ => congrArg (asymptotic_quotient.mk 𝒰) sup_inf_self)
    (asymptotic_quotient.quotient_mk_surjective.forall₂.2 fun _ _ => congrArg (asymptotic_quotient.mk 𝒰) inf_sup_self)

variable (𝒰 L) in
def asymptotic_quotient.mk_word : LatticeHom (∀ i, L i) (asymptotic_quotient 𝒰 L) := ⟨⟨asymptotic_quotient.mk 𝒰, asymptotic_quotient.quotient_mk_sup⟩, asymptotic_quotient.quotient_mk_inf⟩

theorem asymptotic_quotient.quotient_mk_monotone_ultrapower_asymptotic_quotient_2 : Monotone (asymptotic_quotient.mk 𝒰 (L := L)) := OrderHomClass.mono (asymptotic_quotient.mk_word 𝒰 L)

theorem asymptotic_quotient.quotient_mk_le_of_eventually_le_ultrapower_asymptotic_quotient_2 {a b : ∀ i, L i} (h : ∀ᶠ i in (𝒰 : Filter I), a i ≤ b i) :
    asymptotic_quotient.mk 𝒰 a ≤ asymptotic_quotient.mk 𝒰 b :=
  sup_eq_right.1 (asymptotic_quotient.equivFunOnFinite_symm_vecCons.2 (.asymptotically_negligible_of_eventually_eq (h.mono fun _ hi => sup_eq_right.2 hi)))

instance : BoundedOrder (asymptotic_quotient 𝒰 L) where
  top := asymptotic_quotient.mk 𝒰 ⊤
  le_top := asymptotic_quotient.quotient_mk_surjective.forall.2 fun _ => asymptotic_quotient.quotient_mk_monotone_ultrapower_asymptotic_quotient_2 le_top
  bot := asymptotic_quotient.mk 𝒰 ⊥
  bot_le := asymptotic_quotient.quotient_mk_surjective.forall.2 fun _ => asymptotic_quotient.quotient_mk_monotone_ultrapower_asymptotic_quotient_2 bot_le

theorem monotone_seq_limit_bound_exists {a : ℕ → ∀ i, L i} (ha : Monotone a) {w : ℕ → ℝ}
    (hw : ∀ n, Tendsto (fun i => val (a n i)) 𝒰 (𝓝 (w n))) {M : ℝ} (hM : ∀ n, w n ≤ M) :
    ∃ b : ∀ i, L i, (∀ n, ∀ᶠ i in (𝒰 : Filter I), a n i ≤ b i) ∧
      ∀ k : ℕ, ∀ᶠ i in (𝒰 : Filter I), val (b i) ≤ M + 1 / (k + 1) := by
  obtain ⟨m, hm, hp⟩ := ultrafilter_diagonalization 𝒰 (fun n i => val (a n i) < M + 1 / (n + 1)) fun n =>
    (hw n).eventually (gt_mem_nhds ((hM n).trans_lt (lt_add_of_pos_right _ Nat.one_div_pos_of_nat)))
  have hm' : ∀ n : ℕ, ∀ᶠ i in (𝒰 : Filter I), n < m i := fun n =>
    (hm (n + 1)).mono fun i hi => (Nat.cast_lt.2 n.lt_succ_self).trans_le hi
  refine ⟨fun i => ⨆ n : {n : ℕ // n < m i}, a n i, fun n => (hm' n).mono fun i hi => ?_,
    fun k => (hm' k).mono fun i hi => ?_⟩
  · exact le_iSup (fun n : {n : ℕ // n < m i} => a n i) ⟨n, hi⟩
  · have : Nonempty {n : ℕ // n < m i} := ⟨⟨k, hi⟩⟩
    have mono : Monotone fun n : {n : ℕ // n < m i} => a n i := fun _ _ h => ha h i
    refine (valued_complete_lattice.val_iSup_is_lub mono.directed_le).2 (Set.forall_mem_range.2 fun n => ?_)
    rcases le_total n.1 k with h | h
    · exact (val_monotone_modular_lattice_metric_2 (ha h i)).trans (hp i k hi).le
    · exact (hp i n n.2).le.trans (add_le_add_right (Nat.one_div_le_one_div h) M)

theorem norm_dominated_by_homogeneous {a : ℕ → ∀ i, L i} (ha : Antitone a) {w : ℕ → ℝ}
    (hw : ∀ n, Tendsto (fun i => val (a n i)) 𝒰 (𝓝 (w n))) {M : ℝ} (hM : ∀ n, M ≤ w n) :
    ∃ b : ∀ i, L i, (∀ n, ∀ᶠ i in (𝒰 : Filter I), b i ≤ a n i) ∧
      ∀ k : ℕ, ∀ᶠ i in (𝒰 : Filter I), M - 1 / (k + 1) ≤ val (b i) := by
  obtain ⟨m, hm, hp⟩ := ultrafilter_diagonalization 𝒰 (fun n i => M - 1 / (n + 1) < val (a n i)) fun n =>
    (hw n).eventually (lt_mem_nhds ((sub_lt_self _ Nat.one_div_pos_of_nat).trans_le (hM n)))
  have hm' : ∀ n : ℕ, ∀ᶠ i in (𝒰 : Filter I), n < m i := fun n =>
    (hm (n + 1)).mono fun i hi => (Nat.cast_lt.2 n.lt_succ_self).trans_le hi
  refine ⟨fun i => ⨅ n : {n : ℕ // n < m i}, a n i, fun n => (hm' n).mono fun i hi => ?_,
    fun k => (hm' k).mono fun i hi => ?_⟩
  · exact iInf_le (fun n : {n : ℕ // n < m i} => a n i) ⟨n, hi⟩
  · have : Nonempty {n : ℕ // n < m i} := ⟨⟨k, hi⟩⟩
    have anti : Antitone fun n : {n : ℕ // n < m i} => a n i := fun _ _ h => ha h i
    refine (valued_complete_lattice.val_iInf_is_glb anti.directed_ge).2 (Set.forall_mem_range.2 fun n => ?_)
    rcases le_total n.1 k with h | h
    · exact (hp i k hi).le.trans (val_monotone_modular_lattice_metric_2 (ha h i))
    · exact (sub_le_sub_left (Nat.one_div_le_one_div h) M).trans (hp i n n.2).le

theorem asymptotic_quotient.monotone_lift_to_representatives {A : ℕ → asymptotic_quotient 𝒰 L} (hA : Monotone A) :
    ∃ a : ℕ → ∀ i, L i, Monotone a ∧ ∀ n, asymptotic_quotient.mk 𝒰 (a n) = A n := by
  choose r hr using fun n => asymptotic_quotient.quotient_mk_surjective (A n)
  refine ⟨partialSups r, (partialSups r).monotone, fun n => ?_⟩
  induction n with
  | zero => exact hr 0
  | succ n ih =>
    rw [partialSups_add_one, asymptotic_quotient.quotient_mk_sup, ih, hr]
    exact sup_eq_right.2 (hA n.le_succ)

theorem asymptotic_quotient.antitone_lift_to_representatives {A : ℕ → asymptotic_quotient 𝒰 L} (hA : Antitone A) :
    ∃ a : ℕ → ∀ i, L i, Antitone a ∧ ∀ n, asymptotic_quotient.mk 𝒰 (a n) = A n := by
  choose r hr using fun n => asymptotic_quotient.quotient_mk_surjective (A n)
  refine ⟨fun n => n.rec (r 0) fun k c => c ⊓ r (k + 1), antitone_nat_of_succ_le fun _ => inf_le_left, fun n => ?_⟩
  induction n with
  | zero => exact hr 0
  | succ n ih =>
    rw [asymptotic_quotient.quotient_mk_inf, ih, hr]
    exact inf_eq_right.2 (hA n.le_succ)

variable {C : ℝ} (hC : ∀ᶠ i in (𝒰 : Filter I), top_val (L i) ≤ C)
include hC

theorem val_tendsto_ultrafilter_limit (a : ∀ i, L i) : Tendsto (fun i => val (a i)) 𝒰 (𝓝 (ultrafilter_limit_ennreal 𝒰 fun i => val (a i))) :=
  ultrafilter_limit_tendsto_ultrafilter_limit_completeness 𝒰 (hC.mono fun _ hi => (abs_of_nonneg (valued_complete_lattice.padic_val_nonneg_from_norm_bound _)).trans_le ((valued_complete_lattice.val_le_top _).trans hi))

theorem witt_congruence_pair.ultrafilter_val_eq_of_equiv {a b : ∀ i, L i} (h : witt_congruence_pair 𝒰 L a b) :
    (ultrafilter_limit_ennreal 𝒰 fun i => val (a i)) = ultrafilter_limit_ennreal 𝒰 fun i => val (b i) :=
  sub_eq_zero.1 <| abs_nonpos_iff.1 <| le_of_tendsto_of_tendsto'
    ((val_tendsto_ultrafilter_limit hC a).sub (val_tendsto_ultrafilter_limit hC b)).abs h fun _ => abs_val_diff_le_dist_modular_lattice_metric_2 ..

def asymptotic_quotient.val : asymptotic_quotient 𝒰 L → ℝ := Quotient.lift (fun a => ultrafilter_limit_ennreal 𝒰 fun i => entropy_decomposition_determinant.val (a i)) fun _ _ h => witt_congruence_pair.ultrafilter_val_eq_of_equiv hC h

theorem asymptotic_quotient.tendsto_val (a : ∀ i, L i) : Tendsto (fun i => entropy_decomposition_determinant.val (a i)) 𝒰 (𝓝 (asymptotic_quotient.val hC (asymptotic_quotient.mk 𝒰 a))) :=
  val_tendsto_ultrafilter_limit hC a

theorem asymptotic_quotient.val_add_lattice (A B : asymptotic_quotient 𝒰 L) : asymptotic_quotient.val hC (A ⊔ B) + asymptotic_quotient.val hC (A ⊓ B) = asymptotic_quotient.val hC A + asymptotic_quotient.val hC B := by
  obtain ⟨a, rfl⟩ := asymptotic_quotient.quotient_mk_surjective A
  obtain ⟨b, rfl⟩ := asymptotic_quotient.quotient_mk_surjective B
  exact tendsto_nhds_unique ((asymptotic_quotient.tendsto_val hC (a ⊔ b)).add (asymptotic_quotient.tendsto_val hC (a ⊓ b)))
    (((asymptotic_quotient.tendsto_val hC a).add (asymptotic_quotient.tendsto_val hC b)).congr fun i => (valued_lattice.val_add_lattice (a i) (b i)).symm)

theorem asymptotic_quotient.strict : StrictMono (asymptotic_quotient.val hC) := by
  intro A B hAB
  obtain ⟨a, rfl⟩ := asymptotic_quotient.quotient_mk_surjective A
  obtain ⟨b, rfl⟩ := asymptotic_quotient.quotient_mk_surjective B
  have hb : asymptotic_quotient.mk 𝒰 (a ⊔ b) = asymptotic_quotient.mk 𝒰 b := sup_eq_right.2 hAB.le
  rw [← hb] at hAB ⊢
  have hd : Tendsto (fun i => join_meet_val_diff (a i) ((a ⊔ b) i)) 𝒰 (𝓝 (asymptotic_quotient.val hC (asymptotic_quotient.mk 𝒰 (a ⊔ b)) - asymptotic_quotient.val hC (asymptotic_quotient.mk 𝒰 a))) :=
    ((asymptotic_quotient.tendsto_val hC (a ⊔ b)).sub (asymptotic_quotient.tendsto_val hC a)).congr fun i => (dist_eq_rank_sub le_sup_left).symm
  refine sub_pos.1 ((ge_of_tendsto' hd fun _ => symmetric_rel_nonneg ..).lt_of_ne fun h => hAB.ne (asymptotic_quotient.equivFunOnFinite_symm_vecCons.2 ?_))
  rwa [← h] at hd

theorem asymptotic_quotient.up (A : ℕ → asymptotic_quotient 𝒰 L) (hA : Monotone A) (hb : BddAbove (Set.range fun n => asymptotic_quotient.val hC (A n))) :
    ∃ B, (∀ n, A n ≤ B) ∧ Tendsto (fun n => asymptotic_quotient.val hC (A n)) atTop (𝓝 (asymptotic_quotient.val hC B)) := by
  obtain ⟨a, ha, hr⟩ := asymptotic_quotient.monotone_lift_to_representatives hA
  obtain rfl : A = fun n => asymptotic_quotient.mk 𝒰 (a n) := funext fun n => (hr n).symm
  obtain ⟨b, hab, frame_derivative_formula⟩ := monotone_seq_limit_bound_exists ha (fun n => asymptotic_quotient.tendsto_val hC (a n)) (le_ciSup hb)
  have hle : ∀ n, asymptotic_quotient.mk 𝒰 (a n) ≤ asymptotic_quotient.mk 𝒰 b := fun n => asymptotic_quotient.quotient_mk_le_of_eventually_le_ultrapower_asymptotic_quotient_2 (hab n)
  refine ⟨asymptotic_quotient.mk 𝒰 b, hle, ?_⟩
  suffices h : asymptotic_quotient.val hC (asymptotic_quotient.mk 𝒰 b) = ⨆ n, asymptotic_quotient.val hC (asymptotic_quotient.mk 𝒰 (a n)) from
    h ▸ tendsto_atTop_ciSup ((asymptotic_quotient.strict hC).monotone.comp hA) hb
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (ciSup_le fun n => (asymptotic_quotient.strict hC).monotone (hle n))
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  exact (le_of_tendsto (asymptotic_quotient.tendsto_val hC b) (frame_derivative_formula k)).trans (add_le_add_right hk.le _)

theorem asymptotic_quotient.val_tendsto_inf (A : ℕ → asymptotic_quotient 𝒰 L) (hA : Antitone A) (hb : BddBelow (Set.range fun n => asymptotic_quotient.val hC (A n))) :
    ∃ B, (∀ n, B ≤ A n) ∧ Tendsto (fun n => asymptotic_quotient.val hC (A n)) atTop (𝓝 (asymptotic_quotient.val hC B)) := by
  obtain ⟨a, ha, hr⟩ := asymptotic_quotient.antitone_lift_to_representatives hA
  obtain rfl : A = fun n => asymptotic_quotient.mk 𝒰 (a n) := funext fun n => (hr n).symm
  obtain ⟨b, hab, frame_derivative_formula⟩ := norm_dominated_by_homogeneous ha (fun n => asymptotic_quotient.tendsto_val hC (a n)) (ciInf_le hb)
  have hle : ∀ n, asymptotic_quotient.mk 𝒰 b ≤ asymptotic_quotient.mk 𝒰 (a n) := fun n => asymptotic_quotient.quotient_mk_le_of_eventually_le_ultrapower_asymptotic_quotient_2 (hab n)
  refine ⟨asymptotic_quotient.mk 𝒰 b, hle, ?_⟩
  suffices h : asymptotic_quotient.val hC (asymptotic_quotient.mk 𝒰 b) = ⨅ n, asymptotic_quotient.val hC (asymptotic_quotient.mk 𝒰 (a n)) from
    h ▸ tendsto_atTop_ciInf ((asymptotic_quotient.strict hC).monotone.comp_antitone hA) hb
  refine le_antisymm (le_ciInf fun n => (asymptotic_quotient.strict hC).monotone (hle n)) (le_of_forall_sub_le fun ε hε => ?_)
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  exact (sub_le_sub_left hk.le _).trans (ge_of_tendsto (asymptotic_quotient.tendsto_val hC b) (frame_derivative_formula k))

@[reducible] def asymptotic_quotient.to_riesz_norm_instance : valued_lattice (asymptotic_quotient 𝒰 L) where
  val := asymptotic_quotient.val hC
  val_add_lattice := asymptotic_quotient.val_add_lattice hC
  strict := asymptotic_quotient.strict hC
  up := asymptotic_quotient.up hC
  down := asymptotic_quotient.val_tendsto_inf hC

theorem asymptotic_quotient.val_bot_eq_zero_ultrapower_asymptotic_quotient_2 : asymptotic_quotient.val hC ⊥ = 0 :=
  ultrafilter_val_eq_of_equiv (tendsto_const_nhds.congr fun _ => valued_complete_lattice.val_bot.symm)

@[reducible] def asymptotic_quotient.to_riesz_norm : valued_complete_lattice (asymptotic_quotient 𝒰 L) := @valued_complete_lattice.bounded_order_from_valued_lattice_interval_properties_2 _ _ _ (asymptotic_quotient.to_riesz_norm_instance hC) (asymptotic_quotient.val_bot_eq_zero_ultrapower_asymptotic_quotient_2 hC)

end entropy_decomposition_determinant.ultrapower_asymptotic_quotient
