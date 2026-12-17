module

public import Proofs.modular_lattice_metric
public import Proofs.ultrafilter_limit_selection

@[expose] public section

open Filter Topology
noncomputable section
namespace entropy_decomposition_determinant.ultrapower_asymptotic_quotient
open valued_lattice
universe u

variable {I : Type} (𝒰 : Ultrafilter I) (L : I → Type u) [∀ i, valued_complete_lattice (L i)]

def corner_distance_structure (a b : ∀ i, L i) : Prop := Tendsto (fun i => D1_lt_d (a i) (b i)) 𝒰 (𝓝 0)

variable {𝒰 L}

theorem corner_distance_structure.monotone_first {a b : ∀ i, L i} {f : I → ℝ} (hf : Tendsto f 𝒰 (𝓝 0))
    (h : ∀ i, D1_lt_d (a i) (b i) ≤ f i) :
    corner_distance_structure 𝒰 L a b :=
  squeeze_zero (fun _ => dist_nonneg_modular_lattice_metric _ _) h hf

theorem corner_distance_structure.almost_le_of_eventually_eq {a b : ∀ i, L i} (h : ∀ᶠ i in (𝒰 : Filter I), a i = b i) :
    corner_distance_structure 𝒰 L a b :=
  tendsto_const_nhds.congr' (h.mono fun _ hi => by simp only [hi, dist_self_eq_zero_modular_lattice_metric])

theorem corner_distance_structure.symm {a b : ∀ i, L i} (h : corner_distance_structure 𝒰 L a b) : corner_distance_structure 𝒰 L b a :=
  Tendsto.congr (fun _ => dist_comm_modular_lattice_metric_3 _ _) h

theorem corner_distance_structure.trans {a b c : ∀ i, L i} (h : corner_distance_structure 𝒰 L a b) (h' : corner_distance_structure 𝒰 L b c) : corner_distance_structure 𝒰 L a c :=
  corner_distance_structure.monotone_first (by simpa using Tendsto.add h h') fun i => edist_triangle_inequality (a i) (b i) (c i)

theorem corner_distance_structure.sup_2 {a a' b b' : ∀ i, L i} (h : corner_distance_structure 𝒰 L a a') (h' : corner_distance_structure 𝒰 L b b') :
    corner_distance_structure 𝒰 L (a ⊔ b) (a' ⊔ b') :=
  corner_distance_structure.monotone_first (by simpa using Tendsto.add h h') fun i =>
    (edist_triangle_inequality (a i ⊔ b i) (a' i ⊔ b i) (a' i ⊔ b' i)).trans (add_le_add (dist_sup_le ..)
      (by rw [sup_comm (a' i), sup_comm (a' i)]; exact dist_sup_le ..))

theorem corner_distance_structure.inf_2 {a a' b b' : ∀ i, L i} (h : corner_distance_structure 𝒰 L a a') (h' : corner_distance_structure 𝒰 L b b') :
    corner_distance_structure 𝒰 L (a ⊓ b) (a' ⊓ b') :=
  corner_distance_structure.monotone_first (by simpa using Tendsto.add h h') fun i =>
    (edist_triangle_inequality (a i ⊓ b i) (a' i ⊓ b i) (a' i ⊓ b' i)).trans (add_le_add (dist_inf_le ..)
      (by rw [inf_comm (a' i), inf_comm (a' i)]; exact dist_inf_le ..))

variable (𝒰 L)

def almost_le_setoid : Setoid (∀ i, L i) :=
  ⟨corner_distance_structure 𝒰 L, fun _ => .almost_le_of_eventually_eq (.of_forall fun _ => rfl), .symm, .trans⟩

def asymptotic_quotient : Type u := Quotient (almost_le_setoid 𝒰 L)

variable {L}

def asymptotic_quotient.mk (a : ∀ i, L i) : asymptotic_quotient 𝒰 L := Quotient.mk (almost_le_setoid 𝒰 L) a

variable {𝒰}

theorem asymptotic_quotient.quotient_mk_surjective : Function.Surjective (asymptotic_quotient.mk 𝒰 (L := L)) := Quotient.mk_surjective

theorem asymptotic_quotient.quotient_mk_eq_iff {a b : ∀ i, L i} : asymptotic_quotient.mk 𝒰 a = asymptotic_quotient.mk 𝒰 b ↔ corner_distance_structure 𝒰 L a b := Quotient.eq

instance : Max (asymptotic_quotient 𝒰 L) := ⟨Quotient.map₂ (· ⊔ ·) fun _ _ h _ _ h' => corner_distance_structure.sup_2 h h'⟩
instance : Min (asymptotic_quotient 𝒰 L) := ⟨Quotient.map₂ (· ⊓ ·) fun _ _ h _ _ h' => corner_distance_structure.inf_2 h h'⟩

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

theorem asymptotic_quotient.quotient_mk_monotone_ultrapower_asymptotic_quotient_3 : Monotone (asymptotic_quotient.mk 𝒰 (L := L)) := fun _ _ h =>
  sup_eq_right.1 (congrArg (asymptotic_quotient.mk 𝒰) (sup_eq_right.2 h))

theorem asymptotic_quotient.quotient_mk_le_of_eventually_le_ultrapower_asymptotic_quotient_3 {a b : ∀ i, L i} (h : ∀ᶠ i in (𝒰 : Filter I), a i ≤ b i) :
    asymptotic_quotient.mk 𝒰 a ≤ asymptotic_quotient.mk 𝒰 b :=
  inf_eq_left.1 <| asymptotic_quotient.quotient_mk_eq_iff.2 (.almost_le_of_eventually_eq (h.mono fun _ => inf_eq_left.2))

instance : BoundedOrder (asymptotic_quotient 𝒰 L) where
  top := asymptotic_quotient.mk 𝒰 ⊤
  le_top := asymptotic_quotient.quotient_mk_surjective.forall.2 fun _ => asymptotic_quotient.quotient_mk_monotone_ultrapower_asymptotic_quotient_3 le_top
  bot := asymptotic_quotient.mk 𝒰 ⊥
  bot_le := asymptotic_quotient.quotient_mk_surjective.forall.2 fun _ => asymptotic_quotient.quotient_mk_monotone_ultrapower_asymptotic_quotient_3 bot_le

theorem exists_upper_bound_monotone_seq {a : ℕ → ∀ i, L i} (ha : Monotone a) {w : ℕ → ℝ}
    (hw : ∀ n, Tendsto (fun i => val (a n i)) 𝒰 (𝓝 (w n))) {M : ℝ} (hM : ∀ n, w n ≤ M) :
    ∃ b : ∀ i, L i, (∀ n, ∀ᶠ i in (𝒰 : Filter I), a n i ≤ b i) ∧
      ∀ k : ℕ, ∀ᶠ i in (𝒰 : Filter I), val (b i) ≤ M + 1 / (k + 1) := by
  obtain ⟨m, hm1, exponential_inverse_for_level_two⟩ := ultrafilter_enlargeable_selection 𝒰 (fun n i => val (a n i) ≤ M + 1 / (n + 1))
    fun n => ((hw n).eventually (gt_mem_nhds (lt_add_of_le_of_pos (hM n)
      Nat.one_div_pos_of_nat))).mono fun _ h => h.le
  refine ⟨fun i => ⨆ j : {n : ℕ // (n : ℕ∞) < m i}, a j i, fun n => ?_, fun k => ?_⟩
  · filter_upwards [hm1 (n + 1)] with i hi using
      le_iSup_of_le ⟨n, (Nat.cast_lt.2 n.lt_succ_self).trans_le hi⟩ le_rfl
  refine (hm1 (k + 1)).mono fun i hi => ?_
  have hk : (k : ℕ∞) < m i := (Nat.cast_lt.2 k.lt_succ_self).trans_le hi
  have : Nonempty {n : ℕ // (n : ℕ∞) < m i} := ⟨⟨k, hk⟩⟩
  refine (valued_complete_lattice.val_iSup_isLUB ?_).2 ?_
  · exact Monotone.directed_le fun _ _ h => ha h i
  rintro _ ⟨⟨n, hn⟩, rfl⟩
  rcases le_total k n with h | h
  · exact (exponential_inverse_for_level_two i n hn).trans ((add_le_add_iff_left M).2 (Nat.one_div_le_one_div h))
  · exact (val_monotone_orthogonal_pair_lattice_steps_3 (ha h i)).trans (exponential_inverse_for_level_two i k hk)

theorem exists_lower_bound_antitone_seq {a : ℕ → ∀ i, L i} (ha : Antitone a) {w : ℕ → ℝ}
    (hw : ∀ n, Tendsto (fun i => val (a n i)) 𝒰 (𝓝 (w n))) {M : ℝ} (hM : ∀ n, M ≤ w n) :
    ∃ b : ∀ i, L i, (∀ n, ∀ᶠ i in (𝒰 : Filter I), b i ≤ a n i) ∧
      ∀ k : ℕ, ∀ᶠ i in (𝒰 : Filter I), M - 1 / (k + 1) ≤ val (b i) := by
  obtain ⟨m, hm1, exponential_inverse_for_level_two⟩ := ultrafilter_enlargeable_selection 𝒰 (fun n i => M - 1 / (n + 1) ≤ val (a n i))
    fun n => ((hw n).eventually (lt_mem_nhds ((sub_lt_self M
      Nat.one_div_pos_of_nat).trans_le (hM n)))).mono fun _ h => h.le
  refine ⟨fun i => ⨅ j : {n : ℕ // (n : ℕ∞) < m i}, a j i, fun n => ?_, fun k => ?_⟩
  · filter_upwards [hm1 (n + 1)] with i hi using
      iInf_le_of_le ⟨n, (Nat.cast_lt.2 n.lt_succ_self).trans_le hi⟩ le_rfl
  refine (hm1 (k + 1)).mono fun i hi => ?_
  have hk : (k : ℕ∞) < m i := (Nat.cast_lt.2 k.lt_succ_self).trans_le hi
  have : Nonempty {n : ℕ // (n : ℕ∞) < m i} := ⟨⟨k, hk⟩⟩
  refine (valued_complete_lattice.val_iInf_isGLB ?_).2 ?_
  · exact Antitone.directed_ge fun _ _ h => ha h i
  rintro _ ⟨⟨n, hn⟩, rfl⟩
  rcases le_total k n with h | h
  · exact (sub_le_sub_left (Nat.one_div_le_one_div h) M).trans (exponential_inverse_for_level_two i n hn)
  · exact (exponential_inverse_for_level_two i k hk).trans (val_monotone_orthogonal_pair_lattice_steps_3 (ha h i))

theorem asymptotic_quotient.lift_monotone_seq {A : ℕ → asymptotic_quotient 𝒰 L} (hA : Monotone A) :
    ∃ a : ℕ → ∀ i, L i, Monotone a ∧ ∀ n, asymptotic_quotient.mk 𝒰 (a n) = A n := by
  choose r hr using fun n => asymptotic_quotient.quotient_mk_surjective (A n)
  refine ⟨fun n => Nat.rec (r 0) (fun k x => x ⊔ r (k + 1)) n,
    monotone_nat_of_le_succ fun n => le_sup_left, fun n => ?_⟩
  induction n with
  | zero => exact hr 0
  | succ n ih => exact (congrArg₂ (· ⊔ ·) ih (hr _)).trans (sup_eq_right.2 (hA n.le_succ))

theorem asymptotic_quotient.lift_antitone_seq {A : ℕ → asymptotic_quotient 𝒰 L} (hA : Antitone A) :
    ∃ a : ℕ → ∀ i, L i, Antitone a ∧ ∀ n, asymptotic_quotient.mk 𝒰 (a n) = A n := by
  choose r hr using fun n => asymptotic_quotient.quotient_mk_surjective (A n)
  refine ⟨fun n => Nat.rec (r 0) (fun k x => x ⊓ r (k + 1)) n,
    antitone_nat_of_succ_le fun n => inf_le_left, fun n => ?_⟩
  induction n with
  | zero => exact hr 0
  | succ n ih => exact (congrArg₂ (· ⊓ ·) ih (hr _)).trans (inf_eq_right.2 (hA n.le_succ))

variable {C : ℝ} (hC : ∀ᶠ i in (𝒰 : Filter I), top_val (L i) ≤ C)
include hC

theorem tendsto_val_to_ultrafilter_limit (a : ∀ i, L i) :
    Tendsto (fun i => val (a i)) 𝒰 (𝓝 (ultrafilter_limit_ennreal 𝒰 fun i => val (a i))) :=
  tendsto_to_supremum 𝒰 (hC.mono fun _ hi =>
    (abs_of_nonneg (valued_complete_lattice.val_nonneg_orthogonal_pair_lattice_steps_3 _)).trans_le ((valued_complete_lattice.val_le_diameter _).trans hi))

theorem corner_distance_structure.ultrafilter_limit_respects_almost_le {a b : ∀ i, L i} (h : corner_distance_structure 𝒰 L a b) :
    (ultrafilter_limit_ennreal 𝒰 fun i => val (a i)) = ultrafilter_limit_ennreal 𝒰 fun i => val (b i) := by
  refine (entropy_decomposition_determinant.ultrafilter_limit_respects_almost_le ?_).symm
  simpa using (tendsto_val_to_ultrafilter_limit hC a).sub (squeeze_zero_norm (fun i => abs_val_diff_le_dist_modular_lattice_metric_3 _ _) h)

def asymptotic_quotient.val : asymptotic_quotient 𝒰 L → ℝ :=
  Quotient.lift (fun a => ultrafilter_limit_ennreal 𝒰 fun i => entropy_decomposition_determinant.val (a i)) fun _ _ h => corner_distance_structure.ultrafilter_limit_respects_almost_le hC h

theorem asymptotic_quotient.tendsto_val_of_rep (a : ∀ i, L i) :
    Tendsto (fun i => entropy_decomposition_determinant.val (a i)) 𝒰 (𝓝 (asymptotic_quotient.val hC (asymptotic_quotient.mk 𝒰 a))) :=
  tendsto_val_to_ultrafilter_limit hC a

theorem asymptotic_quotient.val_add_modular (A B : asymptotic_quotient 𝒰 L) :
    asymptotic_quotient.val hC (A ⊔ B) + asymptotic_quotient.val hC (A ⊓ B) = asymptotic_quotient.val hC A + asymptotic_quotient.val hC B := by
  induction A, B using Quotient.inductionOn₂ with | _ a b
  exact tendsto_nhds_unique (((asymptotic_quotient.tendsto_val_of_rep hC (a ⊔ b)).add (asymptotic_quotient.tendsto_val_of_rep hC (a ⊓ b))).congr
    fun i => valued_lattice.val_add_modular (a i) (b i)) ((asymptotic_quotient.tendsto_val_of_rep hC a).add (asymptotic_quotient.tendsto_val_of_rep hC b))

theorem asymptotic_quotient.strict : StrictMono (asymptotic_quotient.val hC) := by
  intro A B hAB
  obtain ⟨a, rfl⟩ := asymptotic_quotient.quotient_mk_surjective A
  obtain ⟨b, rfl⟩ := asymptotic_quotient.quotient_mk_surjective B
  have e := (inf_eq_left.2 hAB.le).symm
  rw [e] at hAB ⊢
  have hd := ((asymptotic_quotient.tendsto_val_of_rep hC b).sub (asymptotic_quotient.tendsto_val_of_rep hC (a ⊓ b))).congr fun i =>
    (dist_of_le (inf_le_right : a i ⊓ b i ≤ b i)).symm
  exact (sub_nonneg.1 (ge_of_tendsto' hd fun i => dist_nonneg_modular_lattice_metric _ _)).lt_of_ne fun h =>
    hAB.ne (asymptotic_quotient.quotient_mk_eq_iff.2 (by rwa [h, sub_self] at hd))

theorem asymptotic_quotient.up (A : ℕ → asymptotic_quotient 𝒰 L) (hA : Monotone A)
    (hb : BddAbove (Set.range fun n => asymptotic_quotient.val hC (A n))) :
    ∃ B, (∀ n, A n ≤ B) ∧ Tendsto (fun n => asymptotic_quotient.val hC (A n)) atTop (𝓝 (asymptotic_quotient.val hC B)) := by
  obtain ⟨a, ha, h_succ_le_pow_two⟩ := asymptotic_quotient.lift_monotone_seq hA
  obtain ⟨b, hab, bm_def⟩ := exists_upper_bound_monotone_seq (w := fun n => asymptotic_quotient.val hC (A n)) ha
    (fun n => by simpa only [h_succ_le_pow_two n] using asymptotic_quotient.tendsto_val_of_rep hC (a n)) (le_ciSup hb)
  have hle : ∀ n, A n ≤ asymptotic_quotient.mk 𝒰 b := fun n => h_succ_le_pow_two n ▸ asymptotic_quotient.quotient_mk_le_of_eventually_le_ultrapower_asymptotic_quotient_3 (hab n)
  refine ⟨asymptotic_quotient.mk 𝒰 b, hle, ?_⟩
  rw [le_antisymm (sub_nonpos.1 (ge_of_tendsto' tendsto_one_div_add_atTop_nhds_zero_nat fun k =>
      sub_le_iff_le_add'.2 (le_of_tendsto (asymptotic_quotient.tendsto_val_of_rep hC b) (bm_def k))))
      (ciSup_le fun n => (asymptotic_quotient.strict hC).monotone (hle n))]
  exact tendsto_atTop_ciSup ((asymptotic_quotient.strict hC).monotone.comp hA) hb

theorem asymptotic_quotient.submodule_fst_comap (A : ℕ → asymptotic_quotient 𝒰 L) (hA : Antitone A)
    (hb : BddBelow (Set.range fun n => asymptotic_quotient.val hC (A n))) :
    ∃ B, (∀ n, B ≤ A n) ∧ Tendsto (fun n => asymptotic_quotient.val hC (A n)) atTop (𝓝 (asymptotic_quotient.val hC B)) := by
  obtain ⟨a, ha, h_succ_le_pow_two⟩ := asymptotic_quotient.lift_antitone_seq hA
  obtain ⟨b, hab, bm_def⟩ := exists_lower_bound_antitone_seq (w := fun n => asymptotic_quotient.val hC (A n)) ha
    (fun n => by simpa only [h_succ_le_pow_two n] using asymptotic_quotient.tendsto_val_of_rep hC (a n)) (ciInf_le hb)
  have hle : ∀ n, asymptotic_quotient.mk 𝒰 b ≤ A n := fun n => h_succ_le_pow_two n ▸ asymptotic_quotient.quotient_mk_le_of_eventually_le_ultrapower_asymptotic_quotient_3 (hab n)
  refine ⟨asymptotic_quotient.mk 𝒰 b, hle, ?_⟩
  rw [le_antisymm (le_ciInf fun n => (asymptotic_quotient.strict hC).monotone (hle n))
      (sub_nonpos.1 (ge_of_tendsto' tendsto_one_div_add_atTop_nhds_zero_nat fun k =>
        sub_le_comm.1 (ge_of_tendsto (asymptotic_quotient.tendsto_val_of_rep hC b) (bm_def k))))]
  exact tendsto_atTop_ciInf ((asymptotic_quotient.strict hC).monotone.comp_antitone hA) hb

@[reducible] def asymptotic_quotient.to_riesz_norm_instance : valued_lattice (asymptotic_quotient 𝒰 L) where
  val := asymptotic_quotient.val hC
  val_add_modular := asymptotic_quotient.val_add_modular hC
  strict := asymptotic_quotient.strict hC
  up := asymptotic_quotient.up hC
  down := asymptotic_quotient.submodule_fst_comap hC

theorem asymptotic_quotient.val_bot_eq_zero_ultrapower_asymptotic_quotient_3 : asymptotic_quotient.val hC ⊥ = 0 :=
  tendsto_nhds_unique (asymptotic_quotient.tendsto_val_of_rep hC ⊥)
    (tendsto_const_nhds.congr fun i => (valued_complete_lattice.val_bot (L := L i)).symm)

@[reducible] def asymptotic_quotient.to_riesz_norm : valued_complete_lattice (asymptotic_quotient 𝒰 L) := @valued_complete_lattice.bounded_order_from_valued_lattice_interval_properties_3 _ _ _ (asymptotic_quotient.to_riesz_norm_instance hC) (asymptotic_quotient.val_bot_eq_zero_ultrapower_asymptotic_quotient_3 hC)

end entropy_decomposition_determinant.ultrapower_asymptotic_quotient
