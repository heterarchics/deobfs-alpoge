module

public import Proofs.valued_lattice_classes
import Proofs.antitone_finset_inf_bound

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
universe u

namespace valued_lattice
variable {L : Type*} [Lattice L] [valued_lattice L]
theorem lattice_is_modular : IsModularLattice L := ⟨fun {x} y {z} h => by
  have l : x ⊔ y ⊓ z ≤ (x ⊔ y) ⊓ z := sup_le (le_inf le_sup_left h) (inf_le_inf_right z le_sup_right)
  have e₁ := val_add_lattice (x ⊔ y) z
  have e₂ := val_add_lattice y z
  have e₃ := val_add_lattice x (y ⊓ z)
  have e₄ := val_add_lattice x y
  rw [sup_right_comm, sup_eq_right.2 h, sup_comm] at e₁
  rw [inf_left_comm, inf_eq_left.2 h, inf_comm y x] at e₃
  exact (l.eq_or_lt.resolve_right fun c => (strict c).not_ge (by linarith)).ge⟩
instance (priority := 100) inst_is_modular_lattice : IsModularLattice L := lattice_is_modular
theorem val_monotone_modular_lattice_metric_2 {a b : L} (h : a ≤ b) : val a ≤ val b := strict.monotone h
theorem val_antisymm {a b : L} (h : a ≤ b) (h' : val b ≤ val a) : a = b :=
  h.eq_or_lt.resolve_right fun l => (strict l).not_ge h'
theorem rel_nonneg_modular_lattice_metric_2 (a b : L) : 0 ≤ rel a b := sub_nonneg.2 (val_monotone_modular_lattice_metric_2 inf_le_left)
theorem rel_eq_val_join_sub_val_modular_lattice_metric_2 (a b : L) : rel a b = val (a ⊔ b) - val b := by rw [rel]; linarith [val_add_lattice a b]
theorem rel_eq_zero_of_le_modular_lattice_metric {a b : L} (h : a ≤ b) : rel a b = 0 := by rw [rel, inf_eq_left.2 h, sub_self]
theorem le_of_rel_nonpos_modular_lattice_metric_2 {a b : L} (h : rel a b ≤ 0) : a ≤ b :=
  inf_eq_left.1 (val_antisymm inf_le_left (sub_nonpos.1 h))
theorem rel_mono_left_modular_lattice_metric_2 {a a' : L} (h : a ≤ a') (b : L) : rel a b ≤ rel a' b := by
  rw [rel_eq_val_join_sub_val_modular_lattice_metric_2, rel_eq_val_join_sub_val_modular_lattice_metric_2]; exact sub_le_sub_right (val_monotone_modular_lattice_metric_2 (sup_le_sup_right h b)) _
theorem rel_antimono_right (a : L) {b b' : L} (h : b ≤ b') : rel a b' ≤ rel a b :=
  sub_le_sub_left (val_monotone_modular_lattice_metric_2 (inf_le_inf_left a h)) _
theorem rel_meet_le (a b c : L) : rel (a ⊓ c) (b ⊓ c) ≤ rel a b := by
  have := rel_mono_left_modular_lattice_metric_2 (inf_le_left : a ⊓ c ≤ a) b
  rwa [rel, show a ⊓ c ⊓ b = a ⊓ c ⊓ (b ⊓ c) by ac_rfl] at this
theorem rel_join_le (a b c : L) : rel (a ⊔ c) (b ⊔ c) ≤ rel a b := by
  have := rel_antimono_right a (le_sup_left : b ≤ b ⊔ c)
  rwa [rel_eq_val_join_sub_val_modular_lattice_metric_2, show a ⊔ (b ⊔ c) = a ⊔ c ⊔ (b ⊔ c) by ac_rfl, ← rel_eq_val_join_sub_val_modular_lattice_metric_2] at this
theorem rel_triangle_inequality_modular_lattice_metric_3 (a b c : L) : rel a c ≤ rel a b + rel b c := by
  have h₁ := rel_meet_le b c a
  have h₂ := val_monotone_modular_lattice_metric_2 (show b ⊓ a ⊓ (c ⊓ a) ≤ a ⊓ c from le_inf (inf_le_left.trans inf_le_right)
    (inf_le_right.trans inf_le_left))
  simp only [rel, inf_comm b a] at *
  linarith
theorem rel_join_left_subadditive_modular_lattice_metric_2 (a a' b : L) : rel (a ⊔ a') b ≤ rel a b + rel a' b := by
  have h := rel_triangle_inequality_modular_lattice_metric_3 (a ⊔ a') (b ⊔ a') b
  have h₁ := rel_join_le a b a'
  have h₂ := rel_join_le a' b b
  rw [sup_idem, sup_comm a' b] at h₂
  linarith
theorem rel_meet_inequality (a b b' : L) : rel a (b ⊓ b') ≤ rel a b + rel a b' := by
  have h := rel_triangle_inequality_modular_lattice_metric_3 a (a ⊓ b') (b ⊓ b')
  have h₁ := rel_meet_le a b b'
  have h₂ := rel_meet_le a b' a
  rw [inf_idem, inf_comm b' a] at h₂
  linarith
theorem symmetric_rel_decomposition (a b : L) : join_meet_val_diff a b = rel a b + rel b a := by
  rw [rel_eq_val_join_sub_val_modular_lattice_metric_2 a b, rel, join_meet_val_diff, inf_comm b a]; ring
theorem symmetric_rel_nonneg (a b : L) : 0 ≤ join_meet_val_diff a b := sub_nonneg.2 (val_monotone_modular_lattice_metric_2 inf_le_sup)
theorem dist_eq_rank_sub {a b : L} (h : a ≤ b) : join_meet_val_diff a b = val b - val a := by rw [join_meet_val_diff, sup_eq_right.2 h, inf_eq_left.2 h]
theorem val_diff_eq_rel_diff (a b : L) : val a - val b = rel a b - rel b a := by rw [rel, rel, inf_comm]; ring
theorem abs_val_diff_le_dist_modular_lattice_metric_2 (a b : L) : |val a - val b| ≤ join_meet_val_diff a b := by
  rw [symmetric_rel_decomposition, val_diff_eq_rel_diff, abs_le]; constructor <;> linarith [rel_nonneg_modular_lattice_metric_2 a b, rel_nonneg_modular_lattice_metric_2 b a]
theorem dist_sup_le_dist (a b c : L) : join_meet_val_diff (a ⊔ c) (b ⊔ c) ≤ join_meet_val_diff a b := by
  rw [symmetric_rel_decomposition, symmetric_rel_decomposition]; exact add_le_add (rel_join_le ..) (rel_join_le ..)
theorem dist_inf_le_dist (a b c : L) : join_meet_val_diff (a ⊓ c) (b ⊓ c) ≤ join_meet_val_diff a b := by
  rw [symmetric_rel_decomposition, symmetric_rel_decomposition]; exact add_le_add (rel_meet_le ..) (rel_meet_le ..)
theorem rel_le_of_monotone_val_preserving {L' : Type*} [Lattice L'] [valued_lattice L'] {f : L → L'} (hf : Monotone f)
    (boolean_component_weight : ∀ a, val (f a) = val a) (a b : L) : rel (f a) (f b) ≤ rel a b := by
  rw [rel, rel, boolean_component_weight, ← boolean_component_weight (a ⊓ b)]; exact sub_le_sub_left (val_monotone_modular_lattice_metric_2 (hf.map_inf_le a b)) _
theorem sub_map_distance_le {L' : Type*} [Lattice L'] [valued_lattice L'] {f : L → L'} (hf : Monotone f)
    (boolean_component_weight : ∀ a, val (f a) = val a) (a b : L) : join_meet_val_diff (f a) (f b) ≤ join_meet_val_diff a b := by
  rw [symmetric_rel_decomposition, symmetric_rel_decomposition]; exact add_le_add (rel_le_of_monotone_val_preserving hf boolean_component_weight a b) (rel_le_of_monotone_val_preserving hf boolean_component_weight b a)
theorem dist_self_eq_zero_modular_lattice_metric (a : L) : join_meet_val_diff a a = 0 := by simp [join_meet_val_diff]
theorem dist_comm_modular_lattice_metric_2 (a b : L) : join_meet_val_diff a b = join_meet_val_diff b a := by rw [join_meet_val_diff, join_meet_val_diff, sup_comm, inf_comm]
theorem triangle_inequality_relation (a b c : L) : join_meet_val_diff a c ≤ join_meet_val_diff a b + join_meet_val_diff b c := by
  simp only [symmetric_rel_decomposition]; linarith [rel_triangle_inequality_modular_lattice_metric_3 a b c, rel_triangle_inequality_modular_lattice_metric_3 c b a]
theorem eq_of_rel_sum_zero {a b : L} (h : join_meet_val_diff a b = 0) : a = b := by
  rw [symmetric_rel_decomposition] at h
  exact le_antisymm (le_of_rel_nonpos_modular_lattice_metric_2 (by linarith [rel_nonneg_modular_lattice_metric_2 b a])) (le_of_rel_nonpos_modular_lattice_metric_2 (by linarith [rel_nonneg_modular_lattice_metric_2 a b]))
@[reducible] def metric_space_instance_modular_lattice_metric_2 : MetricSpace L where
  dist := join_meet_val_diff
  dist_self := dist_self_eq_zero_modular_lattice_metric
  dist_comm := dist_comm_modular_lattice_metric_2
  dist_triangle := triangle_inequality_relation
  eq_of_dist_eq_zero := eq_of_rel_sum_zero
private theorem rel_eq_val_diff_of_le {a b : L} (h : b ≤ a) : rel a b = val a - val b := by rw [rel, inf_eq_right.2 h]
private theorem rel_le_graded_stable_part (a b : L) : rel a b ≤ join_meet_val_diff a b := by linarith [symmetric_rel_decomposition a b, rel_nonneg_modular_lattice_metric_2 b a]
private theorem exists_lub_directed_set {s : Set L} (hs : DirectedOn (· ≤ ·) s) (ne : s.Nonempty)
    (hb : BddAbove (val '' s)) : ∃ b, IsLUB s b ∧ IsLUB (val '' s) (val b) := by
  have hM := isLUB_csSup (ne.image val) hb
  set M := sSup (val '' s)
  obtain ⟨u, -, -, hu, hus⟩ := hM.exists_seq_monotone_tendsto (ne.image val)
  choose a map_4 hau using hus
  obtain rfl : u = fun n => val (a n) := funext fun n => (hau n).symm
  have hc : ∀ n, ∃ e ∈ s, partialSups a n ≤ e := fun n => by
    induction n with
    | zero => exact ⟨a 0, map_4 0, (partialSups_zero a).le⟩
    | succ n ih =>
      obtain ⟨e, he, hle⟩ := ih
      obtain ⟨e', coroot_commutes_with_other_e, h₁, h₂⟩ := hs e he _ (map_4 (n + 1))
      exact ⟨e', coroot_commutes_with_other_e, (partialSups_add_one a n).le.trans (sup_le (hle.trans h₁) h₂)⟩
  have hcM : ∀ n, val (partialSups a n) ≤ M := fun n => by
    obtain ⟨e, he, hle⟩ := hc n
    exact (val_monotone_modular_lattice_metric_2 hle).trans (hM.1 ⟨e, he, rfl⟩)
  obtain ⟨b, hcb, hlim⟩ := up (partialSups a) (partialSups a).monotone ⟨M, Set.forall_mem_range.2 hcM⟩
  have hab : ∀ n, a n ≤ b := fun n => (le_partialSups a n).trans (hcb n)
  have bm_def : val b = M := le_antisymm (le_of_tendsto' hlim hcM) (le_of_tendsto' hu fun n => val_monotone_modular_lattice_metric_2 (hab n))
  have h0 : Tendsto (fun n => M - val (a n)) atTop (𝓝 0) := by simpa using hu.const_sub M
  refine ⟨b, ⟨fun x hx => le_of_rel_nonpos_modular_lattice_metric_2 (ge_of_tendsto' h0 fun n => ?_),
    fun y hy => le_of_rel_nonpos_modular_lattice_metric_2 (ge_of_tendsto' h0 fun n => ?_)⟩, bm_def ▸ hM⟩
  · obtain ⟨e, he, h₁, h₂⟩ := hs x hx _ (map_4 n)
    calc rel x b ≤ rel e (a n) := (rel_antimono_right x (hab n)).trans (rel_mono_left_modular_lattice_metric_2 h₁ _)
      _ ≤ M - val (a n) := (rel_eq_val_diff_of_le h₂).le.trans (sub_le_sub_right (hM.1 ⟨e, he, rfl⟩) _)
  · exact (rel_antimono_right b (hy (map_4 n))).trans (by rw [rel_eq_val_diff_of_le (hab n), bm_def])
private theorem cauchy_seq_bounded_lub (u : ℕ → L) {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ k, rel (u (k + 1)) (u k) ≤ ε * (1 / 2) ^ k) :
    ∃ b, IsLUB (Set.range u) b ∧ val b ≤ val (u 0) + 2 * ε := by
  have hc : ∀ k, val (partialSups u k) ≤ val (u 0) + 2 * ε - 2 * ε * (1 / 2) ^ k := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      have h₁ := (rel_antimono_right (u (k + 1)) (le_partialSups u k)).trans (h k)
      rw [rel_eq_val_join_sub_val_modular_lattice_metric_2, sup_comm, ← partialSups_add_one] at h₁
      rw [pow_succ]
      linarith
  have select_local_pick_structure : val (u 0) + 2 * ε ∈ upperBounds (val '' Set.range (partialSups u)) := by
    rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
    exact (hc k).trans (sub_le_self _ (by positivity))
  obtain ⟨b, hb, boolean_component_weight⟩ := exists_lub_directed_set (partialSups u).monotone.directed_le.directedOn_range
    (Set.range_nonempty _) ⟨_, select_local_pick_structure⟩
  refine ⟨b, ?_, boolean_component_weight.2 select_local_pick_structure⟩
  rwa [IsLUB, upperBounds_range_partialSups] at hb
private theorem cauchy_seq_converges_exponential (u : ℕ → L) (h : ∀ N n m, N ≤ n → N ≤ m → join_meet_val_diff (u n) (u m) < (1 / 2) ^ N) :
    ∃ x, Tendsto (fun n => join_meet_val_diff (u n) x) atTop (𝓝 0) := by
  have hb : ∀ n, ∃ b, IsLUB (Set.range fun k => u (n + k)) b ∧ val b ≤ val (u n) + 2 * (1 / 2) ^ n := fun n =>
    cauchy_seq_bounded_lub _ (by positivity) fun k =>
      (rel_le_graded_stable_part ..).trans ((h (n + k) _ _ (by omega) le_rfl).le.trans_eq (pow_add ..))
  choose b hb boolean_component_weight using hb
  have select_local_pick_structure : ∀ n, u n ≤ b n := fun n => (hb n).1 ⟨0, rfl⟩
  have anti : Antitone b := antitone_nat_of_succ_le fun n => (hb (n + 1)).2 <| by
    rintro _ ⟨k, rfl⟩
    exact (hb n).1 ⟨k + 1, congrArg u (by omega)⟩
  have bdd : BddBelow (Set.range fun n => val (b n)) := ⟨val (u 0) - 1, Set.forall_mem_range.2 fun n => by
    have h₁ := (abs_le.1 ((abs_val_diff_le_dist_modular_lattice_metric_2 (u 0) (u n)).trans (h 0 0 n le_rfl n.zero_le).le)).2
    linarith [val_monotone_modular_lattice_metric_2 (select_local_pick_structure n)]⟩
  obtain ⟨x, hx, hlim⟩ := down b anti bdd
  have h0 : Tendsto (fun n : ℕ => 2 * (1 / 2 : ℝ) ^ n + (val (b n) - val x)) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
      (by norm_num)).const_mul 2).add (hlim.sub_const (val x))
  refine ⟨x, squeeze_zero (fun n => symmetric_rel_nonneg ..) (fun n => ?_) h0⟩
  have h₁ := triangle_inequality_relation (u n) (b n) x
  rw [dist_eq_rank_sub (select_local_pick_structure n), dist_comm_modular_lattice_metric_2 (b n), dist_eq_rank_sub (hx n)] at h₁
  linarith [boolean_component_weight n]
theorem is_adic_complete_span_p : @CompleteSpace L (metric_space_instance_modular_lattice_metric_2 (L := L)).toUniformSpace := by
  let := metric_space_instance_modular_lattice_metric_2 (L := L)
  refine Metric.complete_of_convergent_controlled_sequences (fun n => (1 / 2) ^ n) (fun n => by positivity)
    fun u hu => ?_
  obtain ⟨x, hx⟩ := cauchy_seq_converges_exponential u hu
  exact ⟨x, tendsto_iff_dist_tendsto_zero.2 hx⟩
theorem exists_lub_of_set {s : Set L} (hs : DirectedOn (· ≤ ·) s) (ne : s.Nonempty) (hb : BddAbove (val '' s)) :
    ∃ b, IsLUB s b ∧ IsLUB (val '' s) (val b) := exists_lub_directed_set hs ne hb
@[reducible] private def global_map : valued_lattice Lᵒᵈ where
  val a := -val (OrderDual.ofDual a)
  val_add_lattice a b := by
    rw [ofDual_sup, ofDual_inf]
    linarith [val_add_lattice (OrderDual.ofDual a) (OrderDual.ofDual b)]
  strict _ _ h := neg_lt_neg (strict (L := L) h)
  up a h hb := by
    obtain ⟨C, hC⟩ := hb
    obtain ⟨b, hab, hlim⟩ := down (L := L) a h
      ⟨-C, Set.forall_mem_range.2 fun n => neg_le.1 (hC (Set.mem_range_self n))⟩
    exact ⟨b, hab, hlim.neg⟩
  down a h hb := by
    obtain ⟨C, hC⟩ := hb
    obtain ⟨b, hab, hlim⟩ := up (L := L) a h
      ⟨-C, Set.forall_mem_range.2 fun n => le_neg.1 (hC (Set.mem_range_self n))⟩
    exact ⟨b, hab, hlim.neg⟩
theorem exists_isGLB_submodule {s : Set L} (hs : DirectedOn (· ≥ ·) s) (ne : s.Nonempty) (hb : BddBelow (val '' s)) :
    ∃ b, IsGLB s b ∧ IsGLB (val '' s) (val b) := by
  obtain ⟨C, hC⟩ := hb
  obtain ⟨b, hb, boolean_component_weight⟩ := @exists_lub_of_set Lᵒᵈ _ global_map s hs ne
    ⟨-C, Set.forall_mem_image.2 fun a ha => neg_le_neg (hC ⟨a, ha, rfl⟩)⟩
  refine ⟨b, hb, Set.forall_mem_image.2 fun a ha => val_monotone_modular_lattice_metric_2 (L := L) (hb.1 ha), fun c hc => ?_⟩
  exact neg_le_neg_iff.1 (boolean_component_weight.2 (Set.forall_mem_image.2 fun a ha => neg_le_neg (hc ⟨a, ha, rfl⟩)))
theorem full_limit_construction (a : ℕ → L) (h : ∀ ε > 0, ∃ k, ∀ m ≥ k, ∀ n ≥ k, join_meet_val_diff (a m) (a n) < ε) :
    ∃ b, Tendsto (fun n => join_meet_val_diff (a n) b) atTop (𝓝 0) := by
  let := metric_space_instance_modular_lattice_metric_2 (L := L)
  have := is_adic_complete_span_p (L := L)
  obtain ⟨b, hb⟩ := cauchySeq_tendsto_of_complete (u := a) (Metric.cauchySeq_iff.2 h)
  exact ⟨b, tendsto_iff_dist_tendsto_zero.1 hb⟩
theorem tendsto_le_of_eventually_le_modular_lattice_metric_2 {α : Type*} {l : Filter α} [l.NeBot] {a b : α → L} {x y : L}
    (ha : Tendsto (fun i => join_meet_val_diff (a i) x) l (𝓝 0)) (hb : Tendsto (fun i => join_meet_val_diff (b i) y) l (𝓝 0))
    (h : ∀ᶠ i in l, a i ≤ b i) : x ≤ y := by
  refine le_of_rel_nonpos_modular_lattice_metric_2 (ge_of_tendsto (by simpa using ha.add hb) (h.mono fun i hi => ?_))
  have h₁ := rel_triangle_inequality_modular_lattice_metric_3 x (a i) y
  have h₂ := (rel_mono_left_modular_lattice_metric_2 hi y).trans (rel_le_graded_stable_part ..)
  linarith [rel_le_graded_stable_part x (a i), dist_comm_modular_lattice_metric_2 x (a i)]
theorem exists_lub_bounded_order [BoundedOrder L] (s : Set L) : ∃ b, IsLUB s b := by
  have mono : Monotone fun t : Finset s => t.sup Subtype.val := fun _ _ h => Finset.sup_mono h
  obtain ⟨b, hb, -⟩ := exists_lub_of_set mono.directed_le.directedOn_range (Set.range_nonempty _)
    ⟨val (⊤ : L), Set.forall_mem_image.2 fun _ _ => val_monotone_modular_lattice_metric_2 le_top⟩
  refine ⟨b, fun a ha => hb.1 ⟨{⟨a, ha⟩}, Finset.sup_singleton⟩, fun c hc => hb.2 ?_⟩
  exact Set.forall_mem_range.2 fun t => Finset.sup_le fun a _ => hc a.2
theorem exists_glb_bounded_order [BoundedOrder L] (s : Set L) : ∃ b, IsGLB s b :=
  @exists_lub_bounded_order Lᵒᵈ _ global_map _ s
def epsilon_closure (s : Set L) : Set L := {a | ∀ ε > 0, ∃ b ∈ s, join_meet_val_diff a b < ε}
theorem subset_epsilon_closure (s : Set L) : s ⊆ epsilon_closure s := fun a ha ε hε => ⟨a, ha, by rwa [dist_self_eq_zero_modular_lattice_metric]⟩
theorem epsilon_closure_idempotent (s : Set L) : epsilon_closure (epsilon_closure s) = epsilon_closure s := by
  refine (subset_epsilon_closure _).antisymm' fun a ha ε hε => ?_
  obtain ⟨b, hb, hab⟩ := ha _ (half_pos hε)
  obtain ⟨c, hc, hbc⟩ := hb _ (half_pos hε)
  exact ⟨c, hc, by linarith [triangle_inequality_relation a b c]⟩
theorem sup_closed_epsilon_closure {s : Set L} (h : SupClosed s) : SupClosed (epsilon_closure s) := by
  intro a ha b hb ε hε
  obtain ⟨a', ha', h₁⟩ := ha _ (half_pos hε)
  obtain ⟨b', hb', h₂⟩ := hb _ (half_pos hε)
  refine ⟨_, h ha' hb', ?_⟩
  have h₃ := dist_sup_le_dist b b' a'
  rw [sup_comm b, sup_comm b'] at h₃
  linarith [triangle_inequality_relation (a ⊔ b) (a' ⊔ b) (a' ⊔ b'), dist_sup_le_dist a a' b]
theorem inf_closed_epsilon_closure {s : Set L} (h : InfClosed s) : InfClosed (epsilon_closure s) := by
  intro a ha b hb ε hε
  obtain ⟨a', ha', h₁⟩ := ha _ (half_pos hε)
  obtain ⟨b', hb', h₂⟩ := hb _ (half_pos hε)
  refine ⟨_, h ha' hb', ?_⟩
  have h₃ := dist_inf_le_dist b b' a'
  rw [inf_comm b, inf_comm b'] at h₃
  linarith [triangle_inequality_relation (a ⊓ b) (a' ⊓ b) (a' ⊓ b'), dist_inf_le_dist a a' b]
end valued_lattice

namespace valued_complete_lattice
@[reducible] def bounded_order_from_valued_lattice_interval_properties_2 (L : Type*) [i : Lattice L] [j : BoundedOrder L] [v : valued_lattice L] (h : val (⊥ : L) = 0) :
    valued_complete_lattice L where
  __ := i
  __ := j
  sSup s := (valued_lattice.exists_lub_bounded_order s).choose
  sInf s := (valued_lattice.exists_glb_bounded_order s).choose
  isLUB_sSup s := (valued_lattice.exists_lub_bounded_order s).choose_spec
  isGLB_sInf s := (valued_lattice.exists_glb_bounded_order s).choose_spec
  tovalued_lattice := v
  val_bot := h
variable {L : Type*} [valued_complete_lattice L]
theorem val_nonneg_orthogonal_pair_lattice_steps_2 (a : L) : 0 ≤ val a := val_bot (L := L) ▸ valued_lattice.val_monotone_modular_lattice_metric_2 bot_le
theorem val_le_top (a : L) : val a ≤ top_val L := valued_lattice.val_monotone_modular_lattice_metric_2 le_top
theorem partial_sum_nonneg_truncated_pattern_sum_bounds_2 : 0 ≤ top_val L := val_nonneg_orthogonal_pair_lattice_steps_2 ⊤
theorem val_nonpos_eq_bot {a : L} (h : val a ≤ 0) : a = ⊥ := (valued_lattice.val_antisymm bot_le (by rwa [val_bot])).symm
theorem val_ge_diameter_eq_top {a : L} (h : top_val L ≤ val a) : a = ⊤ := valued_lattice.val_antisymm le_top h
section Directed
variable {ι : Type*} [Nonempty ι] {a : ι → L}
theorem val_iSup_is_lub (h : Directed (· ≤ ·) a) : IsLUB (Set.range fun i => val (a i)) (val (⨆ i, a i)) := by
  obtain ⟨b, hb, boolean_component_weight⟩ := valued_lattice.exists_lub_of_set h.directedOn_range (Set.range_nonempty a)
    ⟨top_val L, Set.forall_mem_image.2 fun x _ => val_le_top x⟩
  rwa [hb.unique isLUB_iSup, ← Set.range_comp] at boolean_component_weight
theorem val_iInf_is_glb (h : Directed (· ≥ ·) a) : IsGLB (Set.range fun i => val (a i)) (val (⨅ i, a i)) := by
  obtain ⟨b, hb, boolean_component_weight⟩ := valued_lattice.exists_isGLB_submodule h.directedOn_range (Set.range_nonempty a)
    ⟨0, Set.forall_mem_image.2 fun x _ => val_nonneg_orthogonal_pair_lattice_steps_2 x⟩
  rwa [hb.unique isGLB_iInf, ← Set.range_comp] at boolean_component_weight
omit [Nonempty ι] in
private theorem glb_zero_le_mul_bound {g : ι → ℝ} (hg : IsGLB (Set.range g) 0) {r C : ℝ} (h : ∀ i, r ≤ C * g i) :
    r ≤ 0 := by
  have hC : 0 < |C| + 1 := by positivity
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨_, ⟨i, rfl⟩, h₀, hi⟩ := hg.exists_between (div_pos hε hC)
  have h₁ := (lt_div_iff₀ hC).1 hi
  nlinarith [h i, mul_le_mul_of_nonneg_right (le_abs_self C) h₀]
private theorem lipschitz_monotone_commutes_iSup_valued_lattice_interval_properties_2 {L' : Type*} [valued_complete_lattice L'] {f : L → L'} (hf : Monotone f) {C : ℝ}
    (boolean_component_weight : ∀ x y, y ≤ x → val (f x) - val (f y) ≤ C * (val x - val y)) (h : Directed (· ≤ ·) a) :
    f (⨆ i, a i) = ⨆ i, f (a i) := by
  have hl := val_iSup_is_lub h
  have hg : IsGLB (Set.range fun i => val (⨆ i, a i) - val (a i)) 0 :=
    ⟨Set.forall_mem_range.2 fun i => sub_nonneg.2 (hl.1 ⟨i, rfl⟩), fun c hc => by
      linarith [hl.2 (Set.forall_mem_range.2 fun i => le_sub_comm.1 (hc ⟨i, rfl⟩))]⟩
  refine (valued_lattice.val_antisymm hf.le_map_iSup (sub_nonpos.1 (glb_zero_le_mul_bound hg (C := C) fun i => ?_))).symm
  exact (sub_le_sub_left (valued_lattice.val_monotone_modular_lattice_metric_2 (le_iSup (fun i => f (a i)) i)) _).trans (boolean_component_weight _ _ (le_iSup a i))
private theorem lipschitz_monotone_commutes_iInf_valued_lattice_interval_properties_2 {L' : Type*} [valued_complete_lattice L'] {f : L → L'} (hf : Monotone f) {C : ℝ}
    (boolean_component_weight : ∀ x y, y ≤ x → val (f x) - val (f y) ≤ C * (val x - val y)) (h : Directed (· ≥ ·) a) :
    f (⨅ i, a i) = ⨅ i, f (a i) := by
  have hl := val_iInf_is_glb h
  have hg : IsGLB (Set.range fun i => val (a i) - val (⨅ i, a i)) 0 :=
    ⟨Set.forall_mem_range.2 fun i => sub_nonneg.2 (hl.1 ⟨i, rfl⟩), fun c hc => by
      linarith [hl.2 (Set.forall_mem_range.2 fun i => le_sub_iff_add_le'.1 (hc ⟨i, rfl⟩))]⟩
  refine valued_lattice.val_antisymm hf.map_iInf_le (sub_nonpos.1 (glb_zero_le_mul_bound hg (C := C) fun i => ?_))
  exact (sub_le_sub_right (valued_lattice.val_monotone_modular_lattice_metric_2 (iInf_le (fun i => f (a i)) i)) _).trans (boolean_component_weight _ _ (iInf_le a i))
theorem inf_iSup_distrib (h : Directed (· ≤ ·) a) (b : L) : b ⊓ ⨆ i, a i = ⨆ i, b ⊓ a i := by
  refine lipschitz_monotone_commutes_iSup_valued_lattice_interval_properties_2 (f := fun x => b ⊓ x) (fun _ _ hxy => inf_le_inf_left b hxy) (C := 1) (fun x y hxy => ?_) h
  have h₁ := valued_lattice.rel_meet_le x y b
  rw [valued_lattice.rel_eq_val_diff_of_le (inf_le_inf_right b hxy), valued_lattice.rel_eq_val_diff_of_le hxy, inf_comm x, inf_comm y] at h₁
  rwa [one_mul]
theorem sup_iInf_distrib (h : Directed (· ≥ ·) a) (b : L) : b ⊔ ⨅ i, a i = ⨅ i, b ⊔ a i := by
  refine lipschitz_monotone_commutes_iInf_valued_lattice_interval_properties_2 (f := fun x => b ⊔ x) (fun _ _ hxy => sup_le_sup_left hxy b) (C := 1) (fun x y hxy => ?_) h
  have h₁ := valued_lattice.rel_join_le x y b
  rw [valued_lattice.rel_eq_val_diff_of_le (sup_le_sup_right hxy b), valued_lattice.rel_eq_val_diff_of_le hxy, sup_comm x, sup_comm y] at h₁
  rwa [one_mul]
theorem lipschitz_monotone_commutes_iSup_public {L' : Type*} [valued_complete_lattice L'] {f : L → L'} (hf : Monotone f) {C : ℝ}
    (boolean_component_weight : ∀ x y, y ≤ x → val (f x) - val (f y) ≤ C * (val x - val y)) (h : Directed (· ≤ ·) a) :
    f (⨆ i, a i) = ⨆ i, f (a i) := lipschitz_monotone_commutes_iSup_valued_lattice_interval_properties_2 hf boolean_component_weight h
theorem lipschitz_monotone_commutes_iInf_public {L' : Type*} [valued_complete_lattice L'] {f : L → L'} (hf : Monotone f) {C : ℝ}
    (boolean_component_weight : ∀ x y, y ≤ x → val (f x) - val (f y) ≤ C * (val x - val y)) (h : Directed (· ≥ ·) a) :
    f (⨅ i, a i) = ⨅ i, f (a i) := lipschitz_monotone_commutes_iInf_valued_lattice_interval_properties_2 hf boolean_component_weight h
end Directed
theorem val_monotone_tendsto_iSup {ι : Type*} [SemilatticeSup ι] [Nonempty ι] {a : ι → L} (h : Monotone a) :
    Tendsto (fun i => val (a i)) atTop (𝓝 (val (⨆ i, a i))) :=
  tendsto_atTop_isLUB (fun _ _ hij => valued_lattice.val_monotone_modular_lattice_metric_2 (h hij)) (val_iSup_is_lub h.directed_le)
theorem val_antitone_tendsto_iInf {ι : Type*} [SemilatticeSup ι] [Nonempty ι] {a : ι → L} (h : Antitone a) :
    Tendsto (fun i => val (a i)) atTop (𝓝 (val (⨅ i, a i))) :=
  tendsto_atTop_isGLB (fun _ _ hij => valued_lattice.val_monotone_modular_lattice_metric_2 (h hij)) (val_iInf_is_glb h.directed_ge)
theorem val_iSup_approx_by_finset {ι : Type*} (a : ι → L) {ε : ℝ} (hε : 0 < ε) :
    ∃ s : Finset ι, val (⨆ i, a i) < val (s.sup a) + ε := by
  have mono : Monotone fun s : Finset ι => s.sup a := fun _ _ h => Finset.sup_mono h
  have hle : ⨆ i, a i ≤ ⨆ s : Finset ι, s.sup a := iSup_le fun i => le_iSup_of_le {i} Finset.sup_singleton.ge
  obtain ⟨_, ⟨s, rfl⟩, hs, -⟩ := (val_iSup_is_lub mono.directed_le).exists_between (sub_lt_self _ hε)
  exact ⟨s, by linarith [valued_lattice.val_monotone_modular_lattice_metric_2 hle]⟩
theorem exists_finset_inf_approximates_iInf {ι : Type*} (a : ι → L) {ε : ℝ} (hε : 0 < ε) :
    ∃ s : Finset ι, val (s.inf a) < val (⨅ i, a i) + ε := by
  have anti : Antitone fun s : Finset ι => s.inf a := fun _ _ h => Finset.inf_mono h
  have hle : ⨅ s : Finset ι, s.inf a ≤ ⨅ i, a i := le_iInf fun i => iInf_le_of_le {i} Finset.inf_singleton.le
  obtain ⟨_, ⟨s, rfl⟩, -, hs⟩ := (val_iInf_is_glb anti.directed_ge).exists_between (lt_add_of_pos_right _ hε)
  exact ⟨s, by linarith [valued_lattice.val_monotone_modular_lattice_metric_2 hle]⟩
theorem monotone_seq_in_interval_has_sup {b a : L} (c : ℕ → Set.Icc b a) (h : Monotone c) :
    ∃ d : Set.Icc b a, (∀ n, c n ≤ d) ∧ Tendsto (fun n => val (c n).1 - val b) atTop (𝓝 (val d.1 - val b)) :=
  ⟨⟨⨆ n, (c n).1, le_iSup_of_le 0 (c 0).2.1, iSup_le fun n => (c n).2.2⟩, le_iSup fun n => (c n).1,
    (val_monotone_tendsto_iSup (a := fun n => (c n).1) h).sub_const _⟩
theorem antitone_seq_in_interval_has_inf {b a : L} (c : ℕ → Set.Icc b a) (h : Antitone c) :
    ∃ d : Set.Icc b a, (∀ n, d ≤ c n) ∧ Tendsto (fun n => val (c n).1 - val b) atTop (𝓝 (val d.1 - val b)) :=
  ⟨⟨⨅ n, (c n).1, le_iInf fun n => (c n).2.1, iInf_le_of_le 0 (c 0).2.2⟩, iInf_le fun n => (c n).1,
    (val_antitone_tendsto_iInf (a := fun n => (c n).1) h).sub_const _⟩
@[reducible] def interval_norm_def (b a : L) : valued_lattice (Set.Icc b a) where
  val c := val c.1 - val b
  val_add_lattice c d := by
    have := valued_lattice.val_add_lattice c.1 d.1
    change val (c.1 ⊔ d.1) - _ + (val (c.1 ⊓ d.1) - _) = _
    linarith
  strict _ _ h := sub_lt_sub_right (valued_lattice.strict (L := L) h) _
  up c h _ := monotone_seq_in_interval_has_sup c h
  down c h _ := antitone_seq_in_interval_has_inf c h
instance interval_is_complete_lattice_instance (b a : L) [Fact (b ≤ a)] : valued_complete_lattice (Set.Icc b a) :=
  @bounded_order_from_valued_lattice_interval_properties_2 (Set.Icc b a) _ _ (interval_norm_def b a) (sub_self (val b))
theorem interval_val_eq_sub {b a : L} [Fact (b ≤ a)] (c : Set.Icc b a) : val c = val c.1 - val b := rfl
end valued_complete_lattice

theorem antitone_sup_inf_product_identity {L α β : Type*} [Lattice L] [OrderBot L] [IsModularLattice L] [LinearOrder α] [LinearOrder β]
    {x : α → L} {y : β → L} (hx : Antitone x) (hy : Antitone y) (s t : Finset (α × β)) :
    (s.sup fun p => x p.1 ⊓ y p.2) ⊓ (t.sup fun p => x p.1 ⊓ y p.2) =
      (s ×ˢ t).sup fun q => x (max q.1.1 q.2.1) ⊓ y (max q.1.2 q.2.2) := ultrapower_asymptotic_quotient.sup_inf_eq_product_sup hx hy s t

end entropy_decomposition_determinant
