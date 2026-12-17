module

public import Proofs.valued_lattice_classes
import Proofs.antitone_pair_meet_bounds

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
universe u
namespace valued_lattice
variable {L : Type*} [Lattice L] [valued_lattice L]
theorem val_monotone_orthogonal_pair_lattice_steps_3 {a b : L} (h : a ≤ b) : val a ≤ val b := valued_lattice.strict.monotone h
theorem antisymmetry_of_val {a b : L} (h : a ≤ b) (h' : val b ≤ val a) : a = b :=
  h.eq_of_not_lt fun hlt => absurd h' (not_le.mpr (valued_lattice.strict hlt))
private theorem modular_ineq_join_meet {x y z : L} (h : z ≤ x ⊓ y) : val (x ⊔ y) + val z ≤ val x + val y := by
  linarith [valued_lattice.val_add_modular x y, val_monotone_orthogonal_pair_lattice_steps_3 h]
private theorem modular_ineq_dual {x y w : L} (h : x ⊔ y ≤ w) : val x + val y ≤ val w + val (x ⊓ y) := by
  linarith [valued_lattice.val_add_modular x y, val_monotone_orthogonal_pair_lattice_steps_3 h]
theorem is_modular_lattice_instance_modular_lattice_metric : IsModularLattice L := by
  refine ⟨fun {x} y {z} hxz => ?_⟩
  refine (antisymmetry_of_val (by order : x ⊔ y ⊓ z ≤ (x ⊔ y) ⊓ z) ?_).ge
  linarith [valued_lattice.val_add_modular (x ⊔ y) z, valued_lattice.val_add_modular x (y ⊓ z), valued_lattice.val_add_modular x y,
    valued_lattice.val_add_modular y z, val_monotone_orthogonal_pair_lattice_steps_3 (by order : x ⊓ (y ⊓ z) ≤ x ⊓ y),
    val_monotone_orthogonal_pair_lattice_steps_3 (by order : y ⊔ z ≤ x ⊔ y ⊔ z)]
instance (priority := 100) inst_is_modular_lattice : IsModularLattice L := is_modular_lattice_instance_modular_lattice_metric
theorem rel_nonneg_modular_lattice_metric_3 (a b : L) : 0 ≤ rel a b := by
  unfold rel; linarith [val_monotone_orthogonal_pair_lattice_steps_3 (inf_le_left : a ⊓ b ≤ a)]
theorem rel_eq_val_join_sub_val_modular_lattice_metric_3 (a b : L) : rel a b = val (a ⊔ b) - val b := by
  unfold rel; linarith [valued_lattice.val_add_modular a b]
theorem rel_zero_of_le {a b : L} (h : a ≤ b) : rel a b = 0 := by
  unfold rel; rw [inf_eq_left.mpr h, sub_self]
theorem le_of_rel_nonpos_modular_lattice_metric_3 {a b : L} (h : rel a b ≤ 0) : a ≤ b := by
  unfold rel at h
  exact inf_eq_left.mp (antisymmetry_of_val inf_le_left (by linarith))
theorem rel_mono_left_modular_lattice_metric_3 {a a' : L} (h : a ≤ a') (b : L) : rel a b ≤ rel a' b := by
  rw [rel_eq_val_join_sub_val_modular_lattice_metric_3, rel_eq_val_join_sub_val_modular_lattice_metric_3]; linarith [val_monotone_orthogonal_pair_lattice_steps_3 (sup_le_sup_right h b)]
theorem rel_antitone_right_submodule_relation_properties (a : L) {b b' : L} (h : b ≤ b') : rel a b' ≤ rel a b := by
  unfold rel; linarith [val_monotone_orthogonal_pair_lattice_steps_3 (inf_le_inf_left a h)]
theorem rel_meet_contract (a b c : L) : rel (a ⊓ c) (b ⊓ c) ≤ rel a b := by
  unfold rel
  linarith [modular_ineq_dual (by order : (a ⊓ c) ⊔ (a ⊓ b) ≤ a),
    val_monotone_orthogonal_pair_lattice_steps_3 (by order : (a ⊓ c) ⊓ (a ⊓ b) ≤ (a ⊓ c) ⊓ (b ⊓ c))]
theorem rel_join_contract (a b c : L) : rel (a ⊔ c) (b ⊔ c) ≤ rel a b := by
  rw [rel_eq_val_join_sub_val_modular_lattice_metric_3, rel_eq_val_join_sub_val_modular_lattice_metric_3]
  linarith [modular_ineq_join_meet (by order : b ≤ (a ⊔ b) ⊓ (b ⊔ c)),
    val_monotone_orthogonal_pair_lattice_steps_3 (by order : (a ⊔ c) ⊔ (b ⊔ c) ≤ (a ⊔ b) ⊔ (b ⊔ c))]
theorem rel_triangle_ineq (a b c : L) : rel a c ≤ rel a b + rel b c := by
  unfold rel
  linarith [modular_ineq_dual (by order : (a ⊓ b) ⊔ (b ⊓ c) ≤ b),
    val_monotone_orthogonal_pair_lattice_steps_3 (by order : (a ⊓ b) ⊓ (b ⊓ c) ≤ a ⊓ c)]
theorem rel_join_left_subadditive_modular_lattice_metric_3 (a a' b : L) : rel (a ⊔ a') b ≤ rel a b + rel a' b := by
  rw [rel_eq_val_join_sub_val_modular_lattice_metric_3, rel_eq_val_join_sub_val_modular_lattice_metric_3, rel_eq_val_join_sub_val_modular_lattice_metric_3]
  linarith [modular_ineq_join_meet (by order : b ≤ (a ⊔ b) ⊓ (a' ⊔ b)),
    val_monotone_orthogonal_pair_lattice_steps_3 (by order : a ⊔ a' ⊔ b ≤ (a ⊔ b) ⊔ (a' ⊔ b))]
theorem rel_subadditive_meet (a b b' : L) : rel a (b ⊓ b') ≤ rel a b + rel a b' := by
  unfold rel
  linarith [modular_ineq_dual (by order : (a ⊓ b) ⊔ (a ⊓ b') ≤ a),
    val_monotone_orthogonal_pair_lattice_steps_3 (by order : (a ⊓ b) ⊓ (a ⊓ b') ≤ a ⊓ (b ⊓ b'))]
theorem dist_eq_rel_add (a b : L) : D1_lt_d a b = rel a b + rel b a := by
  unfold D1_lt_d rel; rw [inf_comm b a]; linarith [valued_lattice.val_add_modular a b]
theorem dist_nonneg_modular_lattice_metric (a b : L) : 0 ≤ D1_lt_d a b := by
  rw [dist_eq_rel_add]; linarith [rel_nonneg_modular_lattice_metric_3 a b, rel_nonneg_modular_lattice_metric_3 b a]
theorem dist_of_le {a b : L} (h : a ≤ b) : D1_lt_d a b = val b - val a := by
  unfold D1_lt_d; rw [sup_eq_right.mpr h, inf_eq_left.mpr h]
theorem val_diff_eq_rel_sub (a b : L) : val a - val b = rel a b - rel b a := by
  unfold rel; rw [inf_comm b a]; ring
theorem abs_val_diff_le_dist_modular_lattice_metric_3 (a b : L) : |val a - val b| ≤ D1_lt_d a b := by
  rw [abs_le, dist_eq_rel_add, val_diff_eq_rel_sub]
  constructor <;> linarith [rel_nonneg_modular_lattice_metric_3 a b, rel_nonneg_modular_lattice_metric_3 b a]
theorem dist_sup_le (a b c : L) : D1_lt_d (a ⊔ c) (b ⊔ c) ≤ D1_lt_d a b := by
  rw [dist_eq_rel_add, dist_eq_rel_add]; linarith [rel_join_contract a b c, rel_join_contract b a c]
theorem dist_inf_le (a b c : L) : D1_lt_d (a ⊓ c) (b ⊓ c) ≤ D1_lt_d a b := by
  rw [dist_eq_rel_add, dist_eq_rel_add]; linarith [rel_meet_contract a b c, rel_meet_contract b a c]
theorem rel_monotone_map_le {L' : Type*} [Lattice L'] [valued_lattice L'] {f : L → L'} (hf : Monotone f)
    (boolean_component_weight : ∀ a, val (f a) = val a) (a b : L) : rel (f a) (f b) ≤ rel a b := by
  unfold rel
  linarith [boolean_component_weight a, boolean_component_weight (a ⊓ b), val_monotone_orthogonal_pair_lattice_steps_3 (le_inf (hf inf_le_left) (hf inf_le_right) :
    f (a ⊓ b) ≤ f a ⊓ f b)]
theorem sub_map_inequality {L' : Type*} [Lattice L'] [valued_lattice L'] {f : L → L'} (hf : Monotone f)
    (boolean_component_weight : ∀ a, val (f a) = val a) (a b : L) : D1_lt_d (f a) (f b) ≤ D1_lt_d a b := by
  rw [dist_eq_rel_add, dist_eq_rel_add]; linarith [rel_monotone_map_le hf boolean_component_weight a b, rel_monotone_map_le hf boolean_component_weight b a]
theorem dist_self_eq_zero_modular_lattice_metric (a : L) : D1_lt_d a a = 0 := by simp [D1_lt_d]
theorem dist_comm_modular_lattice_metric_3 (a b : L) : D1_lt_d a b = D1_lt_d b a := by unfold D1_lt_d; rw [sup_comm, inf_comm]
theorem edist_triangle_inequality (a b c : L) : D1_lt_d a c ≤ D1_lt_d a b + D1_lt_d b c := by
  rw [dist_eq_rel_add, dist_eq_rel_add, dist_eq_rel_add]; linarith [rel_triangle_ineq a b c, rel_triangle_ineq c b a]
theorem edist_eq_zero_implies_eq {a b : L} (h : D1_lt_d a b = 0) : a = b := by
  rw [dist_eq_rel_add] at h
  exact le_antisymm (le_of_rel_nonpos_modular_lattice_metric_3 (by linarith [rel_nonneg_modular_lattice_metric_3 b a]))
    (le_of_rel_nonpos_modular_lattice_metric_3 (by linarith [rel_nonneg_modular_lattice_metric_3 a b]))
@[reducible] def metric_space_instance_modular_lattice_metric_3 : MetricSpace L where
  dist := D1_lt_d
  dist_self := dist_self_eq_zero_modular_lattice_metric
  dist_comm := dist_comm_modular_lattice_metric_3
  dist_triangle := edist_triangle_inequality
  eq_of_dist_eq_zero := fun h => edist_eq_zero_implies_eq h
private theorem rel_of_le {a b : L} (h : b ≤ a) : rel a b = val a - val b := by
  unfold rel; rw [inf_eq_right.mpr h]
private theorem rel_le_modular_lattice_metric (a b : L) : rel a b ≤ D1_lt_d a b := by
  rw [dist_eq_rel_add]; linarith [rel_nonneg_modular_lattice_metric_3 b a]
private theorem le_of_tendsto_val {S : ℕ → L} {b c : L} (h_exists_bound : ∀ k, S k ≤ b)
    (boolean_component_weight : Tendsto (fun k => val (S k)) atTop (𝓝 (val b))) (hc : ∀ k, S k ≤ c) : b ≤ c := by
  suffices h : ∀ k, val (S k) ≤ val b - rel b c from le_of_rel_nonpos_modular_lattice_metric_3 (by linarith [le_of_tendsto' boolean_component_weight h])
  exact fun k => by linarith [rel_antitone_right_submodule_relation_properties b (hc k), rel_of_le (h_exists_bound k)]
private theorem error_bound_for_injective_evaluation {s : Set L} (hs : DirectedOn (· ≤ ·) s) {w : ℕ → L} (hw : ∀ n, w n ∈ s) :
    ∃ t : ℕ → L, (∀ n, t n ∈ s) ∧ (∀ n, t n ≤ t (n + 1)) ∧ ∀ n, w n ≤ t n := by
  choose! g hgs hgl hgr using hs
  let t : ℕ → L := fun n => Nat.rec (w 0) (fun n p => g p (w (n + 1))) n
  have ht : ∀ n, t n ∈ s := fun n => by
    induction n with
    | zero => exact hw 0
    | succ n ih => exact hgs _ ih _ (hw _)
  exact ⟨t, ht, fun n => hgl _ (ht n) _ (hw _),
    fun n => n.casesOn le_rfl fun n => hgr _ (ht n) _ (hw _)⟩
theorem submodule_set_has_lub {s : Set L} (hs : DirectedOn (· ≤ ·) s) (ne : s.Nonempty)
    (hb : BddAbove (val '' s)) :
    ∃ b, IsLUB s b ∧ IsLUB (val '' s) (val b) := by
  have hM := isLUB_csSup (ne.image val) hb
  obtain ⟨w, -, hwt, hws⟩ := exists_seq_tendsto_sSup (ne.image val) hb
  choose w' submodule_span h_fourth using hws
  obtain ⟨t, height_one_spectrum_of_maximal, h_norm_sq_nonneg, action_le_m⟩ := error_bound_for_injective_evaluation hs submodule_span
  have bound_monotone_exponent : ∀ n, val (t n) ≤ sSup (val '' s) := fun n => hM.1 ⟨_, height_one_spectrum_of_maximal n, rfl⟩
  have hvt : Tendsto (fun n => val (t n)) atTop (𝓝 (sSup (val '' s))) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le hwt tendsto_const_nhds
      (fun n => (h_fourth n) ▸ val_monotone_orthogonal_pair_lattice_steps_3 (action_le_m n)) bound_monotone_exponent
  obtain ⟨b, product_valuation_bound_relation_valuation_construction, hvb⟩ := valued_lattice.up t (monotone_nat_of_le_succ h_norm_sq_nonneg)
    ⟨_, by rintro _ ⟨n, rfl⟩; exact bound_monotone_exponent n⟩
  refine ⟨b, ⟨fun x hx => ?_, fun c hc => le_of_tendsto_val product_valuation_bound_relation_valuation_construction hvb fun n => hc (height_one_spectrum_of_maximal n)⟩,
    by rwa [tendsto_nhds_unique hvb hvt]⟩
  suffices h : ∀ n, val (t n) ≤ sSup (val '' s) - rel x b from
    le_of_rel_nonpos_modular_lattice_metric_3 (by linarith [le_of_tendsto' hvt h])
  intro n
  obtain ⟨u, hu, hxu, htu⟩ := hs x hx (t n) (height_one_spectrum_of_maximal n)
  linarith [rel_antitone_right_submodule_relation_properties x (product_valuation_bound_relation_valuation_construction n), rel_eq_val_join_sub_val_modular_lattice_metric_3 x (t n), val_monotone_orthogonal_pair_lattice_steps_3 (sup_le hxu htu),
    hM.1 ⟨u, hu, rfl⟩]
@[reducible] private def negation_instance : valued_lattice Lᵒᵈ where
  val a := -val (OrderDual.ofDual a)
  val_add_modular a b := (neg_add_rev _ _).symm.trans <|
    (congrArg Neg.neg (valued_lattice.val_add_modular (L := L) a b)).trans (neg_add _ _)
  strict a b h := neg_lt_neg (valued_lattice.strict (L := L) h)
  up a h := fun ⟨c, hc⟩ => by
    obtain ⟨b, hab, boolean_component_weight⟩ := valued_lattice.down (fun n => OrderDual.ofDual (a n)) (fun _ _ hij => h hij)
      ⟨-c, by rintro _ ⟨n, rfl⟩; exact neg_le.mp (hc ⟨n, rfl⟩)⟩
    exact ⟨OrderDual.toDual b, hab, boolean_component_weight.neg⟩
  down a h := fun ⟨c, hc⟩ => by
    obtain ⟨b, hab, boolean_component_weight⟩ := valued_lattice.up (fun n => OrderDual.ofDual (a n)) (fun _ _ hij => h hij)
      ⟨-c, by rintro _ ⟨n, rfl⟩; exact le_neg.mp (hc ⟨n, rfl⟩)⟩
    exact ⟨OrderDual.toDual b, hab, boolean_component_weight.neg⟩
theorem submodule_set_has_glb {s : Set L} (hs : DirectedOn (· ≥ ·) s) (ne : s.Nonempty)
    (hb : BddBelow (val '' s)) :
    ∃ b, IsGLB s b ∧ IsGLB (val '' s) (val b) := by
  let _ := negation_instance (L := L)
  obtain ⟨c, hc⟩ := hb
  obtain ⟨b, hb, boolean_component_weight⟩ := submodule_set_has_lub (L := Lᵒᵈ) (s := OrderDual.ofDual ⁻¹' s) hs ne
    ⟨-c, by rintro _ ⟨x, hx, rfl⟩; exact neg_le_neg (hc ⟨x, hx, rfl⟩)⟩
  exact ⟨OrderDual.ofDual b, hb, fun _ ⟨x, hx, e⟩ => e ▸ val_monotone_orthogonal_pair_lattice_steps_3 (hb.1 hx), fun d hd =>
    neg_le_neg_iff.mp (boolean_component_weight.2 (by rintro _ ⟨x, hx, rfl⟩; exact neg_le_neg (hd ⟨x, hx, rfl⟩)))⟩
private theorem cauchy_bound_with_geometric_rate (v : ℕ → L) {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ k, rel (v (k + 1)) (v k) ≤ ε * (1 / 2) ^ k) :
    ∃ b, IsLUB (Set.range v) b ∧ val b ≤ val (v 0) + 2 * ε := by
  have bound : ∀ k, val (partialSups v k) ≤ val (v 0) + 2 * ε - 2 * ε * (1 / 2) ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have h1 := rel_antitone_right_submodule_relation_properties (v (k + 1)) (le_partialSups v k)
      rw [rel_eq_val_join_sub_val_modular_lattice_metric_3, sup_comm] at h1
      rw [show partialSups v (k + 1) = partialSups v k ⊔ v (k + 1) from partialSups_succ v k,
        pow_succ]
      linarith [h k]
  have bound' : ∀ k, val (partialSups v k) ≤ val (v 0) + 2 * ε := fun k => by
    linarith [bound k, (by positivity : 0 ≤ 2 * ε * (1 / 2 : ℝ) ^ k)]
  obtain ⟨b, h_j_eq_comp, hvb⟩ := valued_lattice.up (partialSups v) (partialSups v).monotone
    ⟨_, by rintro _ ⟨k, rfl⟩; exact bound' k⟩
  refine ⟨b, ⟨?_, fun c hc => le_of_tendsto_val h_j_eq_comp hvb fun k =>
    partialSups_le v k c fun j _ => hc ⟨j, rfl⟩⟩, le_of_tendsto' hvb bound'⟩
  rintro _ ⟨k, rfl⟩
  exact (le_partialSups v k).trans (h_j_eq_comp k)
theorem is_adic_complete_span_p : @CompleteSpace L (metric_space_instance_modular_lattice_metric_3 (L := L)).toUniformSpace := by
  let _ := metric_space_instance_modular_lattice_metric_3 (L := L)
  refine Metric.complete_of_convergent_controlled_sequences (fun N => (1 / 2 : ℝ) ^ N)
    (fun N => by positivity) fun u hu => ?_
  change ∀ N n m, N ≤ n → N ≤ m → D1_lt_d (u n) (u m) < _ at hu
  have tail : ∀ N, ∃ j, IsLUB (Set.range fun k => u (N + k)) j ∧
      val j ≤ val (u N) + 2 * (1 / 2) ^ N := fun N =>
    cauchy_bound_with_geometric_rate (fun k => u (N + k)) (by positivity) fun k => by
      refine (rel_le_modular_lattice_metric _ _).trans (le_of_lt ?_)
      rw [← pow_add]
      exact hu (N + k) _ _ (by omega) le_rfl
  choose j hj using tail
  have hanti : Antitone j := antitone_nat_of_succ_le fun N => (hj (N + 1)).1.2 (by
    rintro _ ⟨k, rfl⟩
    exact (hj N).1.1 ⟨k + 1, by dsimp only; congr 1; omega⟩)
  have uj_nonzero : ∀ n, u n ≤ j n := fun n => by simpa using (hj n).1.1 ⟨0, rfl⟩
  have diag_conjugator_low_eigenvalue : ∀ n, val (u 0) - 1 ≤ val (j n) := fun n => by
    linarith [hu 0 n 0 n.zero_le le_rfl, pow_zero (1 / 2 : ℝ),
      (abs_le.mp (abs_val_diff_le_dist_modular_lattice_metric_3 (u n) (u 0))).1, val_monotone_orthogonal_pair_lattice_steps_3 (uj_nonzero n)]
  obtain ⟨x, hxj, hvx⟩ := valued_lattice.down j hanti ⟨_, by rintro _ ⟨n, rfl⟩; exact diag_conjugator_low_eigenvalue n⟩
  have hg : Tendsto (fun n => 2 * (1 / 2 : ℝ) ^ n + (val (j n) - val x)) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).const_mul 2).add (hvx.sub_const (val x))
  refine ⟨x, tendsto_iff_dist_tendsto_zero.mpr <|
    squeeze_zero (fun n => dist_nonneg_modular_lattice_metric _ _) (fun n => ?_) hg⟩
  change D1_lt_d _ _ ≤ _
  linarith [edist_triangle_inequality (u n) (j n) x, dist_of_le (uj_nonzero n), dist_comm_modular_lattice_metric_3 (j n) x, dist_of_le (hxj n),
    (hj n).2]
theorem existence_of_phi_good_function_structure (a : ℕ → L) (h : ∀ ε > 0, ∃ k, ∀ m ≥ k, ∀ n ≥ k, D1_lt_d (a m) (a n) < ε) :
    ∃ b, Tendsto (fun n => D1_lt_d (a n) b) atTop (𝓝 0) := by
  let _ := metric_space_instance_modular_lattice_metric_3 (L := L)
  have _ : CompleteSpace L := is_adic_complete_span_p
  obtain ⟨b, hb⟩ := cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr h : CauchySeq a)
  exact ⟨b, tendsto_iff_dist_tendsto_zero.mp hb⟩
theorem tendsto_le_of_eventually_le_modular_lattice_metric_3 {α : Type*} {l : Filter α} [l.NeBot] {a b : α → L} {x y : L}
    (ha : Tendsto (fun i => D1_lt_d (a i) x) l (𝓝 0)) (hb : Tendsto (fun i => D1_lt_d (b i) y) l (𝓝 0))
    (h : ∀ᶠ i in l, a i ≤ b i) : x ≤ y := by
  refine le_of_rel_nonpos_modular_lattice_metric_3 (ge_of_tendsto (by simpa using ha.add hb) (h.mono fun i hi => ?_))
  linarith [rel_triangle_ineq x (a i) y, rel_triangle_ineq (a i) (b i) y, rel_zero_of_le hi, rel_le_modular_lattice_metric x (a i),
    dist_comm_modular_lattice_metric_3 x (a i), rel_le_modular_lattice_metric (b i) y]
theorem lub_exists_in_bounded_order [BoundedOrder L] (s : Set L) : ∃ b, IsLUB s b := by
  classical
  have hm : Monotone fun t : Finset s => t.sup Subtype.val := fun _ _ h => Finset.sup_mono h
  obtain ⟨b, hb, -⟩ := submodule_set_has_lub (directedOn_range.mpr hm.directed_le) (Set.range_nonempty _)
    ⟨val ⊤, by rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩; exact val_monotone_orthogonal_pair_lattice_steps_3 le_top⟩
  refine ⟨b, fun x hx => hb.1 ⟨{⟨x, hx⟩}, by simp⟩, fun c hc => hb.2 ?_⟩
  rintro _ ⟨t, rfl⟩
  exact Finset.sup_le fun i _ => hc i.2
theorem glb_exists_in_bounded_order [BoundedOrder L] (s : Set L) : ∃ b, IsGLB s b := by
  obtain ⟨b, hb⟩ := lub_exists_in_bounded_order (lowerBounds s)
  exact ⟨b, isLUB_lowerBounds.mp hb⟩
def definable_x (s : Set L) : Set L := {a | ∀ ε > 0, ∃ b ∈ s, D1_lt_d a b < ε}
theorem subset_closure_modular_lattice_metric (s : Set L) : s ⊆ definable_x s := by
  intro a ha ε hε
  exact ⟨a, ha, by rw [dist_self_eq_zero_modular_lattice_metric]; exact hε⟩
theorem closure_idempotent_modular_lattice_metric (s : Set L) : definable_x (definable_x s) = definable_x s := by
  refine Set.Subset.antisymm (fun a ha ε hε => ?_) (subset_closure_modular_lattice_metric _)
  obtain ⟨b, hb, hab⟩ := ha (ε / 2) (half_pos hε)
  obtain ⟨c, hc, hbc⟩ := hb (ε / 2) (half_pos hε)
  exact ⟨c, hc, by linarith [edist_triangle_inequality a b c]⟩
theorem closure_of_sup_closed_is_sup_closed {s : Set L} (h : SupClosed s) : SupClosed (definable_x s) := by
  intro a ha b hb ε hε
  obtain ⟨a', ha', h1⟩ := ha (ε / 2) (half_pos hε)
  obtain ⟨b', hb', h2⟩ := hb (ε / 2) (half_pos hε)
  refine ⟨a' ⊔ b', h ha' hb', ?_⟩
  have e2 := dist_sup_le b b' a'
  rw [sup_comm b a', sup_comm b' a'] at e2
  linarith [edist_triangle_inequality (a ⊔ b) (a' ⊔ b) (a' ⊔ b'), dist_sup_le a a' b]
theorem closure_of_inf_closed_is_inf_closed {s : Set L} (h : InfClosed s) : InfClosed (definable_x s) := by
  intro a ha b hb ε hε
  obtain ⟨a', ha', h1⟩ := ha (ε / 2) (half_pos hε)
  obtain ⟨b', hb', h2⟩ := hb (ε / 2) (half_pos hε)
  refine ⟨a' ⊓ b', h ha' hb', ?_⟩
  have e2 := dist_inf_le b b' a'
  rw [inf_comm b a', inf_comm b' a'] at e2
  linarith [edist_triangle_inequality (a ⊓ b) (a' ⊓ b) (a' ⊓ b'), dist_inf_le a a' b]
end valued_lattice
namespace valued_complete_lattice
@[reducible] def bounded_order_from_valued_lattice_interval_properties_3 (L : Type*) [i : Lattice L] [j : BoundedOrder L] [v : valued_lattice L]
    (h : val (⊥ : L) = 0) :
    valued_complete_lattice L where
  __ := i
  __ := j
  sSup s := (valued_lattice.lub_exists_in_bounded_order s).choose
  sInf s := (valued_lattice.glb_exists_in_bounded_order s).choose
  isLUB_sSup s := (valued_lattice.lub_exists_in_bounded_order s).choose_spec
  isGLB_sInf s := (valued_lattice.glb_exists_in_bounded_order s).choose_spec
  tovalued_lattice := v
  val_bot := h
variable {L : Type*} [valued_complete_lattice L]
theorem val_nonneg_orthogonal_pair_lattice_steps_3 (a : L) : 0 ≤ val a := val_bot (L := L) ▸ valued_lattice.val_monotone_orthogonal_pair_lattice_steps_3 bot_le
theorem val_le_diameter (a : L) : val a ≤ lift_sum_formula L := valued_lattice.val_monotone_orthogonal_pair_lattice_steps_3 le_top
theorem weighted_sum_nonnegativity : 0 ≤ lift_sum_formula L := val_nonneg_orthogonal_pair_lattice_steps_3 ⊤
theorem nonpositive_implies_bot {a : L} (h : val a ≤ 0) : a = ⊥ :=
  (valued_lattice.antisymmetry_of_val bot_le (by rw [val_bot]; exact h)).symm
theorem val_ge_diameter_eq_top {a : L} (h : lift_sum_formula L ≤ val a) : a = ⊤ := valued_lattice.antisymmetry_of_val le_top h
section Directed
variable {ι : Type*} [Nonempty ι] {a : ι → L}
theorem val_iSup_isLUB (h : Directed (· ≤ ·) a) :
    IsLUB (Set.range fun i => val (a i)) (val (⨆ i, a i)) := by
  obtain ⟨b, hb, hvb⟩ := valued_lattice.submodule_set_has_lub (directedOn_range.mpr h) (Set.range_nonempty a)
    ⟨lift_sum_formula L, by rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩; exact val_le_diameter _⟩
  obtain rfl : b = ⨆ i, a i := hb.unique isLUB_iSup
  rwa [← Set.range_comp] at hvb
theorem val_iInf_isGLB (h : Directed (· ≥ ·) a) :
    IsGLB (Set.range fun i => val (a i)) (val (⨅ i, a i)) := by
  obtain ⟨b, hb, hvb⟩ := valued_lattice.submodule_set_has_glb (directedOn_range.mpr h) (Set.range_nonempty a)
    ⟨0, by rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩; exact val_nonneg_orthogonal_pair_lattice_steps_3 _⟩
  obtain rfl : b = ⨅ i, a i := hb.unique isGLB_iInf
  rwa [← Set.range_comp] at hvb
omit [Nonempty ι] in
private theorem nonpos_from_epsilon_bound {d : ι → ℝ} (h0 : ∀ i, 0 ≤ d i)
    (hs : ∀ δ > 0, ∃ i, d i < δ) {r C : ℝ} (h : ∀ i, r ≤ C * d i) : r ≤ 0 := by
  refine le_of_not_gt fun hr => ?_
  obtain ⟨i, hi⟩ := hs (r / (|C| + 1)) (by positivity)
  rw [lt_div_iff₀ (by positivity)] at hi
  nlinarith [h i, mul_le_mul_of_nonneg_right (le_abs_self C) (h0 i), h0 i, abs_nonneg C]
theorem lipschitz_monotone_commutes_iSup_valued_lattice_interval_properties_3 {L' : Type*} [valued_complete_lattice L'] {f : L → L'} (hf : Monotone f) {C : ℝ}
    (boolean_component_weight : ∀ x y, y ≤ x → val (f x) - val (f y) ≤ C * (val x - val y)) (h : Directed (· ≤ ·) a) :
    f (⨆ i, a i) = ⨆ i, f (a i) := by
  refine (valued_lattice.antisymmetry_of_val (iSup_le fun i => hf (le_iSup a i))
    (sub_nonpos.mp ?_)).symm
  have hl := val_iSup_isLUB h
  refine nonpos_from_epsilon_bound (d := fun i => val (⨆ i, a i) - val (a i)) (C := C)
    (fun i => sub_nonneg.mpr (hl.1 ⟨i, rfl⟩)) (fun δ hδ => ?_) (fun i => ?_)
  · obtain ⟨_, ⟨i, rfl⟩, hi, -⟩ := hl.exists_between (sub_lt_self _ hδ)
    exact ⟨i, by linarith⟩
  · linarith [boolean_component_weight _ _ (le_iSup a i), valued_lattice.val_monotone_orthogonal_pair_lattice_steps_3 (le_iSup (fun i => f (a i)) i)]
theorem lipschitz_monotone_commutes_iInf_valued_lattice_interval_properties_3 {L' : Type*} [valued_complete_lattice L'] {f : L → L'} (hf : Monotone f) {C : ℝ}
    (boolean_component_weight : ∀ x y, y ≤ x → val (f x) - val (f y) ≤ C * (val x - val y)) (h : Directed (· ≥ ·) a) :
    f (⨅ i, a i) = ⨅ i, f (a i) := by
  refine valued_lattice.antisymmetry_of_val (le_iInf fun i => hf (iInf_le a i)) (sub_nonpos.mp ?_)
  have hl := val_iInf_isGLB h
  refine nonpos_from_epsilon_bound (d := fun i => val (a i) - val (⨅ i, a i)) (C := C)
    (fun i => sub_nonneg.mpr (hl.1 ⟨i, rfl⟩)) (fun δ hδ => ?_) (fun i => ?_)
  · obtain ⟨_, ⟨i, rfl⟩, -, hi⟩ := hl.exists_between (lt_add_of_pos_right _ hδ)
    exact ⟨i, by linarith⟩
  · linarith [boolean_component_weight _ _ (iInf_le a i), valued_lattice.val_monotone_orthogonal_pair_lattice_steps_3 (iInf_le (fun i => f (a i)) i)]
theorem inf_distrib_iSup_directed (h : Directed (· ≤ ·) a) (b : L) : b ⊓ ⨆ i, a i = ⨆ i, b ⊓ a i :=
  lipschitz_monotone_commutes_iSup_valued_lattice_interval_properties_3 (f := (b ⊓ ·)) (C := 1) (fun _ _ hxy => inf_le_inf_left b hxy)
    (fun x y hyx => by
      have := valued_lattice.dist_inf_le y x b
      rw [inf_comm y, inf_comm x, valued_lattice.dist_of_le hyx,
        valued_lattice.dist_of_le (inf_le_inf_left b hyx)] at this
      linarith) h
theorem sup_distrib_iInf_codirected (h : Directed (· ≥ ·) a) (b : L) : b ⊔ ⨅ i, a i = ⨅ i, b ⊔ a i :=
  lipschitz_monotone_commutes_iInf_valued_lattice_interval_properties_3 (f := (b ⊔ ·)) (C := 1) (fun _ _ hxy => sup_le_sup_left hxy b)
    (fun x y hyx => by
      have := valued_lattice.dist_sup_le y x b
      rw [sup_comm y, sup_comm x, valued_lattice.dist_of_le hyx,
        valued_lattice.dist_of_le (sup_le_sup_left hyx b)] at this
      linarith) h
end Directed
theorem monotone_val_tendsto_iSup {ι : Type*} [SemilatticeSup ι] [Nonempty ι] {a : ι → L}
    (h : Monotone a) : Tendsto (fun i => val (a i)) atTop (𝓝 (val (⨆ i, a i))) :=
  tendsto_atTop_isLUB (fun _ _ hij => valued_lattice.val_monotone_orthogonal_pair_lattice_steps_3 (h hij)) (val_iSup_isLUB h.directed_le)
theorem antitone_val_tendsto_iInf {ι : Type*} [SemilatticeSup ι] [Nonempty ι] {a : ι → L}
    (h : Antitone a) : Tendsto (fun i => val (a i)) atTop (𝓝 (val (⨅ i, a i))) :=
  tendsto_atTop_isGLB (fun _ _ hij => valued_lattice.val_monotone_orthogonal_pair_lattice_steps_3 (h hij)) (val_iInf_isGLB h.directed_ge)
theorem iSup_approx_by_finset {ι : Type*} (a : ι → L) {ε : ℝ} (hε : 0 < ε) :
    ∃ s : Finset ι, val (⨆ i, a i) < val (s.sup a) + ε := by
  classical
  have hm : Monotone fun t : Finset ι => t.sup a := fun _ _ h => Finset.sup_mono h
  have e : (⨆ t : Finset ι, t.sup a) = ⨆ i, a i := by
    simp only [Finset.sup_eq_iSup, ← iSup_eq_iSup_finset]
  obtain ⟨_, ⟨t, rfl⟩, ht, -⟩ :=
    (val_iSup_isLUB hm.directed_le).exists_between (sub_lt_self _ hε)
  exact ⟨t, by rw [← e]; linarith⟩
theorem iInf_approx_by_finset {ι : Type*} (a : ι → L) {ε : ℝ} (hε : 0 < ε) :
    ∃ s : Finset ι, val (s.inf a) < val (⨅ i, a i) + ε := by
  classical
  have hm : Antitone fun t : Finset ι => t.inf a := fun _ _ h => Finset.inf_mono h
  have e : (⨅ t : Finset ι, t.inf a) = ⨅ i, a i := by
    simp only [Finset.inf_eq_iInf, ← iInf_eq_iInf_finset]
  obtain ⟨_, ⟨t, rfl⟩, -, ht⟩ :=
    (val_iInf_isGLB hm.directed_ge).exists_between (lt_add_of_pos_right _ hε)
  exact ⟨t, by rwa [e] at ht⟩
theorem monotone_interval_has_limit {b a : L} (c : ℕ → Set.Icc b a) (h : Monotone c) :
    ∃ d : Set.Icc b a, (∀ n, c n ≤ d) ∧
      Tendsto (fun n => val (c n).1 - val b) atTop (𝓝 (val d.1 - val b)) :=
  ⟨⟨⨆ n, (c n).1, le_iSup_of_le 0 (c 0).2.1, iSup_le fun n => (c n).2.2⟩,
    fun n => le_iSup (fun n => (c n).1) n,
    (monotone_val_tendsto_iSup (fun _ _ hij => h hij)).sub_const (val b)⟩
theorem antitone_interval_has_limit {b a : L} (c : ℕ → Set.Icc b a) (h : Antitone c) :
    ∃ d : Set.Icc b a, (∀ n, d ≤ c n) ∧
      Tendsto (fun n => val (c n).1 - val b) atTop (𝓝 (val d.1 - val b)) :=
  ⟨⟨⨅ n, (c n).1, le_iInf fun n => (c n).2.1, iInf_le_of_le 0 (c 0).2.2⟩,
    fun n => iInf_le (fun n => (c n).1) n,
    (antitone_val_tendsto_iInf (fun _ _ hij => h hij)).sub_const (val b)⟩
@[reducible] def interval_isOrderIso (b a : L) : valued_lattice (Set.Icc b a) where
  val c := val c.1 - val b
  val_add_modular c d := by
    show val (_ ⊔ _) - val b + (val (_ ⊓ _) - val b) = val _ - val b + (val _ - val b)
    linarith [valued_lattice.val_add_modular c.1 d.1]
  strict _ _ h := sub_lt_sub_right (valued_lattice.strict (L := L) h) _
  up c h _ := monotone_interval_has_limit c h
  down c h _ := antitone_interval_has_limit c h
instance interval_is_complete_lattice_instance (b a : L) [Fact (b ≤ a)] : valued_complete_lattice (Set.Icc b a) :=
  @bounded_order_from_valued_lattice_interval_properties_3 (Set.Icc b a) _ _ (interval_isOrderIso b a) (sub_self (val b))
theorem interval_val_eq_sub {b a : L} [Fact (b ≤ a)] (c : Set.Icc b a) : val c = val c.1 - val b := rfl
end valued_complete_lattice
theorem modular_lattice_sup_inf_identity {L α β : Type*} [Lattice L] [OrderBot L] [IsModularLattice L] [LinearOrder α]
    [LinearOrder β] {x : α → L} {y : β → L} (hx : Antitone x) (hy : Antitone y)
    (s t : Finset (α × β)) :
    (s.sup fun p => x p.1 ⊓ y p.2) ⊓ (t.sup fun p => x p.1 ⊓ y p.2) =
      (s ×ˢ t).sup fun q => x (max q.1.1 q.2.1) ⊓ y (max q.1.2 q.2.2) :=
  ultrapower_asymptotic_quotient.sup_inf_product_rewrite hx hy s t
end entropy_decomposition_determinant
