module

public import Proofs.modular_lattice_metric_2

@[expose] public section

open Filter Topology
noncomputable section
namespace entropy_decomposition_determinant

namespace valued_lattice
variable {L L' L'' : Type*} [Lattice L] [valued_lattice L] [Lattice L'] [valued_lattice L'] [Lattice L'']
  [valued_lattice L'']

private theorem val_eq_zero_implies_eq {a b : L} (h : ∀ ε > 0, D1_lt_d a b ≤ ε) : a = b :=
  letI := metric_space_instance_modular_lattice_metric_3 (L := L); eq_of_forall_dist_le h

private theorem subadditivity_meet (a b c d : L) : D1_lt_d (a ⊓ b) (c ⊓ d) ≤ D1_lt_d a c + D1_lt_d b d := by
  linarith [four_element_inequality a c b d, dist_nonneg_modular_lattice_metric (a ⊔ b) (c ⊔ d)]

theorem monotone_lipschitz_distance_bound {f : L → L'} (hf : Monotone f)
    (boolean_component_weight : ∀ a b, b ≤ a → val (f a) - val (f b) ≤ val a - val b) (a b : L) :
    D1_lt_d (f a) (f b) ≤ D1_lt_d a b := by
  unfold D1_lt_d
  linarith [val_monotone_orthogonal_pair_lattice_steps_3 (le_inf (hf inf_le_left) (hf inf_le_right) : f (a ⊓ b) ≤ f a ⊓ f b),
    val_monotone_orthogonal_pair_lattice_steps_3 (sup_le (hf le_sup_left) (hf le_sup_right) : f a ⊔ f b ≤ f (a ⊔ b)),
    boolean_component_weight (a ⊔ b) (a ⊓ b) (inf_le_left.trans le_sup_left)]

theorem lipschitz_extension_to_linear {s : Set L} (dense : ∀ a, a ∈ definable_x s) {f g : L → L'}
    (hf : ∀ a b, D1_lt_d (f a) (f b) ≤ D1_lt_d a b)
    (hg : ∀ a b, D1_lt_d (g a) (g b) ≤ D1_lt_d a b) (h : ∀ a ∈ s, f a = g a) (a : L) : f a = g a := by
  refine val_eq_zero_implies_eq fun ε hε => ?_
  obtain ⟨b, hb, hab⟩ := dense a (ε / 2) (by positivity)
  linarith [edist_triangle_inequality (f a) (f b) (g a), hf a b, (h b hb).symm ▸ hg b a, dist_comm_modular_lattice_metric_3 b a]

section Extend
variable {P : L → L' → Prop} (val_eq : ∀ {a a'}, P a a' → val a' = val a)
  (inf : ∀ {a a' b b'}, P a a' → P b b' → P (a ⊓ b) (a' ⊓ b'))
  (dense : ∀ a, a ∈ definable_x {b | ∃ b', P b b'})
include val_eq inf

theorem distance_preserved_by_relation {a b : L} {a' b' : L'} (ha : P a a') (hb : P b b') :
    D1_lt_d a' b' = D1_lt_d a b := by
  rw [formula_modular_lattice_metric, formula_modular_lattice_metric, val_eq ha, val_eq hb, val_eq (inf ha hb)]

include dense

theorem exists_approximating_element (a : L) : ∃ c : L', ∀ x x', P x x' → D1_lt_d c x' ≤ D1_lt_d a x := by
  choose y hy hd using fun n : ℕ => dense a (1 / ((n : ℝ) + 1)) (by positivity)
  choose y' hy using hy
  have ht : Tendsto (fun n : ℕ => D1_lt_d a (y n)) atTop (𝓝 0) :=
    squeeze_zero (fun n => dist_nonneg_modular_lattice_metric _ _) (fun n => (hd n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨c, hc⟩ := existence_of_phi_good_function_structure y' fun ε hε => by
    obtain ⟨k, hk⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds (half_pos hε)))
    exact ⟨k, fun m hm n hn => by
      linarith [distance_preserved_by_relation val_eq inf (hy m) (hy n), hk m hm, hk n hn,
        edist_triangle_inequality (y m) a (y n), dist_comm_modular_lattice_metric_3 (y m) a]⟩
  refine ⟨c, fun x x' hxx => ?_⟩
  simpa using le_of_tendsto_of_tendsto' tendsto_const_nhds ((hc.add ht).add_const (D1_lt_d a x))
    fun n => by linarith [edist_triangle_inequality c (y' n) x', dist_comm_modular_lattice_metric_3 c (y' n), edist_triangle_inequality (y n) a x,
      distance_preserved_by_relation    val_eq inf (hy n) hxx, dist_comm_modular_lattice_metric_3 (y n) a]

theorem base_change_nonempty : ∃ f : L → L', (∀ a a', P a a' → f a = a') ∧ (∀ a, val (f a) = val a) ∧
    ∀ a b, f (a ⊓ b) = f a ⊓ f b := by
  choose f hf using exists_approximating_element val_eq inf dense
  refine ⟨f, fun a a' h => ?_, fun a => ?_, fun a b => ?_⟩
  · exact edist_eq_zero_implies_eq (le_antisymm (by simpa [dist_self_eq_zero_modular_lattice_metric] using hf a a a' h) (dist_nonneg_modular_lattice_metric _ _))
  · refine eq_of_forall_dist_le fun ε hε => ?_
    obtain ⟨x, ⟨x', hx⟩, hax⟩ := dense a (ε / 2) (by positivity)
    rw [Real.dist_eq]
    linarith [val_eq hx ▸ abs_val_diff_le_dist_modular_lattice_metric_3 (f a) x', abs_sub_le (val (f a)) (val x) (val a),
      abs_val_diff_le_dist_modular_lattice_metric_3 x a, hf a x x' hx, dist_comm_modular_lattice_metric_3 x a]
  · refine val_eq_zero_implies_eq fun ε hε => ?_
    obtain ⟨x, ⟨x', hx⟩, hax⟩ := dense a (ε / 4) (by positivity)
    obtain ⟨y, ⟨y', hy⟩, hby⟩ := dense b (ε / 4) (by positivity)
    linarith [hf (a ⊓ b) _ _ (inf hx hy), subadditivity_meet a b x y, hf a x x' hx, hf b y y' hy,
      subadditivity_meet (f a) (f b) x' y', edist_triangle_inequality (f (a ⊓ b)) (x' ⊓ y') (f a ⊓ f b),
      dist_comm_modular_lattice_metric_3 (x' ⊓ y') (f a ⊓ f b)]
end Extend
end valued_lattice

end entropy_decomposition_determinant
