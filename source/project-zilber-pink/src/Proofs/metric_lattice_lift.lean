module

public import Proofs.lipschitz_valuation_extension

@[expose] public section

open Filter Topology
noncomputable section
namespace entropy_decomposition_determinant

namespace valued_lattice
variable {L L' : Type*} [Lattice L] [valued_lattice L] [Lattice L'] [valued_lattice L']

theorem rel_bounded_by_metric (a b : L) : rel a b ≤ D1_lt_d a b := by
  linarith [dist_eq_rel_add a b, rel_nonneg_modular_lattice_metric_3 b a]

theorem rel_triangle_inequality_modular_lattice_metric_4 (a b a' b' : L) : rel a b ≤ rel a' b' + D1_lt_d a a' + D1_lt_d b b' := by
  linarith [rel_triangle_ineq a a' b, rel_triangle_ineq a' b' b, rel_bounded_by_metric a a', rel_bounded_by_metric b' b,
    dist_comm_modular_lattice_metric_3 b' b]

section Extend
variable {P : L → L' → Prop} (short : ∀ {a a' b b'}, P a a' → P b b' → rel a' b' ≤ rel a b)
  (dense : ∀ a, a ∈ definable_x {b | ∃ b', P b b'})
include short

theorem metric_nonexpansive_on_relation {a b : L} {a' b' : L'} (ha : P a a') (hb : P b b') : D1_lt_d a' b' ≤ D1_lt_d a b := by
  linarith [dist_eq_rel_add a b, dist_eq_rel_add a' b', short ha hb, short hb ha]

include dense

theorem exists_nearby_minimizer (a : L) : ∃ c : L', ∀ x x', P x x' → D1_lt_d c x' ≤ D1_lt_d a x := by
  choose b hP hb using fun n : ℕ => dense a _ (Nat.one_div_pos_of_nat (α := ℝ) (n := n))
  choose b' hP using hP
  have corollary_Q : Tendsto (fun n => D1_lt_d a (b n)) atTop (𝓝 0) :=
    squeeze_zero (fun n => dist_nonneg_modular_lattice_metric _ _) (fun n => (hb n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨c, hc⟩ := existence_of_phi_good_function_structure b' fun ε hε => by
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (half_pos hε)
    refine ⟨k, fun m hm n hn => ?_⟩
    linarith [metric_nonexpansive_on_relation short (hP m) (hP n), edist_triangle_inequality (b m) a (b n), dist_comm_modular_lattice_metric_3 (b m) a, hb m,
      hb n, Nat.one_div_le_one_div (α := ℝ) hm, Nat.one_div_le_one_div (α := ℝ) hn]
  refine ⟨c, fun x x' hx =>
    ge_of_tendsto' (by simpa using (hc.add corollary_Q).add_const (D1_lt_d a x)) fun n => ?_⟩
  linarith [edist_triangle_inequality c (b' n) x', dist_comm_modular_lattice_metric_3 c (b' n), metric_nonexpansive_on_relation short (hP n) hx,
    edist_triangle_inequality (b n) a x, dist_comm_modular_lattice_metric_3 (b n) a]

theorem order_preserving_lift_existence (val_eq : ∀ {a a'}, P a a' → val a' = val a) :
    ∃ f : L →o L', (∀ a a', P a a' → f a = a') ∧ ∀ a, val (f a) = val a := by
  choose g hg using exists_nearby_minimizer short dense
  have Z_satisfies_relation : ∀ a {ε : ℝ}, 0 < ε → ∃ x x', P x x' ∧ D1_lt_d a x < ε ∧ D1_lt_d (g a) x' < ε := fun a ε hε => by
    obtain ⟨x, ⟨x', hx⟩, h⟩ := dense a ε hε
    exact ⟨x, x', hx, h, (hg a x x' hx).trans_lt h⟩
  have hrel : ∀ a b, rel (g a) (g b) ≤ rel a b := fun a b => le_of_forall_pos_le_add fun ε hε => by
    obtain ⟨x, x', hx, h1, h2⟩ := Z_satisfies_relation a (by positivity : 0 < ε / 4)
    obtain ⟨y, y', hy, h3, h4⟩ := Z_satisfies_relation b (by positivity : 0 < ε / 4)
    linarith [rel_triangle_inequality_modular_lattice_metric_4 (g a) (g b) x' y', short hx hy, rel_triangle_inequality_modular_lattice_metric_4 x y a b, dist_comm_modular_lattice_metric_3 x a,
      dist_comm_modular_lattice_metric_3 y b]
  have complex_sign_to_zmod2 : ∀ a, val (g a) = val a := fun a => sub_eq_zero.mp <| abs_nonpos_iff.mp <|
    le_of_forall_pos_le_add fun ε hε => by
      obtain ⟨x, x', hx, h1, h2⟩ := Z_satisfies_relation a (by positivity : 0 < ε / 2)
      have e := abs_val_diff_le_dist_modular_lattice_metric_3 (g a) x'
      rw [val_eq hx] at e
      linarith [abs_sub_le (val (g a)) (val x) (val a), abs_sub_comm (val x) (val a),
        abs_val_diff_le_dist_modular_lattice_metric_3 a x]
  exact ⟨⟨g, fun a b h => le_of_rel_nonpos_modular_lattice_metric_3 ((hrel a b).trans (rel_zero_of_le h).le)⟩, fun a a' ha =>
    edist_eq_zero_implies_eq (le_antisymm ((hg a a a' ha).trans (dist_self_eq_zero_modular_lattice_metric a).le) (dist_nonneg_modular_lattice_metric _ _)), complex_sign_to_zmod2⟩
end Extend

theorem continuous_extension_bound {s : Set L} (dense : ∀ a, a ∈ definable_x s) {f : L → ℝ} {c : ℝ}
    (hf : ∀ a, ∀ ε > 0, ∃ δ > 0, ∀ b, D1_lt_d a b < δ → f a ≤ f b + ε) (h : ∀ a ∈ s, f a ≤ c)
    (a : L) : f a ≤ c := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨δ, hδ, bilinear_form_add_left_pointwise_product_bilinear_shift⟩ := hf a ε hε
  obtain ⟨b, hb, hab⟩ := dense a δ hδ
  linarith [bilinear_form_add_left_pointwise_product_bilinear_shift b hab, h b hb]

end valued_lattice

namespace valued_complete_lattice
variable {L L' : Type*} [valued_complete_lattice L] [valued_complete_lattice L']

theorem monotone_map_eq_join_of_disjoint {f : L → L'} (hf : Monotone f) (boolean_component_weight : ∀ a, val (f a) = val a) {x a b : L}
    (ha : a ≤ x) (hb : b ≤ x) (sum : val x ≤ val a + val b) (ind : Disjoint (f a) (f b)) :
    f x = f a ⊔ f b := by
  refine (valued_lattice.antisymmetry_of_val (sup_le (hf ha) (hf hb)) ?_).symm
  have hm := valued_lattice.val_add_modular (f a) (f b)
  rw [disjoint_iff.mp ind, valued_complete_lattice.val_bot] at hm
  linarith [boolean_component_weight a, boolean_component_weight b, boolean_component_weight x]

end valued_complete_lattice

end entropy_decomposition_determinant
