module

public import Proofs.finset_sum_cone_lemmas

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.normed_smul_metric_space
variable {X : Type} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X] {S : Set (X × X)} {n n' x x' y z : X}

theorem additive_on_inverse_pair (h : n ⊞₂ n' = 0) (h₁ : 0 ≤ fin_sum_inclusion z n) (h₂ : 0 ≤ fin_sum_inclusion z n') : valid_params_probabilistic_independence_bounds n n' z :=
  le_antisymm (antipodal_inner_product_nonpos h z) (add_nonneg h₁ h₂)
theorem nonneg_addition_preserves_nonneg (h₁ : 0 ≤ fin_sum_inclusion z x) (h₂ : 0 ≤ fin_sum_inclusion z y) : 0 ≤ fin_sum_inclusion z (x ⊞₂ y) :=
  (add_nonneg h₁ h₂).trans (additive_pairing z x y)
def bounded_pairwise_condition (S : Set (X × X)) (z : X) : Prop := ∀ q ∈ S, valid_params_probabilistic_independence_bounds q.1 q.2 z
def special_inverse_set (S : Set (X × X)) : Set X :=
  {x | ∃ x', x ⊞₂ x' = 0 ∧ bounded_pairwise_condition S x ∧ bounded_pairwise_condition S x' ∧ ∀ z, bounded_pairwise_condition S z → valid_params_probabilistic_independence_bounds x x' z}
structure pair_sum_zero_structure (S : Set (X × X)) : Prop where
  weight_inverse_exists : ∀ q ∈ S, q.1 ⊞₂ q.2 = 0
  transitive_via : ∀ q ∈ S, bounded_pairwise_condition S q.1 ∧ bounded_pairwise_condition S q.2

theorem special_inverse_set.phi_from_scaled (hx : x ∈ special_inverse_set S) : bounded_pairwise_condition S x :=
  hx.choose_spec.2.1
theorem special_inverse_set.additive_pairing (hx : x ∈ special_inverse_set S) (hy : bounded_pairwise_condition S y) (hz : bounded_pairwise_condition S z) :
    fin_sum_inclusion z (x ⊞₂ y) = fin_sum_inclusion z x + fin_sum_inclusion z y := by
  obtain ⟨x', h, -, -, hp⟩ := hx
  rw [op_commutativity, valid_params_probabilistic_independence_bounds.additive_pairing h (hp y hy) (hp z hz), add_comm]
theorem special_inverse_set.shift_associativity (hx : x ∈ special_inverse_set S) (hy : bounded_pairwise_condition S y) (hz : bounded_pairwise_condition S z) :
    x ⊞₂ y ⊞₂ z = x ⊞₂ (y ⊞₂ z) := by
  obtain ⟨x', h, -, -, hp⟩ := hx
  simpa only [op_commutativity] using (valid_params_probabilistic_independence_bounds.shift_associativity h (hp z hz) (hp y hy)).symm
namespace pair_sum_zero_structure
variable (h : pair_sum_zero_structure S)
include h
theorem lift_zero_mem (hn : (n, n') ∈ S) : n ∈ special_inverse_set S :=
  ⟨n', h.weight_inverse_exists _ hn, (h.transitive_via _ hn).1, (h.transitive_via _ hn).2, fun _ hz => hz _ hn⟩
theorem closed_under_addition_cone_projection_closure (hx : bounded_pairwise_condition S x) (hy : bounded_pairwise_condition S y) : bounded_pairwise_condition S (x ⊞₂ y) :=
  fun q hq => valid_params_probabilistic_independence_bounds.box (h.weight_inverse_exists q hq) (hx q hq) (hy q hq)
theorem is_cone_projection_closure : convex_hull_like_set (special_inverse_set S) :=
  ⟨⟨0, op_zero_right 0, fun _ _ => relation_at_zero _ _, fun _ _ => relation_at_zero _ _, fun _ _ => by simp [valid_params_probabilistic_independence_bounds]⟩,
    fun a x ⟨x', e, hk, hk', hp⟩ => ⟨a • x', antipodal_smul e a, fun q hq => (hk q hq).smul a,
      fun q hq => (hk' q hq).smul a, fun z hz => (hp z hz).relation_smul_left a⟩,
    fun x ⟨x', e, hk, hk', hp⟩ y ⟨y', f, hl, hl', hq⟩ =>
      let ⟨o, p⟩ := relation_pair_compatibility f e (hq x hk) (hq x' hk')
      ⟨x' ⊞₂ y', o, h.closed_under_addition_cone_projection_closure hk hl, h.closed_under_addition_cone_projection_closure hk' hl', fun z hz => p z (hq z hz) (hp z hz)⟩,
    fun x hx y hy z hz => special_inverse_set.additive_pairing hx (special_inverse_set.phi_from_scaled hy) (special_inverse_set.phi_from_scaled hz)⟩
theorem zero_set_is (hz : bounded_pairwise_condition S z) : probabilistic_independence_bounds.convex_cone_with_addition {x | x ∈ special_inverse_set S ∧ fin_sum_inclusion z x = 0} :=
  ⟨⟨h.is_cone_projection_closure.zero, inner_zero_right_normed_cone_structure_3 z⟩,
    fun a x ⟨hx, e⟩ => ⟨h.is_cone_projection_closure.smul a x hx, by simp [inner_smul_right_normed_cone_structure, e]⟩,
    fun x ⟨hx, e⟩ y ⟨hy, f⟩ => ⟨h.is_cone_projection_closure.box x hx y hy, by
      simp [special_inverse_set.additive_pairing hx (special_inverse_set.phi_from_scaled hy) hz, e, f]⟩⟩
end pair_sum_zero_structure

end entropy_decomposition_determinant.normed_smul_metric_space
