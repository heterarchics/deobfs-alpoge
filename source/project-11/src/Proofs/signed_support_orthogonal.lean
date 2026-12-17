module

public import Proofs.finsum_cone_properties

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space katet_metric_space
variable {X : Type} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X] {P : Set X} {x y z u u' : X} {φ ψ : X → ℝ}

omit [katet_metric_space X] in
theorem separating_points_unique (hx : x ∈ P) (hy : y ∈ P) (h : ∀ z ∈ P, inner_product_form z x = inner_product_form z y) : x = y := by
  refine dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 ?_)
  rw [dist_sq_formula_geodesic_square_embedding, ← inner_self_eq_norm_sq_normed_cone_structure_2, ← inner_self_eq_norm_sq_normed_cone_structure_2, h x hx, ← h y hy, dist_symm_normed_cone_structure y x]
  ring

theorem finset_sum_relation_preserved {σ A : Type} [AddCommMonoid A] {r : X → A → Prop} (zero : r 0 0)
    (add : ∀ x a y b, r x a → r y b → r (x ⊞₂ y) (a + b)) {s : Finset σ} {u : σ → X} {c : σ → A}
    (h : ∀ i ∈ s, r (u i) (c i)) : r (box_finset_sum s u) (∑ i ∈ s, c i) := by
  have list : ∀ l : List σ, (∀ i ∈ l, r (u i) (c i)) → r ((l.map u).foldr (· ⊞₂ ·) 0) (l.map c).sum := by
    intro l
    induction l with
    | nil => exact fun _ => zero
    | cons a l ih =>
      exact fun hl => add _ _ _ _ (hl a List.mem_cons_self) (ih fun i hi => hl i (List.mem_cons_of_mem a hi))
  rw [← Finset.sum_map_toList]
  exact list _ fun i hi => h i (Finset.mem_toList.1 hi)

theorem isometry_commutes_with_iterated_op {Y : Type} [MetricSpace Y] [normed_smul_metric_space Y] [katet_metric_space Y] {K : Set X} (hK : closed_convex_nonempty K) {f : X → Y}
    (hf : ∀ x ∈ K, ∀ y ∈ K, dist (f x) (f y) = dist x y) {u : ℕ → X} (hu : ∀ i, u i ∈ K) (N : ℕ) :
    f (map_stab u N) = map_stab (fun i => f (u i)) N := by
  have := hK.quasi_convex_implies_geodesic
  have : Nonempty K := hK.ne.to_subtype
  have h0 : ∀ i ∈ Finset.range (N + 1), (0 : ℝ) ≤ 1 / (N + 1 : ℝ) := fun _ _ => by positivity
  have h1 : ∑ _i ∈ Finset.range (N + 1), 1 / (N + 1 : ℝ) = 1 := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast
    field_simp
  have iso : Isometry fun x : K => f x := Isometry.of_dist_eq fun x y => hf x x.2 y y.2
  have e₁ := isometry_commutes_barycenter _ _ (fun i => (⟨u i, hu i⟩ : K)) h0 h1 isometry_subtype_coe
  have e₂ := isometry_commutes_barycenter _ _ (fun i => (⟨u i, hu i⟩ : K)) h0 h1 iso
  rw [map_stab, map_stab, ← e₂, e₁]

structure fiber_data_structure (P : Set X) (x : X) (φ : X → ℝ) : Prop where
  mem : x ∈ P
  up_n_eq_low_iff : ∀ z ∈ P, inner_product_form z x = φ z
  H_dominates_image : ∃ x' ∈ P, ∀ z ∈ P, inner_product_form z x' = -φ z

namespace fiber_data_structure
theorem exists_good_approximant (h : fiber_data_structure P x φ) : ∃ x', x ⊞₂ x' = 0 ∧ ∀ z ∈ P, normed_smul_metric_space.sieve_parameter_conditions x x' z := by
  obtain ⟨x', hx', e⟩ := h.H_dominates_image
  have cross : inner_product_form x x' = -norm_from_origin x ^ 2 := by rw [e x h.mem, ← h.up_n_eq_low_iff x h.mem, inner_self_eq_norm_sq_normed_cone_structure_2]
  have sq : norm_from_origin x' ^ 2 = norm_from_origin x ^ 2 := by
    rw [← inner_self_eq_norm_sq_normed_cone_structure_2, e x' hx', ← h.up_n_eq_low_iff x' hx', dist_symm_normed_cone_structure, cross, neg_neg]
  exact ⟨x', dist_zero_sufficient ((sq_eq_sq₀ (norm_nonneg_normed_cone_structure_2 _) (norm_nonneg_normed_cone_structure_2 _)).1 sq) cross.le,
    fun z hz => by rw [normed_smul_metric_space.sieve_parameter_conditions, h.up_n_eq_low_iff z hz, e z hz, add_neg_cancel]⟩

omit [katet_metric_space X] in
theorem signed_support_of_orthogonal {n n' : X} (hn : n ∈ P) (hn' : n' ∈ P) (h : ∀ z ∈ P, normed_smul_metric_space.sieve_parameter_conditions n n' z) :
    fiber_data_structure P n fun z => inner_product_form z n :=
  ⟨hn, fun _ _ => rfl, n', hn', fun z hz => eq_neg_of_add_eq_zero_right (h z hz)⟩

omit [katet_metric_space X] in
theorem signed_support_negated_of_orthogonal {n n' : X} (hn : n ∈ P) (hn' : n' ∈ P) (h : ∀ z ∈ P, normed_smul_metric_space.sieve_parameter_conditions n n' z) :
    fiber_data_structure P n' fun z => -inner_product_form z n :=
  ⟨hn', fun z hz => eq_neg_of_add_eq_zero_right (h z hz), n, hn, fun _ _ => (neg_neg _).symm⟩

omit [katet_metric_space X] in
theorem congr (h : fiber_data_structure P x φ) (e : ∀ z ∈ P, φ z = ψ z) : fiber_data_structure P x ψ :=
  ⟨h.mem, fun z hz => (h.up_n_eq_low_iff z hz).trans (e z hz),
    h.H_dominates_image.imp fun _ hx' => ⟨hx'.1, fun z hz => by rw [hx'.2 z hz, e z hz]⟩⟩

omit [katet_metric_space X] in
theorem unique_2 (h : fiber_data_structure P x φ) (h' : fiber_data_structure P y ψ) (e : ∀ z ∈ P, φ z = ψ z) : x = y :=
  separating_points_unique h.mem h'.mem fun z hz => by rw [h.up_n_eq_low_iff z hz, h'.up_n_eq_low_iff z hz, e z hz]

theorem inner_add_le_right (h : fiber_data_structure P x φ) (hu : u ∈ P) (hz : z ∈ P) : inner_product_form z (u ⊞₂ x) = inner_product_form z u + inner_product_form z x :=
  let ⟨_, o, k⟩ := h.exists_good_approximant
  normed_smul_metric_space.sieve_parameter_conditions.inner_add_le_right o (k u hu) (k z hz)

theorem shift_assoc (h : fiber_data_structure P x φ) (hu : u ∈ P) (hu' : u' ∈ P) : u ⊞₂ u' ⊞₂ x = u ⊞₂ (u' ⊞₂ x) :=
  let ⟨_, o, k⟩ := h.exists_good_approximant
  normed_smul_metric_space.sieve_parameter_conditions.shift_assoc o (k u hu) (k u' hu')

theorem signed_support_commutes_iterated (h : fiber_data_structure P x φ) {v : ℕ → X} (boolean_component_weight : ∀ i, v i ∈ P) (N : ℕ) :
    map_stab v N ⊞₂ x = map_stab (fun i => v i ⊞₂ x) N :=
  let ⟨_, o, k⟩ := h.exists_good_approximant
  isometry_commutes_with_iterated_op (f := (· ⊞₂ x)) (congruence_set_compact o) (fun _ ha _ hb => normed_smul_metric_space.sieve_parameter_conditions.shift_isometry o ha hb) (fun i => k _ (boolean_component_weight i)) N

variable (hP : cone_structure_probabilistic_independence_bounds P)
include hP
theorem zero_2 : fiber_data_structure P 0 fun _ => 0 :=
  ⟨hP.zero, fun z _ => inner_zero_left_normed_cone_structure_2 z, 0, hP.zero, fun z _ => by rw [inner_zero_left_normed_cone_structure_2, neg_zero]⟩

theorem smul (h : fiber_data_structure P x φ) (c : ℝ≥0) : fiber_data_structure P (c • x) fun z => c * φ z := by
  obtain ⟨x', hx', e⟩ := h.H_dominates_image
  exact ⟨hP.smul c x h.mem, fun z hz => by rw [bregman_smul_right, h.up_n_eq_low_iff z hz], c • x', hP.smul c x' hx',
    fun z hz => by rw [bregman_smul_right, e z hz, mul_neg]⟩

theorem box (h : fiber_data_structure P x φ) (h' : fiber_data_structure P y ψ) : fiber_data_structure P (x ⊞₂ y) fun z => φ z + ψ z := by
  obtain ⟨x', hx', e⟩ := h.H_dominates_image
  obtain ⟨y', hy', e'⟩ := h'.H_dominates_image
  have relation_degree_bound_general : fiber_data_structure P y' fun z => -ψ z :=
    ⟨hy', e', y, h'.mem, fun z hz => by rw [h'.up_n_eq_low_iff z hz, neg_neg]⟩
  exact ⟨hP.box x h.mem y h'.mem, fun z hz => by rw [h'.inner_add_le_right h.mem hz, h.up_n_eq_low_iff z hz, h'.up_n_eq_low_iff z hz],
    x' ⊞₂ y', hP.box x' hx' y' hy', fun z hz => by rw [relation_degree_bound_general.inner_add_le_right hx' hz, e z hz, e' z hz, neg_add]⟩

theorem box_finset_sum {σ : Type} {s : Finset σ} {v : σ → X} {χ : σ → X → ℝ} (h : ∀ i ∈ s, fiber_data_structure P (v i) (χ i)) :
    fiber_data_structure P (box_finset_sum s v) fun z => ∑ i ∈ s, χ i z :=
  (finset_sum_relation_preserved (r := fiber_data_structure P) (zero_2 hP) (fun _ _ _ _ => box hP) h).congr fun z _ => Finset.sum_apply z s χ

theorem tag_of {n n' : X} (hn : n ∈ P) (hn' : n' ∈ P) (h : ∀ z ∈ P, normed_smul_metric_space.sieve_parameter_conditions n n' z) (α : ℝ) :
    fiber_data_structure P (tag_of n n' α) fun z => α * inner_product_form z n := by
  refine (((signed_support_of_orthogonal hn hn' h).smul hP _).box hP ((signed_support_negated_of_orthogonal hn hn' h).smul hP _)).congr fun z _ => ?_
  rw [Real.coe_toNNReal', Real.coe_toNNReal', mul_neg, ← sub_eq_add_neg, ← sub_mul, max_zero_sub_max_neg_zero_eq_self]

theorem shift_rearrange (h : fiber_data_structure P x φ) (h' : fiber_data_structure P y ψ) (hu : u ∈ P) (hu' : u' ∈ P) :
    (u ⊞₂ x) ⊞₂ (u' ⊞₂ y) = (u ⊞₂ u') ⊞₂ (x ⊞₂ y) := by
  rw [← h'.shift_assoc (hP.box u hu x h.mem) hu', add2_comm (u ⊞₂ x) u', ← h.shift_assoc hu' hu, add2_comm u' u,
    h'.shift_assoc (hP.box u hu u' hu') h.mem]
end fiber_data_structure

end entropy_decomposition_determinant.probabilistic_independence_bounds
