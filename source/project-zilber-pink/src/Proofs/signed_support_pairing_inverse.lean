module

public import Proofs.finset_sum_cone_lemmas

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space katet_metric_space
variable {X : Type} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X] {P : Set X} {x y z u u' : X}
  {φ ψ : X → ℝ}

omit [katet_metric_space X] in
theorem pairing_separates_points_probabilistic_independence_bounds (hx : x ∈ P) (hy : y ∈ P) (h : ∀ z ∈ P, fin_sum_inclusion z x = fin_sum_inclusion z y) : x = y := by
  refine dist_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp ?_)
  linarith [h x hx, h y hy, dist_sq_expansion_normed_cone_structure x y, norm_sq_eq_sq_norm x, norm_sq_eq_sq_norm y, hermitian_trace_form_symmetric x y]

private theorem list_fold_relation {σ A : Type} [AddCommMonoid A] {r : X → A → Prop} (zero : r 0 0)
    (add : ∀ x a y b, r x a → r y b → r (x ⊞₂ y) (a + b)) {u : σ → X} {c : σ → A} :
    ∀ l : List σ, (∀ i ∈ l, r (u i) (c i)) → r ((l.map u).foldr (· ⊞₂ ·) 0) (l.map c).sum
  | [], _ => zero
  | a :: l, h => add _ _ _ _ (h a (by simp)) (list_fold_relation zero add l fun i hi => h i (by simp [hi]))

theorem finset_sum_relation {σ A : Type} [AddCommMonoid A] {r : X → A → Prop} (zero : r 0 0)
    (add : ∀ x a y b, r x a → r y b → r (x ⊞₂ y) (a + b)) {s : Finset σ} {u : σ → X} {c : σ → A}
    (h : ∀ i ∈ s, r (u i) (c i)) : r (span_of_finset_pairwise s u) (∑ i ∈ s, c i) := by
  simpa only [span_of_finset_pairwise, Finset.sum_map_toList] using
    list_fold_relation zero add s.toList fun i hi => h i (Finset.mem_toList.mp hi)

theorem isometry_commutes_with_partial_sum {Y : Type} [MetricSpace Y] [normed_smul_metric_space Y] [katet_metric_space Y] {K : Set X} (hK : closed_convex_nonempty K)
    {f : X → Y}
    (hf : ∀ x ∈ K, ∀ y ∈ K, dist (f x) (f y) = dist x y) {u : ℕ → X} (hu : ∀ i, u i ∈ K) (N : ℕ) :
    f (conjugate_tau u N) = conjugate_tau (fun i => f (u i)) N := by
  have : katet_metric_space K := hK.L_is_katet_metric_space
  have : Nonempty K := ⟨⟨u 0, hu 0⟩⟩
  have : Nonempty Y := ⟨f (u 0)⟩
  have h0 : ∀ i ∈ Finset.range (N + 1), 0 ≤ 1 / (N + 1 : ℝ) := fun _ _ => by positivity
  have h1 : ∑ i ∈ Finset.range (N + 1), 1 / (N + 1 : ℝ) = 1 := by simp; field_simp
  have boolean_component_weight := barycenter_isometry_commutes _ _ (fun i => (⟨u i, hu i⟩ : K)) h0 h1 isometry_subtype_coe
  have hi : Isometry fun p : K => f p := Isometry.of_dist_eq fun p q => hf p p.2 q q.2
  exact (congrArg f boolean_component_weight.symm).trans (barycenter_isometry_commutes _ _ _ h0 h1 hi)

structure fiber_data_structure (P : Set X) (x : X) (φ : X → ℝ) : Prop where
  mem : x ∈ P
  invariant_2 : ∀ z ∈ P, fin_sum_inclusion z x = φ z
  weight_inverse_exists : ∃ x' ∈ P, ∀ z ∈ P, fin_sum_inclusion z x' = -φ z

namespace fiber_data_structure
theorem exists_complement_with_bounds (h : fiber_data_structure P x φ) : ∃ x', x ⊞₂ x' = 0 ∧ ∀ z ∈ P, normed_smul_metric_space.valid_params_probabilistic_independence_bounds x x' z := by
  obtain ⟨x', hx', e'⟩ := h.weight_inverse_exists
  have h1 := h.invariant_2 x h.mem
  have h2 := e' x h.mem
  refine ⟨x', antipodal_converse ((pow_left_inj₀ (norm_nonneg_normed_cone_structure_3 _) (norm_nonneg_normed_cone_structure_3 _) two_ne_zero).mp ?_)
    (by linarith [norm_sq_eq_sq_norm x]), fun z hz => ?_⟩
  · linarith [norm_sq_eq_sq_norm x, norm_sq_eq_sq_norm x', h.invariant_2 x' hx', e' x' hx', hermitian_trace_form_symmetric x x']
  simp [normed_smul_metric_space.valid_params_probabilistic_independence_bounds, h.invariant_2 z hz, e' z hz]

omit [katet_metric_space X] in
theorem signed_support_of_orthogonal {n n' : X} (hn : n ∈ P) (hn' : n' ∈ P) (h : ∀ z ∈ P, normed_smul_metric_space.valid_params_probabilistic_independence_bounds n n' z) :
    fiber_data_structure P n fun z => fin_sum_inclusion z n :=
  ⟨hn, fun _ _ => rfl, n', hn', fun z hz => eq_neg_of_add_eq_zero_right (h z hz)⟩

omit [katet_metric_space X] in
theorem signed_support_negated_of_orthogonal {n n' : X} (hn : n ∈ P) (hn' : n' ∈ P) (h : ∀ z ∈ P, normed_smul_metric_space.valid_params_probabilistic_independence_bounds n n' z) :
    fiber_data_structure P n' fun z => -fin_sum_inclusion z n :=
  ⟨hn', fun z hz => eq_neg_of_add_eq_zero_right (h z hz), n, hn, fun _ _ => (neg_neg _).symm⟩

omit [katet_metric_space X] in
theorem congr (h : fiber_data_structure P x φ) (e : ∀ z ∈ P, φ z = ψ z) : fiber_data_structure P x ψ :=
  let ⟨x', hx', e'⟩ := h.weight_inverse_exists
  ⟨h.mem, fun z hz => (h.invariant_2 z hz).trans (e z hz), x', hx', fun z hz => by
    rw [e' z hz, e z hz]⟩

omit [katet_metric_space X] in
theorem lift_ae_eq_implies_eq (h : fiber_data_structure P x φ) (h' : fiber_data_structure P y ψ) (e : ∀ z ∈ P, φ z = ψ z) : x = y :=
  pairing_separates_points_probabilistic_independence_bounds h.mem h'.mem fun z hz => by rw [h.invariant_2 z hz, h'.invariant_2 z hz, e z hz]

theorem additive_pairing (h : fiber_data_structure P x φ) (hu : u ∈ P) (hz : z ∈ P) :
    fin_sum_inclusion z (u ⊞₂ x) = fin_sum_inclusion z u + fin_sum_inclusion z x :=
  let ⟨_, ho, hp⟩ := h.exists_complement_with_bounds
  (hp u hu).additive_pairing ho (hp z hz)

theorem shift_associativity (h : fiber_data_structure P x φ) (hu : u ∈ P) (hu' : u' ∈ P) : u ⊞₂ u' ⊞₂ x = u ⊞₂ (u' ⊞₂ x) :=
  let ⟨_, ho, hp⟩ := h.exists_complement_with_bounds
  (hp u hu).shift_associativity ho (hp u' hu')

theorem commutes_with_partial_sum (h : fiber_data_structure P x φ) {v : ℕ → X} (boolean_component_weight : ∀ i, v i ∈ P) (N : ℕ) :
    conjugate_tau v N ⊞₂ x = conjugate_tau (fun i => v i ⊞₂ x) N :=
  let ⟨_, ho, hp⟩ := h.exists_complement_with_bounds
  isometry_commutes_with_partial_sum (relation_set_is_compact ho) (f := (· ⊞₂ x)) (fun _ ha _ hb => valid_params_probabilistic_independence_bounds.shift_preserves_distance_orthogonal_shift_algebra ho ha hb)
    (fun i => hp _ (boolean_component_weight i)) N

variable (hP : convex_cone_with_addition P)
include hP
theorem integrable_zero_2 : fiber_data_structure P 0 fun _ => 0 :=
  ⟨hP.zero, fun z _ => inner_zero_right_normed_cone_structure_3 z, 0, hP.zero, fun z _ => by simp⟩

theorem smul (h : fiber_data_structure P x φ) (c : ℝ≥0) : fiber_data_structure P (c • x) fun z => c * φ z :=
  let ⟨x', hx', e'⟩ := h.weight_inverse_exists
  ⟨hP.smul c x h.mem, fun z hz => by rw [inner_smul_right_normed_cone_structure, h.invariant_2 z hz], c • x',
    hP.smul c x' hx', fun z hz => by rw [inner_smul_right_normed_cone_structure, e' z hz, mul_neg]⟩

theorem box (h : fiber_data_structure P x φ) (h' : fiber_data_structure P y ψ) : fiber_data_structure P (x ⊞₂ y) fun z => φ z + ψ z := by
  obtain ⟨x', hx', e⟩ := h.weight_inverse_exists
  obtain ⟨y', hy', e'⟩ := h'.weight_inverse_exists
  have g' : fiber_data_structure P y' fun z => -ψ z :=
    ⟨hy', e', y, h'.mem, fun z hz => by rw [h'.invariant_2 z hz, neg_neg]⟩
  refine ⟨hP.box x h.mem y h'.mem, fun z hz => ?_, x' ⊞₂ y', hP.box x' hx' y' hy', fun z hz => ?_⟩
  · rw [h'.additive_pairing h.mem hz, h.invariant_2 z hz, h'.invariant_2 z hz]
  · rw [g'.additive_pairing hx' hz, e z hz, e' z hz, neg_add]

theorem span_of_finset_pairwise {σ : Type} {s : Finset σ} {v : σ → X} {χ : σ → X → ℝ}
    (h : ∀ i ∈ s, fiber_data_structure P (v i) (χ i)) : fiber_data_structure P (span_of_finset_pairwise s v) fun z => ∑ i ∈ s, χ i z :=
  (finset_sum_relation (r := fun x (φ : X → ℝ) => fiber_data_structure P x φ) (fiber_data_structure.integrable_zero_2 hP)
    (fun _ _ _ _ a b => fiber_data_structure.box hP a b) h).congr fun z _ => Finset.sum_apply z s χ

theorem tag_of {n n' : X} (hn : n ∈ P) (hn' : n' ∈ P) (h : ∀ z ∈ P, normed_smul_metric_space.valid_params_probabilistic_independence_bounds n n' z) (α : ℝ) :
    fiber_data_structure P (tag_of n n' α) fun z => α * fin_sum_inclusion z n := by
  refine (fiber_data_structure.box hP (fiber_data_structure.smul hP (signed_support_of_orthogonal hn hn' h) α.toNNReal)
    (fiber_data_structure.smul hP (signed_support_negated_of_orthogonal hn hn' h) (-α).toNNReal)).congr fun z _ => ?_
  simp only [Real.coe_toNNReal']
  linear_combination fin_sum_inclusion z n * max_zero_sub_max_neg_zero_eq_self α

theorem shift_rearrangement (h : fiber_data_structure P x φ) (h' : fiber_data_structure P y ψ) (hu : u ∈ P) (hu' : u' ∈ P) :
    (u ⊞₂ x) ⊞₂ (u' ⊞₂ y) = (u ⊞₂ u') ⊞₂ (x ⊞₂ y) := by
  rw [← h'.shift_associativity (hP.box u hu x h.mem) hu', op_commutativity (u ⊞₂ x) u', ← h.shift_associativity hu' hu, op_commutativity u' u,
    h'.shift_associativity (hP.box u hu u' hu') h.mem]
end fiber_data_structure

end entropy_decomposition_determinant.probabilistic_independence_bounds
