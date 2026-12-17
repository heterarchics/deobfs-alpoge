module

public import Proofs.low_rank_approximation
import Proofs.fiber_weight_counting

@[expose] public section

namespace entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence
open Finset sorting_network_permutation_bounds Classical
open Fintype (card)
noncomputable section

def subexponential_growth_ultrafilter_limit_independence (D i : ℕ) (p : parameter_tuple_circuit_complexity_encoding) (u m : ℕ) {X A : Type} [Fintype A] (f : X → nnreal_weighted_index) (f' : X → A → nnreal_weighted_index)
    (n : X → A → Bool → ℕ) : Prop :=
  ∀ x, ∃ (Y U : Type) (_ : Fintype Y) (_ : Fintype U) (L : Y → nnreal_weighted_index) (I : Y → U → Prop) (g : Y → U → optional_bool → nnreal_weighted_index),
    card U ≤ u ∧ (∀ y, support_in_range 0 i (L y)) ∧ ∑ y, norm_from_origin D (L y) ≤ 2 ^ m ∧ (∀ y v, derivation_on_polynomial_ring D i p (I y v) (g y v)) ∧
    f x = ∑ y, L y * ∏ v, is_unit_of_is_unit_submodule (I y v) ∧
    ∀ k : Bool → ℕ, ∑ y, L y * ∑ st : U → optional_bool, is_unit_of_is_unit_submodule (∀ c, #{v | st v = some c} = k c) * ∏ v, g y v (st v) =
      ∑ a, is_unit_of_is_unit_submodule (n x a = k) * f' x a

namespace subexponential_growth_ultrafilter_limit_independence
variable {D i u u' m m' : ℕ} {p : parameter_tuple_circuit_complexity_encoding} {X X' A A' B J : Type} [Fintype A] [Fintype A'] [Fintype B] [Fintype J]
  {f : X → nnreal_weighted_index} {f' : X → A → nnreal_weighted_index} {n : X → A → Bool → ℕ}

private lemma normal_form (h : subexponential_growth_ultrafilter_limit_independence D i p u m f f' n) (x : X) : polynomial_decomposition D i p (Fin u) m (f x) (f' x) (n x) := by
  obtain ⟨Y, U, iY, iU, L, I, g, hU, hL, hn, hg, hf, hk⟩ := h x
  refine polynomial_decomposition.fin (U := U) ⟨Y, iY, L, I, g, hL, hn, hg, hf, fun G => ?_⟩ hU
  have h_fiber_reindex : fiber_sum_reindexing (fun t : Y × (U → optional_bool) => count_true_states t.2) (fun t => L t.1 * ∏ v, g t.1 v (t.2 v))
      (n x) (f' x) := by
    intro k
    rw [← hk, ← decomposition_sum_rearrange L g fun c => is_unit_of_is_unit_submodule (c = k)]
    simp only [funext_iff, count_true_states]
  rw [decomposition_sum_rearrange, h_fiber_reindex.masked_perturbed_ratio_flat_main_constructions G]
private lemma bounded_rank_factorization_from_pointwise {U : Type} [Fintype U] (hU : card U ≤ u) (h : ∀ x, polynomial_decomposition D i p U m (f x) (f' x) (n x)) :
    subexponential_growth_ultrafilter_limit_independence D i p u m f f' n := by
  intro x
  obtain ⟨Y, iY, L, I, g, hL, hn, hg, hf, hG⟩ := h x
  refine ⟨Y, U, iY, inferInstance, L, I, g, hU, hL, hn, hg, hf, fun k => ?_⟩
  rw [← hG fun c => is_unit_of_is_unit_submodule (c = k)]
  simp only [funext_iff, count_true_states]

lemma mono (h : subexponential_growth_ultrafilter_limit_independence D i p u m f f' n) (h1 : u ≤ u') (h2 : m ≤ m') : subexponential_growth_ultrafilter_limit_independence D i p u' m' f f' n := by
  intro x
  obtain ⟨Y, U, iY, iU, L, I, g, hU, hL, hn, epsilon_index⟩ := h x
  exact ⟨Y, U, iY, iU, L, I, g, hU.trans h1, hL, hn.trans (pow_le_pow_right₀ one_le_two h2), epsilon_index⟩
lemma congr (h : subexponential_growth_ultrafilter_limit_independence D i p u m f f' n) {g : X → nnreal_weighted_index} {g' : X → A' → nnreal_weighted_index} {n'} (e : ∀ x, g x = f x)
    (e' : ∀ x k, ∑ a, is_unit_of_is_unit_submodule (n' x a = k) * g' x a = ∑ a, is_unit_of_is_unit_submodule (n x a = k) * f' x a) : subexponential_growth_ultrafilter_limit_independence D i p u m g g' n' := by
  intro x
  obtain ⟨Y, U, iY, iU, L, I, t, hU, hL, hn, ht, hf, hk⟩ := h x
  exact ⟨Y, U, iY, iU, L, I, t, hU, hL, hn, ht, (e x).trans hf, fun k => (hk k).trans (e' x k).symm⟩
lemma multiset_nil {I : X → Prop} {g : X → optional_bool → nnreal_weighted_index} (h : ∀ x, derivation_on_polynomial_ring D i p (I x) (g x)) :
    subexponential_growth_ultrafilter_limit_independence D i p 1 0 (fun x => is_unit_of_is_unit_submodule (I x)) g fun _ s c => if s = some c then 1 else 0 := by
  refine bounded_rank_factorization_from_pointwise (U := Unit) (by simp) fun x => ⟨Unit, inferInstance, fun _ => 1, fun _ _ => I x, fun _ _ => g x,
    fun _ => is_sign_type_value.multiset_nil.poly_range_in_domain, by simp, fun _ _ => h x, by simp, fun G => ?_⟩
  rw [Fintype.sum_unique, one_mul]
  refine Fintype.sum_equiv (Equiv.funUnique Unit optional_bool) _ _ fun st => ?_
  have count : count_true_states st = fun c => if st default = some c then 1 else 0 :=
    funext fun c => by rw [count_true_states, card_filter, Fintype.sum_unique]
  rw [Fintype.prod_unique, count]
  rfl
lemma const (he : ∀ x, support_in_range 0 i (f x)) (hn : ∀ x, norm_from_origin D (f x) ≤ 2 ^ m) :
    subexponential_growth_ultrafilter_limit_independence D i p 0 m f (fun x (_ : Unit) => f x) fun _ _ _ => 0 := by
  refine bounded_rank_factorization_from_pointwise (U := Empty) (by simp) fun x => ⟨Unit, inferInstance, fun _ => f x, nofun, nofun,
    fun _ => he x, by simpa using hn x, nofun, by simp, fun G => ?_⟩
  have none (st : Empty → optional_bool) : count_true_states st = fun _ => 0 := funext fun c => by simp [count_true_states]
  simp [none, mul_comm]
lemma finprod_2 {f : J → X → nnreal_weighted_index} {f' : J → X → A → nnreal_weighted_index} {n : J → X → A → Bool → ℕ}
    (h : ∀ j, subexponential_growth_ultrafilter_limit_independence D i p u m (f j) (f' j) (n j)) :
    subexponential_growth_ultrafilter_limit_independence D i p (card J * u) (card J * m) (fun x => ∏ j, f j x) (fun x (a : J → A) => ∏ j, f' j x (a j))
      fun x a c => ∑ j, n j x (a j) c := by
  refine bounded_rank_factorization_from_pointwise (U := J × Fin u) (by simp) fun x => ?_
  convert polynomial_decomposition.finprod_2 fun j => (h j).normal_form x using 2
  funext c
  rw [Finset.sum_apply]
lemma derivative_region (h : subexponential_growth_ultrafilter_limit_independence D i p u m f f' n) (M : X' → B → nnreal_weighted_index) (r : X' → B → X) (he : ∀ x b, support_in_range 0 i (M x b))
    (hn : ∀ x, ∑ b, norm_from_origin D (M x b) ≤ 2 ^ m') : subexponential_growth_ultrafilter_limit_independence D i p u (m' + m) (fun x => ∑ b, M x b * f (r x b))
      (fun x (a : B × A) => M x a.1 * f' (r x a.1) a.2) fun x a => n (r x a.1) a.2 :=
  bounded_rank_factorization_from_pointwise (U := Fin u) (by simp) fun x => polynomial_decomposition.derivative_region (fun b => h.normal_form (r x b)) (M x) (he x) (hn x)
theorem rw {dual_pair_separation : Frame} {Z T : Type} [Fintype Z] [Fintype T] {h h' c σ : ℕ} {f : Z × T × T → nnreal_weighted_index}
    {f' : Z × T × T → A → nnreal_weighted_index} {n} (H : subexponential_growth_ultrafilter_limit_independence dual_pair_separation.D i p u m f f' n) (hF : dual_pair_separation.Flat i (i + 1) h')
    (hc : c + m + u * (p.m + 2) + dual_pair_separation.s ≤ h') (hp : p.tendsto_cubic_bound h' u σ) :
    rank_approximation_property dual_pair_separation h i 1 c (fun z a b => f (z, a, b))
      fun z a b => ∑ y, is_unit_of_is_unit_submodule (∀ c, n (z, a, b) y c ≤ σ) * f' (z, a, b) y := by
  choose Y iY L I g hL hn hg hf hG using H.normal_form
  have fibre {K : Type} [AddCommMonoid K] (x : Z × T × T) (Φ : (Σ x, Y x) → K) (h0 : ∀ y, y.1 ≠ x → Φ y = 0) :
      ∑ y, Φ y = ∑ y, Φ ⟨x, y⟩ := by
    rw [Fintype.sum_sigma]
    exact Fintype.sum_eq_single x fun x' e => sum_eq_zero fun y _ => h0 ⟨x', y⟩ e
  refine (rank_approximation_property.transition_sum_vanishes (Y := Σ x, Y x) (U := Fin u) (m := m) hF (fun z a b y => is_unit_of_is_unit_submodule (y.1 = (z, a, b)) * L y.1 y.2)
    (fun _ _ _ y => I y.1 y.2) (fun _ _ _ y => g y.1 y.2) (fun z a b y => (is_sign_type_value.is_unit_of_is_unit_submodule _).poly_range_in_domain.mul (hL _ _))
    (fun z a b => ?_) (fun z a b y v => hg _ _ _) (by simp) hc hp).congr (fun z a b => ?_) fun z a b => ?_
  · rw [fibre (z, a, b) _ fun y e => by rw [indicator_of_false e, zero_mul, norm_zero_normed_cone_structure_2]]
    simpa using hn (z, a, b)
  · rw [fibre (z, a, b) _ fun y e => by rw [indicator_of_false e, zero_mul, zero_mul]]
    simpa using hf (z, a, b)
  · rw [fibre (z, a, b) _ fun y e => by rw [indicator_of_false e, zero_mul, zero_mul],
      ← hG (z, a, b) fun k => is_unit_of_is_unit_submodule (∀ c, k c ≤ σ)]
    simp only [prop_to_field_indicator_true, one_mul, bounded_fiber_count_circuit_complexity_encoding, count_true_states]
end subexponential_growth_ultrafilter_limit_independence

end
end entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence
