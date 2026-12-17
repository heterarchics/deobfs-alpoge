module
public import Proofs.low_rank_approximation
import Proofs.fiber_reindexing_state_sum

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding
open Finset sorting_network_permutation_bounds Classical
open Fintype (card)
noncomputable section

def subexponential_growth_ultrafilter_limit_independence (D i : ℕ) (p : parameter_tuple_circuit_complexity_encoding) (u m : ℕ) {X A : Type} [Fintype A] (f : X → valuation_and_derivative_properties) (f' : X → A → valuation_and_derivative_properties)
    (n : X → A → Bool → ℕ) : Prop :=
  ∀ x, ∃ (Y U : Type) (_ : Fintype Y) (_ : Fintype U) (L : Y → valuation_and_derivative_properties) (I : Y → U → Prop) (g : Y → U → optional_bool → valuation_and_derivative_properties),
    card U ≤ u ∧ (∀ y, support_in_range 0 i (L y)) ∧ ∑ y, norm_from_origin D (L y) ≤ 2 ^ m ∧ (∀ y v, smoothness_data_structure D i p (I y v) (g y v)) ∧
    f x = ∑ y, L y * ∏ v, of_submodule (I y v) ∧
    ∀ k : Bool → ℕ, ∑ y, L y * ∑ st : U → optional_bool, of_submodule (∀ c, #{v | st v = some c} = k c) * ∏ v, g y v (st v) =
      ∑ a, of_submodule (n x a = k) * f' x a

namespace subexponential_growth_ultrafilter_limit_independence
variable {D i u u' m m' : ℕ} {p : parameter_tuple_circuit_complexity_encoding} {X X' A A' B J : Type} [Fintype A] [Fintype A'] [Fintype B] [Fintype J]
  {f : X → valuation_and_derivative_properties} {f' : X → A → valuation_and_derivative_properties} {n : X → A → Bool → ℕ}

private lemma card_eq_forall_fiber_count {U : Type} [Fintype U] (st : U → optional_bool) (k : Bool → ℕ) :
    (of_submodule (count_true_states st = k) : valuation_and_derivative_properties) = of_submodule (∀ c, #{v | st v = some c} = k c) :=
  prop_to_field_indicator_iff funext_iff

private lemma sigma_sum_indicator_decomposition {K Q : Type} [CommRing K] [Fintype Q] {Y : Q → Type} [∀ q, Fintype (Y q)] (q : Q)
    (F : ∀ q, Y q → K) : ∑ y : (Σ q, Y q), of_submodule (y.1 = q) * F y.1 y.2 = ∑ y, F q y := by
  rw [Fintype.sum_sigma, Finset.sum_eq_single q]
  · simp
  · intro q' _ hq; simp [negative_eq_zero hq]
  · simp

private lemma indicator_mul_commute (P : Prop) (w : valuation_and_derivative_properties) : norm_from_origin D (of_submodule P * w) = of_submodule P * norm_from_origin D w := by
  by_cases hP : P <;> simp [positive_eq_one, negative_eq_zero, hP]

private lemma normal_form_exists (h : subexponential_growth_ultrafilter_limit_independence D i p u m f f' n) (x : X) : polynomial_decomposition D i p (Fin u) m (f x) (f' x) (n x) := by
  obtain ⟨Y, U, _, _, L, I, g, hU, h1, h2, h3, h4, h5⟩ := h x
  refine polynomial_decomposition.fin ⟨Y, inferInstance, L, I, g, h1, h2, h3, h4, fun G => ?_⟩ hU
  have hT : fiber_sum_reindexing (fun t : Y × (U → optional_bool) => count_true_states t.2) (fun t => L t.1 * ∏ v, g t.1 v (t.2 v)) (n x) (f' x) := by
    intro k
    have e := swap_sum_product_state L g fun h => of_submodule (h = k)
    beta_reduce at e
    rw [← h5 k, ← e]
    simp only [card_eq_forall_fiber_count]
  rw [swap_sum_product_state, hT.action_2]
private lemma card_bound_implies_relation {U : Type} [Fintype U] (hU : card U ≤ u) (h : ∀ x, polynomial_decomposition D i p U m (f x) (f' x) (n x)) :
    subexponential_growth_ultrafilter_limit_independence D i p u m f f' n := by
  intro x
  obtain ⟨Y, _, L, I, g, h1, h2, h3, h4, h5⟩ := h x
  refine ⟨Y, U, inferInstance, inferInstance, L, I, g, hU, h1, h2, h3, h4, fun k => ?_⟩
  simpa only [card_eq_forall_fiber_count] using h5 fun h => of_submodule (h = k)

lemma mono (h : subexponential_growth_ultrafilter_limit_independence D i p u m f f' n) (h1 : u ≤ u') (h2 : m ≤ m') : subexponential_growth_ultrafilter_limit_independence D i p u' m' f f' n := by
  intro x
  obtain ⟨Y, U, _, _, L, I, g, hU, hL, hn, hg, he, hk⟩ := h x
  exact ⟨Y, U, _, _, L, I, g, hU.trans h1, hL, hn.trans (pow_le_pow_right₀ one_le_two h2), hg, he, hk⟩
lemma congr (h : subexponential_growth_ultrafilter_limit_independence D i p u m f f' n) {g : X → valuation_and_derivative_properties} {g' : X → A' → valuation_and_derivative_properties} {n'} (e : ∀ x, g x = f x)
    (e' : ∀ x k, ∑ a, of_submodule (n' x a = k) * g' x a = ∑ a, of_submodule (n x a = k) * f' x a) : subexponential_growth_ultrafilter_limit_independence D i p u m g g' n' := by
  intro x
  obtain ⟨Y, U, _, _, L, I, g, hU, hL, hn, hg, he, hk⟩ := h x
  exact ⟨Y, U, _, _, L, I, g, hU, hL, hn, hg, (e x).trans he, fun k => (hk k).trans (e' x k).symm⟩
lemma stab_one {I : X → Prop} {g : X → optional_bool → valuation_and_derivative_properties} (h : ∀ x, smoothness_data_structure D i p (I x) (g x)) :
    subexponential_growth_ultrafilter_limit_independence D i p 1 0 (fun x => of_submodule (I x)) g fun _ s c => if s = some c then 1 else 0 := by
  refine card_bound_implies_relation (U := Unit) (by simp) fun x => ⟨Unit, inferInstance, fun _ => 1, fun _ _ => I x, fun _ _ => g x,
    fun _ => by simpa using support_in_range.support_in_interval_coe_int (lo := 0) (hi := i) 1, by simp, fun _ _ => h x, by simp, fun G => ?_⟩
  rw [Fintype.sum_unique, one_mul]
  refine Fintype.sum_equiv (Equiv.funUnique Unit optional_bool) _ _ fun st => ?_
  simp only [Fintype.prod_unique, Equiv.funUnique_apply]
  congr 2
  funext c
  simp only [count_true_states, Finset.univ_unique, PUnit.default_eq_unit, Finset.filter_singleton]
  split_ifs <;> rfl
lemma const (he : ∀ x, support_in_range 0 i (f x)) (hn : ∀ x, norm_from_origin D (f x) ≤ 2 ^ m) :
    subexponential_growth_ultrafilter_limit_independence D i p 0 m f (fun x (_ : Unit) => f x) fun _ _ _ => 0 := by
  refine card_bound_implies_relation (U := Empty) (by simp) fun x => ⟨Unit, inferInstance, fun _ => f x, fun _ v => v.elim,
    fun _ v => v.elim, fun _ => he x, by simpa using hn x, fun _ v => v.elim, by simp, fun G => ?_⟩
  have e : ∀ st : Empty → optional_bool, count_true_states st = fun _ => 0 := fun st => funext fun c => by simp [count_true_states]
  simp [e, mul_comm]
lemma prod_finite {f : J → X → valuation_and_derivative_properties} {f' : J → X → A → valuation_and_derivative_properties} {n : J → X → A → Bool → ℕ}
    (h : ∀ j, subexponential_growth_ultrafilter_limit_independence D i p u m (f j) (f' j) (n j)) :
    subexponential_growth_ultrafilter_limit_independence D i p (card J * u) (card J * m) (fun x => ∏ j, f j x) (fun x (a : J → A) => ∏ j, f' j x (a j))
      fun x a c => ∑ j, n j x (a j) c := by
  have e : (fun x (a : J → A) (c : Bool) => ∑ j, n j x (a j) c) = fun x a => ∑ j, n j x (a j) := by
    funext x a c; simp [Finset.sum_apply]
  rw [e]
  exact card_bound_implies_relation (U := J × Fin u) (by simp) fun x => polynomial_decomposition.prod_finite fun j => normal_form_exists (h j) x
lemma derivative_region (h : subexponential_growth_ultrafilter_limit_independence D i p u m f f' n) (M : X' → B → valuation_and_derivative_properties) (r : X' → B → X) (he : ∀ x b, support_in_range 0 i (M x b))
    (hn : ∀ x, ∑ b, norm_from_origin D (M x b) ≤ 2 ^ m') : subexponential_growth_ultrafilter_limit_independence D i p u (m' + m) (fun x => ∑ b, M x b * f (r x b))
      (fun x (a : B × A) => M x a.1 * f' (r x a.1) a.2) fun x a => n (r x a.1) a.2 :=
  card_bound_implies_relation (U := Fin u) (by simp) fun x => polynomial_decomposition.derivative_region (fun b => normal_form_exists h (r x b)) (M x) (he x) (hn x)
theorem rw {dual_pair_condition_orthogonal_partial_sums_bilinear_forms : Frame} {Z T : Type} [Fintype Z] [Fintype T] {h h' c σ : ℕ} {f : Z × T × T → valuation_and_derivative_properties}
    {f' : Z × T × T → A → valuation_and_derivative_properties} {n} (H : subexponential_growth_ultrafilter_limit_independence dual_pair_condition_orthogonal_partial_sums_bilinear_forms.D i p u m f f' n) (hF : dual_pair_condition_orthogonal_partial_sums_bilinear_forms.Flat i (i + 1) h')
    (hc : c + m + u * (p.m + 2) + dual_pair_condition_orthogonal_partial_sums_bilinear_forms.s ≤ h') (hp : p.parameter_constraints_modular_lift_approximations h' u σ) :
    approximation_property_circuit_complexity_encoding dual_pair_condition_orthogonal_partial_sums_bilinear_forms h i 1 c (fun z a b => f (z, a, b))
      fun z a b => ∑ y, of_submodule (∀ c, n (z, a, b) y c ≤ σ) * f' (z, a, b) y := by
  have hN := fun q => normal_form_exists H q
  unfold polynomial_decomposition at hN
  choose Y iY L I g hL hn hg he hG using hN
  refine (approximation_property_circuit_complexity_encoding.flat_product_sum_inequality (Y := Σ q, Y q) (U := Fin u) hF (fun z a b y => of_submodule (y.1 = (z, a, b)) * L y.1 y.2)
    (fun _ _ _ y => I y.1 y.2) (fun _ _ _ y => g y.1 y.2) (fun z a b y => ?_) (fun z a b => ?_)
    (fun _ _ _ y v => hg y.1 y.2 v) (by simp) hc hp).congr (fun z a b => ?_) fun z a b => ?_
  · by_cases hy : y.1 = (z, a, b)
    · simpa [positive_eq_one hy] using hL y.1 y.2
    · simpa [negative_eq_zero hy] using (support_in_range.zero_2 : support_in_range 0 i 0)
  · simp only [indicator_mul_commute]
    exact (sigma_sum_indicator_decomposition (z, a, b) fun q y => norm_from_origin dual_pair_condition_orthogonal_partial_sums_bilinear_forms.D (L q y)).trans_le (hn _)
  · simp only [mul_assoc]
    exact (he _).trans (sigma_sum_indicator_decomposition (z, a, b) fun q y => L q y * ∏ v, of_submodule (I q y v)).symm
  · have h1 := hG (z, a, b) fun k => of_submodule (∀ c, k c ≤ σ)
    have h2 := sigma_sum_indicator_decomposition (z, a, b) fun q y => L q y * ∑ st : Fin u → optional_bool, of_submodule (bounded_fiber_count_circuit_complexity_encoding σ st) * ∏ v, g q y v (st v)
    simp only [mul_assoc]
    exact h1.symm.trans h2.symm
end subexponential_growth_ultrafilter_limit_independence

end
end entropy_decomposition_determinant.circuit_complexity_encoding
