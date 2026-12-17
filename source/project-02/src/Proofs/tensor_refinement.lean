module

public import Proofs.ultrafilter_energy_states
public import Proofs.tensor_norm_entailment
import Proofs.extension_entropy_bound
import Proofs.rational_expansion_valuation

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber

variable {A B ι κ : Type} [Fintype A] [Fintype B] [Fintype ι] [Fintype κ] (F : Flat)

open Classical in
def weighted_family.tensor_preserves (e : weighted_family A) {Q : Type} [Fintype Q] (M : Q → Type) [∀ p, Fintype (M p)] (approximation_step_frobenius_approximation_convergence : ∀ p, A → M p)
    (q : Q → euclidean_plane) : weighted_family A where
  L := e.L ⊕ Q
  X := Sum.rec e.X M
  mul_fintype := Sum.rec e.mul_fintype inferInstance
  T ω z := if ∀ p, z (.inr p) = approximation_step_frobenius_approximation_convergence p ω then e.T ω fun l => z (.inl l) else 0
  d := Sum.elim e.d q
  wt := Sum.rec e.wt fun _ _ => 0
  kronecker_delta_index := e.kronecker_delta_index

def weighted_family.refinement_with_convex_hull_condition (e' e : weighted_family A) : Prop :=
  ∃ (Q : Type) (_ : Fintype Q) (M : Q → Type) (_ : ∀ p, Fintype (M p)) (approximation_step_frobenius_approximation_convergence : ∀ p, A → M p) (q : Q → euclidean_plane),
    e'.structure_dominance_transitive_closure (e.tensor_preserves M approximation_step_frobenius_approximation_convergence q) ∧ ∀ p, ∃ (S : Set e.L) (r : ∀ l, e.X l → M p), q p ∈ convexHull ℝ (e.d '' S) ∧
      ∀ ω x, e.T ω x ≠ 0 → ∀ l ∈ S, r l (x l) = approximation_step_frobenius_approximation_convergence p ω

def weighted_family.bounded_refinement (R : ℝ) (e' e : weighted_family A) : Prop :=
  ∃ (Q : Type) (_ : Fintype Q) (q : Q → euclidean_plane), (∀ p, ‖q p‖ ≤ R) ∧ e'.structure_dominance_transitive_closure (e.tensor_preserves (fun _ => Unit) (fun _ _ => ()) q)

namespace weighted_family
section tell
variable {A B : Type} {Q : Type} [Fintype Q] {M : Q → Type} [∀ p, Fintype (M p)]

private theorem tensor_T_decomposition_tensor_product_filtration (e : weighted_family A) (approximation_step_frobenius_approximation_convergence : ∀ p, A → M p) (q : Q → euclidean_plane) (ω z) :
    (e.tensor_preserves M approximation_step_frobenius_approximation_convergence q).T ω z = finset_sum_zf (∀ p, z (.inr p) = approximation_step_frobenius_approximation_convergence p ω) * e.T ω fun l => z (.inl l) := prop_indicator_mul_c _

private theorem tensor_projection (e : weighted_family A) (approximation_step_frobenius_approximation_convergence : ∀ p, A → M p) (q : Q → euclidean_plane) (z) :
    (e.tensor_preserves M approximation_step_frobenius_approximation_convergence q).step_integral z = e.step_integral fun l => z (.inl l) := by
  refine congrArg (· + e.kronecker_delta_index) ((Fintype.sum_sum_type fun l => (e.tensor_preserves M approximation_step_frobenius_approximation_convergence q).wt l (z l)).trans ?_)
  exact (congrArg _ sum_const_zero).trans (add_zero _)

private def flat_glue_vertex (e : weighted_family A) (approximation_step_frobenius_approximation_convergence : ∀ p, A → M p) (q : Q → euclidean_plane) (ω : A) (y : ∀ l, e.X l) :
    ∀ l, (e.tensor_preserves M approximation_step_frobenius_approximation_convergence q).X l := Sum.rec y fun p => approximation_step_frobenius_approximation_convergence p ω

private theorem extend_eval (e : weighted_family A) (approximation_step_frobenius_approximation_convergence : ∀ p, A → M p) (q : Q → euclidean_plane) (ω y) :
    (e.tensor_preserves M approximation_step_frobenius_approximation_convergence q).step_integral (flat_glue_vertex e approximation_step_frobenius_approximation_convergence q ω y) = e.step_integral y := tensor_projection ..

private theorem has_rational_expansion.tensor_preserves {P : A → Type} [∀ ω, Fintype (P ω)] {e : weighted_family A} {n c} (h : e.has_rational_expansion (P := P) n c)
    (approximation_step_frobenius_approximation_convergence : ∀ p, A → M p) (q : Q → euclidean_plane) :
    (e.tensor_preserves M approximation_step_frobenius_approximation_convergence q).has_rational_expansion (fun ω y => flat_glue_vertex e approximation_step_frobenius_approximation_convergence q ω (n ω y)) c := fun ω x => by
  refine (tensor_T_decomposition_tensor_product_filtration ..).trans ((congrArg _ (h ..)).trans ((mul_sum ..).trans ?_))
  refine sum_congr rfl fun y _ => (mul_assoc ..).symm.trans (congrArg (· * _) ?_)
  refine (prop_indicator_and_mul _ _).symm.trans (congrArg finset_sum_zf (propext ⟨fun H => funext ?_, ?_⟩))
  · rintro (l | p)
    exacts [congrFun H.2 l, H.1 p]
  · rintro rfl
    exact ⟨fun _ => rfl, rfl⟩

private theorem tensor_self (e : weighted_family A) (approximation_step_frobenius_approximation_convergence : ∀ p, A → M p) (q : Q → euclidean_plane) : e.structure_dominance_transitive_closure (e.tensor_preserves M approximation_step_frobenius_approximation_convergence q) :=
  ((has_rational_expansion.self e).center_subring ((has_rational_expansion.self e).tensor_preserves approximation_step_frobenius_approximation_convergence q) (fun l _ _ _ _ h => h (.inl l) rfl)
    fun _ _ => (extend_eval ..).ge).mapped_sub fun l => .inr ⟨.inl l, rfl⟩

private theorem tensor_mul_x {Q' : Type} [Fintype Q'] {M' : Q' → Type} [∀ p, Fintype (M' p)] (e : weighted_family A) (f : weighted_family B)
    (approximation_step_frobenius_approximation_convergence : ∀ p, A → M p) (q : Q → euclidean_plane) (extend_indexed_option : ∀ p, B → M' p) (q' : Q' → euclidean_plane) {N : Q ⊕ Q' → Type} {_ : ∀ p, Fintype (N p)}
    (lb : ∀ p, A × B → N p) (h : ∀ p ω ω', lb (.inl p) ω = lb (.inl p) ω' → approximation_step_frobenius_approximation_convergence p ω.1 = approximation_step_frobenius_approximation_convergence p ω'.1)
    (h' : ∀ p ω ω', lb (.inr p) ω = lb (.inr p) ω' → extend_indexed_option p ω.2 = extend_indexed_option p ω'.2) :
    ((e.tensor_preserves M approximation_step_frobenius_approximation_convergence q).mul (f.tensor_preserves M' extend_indexed_option q')).structure_dominance_transitive_closure ((e.mul f).tensor_preserves N lb (Sum.elim q q')) := by
  refine ((((has_rational_expansion.self e).tensor_preserves approximation_step_frobenius_approximation_convergence q).mul ((has_rational_expansion.self f).tensor_preserves extend_indexed_option q')).center_subring
    (((has_rational_expansion.self e).mul (has_rational_expansion.self f)).tensor_preserves lb _) ?_ fun ω y => le_of_eq ?_).mapped_sub ?_
  · rintro ((l | p) | (l | p)) ω y ω' y' H
    exacts [H (.inl (.inl l)) rfl, h p ω ω' (H (.inr (.inl p)) rfl), H (.inl (.inr l)) rfl,
      h' p ω ω' (H (.inr (.inr p)) rfl)]
  · rw [mul_expansion_val_sum, extend_eval, extend_eval, extend_eval, mul_expansion_val_sum]
  · rintro ((l | p) | (l | p))
    exacts [.inr ⟨.inl (.inl l), rfl⟩, .inr ⟨.inr (.inl p), rfl⟩, .inr ⟨.inl (.inr l), rfl⟩,
      .inr ⟨.inr (.inr p), rfl⟩]

private theorem tensor_pi (a : ι → weighted_family A) {Q : ι → Type} [∀ i, Fintype (Q i)] {M : ∀ i, Q i → Type}
    [∀ i p, Fintype (M i p)] (approximation_step_frobenius_approximation_convergence : ∀ i p, A → M i p) (q : ∀ i, Q i → euclidean_plane) {N : (Σ i, Q i) → Type}
    [∀ p, Fintype (N p)] (lb : ∀ p, ι × A → N p)
    (h : ∀ i p ω ω', lb ⟨i, p⟩ ω = lb ⟨i, p⟩ ω' → ω.1 = i → ω'.1 = i ∧ approximation_step_frobenius_approximation_convergence i p ω.2 = approximation_step_frobenius_approximation_convergence i p ω'.2) :
    (component_eval_map fun i => (a i).tensor_preserves (M i) (approximation_step_frobenius_approximation_convergence i) (q i)).structure_dominance_transitive_closure ((component_eval_map a).tensor_preserves N lb fun p => q p.1 p.2) := by
  let a' := fun i => (a i).tensor_preserves (M i) (approximation_step_frobenius_approximation_convergence i) (q i)
  have sum_map_inl_x (i l j ω) (y : ∀ l, (a j).X l) :
      pair_shift a' j (flat_glue_vertex (a j) (approximation_step_frobenius_approximation_convergence j) (q j) ω y) (some ⟨i, .inl l⟩) = pair_shift a j y (some ⟨i, l⟩) := by
    by_cases hj : i = j
    · subst hj
      exact (update_family_at_index_tensor_product_filtration (a := a') _ _).trans (update_family_at_index_tensor_product_filtration y l).symm
    · exact (update_family_off_index (a := a') _ hj _).trans (update_family_off_index y hj l).symm
  have new (i p ω) (y : ∀ l, (a i).X l) :
      pair_shift a' i (flat_glue_vertex (a i) (approximation_step_frobenius_approximation_convergence i) (q i) ω y) (some ⟨i, .inr p⟩) = some (approximation_step_frobenius_approximation_convergence i p ω) := update_family_at_index_tensor_product_filtration (a := a') _ _
  refine ((has_rational_expansion.component_eval_map fun i => (has_rational_expansion.self (a i)).tensor_preserves (approximation_step_frobenius_approximation_convergence i) (q i)).center_subring
    ((has_rational_expansion.component_eval_map fun i => has_rational_expansion.self (a i)).tensor_preserves lb _) ?_ fun ω y => le_of_eq ?_).mapped_sub ?_
  · rintro (_ | ⟨i, l | p⟩) ⟨j, ω⟩ y ⟨j', ω'⟩ y' H
    · exact H (.inl none) rfl
    · exact (sum_map_inl_x i l j ω y).trans ((H (.inl (some ⟨i, l⟩)) rfl).trans (sum_map_inl_x i l j' ω' y').symm)
    · have H' := H (.inr ⟨i, p⟩) rfl
      by_cases hj : j = i
      · obtain ⟨hj', e⟩ := h i p _ _ H' hj
        subst hj
        obtain rfl : j' = j := hj'
        exact (new _ p ω y).trans ((congrArg some e).trans (new _ p ω' y').symm)
      · have hj' : j' ≠ i := fun hj' => hj (h i p _ _ H'.symm hj').1
        exact (update_family_off_index (a := a') _ (Ne.symm hj) _).trans (update_family_off_index (a := a') _ hj'.symm _).symm
  · exact (sigma_map_val_preserved (a := a') _).trans ((extend_eval ..).trans ((extend_eval ..).trans (sigma_map_val_preserved y)).symm)
  · rintro (_ | ⟨i, l | p⟩)
    exacts [.inl rfl, .inr ⟨.inl (some ⟨i, l⟩), rfl⟩, .inr ⟨.inr ⟨i, p⟩, rfl⟩]

private theorem tensor_local_to_global_choice (e : weighted_family A) {N : Type} [Nonempty N] (approximation_step_frobenius_approximation_convergence : A → N) (S : Set e.L)
    (h : ∀ l ∈ S, ∃ r : e.X l → N, ∀ ω x, e.T ω x ≠ 0 → r (x l) = approximation_step_frobenius_approximation_convergence ω) :
    ∃ r : ∀ l, e.X l → N, ∀ ω x, e.T ω x ≠ 0 → ∀ l ∈ S, r l (x l) = approximation_step_frobenius_approximation_convergence ω := by
  have h' (l) : ∃ r : e.X l → N, l ∈ S → ∀ ω x, e.T ω x ≠ 0 → r (x l) = approximation_step_frobenius_approximation_convergence ω := by
    by_cases hl : l ∈ S
    · exact (h l hl).imp fun _ hr _ => hr
    · exact ⟨fun _ => Classical.arbitrary N, fun hl' => absurd hl' hl⟩
  choose r hr using h'
  exact ⟨r, fun ω x hx l hl => hr l hl ω x hx⟩
end tell
end weighted_family

section
set_option linter.unusedSectionVars false
theorem weighted_family.structure_dominance_transitive_closure.implies_indexed_norm_entropy_fiber_2 {e e' : weighted_family A} (h : e'.structure_dominance_transitive_closure e) : e'.refinement_with_convex_hull_condition e :=
  ⟨Empty, inferInstance, fun _ => Unit, inferInstance, fun _ _ => (), Empty.elim, h.trans (weighted_family.tensor_self ..),
    fun p => p.elim⟩
theorem weighted_family.structure_dominance_transitive_closure.implies_indexed_norm_entropy_fiber_3 {e e' : weighted_family A} (h : e'.structure_dominance_transitive_closure e) (R : ℝ) : e'.bounded_refinement R e :=
  ⟨Empty, inferInstance, Empty.elim, fun p => p.elim, h.trans (weighted_family.tensor_self ..)⟩
theorem weighted_family.refinement_with_convex_hull_condition.up {e e' : weighted_family A} (h : e'.refinement_with_convex_hull_condition e) (c : ℝ) : (e'.up c).refinement_with_convex_hull_condition (e.up c) :=
  let ⟨Q, _, M, _, approximation_step_frobenius_approximation_convergence, q, h, hq⟩ := h
  ⟨Q, _, M, _, approximation_step_frobenius_approximation_convergence, q, h.up le_rfl, hq⟩
theorem weighted_family.bounded_refinement.up {R : ℝ} {e e' : weighted_family A} (h : e'.bounded_refinement R e) (c : ℝ) : (e'.up c).bounded_refinement R (e.up c) :=
  let ⟨Q, _, q, hq, h⟩ := h
  ⟨Q, _, q, hq, h.up le_rfl⟩
theorem weighted_family.refinement_with_convex_hull_condition.mul {e e' : weighted_family A} {f f' : weighted_family B} (h : e'.refinement_with_convex_hull_condition e) (h' : f'.refinement_with_convex_hull_condition f) :
    (e'.mul f').refinement_with_convex_hull_condition (e.mul f) := by
  obtain ⟨Q, _, M, _, approximation_step_frobenius_approximation_convergence, q, h, hq⟩ := h
  obtain ⟨Q', _, M', _, extend_indexed_option, q', h', hq'⟩ := h'
  let N : Q ⊕ Q' → Type := Sum.rec (fun p => Option (M p)) fun p => Option (M' p)
  let fin : ∀ p, Fintype (N p) := Sum.rec (fun _ => inferInstanceAs (Fintype (Option _)))
    fun _ => inferInstanceAs (Fintype (Option _))
  let lb : ∀ p, A × B → N p := Sum.rec (fun p ω => some (approximation_step_frobenius_approximation_convergence p ω.1)) fun p ω => some (extend_indexed_option p ω.2)
  refine ⟨_, inferInstance, N, fin, lb, Sum.elim q q', (h.mul h').trans (weighted_family.tensor_mul_x e f approximation_step_frobenius_approximation_convergence q extend_indexed_option q' lb
    (fun _ _ _ => Option.some.inj) fun _ _ _ => Option.some.inj), ?_⟩
  rintro (p | p)
  · obtain ⟨S, r, hS, hr⟩ := hq p
    refine ⟨Sum.inl '' S, Sum.rec (fun l x => some (r l x)) fun _ _ => none,
      (Set.image_image (weighted_family.mul _ _).d _ S).symm ▸ hS, ?_⟩
    rintro ω x hx _ ⟨l, hl, rfl⟩
    exact congrArg some (hr _ _ (left_ne_zero_of_mul hx) l hl)
  · obtain ⟨S, r, hS, hr⟩ := hq' p
    refine ⟨Sum.inr '' S, Sum.rec (fun _ _ => none) fun l x => some (r l x),
      (Set.image_image (weighted_family.mul _ _).d _ S).symm ▸ hS, ?_⟩
    rintro ω x hx _ ⟨l, hl, rfl⟩
    exact congrArg some (hr _ _ (right_ne_zero_of_mul hx) l hl)
theorem weighted_family.bounded_refinement.mul {R : ℝ} {e e' : weighted_family A} {f f' : weighted_family B} (h : e'.bounded_refinement R e) (h' : f'.bounded_refinement R f) :
    (e'.mul f').bounded_refinement R (e.mul f) := by
  obtain ⟨Q, _, q, hq, h⟩ := h
  obtain ⟨Q', _, q', hq', h'⟩ := h'
  exact ⟨Q ⊕ Q', inferInstance, Sum.elim q q', Sum.rec hq hq', (h.mul h').trans
    (weighted_family.tensor_mul_x e f _ _ _ _ _ (fun _ _ _ _ => rfl) fun _ _ _ _ => rfl)⟩

open Classical in
private theorem weighted_family.pi_indexed_norm_entropy_fiber {a a' : ι → weighted_family A} (h : ∀ i, (a' i).refinement_with_convex_hull_condition (a i)) : (component_eval_map a').refinement_with_convex_hull_condition (component_eval_map a) := by
  choose Q _ M _ approximation_step_frobenius_approximation_convergence q h S r hS hr using h
  let lb (p : Σ i, Q i) (ω : ι × A) : Option (M p.1 p.2) := if ω.1 = p.1 then some (approximation_step_frobenius_approximation_convergence p.1 p.2 ω.2) else none
  refine ⟨_, inferInstance, _, inferInstance, lb, fun p => q p.1 p.2, (of_pointwise_tensor_product_filtration_3 h).trans
    (tensor_pi a approximation_step_frobenius_approximation_convergence q lb fun i p ω ω' e hω => ?_), fun ⟨i, p⟩ => ?_⟩
  · have e' : some (approximation_step_frobenius_approximation_convergence i p ω.2) = lb ⟨i, p⟩ ω' := (ite_eq_left hω).symm.trans e
    have h_omega_ge_half : ω'.1 = i := not_not.1 fun h_omega_ge_half => by cases e'.trans (ite_eq_right h_omega_ge_half)
    exact ⟨h_omega_ge_half, Option.some.inj (e'.trans (ite_eq_left h_omega_ge_half))⟩
  · obtain ⟨r', hr'⟩ := tensor_local_to_global_choice (component_eval_map a) (lb ⟨i, p⟩) ((fun l => some ⟨i, l⟩) '' S i p) (by
      rintro _ ⟨l, hl, rfl⟩
      refine ⟨Option.map (r i p l), fun ⟨j, ω⟩ x hx => ?_⟩
      obtain ⟨y, rfl⟩ := pi_T_nonzero_implies_sigma hx
      by_cases hj : j = i
      · subst hj
        rw [pi_T_at_sigma_map] at hx
        exact (congrArg _ (update_family_at_index_tensor_product_filtration y l)).trans ((congrArg some (hr j p ω y hx l hl)).trans (ite_eq_left rfl).symm)
      · exact (congrArg _ (update_family_off_index y (Ne.symm hj) l)).trans (ite_eq_right hj).symm)
    exact ⟨_, r', (Set.image_image ..).symm ▸ hS i p, hr'⟩
end

section link
variable {F} {s G : ℝ} (hG : 0 < G) (t : weighted_family B) (u : weighted_family A) (k : B → A → ℚ)
include hG

private theorem entropy_bound_with_aux_query {M Q : Type} [Fintype M] [Fintype Q] (approximation_step_frobenius_approximation_convergence : A → M) (q : Q → euclidean_plane) {S : Set u.L}
    {l₀ : u.L} (h₀ : l₀ ∈ S) (r : ∀ l, u.X l → M) (hr : ∀ ω x, u.T ω x ≠ 0 → ∀ l ∈ S, r l (x l) = approximation_step_frobenius_approximation_convergence ω) {δ : ℝ}
    (hδ : mean_width (u.d '' S ∪ Set.range q) ≤ mean_width (u.d '' S) + δ) :
    (disjoint_sum_with_coupling s t (u.tensor_preserves (fun _ => M) (fun _ => approximation_step_frobenius_approximation_convergence) q) k).ex F G ≤
      (disjoint_sum_with_coupling s t u k).ex F G * Real.exp (δ * Real.log (Fintype.card M) / G) := by
  classical
  rcases isEmpty_or_nonempty A with hA | ⟨⟨omega_singleton⟩⟩
  · rw [flat_instance_indexed_norm_entropy_fiber.ex_zero_when_T_zero F G (funext fun z => sum_eq_zero fun _ _ => sum_of_isEmpty _)]
    exact mul_nonneg (flat_instance_indexed_norm_entropy_fiber.ex_nonneg_flat_instance_energy_2 ..) (Real.exp_pos _).le
  let a := disjoint_sum_with_coupling s t u k
  let S' : Finset a.V := univ.filter fun v => v ∈ Sum.inr '' S
  let c : ∀ v, a.X v → M := Sum.rec (fun _ _ => approximation_step_frobenius_approximation_convergence omega_singleton) r
  have hc : a.consistent_coloring S' c := fun z hz => by
    obtain ⟨β, -, hβ⟩ := exists_ne_zero_of_sum_ne_zero hz
    obtain ⟨α, -, hα⟩ := exists_ne_zero_of_sum_ne_zero hβ
    have frame_derivative_formula : ∀ v ∈ S', c v (z v) = approximation_step_frobenius_approximation_convergence α := fun v frame_derivative_formula => by
      obtain ⟨l, hl, rfl⟩ := (mem_filter.1 frame_derivative_formula).2
      exact hr α _ (right_ne_zero_of_mul hα) l hl
    exact fun v h w h' => (frame_derivative_formula v h).trans (frame_derivative_formula w h').symm
  have hS' : Set.range (fun v : S' => a.y v) = u.d '' S := by
    ext p
    refine ⟨?_, fun ⟨l, hl, e⟩ => ⟨⟨.inr l, mem_filter.2 ⟨mem_univ _, l, hl, rfl⟩⟩, e⟩⟩
    rintro ⟨⟨v, frame_derivative_formula⟩, rfl⟩
    obtain ⟨l, hl, rfl⟩ := (mem_filter.1 frame_derivative_formula).2
    exact ⟨l, hl, rfl⟩
  have h₁ : (disjoint_sum_with_coupling s t (u.tensor_preserves (fun _ => M) (fun _ => approximation_step_frobenius_approximation_convergence) q) k).structure_dominance_transitive_closure (a.flat_glue_vertex (.inr l₀) (c (.inr l₀)) q) := by
    refine flat_instance_indexed_norm_entropy_fiber.structure_dominance_transitive_closure.entailment_intro (Sum.elim (Sum.map id .inl) fun p => .inr (.inr p)) ?_ (fun _ _ => 1)
      (fun | .inl (.inl _) => id | .inl (.inr _) => id | .inr _ => id) (fun z => ?_) fun z _ => ?_
    · rintro ((l | l) | p) <;> rfl
    · rw [prod_const_one, one_mul]
      refine Eq.symm ((prop_indicator_mul_c _).trans ((mul_sum ..).trans (sum_congr rfl fun β _ => (mul_sum ..).trans
        (sum_congr rfl fun α _ => (mul_left_comm ..).trans (congrArg _ (Eq.trans ?_ (weighted_family.tensor_T_decomposition_tensor_product_filtration ..).symm))))))
      by_cases hα : u.T α (fun l => z (.inr (.inl l))) = 0
      · exact (mul_eq_zero_of_right _ hα).trans (mul_eq_zero_of_right _ hα).symm
      · exact congrArg (fun m => finset_sum_zf (∀ p, z (.inr (.inr p)) = m) * _) (hr α _ hα l₀ h₀)
    · refine ((sum_selection_value ..).trans (Eq.symm ((flat_instance_indexed_norm_entropy_fiber.extend_eval ..).trans ((sum_selection_value ..).trans ?_)))).le
      exact congrArg₂ (· + ·) rfl (weighted_family.tensor_projection u (fun _ => approximation_step_frobenius_approximation_convergence) q fun l => z (.inr l)).symm
  refine (h₁.ex_upper_bound_probabilistic_independence_bounds_2 F hG).trans ((flat_instance_indexed_norm_entropy_fiber.fiber_entropy_upper_bound F a S' c hc (mem_filter.2 ⟨mem_univ _, l₀, h₀, rfl⟩) q hG).trans ?_)
  rw [schmidt_bound_equals_mean_width_of_range, schmidt_bound_equals_mean_width_of_range, Set.Sum.elim_range, hS']
  have h₂ := flat_instance_indexed_norm_entropy_fiber.ex_nonneg_flat_instance_energy_2 F G a
  have h₃ := Real.log_natCast_nonneg (Fintype.card M)
  gcongr
  linarith

private theorem entropy_monotone_under_refinement {u' : weighted_family A} (h : u'.refinement_with_convex_hull_condition u) : (disjoint_sum_with_coupling s t u' k).ex F G ≤ (disjoint_sum_with_coupling s t u k).ex F G := by
  classical
  obtain ⟨Q, _, M, _, approximation_step_frobenius_approximation_convergence, q, h, hq⟩ := h
  refine ((preserved_under_inputs (weighted_family.structure_dominance_transitive_closure.id_2 t) h k).ex_upper_bound_probabilistic_independence_bounds_2 F hG).trans ?_
  rcases isEmpty_or_nonempty A with hA | ⟨⟨omega_singleton⟩⟩
  · rw [flat_instance_indexed_norm_entropy_fiber.ex_zero_when_T_zero F G (funext fun z => sum_eq_zero fun _ _ => sum_of_isEmpty _)]
    exact flat_instance_indexed_norm_entropy_fiber.ex_nonneg_flat_instance_energy_2 ..
  suffices H : ∀ D : Finset Q, (disjoint_sum_with_coupling s t (u.tensor_preserves M (D.piecewise approximation_step_frobenius_approximation_convergence fun p _ => approximation_step_frobenius_approximation_convergence p omega_singleton) q) k).ex F G ≤
      (disjoint_sum_with_coupling s t u k).ex F G by simpa using H univ
  intro D
  induction D using Finset.induction_on with
  | empty =>
    refine (preserved_under_loc (weighted_family.Loc.id_2 t) (((weighted_family.has_rational_expansion.self u).tensor_preserves _ q).center_subring (weighted_family.has_rational_expansion.self u) ?_
      fun _ _ => (weighted_family.extend_eval ..).le) k).mapped_sub.ex_upper_bound_probabilistic_independence_bounds_2 F hG
    rintro (l | p) ω y ω' y' H
    exacts [H l rfl, rfl]
  | insert p D hp ih =>
    obtain ⟨S, r, hS, hr⟩ := hq p
    obtain ⟨_, l₀, h₀, -⟩ : (u.d '' S).Nonempty := convexHull_nonempty_iff.1 ⟨_, hS⟩
    let lb := D.piecewise approximation_step_frobenius_approximation_convergence fun p _ => approximation_step_frobenius_approximation_convergence p omega_singleton
    have homogeneous_poly_eval_bound_galois_valuation_analytic_structure : Bornology.IsBounded (u.d '' S) := (S.toFinite.image _).isBounded
    have h₁ := entropy_bound_with_aux_query (F := F) (s := s) hG t (u.tensor_preserves M lb q) k (approximation_step_frobenius_approximation_convergence p) (fun _ : Unit => q p)
      (S := Sum.inl '' S) ⟨l₀, h₀, rfl⟩ (Sum.rec r fun _ _ => approximation_step_frobenius_approximation_convergence p omega_singleton) (δ := 0) (by
        rintro ω x hx _ ⟨l, hl, rfl⟩
        exact hr ω _ (right_ne_zero_of_mul ((weighted_family.tensor_T_decomposition_tensor_product_filtration ..).symm.trans_ne hx)) l hl) (by
        rw [add_zero, show (u.tensor_preserves M lb q).d '' (Sum.inl '' S) = u.d '' S from Set.image_image ..,
          ← diameter_convex_hull_eq homogeneous_poly_eval_bound_galois_valuation_analytic_structure]
        exact diameter_monotone (Set.union_subset (subset_convexHull ..) (Set.range_subset_iff.2 fun _ => hS))
          (isBounded_convexHull.2 homogeneous_poly_eval_bound_galois_valuation_analytic_structure))
    rw [zero_mul, zero_div, Real.exp_zero, mul_one] at h₁
    refine le_trans ((preserved_under_loc (weighted_family.Loc.id_2 t) (((weighted_family.has_rational_expansion.self u).tensor_preserves _ q).center_subring
      (((weighted_family.has_rational_expansion.self u).tensor_preserves lb q).tensor_preserves _ _) ?_ fun _ _ => le_of_eq ?_) k).mapped_sub.ex_upper_bound_probabilistic_independence_bounds_2 F hG) (h₁.trans ih)
    · rintro (l | p') ω y ω' y' H
      · exact H (.inl (.inl l)) rfl
      · change (insert p D).piecewise approximation_step_frobenius_approximation_convergence (fun p _ => approximation_step_frobenius_approximation_convergence p omega_singleton) p' ω =
          (insert p D).piecewise approximation_step_frobenius_approximation_convergence (fun p _ => approximation_step_frobenius_approximation_convergence p omega_singleton) p' ω'
        by_cases hp' : p' = p
        · subst hp'
          rw [piecewise_insert_self]
          exact H (.inr ()) rfl
        · rw [piecewise_insert_of_ne _ _ _ hp']
          exact H (.inl (.inr p')) rfl
    · rw [weighted_family.extend_eval, weighted_family.extend_eval, weighted_family.extend_eval]

private theorem entropy_bound_under_approximate_refinement {R : ℝ} (hR : 0 ≤ R) {a a' : ι → weighted_family A} (h : ∀ i, (a' i).bounded_refinement R (a i))
    (k : B → ι × A → ℚ) : (disjoint_sum_with_coupling s t (weighted_family.component_eval_map a') k).ex F G ≤
      (disjoint_sum_with_coupling s t (weighted_family.component_eval_map a) k).ex F G * Real.exp (7 * R * Real.log (Fintype.card ι) / G) := by
  choose Q _ q hq h using h
  refine ((preserved_under_inputs (weighted_family.structure_dominance_transitive_closure.id_2 t) ((weighted_family.of_pointwise_tensor_product_filtration_3 h).trans (weighted_family.tensor_pi a _ q (N := fun _ => ι)
    (fun _ => Prod.fst) fun i p ω ω' e hω => ⟨e.symm.trans hω, rfl⟩)) k).ex_upper_bound_probabilistic_independence_bounds_2 F hG).trans ?_
  rcases isEmpty_or_nonempty ι with hι | hι
  · rw [flat_instance_indexed_norm_entropy_fiber.ex_zero_when_T_zero F G (funext fun z => sum_eq_zero fun _ _ => sum_of_isEmpty _)]
    exact mul_nonneg (flat_instance_indexed_norm_entropy_fiber.ex_nonneg_flat_instance_energy_2 ..) (Real.exp_pos _).le
  refine entropy_bound_with_aux_query hG t (weighted_family.component_eval_map a) k Prod.fst _ (S := {none}) rfl
    (Option.rec id fun _ _ => Classical.arbitrary ι) ?_ ?_
  · rintro ω x hx _ rfl
    exact not_not.1 (mt weighted_family.pi_T_zero_outside_support hx)
  · refine (diameter_approx_bound_indexed_norm_entropy_fiber_2 (Set.toFinite _).isBounded hR ?_).trans
      (add_le_add_right (mul_le_mul_of_nonneg_right (Real.pi_le_four.trans (by norm_num)) hR) _)
    rintro _ (hp | ⟨p, rfl⟩)
    · exact ⟨_, hp, (dist_self _).trans_le hR⟩
    · exact ⟨0, ⟨none, rfl, rfl⟩, (dist_zero_right _).trans_le (hq p.1 p.2)⟩
end link

theorem matrix_entropy_monotone_indexed_norm_entropy_fiber_2 {s G : ℝ} (hG : 0 < G) {b b' : κ → weighted_family A} {a a' : ι → weighted_family A} (hb : ∀ k, (b' k).refinement_with_convex_hull_condition (b k))
    (ha : ∀ i, (a' i).refinement_with_convex_hull_condition (a i)) (m : Matrix κ ι ℚ) : (onepoint_action s b' a' m).ex F G ≤ (onepoint_action s b a m).ex F G := by
  rw [onepoint_action, onepoint_action, flat_instance_indexed_norm_entropy_fiber.ex_shift_by_up, flat_instance_indexed_norm_entropy_fiber.ex_shift_by_up]
  refine mul_le_mul_of_nonneg_left ((entropy_monotone_under_refinement hG _ _ _ (weighted_family.pi_indexed_norm_entropy_fiber ha)).trans ?_) (Real.exp_pos _).le
  rw [ex_symmetry_negation, ex_symmetry_negation F G s (weighted_family.component_eval_map b)]
  exact entropy_monotone_under_refinement hG _ _ _ (weighted_family.pi_indexed_norm_entropy_fiber hb)

theorem matrix_entropy_approximate_bound {s G R : ℝ} (hG : 0 < G) (hR : 0 ≤ R) {b b' : κ → weighted_family A} {a a' : ι → weighted_family A}
    (hb : ∀ k, (b' k).bounded_refinement R (b k)) (ha : ∀ i, (a' i).bounded_refinement R (a i)) (m : Matrix κ ι ℚ) :
    (onepoint_action s b' a' m).ex F G ≤ (onepoint_action s b a m).ex F G *
      Real.exp (7 * R * (Real.log (Fintype.card ι) + Real.log (Fintype.card κ)) / G) := by
  rw [onepoint_action, onepoint_action, flat_instance_indexed_norm_entropy_fiber.ex_shift_by_up, flat_instance_indexed_norm_entropy_fiber.ex_shift_by_up, mul_assoc, add_comm (Real.log _), mul_add, add_div, Real.exp_add,
    ← mul_assoc (flat_instance_indexed_norm_entropy_fiber.ex ..)]
  refine mul_le_mul_of_nonneg_left ((entropy_bound_under_approximate_refinement hG _ hR ha _).trans
    (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)) (Real.exp_pos _).le
  rw [ex_symmetry_negation, ex_symmetry_negation F G s (weighted_family.component_eval_map b)]
  exact entropy_bound_under_approximate_refinement hG _ hR hb _

variable {I : Finset Nat_index_type} {j : ℕ} {x : path_2 Nat_index_type} {E E' : Finset ℝ}

private def lift_index_function (x : path_2 Nat_index_type) (E : Finset ℝ) (ω : hypothesis_bundle_cocycle_weight_difference I j) : ∀ l, (extended_state_with_energy_construction I j x E).X l :=
  Option.rec ω fun e => ω.approximation_step_frobenius_approximation_convergence (x e)

private theorem lift_index_function_is_valid (x : path_2 Nat_index_type) (E : Finset ℝ) :
    (extended_state_with_energy_construction I j x E).has_rational_expansion (fun ω (_ : Unit) => lift_index_function x E ω) fun _ _ => 1 := fun ω z => by
  rw [Fintype.sum_unique]
  refine (prop_indicator_mul_c 1).trans (congrArg (finset_sum_zf · * 1) (propext ⟨fun H => funext ?_, ?_⟩))
  · rintro (_ | e)
    exacts [H.1, H.2 e]
  · rintro rfl
    exact ⟨rfl, fun _ => rfl⟩

private theorem evaluation_of_lifted_system (z) : (extended_state_with_energy_construction I j x E).step_integral z = -scaled_entropy_integral x I j :=
  (congrArg (· + _) sum_const_zero).trans (zero_add _)

theorem construction_monotone_in_finset (h : E ⊆ E') : (extended_state_with_energy_construction I j x E).structure_dominance_transitive_closure (extended_state_with_energy_construction I j x E') := by
  refine ((lift_index_function_is_valid x E).center_subring (lift_index_function_is_valid x E') ?_ fun _ _ => ((evaluation_of_lifted_system _).trans (evaluation_of_lifted_system _).symm).le).mapped_sub ?_
  · rintro (_ | e) ω _ ω' _ H
    exacts [H none rfl, H (some ⟨e, h e.2⟩) rfl]
  · rintro (_ | e)
    exacts [.inl rfl, .inr ⟨some ⟨e, h e.2⟩, rfl⟩]

private theorem value_above_support_is_top (hx : x.exact_normal_structure) (hE : eventually_constant_on_set x E) {t : ℝ} (ht : 0 < t) (h : ∀ e ∈ E, e < t) :
    x t = ⊤ := by
  obtain ⟨_, hx⟩ := hx
  obtain ⟨u, hu⟩ := hx.high
  rcases le_total u t with hut | hut
  · exact top_le_iff.1 (hu.ge.trans (hx.mono hut))
  · exact (hE.2 t u ht hut fun e he => .inl (h e he)).trans hu

theorem existence_of_approximate_refinement (hx : x.exact_normal_structure) (hE : eventually_constant_on_set x E) (h_k_exists : ∀ e ∈ E', 0 < e) {R : ℝ} (hR : ∀ e ∈ E', e * kernel_weight j ≤ R) :
    ∃ e, (extended_state_with_energy_construction I j x E').bounded_refinement R e ∧ e.refinement_with_convex_hull_condition (extended_state_with_energy_construction I j x E) := by
  classical
  let Q := {t : E' // ∃ e ∈ E, (t : ℝ) ≤ e}
  let approximation_step_frobenius_approximation_convergence (t : Q) (ω : hypothesis_bundle_cocycle_weight_difference I j) : admissible_sequence_structure I j := ω.approximation_step_frobenius_approximation_convergence (x t.1)
  let q (t : E') : euclidean_plane := !₂[t * kernel_weight j, 0]
  refine ⟨(extended_state_with_energy_construction I j x E).tensor_preserves (fun _ => admissible_sequence_structure I j) approximation_step_frobenius_approximation_convergence fun t => q t.1, ⟨E', inferInstance, q, fun t => ?_, ?_⟩,
    Q, inferInstance, _, inferInstance, approximation_step_frobenius_approximation_convergence, _, weighted_family.structure_dominance_transitive_closure.id_2 _, fun ⟨t, ht⟩ => ?_⟩
  · have h : 0 ≤ (t : ℝ) * kernel_weight j := mul_nonneg (h_k_exists t t.2).le (Real.sqrt_nonneg _)
    simpa [q, EuclideanSpace.norm_eq, Real.sqrt_sq h] using hR t t.2
  · refine ((lift_index_function_is_valid x E').center_subring (((lift_index_function_is_valid x E).tensor_preserves _ _).tensor_preserves _ q) ?_ fun _ _ => le_of_eq ?_).mapped_sub ?_
    · rintro (_ | t) ω _ ω' _ H
      · exact H (.inl (.inl none)) rfl
      by_cases ht : ∃ e ∈ E, (t : ℝ) ≤ e
      · exact H (.inl (.inr ⟨t, ht⟩)) rfl
      · change ω.approximation_step_frobenius_approximation_convergence (x t) = ω'.approximation_step_frobenius_approximation_convergence (x t)
        rw [value_above_support_is_top hx hE (h_k_exists t t.2) fun e he => lt_of_not_ge fun h => ht ⟨e, he, h⟩]
        exact funext fun i => filter_congr fun _ _ => iff_of_true trivial trivial
    · rw [weighted_family.extend_eval, weighted_family.extend_eval, evaluation_of_lifted_system, evaluation_of_lifted_system]
    · rintro (_ | t)
      exacts [.inl rfl, .inr ⟨.inr t, rfl⟩]
  ·
    obtain ⟨e, he, exists_orthogonal_nilpotent_element⟩ := exists_min_image (E.filter ((t : ℝ) ≤ ·)) id (ht.imp fun _ => mem_filter.2)
    obtain ⟨heE, hte⟩ := mem_filter.1 he
    have ht₀ := h_k_exists t t.2
    have he₀ := hE.1 e heE
    have hxe : x t = x e := hE.2 t e ht₀ hte fun u hu => (lt_or_ge u t).imp_right fun h => exists_orthogonal_nilpotent_element u (mem_filter.2 ⟨hu, h⟩)
    refine ⟨{none, some ⟨e, heE⟩}, Option.rec (hypothesis_bundle_cocycle_weight_difference.approximation_step_frobenius_approximation_convergence (x t)) fun _ => id, ?_, fun ω z hz => ?_⟩
    · have hq : q t = ((t : ℝ) / e) • (!₂[e * kernel_weight j, 0] : euclidean_plane) := by
        ext i
        fin_cases i <;> simp [q]
        field_simp
      refine Set.mem_of_eq_of_mem hq ((convex_convexHull ℝ _).smul_mem_of_zero_mem (subset_convexHull ℝ _ ?_)
        (subset_convexHull ℝ _ ?_) ⟨by positivity, (div_le_one he₀).2 hte⟩)
      exacts [⟨none, .inl rfl, rfl⟩, ⟨some ⟨e, heE⟩, .inr rfl, rfl⟩]
    · obtain ⟨h₁, h₂⟩ := prop_indicator_ne_zero_iff.1 (left_ne_zero_of_mul ((prop_indicator_mul_c 1).symm.trans_ne hz))
      rintro _ (rfl | rfl)
      · exact congrArg (hypothesis_bundle_cocycle_weight_difference.approximation_step_frobenius_approximation_convergence (x t)) h₁
      · exact (h₂ ⟨e, heE⟩).trans (congrArg ω.approximation_step_frobenius_approximation_convergence hxe.symm)

end entropy_decomposition_determinant.indexed_norm_entropy_fiber
