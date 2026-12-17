module

public import Proofs.energy_state_construction
public import Proofs.weighted_family_properties
import Proofs.entropy_perturbation_bound
import Proofs.rational_expansion_valuation

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber

variable {A B ι κ : Type} [Fintype A] [Fintype B] [Fintype ι] [Fintype κ] (F : Flat)

open Classical in
def weighted_family.pi_map_x (e : weighted_family A) {Q : Type} [Fintype Q] (M : Q → Type) [∀ p, Fintype (M p)]
    (scaled_ker_projection : ∀ p, A → M p)
    (q : Q → grid_pair) : weighted_family A where
  L := e.L ⊕ Q
  X := Sum.rec e.X M
  mul_fintype := Sum.rec e.mul_fintype inferInstance
  T ω z := if ∀ p, z (.inr p) = scaled_ker_projection p ω then e.T ω fun l => z (.inl l) else 0
  d := Sum.elim e.d q
  wt := Sum.rec e.wt fun _ _ => 0
  w_is_grade_zero := e.w_is_grade_zero

def weighted_family.is_fiber_refinement (e' e : weighted_family A) : Prop :=
  ∃ (Q : Type) (_ : Fintype Q) (M : Q → Type) (_ : ∀ p, Fintype (M p)) (scaled_ker_projection : ∀ p, A → M p)
      (q : Q → grid_pair),
    e'.structure_dominance_transitive_closure (e.pi_map_x M scaled_ker_projection q) ∧ ∀ p, ∃ (S : Set e.L) (r : ∀ l, e.X l → M p), q p ∈ convexHull ℝ
        (e.d '' S) ∧
      ∀ ω x, e.T ω x ≠ 0 → ∀ l ∈ S, r l (x l) = scaled_ker_projection p ω

def weighted_family.is_bounded_refinement (R : ℝ) (e' e : weighted_family A) : Prop :=
  ∃ (Q : Type) (_ : Fintype Q) (q : Q → grid_pair), (∀ p, ‖q p‖ ≤ R) ∧ e'.structure_dominance_transitive_closure (e.pi_map_x (fun _ => Unit)
      (fun _ _ => ()) q)

namespace weighted_family
section tell
variable {A B : Type} {Q : Type} [Fintype Q] {M : Q → Type} [∀ p, Fintype (M p)]

private theorem extend_T_eq_ite (e : weighted_family A) (scaled_ker_projection : ∀ p, A → M p) (q : Q → grid_pair) (ω z) :
    (e.pi_map_x M scaled_ker_projection q).T ω z = Z_F_family (∀ p, z (.inr p) = scaled_ker_projection p ω) * e.T ω fun l => z (.inl l) :=
  indicator_mul_rational _

private theorem lift_sum_eval (e : weighted_family A) (scaled_ker_projection : ∀ p, A → M p) (q : Q → grid_pair) (z) :
    (e.pi_map_x M scaled_ker_projection q).step_integral z = e.step_integral fun l => z (.inl l) := by
  show ∑ l : e.L ⊕ Q, _ + _ = _
  rw [Fintype.sum_sum_type]
  simp [step_integral, weighted_family.pi_map_x]

private def tensor_X_extension (e : weighted_family A) (scaled_ker_projection : ∀ p, A → M p) (q : Q → grid_pair) (ω : A) (y : ∀ l, e.X l) :
    ∀ l, (e.pi_map_x M scaled_ker_projection q).X l := Sum.rec y fun p => scaled_ker_projection p ω

private theorem extend_of (e : weighted_family A) (scaled_ker_projection : ∀ p, A → M p) (q : Q → grid_pair) (ω y) :
    (e.pi_map_x M scaled_ker_projection q).step_integral (tensor_X_extension e scaled_ker_projection q ω y) = e.step_integral y :=
  lift_sum_eval e scaled_ker_projection q _

private theorem has_rational_expansion.pi_map_x {P : A → Type} [∀ ω, Fintype (P ω)] {e : weighted_family A} {n c} (h : e.has_rational_expansion
    (P := P) n c)
    (scaled_ker_projection : ∀ p, A → M p) (q : Q → grid_pair) :
    (e.pi_map_x M scaled_ker_projection q).has_rational_expansion (fun ω y => tensor_X_extension e scaled_ker_projection q ω (n ω y)) c := by
  intro ω z
  refine (extend_T_eq_ite e scaled_ker_projection q ω z).trans ((congrArg _ (h ω _)).trans ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← mul_assoc, ← indicator_conjunction_multiplicative]
  congr 1
  refine congrArg Z_F_family (propext ⟨fun ⟨h₁, h₂⟩ => funext fun l => ?_, ?_⟩)
  · rcases l with l | p'
    exacts [congrFun h₂ l, h₁ p']
  · rintro rfl
    exact ⟨fun _ => rfl, rfl⟩

private theorem extend_is (e : weighted_family A) (scaled_ker_projection : ∀ p, A → M p) (q : Q → grid_pair) : e.structure_dominance_transitive_closure (e.pi_map_x M scaled_ker_projection q) :=
  ((has_rational_expansion.self e).unit_avoidance_subset ((has_rational_expansion.self e).pi_map_x scaled_ker_projection q) (fun l _ _ _ _ h => h (.inl l) rfl)
    fun ω y => (extend_of e scaled_ker_projection q ω y).ge).g_S_bound fun l => .inr ⟨.inl l, rfl⟩

private theorem extend_mul_compat {Q' : Type} [Fintype Q'] {M' : Q' → Type} [∀ p, Fintype (M' p)]
    (e : weighted_family A) (f : weighted_family B)
    (scaled_ker_projection : ∀ p, A → M p) (q : Q → grid_pair) (option_extension : ∀ p, B → M' p) (q' : Q' → grid_pair) {N : Q ⊕ Q' → Type}
        {_ : ∀ p, Fintype (N p)}
    (lb : ∀ p, A × B → N p) (h : ∀ p ω ω', lb (.inl p) ω = lb (.inl p) ω' → scaled_ker_projection p ω.1 = scaled_ker_projection p ω'.1)
    (h' : ∀ p ω ω', lb (.inr p) ω = lb (.inr p) ω' → option_extension p ω.2 = option_extension p ω'.2) :
    ((e.pi_map_x M scaled_ker_projection q).mul (f.pi_map_x M' option_extension q')).structure_dominance_transitive_closure ((e.mul f).pi_map_x N lb (Sum.elim q q')) := by
  refine ((((has_rational_expansion.self e).pi_map_x scaled_ker_projection q).mul ((has_rational_expansion.self f).pi_map_x option_extension q')).unit_avoidance_subset
    (((has_rational_expansion.self e).mul (has_rational_expansion.self f)).pi_map_x lb _) ?_ fun ω y => le_of_eq ?_).g_S_bound ?_
  · rintro ((l | p) | (l | p)) ω y ω' y' hd
    exacts [hd (.inl (.inl l)) rfl, h p ω ω' (hd (.inr (.inl p)) rfl), hd (.inl (.inr l)) rfl,
      h' p ω ω' (hd (.inr (.inr p)) rfl)]
  · simp only [mul_expansion_val_sum, extend_of]
  · rintro ((l | p) | (l | p))
    exacts [.inr ⟨.inl (.inl l), rfl⟩, .inr ⟨.inr (.inl p), rfl⟩, .inr ⟨.inl (.inr l), rfl⟩,
      .inr ⟨.inr (.inr p), rfl⟩]

private theorem extend_pi_compat (a : ι → weighted_family A) {Q : ι → Type} [∀ i, Fintype (Q i)]
    {M : ∀ i, Q i → Type}
    [∀ i p, Fintype (M i p)] (scaled_ker_projection : ∀ i p, A → M i p) (q : ∀ i, Q i → grid_pair) {N : (Σ i, Q i) → Type}
    [∀ p, Fintype (N p)] (lb : ∀ p, ι × A → N p)
    (h : ∀ i p ω ω', lb ⟨i, p⟩ ω = lb ⟨i, p⟩ ω' → ω.1 = i → ω'.1 = i ∧ scaled_ker_projection i p ω.2 = scaled_ker_projection i p ω'.2) :
    (fromBlocks_2 fun i => (a i).pi_map_x (M i) (scaled_ker_projection i) (q i)).structure_dominance_transitive_closure ((fromBlocks_2 a).pi_map_x N lb fun p => q p.1 p.2) := by
  refine ((has_rational_expansion.fromBlocks_2 fun i => (has_rational_expansion.self (a i)).pi_map_x (scaled_ker_projection i) (q i)).unit_avoidance_subset
    ((has_rational_expansion.fromBlocks_2 fun i => has_rational_expansion.self (a i)).pi_map_x lb _) ?_ fun ω y => le_of_eq ?_).g_S_bound ?_
  · let T i := (a i).pi_map_x (M i) (scaled_ker_projection i) (q i)
    rintro (_ | ⟨j, l | p⟩) ⟨i, ω⟩ y ⟨i', ω'⟩ y' hd
    · exact hd (.inl none) rfl
    · have key i y ω : pair_shift T i (tensor_X_extension (a i) (scaled_ker_projection i) (q i) ω y) (some ⟨j, .inl l⟩) = pair_shift a i y (some
        ⟨j, l⟩) := by
        by_cases hj : j = i
        · subst hj
          exact (update_at_index_gives_value (a := T) _ (.inl l : (T j).L)).trans (update_at_index_gives_value _ l).symm
        · exact (implies_nonvanishing_schwarz_lemma_monotonicity (a := T) _ hj (.inl l : (T j).L)).trans (implies_nonvanishing_schwarz_lemma_monotonicity _ hj l).symm
      exact (key i y ω).trans ((hd (.inl (some ⟨j, l⟩)) rfl).trans (key i' y' ω').symm)
    · have he := hd (.inr ⟨j, p⟩) rfl
      by_cases hj : j = i
      · subst hj
        obtain ⟨rfl, h₂⟩ := h j p (j, ω) (i', ω') he rfl
        exact (update_at_index_gives_value (a := T) _ (.inr p : (T _).L)).trans ((congrArg some h₂).trans
          (update_at_index_gives_value (a := T) (tensor_X_extension (a _) (scaled_ker_projection _) (q _) _ y') (.inr p : (T _).L)).symm)
      · by_cases hj' : j = i'
        · exact absurd (h j p (i', ω') (i, ω) he.symm hj'.symm).1 (Ne.symm hj)
        · exact (implies_nonvanishing_schwarz_lemma_monotonicity (a := T) _ hj (.inr p : (T j).L)).trans (implies_nonvanishing_schwarz_lemma_monotonicity (a := T) _ hj' (.inr p :
            (T j).L)).symm
  · simp only [section_projection_matches_fiber, extend_of]
  · rintro (_ | ⟨j, l | p⟩)
    exacts [.inl rfl, .inr ⟨.inl (some ⟨j, l⟩), rfl⟩, .inr ⟨.inr ⟨j, p⟩, rfl⟩]

private theorem extend_factorization_on_set (e : weighted_family A) {N : Type} [Nonempty N] (scaled_ker_projection : A → N) (S : Set e.L)
    (h : ∀ l ∈ S, ∃ r : e.X l → N, ∀ ω x, e.T ω x ≠ 0 → r (x l) = scaled_ker_projection ω) :
    ∃ r : ∀ l, e.X l → N, ∀ ω x, e.T ω x ≠ 0 → ∀ l ∈ S, r l (x l) = scaled_ker_projection ω := by
  choose! r hr using h
  exact ⟨r, fun ω x hx l hl => hr l hl ω x hx⟩
end tell
end weighted_family

section
theorem weighted_family.structure_dominance_transitive_closure.implies_indexed_norm_entropy_fiber_4 {e e' : weighted_family A} (h : e'.structure_dominance_transitive_closure e) : e'.is_fiber_refinement e :=
  ⟨Empty, _, fun _ => Unit, _, fun _ _ => (), Empty.elim, h.trans (weighted_family.extend_is e _ _), nofun⟩
theorem weighted_family.structure_dominance_transitive_closure.implies_bounded_refinement {e e' : weighted_family A} (h : e'.structure_dominance_transitive_closure e) (R : ℝ) : e'.is_bounded_refinement R e :=
  ⟨Empty, _, Empty.elim, nofun, h.trans (weighted_family.extend_is e _ _)⟩
theorem weighted_family.is_fiber_refinement.up {e e' : weighted_family A} (h : e'.is_fiber_refinement e) (c : ℝ) : (e'.up c).is_fiber_refinement (e.up c) :=
  let ⟨Q, _, M, _, scaled_ker_projection, q, hi, hp⟩ := h
  ⟨Q, _, M, _, scaled_ker_projection, q, hi.up le_rfl, hp⟩
theorem weighted_family.is_bounded_refinement.up {R : ℝ} {e e' : weighted_family A} (h : e'.is_bounded_refinement R e) (c : ℝ) : (e'.up c).is_bounded_refinement R
    (e.up c) :=
  let ⟨Q, _, q, hq, hi⟩ := h
  ⟨Q, _, q, hq, hi.up le_rfl⟩
theorem weighted_family.is_fiber_refinement.mul {e e' : weighted_family A} {f f' : weighted_family B} (h : e'.is_fiber_refinement e) (h' : f'.is_fiber_refinement f) :
    (e'.mul f').is_fiber_refinement (e.mul f) := by
  obtain ⟨Q, _, M, _, scaled_ker_projection, q, hi, hp⟩ := h
  obtain ⟨Q', _, M', _, option_extension, q', hi', hp'⟩ := h'
  let lb : ∀ p : Q ⊕ Q', A × B → Sum.elim (fun p => Option (M p)) (fun p => Option (M' p)) p :=
    fun p => match p with
    | .inl p => fun ω => some (scaled_ker_projection p ω.1)
    | .inr p => fun ω => some (option_extension p ω.2)
  refine ⟨Q ⊕ Q', _, _, fun p => by cases p <;> exact inferInstanceAs (Fintype (Option _)), lb,
    Sum.elim q q',
    (hi.mul hi').trans (weighted_family.extend_mul_compat e f scaled_ker_projection q option_extension q' lb (fun _ _ _ h => Option.some.inj h)
      fun _ _ _ h => Option.some.inj h), ?_⟩
  rintro (p | p)
  · obtain ⟨S, r, hq, hr⟩ := hp p
    refine ⟨Sum.inl '' S, fun l => match l with
        | .inl l => fun x => some (r l x)
        | .inr _ => fun _ => none,
      by convert hq using 2 <;> first | exact Set.image_image _ _ _ | rfl, ?_⟩
    rintro ω x hx _ ⟨l, hl, rfl⟩
    exact congrArg some (hr ω.1 _ (left_ne_zero_of_mul hx) l hl)
  · obtain ⟨S, r, hq, hr⟩ := hp' p
    refine ⟨Sum.inr '' S, fun l => match l with
        | .inl _ => fun _ => none
        | .inr l => fun x => some (r l x),
      by convert hq using 2 <;> first | exact Set.image_image _ _ _ | rfl, ?_⟩
    rintro ω x hx _ ⟨l, hl, rfl⟩
    exact congrArg some (hr ω.2 _ (right_ne_zero_of_mul hx) l hl)
theorem weighted_family.is_bounded_refinement.mul {R : ℝ} {e e' : weighted_family A} {f f' : weighted_family B} (h : e'.is_bounded_refinement R e)
    (h' : f'.is_bounded_refinement R f) :
    (e'.mul f').is_bounded_refinement R (e.mul f) := by
  obtain ⟨Q, _, q, hq, hi⟩ := h
  obtain ⟨Q', _, q', hq', hi'⟩ := h'
  exact ⟨Q ⊕ Q', _, Sum.elim q q', Sum.rec hq hq', (hi.mul hi').trans
    (weighted_family.extend_mul_compat e f _ q _ q' (N := fun _ => Unit) (fun _ _ => ())
        (fun _ _ _ _ => rfl) fun _ _ _ _ => rfl)⟩

open Classical in
private theorem weighted_family.pi_map_respects_leq {a a' : ι → weighted_family A} (h : ∀ i, (a' i).is_fiber_refinement (a i)) : (fromBlocks_2 a').is_fiber_refinement
    (fromBlocks_2 a) := by
  choose Q eval_mv_poly_times_discriminant_power M quadratic_form_expr scaled_ker_projection q hi hp using h
  let lb : ∀ p : Σ i, Q i, ι × A → Option (M p.1 p.2) :=
    fun p ω => if ω.1 = p.1 then some (scaled_ker_projection p.1 p.2 ω.2) else none
  refine ⟨Σ i, Q i, inferInstance, _, inferInstance, lb, fun p => q p.1 p.2,
    (weighted_family.map_preserves_tensor_product_filtration hi).trans (weighted_family.extend_pi_compat a scaled_ker_projection q lb fun i p ω ω' he hω => ?_), ?_⟩
  · by_cases h' : ω'.1 = i <;> simp_all [lb]
  rintro ⟨i, p⟩
  obtain ⟨S, r, hq, hr⟩ := hp i p
  obtain ⟨r', hr'⟩ := weighted_family.extend_factorization_on_set (fromBlocks_2 a) (lb ⟨i, p⟩) ((fun l => some ⟨i, l⟩) '' S) <| by
    rintro _ ⟨l, hl, rfl⟩
    refine ⟨fun o => o.map (r l), ?_⟩
    rintro ⟨j, ω⟩ x hx
    obtain ⟨y, rfl⟩ := weighted_family.bundle_T_nonzero_surjective hx
    by_cases hj : j = i
    · subst hj
      simp only [lb, ite_true, weighted_family.update_at_index_gives_value]
      exact congrArg some (hr ω y (by rwa [weighted_family.bundle_T_apply] at hx) l hl)
    · simp [lb, hj, weighted_family.implies_nonvanishing_schwarz_lemma_monotonicity _ (Ne.symm hj)]
  exact ⟨_, r', by convert hq using 2; exact Set.image_image _ _ _, hr'⟩
end

private theorem entropy_zero_on_empty_type [IsEmpty A] (s G : ℝ) (t : weighted_family B) (u : weighted_family A) (k : B → A → ℚ) :
    (opaque_ext_implies_bound s t u k).ex F G = 0 :=
  flat_instance_indexed_norm_entropy_fiber.ex_vanishes_when_T_zero F G (funext fun _ => by simp [opaque_ext_implies_bound])

section link
variable {F} {s G : ℝ} (hG : 0 < G) (t : weighted_family B) (u : weighted_family A) (k : B → A → ℚ)
include hG

private theorem entropy_bound_under_fiber_expansion {M Q : Type} [Fintype M] [Fintype Q] (scaled_ker_projection : A → M) (q : Q → grid_pair)
    {S : Set u.L}
    {l₀ : u.L} (h₀ : l₀ ∈ S) (r : ∀ l, u.X l → M) (hr : ∀ ω x, u.T ω x ≠ 0 → ∀ l ∈ S, r l
        (x l) = scaled_ker_projection ω) {δ : ℝ}
    (hδ : mean_width (u.d '' S ∪ Set.range q) ≤ mean_width (u.d '' S) + δ) :
    (opaque_ext_implies_bound s t (u.pi_map_x (fun _ => M) (fun _ => scaled_ker_projection) q) k).ex F G ≤
      (opaque_ext_implies_bound s t u k).ex F G * Real.exp (δ * Real.log (Fintype.card M) / G) := by
  classical
  rcases isEmpty_or_nonempty A with hA | ⟨⟨omega_singleton⟩⟩
  · rw [entropy_zero_on_empty_type]
    exact mul_nonneg (flat_instance_indexed_norm_entropy_fiber.ex_nonneg_flat_instance_energy_3 F G _) (Real.exp_pos _).le
  set a := opaque_ext_implies_bound s t u k
  let S' : Finset a.V := Finset.univ.filter fun v => ∃ l ∈ S, v = .inr l
  let c : ∀ v, a.X v → M := fun v => match v with
    | .inl _ => fun _ => scaled_ker_projection omega_singleton
    | .inr l => r l
  have hc : a.consistent_coloring S' c := fun x hx => by
    obtain ⟨β, -, hβ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
    obtain ⟨α, -, hα⟩ := Finset.exists_ne_zero_of_sum_ne_zero hβ
    have key v (boolean_component_weight : v ∈ S') : c v (x v) = scaled_ker_projection α := by
      obtain ⟨l, hl, rfl⟩ := (Finset.mem_filter.1 boolean_component_weight).2
      exact hr α _ (right_ne_zero_of_mul hα) l hl
    exact fun v boolean_component_weight w hw => (key v boolean_component_weight).trans (key w hw).symm
  have h_zero_locus_prop : (opaque_ext_implies_bound s t (u.pi_map_x (fun _ => M) (fun _ => scaled_ker_projection) q) k).structure_dominance_transitive_closure (a.tensor_X_extension (.inr l₀) (c
      (.inr l₀)) q) := by
    refine flat_instance_indexed_norm_entropy_fiber.structure_dominance_transitive_closure.of_factorization (fun v => match v with
        | .inl (.inl l) => .inl l | .inl (.inr l) => .inr (.inl l) | .inr p => .inr (.inr p))
      (by rintro ((l | l) | p) <;> rfl) (fun _ _ => 1)
      (fun v => match v with
        | .inl (.inl _) => id | .inl (.inr _) => id | .inr _ => id) (fun z => ?_)
      fun z _ => le_of_eq ?_
    · simp only [flat_instance_indexed_norm_entropy_fiber.tensor_X_extension, a, opaque_ext_implies_bound, weighted_family.pi_map_x, id, Finset.prod_const_one, one_mul, indicator_mul_rational,
        Finset.mul_sum]
      have key (P P' : Prop) (b Y : ℚ) (h : Y ≠ 0 → (P ↔ P')) :
          b * (Z_F_family P * Y) = Z_F_family P' * (b * Y) := by
        by_cases hY : Y = 0
        · simp [hY]
        · rw [propext (h hY)]; ring
      refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun α _ => key _ _ _ _ fun hu =>
          ?_
      have := hr α _ hu l₀ h₀
      exact ⟨fun h p => (h p).trans this.symm, fun h p => (h p).trans this⟩
    · refine ((bifunctor_section_eval s t _ k z).trans (congrArg _ (weighted_family.lift_sum_eval u _ q _))).trans ?_
      refine Eq.trans ?_ (flat_instance_indexed_norm_entropy_fiber.extend_of a (.inr l₀) (c (.inr l₀)) q _).symm
      exact Eq.symm (bifunctor_section_eval s t u k _)
  have hrange : Set.range (fun v : S' => a.y v) = u.d '' S := by
    ext
    constructor
    · rintro ⟨⟨v, boolean_component_weight⟩, rfl⟩
      obtain ⟨l, hl, rfl⟩ := (Finset.mem_filter.1 boolean_component_weight).2
      exact ⟨l, hl, rfl⟩
    · rintro ⟨l, hl, rfl⟩
      exact ⟨⟨.inr l, Finset.mem_filter.2 ⟨Finset.mem_univ _, l, hl, rfl⟩⟩, rfl⟩
  refine (flat_instance_indexed_norm_entropy_fiber.structure_dominance_transitive_closure.ex_plus_one_le_2n_plus_51 F h_zero_locus_prop hG).trans ((flat_instance_indexed_norm_entropy_fiber.extend_exponential_upper_bound F a S' c hc
    (Finset.mem_filter.2 ⟨Finset.mem_univ _, l₀, h₀, rfl⟩) q hG).trans ?_)
  gcongr
  · exact flat_instance_indexed_norm_entropy_fiber.ex_nonneg_flat_instance_energy_3 F G a
  rw [eq_range, eq_range, Set.Sum.elim_range, hrange]
  linarith

private theorem entropy_monotone_in_approximation {u' : weighted_family A} (h : u'.is_fiber_refinement u) : (opaque_ext_implies_bound s t u' k).ex F G ≤
    (opaque_ext_implies_bound s t u k).ex F G := by
  classical
  rcases isEmpty_or_nonempty A with hA | ⟨⟨omega_singleton⟩⟩
  · rw [entropy_zero_on_empty_type]
    exact flat_instance_indexed_norm_entropy_fiber.ex_nonneg_flat_instance_energy_3 F G _
  obtain ⟨Q, _, M, _, scaled_ker_projection, q, hi, hp⟩ := h
  refine (flat_instance_indexed_norm_entropy_fiber.structure_dominance_transitive_closure.ex_plus_one_le_2n_plus_51 F (pair_respects (weighted_family.structure_dominance_transitive_closure.identity_2 t) hi k) hG).trans ?_
  let discr_log_bound_height_bound_monomial_system : Finset Q → ∀ p, A → M p := fun D => D.piecewise scaled_ker_projection fun p _ => scaled_ker_projection p omega_singleton
  suffices ∀ D, (opaque_ext_implies_bound s t (u.pi_map_x M (discr_log_bound_height_bound_monomial_system D) q) k).ex F G ≤ (opaque_ext_implies_bound s t u k).ex F G by
    simpa [discr_log_bound_height_bound_monomial_system] using this Finset.univ
  intro D
  induction D using Finset.induction_on with
  | empty =>
    refine flat_instance_indexed_norm_entropy_fiber.structure_dominance_transitive_closure.ex_plus_one_le_2n_plus_51 F (flat_instance_indexed_norm_entropy_fiber.matrix_reduction_relation.g_S_bound (pair_loc_respects_loc (weighted_family.Loc.identity_2 t) ?_ k)) hG
    refine ((weighted_family.has_rational_expansion.self u).pi_map_x _ q).unit_avoidance_subset (weighted_family.has_rational_expansion.self u) (fun l ω y ω' y' hd => ?_)
      fun ω y => (weighted_family.extend_of u _ q ω y).le
    rcases l with l | p
    · exact hd l rfl
    · show discr_log_bound_height_bound_monomial_system ∅ p ω = discr_log_bound_height_bound_monomial_system ∅ p ω'
      simp [discr_log_bound_height_bound_monomial_system]
  | @insert p D h_dvd_discr ih =>
    obtain ⟨S, r, hq, hr⟩ := hp p
    obtain ⟨l₀, h₀⟩ := (convexHull_nonempty_iff.1 ⟨_, hq⟩).of_image
    have : Nonempty (M p) := ⟨scaled_ker_projection p omega_singleton⟩
    obtain ⟨r', hr'⟩ := weighted_family.extend_factorization_on_set (u.pi_map_x M (discr_log_bound_height_bound_monomial_system D) q) (scaled_ker_projection p) (Sum.inl '' S) <| by
      rintro _ ⟨l, hl, rfl⟩
      exact ⟨r l, fun ω x hx => hr ω (fun l => x (.inl l))
        (fun h0 => hx ((weighted_family.extend_T_eq_ite u _ q ω x).trans (by rw [h0, mul_zero]))) l hl⟩
    have hK : Bornology.IsBounded (u.d '' S) := (S.toFinite.image _).isBounded
    have hδ : mean_width (u.d '' S ∪ Set.range fun _ : Unit => q p) ≤ mean_width (u.d '' S) + 0 := by
      rw [add_zero, ← convex_hull_eq hK]
      exact mono_indexed_norm_entropy_fiber_3 (Set.union_subset (subset_convexHull ℝ _) (Set.range_subset_iff.2 fun _ => hq))
        (isBounded_convexHull.2 hK)
    have step := entropy_bound_under_fiber_expansion (F := F) (s := s) hG t (u.pi_map_x M (discr_log_bound_height_bound_monomial_system D) q) k (scaled_ker_projection p)
        (fun _ : Unit => q p) (S := Sum.inl '' S)
      ⟨l₀, h₀, rfl⟩ r' hr' (δ := 0) (by convert hδ using 4 <;> exact Set.image_image _ _ _)
    simp only [zero_mul, zero_div, Real.exp_zero, mul_one] at step
    refine (flat_instance_indexed_norm_entropy_fiber.structure_dominance_transitive_closure.ex_plus_one_le_2n_plus_51 F (flat_instance_indexed_norm_entropy_fiber.matrix_reduction_relation.g_S_bound (pair_loc_respects_loc (weighted_family.Loc.identity_2 t) ?_ k)) hG).trans (step.trans ih)
    refine ((weighted_family.has_rational_expansion.self u).pi_map_x _ q).unit_avoidance_subset (((weighted_family.has_rational_expansion.self u).pi_map_x _ q).pi_map_x _ _)
      (fun l ω y ω' y' hd => ?_) fun ω y => le_of_eq (by simp only [weighted_family.extend_of])
    rcases l with l | p'
    · exact hd (.inl (.inl l)) rfl
    · show discr_log_bound_height_bound_monomial_system (insert p D) p' ω = discr_log_bound_height_bound_monomial_system (insert p D) p' ω'
      by_cases hp' : p' = p
      · subst hp'
        have h₁ : scaled_ker_projection p' ω = scaled_ker_projection p' ω' := hd (.inr ()) rfl
        simpa [discr_log_bound_height_bound_monomial_system] using h₁
      · have h₁ : discr_log_bound_height_bound_monomial_system D p' ω = discr_log_bound_height_bound_monomial_system D p' ω' := hd (.inl (.inr p')) rfl
        simpa [discr_log_bound_height_bound_monomial_system, Finset.piecewise, hp'] using h₁

private theorem entropy_bound_pi_map_approximation {R : ℝ} (hR : 0 ≤ R) {a a' : ι → weighted_family A} (h : ∀ i, (a' i).is_bounded_refinement R
    (a i))
    (k : B → ι × A → ℚ) : (opaque_ext_implies_bound s t (weighted_family.fromBlocks_2 a') k).ex F G ≤
      (opaque_ext_implies_bound s t (weighted_family.fromBlocks_2 a) k).ex F G * Real.exp (7 * R * Real.log (Fintype.card ι) / G) := by
  classical
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · rw [entropy_zero_on_empty_type]
    exact mul_nonneg (flat_instance_indexed_norm_entropy_fiber.ex_nonneg_flat_instance_energy_3 F G _) (Real.exp_pos _).le
  choose Q eval_mv_poly_times_discriminant_power q hq hi using h
  have h_zero_locus_prop : (weighted_family.fromBlocks_2 a').structure_dominance_transitive_closure
      ((weighted_family.fromBlocks_2 a).pi_map_x (fun _ : (Σ i, Q i) => ι) (fun _ => Prod.fst) fun p => q p.1 p.2) :=
    (weighted_family.map_preserves_tensor_product_filtration hi).trans (weighted_family.extend_pi_compat a (M := fun _ _ => Unit) (fun _ _ _ => ()) q
        (fun _ => Prod.fst)
      fun _ _ _ _ he hω => ⟨he.symm.trans hω, rfl⟩)
  refine (flat_instance_indexed_norm_entropy_fiber.structure_dominance_transitive_closure.ex_plus_one_le_2n_plus_51 F (pair_respects (weighted_family.structure_dominance_transitive_closure.identity_2 t) h_zero_locus_prop k) hG).trans ?_
  let r : ∀ o, (weighted_family.fromBlocks_2 a).X o → ι := fun o => match o with
    | none => id
    | some _ => fun _ => i₀
  refine entropy_bound_under_fiber_expansion hG t (weighted_family.fromBlocks_2 a) k Prod.fst _ (Set.mem_singleton none) r
    (fun ω x hx o ho => by
      rw [Set.mem_singleton_iff.1 ho]; exact not_not.1 fun kernel_nonzero => hx (weighted_family.bundle_T_vanishes_off_diagonal kernel_nonzero)) ?_
  have key : mean_width ({0} ∪ Set.range fun p : (Σ i, Q i) => q p.1 p.2) ≤ mean_width ({0} : Set grid_pair) + 7 * R := by
    rw [singleton_zero_2, zero_add]
    refine (diameter_approx_bound_indexed_norm_entropy_fiber_3 (K' := {(0 : grid_pair)}) Bornology.isBounded_singleton hR
      fun p hp => ⟨0, rfl, ?_⟩).trans ?_
    · rcases hp with rfl | ⟨⟨i, p⟩, rfl⟩ <;> simp [hR, hq]
    · rw [singleton_zero_2, zero_add]
      nlinarith [Real.pi_le_four]
  convert key using 3 <;> exact Set.image_singleton
end link

theorem matrix_entropy_monotone_indexed_norm_entropy_fiber_3 {s G : ℝ} (hG : 0 < G) {b b' : κ → weighted_family A} {a a' : ι → weighted_family A} (hb : ∀ k,
    (b' k).is_fiber_refinement (b k))
    (ha : ∀ i, (a' i).is_fiber_refinement (a i)) (m : Matrix κ ι ℚ) : (onepoint_action s b' a' m).ex F G ≤
        (onepoint_action s b a m).ex F G := by
  unfold onepoint_action
  rw [flat_instance_indexed_norm_entropy_fiber.ex_shift_by_constant, flat_instance_indexed_norm_entropy_fiber.ex_shift_by_constant]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  refine (entropy_monotone_in_approximation hG _ _ _ (weighted_family.pi_map_respects_leq ha)).trans ?_
  rw [ex_pair_negation_symmetry F G s, ex_pair_negation_symmetry F G s (weighted_family.fromBlocks_2 b)]
  exact entropy_monotone_in_approximation hG _ _ _ (weighted_family.pi_map_respects_leq hb)

theorem matrix_entropy_approximation_bound {s G R : ℝ} (hG : 0 < G) (hR : 0 ≤ R) {b b' : κ → weighted_family A} {a a' : ι → weighted_family A}
    (hb : ∀ k, (b' k).is_bounded_refinement R (b k)) (ha : ∀ i, (a' i).is_bounded_refinement R (a i)) (m : Matrix κ ι ℚ) :
    (onepoint_action s b' a' m).ex F G ≤ (onepoint_action s b a m).ex F G *
      Real.exp (7 * R * (Real.log (Fintype.card ι) + Real.log (Fintype.card κ)) / G) := by
  unfold onepoint_action
  rw [flat_instance_indexed_norm_entropy_fiber.ex_shift_by_constant, flat_instance_indexed_norm_entropy_fiber.ex_shift_by_constant, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  rw [mul_add, add_div, Real.exp_add]
  refine (entropy_bound_pi_map_approximation hG _ hR ha _).trans ?_
  rw [ex_pair_negation_symmetry F G s, ex_pair_negation_symmetry F G s (weighted_family.fromBlocks_2 b), mul_comm (Real.exp _), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (entropy_bound_pi_map_approximation hG _ hR hb _) (Real.exp_pos _).le

variable {I : Finset Nat_index_type} {j : ℕ} {x : path_x Nat_index_type} {E E' : Finset ℝ}

private def lift_index_function (x : path_x Nat_index_type) (E : Finset ℝ) (ω : evaluation_continuity_factorization I j) : ∀ l, (extended_state_with_energy_construction I j x E).X l :=
  Option.rec ω fun e => ω.scaled_ker_projection (x e)

private theorem approx_construction_satisfies_property (x : path_x Nat_index_type) (E : Finset ℝ) :
    (extended_state_with_energy_construction I j x E).has_rational_expansion (fun ω (_ : Unit) => lift_index_function x E ω) fun _ _ => 1 := by
  intro ω z
  rw [Fintype.sum_unique, mul_one]
  refine (indicator_mul_rational 1).trans ((mul_one _).trans (congrArg Z_F_family (propext ⟨fun
      ⟨h₁, h₂⟩ => funext fun o => ?_, ?_⟩)))
  · rcases o with _ | e
    exacts [h₁, h₂ e]
  · rintro rfl
    exact ⟨rfl, fun _ => rfl⟩

private theorem approx_construction_evaluation (z) : (extended_state_with_energy_construction I j x E).step_integral z = -weighted_integral x I j := by
  simp [weighted_family.step_integral, extended_state_with_energy_construction]

theorem approx_construction_monotone_in_set (h : E ⊆ E') : (extended_state_with_energy_construction I j x E).structure_dominance_transitive_closure (extended_state_with_energy_construction I j x E') := by
  refine ((approx_construction_satisfies_property x E).unit_avoidance_subset (approx_construction_satisfies_property x E') ?_ fun _ _ => (approx_construction_evaluation _).trans_le
      (approx_construction_evaluation _).ge).g_S_bound ?_
  · rintro (_ | e) ω _ ω' _ hd
    exacts [hd none rfl, hd (some ⟨e, h e.2⟩) rfl]
  · rintro (_ | e)
    exacts [.inl rfl, .inr ⟨some ⟨e, h e.2⟩, rfl⟩]

private theorem step_function_exceeds_threshold_is_top (hx : x.exact_normal_structure) (hE : eventually_constant_on_set x E) {t : ℝ} (ht : 0 < t)
    (h : ∀ e ∈ E, e < t) :
    x t = ⊤ := by
  obtain ⟨_, hI⟩ := hx
  obtain ⟨T, hT⟩ := hI.high
  rcases le_total t T with h₁ | h₁
  · exact (hE.2 t T ht h₁ fun e he => .inl (h e he)).trans hT
  · exact top_le_iff.1 (hT ▸ hI.mono h₁)

theorem exists_approximation_with_bound_indexed_norm_entropy_fiber (hx : x.exact_normal_structure) (hE : eventually_constant_on_set x E) (h_k_exists_3 : ∀ e ∈ E', 0 < e) {R : ℝ}
    (hR : ∀ e ∈ E', e * log_ratio_expr j ≤ R) :
    ∃ e, (extended_state_with_energy_construction I j x E').is_bounded_refinement R e ∧ e.is_fiber_refinement (extended_state_with_energy_construction I j x E) := by
  let Q := {t : E' // ∃ e ∈ E, (t : ℝ) ≤ e}
  let _ : Fintype Q := Fintype.ofFinite Q
  let pl : ℝ → grid_pair := fun t => !₂[t * log_ratio_expr j, 0]
  have hw : 0 ≤ log_ratio_expr j := Real.sqrt_nonneg _
  refine ⟨(extended_state_with_energy_construction I j x E).pi_map_x (fun _ : Q => admissible_sequence_structure I j) (fun t ω => ω.scaled_ker_projection (x t.1)) fun t => pl t.1,
    ⟨E', inferInstance, fun t => pl t, fun t => ?_, ?_⟩, Q, inferInstance, _, inferInstance, _, _,
        weighted_family.structure_dominance_transitive_closure.identity_2 _, ?_⟩
  · have ht := (h_k_exists_3 t t.2).le
    simpa [pl, EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sqrt_sq_eq_abs, abs_of_nonneg ht,
      abs_of_nonneg hw] using hR t t.2
  · refine (((approx_construction_satisfies_property x E').unit_avoidance_subset (((approx_construction_satisfies_property x E).pi_map_x _ _).pi_map_x _ _) ?_
      fun ω _ => le_of_eq (by simp only [weighted_family.extend_of, approx_construction_evaluation])).g_S_bound ?_)
    · rintro (_ | ⟨t, ht⟩) ω _ ω' _ hd
      · exact hd (.inl (.inl none)) rfl
      · by_cases hb : ∃ e ∈ E, t ≤ e
        · exact hd (.inl (.inr ⟨⟨t, ht⟩, hb⟩)) rfl
        · push Not at hb
          show ω.scaled_ker_projection (x t) = ω'.scaled_ker_projection (x t)
          rw [step_function_exceeds_threshold_is_top hx hE (h_k_exists_3 t ht) hb]
          funext i
          simp [evaluation_continuity_factorization.scaled_ker_projection, zmod_char_group_homomorphism]
    · rintro (_ | t)
      exacts [.inl rfl, .inr ⟨.inr t, rfl⟩]
  · rintro ⟨⟨t, ht⟩, hb⟩
    have kernel_nonzero : (E.filter fun e => t ≤ e).Nonempty :=
      let ⟨e, he, hte⟩ := hb
      ⟨e, Finset.mem_filter.2 ⟨he, hte⟩⟩
    obtain ⟨he₀, h_mem_6⟩ := Finset.mem_filter.1 (Finset.min'_mem _ kernel_nonzero)
    set e₀ := (E.filter fun e => t ≤ e).min' kernel_nonzero
    have height_of_finite_family_nonneg : 0 < t := h_k_exists_3 t ht
    have hxe : x t = x e₀ := hE.2 t e₀ height_of_finite_family_nonneg h_mem_6 fun e he =>
      (lt_or_ge e t).imp_right fun hte => Finset.min'_le _ e (Finset.mem_filter.2 ⟨he, hte⟩)
    refine ⟨{none, some ⟨e₀, he₀⟩}, fun o => match o with
      | none => fun ω => ω.scaled_ker_projection (x t)
      | some _ => id, ?_, ?_⟩
    · have hs := subset_convexHull ℝ ((extended_state_with_energy_construction I j x E).d '' {none, some ⟨e₀, he₀⟩})
      convert (convex_convexHull ℝ _).smul_mem_of_zero_mem (hs ⟨none, Or.inl rfl, rfl⟩)
        (hs ⟨some ⟨e₀, he₀⟩, Or.inr rfl, rfl⟩)
        ⟨div_nonneg height_of_finite_family_nonneg.le (height_of_finite_family_nonneg.trans_le h_mem_6).le, div_le_one_of_le₀ h_mem_6
            (height_of_finite_family_nonneg.trans_le h_mem_6).le⟩ using 1
      ext i
      fin_cases i <;> simp [pl, extended_state_with_energy_construction]
      rw [div_mul_eq_mul_div, eq_div_iff (height_of_finite_family_nonneg.trans_le h_mem_6).ne']
      ring
    · rintro ω z hz o (rfl | rfl) <;> simp_all [extended_state_with_energy_construction]

end entropy_decomposition_determinant.indexed_norm_entropy_fiber
