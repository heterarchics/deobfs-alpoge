module

public import Proofs.flat_function_support

@[expose] public section

open Finset
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.setoid_quotient_action
open Flat (eval_subst_valuation)
variable {Ω P P' : Type} [Fintype Ω] [Fintype P] [DecidableEq P] [Fintype P'] [DecidableEq P']
  {Z W : P → Type} {Z' : P' → Type}

open Classical in
def fiber_weight_sum (w : Ω → ℚ) (f : ∀ p, Ω → Z p) (z : ∀ p, Z p) : ℚ :=
  ∑ x, if ∀ p, z p = f p x then w x else 0

theorem ite_congruence {α : Type} {p q : Prop} {_ : Decidable p} {_ : Decidable q} (h : p ↔ q) {a b : α} :
    ite p a b = ite q a b :=
  if_congr h rfl rfl

open Classical in
theorem fiber_weight_satisfies_partition_property [∀ p, Fintype (Z p)] (w : Ω → ℚ) (f : ∀ p, Ω → Z p) (R : ∀ p, W p → Ω → Prop)
    (hR : ∀ p z x x', f p x = f p x' → R p z x → R p z x') {S : (∀ p, W p) → ℚ}
    (hS : ∀ z, S z = ∑ x, if ∀ p, R p (z p) x then w x else 0) : approximation_data_structure_inner_product_convergence S (fiber_weight_sum w f) := by
  classical
  refine ⟨fun p z b => if ∃ x, f p x = b ∧ R p z x then 1 else 0, fun z => ?_⟩
  simp only [hS, factor_sum_product, fiber_weight_sum, mul_sum, mul_ite, mul_zero]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_eq_single (fun p => f p x) (fun b _ hb => if_neg fun e => hb (funext e)) (by simp)]
  simp only [Fintype.prod_boole, ite_mul, one_mul, zero_mul, eq_self_iff_true, implies_true,
    ↓reduceIte]
  exact ite_congruence (forall_congr' fun p =>
    ⟨fun hp => ⟨x, rfl, hp⟩, fun ⟨x', e, hp⟩ => hR p _ x' x e hp⟩)

omit [DecidableEq P] in
theorem nonzero_fiber_weight_implies_nonempty_fiber {w : Ω → ℚ} {f : ∀ p, Ω → Z p} {z : ∀ p, Z p} (h : fiber_weight_sum w f z ≠ 0) :
    ∃ x, ∀ p, z p = f p x := by
  unfold fiber_weight_sum at h
  obtain ⟨x, -, hx⟩ := exists_ne_zero_of_sum_ne_zero h
  exact ⟨x, by_contra fun hc => hx (if_neg hc)⟩

omit [DecidableEq P] in
theorem injective_fiber_weight_nonzero {w : Ω → ℚ} {f : ∀ p, Ω → Z p} (hw : w ≠ 0)
    (hf : ∀ x x', (∀ p, f p x = f p x') → x = x') :
    fiber_weight_sum w f ≠ 0 := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hw
  intro H
  have h := congrFun H fun p => f p x
  rw [fiber_weight_sum, sum_eq_single x (fun b _ hb => if_neg fun e => hb (hf x b e).symm) (by simp)] at h
  exact hx (by simpa using h)

theorem monotonicity_under_index_map {Q : Type} (F : valuation_class_entropy_decomposition_determinant_3 Q) [Nonempty P] [∀ p, Fintype (Z p)] [∀ p, Fintype (Z' p)]
    (w : Ω → ℚ) (f : ∀ p, Ω → Z p) (f' : ∀ p, Ω → Z' p) (y : P → Q) (y' : P' → Q)
    (h : ∀ p', (∀ x x', f' p' x = f' p' x') ∨
      ∃ p, y p = y' p' ∧ ∀ x x', f p x = f p x' → f' p' x = f' p' x') :
    F.val (mk_problem_instance (fiber_weight_sum w f') y') ≤ F.val (mk_problem_instance (fiber_weight_sum w f) y) := by
  classical
  have hπ : ∀ p', ∃ p, (∀ x x', f' p' x = f' p' x') ∨
      (y p = y' p' ∧ ∀ x x', f p x = f p x' → f' p' x = f' p' x') := fun p' =>
    (h p').elim (fun hc => ⟨Classical.arbitrary P, Or.inl hc⟩)
      fun ⟨p, hp⟩ => ⟨p, Or.inr hp⟩
  choose π hπ using hπ
  have h1 : F.val (mk_problem_instance (fiber_weight_sum w f') (y ∘ π)) ≤ F.val (mk_problem_instance (fiber_weight_sum w f) y) := by
    rw [← F.push' π]
    refine F.lift_to_power (fiber_weight_satisfies_partition_property w f (fun p (z : ∀ p', Z' p') x => ∀ p', π p' = p → z p' = f' p' x)
      ?_ fun z => ?_) y
    · rintro p z x x' hx hz p' rfl
      exact (hz p' rfl).trans ((hπ p').elim (fun hc => hc x x') fun hk => hk.2 x x' hx)
    · simp only [entropy_decomposition_determinant.push, fiber_weight_sum]
      exact sum_congr rfl fun x _ => ite_congruence
        ⟨fun H _ p' hp => hp ▸ H p', fun H p' => H _ p' rfl⟩
  have h2 := F.multi_vertex_update_bound (fiber_weight_sum w f') (y ∘ π) y' (fun p' => univ.image (f' p')) fun z hz p' =>
    (nonzero_fiber_weight_implies_nonempty_fiber hz).elim fun x hx => mem_image.2 ⟨x, mem_univ _, (hx p').symm⟩
  refine h2.trans ((add_le_add h1 (sum_nonpos fun p' _ => ?_)).trans_eq (add_zero _))
  rcases hπ p' with hc | ⟨hy, -⟩
  · obtain h0 | h0 :=
      Nat.le_one_iff_eq_zero_or_eq_one.1
        ((card_le_one (s := univ.image (f' p'))).2 (by simpa using hc))
    all_goals simp [h0]
  · simp [hy, F.distance_self_zero_cone_color_count]

scoped instance quotient_setoid_fintype (s : Setoid Ω) : Fintype (Quotient s) := Fintype.ofFinite _

def function_from_p (s : Setoid Ω) : ℝ := Real.log (Nat.card (Quotient s))

def flat_evaluation (G : Flat) (w : Ω → ℚ) (y : P → euclidean_plane) (κ : P → Setoid Ω) : ℝ :=
  G.val (mk_problem_instance (fiber_weight_sum w fun p => Quotient.mk (κ p)) y)

def meet_respects_action (κ : P → Setoid Ω) (N : Finset P) (σ : Setoid Ω) (p : P) : Setoid Ω :=
  if p ∈ N then κ p ⊓ σ else κ p

def lub_value (y : P → euclidean_plane) (S : Finset P) : ℝ := mean_width (y '' S)

theorem bit_function_antitone_in_setoid_order {s s' : Setoid Ω} (h : s ≤ s') : function_from_p s' ≤ function_from_p s := by
  have hc : Nat.card (Quotient s') ≤ Nat.card (Quotient s) :=
    Nat.card_le_card_of_surjective
      (Quotient.lift (Quotient.mk s') fun _ _ e => Quotient.sound (h e))
        fun q => Quotient.inductionOn q fun a => ⟨Quotient.mk s a, rfl⟩
  unfold function_from_p
  rcases (Nat.card (Quotient s')).eq_zero_or_pos with h0 | h0
  · rw [h0, Nat.cast_zero, Real.log_zero]
    exact Real.log_natCast_nonneg _
  · exact Real.log_le_log (by exact_mod_cast h0) (by exact_mod_cast hc)

omit [Fintype Ω] [Fintype P] in
theorem meet_refine_on_finset_mem (κ : P → Setoid Ω) {N : Finset P} (σ : Setoid Ω) {p : P} (h : p ∈ N) :
    meet_respects_action κ N σ p = κ p ⊓ σ :=
  if_pos h

omit [Fintype Ω] [Fintype P] in
theorem meet_refine_on_finset_not_mem (κ : P → Setoid Ω) {N : Finset P} (σ : Setoid Ω) {p : P} (h : p ∉ N) :
    meet_respects_action κ N σ p = κ p :=
  if_neg h

omit [Fintype Ω] [Fintype P] in
theorem meet_refine_le_original (κ : P → Setoid Ω) (N : Finset P) (σ : Setoid Ω) (p : P) :
    meet_respects_action κ N σ p ≤ κ p := by
  unfold meet_respects_action
  split_ifs <;> simp

omit [Fintype Ω] [Fintype P] in
theorem le_meet_refine_greatest {κ : P → Setoid Ω} {N : Finset P} {σ s : Setoid Ω} {p : P} (h : s ≤ κ p)
    (h' : p ∈ N → s ≤ σ) :
    s ≤ meet_respects_action κ N σ p := by
  unfold meet_respects_action
  split_ifs with hp
  exacts [le_inf h (h' hp), h]

omit [Fintype Ω] [Fintype P] in
theorem meet_refine_empty_finset (κ : P → Setoid Ω) (σ : Setoid Ω) : meet_respects_action κ ∅ σ = κ :=
  funext fun p => meet_refine_on_finset_not_mem κ σ (notMem_empty p)

omit [Fintype Ω] [Fintype P] in
theorem meet_refine_insert_decompose (κ : P → Setoid Ω) (N : Finset P) (q : P) (σ : Setoid Ω) :
    meet_respects_action κ (insert q N) σ = meet_respects_action (meet_respects_action κ N σ) {q} σ := by
  funext p
  unfold meet_respects_action
  split_ifs <;> simp_all [inf_assoc]

omit [Fintype P] [DecidableEq P] in
theorem diameter_of_image_eq_subtype (y : P → euclidean_plane) (S : Finset P) : (eval_subst_valuation fun v : S => y v) = lub_value y S := by
  rw [eq_range, lub_value, Set.image_eq_range]
  rfl

omit [Fintype P] [DecidableEq P] [DecidableEq P'] in
theorem convex_hull_bound {y : P → euclidean_plane} {S : Finset P} {y' : P' → euclidean_plane}
    (h : ∀ p ∈ S, y p ∈ convexHull ℝ (Set.range y')) :
    lub_value y S ≤ eval_subst_valuation y' := by
  rw [← diameter_of_image_eq_subtype]
  exact convex_hull_monotone_indexed_norm_entropy_fiber_3 _ _ fun v => h v v.2

omit [Fintype P] [DecidableEq P] [DecidableEq P'] in
theorem range_covering_bound {y : P → euclidean_plane} {S : Finset P} {y' : P' → euclidean_plane} (h : ∀ i, ∃ p ∈ S, y p = y' i) :
    eval_subst_valuation y' ≤ lub_value y S := by
  rw [← diameter_of_image_eq_subtype]
  refine convex_hull_monotone_indexed_norm_entropy_fiber_3 _ _ fun i => subset_convexHull ℝ _ ?_
  obtain ⟨p, hp, e⟩ := h i
  exact ⟨⟨p, hp⟩, e⟩

variable (G : Flat) (w : Ω → ℚ)

theorem monotone_under_setoid_refinement [Nonempty P] {y : P → euclidean_plane} {y' : P' → euclidean_plane} {κ : P → Setoid Ω}
    {κ' : P' → Setoid Ω}
    (h : ∀ p', κ' p' = ⊤ ∨ ∃ p, y p = y' p' ∧ κ p ≤ κ' p') : flat_evaluation G w y' κ' ≤ flat_evaluation G w y κ := by
  refine monotonicity_under_index_map G.tovaluation_class_entropy_decomposition_determinant_3 w _ _ y y' fun p' => (h p').imp (fun hp x x' => ?_) fun ⟨p, hy, hk⟩ =>
      ⟨p, hy, fun x x' e => Quotient.sound (hk (Quotient.exact e))⟩
  beta_reduce
  rw [hp]
  exact Quotient.sound trivial

theorem antitone_in_setoid_family [Nonempty P] (y : P → euclidean_plane) {κ κ' : P → Setoid Ω} (h : ∀ p, κ p ≤ κ' p) :
    flat_evaluation G w y κ' ≤ flat_evaluation G w y κ :=
  monotone_under_setoid_refinement G w fun p => Or.inr ⟨p, rfl, h p⟩

theorem functional_equals_kernel_setoid [Nonempty P] [∀ p, Fintype (Z p)] (f : ∀ p, Ω → Z p) (y : P → euclidean_plane) :
    G.val (mk_problem_instance (fiber_weight_sum w f) y) = flat_evaluation G w y fun p => Setoid.ker (f p) :=
  le_antisymm
    (monotonicity_under_index_map G.tovaluation_class_entropy_decomposition_determinant_3 w _ f y y fun p => Or.inr ⟨p, rfl, fun _ _ e => Quotient.exact e⟩)
    (monotonicity_under_index_map G.tovaluation_class_entropy_decomposition_determinant_3 w f _ y y fun p => Or.inr ⟨p, rfl, fun _ _ e => Quotient.sound e⟩)

theorem trivial_setoid_bound (y : P → euclidean_plane) {κ : P → Setoid Ω} (u : P) (h : ∀ p ≠ u, κ p = ⊤) :
    flat_evaluation G w y κ ≤ 0 := by
  refine (monotone_under_setoid_refinement G w (y := fun _ : Unit => y u) (κ := fun _ => κ u) fun p => ?_).trans_eq
    (G.main_conclusion_from_eleven_hypotheses_integral_section_main _ _ fun _ _ => rfl)
  rcases eq_or_ne p u with rfl | hp
  exacts [Or.inr ⟨(), rfl, le_rfl⟩, Or.inl (h p hp)]

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.setoid_quotient_action
