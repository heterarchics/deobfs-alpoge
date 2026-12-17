module

public import Proofs.flat_valuation_support

@[expose] public section

open Finset
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.setoid_quotient_action
open Flat (eval_subst_valuation)
variable {Ω P P' : Type} [Fintype Ω] [Fintype P] [DecidableEq P] [Fintype P'] [DecidableEq P']
  {Z W : P → Type} {Z' : P' → Type}

open Classical in
def germ_weighted_count (w : Ω → ℚ) (f : ∀ p, Ω → Z p) (z : ∀ p, Z p) : ℚ := ∑ x, if ∀ p, z p = f p x then w x else 0

theorem ite_congr_of_iff_setoid_quotient_action {α : Type} {p q : Prop} {_ : Decidable p} {_ : Decidable q} (h : p ↔ q) {a b : α} :
    ite p a b = ite q a b := if_congr h rfl rfl

open Classical in
theorem germ_weighted_count_fiber_decomposition [∀ p, Fintype (Z p)] (w : Ω → ℚ) (f : ∀ p, Ω → Z p) (R : ∀ p, W p → Ω → Prop)
    (hR : ∀ p z x x', f p x = f p x' → R p z x → R p z x') {S : (∀ p, W p) → ℚ}
    (hS : ∀ z, S z = ∑ x, if ∀ p, R p (z p) x then w x else 0) : approximation_data_structure_inner_product_convergence S (germ_weighted_count w f) := by
  refine ⟨fun p z b => if ∃ x, f p x = b ∧ R p z x then 1 else 0, fun z => ?_⟩
  simp only [hS, tensor_contraction, germ_weighted_count, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_eq_single fun p => f p x]
  · have key : ∀ p, (∃ x', f p x' = f p x ∧ R p (z p) x') ↔ R p (z p) x :=
      fun p => ⟨fun ⟨x', h, h'⟩ => hR p _ x' x h h', fun h => ⟨x, rfl, h⟩⟩
    simp [key, Fintype.prod_boole]
  · intro b _ hb
    rw [ite_eq_right fun h => hb (funext h), mul_zero]
  · simp

omit [DecidableEq P] in
theorem germ_weighted_count_nonzero_implies_fiber_nonempty {w : Ω → ℚ} {f : ∀ p, Ω → Z p} {z : ∀ p, Z p} (h : germ_weighted_count w f z ≠ 0) :
    ∃ x, ∀ p, z p = f p x := by
  obtain ⟨x, -, hx⟩ := exists_ne_zero_of_sum_ne_zero h
  exact ⟨x, by_contra fun h' => hx (ite_eq_right h')⟩

omit [DecidableEq P] in
theorem germ_weighted_count_nonzero {w : Ω → ℚ} {f : ∀ p, Ω → Z p} (hw : w ≠ 0) (hf : ∀ x x', (∀ p, f p x = f p x') → x = x') :
    germ_weighted_count w f ≠ 0 := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hw
  refine Function.ne_iff.2 ⟨fun p => f p x, ?_⟩
  rw [germ_weighted_count, sum_eq_single x]
  · simpa using hx
  · exact fun x' _ h => ite_eq_right fun h' => h (hf x x' h').symm
  · simp

theorem germ_weighted_count_monotone {Q : Type} (F : valuation_class_entropy_decomposition_determinant_2 Q) [Nonempty P] [∀ p, Fintype (Z p)] [∀ p, Fintype (Z' p)] (w : Ω → ℚ)
    (f : ∀ p, Ω → Z p) (f' : ∀ p, Ω → Z' p) (y : P → Q) (y' : P' → Q)
    (h : ∀ p', (∀ x x', f' p' x = f' p' x') ∨ ∃ p, y p = y' p' ∧ ∀ x x', f p x = f p x' → f' p' x = f' p' x') :
    F.val (mk_valuation_data_entropy_decomposition_determinant (germ_weighted_count w f') y') ≤ F.val (mk_valuation_data_entropy_decomposition_determinant (germ_weighted_count w f) y) := by
  classical
  have h' : ∀ p', ∃ p, (∀ x x', f p x = f p x' → f' p' x = f' p' x') ∧
      ((∀ x x', f' p' x = f' p' x') ∨ y p = y' p') := fun p' => by
    rcases h p' with hc | ⟨p, hp, hr⟩
    exacts [⟨Classical.arbitrary P, fun x x' _ => hc x x', .inl hc⟩, ⟨p, hr, .inr hp⟩]
  choose π chi_exists pos_log_bound using h'
  have merge : F.val (mk_valuation_data_entropy_decomposition_determinant (germ_weighted_count w f') (y ∘ π)) ≤ F.val (mk_valuation_data_entropy_decomposition_determinant (germ_weighted_count w f) y) := by
    rw [← F.push']
    refine F.residue_map_abbrev (germ_weighted_count_fiber_decomposition w f (fun p (z : ∀ p', Z' p') x => ∀ p', π p' = p → z p' = f' p' x) ?_ fun z => ?_) y
    · rintro p z x x' hx hz p' rfl
      exact (hz p' rfl).trans (chi_exists p' x x' hx)
    · refine sum_congr rfl fun x _ => ite_congr_of_iff_setoid_quotient_action ⟨?_, fun hz p' => hz _ p' rfl⟩
      rintro hz p p' rfl
      exact hz p'
  have move := F.multi_move_bound (germ_weighted_count w f') (y ∘ π) y' (fun p' => univ.image (f' p')) fun z hz p' => by
    obtain ⟨x, hx⟩ := germ_weighted_count_nonzero_implies_fiber_nonempty hz
    exact mem_image.2 ⟨x, mem_univ _, (hx p').symm⟩
  rw [sum_eq_zero, add_zero] at move
  · exact move.trans merge
  intro p' _
  rcases pos_log_bound p' with hc | hp
  · have hcard : #(univ.image (f' p')) ≤ 1 := card_le_one.2 (by simpa using hc)
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hcard with h0 | h0 <;> simp [h0]
  · rw [Function.comp, hp, F.d_self_eq_zero, mul_zero]

scoped instance quotient_setoid_fintype (s : Setoid Ω) : Fintype (Quotient s) := Fintype.ofFinite _

def function_from_p (s : Setoid Ω) : ℝ := Real.log (Nat.card (Quotient s))

def flat_evaluation (G : Flat) (w : Ω → ℚ) (y : P → euclidean_plane) (κ : P → Setoid Ω) : ℝ :=
  G.val (mk_valuation_data_entropy_decomposition_determinant (germ_weighted_count w fun p => Quotient.mk (κ p)) y)

def setoid_refine_at (κ : P → Setoid Ω) (N : Finset P) (σ : Setoid Ω) (p : P) : Setoid Ω := if p ∈ N then κ p ⊓ σ else κ p

def atom_2 (y : P → euclidean_plane) (S : Finset P) : ℝ := mean_width (y '' S)

omit [Fintype Ω] in
theorem log_card_quotient_nonneg (s : Setoid Ω) : 0 ≤ function_from_p s := Real.log_natCast_nonneg _

theorem log_card_quotient_anti_mono {s s' : Setoid Ω} (h : s ≤ s') : function_from_p s' ≤ function_from_p s := by
  have hle : Nat.card (Quotient s') ≤ Nat.card (Quotient s) :=
    Nat.card_le_card_of_surjective (Quotient.map id h) fun a => Quotient.inductionOn a fun x => ⟨⟦x⟧, rfl⟩
  rcases Nat.eq_zero_or_pos (Nat.card (Quotient s')) with h0 | h0
  · rw [function_from_p, h0, Nat.cast_zero, Real.log_zero]
    exact log_card_quotient_nonneg s
  · exact Real.log_le_log (by exact_mod_cast h0) (by exact_mod_cast hle)

omit [Fintype Ω] [Fintype P] in
theorem setoid_refine_at_mem (κ : P → Setoid Ω) {N : Finset P} (σ : Setoid Ω) {p : P} (h : p ∈ N) :
    setoid_refine_at κ N σ p = κ p ⊓ σ := ite_eq_left h

omit [Fintype Ω] [Fintype P] in
theorem setoid_refine_at_not_mem (κ : P → Setoid Ω) {N : Finset P} (σ : Setoid Ω) {p : P} (h : p ∉ N) :
    setoid_refine_at κ N σ p = κ p := ite_eq_right h

omit [Fintype Ω] [Fintype P] in
theorem setoid_refine_at_le (κ : P → Setoid Ω) (N : Finset P) (σ : Setoid Ω) (p : P) : setoid_refine_at κ N σ p ≤ κ p := by
  unfold setoid_refine_at
  split_ifs
  exacts [inf_le_left, le_rfl]

omit [Fintype Ω] [Fintype P] in
theorem setoid_refine_at_greatest {κ : P → Setoid Ω} {N : Finset P} {σ s : Setoid Ω} {p : P} (h : s ≤ κ p) (h' : p ∈ N → s ≤ σ) :
    s ≤ setoid_refine_at κ N σ p := by
  unfold setoid_refine_at
  split_ifs with hp
  exacts [le_inf h (h' hp), h]

omit [Fintype Ω] [Fintype P] in
theorem setoid_refine_at_empty (κ : P → Setoid Ω) (σ : Setoid Ω) : setoid_refine_at κ ∅ σ = κ := by
  funext p
  simp [setoid_refine_at]

omit [Fintype Ω] [Fintype P] in
theorem setoid_refine_at_insert (κ : P → Setoid Ω) (N : Finset P) (q : P) (σ : Setoid Ω) :
    setoid_refine_at κ (insert q N) σ = setoid_refine_at (setoid_refine_at κ N σ) {q} σ := by
  funext p
  by_cases hq : p = q <;> by_cases hN : p ∈ N <;> simp_all [setoid_refine_at]

omit [Fintype P] [DecidableEq P] in
theorem diameter_of_image_eq_subtype (y : P → euclidean_plane) (S : Finset P) : (eval_subst_valuation fun v : S => y v) = atom_2 y S := by
  rw [schmidt_bound_equals_mean_width_of_range, atom_2, Set.image_eq_range]
  rfl

omit [Fintype P] [DecidableEq P] [DecidableEq P'] in
theorem diameter_le_of_in_convex_hull {y : P → euclidean_plane} {S : Finset P} {y' : P' → euclidean_plane} (h : ∀ p ∈ S, y p ∈ convexHull ℝ (Set.range y')) :
    atom_2 y S ≤ eval_subst_valuation y' :=
  diameter_of_image_eq_subtype y S ▸ convex_hull_monotone_indexed_norm_entropy_fiber_2 _ _ fun p => h p p.2

omit [Fintype P] [DecidableEq P] [DecidableEq P'] in
theorem diameter_le_of_range_subset {y : P → euclidean_plane} {S : Finset P} {y' : P' → euclidean_plane} (h : ∀ i, ∃ p ∈ S, y p = y' i) : eval_subst_valuation y' ≤ atom_2 y S :=
  diameter_of_image_eq_subtype y S ▸ convex_hull_monotone_indexed_norm_entropy_fiber_2 _ _ fun i =>
    let ⟨p, hp, e⟩ := h i
    subset_convexHull ℝ _ ⟨⟨p, hp⟩, e⟩

variable (G : Flat) (w : Ω → ℚ)

theorem flat_evaluation_anti_mono [Nonempty P] {y : P → euclidean_plane} {y' : P' → euclidean_plane} {κ : P → Setoid Ω} {κ' : P' → Setoid Ω}
    (h : ∀ p', κ' p' = ⊤ ∨ ∃ p, y p = y' p' ∧ κ p ≤ κ' p') : flat_evaluation G w y' κ' ≤ flat_evaluation G w y κ := by
  refine germ_weighted_count_monotone G.tovaluation_class_entropy_decomposition_determinant_2 w _ _ y y' fun p' => (h p').imp (fun h0 x x' => Quotient.sound ?_) ?_
  · rw [h0]; trivial
  · rintro ⟨p, hp, hle⟩
    exact ⟨p, hp, fun x x' hx => Quotient.sound (hle (Quotient.exact hx))⟩

theorem weight_monotone_in_setoid [Nonempty P] (y : P → euclidean_plane) {κ κ' : P → Setoid Ω} (h : ∀ p, κ p ≤ κ' p) :
    flat_evaluation G w y κ' ≤ flat_evaluation G w y κ :=
  flat_evaluation_anti_mono G w fun p => .inr ⟨p, rfl, h p⟩

theorem weight_eq_ker_computation [Nonempty P] [∀ p, Fintype (Z p)] (f : ∀ p, Ω → Z p) (y : P → euclidean_plane) :
    G.val (mk_valuation_data_entropy_decomposition_determinant (germ_weighted_count w f) y) = flat_evaluation G w y fun p => Setoid.ker (f p) :=
  le_antisymm (germ_weighted_count_monotone G.tovaluation_class_entropy_decomposition_determinant_2 w _ _ y y fun p => .inr ⟨p, rfl, fun _ _ h => Quotient.exact h⟩)
    (germ_weighted_count_monotone G.tovaluation_class_entropy_decomposition_determinant_2 w _ _ y y fun p => .inr ⟨p, rfl, fun _ _ h => Quotient.sound h⟩)

theorem weight_nonpositive_trivial_setoid (y : P → euclidean_plane) {κ : P → Setoid Ω} (u : P) (h : ∀ p ≠ u, κ p = ⊤) : flat_evaluation G w y κ ≤ 0 := by
  have h1 : flat_evaluation G w y κ ≤ flat_evaluation G w (fun _ : Unit => y u) fun _ => κ u := flat_evaluation_anti_mono G w fun p => by
    by_cases hp : p = u
    exacts [.inr ⟨(), by rw [hp], by rw [hp]⟩, .inl (h p hp)]
  exact h1.trans (G.main_conclusion_from_eleven_hypotheses_integral_section_main _ _ fun _ _ => rfl).le

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.setoid_quotient_action
