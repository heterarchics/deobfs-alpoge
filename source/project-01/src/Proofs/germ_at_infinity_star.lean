import Proofs.unbounded_integral_degree
import Proofs.padic_valuation_extension

namespace number_field_discriminant_height_bounds.valuation_subring_extension_properties

open Polynomial Filter

variable {Ω : Type} [Field Ω] {P O : Set Ω}

abbrev ultraproduct_structure_polynomial_tools (Ω : Type) := Germ (hyperfilter ℕ : Filter ℕ) Ω

def star (P : Set Ω) : Set (ultraproduct_structure_polynomial_tools Ω) := {x | x.LiftPred (· ∈ P)}

theorem eval_commutes_with_germ (w : ℕ → ℕ → Ω) (t : expr_x) :
    (t.eval fun i => (w i : ultraproduct_structure_polynomial_tools Ω)) = ((fun m => t.eval fun i => w i m : ℕ → Ω) : ultraproduct_structure_polynomial_tools Ω) := by
  induction t with
  | var i => rfl
  | nat n => rfl
  | add a b h h' => rw [expr_x.eval, h, h']; rfl
  | mul a b h h' => rw [expr_x.eval, h, h']; rfl
  | neg a h => rw [expr_x.eval, h]; rfl
  | inv a h => rw [expr_x.eval, h]; rfl

omit [Field Ω] in
theorem casesOn_commutes_with_germ (x : ℕ → Ω) (w : ℕ → ℕ → Ω) :
    (fun i => Nat.casesOn i (x : ultraproduct_structure_polynomial_tools Ω) fun i => (w i : ultraproduct_structure_polynomial_tools Ω) : ℕ → ultraproduct_structure_polynomial_tools Ω) =
      fun i => ((fun m => (Nat.casesOn i (x m) fun i => w i m : Ω) : ℕ → Ω) : ultraproduct_structure_polynomial_tools Ω) :=
  funext fun i => by cases i <;> rfl

theorem germ_forall_swap (φ : arith_formula) (w : ℕ → ℕ → Ω) : (φ.representable (star P) (star O) fun i => (w i : ultraproduct_structure_polynomial_tools Ω)) ↔
    ∀ᶠ m in hyperfilter ℕ, φ.representable P O fun i => w i m := by
  induction φ generalizing w with
  | eq a b => rw [arith_formula.representable, eval_commutes_with_germ, eval_commutes_with_germ]; exact Germ.coe_eq
  | base a => rw [arith_formula.representable, eval_commutes_with_germ]; rfl
  | int a => rw [arith_formula.representable, eval_commutes_with_germ]; rfl
  | not φ ih => exact (not_congr (ih w)).trans Ultrafilter.eventually_not.symm
  | and φ ψ ih ih' => exact (and_congr (ih w) (ih' w)).trans eventually_and.symm
  | multi_poly_index_map l φ ih => exact ih _
  | ex φ ih =>
    constructor
    · rintro ⟨x, hx⟩
      induction x using Germ.inductionOn with | h x => ?_
      rw [casesOn_commutes_with_germ, ih] at hx
      exact hx.mono fun m k => ⟨_, k⟩
    · intro h
      obtain ⟨x, hx⟩ := Eventually.choice h
      exact ⟨x, by rwa [casesOn_commutes_with_germ, ih]⟩

omit [Field Ω] in
theorem Lp_has_measurable_rep (v : ℕ → ultraproduct_structure_polynomial_tools Ω) : ∃ w : ℕ → ℕ → Ω, v = fun i => (w i : ultraproduct_structure_polynomial_tools Ω) := by
  choose w hw using fun i => Quotient.exists_rep (v i)
  exact ⟨w, funext fun i => (hw i).symm⟩

theorem star_preserves_property_valuation_subring_extension_properties_2 {p : ℕ} (h : entropy_axioms_full p P O) : entropy_axioms_full p (star P) (star O) := by
  obtain ⟨φ, -, k⟩ := periodicity_transfer_across_rings_applied
  refine extension_property_iff_pseudo_cauchy.1 fun n v => ?_
  obtain ⟨w, rfl⟩ := Lp_has_measurable_rep v
  rw [k, germ_forall_swap]
  exact Eventually.of_forall fun m => (k ..).1 (extension_property_iff_pseudo_cauchy.2 h n _)

def is_liftable_property (S : ultraproduct_structure_polynomial_tools Ω → Prop) : Prop :=
  ∃ T : ℕ → Ω → Prop, ∀ x : ℕ → Ω, S x ↔ ∀ᶠ m in hyperfilter ℕ, T m (x m)

theorem ideal_membership_via_germs {R : ∀ (Ω : Type) [Field Ω], Set Ω → Set Ω → Ω → (ℕ → Ω) → Prop}
    (h : inductive_step_property_height_bounds fun (_ : ℕ) Ω _ P O v => R Ω P O (v 0) fun i => v (i + 1)) (v : ℕ → ultraproduct_structure_polynomial_tools Ω) :
    is_liftable_property fun x => R _ (star P) (star O) x v := by
  obtain ⟨φ, -, k⟩ := h
  obtain ⟨w, rfl⟩ := Lp_has_measurable_rep v
  refine ⟨fun m y => (φ 0).representable P O fun i => Nat.casesOn i y fun i => w i m, fun x => ?_⟩
  rw [← germ_forall_swap, ← casesOn_commutes_with_germ, ← k]
  rfl

theorem countable_intersection_nonempty {S : ℕ → ultraproduct_structure_polynomial_tools Ω → Prop} (hS : ∀ i, is_liftable_property (S i))
    (h : ∀ k, ∃ x, ∀ i < k, S i x) : ∃ x, ∀ i, S i x := by
  classical
  choose T hT using hS
  have h1 : ∀ k, ∀ᶠ m in hyperfilter ℕ, ∃ y, ∀ i < k, T i m y := fun k => by
    obtain ⟨x, hx⟩ := h k
    induction x using Germ.inductionOn with | h x => ?_
    exact ((eventually_all_finite (Set.finite_lt_nat k)).2 fun i hi => (hT i x).1 (hx i hi)).mono
      fun m e => ⟨_, e⟩
  choose y hy using fun m => Nat.findGreatest_spec (P := fun k => ∃ y, ∀ i < k, T i m y)
    m.zero_le ⟨0, by simp⟩
  exact ⟨y, fun i => (hT i y).2 (((h1 (i + 1)).and
    ((eventually_ge_atTop (i + 1)).filter_mono Nat.hyperfilter_le_atTop)).mono
      fun m e => hy m i (Nat.le_findGreatest e.2 e.1))⟩

def weight_partition (N n : ℕ) (Ω : Type) [Field Ω] (P O : Set Ω) (x : Ω) (v : ℕ → Ω) : Prop :=
  x ∈ P ∧ (¬ ∃ a ∈ O, a * ∑ i ∈ Finset.range N, v (3 * i) * x ^ i =
    ∑ i ∈ Finset.range N, v (3 * i + 1) * x ^ i) ∧ ∃ y ∈ P, y ^ n = v 2 * x

theorem valuation_inequality_characterization (P : Subfield Ω) (O : ValuationSubring P) (g h : P[X]) (n : ℕ) (c : P) :
    ∃ N v, ∀ x : P, weight_partition N n Ω P (Subtype.val '' (O : Set P)) x v ↔
      O.valuation (g.eval x) < O.valuation (h.eval x) ∧ ∃ y, y ^ n = c * x := by
  refine ⟨g.natDegree + h.natDegree + 1, fun i =>
    if i % 3 = 0 then g.coeff (i / 3) else if i % 3 = 1 then h.coeff (i / 3) else c, fun x => ?_⟩
  have e : ∀ i, (3 * i + 1) / 3 = i := fun i => by omega
  rw [eval_eq_sum_range' (p := g) (n := g.natDegree + h.natDegree + 1) (by omega),
    eval_eq_sum_range' (p := h) (n := g.natDegree + h.natDegree + 1) (by omega), ← not_le,
    O.valuation_le_iff]
  refine (and_iff_right x.2).trans (and_congr (not_congr ?_) ?_)
  · exact ⟨fun ⟨_, ⟨a, a1, rfl⟩, k⟩ => ⟨⟨a, a1⟩, Subtype.ext (by simpa [e] using k)⟩,
      fun ⟨a, k⟩ => ⟨_, ⟨a, a.2, rfl⟩, by simpa [e] using congrArg Subtype.val k⟩⟩
  · exact ⟨fun ⟨y, parameter_y_at_least_one, k⟩ => ⟨⟨y, parameter_y_at_least_one⟩, Subtype.ext k⟩, fun ⟨y, k⟩ => ⟨y, y.2, congrArg Subtype.val k⟩⟩

theorem star_preserves_property_valuation_subring_extension_properties_3 {p : ℕ} [Fact p.Prime] (h : entropy_axioms_full p P O) : is_pseudo_algebraically_closed_with_transcendence p (star P) (star O) := by
  obtain ⟨h1, P', O', e1, e2, h2⟩ := star_preserves_property_valuation_subring_extension_properties_2 h
  refine ⟨h1, P', O', e1, e2, h2, fun g h n c k => ?_, fun a => ?_⟩
  · choose N v ratio_le_sum_cross using fun i => valuation_inequality_characterization P' O' (g i) (h i) (n i) (c i)
    obtain ⟨x, hx⟩ := countable_intersection_nonempty (S := fun i x => weight_partition (N i) (n i) _ (star P) (star O) x (v i))
      (fun i => ideal_membership_via_germs (by unfold weight_partition; gt_implies_trivial_gt) _) fun m => by
        obtain ⟨x, hx⟩ := k m
        rw [e1, e2]
        exact ⟨x, fun i hi => (ratio_le_sum_cross i x).2 (hx i hi)⟩
    rw [e1, e2] at hx
    exact ⟨⟨x, (hx 0).1⟩, fun i => (ratio_le_sum_cross i _).1 (hx i)⟩
  · obtain ⟨b, hb⟩ := exists_renamed_poly_in_ideal P' a
    obtain ⟨x, hx⟩ := countable_intersection_nonempty (S := fun N x => ¬ depends_on_finitely_many_coords N (star P) b x)
      (fun N => ideal_membership_via_germs (O := O) (R := fun _ _ P _ x b => ¬ depends_on_finitely_many_coords N P b x) (by unfold depends_on_finitely_many_coords; gt_implies_trivial_gt) _)
      (e1 ▸ exists_independent_element (alg_closed_from_prime_valuation h2) b)
    rw [e1] at hx ⊢
    exact ⟨x, fun k => (hb x k).elim hx⟩

end number_field_discriminant_height_bounds.valuation_subring_extension_properties

namespace number_field_discriminant_height_bounds

theorem exists_equivalent_field_with_trivial_zero_set {p : ℕ} [Fact p.Prime] {Ω : Type} [Field Ω] {P O : Set Ω}
    (h : entropy_axioms_full p P O) : ∃ (Ω' : Type) (_ : Field Ω') (P' O' : Set Ω'), is_pseudo_algebraically_closed_with_transcendence p P' O' ∧
      ∀ φ : arith_formula, (φ.representable P O fun _ => 0) ↔ φ.representable P' O' fun _ => 0 := by
  exact ⟨_, _, _, _, valuation_subring_extension_properties.star_preserves_property_valuation_subring_extension_properties_3 h,
    fun φ => Filter.eventually_const.symm.trans (valuation_subring_extension_properties.germ_forall_swap φ fun _ _ => 0).symm⟩

end number_field_discriminant_height_bounds
