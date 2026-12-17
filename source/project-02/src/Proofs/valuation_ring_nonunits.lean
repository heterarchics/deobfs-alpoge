import Proofs.patching_valuation_lifting

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.filter_structure_shift_lift_convexity

open ValuationSubring (mem_nonunits_iff_or nonunits_le_nonunits nonunits_subset)
open Submodule (span span_induction subset_span prod_span)
open Polynomial
open scoped Classical Pointwise

variable {E K : Type} [Field E] [Field K] [Algebra E K] {Q : ValuationSubring E} {V V' W R : ValuationSubring K}
  {x y : K}

theorem mul_mem_nonunits_of_mem_of_nonunits (hx : x ∈ V) (hy : y ∈ V.nonunits) : x * y ∈ V.nonunits := by
  rw [V.mem_nonunits_iff, map_mul, mul_comm]
  exact mul_lt_one_of_lt_of_le (V.mem_nonunits_iff.1 hy) ((V.valuation_le_one_iff _).2 hx)

theorem nonnonunit_is_unit_with_inverse_in_V (hx : x ∉ V.nonunits) : x ≠ 0 ∧ x⁻¹ ∈ V := by simpa [mem_nonunits_iff_or] using hx

theorem one_not_nonunit : (1 : K) ∉ V.nonunits := by simp [V.mem_nonunits_iff]

theorem nonunits_closed_under_mul_of_nonunits (hx : x ∉ V.nonunits) (hy : y ∉ V.nonunits) : x * y ∉ V.nonunits := fun h =>
  hy (inv_mul_cancel_left₀ (nonnonunit_is_unit_with_inverse_in_V hx).1 y ▸ mul_mem_nonunits_of_mem_of_nonunits (nonnonunit_is_unit_with_inverse_in_V hx).2 h)

theorem almost_leq_of_scaled (hx : x ∉ V.nonunits) (h : y * x ∈ V) : y ∈ V :=
  mul_inv_cancel_right₀ (nonnonunit_is_unit_with_inverse_in_V hx).1 y ▸ mul_mem h (nonnonunit_is_unit_with_inverse_in_V hx).2

theorem nonunits_monotone_in_subring (h : V ≤ W) (hx : x ∈ W.nonunits) : x ∈ V.nonunits := nonunits_le_nonunits.2 h hx

theorem algebraMap_nonunits_iff (h : Scheme.weighted_homogeneous_support_condition Q V) {a : E} : algebraMap E K a ∈ V.nonunits ↔ a ∈ Q.nonunits := by
  rw [mem_nonunits_iff_or, mem_nonunits_iff_or, ← map_inv₀, h, _root_.map_eq_zero]

theorem nonunits_diff_equiv (h : x - y ∈ V.nonunits) : x ∈ V.nonunits ↔ y ∈ V.nonunits :=
  ⟨fun k => sub_sub_cancel x y ▸ sub_mem k h, fun k => sub_add_cancel x y ▸ add_mem h k⟩

theorem mem_diff_equiv (h : x - y ∈ V.nonunits) : x ∈ V ↔ y ∈ V :=
  ⟨fun k => sub_sub_cancel x y ▸ sub_mem k (nonunits_subset h),
    fun k => sub_add_cancel x y ▸ add_mem (nonunits_subset h) k⟩

theorem nonunits_mul {a b : K} (hx : x ∈ V) (hy : y ∈ V) (h : x - a ∈ V.nonunits) (h' : y - b ∈ V.nonunits) :
    x * y - a * b ∈ V.nonunits := by
  convert add_mem (mul_mem_nonunits_of_mem_of_nonunits hx h') (mul_mem_nonunits_of_mem_of_nonunits ((mem_diff_equiv h').1 hy) h) using 1
  ring

theorem nonunits_inv_diff (hx : x ∉ V.nonunits) (h : x - y ∈ V.nonunits) : x⁻¹ - y⁻¹ ∈ V.nonunits := by
  obtain ⟨⟨a, b⟩, c, d⟩ := And.intro (nonnonunit_is_unit_with_inverse_in_V hx) (nonnonunit_is_unit_with_inverse_in_V (mt (nonunits_diff_equiv h).2 hx))
  convert neg_mem (mul_mem_nonunits_of_mem_of_nonunits (mul_mem b d) h) using 1
  field_simp
  ring

variable (Q V V') in
def of_target : Subring K where
  carrier := {a | a ∈ V ∧ a ∈ V' ∧ ∃ c ∈ Q, a - algebraMap E K c ∈ V.nonunits ∧ a - algebraMap E K c ∈ V'.nonunits}
  mul_mem' := fun ⟨a, a', c, hc, h, h'⟩ ⟨b, b', d, hd, k, k'⟩ => ⟨mul_mem a b, mul_mem a' b', c * d, mul_mem hc hd,
    map_mul (algebraMap E K) c d ▸ ⟨nonunits_mul a b h k, nonunits_mul a' b' h' k'⟩⟩
  one_mem' := ⟨one_mem _, one_mem _, 1, one_mem _, by simp⟩
  add_mem' := fun ⟨a, a', c, hc, h, h'⟩ ⟨b, b', d, hd, k, k'⟩ => ⟨add_mem a b, add_mem a' b', c + d, add_mem hc hd, by
    rw [map_add, add_sub_add_comm]; exact ⟨add_mem h k, add_mem h' k'⟩⟩
  zero_mem' := ⟨zero_mem _, zero_mem _, 0, zero_mem _, by simp⟩
  neg_mem' := fun ⟨a, a', c, hc, h, h'⟩ => ⟨neg_mem a, neg_mem a', -c, neg_mem hc, by
    rw [map_neg, ← neg_sub']; exact ⟨neg_mem h, neg_mem h'⟩⟩

def truncation_cone_approximation (V : ValuationSubring K) (S : Subring K) : Prop := ∀ s ∈ S, s ∉ V.nonunits → s⁻¹ ∈ S

theorem valuation_subring_intersection_is_unit_closed (h : Scheme.weighted_homogeneous_support_condition Q V) (h' : Scheme.weighted_homogeneous_support_condition Q V') : truncation_cone_approximation V (of_target Q V V') := fun _ ⟨_, _, c, _, k, k'⟩ hs =>
  have hc := mt ((nonunits_diff_equiv k).trans (algebraMap_nonunits_iff h)).2 hs
  have hs' := mt ((nonunits_diff_equiv k').trans (algebraMap_nonunits_iff h')).1 hc
  ⟨(nonnonunit_is_unit_with_inverse_in_V hs).2, (nonnonunit_is_unit_with_inverse_in_V hs').2, c⁻¹, (nonnonunit_is_unit_with_inverse_in_V hc).2, map_inv₀ (algebraMap E K) c ▸ ⟨nonunits_inv_diff hs k, nonunits_inv_diff hs' k'⟩⟩

theorem move (h : Scheme.weighted_homogeneous_support_condition Q V) (h' : Scheme.weighted_homogeneous_support_condition Q V') {c d : E} (k : x - algebraMap E K c ∈ V.nonunits)
    (l : x - algebraMap E K d ∈ V.nonunits) (l' : y - algebraMap E K d ∈ V'.nonunits) :
    y - algebraMap E K c ∈ V'.nonunits := by
  have := sub_mem k l
  rw [sub_sub_sub_cancel_left, ← map_sub, algebraMap_nonunits_iff h, ← algebraMap_nonunits_iff h', map_sub] at this
  exact sub_add_sub_cancel y _ _ ▸ add_mem l' this

theorem valuation_subring_intersection_mem_congruence (h : Scheme.weighted_homogeneous_support_condition Q W) (h' : Scheme.weighted_homogeneous_support_condition Q V') (a : x ∈ of_target Q W V) (b : x ∈ of_target Q W V') : x ∈ of_target Q V V' :=
  have ⟨_, a, c, hc, k, k'⟩ := a
  have ⟨_, b, _, _, l, l'⟩ := b
  ⟨a, b, c, hc, k', move h h' k l l'⟩

theorem const [IsAlgClosed E] (h : Scheme.weighted_homogeneous_support_condition Q W) (hx : ∀ V ≤ W, Scheme.weighted_homogeneous_support_condition Q V → x ∈ V) : x ∈ of_target Q W W := by
  have hW := hx W le_rfl h
  have hi : x ∈ (integralClosure (Subring.closure (of_target Q W W : Set K)) K).toSubring := by
    rw [← iInf_valuationSubring_superset, Subring.mem_iInf]
    rintro ⟨V, hV⟩
    by_cases c : V ≤ W
    · exact hx V c fun a => ⟨fun k => (h a).1 (c k), fun k => hV ⟨(h a).2 k, (h a).2 k, a, k, by simp⟩⟩
    obtain ⟨z, derivation_pair_in_closure, total_scale⟩ := SetLike.not_le_iff_exists.1 c
    have k := mul_mem_nonunits_of_mem_of_nonunits hW (W.inv_mem_nonunits_iff.2 (.inr total_scale))
    exact inv_mul_cancel_right₀ (a := x) (fun e : z = 0 => total_scale (e ▸ zero_mem W)) ▸
      mul_mem (hV ⟨nonunits_subset k, nonunits_subset k, 0, zero_mem _, by simpa using k⟩) derivation_pair_in_closure
  obtain ⟨p, p1, p2⟩ := hi
  choose c _ hc _ using fun i => ((Subring.closure_eq (of_target Q W W)).le (p.coeff i).2).2.2
  have m := monic_X_pow_add (degree_sum_fin_lt fun i : Fin p.natDegree => c i)
  have e := congrArg (aeval x) ((IsAlgClosed.splits _).eq_prod_roots_of_monic m)
  by_contra n
  refine Multiset.prod_induction (aeval x · ∉ W.nonunits) _ (fun a b k l => map_mul (aeval x) a b ▸ nonunits_closed_under_mul_of_nonunits k l)
    (map_one (aeval (R := E) x) ▸ one_not_nonunit) (fun a ha k => ?_) (Eq.subst (motive := (· ∈ W.nonunits)) e ?_)
  · obtain ⟨a, -, rfl⟩ := Multiset.mem_map.1 ha
    rw [map_sub, aeval_X, aeval_C] at k
    exact n ⟨hW, hW, a, (h a).1 ((mem_diff_equiv k).1 hW), k, k⟩
  · rw [p1.as_sum, ← aeval_def, Finset.sum_range] at p2
    rw [← sub_zero (aeval x _), ← p2]
    simp only [map_add, map_sum, map_mul, map_pow, aeval_X, aeval_C, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib,
      ← sub_mul]
    exact sum_mem fun i _ => mul_comm (x ^ (i : ℕ)) _ ▸ mul_mem_nonunits_of_mem_of_nonunits (pow_mem hW _) (sub_mem_comm_iff.1 (hc i))

structure valuation_extension_data_valuation_ring_core (Q : ValuationSubring E) (R V : ValuationSubring K) : Prop where
  base : ∀ c, algebraMap E K c ∈ R
  val : ∀ a ∈ R, ∃ c, a - algebraMap E K c ∈ R.nonunits
  mem : ∀ a, a ∈ V ↔ ∃ c ∈ Q, a - algebraMap E K c ∈ R.nonunits

theorem maps_to_zero (h : ∀ c, algebraMap E K c ∈ R) {c : E} (k : algebraMap E K c ∈ R.nonunits) : c = 0 :=
  (_root_.map_eq_zero _).1 ((R.mem_nonunits_iff_or.1 k).resolve_right (not_not.2 (map_inv₀ (algebraMap E K) c ▸ h _)))

variable (Q) in
theorem existence_splitting_local_hom (h : ∀ c, algebraMap E K c ∈ R) (h' : ∀ a ∈ R, ∃ c, a - algebraMap E K c ∈ R.nonunits) :
    ∃ V, valuation_extension_data_valuation_ring_core Q R V := by
  have m : ∀ a, a ∈ of_target Q R R ↔ ∃ c ∈ Q, a - algebraMap E K c ∈ R.nonunits := fun a =>
    ⟨fun ⟨_, _, c, k, l, _⟩ => ⟨c, k, l⟩, fun ⟨c, k, l⟩ => ⟨(mem_diff_equiv l).2 (h c), (mem_diff_equiv l).2 (h c), c, k, l, l⟩⟩
  refine ⟨⟨of_target Q R R, fun a => or_iff_not_imp_left.2 fun n => (m _).2 ?_⟩, h, h', m⟩
  by_cases ha : a ∈ R
  · obtain ⟨c, k⟩ := h' a ha
    exact ⟨c⁻¹, (Q.mem_or_inv_mem c).resolve_left fun l => n ((m a).2 ⟨c, l, k⟩), map_inv₀ (algebraMap E K) c ▸
      nonunits_inv_diff (fun l => n ((m a).2 ⟨0, zero_mem _, by simpa using l⟩)) k⟩
  · exact ⟨0, zero_mem _, by simpa using R.inv_mem_nonunits_iff.2 (.inr ha)⟩

theorem valuation_extension_data_valuation_ring_core.le (h : valuation_extension_data_valuation_ring_core Q R V) : V ≤ R := fun a ha => have ⟨c, _, k⟩ := (h.mem a).1 ha; (mem_diff_equiv k).2 (h.base c)

theorem valuation_extension_data_valuation_ring_core.gen_set_at_j (h : valuation_extension_data_valuation_ring_core Q R V) : Scheme.weighted_homogeneous_support_condition Q V := fun a => (h.mem _).trans
  ⟨fun ⟨c, k, l⟩ => sub_eq_zero.1 (maps_to_zero h.base (map_sub (algebraMap E K) a c ▸ l)) ▸ k, fun k => ⟨a, k, by simp⟩⟩

theorem valuation_extension_data_valuation_ring_core.of_target (h : valuation_extension_data_valuation_ring_core Q R V) (hx : x ∈ V) : x ∈ of_target Q V V :=
  have ⟨c, k, l⟩ := (h.mem x).1 hx
  ⟨hx, hx, c, k, nonunits_monotone_in_subring h.le l, nonunits_monotone_in_subring h.le l⟩

variable {A : Subring K} {Y : Set K}

theorem mul_mem_span_add_submonoid {T : Type} [SetLike T K] [AddSubmonoidClass T K] (S : T) (g : K) (m : ∀ a ∈ A, ∀ y ∈ S, a * y ∈ S)
    (h : ∀ y ∈ Y, g * y ∈ S) (hx : x ∈ span A Y) : g * x ∈ S := by
  induction hx using span_induction with
  | mem y k => exact h y k
  | zero => exact (mul_zero g).symm ▸ zero_mem S
  | add a b _ _ k l => exact mul_add g a b ▸ add_mem k l
  | smul a b _ k => exact mul_left_comm (a : K) g b ▸ m a a.2 _ k

theorem span_elements_are_nonunits (hA : (A : Set K) ⊆ R) (h : Y ⊆ R.nonunits) (hx : x ∈ span A Y) : x ∈ R.nonunits :=
  one_mul x ▸ mul_mem_span_add_submonoid R.nonunits 1 (fun _ a _ => mul_mem_nonunits_of_mem_of_nonunits (hA a)) (fun y k => (one_mul y).symm ▸ h k) hx

theorem span_subset_of_subset (h : Y ⊆ A) (hx : x ∈ span A Y) : x ∈ A :=
  one_mul x ▸ mul_mem_span_add_submonoid A 1 (fun _ a _ => mul_mem a) (fun y k => (one_mul y).symm ▸ h k) hx

theorem product_of_span_elements_in_ideal {ι : Type} [Fintype ι] {Y : ι → Set K} (h : ∀ y : ι → K, (∀ q, y q ∈ Y q) → x * ∏ q, y q ∈ A)
    (y : ι → K) (hy : ∀ q, y q ∈ span A (Y q)) : x * ∏ q, y q ∈ A := by
  refine mul_mem_span_add_submonoid (Y := ∏ q, Y q) A x (fun _ a _ => mul_mem a) (fun z k => ?_) ?_
  · obtain ⟨g, l, rfl⟩ := (Set.mem_fintype_prod _ _).1 k
    exact h g l
  rw [← prod_span]
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simp
  | insert q s k l => simpa only [Finset.prod_insert k] using Submodule.mul_mem_mul (hy q) l

theorem eval_term (hA : ∃ X : Set K, X.Finite ∧ A = .closure (X ∪ algebraMap E K '' Q)) (h : valuation_extension_data_valuation_ring_core Q R V) : ∃ Y : Set K,
    Y.Finite ∧ Y ⊆ A ∧ ((A : Set K) ⊆ R → Y ⊆ R.nonunits) ∧
    ((A : Set K) ⊆ V → ∀ a ∈ A, a ∈ R.nonunits → a ∈ span A Y) ∧
    (¬(A : Set K) ⊆ V → ∃ y ∈ Y, ∀ W : ValuationSubring K, Scheme.weighted_homogeneous_support_condition Q W → (A : Set K) ⊆ W → y ∉ W.nonunits) := by
  obtain ⟨X, hX, e⟩ := hA
  have m : ∀ c ∈ Q, algebraMap E K c ∈ A := fun c k => e ▸ Subring.subset_closure (.inr ⟨c, k, rfl⟩)
  have m' : X ⊆ A := fun c k => e ▸ Subring.subset_closure (.inl k)
  by_cases hV : (A : Set K) ⊆ V
  · choose! c c1 c2 using fun x (k : x ∈ X) => (h.mem x).1 (hV (m' k))
    have s : (fun x => x - algebraMap E K (c x)) '' X ⊆ R.nonunits := fun _ ⟨x, k, e⟩ => e ▸ c2 x k
    refine ⟨_, hX.image _, fun _ ⟨x, k, e⟩ => e ▸ sub_mem (m' k) (m _ (c1 x k)), fun _ => s, fun _ a ha k => ?_,
      (absurd hV ·)⟩
    obtain ⟨d, -, l⟩ : ∃ d ∈ Q, a - algebraMap E K d ∈ span A ((fun x => x - algebraMap E K (c x)) '' X) := by
      clear k
      induction e.le ha using Subring.closure_induction with
      | mem x k => exact k.elim (fun k => ⟨_, c1 x k, subset_span ⟨x, k, rfl⟩⟩) fun ⟨d, k, e⟩ => ⟨d, k, by simp [e]⟩
      | zero => exact ⟨0, zero_mem _, by simp⟩
      | one => exact ⟨1, one_mem _, by simp⟩
      | add x y a b k l =>
        obtain ⟨⟨c, c1, c2⟩, d, d1, d2⟩ := And.intro (k (e.ge a)) (l (e.ge b))
        exact ⟨c + d, add_mem c1 d1, by rw [map_add, add_sub_add_comm]; exact add_mem c2 d2⟩
      | neg x a k =>
        obtain ⟨c, c1, c2⟩ := k (e.ge a)
        exact ⟨-c, neg_mem c1, by rw [map_neg, ← neg_sub']; exact neg_mem c2⟩
      | mul x y a b k l =>
        obtain ⟨⟨c, c1, c2⟩, d, d1, d2⟩ := And.intro (k (e.ge a)) (l (e.ge b))
        refine ⟨c * d, mul_mem c1 d1, ?_⟩
        convert add_mem (Submodule.smul_mem _ (⟨x, e.ge a⟩ : A) d2) (Submodule.smul_mem _ (⟨_, m d d1⟩ : A) c2) using 1
        change _ = x * _ + algebraMap E K d * _
        rw [map_mul]
        ring
    simpa [maps_to_zero h.base ((nonunits_diff_equiv (span_elements_are_nonunits (hV.trans h.le) s l)).1 k)] using l
  by_cases hR : (A : Set K) ⊆ R
  · obtain ⟨b, exponential_size_bound, product_le_exponential⟩ := Set.not_subset.1 hV
    obtain ⟨c, k⟩ := h.val b (hR exponential_size_bound)
    have n : c ∉ Q := fun l => product_le_exponential ((h.mem b).2 ⟨c, l, k⟩)
    have n' := Q.inv_mem_nonunits_iff.2 (.inr n)
    refine ⟨{b * algebraMap E K c⁻¹ - 1}, Set.finite_singleton _, Set.singleton_subset_iff.2
      (sub_mem (mul_mem exponential_size_bound (m _ (nonunits_subset n'))) (one_mem A)), fun _ => Set.singleton_subset_iff.2 ?_,
      (absurd · hV), fun _ => ⟨_, rfl, fun W a l k => one_not_nonunit ((nonunits_diff_equiv k).1 (mul_mem_nonunits_of_mem_of_nonunits (l exponential_size_bound) ((algebraMap_nonunits_iff a).2 n')))⟩⟩
    have := mul_mem_nonunits_of_mem_of_nonunits (h.base c⁻¹) k
    rwa [mul_sub, ← map_mul, inv_mul_cancel₀ fun e : c = 0 => n (e ▸ zero_mem Q), map_one, mul_comm] at this
  · exact ⟨{1}, Set.finite_singleton _, Set.singleton_subset_iff.2 (one_mem A), (absurd · hR), (absurd · hV),
      fun _ => ⟨_, rfl, fun _ _ _ => one_not_nonunit⟩⟩

theorem last_active_index [IsAlgClosed E] (hQ : Q ≠ ⊤) {n : ℕ} (A : Fin n → Subring K) (t : Fin n → K) (f : K) {ι : Type}
    [Fintype ι] (R V : ι → ValuationSubring K) (q₀ : ι) (i₀ : Fin n) (ht : ∀ j, t j ≠ 0)
    (hA : ∀ j, ∃ X : Set K, X.Finite ∧ A j = .closure (X ∪ algebraMap E K '' Q)) (hs : ∀ q, valuation_extension_data_valuation_ring_core Q (R q) (V q))
    (h₀ : (A i₀ : Set K) ⊆ V q₀) (union_translated_tiles : ∀ j q q', A j ≤ of_target Q (V q) (V q') → q = q')
    (cover : ∀ W : ValuationSubring K, Scheme.weighted_homogeneous_support_condition Q W → ∃ j, (A j : Set K) ⊆ W)
    (symmetric_approximation_existence : ∀ i j (W : ValuationSubring K) S, (A i : Set K) ⊆ W → (A j : Set K) ⊆ W → truncation_cone_approximation W S → A j ≤ S → A i ≤ S)
    (composition_is_well_behaved : ∀ i (W : ValuationSubring K), Scheme.weighted_homogeneous_support_condition Q W → (A i : Set K) ⊆ W → ∃ (w : ℕ) (s : K) (Z : Set K),
      (∀ j, s / t j ^ w ∈ A j) ∧ s / t i ^ w ∉ W.nonunits ∧ (Z ⊆ of_target Q W W → A i ≤ of_target Q W W) ∧
        ∀ j (U : ValuationSubring K), (A j : Set K) ⊆ U → s / t j ^ w ∉ U.nonunits → Z ⊆ U)
    (scale : ∀ j, (∃ W : ValuationSubring K, Scheme.weighted_homogeneous_support_condition Q W ∧ (A j : Set K) ⊆ W) → ∀ z ∈ A j,
      (∀ q, (A j : Set K) ⊆ R q → z ∈ (R q).nonunits) → f * t j * z ≠ 0 → ∃ κ, algebraMap E K κ * (f * t j) * z ∈ A j ∧
        ∃ W : ValuationSubring K, Scheme.weighted_homogeneous_support_condition Q W ∧ (A j : Set K) ⊆ W ∧
          algebraMap E K κ * (f * t j) * z ∉ W.nonunits ∧ ¬A j ≤ of_target Q W W)
    (small : ∀ j q, (A j : Set K) ⊆ V q → ∀ z ∈ A j, z ∈ (R q).nonunits → f * t j * z ∈ (V q).nonunits)
    (bound : ∀ κ, ∀ s ∈ A i₀, s ∉ (V q₀).nonunits →
      (∀ z ∈ A i₀, z ∈ (R q₀).nonunits → algebraMap E K κ * (f * t i₀) * (z * s) ∈ A i₀) → κ ∈ Q) : False := by
  choose Y parameter_y_at_least_one y2 h_zero_set_cover def_delta_weighted_term h_self_of_nhds_2 using fun j q => eval_term (hA j) (hs q)
  have m : ∀ j, ∀ c ∈ Q, algebraMap E K c ∈ A j := fun j c k =>
    have ⟨_, _, e⟩ := hA j; e ▸ Subring.subset_closure (.inr ⟨c, k, rfl⟩)
  have sigma_tendsto_at_top : ∀ (W : ValuationSubring K) (s : Finset ι) (y : ι → K), (∀ q ∈ s, y q ∉ W.nonunits) →
      ∏ q ∈ s, y q ∉ W.nonunits := fun W s y => s.prod_induction y (· ∉ W.nonunits) (fun _ _ => nonunits_closed_under_mul_of_nonunits) one_not_nonunit
  have cone_dichotomy_for_element : ∀ j q (W : ValuationSubring K), Scheme.weighted_homogeneous_support_condition Q W → (A j : Set K) ⊆ W → ¬A j ≤ of_target Q W (V q) →
      ∃ y ∈ span (A j) (Y j q), y ∉ W.nonunits := fun j q W a b c => by
    by_cases k : (A j : Set K) ⊆ V q
    · by_contra! l
      refine c fun x hx => ?_
      obtain ⟨d, d1, d2⟩ := ((hs q).mem x).1 (k hx)
      exact ⟨b hx, k hx, d, d1, l _ (def_delta_weighted_term j q k _ (sub_mem hx (m j d d1)) d2), nonunits_monotone_in_subring (hs q).le d2⟩
    · exact (h_self_of_nhds_2 j q k).imp fun y l => ⟨subset_span l.1, l.2 W a b⟩
  let good_function_structure_probabilistic_independence_bounds (κ : E) : Prop := ∀ j, (∃ W : ValuationSubring K, Scheme.weighted_homogeneous_support_condition Q W ∧ (A j : Set K) ⊆ W) → ∀ y : ι → K,
    (∀ q, y q ∈ span (A j) (Y j q)) → algebraMap E K κ * (f * t j) * ∏ q, y q ∈ A j
  have one : ∀ κ j q (W : ValuationSubring K), good_function_structure_probabilistic_independence_bounds κ → Scheme.weighted_homogeneous_support_condition Q W → A j ≤ of_target Q W (V q) → ∃ s ∈ A j,
      s ∉ W.nonunits ∧ ∀ z ∈ A j, z ∈ (R q).nonunits → algebraMap E K κ * (f * t j) * (z * s) ∈ A j := by
    intro κ j q W g a b
    have b' : (A j : Set K) ⊆ W := fun x k => (b k).1
    choose! y ceiling_quotient_formula degree_formula_local_embedding_approximation using fun q' (k : q' ≠ q) => cone_dichotomy_for_element j q' W a b' fun c => k (union_translated_tiles j _ _ fun x l =>
      valuation_subring_intersection_mem_congruence a (hs q).gen_set_at_j (c l) (b l))
    have e : ∀ q' ∈ Finset.univ \ {q}, q' ≠ q := by simp
    refine ⟨_, prod_mem fun q' k => span_subset_of_subset (y2 j q') (ceiling_quotient_formula q' (e q' k)), sigma_tendsto_at_top W _ y fun q' k => degree_formula_local_embedding_approximation q' (e q' k),
      fun z derivation_pair_in_closure total_scale => ?_⟩
    rw [← Finset.prod_update_of_mem (Finset.mem_univ q)]
    exact g j ⟨W, a, b'⟩ _ ((Function.forall_update_iff y fun q y => y ∈ span (A j) (Y j q)).2
      ⟨def_delta_weighted_term j q (fun x k => (b k).2.1) z derivation_pair_in_closure total_scale, ceiling_quotient_formula⟩)
  have int : ∀ κ, good_function_structure_probabilistic_independence_bounds κ → κ ∈ Q := fun κ g =>
    have ⟨s, s1, s2, main_theorem_chain_2_main_implication_chains⟩ := one κ i₀ q₀ _ g (hs q₀).gen_set_at_j fun x k => (hs q₀).of_target (h₀ k)
    bound κ s s1 s2 main_theorem_chain_2_main_implication_chains
  have := fun j q => (parameter_y_at_least_one j q).to_subtype
  let T := {p : Σ j, ∀ q, Y j q // (∃ W : ValuationSubring K, Scheme.weighted_homogeneous_support_condition Q W ∧ (A p.1 : Set K) ⊆ W) ∧
    f * t p.1 * ∏ q, (p.2 q : K) ≠ 0}
  have derivation_pair_in_closure : ∀ (p : T) s, ∏ q ∈ s, (p.1.2 q : K) ∈ A p.1.1 := fun p s => prod_mem fun q _ => y2 _ q (p.1.2 q).2
  choose κ ceiling_quotient_formula degree_formula_local_embedding_approximation using fun p : T => scale p.1.1 p.2.1 _ (derivation_pair_in_closure p _) (fun q k => by
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ q)]
    exact mul_mem_nonunits_of_mem_of_nonunits (k (derivation_pair_in_closure p _)) (h_zero_set_cover _ q k (p.1.2 q).2)) p.2.2
  have good : ∀ k, (∀ p, Q.valuation k ≤ Q.valuation (κ p)) → good_function_structure_probabilistic_independence_bounds k := fun k h j a => product_of_span_elements_in_ideal fun y hy => by
    by_cases c : f * t j * ∏ q, y q = 0
    · rw [mul_assoc, c, mul_zero]
      exact zero_mem _
    obtain ⟨d, rfl⟩ := (Q.valuation_le_iff _ _).1 (h ⟨⟨j, fun q => ⟨_, hy q⟩⟩, a, c⟩)
    rw [map_mul, mul_assoc _ _ (f * t j), mul_assoc]
    exact mul_mem (m j d d.2) (ceiling_quotient_formula ⟨⟨j, fun q => ⟨_, hy q⟩⟩, a, c⟩)
  rcases isEmpty_or_nonempty T with c | c
  · exact hQ (eq_top_iff.2 fun k _ => int k (good k c.elim))
  obtain ⟨p, hp⟩ := Finite.exists_min fun p => Q.valuation (κ p)
  obtain ⟨W, period_matrix_col0, between_points_inequality, weight_vector_root_height_bounds_3_3, torsion_setup_w_four_eq_zero⟩ := degree_formula_local_embedding_approximation p
  have g := good _ hp
  have hκ := int _ g
  replace weight_vector_root_height_bounds_3_3 : algebraMap E K (κ p) * (f * t p.1.1) ∉ W.nonunits := fun k =>
    weight_vector_root_height_bounds_3_3 (by rw [mul_comm]; exact mul_mem_nonunits_of_mem_of_nonunits (between_points_inequality (derivation_pair_in_closure p _)) k)
  generalize κ p = k, p.1.1 = i at *
  have reg : ∀ U ≤ W, Scheme.weighted_homogeneous_support_condition Q U → ∀ j, (A j : Set K) ⊆ U → algebraMap E K k * (f * t j) ∈ U := by
    intro U u1 primrec_snd_unpair j witt_vector_generator_root_height_bounds_3_2
    by_cases c : ∃ q, A j ≤ of_target Q U (V q)
    swap
    · choose y a b using fun q => cone_dichotomy_for_element j q U primrec_snd_unpair witt_vector_generator_root_height_bounds_3_2 fun k => c ⟨q, k⟩
      exact almost_leq_of_scaled (sigma_tendsto_at_top U _ y fun q _ => b q) (witt_vector_generator_root_height_bounds_3_2 (g j ⟨U, primrec_snd_unpair, witt_vector_generator_root_height_bounds_3_2⟩ y a))
    obtain ⟨q, c⟩ := c
    obtain ⟨s, s1, s2, main_theorem_chain_2_main_implication_chains⟩ := one k j q U g primrec_snd_unpair c
    have hV : (A j : Set K) ⊆ V q := fun x k => (c k).2.1
    have hR := hV.trans (hs q).le
    obtain ⟨y, a, b⟩ := cone_dichotomy_for_element j q W period_matrix_col0 (witt_vector_generator_root_height_bounds_3_2.trans u1) fun l => torsion_setup_w_four_eq_zero (symmetric_approximation_existence i j W _ between_points_inequality (witt_vector_generator_root_height_bounds_3_2.trans u1) (valuation_subring_intersection_is_unit_closed period_matrix_col0 period_matrix_col0)
      fun x k => have ⟨a, _, c, d, e, _⟩ := l k; ⟨a, a, c, d, e, e⟩)
    obtain ⟨z, a', b'⟩ := Set.exists_max_image _ U.valuation ((parameter_y_at_least_one j q).insert y) (Set.insert_nonempty _ _)
    replace a' : z ∈ span (A j) (Y j q) := a'.elim (· ▸ a) (subset_span ·)
    have z0 : z ∉ W.nonunits := fun l => by
      obtain ⟨d, e⟩ := (U.valuation_le_iff _ _).1 (b' y (.inl rfl))
      exact b (e ▸ mul_mem_nonunits_of_mem_of_nonunits (u1 d.2) l)
    obtain ⟨total_scale, power_p_minus_one_in_closure⟩ := And.intro (span_subset_of_subset (y2 j q) a') (span_elements_are_nonunits hR (h_zero_set_cover j q hR) a')
    obtain ⟨d, d1, d2⟩ := ((hs q).mem _).1 (hV (main_theorem_chain_2_main_implication_chains z total_scale power_p_minus_one_in_closure))
    have d3 := (algebraMap_nonunits_iff period_matrix_col0).2 ((algebraMap_nonunits_iff (hs q).gen_set_at_j).1 ((nonunits_diff_equiv (nonunits_monotone_in_subring (hs q).le d2)).1 (mul_assoc _ (f * t j) _ ▸
      mul_mem_nonunits_of_mem_of_nonunits (hV (m j k hκ)) (small j q hV _ (mul_mem total_scale s1) (mul_comm s z ▸ mul_mem_nonunits_of_mem_of_nonunits (hR s1) power_p_minus_one_in_closure)))))
    have := add_mem (mul_mem_span_add_submonoid U z⁻¹ (fun _ a _ => mul_mem (witt_vector_generator_root_height_bounds_3_2 a)) (fun x l => ?_)
      (def_delta_weighted_term j q hV _ (sub_mem (main_theorem_chain_2_main_implication_chains z total_scale power_p_minus_one_in_closure) (m j d d1)) d2)) (nonunits_subset (nonunits_monotone_in_subring u1 (mul_mem_nonunits_of_mem_of_nonunits (nonnonunit_is_unit_with_inverse_in_V z0).2 d3)))
    · rw [← mul_add, sub_add_cancel, mul_left_comm, inv_mul_cancel_left₀ (nonnonunit_is_unit_with_inverse_in_V z0).1] at this
      exact almost_leq_of_scaled s2 this
    obtain ⟨d, rfl⟩ := (U.valuation_le_iff _ _).1 (b' x (.inr l))
    rw [mul_comm, mul_inv_cancel_right₀ (nonnonunit_is_unit_with_inverse_in_V z0).1]
    exact d.2
  obtain ⟨w, s, Z, s1, s2, main_theorem_chain_2_main_implication_chains, main_theorem_chain_3_main_implication_chains⟩ := composition_is_well_behaved i W period_matrix_col0 between_points_inequality
  have e : ∀ j, (algebraMap E K k * f) ^ w * s = (algebraMap E K k * (f * t j)) ^ w * (s / t j ^ w) := fun j => by
    have := ht j
    rw [← mul_assoc, mul_pow _ (t j)]
    field_simp
  obtain ⟨-, -, c, -, c1, -⟩ := const (x := (algebraMap E K k * f) ^ w * s) period_matrix_col0 fun U u1 primrec_snd_unpair =>
    have ⟨j, witt_vector_generator_root_height_bounds_3_2⟩ := cover U primrec_snd_unpair
    e j ▸ mul_mem (pow_mem (reg U u1 primrec_snd_unpair j witt_vector_generator_root_height_bounds_3_2) w) (witt_vector_generator_root_height_bounds_3_2 (s1 j))
  refine torsion_setup_w_four_eq_zero (main_theorem_chain_2_main_implication_chains fun x hx => const period_matrix_col0 fun U u1 primrec_snd_unpair => ?_)
  obtain ⟨j, witt_vector_generator_root_height_bounds_3_2⟩ := cover U primrec_snd_unpair
  refine main_theorem_chain_3_main_implication_chains j U witt_vector_generator_root_height_bounds_3_2 (fun l => nonunits_closed_under_mul_of_nonunits ?_ s2 (e i ▸ (nonunits_diff_equiv c1).2 ((algebraMap_nonunits_iff period_matrix_col0).2 ((algebraMap_nonunits_iff primrec_snd_unpair).1
    ((nonunits_diff_equiv (nonunits_monotone_in_subring u1 c1)).1 (e j ▸ mul_mem_nonunits_of_mem_of_nonunits (pow_mem (reg U u1 primrec_snd_unpair j witt_vector_generator_root_height_bounds_3_2) w) l)))))) hx
  rw [W.mem_nonunits_iff, not_lt] at weight_vector_root_height_bounds_3_3 ⊢
  exact map_pow W.valuation _ w ▸ one_le_pow_of_one_le' weight_vector_root_height_bounds_3_3 w

end bounded_height_framework.scheme_height_bounds.filter_structure_shift_lift_convexity
