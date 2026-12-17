module
public import Auxiliary.mv_poly_weight_bounds

@[expose] public section

noncomputable section
namespace valuation_weight_filtration
open MvPolynomial
open scoped Polynomial ENNReal

namespace matroid_isomorphism
variable {p : ℕ} [Fact p.Prime]

def witt_vector_twist {S : Type*} [CommRing S] (x : S) (a : WittVector p S) : WittVector p S :=
  WittVector.mk p fun j => x ^ p ^ j * a.coeff j

theorem teichmuller_map_commutes_witt_vector_twist_teichmuller {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (x : R)
    (a : WittVector p R) : WittVector.map f (witt_vector_twist x a) = witt_vector_twist (f x) (WittVector.map f a) := by
  ext j
  simp only [witt_vector_twist, WittVector.map_coeff, WittVector.coeff_mk, map_mul, map_pow]
theorem teichmuller_mul_eq_rat {σ : Type*} (x : MvPolynomial σ ℚ) (a : WittVector p (MvPolynomial σ ℚ)) :
    WittVector.teichmuller p x * a = witt_vector_twist x a := by
  apply (WittVector.ghostMap.bijective_of_invertible p (MvPolynomial σ ℚ)).1
  rw [map_mul]
  funext n
  simp only [Pi.mul_apply, WittVector.ghostMap_apply]
  rw [WittVector.ghostComponent_teichmuller, WittVector.ghostComponent_apply,
    WittVector.ghostComponent_apply, aeval_wittPolynomial, aeval_wittPolynomial, Finset.mul_sum]
  simp only [witt_vector_twist, WittVector.coeff_mk]
  refine Finset.sum_congr rfl fun i hi => ?_
  have e : p ^ i * p ^ (n - i) = p ^ n := by
    rw [← pow_add, Nat.add_sub_cancel' (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))]
  rw [mul_pow, ← pow_mul, e]
  ring
theorem teichmuller_mul_eq_int {σ : Type*} (x : MvPolynomial σ ℤ) (a : WittVector p (MvPolynomial σ ℤ)) :
    WittVector.teichmuller p x * a = witt_vector_twist x a := by
  refine WittVector.map_injective (MvPolynomial.map (Int.castRingHom ℚ))
    (MvPolynomial.map_injective _ Int.cast_injective) ?_
  rw [map_mul, WittVector.map_teichmuller, teichmuller_map_commutes_witt_vector_twist_teichmuller, teichmuller_mul_eq_rat]
theorem teichmuller_mul_eq_general {S : Type*} [CommRing S] (x : S) (a : WittVector p S) :
    WittVector.teichmuller p x * a = witt_vector_twist x a := by
  let f : MvPolynomial (Option ℕ) ℤ →+* S :=
    MvPolynomial.eval₂Hom (Int.castRingHom S) fun o => o.elim x a.coeff
  have hA : WittVector.map f (WittVector.mk p fun j => MvPolynomial.X (some j)) = a := by
    ext j
    simp [f, WittVector.map_coeff, WittVector.coeff_mk]
  have key := congrArg (WittVector.map f)
    (teichmuller_mul_eq_int (p := p) (MvPolynomial.X none) (WittVector.mk p fun j => MvPolynomial.X (some j)))
  rw [map_mul, WittVector.map_teichmuller, teichmuller_map_commutes_witt_vector_twist_teichmuller, hA] at key
  simpa [f] using key
end matroid_isomorphism

variable {p : ℕ} [Fact p.Prime] {S : Type*} [CommRing S] {Φ : step_function_structure_entropy_decomposition_determinant S} {γ δ : ℤ} {m : ℕ}
  {a b : WittVector p S}

theorem teichmuller_mul_coeff_formula (x : S) (a : WittVector p S) (j : ℕ) :
    (WittVector.teichmuller p x * a).coeff j = x ^ p ^ j * a.coeff j := by
  rw [matroid_isomorphism.teichmuller_mul_eq_general]
  rfl
namespace matroid_isomorphism
set_option linter.unusedSectionVars false
variable {p : ℕ} [Fact p.Prime] {S : Type*} [CommRing S]

def laurent_subring_from_filter (Φ : step_function_structure_entropy_decomposition_determinant S) : Subring (LaurentPolynomial S) where
  carrier := {f | ∀ x, f.coeff x ∈ Φ.F x}
  mul_mem' {f g} hf hg x := by
    rw [AddMonoidAlgebra.coeff_mul_apply_left, Finsupp.sum]
    refine AddSubgroup.sum_mem _ fun h _ => ?_
    have := Φ.mul (hf h) (hg (-h + x))
    rwa [add_neg_cancel_left] at this
  one_mem' x := by
    have e : (1 : LaurentPolynomial S) = AddMonoidAlgebra.single 0 1 := rfl
    rw [e, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs with h
    · subst h; exact Φ.one
    · exact zero_mem _
  add_mem' {f g} hf hg x := by
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]; exact add_mem (hf x) (hg x)
  zero_mem' x := by simp
  neg_mem' {f} hf x := by
    rw [AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply]; exact neg_mem (hf x)

private theorem laurent_poly_filter_membership_iff {Φ : step_function_structure_entropy_decomposition_determinant S} {f : LaurentPolynomial S} :
    f ∈ laurent_subring_from_filter Φ ↔ ∀ x, f.coeff x ∈ Φ.F x :=
  Iff.rfl

theorem single_mem_iff_coeff_mem {Φ : step_function_structure_entropy_decomposition_determinant S} (x : ℤ) (s : S) :
    AddMonoidAlgebra.single x s ∈ laurent_subring_from_filter Φ ↔ s ∈ Φ.F x := by
  rw [laurent_poly_filter_membership_iff]
  refine ⟨fun h => by
    simpa only [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same] using h x, fun h y => ?_⟩
  rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  split_ifs with e
  · exact e ▸ h
  · exact zero_mem _
def witt_vector_subring_of_subring (A : Subring S) : Subring (WittVector p S) := (WittVector.map A.subtype).range

theorem mem_subring_witt_iff_coeff {A : Subring S} {w : WittVector p S} : w ∈ witt_vector_subring_of_subring A ↔ ∀ j, w.coeff j ∈ A := by
  rw [witt_vector_subring_of_subring, RingHom.mem_range]
  constructor
  · rintro ⟨v, rfl⟩ j
    rw [WittVector.map_coeff]
    exact (v.coeff j).2
  · intro h
    exact ⟨WittVector.mk p fun j => ⟨w.coeff j, h j⟩, by ext j; simp [WittVector.map_coeff]⟩
def iterated_power_tower_bounded_height_finiteness (γ : ℤ) (c : WittVector p S) : WittVector p (LaurentPolynomial S) :=
  WittVector.teichmuller p (LaurentPolynomial.T γ) * WittVector.map LaurentPolynomial.C c

theorem verschiebung_mem_iff_coeff {Φ : step_function_structure_entropy_decomposition_determinant S} {γ : ℤ} {c : WittVector p S} :
    iterated_power_tower_bounded_height_finiteness γ c ∈ witt_vector_subring_of_subring (laurent_subring_from_filter Φ) ↔ ∀ j, c.coeff j ∈ Φ.F (γ * (p : ℤ) ^ j) := by
  rw [mem_subring_witt_iff_coeff]
  refine forall_congr' fun j => ?_
  have e : ((p ^ j : ℕ) : ℤ) * γ = γ * (p : ℤ) ^ j := by push_cast; ring
  rw [iterated_power_tower_bounded_height_finiteness, teichmuller_mul_coeff_formula, WittVector.map_coeff, LaurentPolynomial.T_pow, e,
    mul_comm (LaurentPolynomial.T _), ← LaurentPolynomial.single_eq_C_mul_T, single_mem_iff_coeff_mem]
theorem map_additivity_witt_vector_filtration_construction (γ : ℤ) (c d : WittVector p S) : iterated_power_tower_bounded_height_finiteness γ (c + d) = iterated_power_tower_bounded_height_finiteness γ c + iterated_power_tower_bounded_height_finiteness γ d := by
  simp only [iterated_power_tower_bounded_height_finiteness, map_add, mul_add]
theorem verschiebung_neg (γ : ℤ) (c : WittVector p S) : iterated_power_tower_bounded_height_finiteness γ (-c) = -iterated_power_tower_bounded_height_finiteness γ c := by
  simp only [iterated_power_tower_bounded_height_finiteness, map_neg, mul_neg]
theorem verschiebung_mul (γ δ : ℤ) (c d : WittVector p S) : iterated_power_tower_bounded_height_finiteness (γ + δ) (c * d) = iterated_power_tower_bounded_height_finiteness γ c * iterated_power_tower_bounded_height_finiteness δ d := by
  simp only [iterated_power_tower_bounded_height_finiteness, LaurentPolynomial.T_add, map_mul]
  ring
def transpose_2 (m : ℕ) (a : WittVector p S) : WittVector p S :=
  WittVector.mk p fun j => if j ≤ m then a.coeff j else 0

theorem truncate_coeff_eq_witt_vector_twist_teichmuller {m j : ℕ} (a : WittVector p S) (h : j ≤ m) : (transpose_2 m a).coeff j = a.coeff j := by
  rw [transpose_2, WittVector.coeff_mk, if_pos h]
theorem ahs_support_bound {Φ : step_function_structure_entropy_decomposition_determinant S} {γ : ℤ} {m : ℕ} {a : WittVector p S} (h : coeff_in_filter_scaled Φ γ m a) :
    iterated_power_tower_bounded_height_finiteness γ (transpose_2 m a) ∈ witt_vector_subring_of_subring (laurent_subring_from_filter Φ) := by
  rw [verschiebung_mem_iff_coeff]
  intro j
  rw [transpose_2, WittVector.coeff_mk]
  split_ifs with hj
  exacts [h j hj, zero_mem _]
theorem ideal_mem_implies_approx {Φ : step_function_structure_entropy_decomposition_determinant S} {γ : ℤ} {m : ℕ} {c a : WittVector p S} (h : iterated_power_tower_bounded_height_finiteness γ c ∈ witt_vector_subring_of_subring (laurent_subring_from_filter Φ))
    (e : ∀ j ≤ m, a.coeff j = c.coeff j) : coeff_in_filter_scaled Φ γ m a := by
  intro j hj
  rw [e j hj]
  exact verschiebung_mem_iff_coeff.1 h j
end matroid_isomorphism

open matroid_isomorphism

variable {p : ℕ} [Fact p.Prime] {S : Type*} [CommRing S] {Φ : step_function_structure_entropy_decomposition_determinant S} {γ δ : ℤ} {m : ℕ}
  {a b : WittVector p S}

theorem witt_truncate_eq_iff : WittVector.truncate (m + 1) a = WittVector.truncate (m + 1) b ↔
    ∀ j ≤ m, a.coeff j = b.coeff j := by
  constructor
  · intro h j hj
    have := congrArg (fun t => t.coeff ⟨j, Nat.lt_succ_of_le hj⟩) h
    simpa only [WittVector.coeff_truncate] using this
  · intro h
    refine TruncatedWittVector.ext fun i => ?_
    rw [WittVector.coeff_truncate, WittVector.coeff_truncate]
    exact h i (Nat.lt_succ_iff.1 i.2)
namespace matroid_isomorphism
theorem trunc_eq_trunc_one {m : ℕ} {a b : WittVector p S} (h : ∀ j ≤ m, a.coeff j = b.coeff j) :
    WittVector.truncate (m + 1) a = WittVector.truncate (m + 1) b :=
  witt_truncate_eq_iff.2 h
theorem truncate_of_truncate (m : ℕ) (a : WittVector p S) :
    WittVector.truncate (m + 1) (transpose_2 m a) = WittVector.truncate (m + 1) a :=
  trunc_eq_trunc_one fun _ hj => truncate_coeff_eq_witt_vector_twist_teichmuller a hj
end matroid_isomorphism

set_option linter.unusedSectionVars false
theorem coeff_in_filter_scaled.integrable_zero_2 : coeff_in_filter_scaled Φ γ m (0 : WittVector p S) := by
  intro j _
  rw [WittVector.zero_coeff]
  exact zero_mem _
theorem coeff_in_filter_scaled.one_2 : coeff_in_filter_scaled Φ 0 m (1 : WittVector p S) := by
  intro j _
  rw [zero_mul]
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [WittVector.one_coeff_zero]
    exact Φ.one
  · rw [WittVector.one_coeff_eq_of_pos _ _ _ hj]
    exact zero_mem _
theorem coeff_in_filter_scaled.of_equality (ha : coeff_in_filter_scaled Φ γ m a) (e : γ = δ) : coeff_in_filter_scaled Φ δ m a :=
  e ▸ ha
theorem coeff_in_filter_scaled.add (ha : coeff_in_filter_scaled Φ γ m a) (hb : coeff_in_filter_scaled Φ γ m b) : coeff_in_filter_scaled Φ γ m (a + b) := by
  refine ideal_mem_implies_approx (c := transpose_2 m a + transpose_2 m b) ?_ (witt_truncate_eq_iff.1 ?_)
  · rw [map_additivity_witt_vector_filtration_construction]
    exact add_mem (ahs_support_bound ha) (ahs_support_bound hb)
  · rw [map_add, map_add, truncate_of_truncate, truncate_of_truncate]
theorem coeff_in_filter_scaled.neg_2 (ha : coeff_in_filter_scaled Φ γ m a) : coeff_in_filter_scaled Φ γ m (-a) := by
  refine ideal_mem_implies_approx (c := -transpose_2 m a) ?_ (witt_truncate_eq_iff.1 ?_)
  · rw [verschiebung_neg]
    exact neg_mem (ahs_support_bound ha)
  · rw [map_neg, map_neg, truncate_of_truncate]
theorem coeff_in_filter_scaled.mul (ha : coeff_in_filter_scaled Φ γ m a) (hb : coeff_in_filter_scaled Φ δ m b) : coeff_in_filter_scaled Φ (γ + δ) m (a * b) := by
  refine ideal_mem_implies_approx (c := transpose_2 m a * transpose_2 m b) ?_ (witt_truncate_eq_iff.1 ?_)
  · rw [verschiebung_mul]
    exact mul_mem (ahs_support_bound ha) (ahs_support_bound hb)
  · rw [map_mul, map_mul, truncate_of_truncate, truncate_of_truncate]
theorem coeff_in_filter_scaled.pow (ha : coeff_in_filter_scaled Φ γ m a) (r : ℕ) : coeff_in_filter_scaled Φ (r * γ) m (a ^ r) := by
  induction r with
  | zero =>
    rw [pow_zero]
    exact coeff_in_filter_scaled.one_2.of_equality (by simp)
  | succ r ih =>
    rw [pow_succ]
    exact (ih.mul ha).of_equality (by push_cast; ring)
theorem coeff_in_filter_scaled.height_sum_le_bounded_arithmetic_instances_3 {ι : Type*} {t : Finset ι} {c : ι → WittVector p S} (h : ∀ i ∈ t, coeff_in_filter_scaled Φ γ m (c i)) :
    coeff_in_filter_scaled Φ γ m (∑ i ∈ t, c i) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact coeff_in_filter_scaled.integrable_zero_2
  | @insert i t hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
theorem coeff_in_filter_scaled.teichmuller_valuation {x : S} (hx : x ∈ Φ.F γ) : coeff_in_filter_scaled Φ γ m (WittVector.teichmuller p x) := by
  intro j _
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simpa using hx
  · rw [WittVector.teichmuller_coeff_pos _ _ _ hj]
    exact zero_mem _
theorem coeff_in_filter_scaled.mono (hm : Monotone Φ.F) (ha : coeff_in_filter_scaled Φ γ m a) (h : γ ≤ δ) : coeff_in_filter_scaled Φ δ m a :=
  fun j hj => hm (mul_le_mul_of_nonneg_right h (by positivity)) (ha j hj)
theorem coeff_in_filter_scaled.ring_hom_agreement_on_vanishing_elements {k : Type*} [CommRing k] [Algebra k S] (hk : ∀ c : k, algebraMap k S c ∈ Φ.F 0)
    (c : WittVector p k) : coeff_in_filter_scaled Φ 0 m (ring_hom_agreement_on_vanishing_elements p k S c) := by
  intro j _
  rw [valuation_weight_filtration.ring_hom_agreement_on_vanishing_elements, WittVector.map_coeff, zero_mul]
  exact hk _
theorem coeff_in_filter_scaled.multiplicative_action_instance {n : ℕ} {k : Type*} [CommRing k] [Algebra k S]
    (hk : ∀ c : k, algebraMap k S c ∈ Φ.F 0) (B : Matrix (Fin n) (Fin n) (WittVector p k))
    {z : Fin n → WittVector p S} (hz : ∀ i, coeff_in_filter_scaled Φ γ m (z i)) (i : Fin n) :
    coeff_in_filter_scaled Φ γ m (multiplicative_action_instance B z i) := by
  simp only [valuation_weight_filtration.multiplicative_action_instance, Matrix.mulVec, dotProduct, Matrix.map_apply]
  exact coeff_in_filter_scaled.height_sum_le_bounded_arithmetic_instances_3 fun j _ => ((coeff_in_filter_scaled.ring_hom_agreement_on_vanishing_elements hk _).mul (hz j)).of_equality (zero_add γ)
namespace matroid_isomorphism
theorem coeff_add_trunc {x y : WittVector p S} {j : ℕ} (hx : ∀ l < j, x.coeff l = 0)
    (hy : ∀ l < j, y.coeff l = 0) :
    (∀ l < j, (x + y).coeff l = 0) ∧ (x + y).coeff j = x.coeff j + y.coeff j := by
  rw [WittVector.eq_iterate_verschiebung hx, WittVector.eq_iterate_verschiebung hy,
    ← iterate_map_add]
  refine ⟨fun l hl => WittVector.iterate_verschiebung_coeff_eq_zero _ hl, ?_⟩
  have e := fun z : WittVector p S => WittVector.iterate_verschiebung_coeff z j 0
  simp only [zero_add] at e
  rw [e, e, e, WittVector.add_coeff_zero]
end matroid_isomorphism

private theorem decompose_witt_vector (c : WittVector p S) (j : ℕ) :
    c = WittVector.mk p (fun l => if l < j then c.coeff l else 0) +
      WittVector.mk p (fun l => if l < j then 0 else c.coeff l) := by
  ext l
  rw [WittVector.coeff_add_of_disjoint l _ _ fun n => by
    simp only [WittVector.coeff_mk]; split_ifs <;> simp]
  simp only [WittVector.coeff_mk]
  split_ifs <;> simp

private theorem coeff_add_high_trunc {L H : WittVector p S} {j : ℕ} (hH : ∀ l < j, H.coeff l = 0) :
    (L + H).coeff j = L.coeff j + H.coeff j := by
  obtain ⟨h0, hj⟩ := coeff_add_trunc (j := j)
    (x := WittVector.mk p fun l => if l < j then 0 else L.coeff l)
    (fun l hl => by simp [WittVector.coeff_mk, hl]) hH
  have hd : ∀ n, (WittVector.mk p fun l => if l < j then L.coeff l else 0).coeff n = 0 ∨
      (WittVector.mk p (fun l => if l < j then 0 else L.coeff l) + H).coeff n = 0 := by
    intro n
    by_cases hn : n < j
    · exact Or.inr (h0 n hn)
    · left
      simp [WittVector.coeff_mk, hn]
  conv_lhs => rw [decompose_witt_vector L j, add_assoc, WittVector.coeff_add_of_disjoint j _ _ hd, hj]
  simp [WittVector.coeff_mk]

theorem coeff_add_carry_in_subring (A : Subring S) (j : ℕ) (ha : ∀ l < j, a.coeff l ∈ A)
    (hb : ∀ l < j, b.coeff l ∈ A) :
    (a + b).coeff j - a.coeff j - b.coeff j ∈ A := by
  have hlo : ∀ c : WittVector p S, (∀ l < j, c.coeff l ∈ A) →
      (WittVector.mk p fun l => if l < j then c.coeff l else 0) ∈ witt_vector_subring_of_subring A := fun c hc =>
    mem_subring_witt_iff_coeff.2 fun l => by
      rw [WittVector.coeff_mk]
      split_ifs with hl
      exacts [hc l hl, zero_mem _]
  obtain ⟨h0, hj⟩ := coeff_add_trunc (j := j)
    (x := WittVector.mk p fun l => if l < j then 0 else a.coeff l)
    (y := WittVector.mk p fun l => if l < j then 0 else b.coeff l)
    (fun l hl => by simp [WittVector.coeff_mk, hl]) (fun l hl => by simp [WittVector.coeff_mk, hl])
  have key := coeff_add_high_trunc (L := (WittVector.mk p fun l => if l < j then a.coeff l else 0) +
    WittVector.mk p fun l => if l < j then b.coeff l else 0) h0
  rw [add_add_add_comm, ← decompose_witt_vector a j, ← decompose_witt_vector b j, hj] at key
  rw [key]
  simp only [WittVector.coeff_mk, lt_self_iff_false, if_false]
  convert mem_subring_witt_iff_coeff.1 (add_mem (hlo a ha) (hlo b hb)) j using 1
  ring
end valuation_weight_filtration
