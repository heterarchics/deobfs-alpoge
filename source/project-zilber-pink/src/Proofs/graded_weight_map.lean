module
public import Proofs.graded_witt_derivations

@[expose] public section

noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.graded_submonoid_weight_frobenius
open MvPolynomial

variable {p : ℕ} {ι : Type} [DecidableEq ι] {dep : ι → ℕ} {A : Type} [CommRing A]

def projection_2 (l : ι) (k : ℕ) (h : k < dep l) : tree_node_tree_pullback_submodule dep := ⟨(l, k), h⟩

theorem map_zero_witt_vector_filtration_construction : iterated_power_tower_bounded_height_finiteness p (0 : spanning_communicator_condition dep) = 0 := funext fun l => by simp [iterated_power_tower_bounded_height_finiteness]

theorem map_additivity_witt_vector_filtration_construction (I J : spanning_communicator_condition dep) : iterated_power_tower_bounded_height_finiteness p (I + J) = iterated_power_tower_bounded_height_finiteness p I + iterated_power_tower_bounded_height_finiteness p J := funext fun l => by simp [iterated_power_tower_bounded_height_finiteness]

theorem weight_map_nsmul (n : ℕ) (I : spanning_communicator_condition dep) : iterated_power_tower_bounded_height_finiteness p (n • I) = n • iterated_power_tower_bounded_height_finiteness p I := funext fun l => by simp [iterated_power_tower_bounded_height_finiteness]

theorem finsupp_map_single (v : tree_node_tree_pullback_submodule dep) (s : ℕ) :
    iterated_power_tower_bounded_height_finiteness p (Finsupp.single v s) = Pi.single v.1.1 (s * p ^ v.1.2) := by
  funext l; rcases eq_or_ne v.1.1 l with rfl | h
  · simp [iterated_power_tower_bounded_height_finiteness, Finsupp.weight_single]
  · simp [iterated_power_tower_bounded_height_finiteness, Finsupp.weight_single, Pi.single_apply, h, h.symm]

theorem weight_map_single_indexed (l : ι) (k : ℕ) (h : k < dep l) (s : ℕ) :
    iterated_power_tower_bounded_height_finiteness p (Finsupp.single (projection_2 l k h) s) = Pi.single l (s * p ^ k) :=
  finsupp_map_single (projection_2 l k h) s

theorem weight_map_nonzero_exists (hp : 0 < p) {I : spanning_communicator_condition dep} (hI : I ≠ 0) : ∃ l, 1 ≤ iterated_power_tower_bounded_height_finiteness p I l := by
  obtain ⟨v, boolean_component_weight⟩ := Finsupp.support_nonempty_iff.2 hI
  have e := tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (le_refl (I v)))
  refine ⟨v.1.1, e ▸ ?_⟩; rw [map_additivity_witt_vector_filtration_construction, finsupp_map_single, Pi.add_apply, Pi.single_eq_same]
  exact le_add_left (Nat.mul_pos (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 boolean_component_weight)) (pow_pos hp _))

section iso
variable {σ : Type} [SetLike σ A] [AddSubmonoidClass σ A]

variable (p dep) in
def matroid_isomorphism (Φ : (ι → ℕ) → σ) [SetLike.GradedMonoid Φ] : Subsemiring (main_hypotheses_bundle_automorphic_transfer_framework_2 A dep) where
  carrier := {P | ∀ I, P.coeff I ∈ Φ (iterated_power_tower_bounded_height_finiteness p I)}
  zero_mem' := fun _ => zero_mem _
  add_mem' := fun hP hQ I => by rw [MvPolynomial.coeff_add]; exact add_mem (hP I) (hQ I)
  one_mem' := fun I => by
    rcases eq_or_ne I 0 with rfl | h
    · rw [coeff_zero_one, map_zero_witt_vector_filtration_construction]; exact SetLike.one_mem_graded Φ
    · rw [coeff_one, if_neg (Ne.symm h)]; exact zero_mem _
  mul_mem' := fun hP hQ I => by
    rw [coeff_mul]; refine sum_mem fun x hx => ?_
    have e : iterated_power_tower_bounded_height_finiteness p x.1 + iterated_power_tower_bounded_height_finiteness p x.2 = iterated_power_tower_bounded_height_finiteness p I := by
      rw [← map_additivity_witt_vector_filtration_construction, Finset.HasAntidiagonal.mem_antidiagonal.1 hx]
    exact e ▸ SetLike.mul_mem_graded (hP x.1) (hQ x.2)

variable {Φ : (ι → ℕ) → σ} [SetLike.GradedMonoid Φ]

theorem monomial_mem_graded_subsemiring {J : spanning_communicator_condition dep} {a : A} (ha : a ∈ Φ (iterated_power_tower_bounded_height_finiteness p J)) :
    monomial J a ∈ matroid_isomorphism p dep Φ := fun I => by
  rcases eq_or_ne J I with rfl | h <;> simp [coeff_monomial, *]

end iso

def add_submonoid_of_weight_and_element (w₀ : ι → ℕ) (ν : A) (w : ι → ℕ) : AddSubmonoid A :=
  AddSubmonoid.closure {x | ∃ s : ℕ, w = s • w₀ ∧ x = ν ^ s}

omit [DecidableEq ι] in
theorem valuation_graded_monoid (w₀ : ι → ℕ) (ν : A) : SetLike.GradedMonoid (add_submonoid_of_weight_and_element w₀ ν) where
  one_mem := AddSubmonoid.subset_closure ⟨0, (zero_smul ℕ w₀).symm, (pow_zero ν).symm⟩
  mul_mem := fun w w' x y hx hy => by
    have h := AddSubmonoid.mul_mem_mul hx hy
    rw [add_submonoid_of_weight_and_element, add_submonoid_of_weight_and_element, AddSubmonoid.closure_mul_closure] at h
    refine AddSubmonoid.closure_mono ?_ h
    rintro _ ⟨a, ⟨s, hs, rfl⟩, b, ⟨t, ht, rfl⟩, rfl⟩
    exact ⟨s + t, by rw [hs, ht, add_smul], (pow_add ν s t).symm⟩

instance (w₀ : ι → ℕ) (ν : A) : SetLike.GradedMonoid (add_submonoid_of_weight_and_element w₀ ν) := valuation_graded_monoid w₀ ν

omit [DecidableEq ι] in
theorem valuation_element_power_form {w₀ w : ι → ℕ} (h₀ : w₀ ≠ 0) {ν x : A}
    (hx : x ∈ add_submonoid_of_weight_and_element w₀ ν w) (h0 : x ≠ 0) :
    ∃ s z : ℕ, w = s • w₀ ∧ x = z * ν ^ s := by
  obtain ⟨l, hl⟩ := Function.ne_iff.1 h₀
  suffices H : x = 0 ∨ ∃ s z : ℕ, w = s • w₀ ∧ x = z * ν ^ s from H.resolve_left h0
  clear h0; unfold add_submonoid_of_weight_and_element at hx
  induction hx using AddSubmonoid.closure_induction with
  | mem _ h => obtain ⟨s, hs, rfl⟩ := h; exact .inr ⟨s, 1, hs, by simp⟩
  | zero => exact .inl rfl
  | add a b _ _ iha ihb =>
    rcases iha with rfl | ⟨s, z, hs, rfl⟩
    · simpa using ihb
    rcases ihb with rfl | ⟨t, u, ht, rfl⟩
    · exact .inr ⟨s, z, hs, by simp⟩
    obtain rfl : s = t := Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hl)
      (by simpa only [Pi.smul_apply, smul_eq_mul] using congrFun (hs.symm.trans ht) l)
    exact .inr ⟨s, z + u, hs, by push_cast; ring⟩

omit [DecidableEq ι] in
theorem coeff_single_mul_expansion (v : tree_node_tree_pullback_submodule dep) (P Q : main_hypotheses_bundle_automorphic_transfer_framework_2 A dep) :
    (P * Q).coeff (Finsupp.single v 1) = P.coeff (Finsupp.single v 1) * constantCoeff Q +
      constantCoeff P * Q.coeff (Finsupp.single v 1) := by
  have key : ∀ R : main_hypotheses_bundle_automorphic_transfer_framework_2 A dep, R.coeff (Finsupp.single v 1) = constantCoeff (pderiv v R) := fun R => by
    rw [constantCoeff_eq, coeff_pderiv]; simp
  rw [key, key, key, Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul]
  ring

omit [DecidableEq ι] in
theorem coeff_single_prod_expansion {β : Type} (v : tree_node_tree_pullback_submodule dep) (s : Finset β) {f : β → main_hypotheses_bundle_automorphic_transfer_framework_2 A dep}
    (hf : ∀ b ∈ s, constantCoeff (f b) = 1) :
    (∏ b ∈ s, f b).coeff (Finsupp.single v 1) = ∑ b ∈ s, (f b).coeff (Finsupp.single v 1) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty, coeff_one, if_neg]
    exact fun h => Finsupp.single_ne_zero.2 one_ne_zero h.symm
  | insert b s hb ih =>
    rw [Finset.forall_mem_insert] at hf
    rw [Finset.prod_insert hb, Finset.sum_insert hb, coeff_single_mul_expansion, ih hf.2, hf.1, map_prod,
      Finset.prod_eq_one hf.2, mul_one, one_mul]

variable [Fact p.Prime] [Fintype ι]

variable (p dep A) in
def all_characters_finset : Submonoid (main_hypotheses_bundle_automorphic_transfer_framework_2 A dep) where
  carrier := {T | multiplicative_evaluation_structure_graded_ideal_witt_constructions_3 p T}
  one_mem' := ⟨map_one _, fun _ _ _ _ _ => by simp only [map_one, mul_one]⟩
  mul_mem' := fun hP hQ =>
    ⟨by rw [map_mul, hP.zero, hQ.zero, one_mul], fun S _ _ x y => by
      simp only [map_mul, hP.add, hQ.add]; ring⟩

omit [DecidableEq ι] [Fintype ι] in
theorem mem_tame_submonoid_iff {T : main_hypotheses_bundle_automorphic_transfer_framework_2 A dep} : T ∈ all_characters_finset p dep A ↔ multiplicative_evaluation_structure_graded_ideal_witt_constructions_3 p T := Iff.rfl

variable (K : Type) [CommRing K] [Algebra K A] {T : main_hypotheses_bundle_automorphic_transfer_framework_2 A dep}

omit [Fact p.Prime] [Fintype ι] in
theorem coeff_mem_graded_set (T : main_hypotheses_bundle_automorphic_transfer_framework_2 A dep) (I : spanning_communicator_condition dep) : T.coeff I ∈ coefficient_submodule p K T (iterated_power_tower_bounded_height_finiteness p I) :=
  Submodule.subset_span ⟨I, rfl, rfl⟩

theorem tame_graded_monoid (h : multiplicative_evaluation_structure_graded_ideal_witt_constructions_3 p T) : SetLike.GradedMonoid (coefficient_submodule p K T) where
  one_mem := by
    simpa only [show T.coeff 0 = 1 from h.zero, map_zero_witt_vector_filtration_construction] using coeff_mem_graded_set (p := p) K T 0
  mul_mem := fun _ _ _ _ hx hy => h.mul_mem_weierstrass_pow K hx hy

theorem tame_coeff_frobenius_power (hp : (p : A) = 0) (h : multiplicative_evaluation_structure_graded_ideal_witt_constructions_3 p T) (l : ι) (h0 : 0 < dep l) (k : ℕ)
    (hk : k < dep l) :
    T.coeff (Finsupp.single (projection_2 l k hk) 1) = T.coeff (Finsupp.single (projection_2 l 0 h0) 1) ^ p ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_one]
  | succ k ih =>
    calc _ = T.coeff (Finsupp.single (projection_2 l k (by omega)) 1) ^ p := (h.frobenius_coeff_shift hp l k 1 hk).symm
      _ = _ := by rw [ih, ← pow_mul, ← pow_succ]

theorem tame_coeff_frobenius_vanishing (hp : (p : A) = 0) (h : multiplicative_evaluation_structure_graded_ideal_witt_constructions_3 p T) (l : ι) (h0 : 0 < dep l) :
    T.coeff (Finsupp.single (projection_2 l 0 h0) 1) ^ p ^ dep l = 0 := by
  obtain ⟨k, hk⟩ : ∃ k, k + 1 = dep l := ⟨dep l - 1, by omega⟩
  have e : p ^ dep l = p ^ k * p := by rw [← hk, pow_succ]
  rw [e, pow_mul, ← tame_coeff_frobenius_power hp h l h0 k (by omega)]
  exact h.frobenius_coeff_top_zero hp (projection_2 l k (by omega)) hk one_ne_zero

end entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.graded_submonoid_weight_frobenius
