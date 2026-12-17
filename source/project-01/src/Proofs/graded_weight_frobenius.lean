module
public import Proofs.divided_power_submodule

@[expose] public section

noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.graded_submonoid_weight_frobenius
open MvPolynomial

variable {p : ℕ} {ι : Type} [DecidableEq ι] {dep : ι → ℕ} {A : Type} [CommRing A]

def G_base_variable (l : ι) (k : ℕ) (h : k < dep l) : tree_node_tree_pullback_submodule dep := ⟨(l, k), h⟩

theorem weight_zero_is_zero : iterated_power_tower_bounded_height_finiteness p (0 : spanning_communicator_condition dep) = 0 := funext fun _ => map_zero _

theorem map_additive_on_ideal (I J : spanning_communicator_condition dep) : iterated_power_tower_bounded_height_finiteness p (I + J) = iterated_power_tower_bounded_height_finiteness p I + iterated_power_tower_bounded_height_finiteness p J := funext fun _ => map_add _ _ _

theorem weight_map_smul (n : ℕ) (I : spanning_communicator_condition dep) : iterated_power_tower_bounded_height_finiteness p (n • I) = n • iterated_power_tower_bounded_height_finiteness p I := funext fun _ => map_nsmul _ _ _

theorem map_single_ideal (v : tree_node_tree_pullback_submodule dep) (s : ℕ) : iterated_power_tower_bounded_height_finiteness p (Finsupp.single v s) = Pi.single v.1.1 (s * p ^ v.1.2) := by
  funext l
  rw [iterated_power_tower_bounded_height_finiteness, Finsupp.weight_single, Pi.single_apply]
  by_cases h : v.1.1 = l
  · simp [h]
  · simp [h, Ne.symm h]

theorem weight_map_single_of_pair (l : ι) (k : ℕ) (h : k < dep l) (s : ℕ) :
    iterated_power_tower_bounded_height_finiteness p (Finsupp.single (G_base_variable l k h) s) = Pi.single l (s * p ^ k) :=
  map_single_ideal _ _

theorem weight_map_nonzero_support (hp : 0 < p) {I : spanning_communicator_condition dep} (hI : I ≠ 0) : ∃ l, 1 ≤ iterated_power_tower_bounded_height_finiteness p I l := by
  obtain ⟨v, ratio_le_sum_cross⟩ := Finsupp.ne_iff.1 hI
  have e : I - Finsupp.single v 1 + Finsupp.single v 1 = I :=
    tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 ratio_le_sum_cross))
  refine ⟨v.1.1, ?_⟩
  rw [← e, map_additive_on_ideal, map_single_ideal, Pi.add_apply, Pi.single_eq_same, one_mul]
  exact le_add_left (Nat.pow_pos hp)

section iso
variable {σ : Type} [SetLike σ A] [AddSubmonoidClass σ A]

variable (p dep) in
def structure_sigma_decomposition_and_lattice (Φ : (ι → ℕ) → σ) [SetLike.GradedMonoid Φ] : Subsemiring (computable_with_exp_bound A dep) where
  carrier := {P | ∀ I, P.coeff I ∈ Φ (iterated_power_tower_bounded_height_finiteness p I)}
  zero_mem' := fun _ => zero_mem _
  add_mem' := fun hP hQ I => add_mem (hP I) (hQ I)
  one_mem' := fun I => by
    rw [coeff_one]
    split_ifs with h
    · rw [← h, weight_zero_is_zero]; exact SetLike.one_mem_graded Φ
    · exact zero_mem _
  mul_mem' := fun hP hQ I => by
    rw [coeff_mul]
    refine sum_mem fun q hq => ?_
    rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hq, map_additive_on_ideal]
    exact SetLike.mul_mem_graded (hP _) (hQ _)

variable {Φ : (ι → ℕ) → σ} [SetLike.GradedMonoid Φ]

theorem monomial_mem_graded_subring {J : spanning_communicator_condition dep} {a : A} (ha : a ∈ Φ (iterated_power_tower_bounded_height_finiteness p J)) : monomial J a ∈ structure_sigma_decomposition_and_lattice p dep Φ := fun I => by
  rw [coeff_monomial]
  split_ifs with h
  · exact h ▸ ha
  · exact zero_mem _

end iso

def add_submonoid_of_weight_and_element (w₀ : ι → ℕ) (ν : A) (w : ι → ℕ) : AddSubmonoid A :=
  AddSubmonoid.closure {x | ∃ s : ℕ, w = s • w₀ ∧ x = ν ^ s}

omit [DecidableEq ι] in
theorem add_submonoid_graded_instance (w₀ : ι → ℕ) (ν : A) : SetLike.GradedMonoid (add_submonoid_of_weight_and_element w₀ ν) where
  one_mem := AddSubmonoid.subset_closure ⟨0, by simp, by simp⟩
  mul_mem := fun w w' x y hx hy => by
    have := AddSubmonoid.mul_mem_mul hx hy
    rw [add_submonoid_of_weight_and_element, add_submonoid_of_weight_and_element, AddSubmonoid.closure_mul_closure] at this
    refine AddSubmonoid.closure_mono ?_ this
    rintro _ ⟨_, ⟨s, rfl, rfl⟩, _, ⟨t, rfl, rfl⟩, rfl⟩
    exact ⟨s + t, (add_smul _ _ _).symm, (pow_add _ _ _).symm⟩

instance (w₀ : ι → ℕ) (ν : A) : SetLike.GradedMonoid (add_submonoid_of_weight_and_element w₀ ν) := add_submonoid_graded_instance w₀ ν

omit [DecidableEq ι] in
theorem mem_add_submonoid_factorization {w₀ w : ι → ℕ} (h₀ : w₀ ≠ 0) {ν x : A} (hx : x ∈ add_submonoid_of_weight_and_element w₀ ν w) (h0 : x ≠ 0) :
    ∃ s z : ℕ, w = s • w₀ ∧ x = z * ν ^ s := by
  by_cases h : ∃ s : ℕ, w = s • w₀
  · obtain ⟨s, rfl⟩ := h
    have : add_submonoid_of_weight_and_element w₀ ν (s • w₀) ≤ AddSubmonoid.closure {ν ^ s} := by
      refine AddSubmonoid.closure_mono ?_
      rintro _ ⟨t, ht, rfl⟩
      obtain ⟨l, hl⟩ := Function.ne_iff.1 h₀
      rw [Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hl) (congrFun ht l), Set.mem_singleton_iff]
    obtain ⟨z, rfl⟩ := AddSubmonoid.mem_closure_singleton.1 (this hx)
    exact ⟨s, z, rfl, nsmul_eq_mul _ _⟩
  · have : add_submonoid_of_weight_and_element w₀ ν w ≤ ⊥ := AddSubmonoid.closure_le.2 fun _ ⟨s, hs, _⟩ => absurd ⟨s, hs⟩ h
    exact absurd (AddSubmonoid.mem_bot.1 (this hx)) h0

omit [DecidableEq ι] in
theorem coeff_single_one_mul_graded_submonoid_weight_frobenius (v : tree_node_tree_pullback_submodule dep) (P Q : computable_with_exp_bound A dep) :
    (P * Q).coeff (Finsupp.single v 1) =
      P.coeff (Finsupp.single v 1) * constantCoeff Q + constantCoeff P * Q.coeff (Finsupp.single v 1) := by
  have key : ∀ R : computable_with_exp_bound A dep, R.coeff (Finsupp.single v 1) = constantCoeff (pderiv v R) := fun R => by
    rw [constantCoeff_eq, coeff_pderiv]; simp
  rw [key, key, key, Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul]
  ring

omit [DecidableEq ι] in
theorem coeff_single_one_prod {β : Type} (v : tree_node_tree_pullback_submodule dep) (s : Finset β) {f : β → computable_with_exp_bound A dep}
    (hf : ∀ b ∈ s, constantCoeff (f b) = 1) :
    (∏ b ∈ s, f b).coeff (Finsupp.single v 1) = ∑ b ∈ s, (f b).coeff (Finsupp.single v 1) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [coeff_one, (Finsupp.single_ne_zero.2 one_ne_zero).symm]
  | insert b s hb ih =>
    have hs : ∀ b ∈ s, constantCoeff (f b) = 1 := fun b h => hf b (Finset.mem_insert_of_mem h)
    rw [Finset.prod_insert hb, Finset.sum_insert hb, coeff_single_one_mul_graded_submonoid_weight_frobenius, ih hs, map_prod,
      Finset.prod_eq_one hs, hf b (Finset.mem_insert_self _ _), mul_one, one_mul]

variable [Fact p.Prime] [Fintype ι]

variable (p dep A) in
def gauss_sum_vanishing_gauss_sum_quadratic_forms : Submonoid (computable_with_exp_bound A dep) where
  carrier := {T | multiplicative_evaluation_structure_graded_ideal_witt_constructions_2 p T}
  one_mem' := ⟨map_one _, fun _ _ _ _ _ => by simp⟩
  mul_mem' := fun hP hQ =>
    ⟨by rw [map_mul, hP.zero, hQ.zero, mul_one], fun S _ _ x y => by
      rw [map_mul, map_mul, map_mul, hP.add, hQ.add]; ring⟩

omit [DecidableEq ι] [Fintype ι] in
theorem mem_tame_submonoid_iff {T : computable_with_exp_bound A dep} : T ∈ gauss_sum_vanishing_gauss_sum_quadratic_forms p dep A ↔ multiplicative_evaluation_structure_graded_ideal_witt_constructions_2 p T := Iff.rfl

variable (K : Type) [CommRing K] [Algebra K A] {T : computable_with_exp_bound A dep}

omit [Fact p.Prime] [Fintype ι] in
theorem coeff_mem_graded_set (T : computable_with_exp_bound A dep) (I : spanning_communicator_condition dep) : T.coeff I ∈ divided_power_coefficient_submodule p K T (iterated_power_tower_bounded_height_finiteness p I) :=
  Submodule.subset_span ⟨I, rfl, rfl⟩

theorem graded_monoid_instance (h : multiplicative_evaluation_structure_graded_ideal_witt_constructions_2 p T) : SetLike.GradedMonoid (divided_power_coefficient_submodule p K T) where
  one_mem := by
    have := coeff_mem_graded_set (p := p) K T 0
    rwa [weight_zero_is_zero, ← constantCoeff_eq, h.zero] at this
  mul_mem := fun _ _ _ _ hx hy => h.mul_mem_weierstrass_pow K hx hy

theorem coeff_single_power_relation (hp : (p : A) = 0) (h : multiplicative_evaluation_structure_graded_ideal_witt_constructions_2 p T) (l : ι) (h0 : 0 < dep l) (k : ℕ) (hk : k < dep l) :
    T.coeff (Finsupp.single (G_base_variable l k hk) 1) = T.coeff (Finsupp.single (G_base_variable l 0 h0) 1) ^ p ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_mul, ← ih (by omega)]
    exact (h.divided_power_coeff_p_frobenius hp l k 1 hk).symm

theorem coeff_single_nilpotent (hp : (p : A) = 0) (h : multiplicative_evaluation_structure_graded_ideal_witt_constructions_2 p T) (l : ι) (h0 : 0 < dep l) :
    T.coeff (Finsupp.single (G_base_variable l 0 h0) 1) ^ p ^ dep l = 0 := by
  obtain ⟨k, hk⟩ : ∃ k, dep l = k + 1 := ⟨dep l - 1, by omega⟩
  have := h.divided_power_coeff_p_vanishes_at_max hp (G_base_variable l k (by omega)) hk.symm one_ne_zero
  rw [coeff_single_power_relation hp h l h0, ← pow_mul, ← pow_succ, ← hk] at this
  exact this

end entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.graded_submonoid_weight_frobenius
