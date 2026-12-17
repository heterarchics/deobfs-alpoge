module
public import Mathlib

@[expose] public section

noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.witt_vector_filtration_construction
open MvPolynomial

structure compatible_family_truncated_gauge_approximation (K A W : Type) [CommRing K] [CommRing A] [Algebra K A] [AddCommMonoid W] where
  G : (W → Prop) → Submodule K A
  mono : ∀ {S S' : W → Prop}, (∀ w, S w → S' w) → G S ≤ G S'
  one : ∀ {S : W → Prop}, S 0 → 1 ∈ G S
  mul : ∀ {S S' S'' : W → Prop}, (∀ w w', S w → S' w' → S'' (w + w')) → ∀ {x y : A},
    x ∈ G S → y ∈ G S' → x * y ∈ G S''

variable {K A W : Type} [CommRing K] [CommRing A] [Algebra K A] [AddCommMonoid W]

structure additive_relation {M W : Type} [AddCommMonoid M] [AddCommMonoid W] (R : M → W → Prop) : Prop where
  zero : R 0 0
  add : ∀ a b w w', R a w → R b w' → R (a + b) (w + w')

theorem singleton_predicate_is_admissible : additive_relation fun a w : W => w = a := ⟨rfl, by rintro _ _ _ _ rfl rfl; rfl⟩

namespace compatible_family_truncated_gauge_approximation
variable (F : compatible_family_truncated_gauge_approximation K A W) {M : Type} [AddCommMonoid M] {R : M → W → Prop}

def preimage_2 {W' : Type} [AddCommMonoid W'] (φ : W' →+ W) : compatible_family_truncated_gauge_approximation K A W' where
  G S := F.G fun w => ∃ s, S s ∧ w = φ s
  mono h := F.mono (by rintro _ ⟨s, hs, rfl⟩; exact ⟨s, h s hs, rfl⟩)
  one h := F.one ⟨0, h, by simp⟩
  mul h _ _ := F.mul (by
    rintro _ _ ⟨s, hs, rfl⟩ ⟨t, ht, rfl⟩; exact ⟨s + t, h s t hs ht, (map_add φ s t).symm⟩)

theorem mem_filtration_prod (hR : additive_relation R) {α : Type} (s : Finset α) {a : α → M} {x : α → A}
    (h : ∀ i ∈ s, x i ∈ F.G (R (a i))) : ∏ i ∈ s, x i ∈ F.G (R (∑ i ∈ s, a i)) := by
  induction s using Finset.cons_induction with
  | empty => simpa using F.one hR.zero
  | cons i s hi ih =>
    simp only [Finset.mem_cons, forall_eq_or_imp] at h
    rw [Finset.prod_cons, Finset.sum_cons]
    exact F.mul (hR.add _ _) h.1 (ih h.2)

theorem pow_mem_closed (hR : additive_relation R) {a : M} {x : A} (h : x ∈ F.G (R a)) (n : ℕ) :
    x ^ n ∈ F.G (R (n • a)) := by
  induction n with
  | zero => simpa using F.one hR.zero
  | succ n ih => rw [pow_succ, succ_nsmul]; exact F.mul (hR.add _ _) ih h

theorem integer_scalar_preserves_graded {S : W → Prop} {x : A} (h : x ∈ F.G S) (z : ℕ) : (z : A) * x ∈ F.G S :=
  nsmul_eq_mul z x ▸ nsmul_mem h z

theorem product_in_trivial_graded {α : Type} (s : Finset α) {x : α → A} (h : ∀ i ∈ s, x i ∈ F.G fun _ => True) :
    ∏ i ∈ s, x i ∈ F.G fun _ => True :=
  Finset.prod_induction x _ (fun _ _ => F.mul fun _ _ _ _ => trivial) (F.one trivial) h

theorem power_in_trivial_graded {x : A} (h : x ∈ F.G fun _ => True) (n : ℕ) : x ^ n ∈ F.G fun _ => True := by
  simpa using F.product_in_trivial_graded (Finset.range n) fun _ _ => h

theorem product_minus_one_in_graded {S : W → Prop} (hS : ∀ w w', S w → S (w + w')) {α : Type}
    (s : Finset α) {x : α → A} (h : ∀ i ∈ s, x i - 1 ∈ F.G S) : ∏ i ∈ s, x i - 1 ∈ F.G S := by
  refine Finset.prod_induction x (fun y => y - 1 ∈ F.G S) (fun y z hy hz => ?_) (by simp) h
  rw [show y * z - 1 = (y - 1) * (z - 1) + ((y - 1) + (z - 1)) by ring]
  exact add_mem (F.mul (fun w _ hw _ => hS _ _ hw) hy hz) (add_mem hy hz)

theorem product_difference_in_graded {R' : M → W → Prop} (hR : additive_relation R) (hle : ∀ a w, R' a w → R a w)
    (hR' : ∀ a b w w', R' a w → R b w' → R' (a + b) (w + w')) {α : Type} (s : Finset α) {a : α → M}
    {x y : α → A} (hy : ∀ i ∈ s, y i ∈ F.G (R (a i))) (hxy : ∀ i ∈ s, x i - y i ∈ F.G (R' (a i))) :
    ∏ i ∈ s, x i - ∏ i ∈ s, y i ∈ F.G (R' (∑ i ∈ s, a i)) := by
  have hx : ∀ i ∈ s, x i ∈ F.G (R (a i)) := fun i hi => by
    simpa using add_mem (F.mono (hle _) (hxy i hi)) (hy i hi)
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s hi ih =>
    simp only [Finset.mem_cons, forall_eq_or_imp] at hy hxy hx
    rw [Finset.prod_cons, Finset.prod_cons, Finset.sum_cons, show x i * ∏ j ∈ s, x j - y i *
      ∏ j ∈ s, y j = (x i - y i) * ∏ j ∈ s, x j + y i * (∏ j ∈ s, x j - ∏ j ∈ s, y j) by ring]
    refine add_mem (F.mul (hR' _ _) hxy.1 (F.mem_filtration_prod hR s hx.2)) (F.mul (fun w w' hw hw' => ?_)
      hy.1 (ih hy.2 hxy.2 hx.2))
    rw [add_comm (a i), add_comm w]
    exact hR' _ _ _ _ hw' hw

theorem power_difference_in_graded {R' : M → W → Prop} (hR : additive_relation R) (hle : ∀ a w, R' a w → R a w)
    (hR' : ∀ a b w w', R' a w → R b w' → R' (a + b) (w + w')) {a : M} {x y : A} (hy : y ∈ F.G (R a))
    (hxy : x - y ∈ F.G (R' a)) (n : ℕ) : x ^ n - y ^ n ∈ F.G (R' (n • a)) := by
  have hx : x ∈ F.G (R a) := by simpa using add_mem (F.mono (hle _) hxy) hy
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ, succ_nsmul,
      show x ^ n * x - y ^ n * y = (x ^ n - y ^ n) * x + y ^ n * (x - y) by ring]
    refine add_mem (F.mul (hR' _ _) ih hx) (F.mul (fun w w' hw hw' => ?_) (F.pow_mem_closed hR hy n) hxy)
    rw [add_comm (n • a), add_comm w]
    exact hR' _ _ _ _ hw' hw

variable {σ : Type} {P P' : (σ →₀ ℕ) → W → Prop}

def growth_data_exponential_sum_lattice_energy (P : (σ →₀ ℕ) → W → Prop) (Q : MvPolynomial σ A) : Prop := ∀ I, Q.coeff I ∈ F.G (P I)

variable {F}

theorem growth_data_exponential_sum_lattice_energy.mul (hP : additive_relation P) {Q Q' : MvPolynomial σ A} (h : F.growth_data_exponential_sum_lattice_energy P Q)
    (h' : F.growth_data_exponential_sum_lattice_energy P Q') : F.growth_data_exponential_sum_lattice_energy P (Q * Q') := fun I => by
  classical
  rw [coeff_mul]
  refine Submodule.sum_mem _ fun q hq => ?_
  rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hq]
  exact F.mul (hP.add _ _) (h _) (h' _)

theorem is_witt_vector_one (hP : additive_relation P) : F.growth_data_exponential_sum_lattice_energy P 1 := fun I => by
  classical
  by_cases hI : I = 0
  · subst hI; simpa using F.one hP.zero
  · simp [coeff_one, Ne.symm hI]

theorem growth_data_exponential_sum_lattice_energy.height_prod_le (hP : additive_relation P) {α : Type} (s : Finset α) {Q : α → MvPolynomial σ A}
    (h : ∀ i ∈ s, F.growth_data_exponential_sum_lattice_energy P (Q i)) : F.growth_data_exponential_sum_lattice_energy P (∏ i ∈ s, Q i) :=
  Finset.prod_induction Q (F.growth_data_exponential_sum_lattice_energy P) (fun _ _ => growth_data_exponential_sum_lattice_energy.mul hP) (is_witt_vector_one hP) h

theorem growth_data_exponential_sum_lattice_energy.coeff_product_minus_sum_in_filtration
    (hP' : ∀ I J w w', I ≠ 0 → J ≠ 0 → P I w → P J w' → P' (I + J) (w + w'))
    {Q Q' : MvPolynomial σ A} (h : F.growth_data_exponential_sum_lattice_energy P Q) (h' : F.growth_data_exponential_sum_lattice_energy P Q') (h0 : constantCoeff Q = 1)
    (k_nonneg : constantCoeff Q' = 1) {I : σ →₀ ℕ} (hI : I ≠ 0) :
    (Q * Q').coeff I - (Q.coeff I + Q'.coeff I) ∈ F.G (P' I) := by
  classical
  rw [constantCoeff_eq] at h0 k_nonneg
  have h1 : ((I, 0) : (σ →₀ ℕ) × (σ →₀ ℕ)) ∈ Finset.HasAntidiagonal.antidiagonal I := by simp
  have h2 : ((0, I) : (σ →₀ ℕ) × (σ →₀ ℕ)) ∈
      (Finset.HasAntidiagonal.antidiagonal I).erase (I, 0) := by simp [hI, Ne.symm hI]
  rw [coeff_mul, ← Finset.add_sum_erase _ _ h1, ← Finset.add_sum_erase _ _ h2]
  simp only [h0, k_nonneg, mul_one, one_mul]
  rw [← add_assoc, add_sub_cancel_left]
  refine Submodule.sum_mem _ fun q hq => ?_
  simp only [Finset.mem_erase, Finset.HasAntidiagonal.mem_antidiagonal] at hq
  obtain ⟨zero_character_bounded_denominator, h_q_bound_3, hq⟩ := hq
  have a1 : q.1 ≠ 0 := fun e => zero_character_bounded_denominator (Prod.ext e (by simpa [e] using hq))
  have a2 : q.2 ≠ 0 := fun e => h_q_bound_3 (Prod.ext (by simpa [e] using hq) e)
  rw [← hq]
  exact F.mul (fun w w' => hP' _ _ w w' a1 a2) (h _) (h' _)

theorem growth_data_exponential_sum_lattice_energy.coeff_finset_prod_minus_sum_in_filtration (hP : additive_relation P)
    (hP' : ∀ I J w w', I ≠ 0 → J ≠ 0 → P I w → P J w' → P' (I + J) (w + w')) {α : Type}
    (s : Finset α) {Q : α → MvPolynomial σ A} (h : ∀ i ∈ s, F.growth_data_exponential_sum_lattice_energy P (Q i))
    (h0 : ∀ i ∈ s, constantCoeff (Q i) = 1) {I : σ →₀ ℕ} (hI : I ≠ 0) :
    (∏ i ∈ s, Q i).coeff I - ∑ i ∈ s, (Q i).coeff I ∈ F.G (P' I) := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp [coeff_one, Ne.symm hI]
  | cons i s hi ih =>
    simp only [Finset.mem_cons, forall_eq_or_imp] at h h0
    rw [Finset.prod_cons, Finset.sum_cons]
    have hc : constantCoeff (∏ j ∈ s, Q j) = 1 := by rw [map_prod]; exact Finset.prod_eq_one h0.2
    convert add_mem (growth_data_exponential_sum_lattice_energy.coeff_product_minus_sum_in_filtration hP' h.1 (growth_data_exponential_sum_lattice_energy.height_prod_le hP s h.2) h0.1 hc hI) (ih h.2 h0.2)
      using 1
    ring

end compatible_family_truncated_gauge_approximation

end entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.witt_vector_filtration_construction
