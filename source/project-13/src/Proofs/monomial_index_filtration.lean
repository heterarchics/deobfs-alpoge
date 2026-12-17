import Proofs.witt_vector_filtration_poly

noncomputable section
namespace bounded_height_framework.witt_vector_valuation_filtration
open MvPolynomial entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions bounded_height_framework.V bounded_height_framework.V.four_distinct_indices
open bounded_height_framework.height_bound_implications.shift_invariance_bounds (witt_mv_polynomial)
open bounded_height_framework.height_bound_implications.Core (witt_vector_truncation_agreement_core_diophantine_approximation)
open bounded_height_framework.V.auxiliary_decomposition_data_height_bound_specialization (witt_vector_weight_submodule coeff_bound_witt_vector_valuation_filtration_2)
open Fintype (card)

namespace witt_frobenius_filtration

section fractional_ideal_integrality_quotient_norm_decomposition_2
variable {p m Γ : ℕ} {κ S : Type} [CommRing S]

def ideal_of_high_index_monomials (p m Γ : ℕ) (κ S : Type) [CommRing S] (B : ℕ) :
    Ideal (computable_with_exp_bound S fun _ : κ => m + 1) :=
  Ideal.span ((fun a => monomial a (1 : S)) '' {a | B ≤ index p m Γ a})

lemma mem_ideal_iff_support_index_bound {B : ℕ} {P : computable_with_exp_bound S fun _ : κ => m + 1} :
    P ∈ ideal_of_high_index_monomials p m Γ κ S B ↔ ∀ a ∈ P.support, B ≤ index p m Γ a := by
  unfold ideal_of_high_index_monomials
  rw [mem_ideal_span_monomial_image]
  refine ⟨fun h a ha => ?_, fun h a ha => ⟨a, h a ha, le_rfl⟩⟩
  obtain ⟨b, hb, hba⟩ := h a ha
  refine le_trans hb ?_
  unfold index
  rw [← tsub_add_cancel_of_le hba, map_add]
  exact Nat.le_add_left _ _

lemma coeff_zero_below_index_bound {B : ℕ} {P : computable_with_exp_bound S fun _ : κ => m + 1}
    (hP : P ∈ ideal_of_high_index_monomials p m Γ κ S B) {I : grid_index_type fun _ : κ => m + 1} (hI : index p m Γ I < B) :
    P.coeff I = 0 := by
  by_contra h
  exact absurd (mem_ideal_iff_support_index_bound.mp hP I (mem_support_iff.mpr h)) (not_le.mpr hI)

lemma index_additive_witt_frobenius_filtration (a b : grid_index_type fun _ : κ => m + 1) :
    index p m Γ (a + b) = index p m Γ a + index p m Γ b := by
  unfold index; rw [map_add]

lemma index_positive_for_nonzero [Fact p.Prime] (hΓ : 2 * m + 2 ≤ Γ) {a : grid_index_type fun _ : κ => m + 1}
    (ha : a ≠ 0) : 0 < index p m Γ a := by
  obtain ⟨v, boolean_component_weight⟩ := Finsupp.ne_iff.mp ha
  unfold index
  rw [Finsupp.weight_apply]
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum
    (f := fun v => a v • (p ^ v.1.2 * (Γ - 2 * v.1.2))) (fun _ _ => Nat.zero_le _)
    (Finsupp.mem_support_iff.mpr boolean_component_weight))
  have h2 : v.1.2 < m + 1 := v.2
  have : 0 < Γ - 2 * v.1.2 := by omega
  have hv' : a v ≠ 0 := by simpa using boolean_component_weight
  exact Nat.mul_pos (Nat.pos_of_ne_zero hv')
    (Nat.mul_pos (pow_pos (Nat.Prime.pos Fact.out) _) this)

def min_index_bound (p m Γ : ℕ) {κ S : Type} [CommRing S] (w : ℕ) (P : computable_with_exp_bound S fun _ : κ => m + 1) :
    Prop :=
  ∀ a ∈ P.support, w ≤ index p m Γ a

lemma min_index_bound.mul {a b : ℕ} {P P' : computable_with_exp_bound S fun _ : κ => m + 1}
    (hP : min_index_bound p m Γ a P) (hP' : min_index_bound p m Γ b P') :
        min_index_bound p m Γ (a + b) (P * P') := by
  classical
  intro c hc
  obtain ⟨c₁, h₁, c₂, h₂, rfl⟩ := Finset.mem_add.mp (support_mul P P' hc)
  rw [index_additive_witt_frobenius_filtration]
  exact Nat.add_le_add (hP c₁ h₁) (hP' c₂ h₂)

lemma min_index_bound.pow {a : ℕ} {P : computable_with_exp_bound S fun _ : κ => m + 1} (hP : min_index_bound p m Γ a P)
    (n : ℕ) : min_index_bound p m Γ (n * a) (P ^ n) := by
  induction n with
  | zero =>
    intro c hc
    simp
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul]
    exact ih.mul hP

lemma no_constant_term_implies_index_one [Fact p.Prime] (hΓ : 2 * m + 2 ≤ Γ) {P : computable_with_exp_bound S fun _ : κ => m + 1}
    (hP : constantCoeff P = 0) : min_index_bound p m Γ 1 P := by
  intro a ha
  have : a ≠ 0 := by
    rintro rfl
    exact (mem_support_iff.mp ha) (by rw [← constantCoeff_eq]; exact hP)
  exact index_positive_for_nonzero hΓ this

lemma pow_B_in_ideal [Fact p.Prime] (hΓ : 2 * m + 2 ≤ Γ) {P : computable_with_exp_bound S fun _ : κ => m + 1}
    (hP : constantCoeff P = 0) (B : ℕ) : P ^ B ∈ ideal_of_high_index_monomials p m Γ κ S B := by
  rw [mem_ideal_iff_support_index_bound]
  intro a ha
  have := ((no_constant_term_implies_index_one (p := p) hΓ hP).pow B) a ha
  simpa using this

private lemma unit_in_weighted_ideal_quotient [Fact p.Prime] (hΓ : 2 * m + 2 ≤ Γ) {B : ℕ}
    {b : computable_with_exp_bound S fun _ : κ => m + 1} (hb : IsUnit (constantCoeff b)) :
    IsUnit (Ideal.Quotient.mk (ideal_of_high_index_monomials p m Γ κ S B) b) := by
  have hu : IsUnit (Ideal.Quotient.mk (ideal_of_high_index_monomials p m Γ κ S B) (C (constantCoeff b))) :=
    hb.map ((Ideal.Quotient.mk _).comp C)
  have hn : IsNilpotent (Ideal.Quotient.mk (ideal_of_high_index_monomials p m Γ κ S B) (b - C (constantCoeff b))) :=
    ⟨B, by
      rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
      exact pow_B_in_ideal hΓ (by simp) B⟩
  have := hn.isUnit_add_left_of_commute hu (Commute.all _ _)
  rwa [← map_add, add_sub_cancel] at this

end fractional_ideal_integrality_quotient_norm_decomposition_2

section Vanishing
variable {p : ℕ} [Fact p.Prime] {m Γ : ℕ} {K S κ : Type} [Field K] [CharP K p] [CommRing S]
  [Algebra K S]

def filtration_by_integer (K S : Type) [Field K] [CommRing S] [Algebra K S] (z : ℤ) : Submodule K S :=
  if 0 ≤ z then ⊤ else ⊥

lemma filtration_monotone_witt_frobenius_filtration : Monotone (filtration_by_integer K S) := by
  intro a b hab
  unfold filtration_by_integer
  split_ifs with ha hb hb
  · exact le_rfl
  · omega
  · exact bot_le
  · exact le_rfl

lemma one_in_filtration_zero_witt_frobenius_filtration : (1 : S) ∈ filtration_by_integer K S 0 := by
  simp [filtration_by_integer]

lemma support_mul_le_add (a b : ℤ) : filtration_by_integer K S a * filtration_by_integer K S b ≤ filtration_by_integer K S (a + b) := by
  unfold filtration_by_integer
  split_ifs with ha hb hab hab <;> simp_all
  omega

def weight_function_witt_vector_truncation_divisibility (p m Γ : ℕ) {κ : Type} (v : tree_node_tree_pullback_submodule fun _ : κ => m + 1) : ℤ :=
  ((p ^ v.1.2 * (Γ - 2 * v.1.2) : ℕ) : ℤ)

lemma weight_eq_index (I : grid_index_type fun _ : κ => m + 1) :
    Finsupp.weight (weight_function_witt_vector_truncation_divisibility p m Γ) I = (index p m Γ I : ℤ) := by
  simp only [index, weight_function_witt_vector_truncation_divisibility, Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, nsmul_eq_mul,
    smul_eq_mul, Nat.cast_mul]

lemma support_neg_zero {z : ℤ} {s : S} (h : s ∈ filtration_by_integer K S z) (hz : z < 0) :
    s = 0 := by
  unfold filtration_by_integer at h
  rw [if_neg (by omega)] at h
  exact (Submodule.mem_bot K).mp h
end Vanishing

section Error
variable {p : ℕ} [Fact p.Prime] {m Γ : ℕ} {K S κ : Type} [Field K] [CharP K p] [CommRing S]
  [Algebra K S]

def coeff_in_support_range (p m Γ : ℕ) (K : Type) {S κ : Type} [Field K] [CommRing S] [Algebra K S]
    (γ : ℤ) (a : WittVector p (computable_with_exp_bound S fun _ : κ => m + 1)) : Prop :=
  ∀ j ≤ m, ∀ I, (a.coeff j).coeff I ∈
    filtration_by_integer K S (Finsupp.weight (weight_function_witt_vector_truncation_divisibility p m Γ) I - p ^ j * (γ - 2 * j))

lemma map_C_satisfies_coeff_bound (a : WittVector p S) :
    coeff_in_support_range p m Γ K (κ := κ) 0 (WittVector.map (C : S →+* computable_with_exp_bound S fun _ : κ => m + 1) a) := by
  classical
  intro j hj I
  rw [WittVector.map_coeff, coeff_C]
  split_ifs with h
  · subst h
    unfold filtration_by_integer
    rw [if_pos]
    · exact Submodule.mem_top
    · simp only [map_zero, zero_sub]
      have : (0 : ℤ) ≤ (p : ℤ) ^ j := by positivity
      nlinarith
  · exact Submodule.zero_mem _

omit [Fact p.Prime] in
lemma witt_polynomial_coeff (v : tree_node_tree_pullback_submodule fun _ : κ => m + 1) :
    (teichm_ller_lift p (fun _ : κ => m + 1) S v.1.1).coeff v.1.2 = X v := by
  simp only [teichm_ller_lift, WittVector.coeff_mk, dif_pos v.2]
  rfl

lemma teichmuller_satisfies_coeff_bound (hΓ : 2 * m + 2 ≤ Γ) (o : κ) :
    coeff_in_support_range p m Γ K (κ := κ) Γ (teichm_ller_lift p (fun _ : κ => m + 1) S o) := by
  classical
  intro j hj I
  obtain ⟨v, boolean_component_weight⟩ : ∃ v : tree_node_tree_pullback_submodule fun _ : κ => m + 1, v.1 = (o, j) :=
    ⟨⟨(o, j), Nat.lt_succ_of_le hj⟩, rfl⟩
  have ho : o = v.1.1 := by rw [boolean_component_weight]
  have index_bound : j = v.1.2 := by rw [boolean_component_weight]
  rw [ho, index_bound, witt_polynomial_coeff v, coeff_X']
  split_ifs with h
  · subst h
    unfold filtration_by_integer
    rw [if_pos]
    · exact Submodule.mem_top
    · simp only [Finsupp.weight_apply, Finsupp.sum_single_index, zero_smul, one_smul, weight_function_witt_vector_truncation_divisibility]
      have h2 : 2 * v.1.2 ≤ Γ := by have := v.2; simp at this; omega
      push_cast [Nat.cast_sub h2]
      simp
  · exact Submodule.zero_mem _

lemma coeff_in_support_range.linear_map_coeff_vanishes {γ : ℤ} {a : WittVector p (computable_with_exp_bound S fun _ : κ => m + 1)}
    (h : coeff_in_support_range p m Γ K γ a) {j : ℕ} (hj : j ≤ m) {I : grid_index_type fun _ : κ => m + 1}
    (hI : (index p m Γ I : ℤ) < p ^ j * (γ - 2 * j)) : (a.coeff j).coeff I = 0 := by
  refine support_neg_zero (h j hj I) ?_
  rw [weight_eq_index]
  omega

include K in
lemma neg_verschiebung_coeff_in_ideal (hSub : matrix_proportionality) (hΓ : 2 * m + 2 ≤ Γ) (o : κ)
    (b : WittVector p S) (n B : ℕ) (hn : B < n) {j : ℕ} (hj : j ≤ m) :
    ((-(WittVector.map (C : S →+* computable_with_exp_bound S fun _ : κ => m + 1) b * teichm_ller_lift p (fun _ : κ => m + 1) S o)) ^
      n).coeff j ∈ ideal_of_high_index_monomials p m Γ κ S B := by
  obtain ⟨bound_add_diophantine_approximation_bounds_7, hmul, -⟩ := hSub p m K S κ (filtration_by_integer K S) (weight_function_witt_vector_truncation_divisibility p m Γ) filtration_monotone_witt_frobenius_filtration
    one_in_filtration_zero_witt_frobenius_filtration support_mul_le_add
  have hh : coeff_in_support_range p m Γ K (κ := κ) Γ
      (-(WittVector.map (C : S →+* computable_with_exp_bound S fun _ : κ => m + 1) b * teichm_ller_lift p
          (fun _ : κ => m + 1) S o)) := by
    have := hmul 0 Γ _ _ (map_C_satisfies_coeff_bound (K := K) (Γ := Γ) b) (teichmuller_satisfies_coeff_bound (K := K) (S := S) hΓ o)
    rw [zero_add] at this
    exact (bound_add_diophantine_approximation_bounds_7 _ _ _ this this).2
  have house_pow_le_pow_house : ∀ r : ℕ, coeff_in_support_range p m Γ K (κ := κ) ((r : ℤ) * Γ)
      ((-(WittVector.map (C : S →+* computable_with_exp_bound S fun _ : κ => m + 1) b * teichm_ller_lift p (fun _ : κ => m + 1) S o)) ^
        r) := by
    intro r
    induction r with
    | zero =>
      have := map_C_satisfies_coeff_bound (K := K) (Γ := Γ) (m := m) (κ := κ) (1 : WittVector p S)
      simpa using this
    | succ r ih =>
      have := hmul _ _ _ _ ih hh
      rw [pow_succ, show (((r + 1 : ℕ) : ℤ) * Γ) = (r : ℤ) * Γ + Γ by push_cast; ring]
      exact this
  rw [mem_ideal_iff_support_index_bound]
  intro I hI
  by_contra hlt
  push Not at hlt
  refine (mem_support_iff.mp hI) ((house_pow_le_pow_house n).linear_map_coeff_vanishes hj ?_)
  have h1 : (1 : ℤ) ≤ (p : ℤ) ^ j := one_le_pow₀ (by exact_mod_cast (Fact.out : p.Prime).one_le)
  have h2 : (n : ℤ) ≤ (n : ℤ) * Γ - 2 * j := by
    have : (2 * j + 2 : ℤ) ≤ Γ := by exact_mod_cast (by omega : 2 * j + 2 ≤ Γ)
    have quadratic_form_real_part_nonnegativity : (1 : ℤ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    nlinarith
  have h3 : (index p m Γ I : ℤ) < n := by exact_mod_cast (by omega : index p m Γ I < n)
  have h4 : (0 : ℤ) ≤ (n : ℤ) * Γ - 2 * j := by
    have : (0 : ℤ) ≤ n := by positivity
    linarith
  nlinarith
end Error

section filtration_data_structure_submodule_filtration_floor_decomposition
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {S ι : Type} [CommRing S]

private lemma equiv_iff_truncate_eq {A : Type} [CommRing A] {n : ℕ} {a b : WittVector p A} :
    witt_vector_truncation_agreement_core_diophantine_approximation n a b ↔ WittVector.truncate n a = WittVector.truncate n b := by
  constructor
  · intro h
    ext j
    simp only [WittVector.coeff_truncate]
    exact h j j.2
  · intro h j hj
    have := congrArg (fun z => TruncatedWittVector.coeff ⟨j, hj⟩ z) h
    simpa only [WittVector.coeff_truncate] using this

lemma truncate_eq_zero_of_coeffs_zero {A : Type} [CommRing A] {n : ℕ} {a : WittVector p A}
    (h : ∀ j < n, a.coeff j = 0) : WittVector.truncate n a = 0 := by
  ext j
  rw [WittVector.coeff_truncate, h j j.2]
  simp

lemma comm_ring_rearrangement_identity {R : Type} [CommRing R] (X U U' E T P G : R) (a b : ℕ)
    (hx : X * U ^ b = U ^ a * U') (hg : T * P = G) :
    X * (P ^ a * T ^ b) * E * (U * P) ^ b = (U * P) ^ a * (U' * E) * G ^ b := by
  rw [← hg, mul_pow, mul_pow, mul_pow]
  calc X * (P ^ a * T ^ b) * E * (U ^ b * P ^ b) = (X * U ^ b) * P ^ a * E * (T ^ b * P ^ b) := by
        ring
    _ = _ := by rw [hx]; ring

lemma ghost_map_commutation (x u' : tree_lift_data p ι S) (u u₁ : WittVector p S) (e : ι → ℤ) (δ n : ℕ)
    (hu : u * u₁ = 1) (hxu : ∀ l, x l * u ^ (-e l).toNat = u ^ (e l).toNat * u' l) (l : ι) :
    let C' := WittVector.map (C : S →+* computable_with_exp_bound S fun _ : Option ι => m + 1)
    let h := (δ : WittVector p (computable_with_exp_bound S fun _ : Option ι => m + 1)) * C' u₁ *
      teichm_ller_lift p (fun _ : Option ι => m + 1) S none
    teichmuller_lift_component p m x u₁ e δ n l *
        (C' u + (δ : WittVector p (computable_with_exp_bound S fun _ : Option ι => m + 1)) * teichm_ller_lift p
            (fun _ : Option ι => m + 1) S none) ^ (-e l).toNat =
      (C' u + (δ : WittVector p (computable_with_exp_bound S fun _ : Option ι => m + 1)) * teichm_ller_lift p
          (fun _ : Option ι => m + 1) S none) ^ (e l).toNat *
        (C' (u' l) * (1 + teichm_ller_lift p (fun _ : Option ι => m + 1) S (some l))) *
        (1 - (-h) ^ n) ^ (-e l).toNat := by
  intro C' h
  have hU : C' u + (δ : WittVector p (computable_with_exp_bound S fun _ : Option ι => m + 1)) * teichm_ller_lift p
      (fun _ : Option ι => m + 1) S none = C' u * (1 + h) := by
    have : C' u * C' u₁ = 1 := by rw [← map_mul, hu, map_one]
    simp only [h]
    linear_combination (-(δ : WittVector p (computable_with_exp_bound S fun _ : Option ι => m + 1)) * teichm_ller_lift p
        (fun _ : Option ι => m + 1) S none) * this
  have hx : C' (x l) * C' u ^ (-e l).toNat = C' u ^ (e l).toNat * C' (u' l) := by
    rw [← map_pow, ← map_mul, hxu l, map_mul, map_pow]
  have hg : (∑ i ∈ Finset.range n, (-h) ^ i) * (1 + h) = 1 - (-h) ^ n := by
    have := mul_neg_geom_sum (-h) n
    rw [sub_neg_eq_add] at this
    rw [mul_comm, this]
  rw [hU]
  exact comm_ring_rearrangement_identity _ _ _ _ _ _ _ _ _ hx hg
end filtration_data_structure_submodule_filtration_floor_decomposition

section hensel_lift_transcendence
variable {p : ℕ} [Fact p.Prime] {m Γ : ℕ} {K S ι : Type} [Field K] [CommRing S] [Algebra K S]

def constant_coeff_ring_hom (p m : ℕ) [Fact p.Prime] (S κ : Type) [CommRing S] :
    WittVector p (computable_with_exp_bound S fun _ : κ => m + 1) →+* S :=
  MvPolynomial.constantCoeff.comp WittVector.constantCoeff

lemma constant_coeff_ring_hom_map_C {κ : Type} (a : WittVector p S) :
    constant_coeff_ring_hom p m S κ (WittVector.map C a) = a.coeff 0 := by
  simp [constant_coeff_ring_hom, WittVector.constantCoeff_apply, WittVector.map_coeff]

lemma constant_coeff_ring_hom_teichmuller_zero {κ : Type} (o : κ) :
    constant_coeff_ring_hom p m S κ (teichm_ller_lift p (fun _ : κ => m + 1) S o) = 0 := by
  obtain ⟨v, boolean_component_weight⟩ : ∃ v : tree_node_tree_pullback_submodule fun _ : κ => m + 1, v.1 = (o, 0) := ⟨⟨(o, 0), Nat.succ_pos m⟩, rfl⟩
  have ho : o = v.1.1 := by rw [boolean_component_weight]
  have h0 : (0 : ℕ) = v.1.2 := by rw [boolean_component_weight]
  simp only [constant_coeff_ring_hom, RingHom.comp_apply, WittVector.constantCoeff_apply]
  rw [ho, h0, witt_polynomial_coeff v, constantCoeff_X]

lemma sum_zero_pow_range_eq_one {A : Type} [CommRing A] {n : ℕ} (hn : 0 < n) :
    ∑ i ∈ Finset.range n, (0 : A) ^ i = 1 := by
  rw [Finset.sum_eq_single 0]
  · simp
  · intro i _ hi; simp [hi]
  · intro h; exact absurd (Finset.mem_range.mpr hn) h

lemma coeff_zero_of_mapped_witt_vector (x : tree_lift_data p ι S) (u₁ : WittVector p S) (e : ι → ℤ) (δ n : ℕ)
    (hn : 0 < n) (l : ι) :
    constant_coeff_ring_hom p m S (Option ι) (teichmuller_lift_component p m x u₁ e δ n l) = (x l).coeff 0 := by
  simp only [teichmuller_lift_component, unit_correction_factor, map_mul, map_add, map_pow, map_sum, map_neg,
    map_one, constant_coeff_ring_hom_map_C, constant_coeff_ring_hom_teichmuller_zero, mul_zero, add_zero, neg_zero, one_pow, one_mul,
    mul_one, sum_zero_pow_range_eq_one hn]
end hensel_lift_transcendence

section Identity
variable {p : ℕ} [Fact p.Prime] {m Γ : ℕ} {K S ι : Type} [Field K] [CharP K p] [CommRing S]
  [Algebra K S] [Fintype ι]

def witt_vector_shifted_sum (p m : ℕ) [Fact p.Prime] {S : Type} (ι : Type) [CommRing S] (u : WittVector p S)
    (δ : ℕ) : WittVector p (computable_with_exp_bound S fun _ : Option ι => m + 1) :=
  WittVector.map C u + (δ : WittVector p (computable_with_exp_bound S fun _ : Option ι => m + 1)) *
    teichm_ller_lift p (fun _ : Option ι => m + 1) S none

def witt_vector_component_scaled (p m : ℕ) [Fact p.Prime] {S ι : Type} [CommRing S] (u' : tree_lift_data p ι S) :
    tree_lift_data p ι (computable_with_exp_bound S fun _ : Option ι => m + 1) := fun l =>
  WittVector.map C (u' l) * (1 + teichm_ller_lift p (fun _ : Option ι => m + 1) S (some l))

def teichmuller_approx_def (p m : ℕ) [Fact p.Prime] {S ι : Type} [CommRing S] (n : ℕ) (t : tree_lift_data p ι S) :
    ι → computable_with_exp_bound S fun _ : Option ι => m + 1 := fun l =>
  C ((t l).coeff 0) * ∑ i ∈ Finset.range n,
      (-(teichm_ller_lift p (fun _ : Option ι => m + 1) S (some l)).coeff 0) ^ i

omit [CharP K p] [Fintype ι] in
lemma algebra_map_preserves_evaluation {T T' : Type} [CommRing T] [Algebra K T] [CommRing T'] [Algebra K T']
    {dep : ι → ℕ} (f : T →ₐ[K] T') (x : tree_lift_data p ι T) (Q : computable_with_exp_bound K dep) :
    f (ev K dep x Q) = ev K dep (tree_lift_data.map f.toRingHom x) Q := by
  unfold ev tree_lift_data.map
  rw [← AlgHom.comp_apply, comp_aeval]
  congr 1

lemma ideal_quotient_evaluation_identity_witt_frobenius_filtration_3 (hSub : matrix_proportionality) (hΓ : 2 * m + 2 ≤ Γ) {B n : ℕ} (hn : B < n)
    (Q : witt_mv_polynomial K (m + 1) ι) (D N ε : ℕ) (e : ι → ℤ) (R : computable_with_exp_bound K fun _ : Option ι ⊕ ι => m + 1)
    (hR : ∀ (A : Type) [CommRing A] [Algebra K A] (x u' : tree_lift_data p ι A) (u : WittVector p A)
        (t : ι → A),
      (∀ l, IsUnit ((x l).coeff 0)) → IsUnit (u.coeff 0) →
          (∀ l, t l * (u' l).coeff 0 = u.coeff 0 ^ ε) →
      (∀ l, witt_vector_truncation_agreement_core_diophantine_approximation (m + 1) (x l * u ^ (-e l).toNat) (u ^ (e l).toNat * u' l)) →
      u.coeff 0 ^ (N * p ^ m) * ev K _ x Q = (∏ l, (x l).coeff 0) ^ (D * p ^ m) *
        ev K _ (Sum.elim (fun o : Option ι => o.elim u u') fun l =>
            WittVector.teichmuller p (t l)) R)
    (x u' t : tree_lift_data p ι S) (u u₁ : WittVector p S) (δ : ℕ) (hu : u * u₁ = 1)
    (hx : ∀ l, IsUnit ((x l).coeff 0)) (hu0 : IsUnit (u.coeff 0)) (ht : ∀ l, t l * u' l = u ^ ε)
    (hxu : ∀ l, x l * u ^ (-e l).toNat = u ^ (e l).toNat * u' l) (hεδ : ε = 0 ∨ δ = 0) :
    Ideal.Quotient.mk (ideal_of_high_index_monomials p m Γ (Option ι) S B)
        ((witt_vector_shifted_sum p m ι u δ).coeff 0 ^ (N * p ^ m) * evaluated_lifted_polynomial p m Q x u₁ e δ n) =
      Ideal.Quotient.mk (ideal_of_high_index_monomials p m Γ (Option ι) S B)
        ((∏ l, (teichmuller_lift_component p m x u₁ e δ n l).coeff 0) ^ (D * p ^ m) *
          ev K _ (Sum.elim (fun o : Option ι => o.elim (witt_vector_shifted_sum p m ι u δ) (witt_vector_component_scaled p m u'))
            fun l => WittVector.teichmuller p (teichmuller_approx_def p m n t l)) R) := by
  set J := ideal_of_high_index_monomials p m Γ (Option ι) S B with left_kernel_of_one_minus_eps
  set mk := Ideal.Quotient.mk J with main_conjunction_third_group_holds
  have quadratic_form_real_part_nonnegativity : 0 < n := by omega
  have house_zero_eq_zero_house_function_and_theta_polynomials : ∀ w : WittVector p (computable_with_exp_bound S fun _ : Option ι => m + 1),
      constantCoeff (w.coeff 0) = constant_coeff_ring_hom p m S (Option ι) w := fun w => rfl
  have hxU : ∀ l, IsUnit ((tree_lift_data.map mk (teichmuller_lift_component p m x u₁ e δ n) l).coeff 0) := fun l => by
    rw [tree_lift_data.map, WittVector.map_coeff]
    exact unit_in_weighted_ideal_quotient hΓ (by
        rw [house_zero_eq_zero_house_function_and_theta_polynomials, coeff_zero_of_mapped_witt_vector _ _ _ _ _ quadratic_form_real_part_nonnegativity]; exact hx l)
  have u_le_u_sq : IsUnit ((WittVector.map mk (witt_vector_shifted_sum p m ι u δ)).coeff 0) := by
    rw [WittVector.map_coeff]
    refine unit_in_weighted_ideal_quotient hΓ ?_
    rw [house_zero_eq_zero_house_function_and_theta_polynomials]
    simp only [witt_vector_shifted_sum, map_add, map_mul, map_natCast, constant_coeff_ring_hom_map_C, constant_coeff_ring_hom_teichmuller_zero, mul_zero,
        add_zero]
    exact hu0
  have h_coeff_in_j : ∀ l, ((-(teichm_ller_lift p (fun _ : Option ι => m + 1) S (some l)).coeff 0) ^ n) ∈ J :=
      fun l => by
    have hc : constantCoeff (-(teichm_ller_lift p (fun _ : Option ι => m + 1) S (some l)).coeff 0) = 0 := by
      rw [map_neg, house_zero_eq_zero_house_function_and_theta_polynomials, constant_coeff_ring_hom_teichmuller_zero, neg_zero]
    rw [show n = B + (n - B) by omega, pow_add]
    exact Ideal.mul_mem_right _ _ (pow_B_in_ideal hΓ hc B)
  have htU : ∀ l, mk (teichmuller_approx_def p m n t l) * (tree_lift_data.map mk (witt_vector_component_scaled p m u') l).coeff 0 =
      (WittVector.map mk (witt_vector_shifted_sum p m ι u δ)).coeff 0 ^ ε := fun l => by
    have h0 : (t l).coeff 0 * (u' l).coeff 0 = u.coeff 0 ^ ε := by
      have := congrArg (fun z => WittVector.constantCoeff z) (ht l)
      simp only [map_mul, map_pow, WittVector.constantCoeff_apply] at this
      exact this
    rw [tree_lift_data.map, WittVector.map_coeff, WittVector.map_coeff, ← map_mul, ← map_pow]
    have hg : teichmuller_approx_def p m n t l * (witt_vector_component_scaled p m u' l).coeff 0 =
        C (u.coeff 0 ^ ε) - C (u.coeff 0 ^ ε) *
          (-(teichm_ller_lift p (fun _ : Option ι => m + 1) S (some l)).coeff 0) ^ n := by
      simp only [teichmuller_approx_def, witt_vector_component_scaled, WittVector.mul_coeff_zero, WittVector.add_coeff_zero,
        WittVector.one_coeff_zero, WittVector.map_coeff]
      rw [← h0, map_mul]
      have := mul_neg_geom_sum (-(teichm_ller_lift p (fun _ : Option ι => m + 1) S (some l)).coeff 0) n
      rw [sub_neg_eq_add] at this
      linear_combination (C ((t l).coeff 0) * C ((u' l).coeff 0)) * this
    rw [hg, map_sub, map_mul, (Ideal.Quotient.eq_zero_iff_mem).mpr (h_coeff_in_j l), mul_zero, sub_zero]
    rcases hεδ with h | h
    · simp [h]
    · simp [witt_vector_shifted_sum, h, WittVector.map_coeff]
  have monic_kernel_gen : ∀ l, witt_vector_truncation_agreement_core_diophantine_approximation (m + 1) (tree_lift_data.map mk (teichmuller_lift_component p m x u₁ e δ n) l *
      WittVector.map mk (witt_vector_shifted_sum p m ι u δ) ^ (-e l).toNat)
      (WittVector.map mk (witt_vector_shifted_sum p m ι u δ) ^ (e l).toNat * tree_lift_data.map mk (witt_vector_component_scaled p m u') l) :=
      fun l => by
    have hrel := ghost_map_commutation (m := m) x u' u u₁ e δ n hu hxu l
    have hh : (δ : WittVector p (computable_with_exp_bound S fun _ : Option ι => m + 1)) * WittVector.map C u₁ *
        teichm_ller_lift p (fun _ : Option ι => m + 1) S none =
        WittVector.map C ((δ : WittVector p S) * u₁) * teichm_ller_lift p
            (fun _ : Option ι => m + 1) S none := by
      rw [map_mul, map_natCast]
    have h_alg_extension_eq : teichmuller_lift_component p m x u₁ e δ n l * witt_vector_shifted_sum p m ι u δ ^ (-e l).toNat =
        witt_vector_shifted_sum p m ι u δ ^ (e l).toNat * witt_vector_component_scaled p m u' l *
          (1 - (-(WittVector.map C ((δ : WittVector p S) * u₁) *
            teichm_ller_lift p (fun _ : Option ι => m + 1) S none)) ^ n) ^ (-e l).toNat := by
      rw [← hh]; exact hrel
    have hg0 : WittVector.truncate (m + 1) (WittVector.map mk
        ((-(WittVector.map C ((δ : WittVector p S) * u₁) *
          teichm_ller_lift p (fun _ : Option ι => m + 1) S none)) ^ n)) = 0 := by
      apply truncate_eq_zero_of_coeffs_zero
      intro j hj
      rw [WittVector.map_coeff, Ideal.Quotient.eq_zero_iff_mem]
      exact neg_verschiebung_coeff_in_ideal (K := K) hSub hΓ none _ n B hn (Nat.le_of_lt_succ hj)
    rw [equiv_iff_truncate_eq]
    simp only [tree_lift_data.map]
    rw [← map_pow, ← map_mul, h_alg_extension_eq, ← map_pow, ← map_mul, map_mul (WittVector.map mk),
      map_mul (WittVector.truncate (m + 1)), map_pow (WittVector.map mk),
      map_pow (WittVector.truncate (m + 1)), map_sub (WittVector.map mk),
      map_sub (WittVector.truncate (m + 1)), map_one, map_one, hg0, sub_zero, one_pow, mul_one]
  have key := hR ((computable_with_exp_bound S fun _ : Option ι => m + 1) ⧸ J) (tree_lift_data.map mk (teichmuller_lift_component p m x u₁ e δ n))
    (tree_lift_data.map mk (witt_vector_component_scaled p m u')) (WittVector.map mk (witt_vector_shifted_sum p m ι u δ))
    (fun l => mk (teichmuller_approx_def p m n t l)) hxU u_le_u_sq htU monic_kernel_gen
  have h_mk_eq : (Ideal.Quotient.mkₐ K J).toRingHom = mk := RingHom.ext fun _ => rfl
  have e1 : ev K _ (tree_lift_data.map mk (teichmuller_lift_component p m x u₁ e δ n)) Q =
      mk (evaluated_lifted_polynomial p m Q x u₁ e δ n) := by
    rw [evaluated_lifted_polynomial, ← h_mk_eq, ← algebra_map_preserves_evaluation]; rfl
  have e2 : ev K _ (Sum.elim (fun o : Option ι => o.elim (WittVector.map mk (witt_vector_shifted_sum p m ι u δ))
      (tree_lift_data.map mk (witt_vector_component_scaled p m u'))) fun l => WittVector.teichmuller p (mk (teichmuller_approx_def p m n t l))) R =
      mk (ev K _ (Sum.elim (fun o : Option ι => o.elim (witt_vector_shifted_sum p m ι u δ) (witt_vector_component_scaled p m u'))
        fun l => WittVector.teichmuller p (teichmuller_approx_def p m n t l)) R) := by
    refine Eq.trans (congrArg (fun z => ev K (fun _ : Option ι ⊕ ι => m + 1) z R)
        (funext fun z => ?_))
      (algebra_map_preserves_evaluation (Ideal.Quotient.mkₐ K J) _ R).symm
    rw [h_mk_eq]
    rcases z with (_ | l) | l
    · rfl
    · rfl
    · change WittVector.teichmuller p _ = WittVector.map _ (WittVector.teichmuller p _)
      rw [WittVector.map_teichmuller]
  rw [e1, e2] at key
  simpa only [map_mul, map_pow, map_prod, tree_lift_data.map, WittVector.map_coeff] using key
end Identity

end witt_frobenius_filtration

end bounded_height_framework.witt_vector_valuation_filtration
