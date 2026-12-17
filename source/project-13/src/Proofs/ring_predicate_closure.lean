import Proofs.witt_vector_filtration_poly
import Proofs.witt_vector_inverse_bound
import Proofs.iterated_map_product_bound
import Proofs.witt_vector_truncation_valuation

noncomputable section
namespace bounded_height_framework.witt_vector_valuation_filtration
open MvPolynomial entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions bounded_height_framework.V bounded_height_framework.V.four_distinct_indices
open bounded_height_framework.height_bound_implications.shift_invariance_bounds (witt_mv_polynomial)
open bounded_height_framework.V.auxiliary_decomposition_data_height_bound_specialization (witt_vector_weight_submodule coeff_bound_witt_vector_valuation_filtration_2)

section Truncated
variable {R : Type} [CommRing R]

private structure ring_predicate (P : R → Prop) : Prop where
  one : P 1
  add : ∀ a b, P a → P b → P (a + b)
  neg : ∀ a, P a → P (-a)
  mul : ∀ a b, P a → P b → P (a * b)

variable {P : R → Prop} {h : R}

private lemma ring_predicate.zero_2 (hP : ring_predicate P) : P 0 := by
  simpa using hP.add 1 (-1) hP.one (hP.neg 1 hP.one)

private lemma ring_predicate.sub_2 (hP : ring_predicate P) {a b : R} (ha : P a) (hb : P b) : P (a - b) := by
  rw [sub_eq_add_neg]
  exact hP.add _ _ ha (hP.neg _ hb)

private lemma ring_predicate.int_cast_mem (hP : ring_predicate P) (z : ℤ) : P (z : R) := by
  refine Int.induction_on z ?_ ?_ ?_
  · rw [Int.cast_zero]
    exact hP.zero_2
  · intro i hi
    rw [Int.cast_add, Int.cast_one]
    exact hP.add _ _ hi hP.one
  · intro i hi
    rw [Int.cast_sub, Int.cast_one]
    exact hP.sub_2 hi hP.one

private lemma ring_predicate.pow (hP : ring_predicate P) {a : R} (ha : P a) : ∀ k : ℕ, P (a ^ k)
  | 0 => by
    rw [pow_zero]
    exact hP.one
  | k + 1 => by
    rw [pow_succ]
    exact hP.mul _ _ (hP.pow ha k) ha

private lemma ring_predicate.binomial_expansion (hP : ring_predicate P) (hh : P h) (a : ℤ) {q : R} (hq : P q) :
    ∀ k : ℕ, ∃ q', P q' ∧
      (1 + (a : R) * h + h ^ 2 * q) ^ k = 1 + (((k : ℤ) * a : ℤ) : R) * h + h ^ 2 * q'
  | 0 => ⟨0, hP.zero_2, by simp⟩
  | k + 1 => by
    obtain ⟨q', hq', e⟩ := hP.binomial_expansion hh a hq k
    have hx : P (1 + (a : R) * h + h ^ 2 * q) :=
      hP.add _ _ (hP.add _ _ hP.one (hP.mul _ _ (hP.int_cast_mem a) hh)) (hP.mul _ _ (hP.pow hh 2) hq)
    refine ⟨q + (((k : ℤ) * a ^ 2 : ℤ) : R) + (((k : ℤ) * a : ℤ) : R) * h * q +
      q' * (1 + (a : R) * h + h ^ 2 * q), ?_, ?_⟩
    · exact hP.add _ _ (hP.add _ _ (hP.add _ _ hq (hP.int_cast_mem _))
        (hP.mul _ _ (hP.mul _ _ (hP.int_cast_mem _) hh) hq)) (hP.mul _ _ hq' hx)
    · rw [pow_succ, e]
      push_cast
      ring

private lemma ring_predicate.geometric_sum_mod_h2 (hP : ring_predicate P) (hh : P h) :
    ∀ k : ℕ, ∃ g, P g ∧ ∑ i ∈ Finset.range (k + 2), (-h) ^ i = 1 + ((-1 : ℤ) : R) * h + h ^ 2 * g
  | 0 => ⟨0, hP.zero_2, by simp [Finset.sum_range_succ]⟩
  | k + 1 => by
    obtain ⟨g, hg, e⟩ := hP.geometric_sum_mod_h2 hh k
    refine ⟨g + (-h) ^ k, hP.add _ _ hg (hP.pow (hP.neg _ hh) k), ?_⟩
    rw [show k + 1 + 2 = (k + 2) + 1 by ring, Finset.sum_range_succ, e]
    ring

private lemma ring_predicate.power_times_sum_mod_h2 (hP : ring_predicate P) (hh : P h) (e : ℤ) {n : ℕ} (hn : 2 ≤ n) :
    ∃ c, P c ∧ (1 + h) ^ (-e).toNat * (∑ i ∈ Finset.range n, (-h) ^ i) ^ e.toNat =
      1 - (e : R) * h + h ^ 2 * c := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  obtain ⟨g, hg, gb_result⟩ := hP.geometric_sum_mod_h2 hh k
  rw [gb_result]
  rcases le_or_gt 0 e with he | he
  · rw [Int.toNat_eq_zero.2 (by omega), pow_zero, one_mul]
    obtain ⟨q, hq, eq⟩ := hP.binomial_expansion hh (-1) hg e.toNat
    refine ⟨q, hq, ?_⟩
    rw [eq, show ((e.toNat : ℤ) * -1 : ℤ) = -e by rw [Int.toNat_of_nonneg he]; ring]
    push_cast
    ring
  · rw [Int.toNat_eq_zero.2 he.le, pow_zero, mul_one,
      show (1 + h) = 1 + ((1 : ℤ) : R) * h + h ^ 2 * 0 by push_cast; ring]
    obtain ⟨q, hq, eq⟩ := hP.binomial_expansion hh 1 hP.zero_2 (-e).toNat
    refine ⟨q, hq, ?_⟩
    rw [eq, show (((-e).toNat : ℤ) * 1 : ℤ) = -e by rw [Int.toNat_of_nonneg (by omega)]; ring]
    push_cast
    ring

end Truncated

section Graded
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {K S κ : Type} [Field K] [CommRing S] [Algebra K S]

private def filtration_data_structure_module_map_teichmuller (Φ : ℤ → Submodule K S) (ω : (tree_node_tree_pullback_submodule fun _ : κ => m + 1) → ℤ) (γ : ℤ)
    (a : WittVector p (computable_with_exp_bound S fun _ : κ => m + 1)) : Prop :=
  ∀ j ≤ m, ∀ I, (a.coeff j).coeff I ∈ Φ (Finsupp.weight ω I - p ^ j * (γ - 2 * j))

variable {Φ : ℤ → Submodule K S} {ω : (tree_node_tree_pullback_submodule fun _ : κ => m + 1) → ℤ} {γ γ' : ℤ}
  {a b : WittVector p (computable_with_exp_bound S fun _ : κ => m + 1)}

private lemma witt_filter_zero (γ : ℤ) : filtration_data_structure_module_map_teichmuller (p := p) Φ ω γ 0 := fun j _ I => by
  simp [WittVector.zero_coeff]

omit [Fact p.Prime] in
private lemma filtration_data_structure_module_map_teichmuller.mono (hΦ : Monotone Φ) (ha : filtration_data_structure_module_map_teichmuller Φ ω γ a) (h : γ' ≤ γ) :
    filtration_data_structure_module_map_teichmuller Φ ω γ' a := fun j hj I =>
  hΦ (sub_le_sub_left (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) _) (ha j hj I)

omit [Fact p.Prime] in
private lemma witt_polynomial_coeff {o : κ} {j : ℕ} (hj : j < m + 1) :
    (teichm_ller_lift p (fun _ : κ => m + 1) S o).coeff j = X (⟨(o, j), hj⟩ : tree_node_tree_pullback_submodule fun _ : κ => m + 1) := by
  simp only [teichm_ller_lift, WittVector.coeff_mk, hj, ↓reduceDIte]
  rfl

omit [Fact p.Prime] in
private lemma witt_vector_valuation_base_case (house_one_le_one_house_function_and_theta_polynomials : (1 : S) ∈ Φ 0) (hω : ∀ v, ω v = p ^ v.1.2 * (γ - 2 * v.1.2))
    (o : κ) : filtration_data_structure_module_map_teichmuller Φ ω γ (teichm_ller_lift p (fun _ : κ => m + 1) S o) := by
  classical
  intro j hj I
  have hj' : j < m + 1 := Nat.lt_succ_of_le hj
  rw [witt_polynomial_coeff hj']
  erw [MvPolynomial.coeff_X]
  split_ifs with hI
  · subst hI
    have hw : ∀ v : tree_node_tree_pullback_submodule fun _ : κ => m + 1, Finsupp.weight ω (Finsupp.single v 1) = ω v := by
      intro v
      simp [Finsupp.weight_apply]
    erw [hw, hω]
    simpa using house_one_le_one_house_function_and_theta_polynomials
  · exact zero_mem _

private lemma witt_vector_valuation_map {s : WittVector p S}
    (hs : ∀ j ≤ m, s.coeff j ∈ Φ (-(p ^ j * (γ - 2 * j)))) :
    filtration_data_structure_module_map_teichmuller Φ ω γ (WittVector.map (C : S →+* computable_with_exp_bound S fun _ : κ => m + 1) s) := by
  classical
  intro j hj I
  rw [WittVector.map_coeff, MvPolynomial.coeff_C]
  split_ifs with hI
  · subst hI
    simpa using hs j hj
  · exact zero_mem _

private lemma ring_predicate_instance (hΦ : Monotone Φ) (house_one_le_one_house_function_and_theta_polynomials : (1 : S) ∈ Φ 0)
    (bound_add_diophantine_approximation_bounds_7 : ∀ γ (a b : WittVector p (computable_with_exp_bound S fun _ : κ => m + 1)), filtration_data_structure_module_map_teichmuller Φ ω γ a → filtration_data_structure_module_map_teichmuller Φ ω γ b →
      filtration_data_structure_module_map_teichmuller Φ ω γ (a + b) ∧ filtration_data_structure_module_map_teichmuller Φ ω γ (-a))
    (hmul : ∀ γ γ' (a b : WittVector p (computable_with_exp_bound S fun _ : κ => m + 1)), filtration_data_structure_module_map_teichmuller Φ ω γ a →
      filtration_data_structure_module_map_teichmuller Φ ω γ' b → filtration_data_structure_module_map_teichmuller Φ ω (γ + γ') (a * b)) :
    ring_predicate (filtration_data_structure_module_map_teichmuller (p := p) Φ ω 0) where
  one := by
    have h := witt_vector_valuation_map (p := p) (Φ := Φ) (ω := ω) (γ := 0) (s := 1) fun j hj => by
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · simpa using house_one_le_one_house_function_and_theta_polynomials
      · rw [WittVector.one_coeff_eq_of_pos _ _ _ hj0]
        exact zero_mem _
    rwa [map_one] at h
  add := fun a b ha hb => (bound_add_diophantine_approximation_bounds_7 0 a b ha hb).1
  neg := fun a ha => (bound_add_diophantine_approximation_bounds_7 0 a a ha ha).2
  mul := fun a b ha hb => by
    have h := hmul 0 0 a b ha hb
    rwa [add_zero] at h

omit [Fact p.Prime] in
private lemma index_equals_weight_witt_vector_valuation_filtration_3_2 {Γ : ℕ} (hΓ : 2 * m ≤ Γ) (I : grid_index_type fun _ : κ => m + 1) :
    ((index p m Γ I : ℕ) : ℤ) = Finsupp.weight
      (fun v : tree_node_tree_pullback_submodule (fun _ : κ => m + 1) => (p : ℤ) ^ v.1.2 * ((Γ : ℤ) - 2 * v.1.2)) I := by
  rw [index, Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum, Nat.cast_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  have boolean_component_weight : v.1.2 < m + 1 := v.2
  rw [smul_eq_mul, nsmul_eq_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_sub (by omega)]
  push_cast
  ring

end Graded

section derivation_integrality_descent
variable (p : ℕ) [Fact p.Prime] (m δ : ℕ) (K S : Type) [Field K] [CommRing S] [Algebra K S]

private def filter_submodule (u : WittVector p S) (a : ℤ) : Submodule K S :=
  if a < 0 then ⊥ else
    (witt_vector_weight_submodule p K (m + 1) (fun _ : Unit => u) ((a.toNat : ℝ) / (p : ℝ) ^ m)).comap
      (LinearMap.mulLeft K (u.coeff 0 ^ (δ * a.toNat)))

end derivation_integrality_descent

theorem coefficient_to_monomial_bound_implication : implies_coefficient_to_monomial_bound := by
  intro sl_condition hSub hInv p _ m Γ δ n K S ι _ _ _ _ e u u₁ J I hΓ hδ hn hu
  classical
  intro M
  obtain ⟨hmono, house_one_le_one_house_function_and_theta_polynomials, h_theta_bound_6, hgen, -⟩ := sl_condition p K (m + 1) Unit S (fun _ => u)
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have pm_intertwining : (0 : ℝ) < (p : ℝ) ^ m := pow_pos hp m
  have h_coeff_mem : u.coeff 0 ∈ witt_vector_weight_submodule p K (m + 1) (fun _ : Unit => u) (1 / (p : ℝ) ^ m) := by
    refine hmono (le_of_eq ?_) (hgen () 0 (Nat.succ_pos m))
    rw [div_eq_div_iff (ne_of_gt (pow_pos hp _)) (ne_of_gt pm_intertwining)]
    push_cast
    ring
  have house_pow_le_pow_house : ∀ k : ℕ, u.coeff 0 ^ (δ * k) ∈
      witt_vector_weight_submodule p K (m + 1) (fun _ : Unit => u) ((k : ℝ) / (p : ℝ) ^ m) := by
    intro k
    obtain rfl | rfl : δ = 0 ∨ δ = 1 := by omega
    · rw [zero_mul, pow_zero]
      exact hmono (by positivity) house_one_le_one_house_function_and_theta_polynomials
    · rw [one_mul]
      induction k with
      | zero => simpa using house_one_le_one_house_function_and_theta_polynomials
      | succ k ih =>
        rw [pow_succ]
        refine hmono (le_of_eq ?_) (h_theta_bound_6 _ _ _ _ ih h_coeff_mem)
        push_cast
        ring
  let Φ := filter_submodule p m δ K S u
  have hΦ : Monotone Φ := by
    intro a b hab
    simp only [Φ, filter_submodule]
    split_ifs with ha hb hb
    · exact le_rfl
    · exact bot_le
    · exfalso; omega
    · intro s hs
      rw [Submodule.mem_comap, LinearMap.mulLeft_apply] at hs ⊢
      have hle : a.toNat ≤ b.toNat := Int.toNat_le_toNat hab
      have he : δ * b.toNat = δ * (b.toNat - a.toNat) + δ * a.toNat := by
        rw [← mul_add, Nat.sub_add_cancel hle]
      rw [he, pow_add, mul_assoc]
      refine hmono (le_of_eq ?_) (h_theta_bound_6 _ _ _ _ (house_pow_le_pow_house _) hs)
      rw [Nat.cast_sub hle]
      ring
  have one_mem_phi : (1 : S) ∈ Φ 0 := by
    simp only [Φ, filter_submodule, lt_irrefl, ↓reduceIte, Submodule.mem_comap, LinearMap.mulLeft_apply]
    simpa using house_one_le_one_house_function_and_theta_polynomials
  have h_phi_subadditive : ∀ a b, Φ a * Φ b ≤ Φ (a + b) := by
    intro a b
    refine Submodule.mul_le.2 fun y hy z hz => ?_
    simp only [Φ, filter_submodule] at hy hz ⊢
    split_ifs at hy with ha
    · rw [(Submodule.mem_bot K).1 hy, zero_mul]
      exact zero_mem _
    split_ifs at hz with hb
    · rw [(Submodule.mem_bot K).1 hz, mul_zero]
      exact zero_mem _
    rw [if_neg (by omega)]
    rw [Submodule.mem_comap, LinearMap.mulLeft_apply] at hy hz ⊢
    have he : δ * (a + b).toNat = δ * a.toNat + δ * b.toNat := by
      rw [Int.toNat_add (by omega) (by omega), mul_add]
    rw [he, pow_add]
    have h := h_theta_bound_6 _ _ _ _ hy hz
    rw [show u.coeff 0 ^ (δ * a.toNat) * u.coeff 0 ^ (δ * b.toNat) * (y * z) =
      u.coeff 0 ^ (δ * a.toNat) * y * (u.coeff 0 ^ (δ * b.toNat) * z) by ring]
    refine hmono (le_of_eq ?_) h
    rw [Int.toNat_add (by omega) (by omega)]
    push_cast
    ring
  obtain ⟨bound_add_diophantine_approximation_bounds_7, h_sub_bound, hsub⟩ := hSub p m K S (Option ι) Φ
    (fun v => (p : ℤ) ^ v.1.2 * ((Γ : ℤ) - 2 * v.1.2)) hΦ one_mem_phi h_phi_subadditive
  have hP := ring_predicate_instance (p := p) hΦ one_mem_phi bound_add_diophantine_approximation_bounds_7 h_sub_bound
  have hY : ∀ o, filtration_data_structure_module_map_teichmuller (p := p) Φ (fun v : tree_node_tree_pullback_submodule (fun _ : Option ι => m + 1) =>
      (p : ℤ) ^ v.1.2 * ((Γ : ℤ) - 2 * v.1.2)) Γ (teichm_ller_lift p (fun _ : Option ι => m + 1) S o) :=
    fun o => witt_vector_valuation_base_case one_mem_phi (fun _ => rfl) o
  set h : WittVector p (computable_with_exp_bound S fun _ : Option ι => m + 1) := (δ : WittVector p _) *
    WittVector.map (C : S →+* computable_with_exp_bound S fun _ : Option ι => m + 1) u₁ *
      teichm_ller_lift p (fun _ : Option ι => m + 1) S none with h_witt_eq
  have hh : filtration_data_structure_module_map_teichmuller (p := p) Φ (fun v : tree_node_tree_pullback_submodule (fun _ : Option ι => m + 1) =>
      (p : ℤ) ^ v.1.2 * ((Γ : ℤ) - 2 * v.1.2)) ((Γ : ℤ) - 1) h := by
    obtain rfl | rfl : δ = 0 ∨ δ = 1 := by omega
    · rw [h_witt_eq, Nat.cast_zero, zero_mul, zero_mul]
      exact witt_filter_zero _
    · rw [h_witt_eq, Nat.cast_one, one_mul]
      have hu₁ : filtration_data_structure_module_map_teichmuller (p := p) Φ (fun v : tree_node_tree_pullback_submodule (fun _ : Option ι => m + 1) =>
          (p : ℤ) ^ v.1.2 * ((Γ : ℤ) - 2 * v.1.2)) (-1)
          (WittVector.map (C : S →+* computable_with_exp_bound S fun _ : Option ι => m + 1) u₁) :=
        witt_vector_valuation_map fun j hj => by
          have hcast : (-((p : ℤ) ^ j * (-1 - 2 * (j : ℤ)))) = (((2 * j + 1) * p ^ j : ℕ) : ℤ) := by
            push_cast
            ring
          simp only [Φ]
          rw [hcast]
          unfold filter_submodule
          rw [if_neg (Int.natCast_nonneg _).not_gt, Submodule.mem_comap, LinearMap.mulLeft_apply,
            Int.toNat_natCast, one_mul]
          exact hInv p m K S u u₁ hu j hj
      exact filtration_data_structure_module_map_teichmuller.mono hΦ (h_sub_bound _ _ _ _ hu₁ (hY none)) (by linarith)
  have height_bound_with_discriminant_height_and_lattice_definitions := hh.mono hΦ (by omega : (0 : ℤ) ≤ (Γ : ℤ) - 1)
  have hη : ∀ o, filtration_data_structure_module_map_teichmuller (p := p) Φ (fun v : tree_node_tree_pullback_submodule (fun _ : Option ι => m + 1) =>
      (p : ℤ) ^ v.1.2 * ((Γ : ℤ) - 2 * v.1.2)) Γ (auxiliary_element_construction_witt_vector_valuation_filtration_3 p m u₁ e δ n o) := by
    intro o
    cases o with
    | none => exact hY none
    | some l =>
      obtain ⟨c, hc, hW⟩ := hP.power_times_sum_mod_h2 height_bound_with_discriminant_height_and_lattice_definitions (e l) hn
      have h_ih_result_2 : auxiliary_element_construction_witt_vector_valuation_filtration_3 p m u₁ e δ n (some l) =
          (1 + teichm_ller_lift p (fun _ : Option ι => m + 1) S (some l) +
            ((e l : ℤ) : WittVector p (computable_with_exp_bound S fun _ : Option ι => m + 1)) * h) *
            unit_correction_factor p h (-e l) n - 1 := rfl
      rw [h_ih_result_2, unit_correction_factor, neg_neg, hW]
      set E : WittVector p (computable_with_exp_bound S fun _ : Option ι => m + 1) := Int.cast (e l) with hE
      have h_conjugation := hP.int_cast_mem (e l)
      rw [← hE] at h_conjugation
      rw [show (1 + teichm_ller_lift p (fun _ : Option ι => m + 1) S (some l) + E * h) *
          (1 - E * h + h ^ 2 * c) - 1 =
        teichm_ller_lift p (fun _ : Option ι => m + 1) S (some l) * (1 - E * h + h ^ 2 * c) +
          h * h * (c - E * E + E * h * c) by ring]
      have hT := hP.add _ _ (hP.sub_2 hP.one (hP.mul _ _ h_conjugation height_bound_with_discriminant_height_and_lattice_definitions)) (hP.mul _ _ (hP.pow height_bound_with_discriminant_height_and_lattice_definitions 2) hc)
      have hc' := hP.add _ _ (hP.sub_2 hc (hP.mul _ _ h_conjugation h_conjugation)) (hP.mul _ _ (hP.mul _ _ h_conjugation height_bound_with_discriminant_height_and_lattice_definitions) hc)
      have h1 := h_sub_bound _ _ _ _ (hY (some l)) hT
      have h2 := h_sub_bound _ _ _ _ (h_sub_bound _ _ _ _ hh hh) hc'
      exact (bound_add_diophantine_approximation_bounds_7 _ _ _ (filtration_data_structure_module_map_teichmuller.mono hΦ h1 (by linarith)) (filtration_data_structure_module_map_teichmuller.mono hΦ h2 (by linarith))).1
  have boolean_component_weight := hsub (Option ι) (fun _ => (Γ : ℤ)) (auxiliary_element_construction_witt_vector_valuation_filtration_3 p m u₁ e δ n) hη J I
  have hv' : M ∈ Φ ((index p m Γ I : ℤ) - index p m Γ J) := by
    rw [index_equals_weight_witt_vector_valuation_filtration_3_2 (by omega) I, index_equals_weight_witt_vector_valuation_filtration_3_2 (by omega) J]
    exact boolean_component_weight
  have hnz : M ≠ 0 → 0 ≤ (index p m Γ I : ℤ) - index p m Γ J := by
    intro hM
    simp only [Φ, filter_submodule] at hv'
    split_ifs at hv' with hneg
    · exact absurd ((Submodule.mem_bot K).1 hv') hM
    · omega
  refine ⟨fun hM => by have := hnz hM; omega, fun a ha => ?_⟩
  by_cases hM : M = 0
  · rw [hM, mul_zero]
    exact zero_mem _
  have h0 := hnz hM
  have hle := hΦ (show (index p m Γ I : ℤ) - index p m Γ J ≤ (a : ℤ) by omega) hv'
  simp only [Φ, filter_submodule] at hle
  rw [if_neg (by omega), Submodule.mem_comap, LinearMap.mulLeft_apply, Int.toNat_natCast] at hle
  exact hle

end bounded_height_framework.witt_vector_valuation_filtration

end

noncomputable section
namespace bounded_height_framework.witt_vector_valuation_filtration.finsupp_domain_reindex
open MvPolynomial entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions bounded_height_framework.V bounded_height_framework.V.four_distinct_indices bounded_height_framework.witt_vector_valuation_filtration

variable {p : ℕ} [Fact p.Prime]

def finsupp_map_domain_reindex {κ κ' : Type} (n : ℕ) (f : κ' → κ) (v : tree_node_tree_pullback_submodule fun _ : κ' => n) : tree_node_tree_pullback_submodule fun _ : κ => n :=
  ⟨(f v.1.1, v.1.2), v.2⟩

omit [Fact p.Prime] in
theorem witt_map_domain_scaling {κ κ' : Type} {n : ℕ} (f : κ' → κ) (a : grid_index_type fun _ : κ' => n) :
    degree_2 p (1 : κ → ℝ) (Finsupp.mapDomain (finsupp_map_domain_reindex n f) a) = degree_2 p 1 a := by
  unfold degree_2
  rw [Finsupp.weight_apply, Finsupp.weight_apply]
  exact (Finsupp.sum_mapDomain_index (h :=
      fun (i : tree_node_tree_pullback_submodule fun _ : κ => n) (c : ℕ) => c • ((1 : κ → ℝ) i.1.1 * monomial_weight p i))
    (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)).trans rfl

theorem polynomial_renormunder_rename {κ κ' R : Type} [CommRing R] {n : ℕ} (f : κ' → κ) {γ γ' : ℝ} (h : γ ≤ γ')
    {P : computable_with_exp_bound R fun _ : κ' => n} (hP : P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : κ' => n) R 1 γ) :
    rename (finsupp_map_domain_reindex n f) P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : κ => n) R 1 γ' := by
  rw [mem_closed_sublevel_iff] at hP ⊢
  intro b hb
  obtain ⟨u, rfl, hu⟩ := coeff_rename_ne_zero _ P b (mem_support_iff.1 hb)
  rw [witt_map_domain_scaling]
  exact (hP u (mem_support_iff.2 hu)).trans h

theorem rename_preserves_polynomial_ideal {κ κ' R : Type} [CommRing R] {n : ℕ} (f : κ' → κ) {γ : ℝ}
    {P : computable_with_exp_bound R fun _ : κ' => n}
    (hP : P ∈ weight_ge_submodule_graded_ideal_witt_constructions_2 p (fun _ : κ' => n) R 1 γ) :
        rename (finsupp_map_domain_reindex n f) P ∈ weight_ge_submodule_graded_ideal_witt_constructions_2 p (fun _ : κ => n) R 1 γ := by
  rw [mem_closed_superlevel_iff] at hP ⊢
  intro b hb
  obtain ⟨u, rfl, hu⟩ := coeff_rename_ne_zero _ P b (mem_support_iff.1 hb)
  rw [witt_map_domain_scaling]
  exact hP u (mem_support_iff.2 hu)

end finsupp_domain_reindex

open MvPolynomial

theorem module_instance_witt_vector_valuation_filtration_3_3 : finsupp_domain_reindex := by
  intro p _ K S κ κ' _ _ _ n k k' r e hk y hy
  obtain ⟨P, hP, rfl⟩ := Submodule.mem_map.1 hy
  refine Submodule.mem_map.2 ⟨rename (finsupp_domain_reindex.finsupp_map_domain_reindex n e) P,
    ⟨finsupp_domain_reindex.rename_preserves_polynomial_ideal e hP.1, finsupp_domain_reindex.polynomial_renormunder_rename e (Nat.cast_le.2 hk) hP.2⟩, ?_⟩
  show aeval _ (rename _ P) = aeval _ P
  rw [aeval_rename]
  rfl

end bounded_height_framework.witt_vector_valuation_filtration

noncomputable section
namespace bounded_height_framework.witt_vector_valuation_filtration
open MvPolynomial entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions bounded_height_framework.V bounded_height_framework.V.four_distinct_indices
open bounded_height_framework.height_bound_implications.shift_invariance_bounds (witt_mv_polynomial witt_vector_eval_hom)
open bounded_height_framework.V.auxiliary_decomposition_data_height_bound_specialization (witt_vector_weight_submodule coeff_bound_witt_vector_valuation_filtration_2)

namespace witt_vector_norm_bound

theorem predicate_monotone_real_bound (f_is_additive : auxiliary_decomposition_data_height_bound_specialization.valuation_axioms_witt_vector_valuation_filtration_2) {p : ℕ} [Fact p.Prime] {K : Type} [Field K]
    [CharP K p] {n : ℕ}
    {η S : Type} [CommRing S] [Algebra K S] {w : η → WittVector p S} {c c' : ℝ} (h : c ≤ c')
    {a : WittVector p S} (ha : coeff_bound_witt_vector_valuation_filtration_2 p K n w c a) : coeff_bound_witt_vector_valuation_filtration_2 p K n w c' a := fun j hj =>
  (f_is_additive p K n η S w).1 (by gcongr) (ha j hj)

theorem witt_vector_norm_preserved_under_polynomial_eval (f_is_additive : auxiliary_decomposition_data_height_bound_specialization.valuation_axioms_witt_vector_valuation_filtration_2) {p : ℕ} [Fact p.Prime] {K : Type} [Field K]
    [CharP K p] {n : ℕ}
    {η S : Type} [CommRing S] [Algebra K S] {w : η → WittVector p S} {s r : ℕ} {φ : Type}
    (P : elimination_data_witt_vector_valuation_filtration_3 s r φ)
    (z : elimination_variables s r φ (WittVector p S)) (g j : ℕ) (hν : ∀ l a, coeff_bound_witt_vector_valuation_filtration_2 p K n w g (z.ν l a))
    (l : Fin s ⊕ Fin r)
    (a : Fin (s + r)) : coeff_bound_witt_vector_valuation_filtration_2 p K n w g (P.param_matrix z j l a) := by
  have hint := (f_is_additive p K n η S w).2.2.2.2.1
  have h0 : coeff_bound_witt_vector_valuation_filtration_2 p K n w g (0 : WittVector p S) :=
    predicate_monotone_real_bound f_is_additive (Nat.cast_nonneg g) (by simpa using hint 0)
  have h1 : coeff_bound_witt_vector_valuation_filtration_2 p K n w g (1 : WittVector p S) :=
    predicate_monotone_real_bound f_is_additive (Nat.cast_nonneg g) (by simpa using hint 1)
  unfold elimination_data_witt_vector_valuation_filtration_3.param_matrix
  split_ifs
  · exact hν _ _
  · exact h1
  · exact h0

end witt_vector_norm_bound

theorem base_case_coefficient_membership_witt_vector_valuation_filtration_3_3 : witt_vector_norm_bound := by
  intro f_is_additive normal val_monotone_dual_step_coupling_integrals weight h_finsupp_reindex p _ m D W T θ B e t g Γ θ' k K S η _ _ _ _ s r φ P ρ Q z w
      𝔅 I hC hΓ hk
    h_last_component_2 hI hN
  have hsize := hC.size
  have hT := hC.degree_lt
  have hg3 : g * g ≤ (g + 1) ^ 3 := by nlinarith [Nat.zero_le g]
  have hg1 : g + 1 ≤ (g + 1) ^ 3 := Nat.le_self_pow (by norm_num) _
  have hgk : g ≤ k := by omega
  have hle : ((g : ℕ) : ℝ) ≤ ((2 * g : ℕ) : ℝ) := by exact_mod_cast (by omega : g ≤ 2 * g)
  set A : Finset (Fin (s + r)) := Finset.univ.filter (fun a => (a : ℕ) < s) with hA
  have key := normal p m Γ θ' θ k (2 * g) K S (Fin s) (Fin r) (Fin (s + r)) η ρ Q z.x
      (P.scaled_matrix_column_entry z s) A w 𝔅 I hΓ
    ?_ ?_ ?_ ?_ ?_ ?_ h_last_component_2 hI ?_
  · have hrel : eigenform_submodule_witt_vector_valuation_filtration_3 p K (m + 1) k (fun i : Fin r × Option A =>
        i.2.elim (witt_vector_eval_hom p K z.x (ρ i.1))
          fun a => ∑ l, witt_vector_eval_hom p K z.x (pderiv l (ρ i.1)) * P.scaled_matrix_column_entry z s l a) ≤
              rank_submodule p m k ρ z := by
      have h := h_finsupp_reindex p K S (Fin r × Option (Fin s)) (Fin r × Option A) (m + 1) k k
        (kernel_eval_map (fun i => (ρ i).map (WittVector.map (algebraMap K S))) z)
        (fun i => (i.1, i.2.map fun a : A => ⟨a.1, (Finset.mem_filter.1 a.2).2⟩)) le_rfl
      unfold rank_submodule
      convert h using 2
      funext ⟨i, a⟩
      rcases a with _ | ⟨a, ha⟩
      · simp [kernel_eval_map, witt_vector_eval_hom, eval_map]
      · have ha' : (a : ℕ) < s := (Finset.mem_filter.1 ha).2
        simp only [Option.elim, Function.comp_apply, kernel_eval_map, elimination_data_witt_vector_valuation_filtration_3.scaled_matrix_column_entry, elimination_data_witt_vector_valuation_filtration_3.param_matrix,
          ha', and_self, ↓reduceDIte, pderiv_map, eval_map]
        rfl
    exact (mul_le_mul' (sup_le_sup_left hrel _) le_rfl) key
  · simp; omega
  · intro i; exact (hC.equations i).trans hgk
  · refine weight p m K (Fin s ⊕ Fin r) Q k fun b hb => ?_
    have hsr : (s + r) * (D + 1) ≤ k :=
      (Nat.mul_le_mul (by omega : s + r ≤ g) (by omega : D + 1 ≤ g)).trans (by omega)
    calc ∑ l, level_weight p b l ≤ ∑ _l : Fin s ⊕ Fin r, (D + 1) * p ^ m :=
          Finset.sum_le_sum fun l _ => hC.finite_field_main_approximation.2.1 b hb l
      _ = (s + r) * (D + 1) * p ^ m := by simp [mul_assoc]
      _ ≤ k * p ^ m := Nat.mul_le_mul_right _ hsr
  · exact val_monotone_dual_step_coupling_integrals p m K (Fin s) (Fin r) ρ θ θ g k Q le_rfl hgk hC.valuation_lt_one_iff_membership
  · intro l
    have hx : coeff_bound_witt_vector_valuation_filtration_2 p K (m + 1) w g (z.x l) := (hC.elements.1 l).1
    refine ⟨witt_vector_norm_bound.predicate_monotone_real_bound f_is_additive hle hx, fun a => ?_⟩
    have h := (f_is_additive p K (m + 1) η S w).2.2.2.2.2.2.1 g g _ _ hx
      (witt_vector_norm_bound.witt_vector_norm_preserved_under_polynomial_eval f_is_additive P z g s (fun l a => (hC.elements.1 l).2 a) l a)
    show coeff_bound_witt_vector_valuation_filtration_2 p K (m + 1) w ((2 * g : ℕ) : ℝ) (z.x l * P.param_matrix z s l a)
    rw [two_mul]
    exact h
  · obtain ⟨h1, a', ha', h2⟩ := hC.witt_unit_cond
    exact ⟨witt_vector_norm_bound.predicate_monotone_real_bound f_is_additive hle h1, a', ha', witt_vector_norm_bound.predicate_monotone_real_bound f_is_additive hle h2⟩
  · have hc : Aᶜ = Finset.univ.filter (fun i : Fin (s + r) => s ≤ (i : ℕ)) := by
      ext i
      simp [hA]
    rw [hc]
    have h1 := Nat.mul_le_mul_right (p ^ m) hC.lattice_invariant_bounds.2.2.1
    rw [add_mul, add_mul] at h1
    omega

end bounded_height_framework.witt_vector_valuation_filtration

end
