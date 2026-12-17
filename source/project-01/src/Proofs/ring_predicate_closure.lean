import Proofs.witt_vector_coefficient_bounds_2

noncomputable section
namespace bounded_height_framework_2.witt_vector_valuation_filtration
open MvPolynomial entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions bounded_height_framework_2.V bounded_height_framework_2.V.four_distinct_indices
open bounded_height_framework_2.height_bound_implications.ratio_in_submodule (local_chart_data_theta_series_lie_algebra)
open bounded_height_framework_2.V.abelian_variety_data (witt_filter_submodule derivation_in_unit_ball)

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
    (height_sum_bound_root_of_unity_height : ∀ γ (a b : WittVector p (computable_with_exp_bound S fun _ : κ => m + 1)), filtration_data_structure_module_map_teichmuller Φ ω γ a → filtration_data_structure_module_map_teichmuller Φ ω γ b →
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
  add := fun a b ha hb => (height_sum_bound_root_of_unity_height 0 a b ha hb).1
  neg := fun a ha => (height_sum_bound_root_of_unity_height 0 a a ha ha).2
  mul := fun a b ha hb => by
    have h := hmul 0 0 a b ha hb
    rwa [add_zero] at h

omit [Fact p.Prime] in
private lemma index_equals_weight_witt_vector_valuation_filtration_3_2 {Γ : ℕ} (hΓ : 2 * m ≤ Γ) (I : spanning_communicator_condition fun _ : κ => m + 1) :
    ((index p m Γ I : ℕ) : ℤ) = Finsupp.weight
      (fun v : tree_node_tree_pullback_submodule (fun _ : κ => m + 1) => (p : ℤ) ^ v.1.2 * ((Γ : ℤ) - 2 * v.1.2)) I := by
  rw [index, Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum, Nat.cast_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  have ratio_le_sum_cross : v.1.2 < m + 1 := v.2
  rw [smul_eq_mul, nsmul_eq_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_sub (by omega)]
  push_cast
  ring

end Graded

section cross_term_type
variable (p : ℕ) [Fact p.Prime] (m δ : ℕ) (K S : Type) [Field K] [CommRing S] [Algebra K S]

private def filter_submodule (u : WittVector p S) (a : ℤ) : Submodule K S :=
  if a < 0 then ⊥ else
    (witt_filter_submodule p K (m + 1) (fun _ : Unit => u) ((a.toNat : ℝ) / (p : ℝ) ^ m)).comap
      (LinearMap.mulLeft K (u.coeff 0 ^ (δ * a.toNat)))

end cross_term_type

theorem coefficient_to_monomial_bound_result : implies_coefficient_to_monomial_bound := by
  intro sl_condition hSub hInv p _ m Γ δ n K S ι _ _ _ _ e u u₁ J I hΓ hδ hn hu
  classical
  intro M
  obtain ⟨hmono, house_one_le_one_house_function_and_theta_polynomials, h_theta_bound_9, hgen, -⟩ := sl_condition p K (m + 1) Unit S (fun _ => u)
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have pm_intertwining_2 : (0 : ℝ) < (p : ℝ) ^ m := pow_pos hp m
  have h_coeff_mem : u.coeff 0 ∈ witt_filter_submodule p K (m + 1) (fun _ : Unit => u) (1 / (p : ℝ) ^ m) := by
    refine hmono (le_of_eq ?_) (hgen () 0 (Nat.succ_pos m))
    rw [div_eq_div_iff (ne_of_gt (pow_pos hp _)) (ne_of_gt pm_intertwining_2)]
    push_cast
    ring
  have house_pow_le_pow_house : ∀ k : ℕ, u.coeff 0 ^ (δ * k) ∈
      witt_filter_submodule p K (m + 1) (fun _ : Unit => u) ((k : ℝ) / (p : ℝ) ^ m) := by
    intro k
    obtain rfl | rfl : δ = 0 ∨ δ = 1 := by omega
    · rw [zero_mul, pow_zero]
      exact hmono (by positivity) house_one_le_one_house_function_and_theta_polynomials
    · rw [one_mul]
      induction k with
      | zero => simpa using house_one_le_one_house_function_and_theta_polynomials
      | succ k ih =>
        rw [pow_succ]
        refine hmono (le_of_eq ?_) (h_theta_bound_9 _ _ _ _ ih h_coeff_mem)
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
      refine hmono (le_of_eq ?_) (h_theta_bound_9 _ _ _ _ (house_pow_le_pow_house _) hs)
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
    have h := h_theta_bound_9 _ _ _ _ hy hz
    rw [show u.coeff 0 ^ (δ * a.toNat) * u.coeff 0 ^ (δ * b.toNat) * (y * z) =
      u.coeff 0 ^ (δ * a.toNat) * y * (u.coeff 0 ^ (δ * b.toNat) * z) by ring]
    refine hmono (le_of_eq ?_) h
    rw [Int.toNat_add (by omega) (by omega)]
    push_cast
    ring
  obtain ⟨height_sum_bound_root_of_unity_height, h_sub_bound, hsub⟩ := hSub p m K S (Option ι) Φ
    (fun v => (p : ℤ) ^ v.1.2 * ((Γ : ℤ) - 2 * v.1.2)) hΦ one_mem_phi h_phi_subadditive
  have hP := ring_predicate_instance (p := p) hΦ one_mem_phi height_sum_bound_root_of_unity_height h_sub_bound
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
      (p : ℤ) ^ v.1.2 * ((Γ : ℤ) - 2 * v.1.2)) Γ (witt_vector_polynomial_construction p m u₁ e δ n o) := by
    intro o
    cases o with
    | none => exact hY none
    | some l =>
      obtain ⟨c, hc, hW⟩ := hP.power_times_sum_mod_h2 height_bound_with_discriminant_height_and_lattice_definitions (e l) hn
      have h_ih_result_6 : witt_vector_polynomial_construction p m u₁ e δ n (some l) =
          (1 + teichm_ller_lift p (fun _ : Option ι => m + 1) S (some l) +
            ((e l : ℤ) : WittVector p (computable_with_exp_bound S fun _ : Option ι => m + 1)) * h) *
            unit_correction_factor p h (-e l) n - 1 := rfl
      rw [h_ih_result_6, unit_correction_factor, neg_neg, hW]
      set E : WittVector p (computable_with_exp_bound S fun _ : Option ι => m + 1) := Int.cast (e l) with hE
      have h_conjugation := hP.int_cast_mem (e l)
      rw [← hE] at h_conjugation
      rw [show (1 + teichm_ller_lift p (fun _ : Option ι => m + 1) S (some l) + E * h) * (1 - E * h + h ^ 2 * c) - 1 =
        teichm_ller_lift p (fun _ : Option ι => m + 1) S (some l) * (1 - E * h + h ^ 2 * c) +
          h * h * (c - E * E + E * h * c) by ring]
      have hT := hP.add _ _ (hP.sub_2 hP.one (hP.mul _ _ h_conjugation height_bound_with_discriminant_height_and_lattice_definitions)) (hP.mul _ _ (hP.pow height_bound_with_discriminant_height_and_lattice_definitions 2) hc)
      have hc' := hP.add _ _ (hP.sub_2 hc (hP.mul _ _ h_conjugation h_conjugation)) (hP.mul _ _ (hP.mul _ _ h_conjugation height_bound_with_discriminant_height_and_lattice_definitions) hc)
      have h1 := h_sub_bound _ _ _ _ (hY (some l)) hT
      have h2 := h_sub_bound _ _ _ _ (h_sub_bound _ _ _ _ hh hh) hc'
      exact (height_sum_bound_root_of_unity_height _ _ _ (filtration_data_structure_module_map_teichmuller.mono hΦ h1 (by linarith)) (filtration_data_structure_module_map_teichmuller.mono hΦ h2 (by linarith))).1
  have ratio_le_sum_cross := hsub (Option ι) (fun _ => (Γ : ℤ)) (witt_vector_polynomial_construction p m u₁ e δ n) hη J I
  have hv' : M ∈ Φ ((index p m Γ I : ℤ) - index p m Γ J) := by
    rw [index_equals_weight_witt_vector_valuation_filtration_3_2 (by omega) I, index_equals_weight_witt_vector_valuation_filtration_3_2 (by omega) J]
    exact ratio_le_sum_cross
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

end bounded_height_framework_2.witt_vector_valuation_filtration
