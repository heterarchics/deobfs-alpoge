import Proofs.teichmuller_lift_division

noncomputable section
namespace bounded_height_framework_2.witt_vector_valuation_filtration
open MvPolynomial entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions bounded_height_framework_2.V bounded_height_framework_2.V.four_distinct_indices
open bounded_height_framework_2.height_bound_implications.ratio_in_submodule (local_chart_data_theta_series_lie_algebra)
open bounded_height_framework_2.V.abelian_variety_data (witt_filter_submodule derivation_in_unit_ball)

section Graded
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {K S κ : Type} [Field K] [CommRing S] [Algebra K S]

private def filtration_data_structure_module_map_teichmuller (Φ : ℤ → Submodule K S) (ω : (tree_node_tree_pullback_submodule fun _ : κ => m + 1) → ℤ) (γ : ℤ)
    (a : WittVector p (computable_with_exp_bound S fun _ : κ => m + 1)) : Prop :=
  ∀ j ≤ m, ∀ I, (a.coeff j).coeff I ∈ Φ (Finsupp.weight ω I - p ^ j * (γ - 2 * j))

private def ring_like_structure_on_relation (Φ : ℤ → Submodule K S) (ω : (tree_node_tree_pullback_submodule fun _ : κ => m + 1) → ℤ) : Prop :=
  (∀ γ (a b : WittVector p (computable_with_exp_bound S fun _ : κ => m + 1)), filtration_data_structure_module_map_teichmuller Φ ω γ a → filtration_data_structure_module_map_teichmuller Φ ω γ b →
    filtration_data_structure_module_map_teichmuller Φ ω γ (a + b) ∧ filtration_data_structure_module_map_teichmuller Φ ω γ (-a)) ∧
  ∀ γ γ' (a b : WittVector p (computable_with_exp_bound S fun _ : κ => m + 1)), filtration_data_structure_module_map_teichmuller Φ ω γ a → filtration_data_structure_module_map_teichmuller Φ ω γ' b →
    filtration_data_structure_module_map_teichmuller Φ ω (γ + γ') (a * b)

variable {Φ : ℤ → Submodule K S} {ω : (tree_node_tree_pullback_submodule fun _ : κ => m + 1) → ℤ} {γ γ' : ℤ}
  {a b : WittVector p (computable_with_exp_bound S fun _ : κ => m + 1)}

private lemma witt_filter_zero (γ : ℤ) : filtration_data_structure_module_map_teichmuller (p := p) Φ ω γ 0 := fun j _ I => by
  simp [WittVector.zero_coeff]

omit [Fact p.Prime] in
private lemma filtration_data_structure_module_map_teichmuller.mono (hΦ : Monotone Φ) (ha : filtration_data_structure_module_map_teichmuller Φ ω γ a) (h : γ' ≤ γ) :
    filtration_data_structure_module_map_teichmuller Φ ω γ' a := fun j hj I =>
  hΦ (sub_le_sub_left (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) _) (ha j hj I)

private lemma filtration_data_structure_module_map_teichmuller.add (hC : ring_like_structure_on_relation (p := p) Φ ω) (ha : filtration_data_structure_module_map_teichmuller Φ ω γ a) (hb : filtration_data_structure_module_map_teichmuller Φ ω γ b) :
    filtration_data_structure_module_map_teichmuller Φ ω γ (a + b) := (hC.1 γ a b ha hb).1

private lemma filtration_data_structure_module_map_teichmuller.int_neg_primrec (hC : ring_like_structure_on_relation (p := p) Φ ω) (ha : filtration_data_structure_module_map_teichmuller Φ ω γ a) : filtration_data_structure_module_map_teichmuller Φ ω γ (-a) :=
  (hC.1 γ a a ha ha).2

private lemma filtration_data_structure_module_map_teichmuller.witt_filter_mul (hC : ring_like_structure_on_relation (p := p) Φ ω) (hΦ : Monotone Φ)
    (ha : filtration_data_structure_module_map_teichmuller Φ ω γ a) (hb : filtration_data_structure_module_map_teichmuller Φ ω γ' b) (h : 0 ≤ γ') : filtration_data_structure_module_map_teichmuller Φ ω γ (a * b) :=
  (hC.2 γ γ' a b ha hb).mono hΦ (by linarith)

private lemma filtration_data_structure_module_map_teichmuller.witt_filter_pow_one_plus_b (hC : ring_like_structure_on_relation (p := p) Φ ω) (hΦ : Monotone Φ)
    (hγ : 0 ≤ γ) (hb : filtration_data_structure_module_map_teichmuller Φ ω γ b) : ∀ a : ℕ, filtration_data_structure_module_map_teichmuller Φ ω γ ((1 + b) ^ a - 1)
  | 0 => by
    rw [pow_zero, sub_self]
    exact witt_filter_zero γ
  | a + 1 => by
    have ih := filtration_data_structure_module_map_teichmuller.witt_filter_pow_one_plus_b hC hΦ hγ hb a
    have e : (1 + b) ^ (a + 1) - 1 = ((1 + b) ^ a - 1) + (((1 + b) ^ a - 1) * b + b) := by ring
    rw [e]
    exact ih.add hC ((ih.witt_filter_mul hC hΦ hb hγ).add hC hb)

private lemma filtration_data_structure_module_map_teichmuller.witt_filter_alternating_sum (hC : ring_like_structure_on_relation (p := p) Φ ω) (hΦ : Monotone Φ)
    (hγ : 0 ≤ γ) (hb : filtration_data_structure_module_map_teichmuller Φ ω γ b) :
    ∀ n : ℕ, filtration_data_structure_module_map_teichmuller Φ ω γ (∑ i ∈ Finset.range (n + 1), (-b) ^ i - 1)
  | 0 => by
    rw [zero_add, Finset.sum_range_one, pow_zero, sub_self]
    exact witt_filter_zero γ
  | n + 1 => by
    have ih := filtration_data_structure_module_map_teichmuller.witt_filter_alternating_sum hC hΦ hγ hb n
    have e : ∑ i ∈ Finset.range (n + 1 + 1), (-b) ^ i - 1 =
        (∑ i ∈ Finset.range (n + 1), (-b) ^ i - 1) * (-b) + (-b) := by
      rw [Finset.sum_range_succ']
      simp only [pow_succ, ← Finset.sum_mul, pow_zero]
      ring
    rw [e]
    exact (ih.witt_filter_mul hC hΦ (hb.int_neg_primrec hC) hγ).add hC (hb.int_neg_primrec hC)

private lemma filtration_data_structure_module_map_teichmuller.witt_filter_verschiebung (hC : ring_like_structure_on_relation (p := p) Φ ω) (hΦ : Monotone Φ)
    (hγ : 0 ≤ γ) {h : WittVector p (computable_with_exp_bound S fun _ : κ => m + 1)} (hh : filtration_data_structure_module_map_teichmuller Φ ω γ h) (e : ℤ)
    (n : ℕ) : filtration_data_structure_module_map_teichmuller Φ ω γ (unit_correction_factor p h e (n + 1) - 1) := by
  have hA := hh.witt_filter_pow_one_plus_b hC hΦ hγ e.toNat
  have hB := (hh.witt_filter_alternating_sum hC hΦ hγ n).witt_filter_pow_one_plus_b hC hΦ hγ (-e).toNat
  have eq : unit_correction_factor p h e (n + 1) - 1 = ((1 + h) ^ e.toNat - 1) +
      (((1 + h) ^ e.toNat - 1) *
        ((1 + (∑ i ∈ Finset.range (n + 1), (-h) ^ i - 1)) ^ (-e).toNat - 1) +
        ((1 + (∑ i ∈ Finset.range (n + 1), (-h) ^ i - 1)) ^ (-e).toNat - 1)) := by
    rw [unit_correction_factor]
    ring
  rw [eq]
  exact hA.add hC ((hA.witt_filter_mul hC hΦ hB hγ).add hC hB)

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

end Graded

section refined_local_solution_data
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {K S ι : Type} [Field K] [CommRing S] [Algebra K S]
  {Φ : ℤ → Submodule K S} {ω : (tree_node_tree_pullback_submodule fun _ : Option ι => m + 1) → ℤ}

omit [Fact p.Prime] in
private lemma ring_identity_aW_one_plus_eta {A : Type} [CommRing A] (a W η : A) :
    a * W * (1 + η) - a = a * ((W - 1) + ((W - 1) * η + η)) := by ring

private lemma valuation_difference_bound_witt_vector_valuation_filtration_3 (hC : ring_like_structure_on_relation (p := p) Φ ω) (hΦ : Monotone Φ) (house_one_le_one_house_function_and_theta_polynomials : (1 : S) ∈ Φ 0)
    {Γ h_gamma_5 delta_2 : ℤ} (hω : ∀ v, ω v = p ^ v.1.2 * (Γ - 2 * v.1.2)) (hΓ : 0 ≤ Γ) (h_update_preserves_bound : delta_2 ≤ 0)
    (gamma_nonneg : 0 ≤ Γ + delta_2) {x : valuation_ring_structure p ι S} {u₁ : WittVector p S}
    (hx : ∀ l, filtration_data_structure_module_map_teichmuller Φ ω h_gamma_5 (WittVector.map C (x l))) (hu : filtration_data_structure_module_map_teichmuller Φ ω delta_2 (WittVector.map C u₁))
    (e : ι → ℤ) {δ : ℕ} (hδ : δ ≤ 1) (n : ℕ) (l : ι) :
    filtration_data_structure_module_map_teichmuller Φ ω (h_gamma_5 + (Γ + delta_2))
      (teichmuller_lift_component p m x u₁ e δ (n + 1) l - WittVector.map C (x l)) := by
  have hη : filtration_data_structure_module_map_teichmuller Φ ω Γ (teichm_ller_lift p (fun _ : Option ι => m + 1) S (some l)) := witt_vector_valuation_base_case house_one_le_one_house_function_and_theta_polynomials hω _
  have hh : filtration_data_structure_module_map_teichmuller Φ ω (Γ + delta_2) ((δ : WittVector p (computable_with_exp_bound S fun _ : Option ι => m + 1)) *
      WittVector.map C u₁ * teichm_ller_lift p (fun _ : Option ι => m + 1) S none) := by
    obtain rfl | rfl : δ = 0 ∨ δ = 1 := by omega
    · rw [Nat.cast_zero, zero_mul, zero_mul]
      exact witt_filter_zero _
    · rw [Nat.cast_one, one_mul, add_comm]
      exact hC.2 _ _ _ _ hu (witt_vector_valuation_base_case house_one_le_one_house_function_and_theta_polynomials hω _)
  have hW := hh.witt_filter_verschiebung hC hΦ gamma_nonneg (e l) n
  rw [teichmuller_lift_component, ring_identity_aW_one_plus_eta]
  exact hC.2 _ _ _ _ (hx l) (hW.add hC ((hW.witt_filter_mul hC hΦ hη hΓ).add hC
    (hη.mono hΦ (by linarith))))

end refined_local_solution_data

section Expansion
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {K S ι : Type} [Field K] [CommRing S] [Algebra K S]

private lemma eval_coeff_shift_decomposition (x : valuation_ring_structure p ι S) (ζ : valuation_ring_structure p ι (computable_with_exp_bound S fun _ : Option ι => m + 1))
    (Q : local_chart_data_theta_series_lie_algebra K (m + 1) ι) (J : spanning_communicator_condition fun _ : Option ι => m + 1) :
    (ev K _ (fun l => WittVector.map C (x l) + ζ l) Q).coeff J =
      ∑ I ∈ (shift p m x Q).support,
        (shift p m x Q).coeff I * (ev K _ ζ (monomial I 1)).coeff J := by
  classical
  let φ : (computable_with_exp_bound S fun _ : ι => m + 1) →ₐ[S] computable_with_exp_bound S fun _ : Option ι => m + 1 :=
    aeval fun v => (ζ v.1.1).coeff v.1.2
  let z : valuation_ring_structure p ι (computable_with_exp_bound S fun _ : ι => m + 1) :=
    valuation_ring_structure.map (C : S →+* computable_with_exp_bound S fun _ : ι => m + 1) x + teichm_ller_lift p (fun _ : ι => m + 1) S
  have hz : shift p m x Q = ev K _ z Q := rfl
  have hC : ∀ l, WittVector.map φ.toRingHom (WittVector.map C (x l)) =
      WittVector.map C (x l) := by
    intro l
    ext n
    simp [WittVector.map_coeff, φ]
  have hypothesis_name : ∀ v : tree_node_tree_pullback_submodule fun _ : ι => m + 1,
      (WittVector.map C (x v.1.1) + ζ v.1.1).coeff v.1.2 = φ ((z v.1.1).coeff v.1.2) := by
    intro v
    have hj : v.1.2 < m + 1 := v.2
    have pred_trace : WittVector.truncate (m + 1) (WittVector.map φ.toRingHom (z v.1.1)) =
        WittVector.truncate (m + 1) (WittVector.map C (x v.1.1) + ζ v.1.1) := by
      simp only [z, Pi.add_apply, map_add]
      congr 1
      · exact congrArg _ (hC v.1.1)
      · refine TruncatedWittVector.ext fun i => ?_
        rw [WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.map_coeff,
          witt_polynomial_coeff i.2]
        simp only [φ, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
        erw [aeval_X]
    have := congrArg (fun y => y.coeff ⟨v.1.2, hj⟩) pred_trace
    simp only [WittVector.coeff_truncate, WittVector.map_coeff] at this
    exact this.symm
  have hom : (aeval fun v : tree_node_tree_pullback_submodule (fun _ : ι => m + 1) =>
      (WittVector.map C (x v.1.1) + ζ v.1.1).coeff v.1.2 : local_chart_data_theta_series_lie_algebra K (m + 1) ι →ₐ[K] _) =
      (φ.restrictScalars K).comp (aeval fun v => (z v.1.1).coeff v.1.2) := by
    refine MvPolynomial.algHom_ext fun v => ?_
    rw [aeval_X, AlgHom.comp_apply, aeval_X, AlgHom.restrictScalars_apply]
    exact hypothesis_name v
  have key : ev K _ (fun l => WittVector.map C (x l) + ζ l) Q = φ (shift p m x Q) := by
    rw [hz]
    exact congrArg (fun f => f Q) hom
  rw [key]
  conv_lhs => rw [(shift p m x Q).as_sum]
  rw [map_sum, MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  simp only [φ, ev, aeval_monomial, map_one, one_mul, MvPolynomial.algebraMap_eq, coeff_C_mul]

end Expansion

section Weights
variable {p : ℕ} [Fact p.Prime] {m : ℕ}

omit [Fact p.Prime] in
private lemma index_equals_weight_witt_vector_valuation_filtration_3_2 {κ : Type} {Γ : ℕ} (hΓ : 2 * m ≤ Γ) (I : spanning_communicator_condition fun _ : κ => m + 1) :
    ((index p m Γ I : ℕ) : ℤ) = Finsupp.weight
      (fun v : tree_node_tree_pullback_submodule (fun _ : κ => m + 1) => (p : ℤ) ^ v.1.2 * ((Γ : ℤ) - 2 * v.1.2)) I := by
  rw [index, Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum, Nat.cast_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  have ratio_le_sum_cross : v.1.2 < m + 1 := v.2
  rw [smul_eq_mul, nsmul_eq_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_sub (by omega)]
  push_cast
  ring

omit [Fact p.Prime] in
private lemma nonneg_t_from_height_bound {κ : Type} {γ : ℤ} (hγ : 2 * m ≤ γ) (I : spanning_communicator_condition fun _ : κ => m + 1) :
    0 ≤ Finsupp.weight
      (fun v : tree_node_tree_pullback_submodule (fun _ : κ => m + 1) => (p : ℤ) ^ v.1.2 * (γ - 2 * v.1.2)) I := by
  rw [Finsupp.weight_apply, Finsupp.sum]
  refine Finset.sum_nonneg fun v _ => ?_
  have ratio_le_sum_cross : v.1.2 < m + 1 := v.2
  have h : (0 : ℤ) ≤ γ - 2 * v.1.2 := by omega
  rw [nsmul_eq_mul]
  exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) h)

private lemma conditional_submodule_membership {K S : Type} [Field K] [CommRing S] [Algebra K S] {a : ℤ}
    {X : Submodule K S} {y : S} (h : y ∈ (if a < 0 then ⊥ else X)) (hy : y ≠ 0) :
    0 ≤ a ∧ y ∈ X := by
  split_ifs at h with ha
  · exact absurd ((Submodule.mem_bot K).1 h) hy
  · exact ⟨by omega, h⟩

omit [Fact p.Prime] in
private lemma real_power_inequality_witt_vector_valuation_filtration_3 {c j : ℕ} (hp : 0 < p) :
    (c : ℝ) * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ (m + 1) ≤
      (c : ℝ) * ((-((p : ℤ) ^ j * (-1 - 2 * (j : ℤ))) : ℤ) : ℝ) / (p : ℝ) ^ m := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  push_cast
  have key : (c : ℝ) * (-((p : ℝ) ^ j * (-1 - 2 * (j : ℝ)))) * (p : ℝ) ^ (m + 1) -
      (c : ℝ) * (p : ℝ) ^ (j + 1) * (p : ℝ) ^ m = (c : ℝ) * p ^ j * p ^ m * p * (2 * j) := by ring
  have : 0 ≤ (c : ℝ) * p ^ j * p ^ m * p * (2 * j) := by positivity
  linarith

end Weights

theorem submodule_theorem_conditional_witt_vector_valuation_filtration_3_3 : submodule_theorem_conditional_witt_vector_valuation_filtration_3_2 := by
  intro sl_condition hSub p _ m Γ θ D k c ε N δ K S ι κ η _ _ _ _ _ _ Q e x u' t u u₁ y v w 𝔅 h_set_eq_singleton hu₁ h_last_component_16
    J left_kernel_of_one_minus_eps
  classical
  obtain ⟨hΓ, hk, -, -, hδ, -, -, -, ⟨-, a', w_prime_exists, ha'⟩, hx, -⟩ := h_set_eq_singleton
  have h_u1_eq_aprime : u₁ = a' := by
    calc u₁ = u₁ * (u * a') := by rw [w_prime_exists, mul_one]
      _ = (u * u₁) * a' := by ring
      _ = a' := by rw [hu₁, one_mul]
  rw [← h_u1_eq_aprime] at ha'
  have hδ1 : δ ≤ 1 := by rcases hδ with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> omega
  obtain ⟨hmono, house_one_le_one_house_function_and_theta_polynomials, h_theta_bound_9, -, -, -, -, -⟩ := sl_condition p K (m + 1) η S w
  have hp : 0 < p := (Fact.out : p.Prime).pos
  set n := (θ + 1) * p ^ m with hn
  let ζ : valuation_ring_structure p ι (computable_with_exp_bound S fun _ : Option ι => m + 1) := fun l =>
    teichmuller_lift_component p m x u₁ e δ (n + 1) l - WittVector.map C (x l)
  have hP : evaluated_lifted_polynomial p m Q x u₁ e δ (n + 1) =
      ev K _ (fun l => WittVector.map C (x l) + ζ l) Q := by
    have existence_special_eigenvector : teichmuller_lift_component p m x u₁ e δ (n + 1) =
        fun l => WittVector.map C (x l) + ζ l := by
      funext l
      exact (add_sub_cancel _ _).symm
    rw [evaluated_lifted_polynomial, existence_special_eigenvector]
  rw [hP, eval_coeff_shift_decomposition]
  refine Submodule.sum_mem _ fun I _ => ?_
  by_cases h0 : (ev K _ ζ (monomial I 1)).coeff J = 0
  · rw [h0, mul_zero]
    exact zero_mem _
  let ω : (tree_node_tree_pullback_submodule fun _ : Option ι => m + 1) → ℤ := fun v =>
    (p : ℤ) ^ v.1.2 * ((Γ : ℤ) - 2 * v.1.2)
  have h_weight_eq_index : Finsupp.weight ω J = (index p m Γ J : ℤ) := (index_equals_weight_witt_vector_valuation_filtration_3_2 (by omega) J).symm
  have hJ' : (index p m Γ J : ℤ) < θ * (p : ℤ) ^ m := by exact_mod_cast left_kernel_of_one_minus_eps
  let Φ₁ : ℤ → Submodule K S := fun a => if a < 0 then ⊥ else ⊤
  have hΦ₁ : Monotone Φ₁ := by
    intro a b hab
    simp only [Φ₁]
    split_ifs <;> first | exact le_rfl | exact bot_le | exact le_top | (exfalso; omega)
  have h_one_mem : (1 : S) ∈ Φ₁ 0 := by simp [Φ₁]
  have h_submultiplicative : ∀ a b, Φ₁ a * Φ₁ b ≤ Φ₁ (a + b) := by
    intro a b
    simp only [Φ₁]
    split_ifs <;> first | (exfalso; omega) | simp
  obtain ⟨h_sub_result, h_sub_result_4, hsub₁⟩ := hSub p m K S (Option ι) Φ₁ ω hΦ₁ h_one_mem h_submultiplicative
  have hC₁ : ring_like_structure_on_relation (p := p) Φ₁ ω := ⟨h_sub_result, h_sub_result_4⟩
  have h_filtration_map : ∀ s : WittVector p S, filtration_data_structure_module_map_teichmuller Φ₁ ω 0 (WittVector.map C s) := fun s =>
    witt_vector_valuation_map fun j _ => by
      have h1 := pow_nonneg (Int.natCast_nonneg p) j
      have h2 := Int.natCast_nonneg j
      have hnn : ¬ (-((p : ℤ) ^ j * (0 - 2 * j)) < 0) := by nlinarith
      simp only [Φ₁, hnn, ↓reduceIte]
      exact Submodule.mem_top
  have hζ₁ : ∀ l, filtration_data_structure_module_map_teichmuller Φ₁ ω Γ (ζ l) := fun l =>
    (valuation_difference_bound_witt_vector_valuation_filtration_3 hC₁ hΦ₁ h_one_mem (fun _ => rfl) (by positivity) le_rfl (by positivity)
      (fun l => h_filtration_map _) (h_filtration_map _) e hδ1 n l).mono hΦ₁ (by simp)
  have hv₁ := hsub₁ ι (fun _ => (Γ : ℤ)) ζ hζ₁ I J
  beta_reduce at hv₁
  obtain ⟨conditional_submodule_membership_2, -⟩ := conditional_submodule_membership hv₁ h0
  have hI := index_equals_weight_witt_vector_valuation_filtration_3_2 (p := p) (κ := ι) (by omega : 2 * m ≤ Γ) I
  rw [← hI] at conditional_submodule_membership_2
  have hle : (index p m Γ I : ℤ) < θ * (p : ℤ) ^ m := by linarith
  have ideal_restriction_norm_bound : (shift p m x Q).coeff I ∈ 𝔅 := h_last_component_16 I (by exact_mod_cast hle)
  have hp0 : (0 : ℝ) < (p : ℝ) ^ m := by positivity
  let Φ₂ : ℤ → Submodule K S := fun a =>
    if a < 0 then ⊥ else witt_filter_submodule p K (m + 1) w ((c : ℝ) * a / (p : ℝ) ^ m)
  have hΦ₂ : Monotone Φ₂ := by
    intro a b hab
    simp only [Φ₂]
    split_ifs
    · exact le_rfl
    · exact bot_le
    · exfalso; omega
    · exact hmono (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by exact_mod_cast hab) (Nat.cast_nonneg c)) hp0.le)
  have h_one_in_phi2 : (1 : S) ∈ Φ₂ 0 := by simpa [Φ₂] using house_one_le_one_house_function_and_theta_polynomials
  have h_phi2_subadditive : ∀ a b, Φ₂ a * Φ₂ b ≤ Φ₂ (a + b) := by
    intro a b
    by_cases ha : a < 0
    · simp [Φ₂, ha]
    by_cases hb : b < 0
    · simp [Φ₂, hb]
    have hab : ¬ a + b < 0 := by omega
    simp only [Φ₂, ha, hb, hab, ↓reduceIte]
    refine Submodule.mul_le.2 fun y hy z hz => ?_
    have e : (c : ℝ) * ((a + b : ℤ) : ℝ) / (p : ℝ) ^ m = c * a / p ^ m + c * b / p ^ m := by
      push_cast
      ring
    rw [e]
    exact h_theta_bound_9 _ _ y z hy hz
  obtain ⟨h_sub_result_3, h_sub_witness, h_sub_result_2⟩ := hSub p m K S (Option ι) Φ₂ ω hΦ₂ h_one_in_phi2 h_phi2_subadditive
  have hC₂ : ring_like_structure_on_relation (p := p) Φ₂ ω := ⟨h_sub_result_3, h_sub_witness⟩
  have h_witt_prop : ∀ s : WittVector p S, derivation_in_unit_ball p K (m + 1) w c s →
      filtration_data_structure_module_map_teichmuller Φ₂ ω (-1) (WittVector.map C s) := fun s hs => witt_vector_valuation_map fun j hj => by
    have h1 := pow_nonneg (Int.natCast_nonneg p) j
    have h2 := Int.natCast_nonneg j
    have hnn : ¬ (-((p : ℤ) ^ j * (-1 - 2 * j)) < 0) := by nlinarith
    simp only [Φ₂, hnn, ↓reduceIte]
    exact hmono (real_power_inequality_witt_vector_valuation_filtration_3 hp) (hs j (by omega))
  have hζ₂ : ∀ l, filtration_data_structure_module_map_teichmuller Φ₂ ω (-1 + ((Γ : ℤ) + -1)) (ζ l) := fun l =>
    valuation_difference_bound_witt_vector_valuation_filtration_3 hC₂ hΦ₂ h_one_in_phi2 (fun _ => rfl) (by positivity) (by norm_num) (by omega)
      (fun l => h_witt_prop _ (hx l).1) (h_witt_prop _ ha') e hδ1 n l
  have hv₂ := h_sub_result_2 ι (fun _ => -1 + ((Γ : ℤ) + -1)) ζ hζ₂ I J
  beta_reduce at hv₂
  obtain ⟨-, h_submodule_mem⟩ := conditional_submodule_membership hv₂ h0
  have hw₀ := nonneg_t_from_height_bound (p := p) (κ := ι) (γ := -1 + ((Γ : ℤ) + -1)) (by omega) I
  have hA : ((Finsupp.weight ω J - Finsupp.weight (fun v : tree_node_tree_pullback_submodule (fun _ : ι => m + 1) =>
      (p : ℤ) ^ v.1.2 * (-1 + ((Γ : ℤ) + -1) - 2 * v.1.2)) I : ℤ) : ℝ) ≤ θ * (p : ℝ) ^ m := by
    have : Finsupp.weight ω J - Finsupp.weight (fun v : tree_node_tree_pullback_submodule (fun _ : ι => m + 1) =>
        (p : ℤ) ^ v.1.2 * (-1 + ((Γ : ℤ) + -1) - 2 * v.1.2)) I ≤ θ * (p : ℤ) ^ m := by linarith
    exact_mod_cast this
  have hθ : c * θ ≤ (c + k + 2) ^ 5 := by
    calc c * θ ≤ (c + k + 2) * (c + k + 2) := Nat.mul_le_mul (by omega) (by omega)
      _ = (c + k + 2) ^ 2 := (sq _).symm
      _ ≤ (c + k + 2) ^ 5 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have total_coeff_degree : (c : ℝ) * ((Finsupp.weight ω J - Finsupp.weight (fun v : tree_node_tree_pullback_submodule (fun _ : ι => m + 1) =>
      (p : ℤ) ^ v.1.2 * (-1 + ((Γ : ℤ) + -1) - 2 * v.1.2)) I : ℤ) : ℝ) / (p : ℝ) ^ m ≤
      (((c + k + 2) ^ 5 : ℕ) : ℝ) := by
    rw [div_le_iff₀ hp0]
    calc (c : ℝ) * _ ≤ c * (θ * (p : ℝ) ^ m) := mul_le_mul_of_nonneg_left hA (Nat.cast_nonneg c)
      _ = ((c * θ : ℕ) : ℝ) * (p : ℝ) ^ m := by push_cast; ring
      _ ≤ (((c + k + 2) ^ 5 : ℕ) : ℝ) * (p : ℝ) ^ m :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hθ) hp0.le
  exact Submodule.mul_mem_mul ideal_restriction_norm_bound (hmono total_coeff_degree h_submodule_mem)

end bounded_height_framework_2.witt_vector_valuation_filtration
