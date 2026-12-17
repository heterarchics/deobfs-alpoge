module
public import Proofs.valuation_sub_level_sets
public import Proofs.gaussian_chernoff_bound

@[expose] public section

open Filter Topology Matrix
open scoped BigOperators
noncomputable section
namespace entropy_decomposition_determinant

variable {N : Type} [class_with_size_at_least_two N] {Q : path_x N → Prop} {J f : functional_on_states_type N} {Δ : ℕ → functional_on_states_type N}
  {ρ κ ρ' κ' : Type}

namespace zeta_measure_structure
def holds_for_small_eta [DecidableEq ρ] (s : zeta_measure_structure N ρ κ) (φ : ℝ) : zeta_measure_structure N ρ (κ ⊕ ρ) :=
  ⟨fromCols s.v 1, Sum.elim s.x fun _ => path_x.integrable_zero_2, Sum.elim s.β fun _ => -φ⟩
def iterate_R_ge_two (x : path_x N) (β : ℝ) (x' : path_x N) (β' : ℝ) : zeta_measure_structure N Unit Bool :=
  ⟨of fun _ _ => 1, fun b => if b then x' else x, fun b => if b then β' else β⟩

private def extend_column (s : zeta_measure_structure N ρ κ) (i : κ) (x' : path_x N) (β' : ℝ) : zeta_measure_structure N ρ (κ ⊕ Unit) :=
  ⟨fromCols s.v (of fun j _ => s.v j i), Sum.elim s.x fun _ => x', Sum.elim s.β fun _ => β'⟩

theorem solution_satisfies_property [DecidableEq ρ] {s : zeta_measure_structure N ρ κ} (hz : Q path_x.integrable_zero_2) (hx : ∀ i, Q (s.x i)) (φ : ℝ) :
    (s.holds_for_small_eta φ).is_basis_x Q :=
  ⟨fun i => Sum.rec hx (fun _ => hz) i, fun j => ⟨.inr j, fun j' => by simp [holds_for_small_eta, Matrix.one_apply]⟩⟩
theorem pair_construction_preserves_Q {x x' : path_x N} (hx : Q x) (hx' : Q x') (β β' : ℝ) : (iterate_R_ge_two x β x' β').is_basis_x Q :=
  ⟨fun b => by cases b <;> simp [iterate_R_ge_two, hx, hx'], fun _ => ⟨false, fun _ => by simp [iterate_R_ge_two]⟩⟩
private theorem scaled_pair_preserves_Q {x x' : path_x N} (hx : Q x) (hx' : Q x') (ϑ : ℝ) : (pair_height_add x x' ϑ).is_basis_x Q :=
  ⟨fun b => by cases b <;> simp [pair_height_add, hx, hx'], fun _ => ⟨false, fun _ => by simp [pair_height_add]⟩⟩
theorem indexed_family_preserves_Q [DecidableEq ρ] {x : ρ → path_x N} (hx : ∀ j, Q (x j)) (β : ρ → ℝ) : (sup_of_scaled_elements x β).is_basis_x Q :=
  ⟨hx, fun j => ⟨j, fun j' => by simp [sup_of_scaled_elements, Matrix.one_apply]⟩⟩
theorem is_basis_x.extract_fin_option [DecidableEq ρ] [DecidableEq ρ'] {s : zeta_measure_structure N ρ κ} {s' : zeta_measure_structure N ρ' κ'} (h : s.is_basis_x Q)
    (h' : ∀ i, Q (s'.x i)) {u : Matrix ρ κ' ℤ}
    (hu : ∀ j, ∃ i, (∀ j', s'.v j' i = if j' = j then 1 else 0) ∧ ∀ k, u k i = 0) : (s.extract_fin_option u s').is_basis_x Q := by
  refine ⟨fun i => ?_, fun j => ?_⟩
  · exact Sum.rec h.1 h' i
  · rcases j with j | j
    · obtain ⟨i, hi⟩ := h.2 j
      exact ⟨.inl i, fun j' => by rcases j' with j' | j' <;> simp [zeta_measure_structure.extract_fin_option, hi]⟩
    · obtain ⟨i, hi, hu0⟩ := hu j
      exact ⟨.inr i, fun j' => by rcases j' with j' | j' <;> simp [zeta_measure_structure.extract_fin_option, hi, hu0]⟩
theorem is_basis_x.height_sum_le_bounded_arithmetic_instances_3 [DecidableEq ρ] [DecidableEq ρ'] {s : zeta_measure_structure N ρ κ} {s' : zeta_measure_structure N ρ' κ'} (h : s.is_basis_x Q)
    (h' : s'.is_basis_x Q) : (s.height_sum_le_bounded_arithmetic_instances_3 s').is_basis_x Q :=
  h.extract_fin_option h'.1 fun j => let ⟨i, hi⟩ := h'.2 j; ⟨i, hi, fun _ => rfl⟩
end zeta_measure_structure

namespace entropy_admissibility
variable (h : entropy_admissibility Q f) [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ']
include h

theorem domination_inequality_under_embedding {s : zeta_measure_structure N ρ κ} {s' : zeta_measure_structure N ρ' κ'} (hs : s.is_basis_x Q) (hs' : s'.is_basis_x Q) (e : ρ' ≃ ρ)
    (c : κ' → κ) (boolean_component_weight : ∀ j i, s'.v j i = s.v (e j) (c i)) (hx : ∀ i, s'.x i = s.x (c i))
    (hβ : ∀ i, s'.β i ≤ s.β (c i)) : f s' ≤ f s := by
  classical
  refine h.mono s s' ((1 : Matrix ρ ρ ℤ).submatrix e (Equiv.refl ρ))
    ((1 : Matrix ρ ρ ℤ).submatrix (Equiv.refl ρ) e) (of fun k i => if c i = k then 1 else 0) hs hs'
        ?_ ?_ ?_ ?_
  · rw [Matrix.submatrix_mul_equiv, Matrix.mul_one, Matrix.submatrix_one_equiv]
  · rw [Matrix.submatrix_mul_equiv, Matrix.mul_one]; exact Matrix.submatrix_one_equiv _
  · ext j i; simp [Matrix.mul_apply, Matrix.one_apply, boolean_component_weight]
  · intro k i hq
    obtain rfl : c i = k := by by_contra kernel_nonzero; simp [kernel_nonzero] at hq
    exact ⟨(hx i).symm, hβ i⟩

theorem equality_under_bijection {s : zeta_measure_structure N ρ κ} {s' : zeta_measure_structure N ρ' κ'} (hs : s.is_basis_x Q) (hs' : s'.is_basis_x Q) (e : ρ' ≃ ρ)
    (c : κ' ≃ κ) (boolean_component_weight : ∀ j i, s'.v j i = s.v (e j) (c i)) (hx : ∀ i, s'.x i = s.x (c i))
    (hβ : ∀ i, s'.β i = s.β (c i)) : f s' = f s :=
  le_antisymm (h.domination_inequality_under_embedding hs hs' e c boolean_component_weight hx fun i => (hβ i).le)
    (h.domination_inequality_under_embedding hs' hs e.symm c.symm (fun j i => by simpa using (boolean_component_weight (e.symm j) (c.symm i)).symm)
      (fun i => by simpa using (hx (c.symm i)).symm) fun i => by simpa using (hβ (c.symm i)).ge)

theorem pair_f_value_decomposition {x x' : path_x N} (hx : Q x) (hx' : Q x') (β β' : ℝ) :
    f (zeta_measure_structure.iterate_R_ge_two x β x' β') = f (zeta_measure_structure.pair_height_add x x' (β' - β)) + β := by
  have e : zeta_measure_structure.iterate_R_ge_two x β x' β' = (zeta_measure_structure.pair_height_add x x' (β' - β)).replace_coefficients_basis_system_property_preservation fun i => (zeta_measure_structure.pair_height_add x x' (β' - β)).β i
      + β := by
    simp only [zeta_measure_structure.iterate_R_ge_two, zeta_measure_structure.pair_height_add, zeta_measure_structure.replace_coefficients_basis_system_property_preservation]
    congr 1
    funext b
    cases b <;> simp
  rw [e, h.raise _ β (zeta_measure_structure.scaled_pair_preserves_Q hx hx' _)]
  simp

theorem val_swap_inequality {x x' : path_x N} (hx : Q x) (hx' : Q x') (β β' : ℝ) :
    f (zeta_measure_structure.iterate_R_ge_two x β x' β') = f (zeta_measure_structure.iterate_R_ge_two x' β' x β) :=
  h.equality_under_bijection (zeta_measure_structure.pair_construction_preserves_Q hx' hx β' β) (zeta_measure_structure.pair_construction_preserves_Q hx hx' β β') (Equiv.refl Unit)
    (Function.Involutive.toPerm _ Bool.not_not) (fun _ _ => rfl) (fun b => by cases b <;> rfl)
    fun b => by cases b <;> rfl

theorem f_of_pairing_eq_beta_pair_function_properties_3 {x : path_x N} (hx : Q x) (β : ℝ) : f (zeta_measure_structure.iterate_R_ge_two x β x β) = β := by
  have hd : (zeta_measure_structure.sup_of_scaled_elements (fun _ : Unit => x) fun _ => β).is_basis_x Q := zeta_measure_structure.indexed_family_preserves_Q (fun _ => hx) _
  have ht := zeta_measure_structure.pair_construction_preserves_Q hx hx β β
  have h_forall_k_j : f (zeta_measure_structure.sup_of_scaled_elements (fun _ : Unit => x) fun _ => β) = β := by rw [h.diag _ _ fun _ => hx]; simp
  refine (le_antisymm ?_ ?_).trans h_forall_k_j
  · exact h.domination_inequality_under_embedding hd ht (Equiv.refl Unit) (fun _ => ()) (fun _ _ => by simp [zeta_measure_structure.iterate_R_ge_two, zeta_measure_structure.sup_of_scaled_elements])
      (fun _ => by simp [zeta_measure_structure.iterate_R_ge_two, zeta_measure_structure.sup_of_scaled_elements]) fun _ => by simp [zeta_measure_structure.iterate_R_ge_two, zeta_measure_structure.sup_of_scaled_elements]
  · exact h.domination_inequality_under_embedding ht hd (Equiv.refl Unit) (fun _ => false) (fun _ _ => by simp [zeta_measure_structure.iterate_R_ge_two, zeta_measure_structure.sup_of_scaled_elements])
      (fun _ => by simp [zeta_measure_structure.iterate_R_ge_two, zeta_measure_structure.sup_of_scaled_elements]) fun _ => by simp [zeta_measure_structure.iterate_R_ge_two, zeta_measure_structure.sup_of_scaled_elements]

theorem f_single_update_bound {s : zeta_measure_structure N ρ κ} (hs : s.is_basis_x Q) [DecidableEq κ] (i : κ) {x' : path_x N} (hx' : Q x') (β' : ℝ) :
    f ⟨s.v, Function.update s.x i x', Function.update s.β i β'⟩ + s.β i ≤
      f s + f (zeta_measure_structure.iterate_R_ge_two (s.x i) (s.β i) x' β') := by
  have hS : (s.extend_column i x' β').is_basis_x Q :=
    ⟨fun c => Sum.rec hs.1 (fun _ => hx') c, fun j =>
      let ⟨k, hk⟩ := hs.2 j; ⟨.inl k, by simpa [zeta_measure_structure.extend_column] using hk⟩⟩
  have h1 : f ⟨s.v, Function.update s.x i x', Function.update s.β i β'⟩ ≤ f (s.extend_column i x' β') := by
    refine h.domination_inequality_under_embedding hS ⟨fun c => ?_, hs.2⟩ (Equiv.refl ρ) (fun k => if k = i then .inr () else
        .inl k)
      (fun j k => ?_) (fun k => ?_) (fun k => ?_)
    · by_cases hc : c = i <;> simp [hc, hx', hs.1 c]
    all_goals by_cases hk : k = i <;> simp [zeta_measure_structure.extend_column, hk]
  set D : zeta_measure_structure N Unit Unit := zeta_measure_structure.sup_of_scaled_elements (fun _ => s.x i) fun _ => s.β i with hD
  set T := zeta_measure_structure.iterate_R_ge_two (s.x i) (s.β i) x' β' with hT
  set u : Matrix Unit (κ ⊕ Unit) ℤ := of fun _ c => Sum.elim (fun _ => 0) (fun _ => 1) c with hu
  set c0 : Matrix ρ Unit ℤ := of fun j _ => s.v j i with hc0
  set q : Matrix (Bool ⊕ κ) (Unit ⊕ (κ ⊕ Unit)) ℤ := of fun a b => Sum.elim
    (fun _ => (if a = .inl false then 1 else 0) - if a = .inr i then 1 else 0)
    (Sum.elim (fun k => if a = .inr k then 1 else 0) fun _ => if a = .inl true then 1 else 0) b with
        hq
  have h_etale_chart : D.is_basis_x Q := zeta_measure_structure.indexed_family_preserves_Q (fun _ => hs.1 i) _
  have h_moller_condition : T.is_basis_x Q := zeta_measure_structure.pair_construction_preserves_Q (hs.1 i) hx' _ _
  have hB : (D.extract_fin_option u (s.extend_column i x' β')).is_basis_x Q := h_etale_chart.extract_fin_option hS.1 fun j =>
    let ⟨k, hk⟩ := hs.2 j; ⟨.inl k, by simpa [zeta_measure_structure.extend_column] using hk, fun _ => by simp [hu]⟩
  have nat_degree_eq_d : f D = s.β i := by rw [hD, h.diag _ _ fun _ => hs.1 i]; simp
  have h2 := h.three_way_shifted_sum D u _ h_etale_chart hS hB
  have h3 := h.add D _ h_etale_chart hS
  have h4 := h.add T s h_moller_condition hs
  have h5 : f (D.extract_fin_option u (s.extend_column i x' β')) ≤ f (T.height_sum_le_bounded_arithmetic_instances_3 s) := by
    refine h.mono (T.height_sum_le_bounded_arithmetic_instances_3 s) _ (fromBlocks 1 0 c0 1) (fromBlocks 1 0 (-c0) 1) q (h_moller_condition.height_sum_le_bounded_arithmetic_instances_3 hs) hB
      (by simp [fromBlocks_multiply]) (by simp [fromBlocks_multiply]) ?_ ?_
    · ext r b
      rcases r with r | r <;> rcases b with b | b | b <;>
        simp [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_sum_type, hq, hc0, hu, hD, hT,
            zeta_measure_structure.height_sum_le_bounded_arithmetic_instances_3, zeta_measure_structure.extract_fin_option, zeta_measure_structure.sup_of_scaled_elements,
          zeta_measure_structure.iterate_R_ge_two, zeta_measure_structure.extend_column]
    · intro a b hab
      rcases a with (⟨⟩ | ⟨⟩) | k <;> rcases b with ⟨⟩ | k' | ⟨⟩ <;>
        simp [hq, hD, hT, zeta_measure_structure.height_sum_le_bounded_arithmetic_instances_3, zeta_measure_structure.extract_fin_option, zeta_measure_structure.sup_of_scaled_elements, zeta_measure_structure.iterate_R_ge_two, zeta_measure_structure.extend_column] at hab ⊢
      all_goals subst hab; simp
  linarith

theorem f_full_update_bound {s : zeta_measure_structure N ρ κ} (hs : s.is_basis_x Q) {x' : κ → path_x N} (hx' : ∀ i, Q (x' i)) (β' : κ → ℝ) :
    f ⟨s.v, x', β'⟩ ≤ f s + ∑ i, (f (zeta_measure_structure.iterate_R_ge_two (s.x i) (s.β i) (x' i) (β' i)) - s.β i) := by
  classical
  suffices H : ∀ A : Finset κ, f ⟨s.v, fun i => if i ∈ A then x' i else s.x i,
      fun i => if i ∈ A then β' i else s.β i⟩ ≤ f s + ∑ i ∈ A, (f (zeta_measure_structure.iterate_R_ge_two (s.x i) (s.β i) (x' i)
          (β' i)) - s.β i) by
    simpa using H Finset.univ
  intro A
  refine Finset.induction_on A ?_ ?_
  · simp
  · intro a A ha ih
    set sc_from_ack_two : zeta_measure_structure N ρ κ := ⟨s.v, fun i => if i ∈ A then x' i else s.x i, fun i => if i ∈ A then β' i
        else s.β i⟩
      with hsA
    have boolean_component_weight : sc_from_ack_two.is_basis_x Q := ⟨fun i => by simp only [hsA]; split_ifs; exacts [hx' i, hs.1 i], hs.2⟩
    have key := h.f_single_update_bound boolean_component_weight a (hx' a) (β' a)
    rw [show sc_from_ack_two.x a = s.x a by simp [hsA, ha], show sc_from_ack_two.β a = s.β a by simp [hsA, ha]] at key
    have bound_monotone_exponent : (⟨s.v, fun i => if i ∈ insert a A then x' i else s.x i,
        fun i => if i ∈ insert a A then β' i else s.β i⟩ : zeta_measure_structure N ρ κ) =
        ⟨sc_from_ack_two.v, Function.update sc_from_ack_two.x a (x' a), Function.update sc_from_ack_two.β a (β' a)⟩ := by
      simp only [hsA, zeta_measure_structure.mk.injEq, true_and]
      constructor <;> funext j <;> by_cases hj : j = a <;> simp [hj]
    rw [bound_monotone_exponent, Finset.sum_insert ha]
    linarith

theorem shift_zero_le_id {s : zeta_measure_structure N ρ κ} (hz : Q path_x.integrable_zero_2) (hs : s.is_basis_x Q) (φ : ℝ) : f s ≤ f (s.holds_for_small_eta φ) :=
  h.domination_inequality_under_embedding (zeta_measure_structure.solution_satisfies_property hz hs.1 φ) hs (Equiv.refl ρ) Sum.inl (fun _ _ => by simp [zeta_measure_structure.holds_for_small_eta])
    (fun _ => rfl) fun _ => le_rfl
end entropy_admissibility

section Model
variable [DecidableEq N] (hQ : closed_property Q)
include hQ

theorem closed_property.J_at_zero_le_dist (hp : ∀ I x x' ϑ, Q x → Q x' → path_x.comparable_admissible_path_inner_product I x x' →
      f (zeta_measure_structure.pair_height_add x x' ϑ) ≤ ϑ + gaussian_truncated_expectation (path_x.distance_x I x x') ϑ) {x : path_x N} (hx : Q x) (ϑ : ℝ) :
    f (zeta_measure_structure.pair_height_add x path_x.integrable_zero_2 ϑ) - ϑ ≤ gaussian_truncated_expectation x.norm ϑ ∧
      f (zeta_measure_structure.pair_height_add path_x.integrable_zero_2 x ϑ) - ϑ ≤ gaussian_truncated_expectation x.norm ϑ := by
  obtain ⟨I, hI⟩ := hQ.plus hx
  have hd : path_x.distance_x I x path_x.integrable_zero_2 = x.norm := hI.inner_self_zero
  have hd' : path_x.distance_x I path_x.integrable_zero_2 x = x.norm := by
    rw [← hd]; unfold path_x.distance_x; congr 1
    exact intervalIntegral.integral_congr fun t _ => by ring
  constructor
  · have := hp I x path_x.integrable_zero_2 ϑ hx hQ.zero hI.is_admissible_implies_is_equivalent
    rw [hd] at this; linarith
  · have := hp I path_x.integrable_zero_2 x ϑ hQ.zero hx hI.is_admissible_implies_is_equivalent.symm
    rw [hd'] at this; linarith

variable (h : entropy_axioms_full Q J Δ) (hf : is_upper_bound_valuation Q J f)
include h hf
omit hQ in
theorem is_upper_bound_valuation.second_component_le_Q (I : Finset N) (x x' : path_x N) (ϑ : ℝ) (hx : Q x) (hx' : Q x') (hc : path_x.comparable_admissible_path_inner_product I x x') :
    f (zeta_measure_structure.pair_height_add x x' ϑ) ≤ ϑ + gaussian_truncated_expectation (path_x.distance_x I x x') ϑ :=
  (hf.le _ (zeta_measure_structure.scaled_pair_preserves_Q hx hx' ϑ)).trans_eq (h.pair I x x' ϑ hx hx' hc)

theorem is_upper_bound_valuation.J_at_zero_le_dist {x : path_x N} (hx : Q x) (ϑ : ℝ) :
    f (zeta_measure_structure.pair_height_add x path_x.integrable_zero_2 ϑ) - ϑ ≤ gaussian_truncated_expectation x.norm ϑ ∧
      f (zeta_measure_structure.pair_height_add path_x.integrable_zero_2 x ϑ) - ϑ ≤ gaussian_truncated_expectation x.norm ϑ :=
  hQ.J_at_zero_le_dist (fun I _ _ ϑ hx hx' hc => is_upper_bound_valuation.second_component_le_Q h hf I _ _ ϑ hx hx' hc) hx ϑ

theorem is_upper_bound_valuation.f_shift_tendsto_f_s [Fintype ρ] [DecidableEq ρ] [Fintype κ] {s : zeta_measure_structure N ρ κ} (hs : s.is_basis_x Q) :
    Tendsto (fun φ => f (s.holds_for_small_eta φ)) atTop (𝓝 (f s)) := by
  classical
  choose k hk using hs.2
  set D : zeta_measure_structure N ρ (κ ⊕ ρ) := ⟨fromCols s.v 1, Sum.elim s.x (s.x ∘ k), Sum.elim s.β (s.β ∘ k)⟩ with
      hD
  have h_etale_chart : D.is_basis_x Q :=
    ⟨fun c => Sum.rec hs.1 (fun c => hs.1 (k c)) c, fun j => ⟨.inr j, fun j' => by simp [hD, Matrix.one_apply]⟩⟩
  have hDf : f D ≤ f s := hf.f_prime_additive.domination_inequality_under_embedding hs h_etale_chart (Equiv.refl ρ) (Sum.elim id k)
    (fun j c => by rcases c with c | c <;> simp [hD, hk, Matrix.one_apply])
    (fun c => by rcases c with c | c <;> rfl) fun c => by rcases c with c | c <;> exact le_rfl
  have h_vanishes_2 : ∀ φ, f (s.holds_for_small_eta φ) ≤ f s + ∑ j, gaussian_truncated_expectation (s.x (k j)).norm (s.β (k j) - -φ) := by
    intro φ
    have hr := hf.f_prime_additive.f_full_update_bound h_etale_chart (x' := Sum.elim s.x fun _ => path_x.integrable_zero_2)
      (fun c => Sum.rec hs.1 (fun _ => hQ.zero) c) (Sum.elim s.β fun _ => -φ)
    have h1 : ∀ j, f (zeta_measure_structure.iterate_R_ge_two (s.x (k j)) (s.β (k j)) path_x.integrable_zero_2 (-φ)) - s.β (k j) ≤
        gaussian_truncated_expectation (s.x (k j)).norm (s.β (k j) - -φ) := fun j => by
      rw [hf.f_prime_additive.val_swap_inequality (hs.1 _) hQ.zero, hf.f_prime_additive.pair_f_value_decomposition hQ.zero (hs.1 _)]
      have := (is_upper_bound_valuation.J_at_zero_le_dist hQ h hf (hs.1 (k j)) (s.β (k j) - -φ)).2
      linarith
    have hsum : ∑ c : κ ⊕ ρ, (f (zeta_measure_structure.iterate_R_ge_two (D.x c) (D.β c) (Sum.elim s.x (fun _ => path_x.integrable_zero_2) c)
        (Sum.elim s.β (fun _ => -φ) c)) - D.β c) ≤ ∑ j, gaussian_truncated_expectation (s.x (k j)).norm (s.β (k j) -
            -φ) := by
      simpa [Fintype.sum_sum_type, hD, hf.f_prime_additive.f_of_pairing_eq_beta_pair_function_properties_3 (hs.1 _)] using Finset.sum_le_sum fun j _ => h1 j
    exact hr.trans (by linarith)
  have bound_monotone_exponent : Tendsto (fun φ => f s + ∑ j, gaussian_truncated_expectation (s.x (k j)).norm (s.β (k j) - -φ)) atTop
      (𝓝 (f s)) := by
    simpa using tendsto_const_nhds.add (tendsto_finsetSum Finset.univ fun j _ =>
      (chernoff_tends_to_zero _).comp (tendsto_atTop_add_const_left atTop (s.β (k j)) tendsto_id))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds bound_monotone_exponent
    (fun φ => hf.f_prime_additive.shift_zero_le_id hQ.zero hs φ) h_vanishes_2
end Model

end entropy_decomposition_determinant
