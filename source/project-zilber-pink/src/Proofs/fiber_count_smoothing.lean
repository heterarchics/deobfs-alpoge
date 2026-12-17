module
public import Proofs.encoding_preservation

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding.theory_with_continuous_lub
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord approx_norm inv_fun_decode binary_inverse_left encoding_bounded_by_power encoding_injective_combinatorics encode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.multiplicative_map_preserves_nilpotent

variable {J J' : Type} [Fintype J] {n b T : ℕ}

lemma evaluation_at_matching_input {O G P C : Type} [Fintype O] {Ψ : O → Option (G × (J ⊕ P))} (h : injective_on_some Ψ) (c : O → C → F) {o : O}
    {p : G × J} (e : complement_mul_mu Ψ o = some p) : compose_choice Ψ c p = c o := by
  funext t
  exact lookup_some_eq_value h.complement_mul_mu e
lemma preimage_exists_for_nonzero_evaluation {O G P C : Type} [Fintype O] {Ψ : O → Option (G × (J ⊕ P))} {c : O → C → F} {p : G × J} {t : C}
    (e : compose_choice Ψ c p t = 1) : ∃ o, complement_mul_mu Ψ o = some p := by
  exact lookup_one_implies_exists e

lemma monotone_consistency.residue_class_count_bound {R : Type} {e : J ≃ Fin n} {k : J → R} (h : monotone_consistency e k) (r : R) (m j : ℕ) :
    m * small_nats_distinct_mod_p_private (fun s => k s = r ∧ (e s : ℕ) % m = j) ≤ small_nats_distinct_mod_p_private (k · = r) + m := by
  set f : J → ℕ := fun s => (e s : ℕ) with hf
  have hi : Function.Injective f := fun a b hab => e.injective (Fin.ext hab)
  have key := Comp.residue_class_count_bound (q := m) (j := j) ((univ.filter (k · = r)).image f) ?_
  · rw [Finset.filter_image, card_image_of_injective _ hi, card_image_of_injective _ hi, filter_filter] at key
    unfold small_nats_distinct_mod_p_private
    simpa [mul_comm, f] using key
  · intro a ha c hc x hax hxc
    simp only [mem_image, mem_filter, mem_univ, true_and] at ha hc ⊢
    obtain ⟨property_B_monotone_in_R, ha, rfl⟩ := ha
    obtain ⟨sc, hc, rfl⟩ := hc
    have hx : x < n := lt_of_le_of_lt hxc (e sc).2
    refine ⟨e.symm ⟨x, hx⟩, ?_, by simp [f]⟩
    rw [h property_B_monotone_in_R (e.symm ⟨x, hx⟩) sc (by simpa [f, Fin.le_def] using hax) (by simpa [f, Fin.le_def] using hxc)
      (ha.trans hc.symm), ha]

def shift (e : J ≃ Fin n) (m : ℕ) (ι : ℕ → bool_vec T) : J ⊕ J' → bool_vec T := Sum.elim (fun s => ι (e s % m)) 0

lemma shifted_fiber_count_bound (e : J ≃ Fin n) {m : ℕ} (hm : 0 < m) (ι : ℕ → bool_vec T) (c : bool_vec T × J → Option (Fin b) → F)
    (k : bool_vec T → J → Option (Fin b) → F) (φ : bool_vec T → J → Option (J ⊕ J'))
    (hφ : ∀ g, row_op_closed_property (k g) (fun a => c (g, a)) (φ g)) (hk : ∀ g, monotone_consistency e (k g)) (γ : Fin b → F) (g : bool_vec T) :
    m * small_nats_distinct_mod_p_private (fun s => compose_choice (eq_on_X_from_aeq (shift e m ι) φ) c (g, s) = multiplicative_action_instance γ) ≤
      ∑ j ∈ range m, small_nats_distinct_mod_p_private (k (g - ι j) · = multiplicative_action_instance γ) + m * m := by
  have hΨ : injective_on_some (eq_on_X_from_aeq (shift e m ι) φ) := injective_on_some.eq_on_X_from_aeq fun g => (hφ g).inj
  have sub : (univ.filter fun s => compose_choice (eq_on_X_from_aeq (shift e m ι) φ) c (g, s) = multiplicative_action_instance γ) ⊆
      (range m).biUnion fun j => univ.filter fun s => k (g - ι j) s = multiplicative_action_instance γ ∧ (e s : ℕ) % m = j := by
    intro s hs
    simp only [mem_filter, mem_univ, true_and] at hs
    have h1 : compose_choice (eq_on_X_from_aeq (shift e m ι) φ) c (g, s) none = 1 := by rw [hs]; rfl
    obtain ⟨o, ho⟩ := preimage_exists_for_nonzero_evaluation h1
    have hc := evaluation_at_matching_input hΨ c ho
    rw [inl_injection_iff, weierstrass_p_global_equality] at ho
    obtain ⟨hm1, exponential_inverse_for_level_two⟩ := ho
    have h_eq_image : o.1 = g - ι ((e s : ℕ) % m) := eq_sub_of_add_eq exponential_inverse_for_level_two
    have v_le_bound_expr := ((hφ o.1).key o.2 s hm1).1
    simp only [mem_biUnion, mem_range, mem_filter, mem_univ, true_and]
    refine ⟨(e s : ℕ) % m, Nat.mod_lt _ hm, ?_, rfl⟩
    rw [← h_eq_image, ← v_le_bound_expr, ← hs, hc]
  calc m * small_nats_distinct_mod_p_private (fun s => compose_choice (eq_on_X_from_aeq (shift e m ι) φ) c (g, s) = multiplicative_action_instance γ)
      ≤ m * ∑ j ∈ range m, small_nats_distinct_mod_p_private (fun s => k (g - ι j) s = multiplicative_action_instance γ ∧ (e s : ℕ) % m = j) :=
        Nat.mul_le_mul_left _ (by unfold small_nats_distinct_mod_p_private; convert (card_le_card sub).trans card_biUnion_le)
    _ = ∑ j ∈ range m, m * small_nats_distinct_mod_p_private (fun s => k (g - ι j) s = multiplicative_action_instance γ ∧ (e s : ℕ) % m = j) := mul_sum _ _ _
    _ ≤ ∑ j ∈ range m, (small_nats_distinct_mod_p_private (k (g - ι j) · = multiplicative_action_instance γ) + m) := sum_le_sum fun j _ => (hk _).residue_class_count_bound _ _ _
    _ = _ := by rw [sum_add_distrib, sum_const, card_range, smul_eq_mul]

lemma two_stage_smoothing_bound {G : Type} [Fintype G] [AddCommGroup G] {m₁ m₂ p : ℕ} (h₁ : 0 < m₁) (h₂ : 0 < m₂) (ι₁ ι₂ : ℕ → G)
    (hι : ∀ i < m₁, ∀ j < m₂, ∀ i' < m₁, ∀ j' < m₂, ι₁ i + ι₂ j = ι₁ i' + ι₂ j' → i = i' ∧ j = j')
    (a₀ a₁ a₂ : G → ℕ) (e₀ : ∑ g, a₀ g ≤ p * (m₁ * m₂))
    (e₁ : ∀ g, m₁ * a₁ g ≤ ∑ i ∈ range m₁, a₀ (g - ι₁ i) + m₁ * m₁)
    (e₂ : ∀ g, m₂ * a₂ g ≤ ∑ j ∈ range m₂, a₁ (g - ι₂ j) + m₂ * m₂) (g : G) : a₂ g ≤ p + m₁ + m₂ := by
  have inj : ∑ j ∈ range m₂, ∑ i ∈ range m₁, a₀ (g - ι₂ j - ι₁ i) ≤ ∑ g, a₀ g := by
    rw [← sum_product', ← sum_image (f := a₀) (g := fun x : ℕ × ℕ => g - ι₂ x.1 - ι₁ x.2)]
    · exact sum_le_sum_of_subset (subset_univ _)
    · intro x hx y hy hxy
      simp only [coe_product, Set.mem_prod, mem_coe, mem_range] at hx hy
      have h' : ι₁ x.2 + ι₂ x.1 = ι₁ y.2 + ι₂ y.1 := by
        simp only at hxy; rw [sub_sub, sub_sub, sub_right_inj] at hxy; rw [add_comm, hxy, add_comm]
      obtain ⟨a, b⟩ := hι x.2 hx.2 x.1 hx.1 y.2 hy.2 y.1 hy.1 h'
      exact Prod.ext b a
  have s1 : m₁ * (m₂ * a₂ g) ≤ m₁ * ∑ j ∈ range m₂, a₁ (g - ι₂ j) + m₁ * (m₂ * m₂) := by
    rw [← mul_add]; exact Nat.mul_le_mul_left _ (e₂ g)
  have s2 : m₁ * ∑ j ∈ range m₂, a₁ (g - ι₂ j) ≤
      ∑ j ∈ range m₂, ∑ i ∈ range m₁, a₀ (g - ι₂ j - ι₁ i) + m₂ * (m₁ * m₁) := by
    rw [mul_sum]
    calc ∑ j ∈ range m₂, m₁ * a₁ (g - ι₂ j) ≤ ∑ j ∈ range m₂, (∑ i ∈ range m₁, a₀ (g - ι₂ j - ι₁ i) + m₁ * m₁) :=
          sum_le_sum fun j _ => e₁ _
      _ = _ := by rw [sum_add_distrib, sum_const, card_range, smul_eq_mul]
  have : m₁ * m₂ * a₂ g ≤ m₁ * m₂ * (p + m₁ + m₂) := by nlinarith
  exact le_of_mul_le_mul_left this (by positivity)

lemma existence_of_injective_pair_of_sequences {T₁ T₂ : ℕ} (h : T₁ + T₂ = T) : ∃ ι₁ ι₂ : ℕ → bool_vec T, ∀ i < 2 ^ T₁, ∀ j < 2 ^ T₂, ∀ i' < 2 ^ T₁,
    ∀ j' < 2 ^ T₂, ι₁ i + ι₂ j = ι₁ i' + ι₂ j' → i = i' ∧ j = j' := by
  subst h
  refine ⟨fun i => Fin.append (inv_fun_decode T₁ i) 0, fun j => Fin.append 0 (inv_fun_decode T₂ j), ?_⟩
  intro i hi j hj i' hi' j' hj' e
  have e1 : inv_fun_decode T₁ i = inv_fun_decode T₁ i' := funext fun x => by simpa using congrFun e (Fin.castAdd T₂ x)
  have e2 : inv_fun_decode T₂ j = inv_fun_decode T₂ j' := funext fun x => by simpa using congrFun e (Fin.natAdd T₁ x)
  exact ⟨by rw [← binary_inverse_left hi, e1, binary_inverse_left hi'], by rw [← binary_inverse_left hj, e2, binary_inverse_left hj']⟩

end
end entropy_decomposition_determinant.circuit_complexity_encoding.theory_with_continuous_lub
