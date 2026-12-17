module

public import Proofs.surjection_measure_transfer
public import Proofs.independence_measure_action
public import Proofs.valuation_ordering_property
public import Proofs.pigeonhole_mod_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.zmod_equidistribution_main.weight_pushforward_bijectivity

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve}

theorem bundle_section_ext {Γ : Type} [Fintype Γ] {ξ index_map_x : approximation_data_field_sieve_construction w Γ} (h : ∀ X, ξ.Y X = index_map_x.Y X) : ξ = index_map_x := by
  obtain ⟨Y, _, _, _⟩ := ξ
  obtain ⟨Y', _, _, _⟩ := index_map_x
  obtain rfl : Y = Y' := funext h
  rfl

theorem pushforward_decomposition_weight_pushforward_bijectivity {Γ Θ : Type} [Fintype Γ] [Fintype Θ] (ρ : ℝ≥0) (φ : Γ → Θ) (ξ : approximation_data_field_sieve_construction w Γ) :
    perturbed_element_construction ρ φ ξ = add ξ (perturbed_element_construction ρ φ (zero_2 : approximation_data_field_sieve_construction w Γ)) :=
  bundle_section_ext fun X => by
    show ξ.Y X ⊞₂ ρ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o => φ (X o)) =
      ξ.Y X ⊞₂ ((0 : w.A.M.F) ⊞₂ ρ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o => φ (X o)))
    rw [normed_smul_metric_space.midpoint_zero_left]

theorem le_act_equivariance {Γ Δ Θ tiling_type : Type} [Fintype Γ] [Fintype Δ] [Fintype Θ] [Fintype tiling_type] {act : Γ → Δ → Γ}
    {ξ : approximation_data_field_sieve_construction w Γ} {y : approximation_data_field_sieve_construction w Δ} {δ : ℝ} (h : Le act ξ y δ) (ρ : ℝ≥0) (φ : Γ → Θ) (ψ : Δ → tiling_type)
    (b : tiling_type → Θ → Θ) (hb : ∀ e, Function.Injective (b e)) (hφ : ∀ a d, φ (act a d) = b (ψ d) (φ a)) :
    Le act (perturbed_element_construction ρ φ ξ) (perturbed_element_construction ρ ψ y) δ := by
  rw [pushforward_decomposition_weight_pushforward_bijectivity ρ φ ξ, pushforward_decomposition_weight_pushforward_bijectivity ρ ψ y]
  have h' := le_additivity h (le_entropy_transfer h.1 ρ φ ψ b hb hφ)
  rwa [add_zero] at h'

theorem bijective_2 {σ : Type} {Q q : σ → ℕ} (d : ∀ α, ZMod (q α)) :
    Function.Bijective fun a : (∀ α, ZMod (Q α)) => zmod_shift_add a d := by
  have e : (fun a : (∀ α, ZMod (Q α)) => zmod_shift_add a d) = fun a => a + fun α => ((d α).val : ZMod (Q α)) := rfl
  rw [e]
  exact (Equiv.addRight fun α => ((d α).val : ZMod (Q α))).bijective

theorem bijective_twist_first_component {α β : Type} [AddGroup β] {s : α → α} (hs : Function.Bijective s) (k : α → β) :
    Function.Bijective fun p : α × β => (s p.1, p.2 + k p.1) := by
  constructor
  · rintro ⟨a, b⟩ ⟨a', b'⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    obtain rfl := hs.1 h1
    exact Prod.ext rfl (add_right_cancel h2)
  · rintro ⟨a, b⟩
    obtain ⟨a₀, rfl⟩ := hs.2 a
    exact ⟨(a₀, b - k a₀), by simp⟩

theorem bijective_twist_second_component {α β : Type} [AddGroup β] {s : α → α} (hs : Function.Bijective s) (k : α → β) :
    Function.Bijective fun p : β × α => (p.1 + k p.2, s p.2) := by
  constructor
  · rintro ⟨b, a⟩ ⟨b', a'⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    obtain rfl := hs.1 h2
    exact Prod.ext (add_right_cancel h1) rfl
  · rintro ⟨b, a⟩
    obtain ⟨a₀, rfl⟩ := hs.2 a
    exact ⟨(b - k a₀, a₀), by simp⟩

theorem zmod_val_addition_no_wrap {n : ℕ} [NeZero n] (x : ZMod n) (d : ℕ) (h : x.val + d < n) :
    (x + (d : ZMod n)).val = x.val + d := by
  have hd : d < n := by omega
  have boolean_component_weight : ((d : ZMod n)).val = d := ZMod.val_cast_of_lt hd
  rw [ZMod.val_add_of_lt (by rw [boolean_component_weight]; exact h), boolean_component_weight]

theorem injective_equiv_comp {Γ' Γ Δ : Type} [Fintype Γ'] [Fintype Γ] [Fintype Δ] (e : Γ' ≃ Γ)
    {f : Γ → Δ} (hf : uniform_fiber_cardinality f) : uniform_fiber_cardinality fun a => f (e a) := by
  intro c
  rw [Fintype.card_congr e, ← hf c]
  congr 1
  exact Nat.card_congr (e.subtypeEquiv fun _ => Iff.rfl)

theorem le_transfer_across_maps {σ Γ' Δ' : Type} [Fintype σ] [DecidableEq σ] [Fintype Γ'] [Fintype Δ'] [DecidableEq Γ'] {q q₁ : σ → ℕ}
    [∀ α, NeZero (q α)] [∀ α, NeZero (q₁ α)] {y : approximation_data_field_sieve_construction w (∀ α, ZMod (q α))} {η : approximation_data_field_sieve_construction w (∀ α, ZMod (q₁ α))}
    {δ S Λ e τ : ℝ} (h : Le zmod_shift_add y η δ) (infimum_related_value : valuation_ordering_property y S Λ e) {f : Γ' → ∀ α, ZMod (q α)} (hf : uniform_fiber_cardinality f)
    {g : Δ' → ∀ α, ZMod (q₁ α)} (hg : uniform_fiber_cardinality g) {act' act_prime : Γ' → Δ' → Γ'}
    (h' : ∀ d, Function.Bijective fun a => act' a d) (h'' : ∀ d, Function.Bijective fun a => act_prime a d)
    (hcomm : ∀ a d, f (act' a d) = zmod_shift_add (f a) (g d)) (h_tau0_nonneg : 0 ≤ τ) (hτ₁ : τ ≤ 1)
    (hτ : ((Finset.univ.filter fun p : Γ' × Δ' => act_prime p.1 p.2 ≠ act' p.1 p.2).card : ℝ) ≤
      τ * (Fintype.card Γ' * Fintype.card Δ')) :
    Le act_prime (matrix_word_data.preimage_2 f hf y) (matrix_word_data.preimage_2 g hg η) (δ + e + Λ * sqrt_three_tau_power_plus_tau_h τ S) := by
  have h1 := le_map_index h hg
  have h2 := surjection_transfer.le_transfer_along_surjection h1 hf h' hcomm
  exact le_approximate_action h2 h'' h_tau0_nonneg hτ₁ (by convert hτ) (pullback_predicate_height_bounds hf infimum_related_value)

section valuation_subring_residue_field

variable {σ : Type} [Fintype σ] [DecidableEq σ] {q q' q₁ q₁' : σ → ℕ} [∀ α, NeZero (q α)]
  [∀ α, NeZero (q' α)] [∀ α, NeZero (q₁ α)] [∀ α, NeZero (q₁' α)]

def def_cocorrection_term (d : (∀ α, ZMod (q₁' α)) × (∀ α, ZMod (q₁ α))) (x : ∀ α, ZMod (q' α)) :
    ∀ α, ZMod (q α) :=
  fun α => ((zmod_shift_add d.2 d.1 α).val : ZMod (q α)) + ((x α).val : ZMod (q α)) - ((zmod_shift_add x d.1 α).val : ZMod (q α))

def def_twisted_pair_action (a : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) (d : (∀ α, ZMod (q₁' α)) × (∀ α, ZMod (q₁ α))) :
    (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) :=
  (zmod_shift_add a.1 d.1, a.2 + def_cocorrection_term d a.1)

def def_cocorrection_term_alt (d : (∀ α, ZMod (q₁ α)) × (∀ α, ZMod (q₁' α))) (x : ∀ α, ZMod (q' α)) :
    ∀ α, ZMod (q α) :=
  fun α => ((zmod_shift_add d.1 d.2 α).val : ZMod (q α)) + ((x α).val : ZMod (q α)) - ((zmod_shift_add x d.2 α).val : ZMod (q α))

def pairwise_add_op (a : (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) (d : (∀ α, ZMod (q₁ α)) × (∀ α, ZMod (q₁' α))) :
    (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α)) :=
  (a.1 + def_cocorrection_term_alt d a.2, zmod_shift_add a.2 d.2)

theorem comm_symmetry_swapped :
    uniform_fiber_cardinality fun v : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) => zmod_shift_add v.2 v.1 :=
  injective_equiv_comp (Equiv.prodShear (Equiv.refl _) fun x : (∀ α, ZMod (q' α)) => Equiv.addRight fun α => ((x α).val : ZMod (q α)))
    prod_snd_is_valid

theorem comm_symmetry_direct :
    uniform_fiber_cardinality fun v : (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α)) => zmod_shift_add v.1 v.2 :=
  injective_equiv_comp ((Equiv.prodComm _ _).trans
    (Equiv.prodShear (Equiv.refl _) fun x : (∀ α, ZMod (q' α)) => Equiv.addRight fun α => ((x α).val : ZMod (q α)))) prod_snd_is_valid

set_option maxHeartbeats 800000 in
theorem le_product_bound_swapped {y : approximation_data_field_sieve_construction w (∀ α, ZMod (q α))} {η : approximation_data_field_sieve_construction w (∀ α, ZMod (q₁ α))} {δ S Λ e τ : ℝ}
    (h : Le zmod_shift_add y η δ) (infimum_related_value : valuation_ordering_property y S Λ e) (h_tau0_nonneg : 0 ≤ τ) (hτ₁ : τ ≤ 1)
    (hτ : ((Finset.univ.filter fun p : ((∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) ×
        ((∀ α, ZMod (q₁' α)) × (∀ α, ZMod (q₁ α))) =>
      ∃ α, q' α ≤ (p.1.1 α).val + (p.2.1 α).val ∨ q₁ α ≤ (p.2.2 α).val + (p.2.1 α).val).card : ℝ) ≤
      τ * (Fintype.card ((∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) *
        Fintype.card ((∀ α, ZMod (q₁' α)) × (∀ α, ZMod (q₁ α))))) :
    Le (fun (a : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) (d : (∀ α, ZMod (q₁' α)) × (∀ α, ZMod (q₁ α))) =>
        (zmod_shift_add a.1 d.1, zmod_shift_add a.2 d.2))
      (product_structure_qprime_q 1 q' y) (product_structure_qprime_q 1 q₁' η) (δ + e + Λ * sqrt_three_tau_power_plus_tau_h τ S) := by
  have hb' : ∀ d : (∀ α, ZMod (q₁' α)) × (∀ α, ZMod (q₁ α)), Function.Bijective fun a : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) => def_twisted_pair_action a d :=
    fun d => bijective_twist_first_component (bijective_2 d.1) (def_cocorrection_term d)
  have h_b_elem : ∀ d : (∀ α, ZMod (q₁' α)) × (∀ α, ZMod (q₁ α)), Function.Bijective fun a : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) => (zmod_shift_add a.1 d.1, zmod_shift_add a.2 d.2) :=
    fun d => (bijective_2 d.1).prodMap (bijective_2 d.2)
  have hcomm : ∀ (a : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) (d : (∀ α, ZMod (q₁' α)) × (∀ α, ZMod (q₁ α))), zmod_shift_add (def_twisted_pair_action a d).2 (def_twisted_pair_action a d).1 = zmod_shift_add (zmod_shift_add a.2 a.1) (zmod_shift_add d.2 d.1) := by
    intro a d
    funext α
    simp only [def_twisted_pair_action, def_cocorrection_term, zmod_shift_add, Pi.add_apply]
    ring
  have hsub : ((Finset.univ.filter fun p : ((∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) × ((∀ α, ZMod (q₁' α)) × (∀ α, ZMod (q₁ α))) =>
      (zmod_shift_add p.1.1 p.2.1, zmod_shift_add p.1.2 p.2.2) ≠ def_twisted_pair_action p.1 p.2).card : ℝ) ≤
      τ * (Fintype.card ((∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) * Fintype.card ((∀ α, ZMod (q₁' α)) × (∀ α, ZMod (q₁ α)))) := by
    refine le_trans ?_ hτ
    exact_mod_cast Finset.card_le_card (by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      by_contra hno
      push_neg at hno
      apply hp
      refine Prod.ext rfl (funext fun α => ?_)
      simp only [def_twisted_pair_action, def_cocorrection_term, zmod_shift_add, Pi.add_apply]
      rw [zmod_val_addition_no_wrap _ _ (hno α).2, zmod_val_addition_no_wrap _ _ (hno α).1]
      push_cast
      ring)
  have hc := le_transfer_across_maps h infimum_related_value (comm_symmetry_swapped (q := q) (q' := q')) (comm_symmetry_swapped (q := q₁) (q' := q₁')) hb' h_b_elem hcomm
    h_tau0_nonneg hτ₁ hsub
  rw [show product_structure_qprime_q 1 q' y = perturbed_element_construction 1 Prod.snd (matrix_word_data.preimage_2 _ (comm_symmetry_swapped (q := q) (q' := q')) y) from
      bundle_section_ext fun _ => rfl,
    show product_structure_qprime_q 1 q₁' η = perturbed_element_construction 1 Prod.snd (matrix_word_data.preimage_2 _ (comm_symmetry_swapped (q := q₁) (q' := q₁')) η) from
      bundle_section_ext fun _ => rfl]
  exact le_act_equivariance hc 1 Prod.snd Prod.snd (fun e a => zmod_shift_add a e) (fun e => (bijective_2 e).1) fun _ _ => rfl

theorem le_single_bound_swapped {y : approximation_data_field_sieve_construction w (∀ α, ZMod (q α))} {η : approximation_data_field_sieve_construction w (∀ α, ZMod (q₁ α))} {δ S Λ e τ : ℝ}
    (h : Le zmod_shift_add y η δ) (infimum_related_value : valuation_ordering_property y S Λ e) (h_tau0_nonneg : 0 ≤ τ) (hτ₁ : τ ≤ 1)
    (hτ : ((Finset.univ.filter fun p : ((∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) ×
        ((∀ α, ZMod (q₁' α)) × (∀ α, ZMod (q₁ α))) =>
      ∃ α, q' α ≤ (p.1.1 α).val + (p.2.1 α).val ∨ q₁ α ≤ (p.2.2 α).val + (p.2.1 α).val).card : ℝ) ≤
      τ * (Fintype.card ((∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) *
        Fintype.card ((∀ α, ZMod (q₁' α)) × (∀ α, ZMod (q₁ α))))) :
    Le zmod_shift_add (injective_reindex 1 q' y) (injective_reindex 1 q₁' η) (δ + e + Λ * sqrt_three_tau_power_plus_tau_h τ S) :=
  le_product_projection (fun d => bijective_2 d) (fun _ _ => rfl) (le_product_bound_swapped h infimum_related_value h_tau0_nonneg hτ₁ hτ)

set_option maxHeartbeats 800000 in
theorem le_product_bound_theta (θ : ℝ≥0) {y : approximation_data_field_sieve_construction w (∀ α, ZMod (q α))} {η : approximation_data_field_sieve_construction w (∀ α, ZMod (q₁ α))}
    {δ S Λ e τ : ℝ} (h : Le zmod_shift_add y η δ) (infimum_related_value : valuation_ordering_property y S Λ e) (h_tau0_nonneg : 0 ≤ τ) (hτ₁ : τ ≤ 1)
    (hτ : ((Finset.univ.filter fun p : ((∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) ×
        ((∀ α, ZMod (q₁ α)) × (∀ α, ZMod (q₁' α))) =>
      ∃ α, q' α ≤ (p.1.2 α).val + (p.2.2 α).val ∨ q₁ α ≤ (p.2.1 α).val + (p.2.2 α).val).card : ℝ) ≤
      τ * (Fintype.card ((∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) *
        Fintype.card ((∀ α, ZMod (q₁ α)) × (∀ α, ZMod (q₁' α))))) :
    Le (fun (a : (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) (d : (∀ α, ZMod (q₁ α)) × (∀ α, ZMod (q₁' α))) =>
        (zmod_shift_add a.1 d.1, zmod_shift_add a.2 d.2))
      (single_step 2 Prod.fst Prod.snd (product_structure_q_qprime θ q' y)) (single_step 2 Prod.fst Prod.snd (product_structure_q_qprime θ q₁' η))
      (δ + e + Λ * sqrt_three_tau_power_plus_tau_h τ S) := by
  have hb' : ∀ d : (∀ α, ZMod (q₁ α)) × (∀ α, ZMod (q₁' α)), Function.Bijective fun a : (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α)) => pairwise_add_op a d :=
    fun d => bijective_twist_second_component (bijective_2 d.2) (def_cocorrection_term_alt d)
  have h_b_elem : ∀ d : (∀ α, ZMod (q₁ α)) × (∀ α, ZMod (q₁' α)), Function.Bijective fun a : (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α)) => (zmod_shift_add a.1 d.1, zmod_shift_add a.2 d.2) :=
    fun d => (bijective_2 d.1).prodMap (bijective_2 d.2)
  have hcomm : ∀ (a : (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) (d : (∀ α, ZMod (q₁ α)) × (∀ α, ZMod (q₁' α))), zmod_shift_add (pairwise_add_op a d).1 (pairwise_add_op a d).2 = zmod_shift_add (zmod_shift_add a.1 a.2) (zmod_shift_add d.1 d.2) := by
    intro a d
    funext α
    simp only [pairwise_add_op, def_cocorrection_term_alt, zmod_shift_add, Pi.add_apply]
    ring
  have hsub : ((Finset.univ.filter fun p : ((∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) × ((∀ α, ZMod (q₁ α)) × (∀ α, ZMod (q₁' α))) =>
      (zmod_shift_add p.1.1 p.2.1, zmod_shift_add p.1.2 p.2.2) ≠ pairwise_add_op p.1 p.2).card : ℝ) ≤
      τ * (Fintype.card ((∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) * Fintype.card ((∀ α, ZMod (q₁ α)) × (∀ α, ZMod (q₁' α)))) := by
    refine le_trans ?_ hτ
    exact_mod_cast Finset.card_le_card (by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      by_contra hno
      push_neg at hno
      apply hp
      refine Prod.ext (funext fun α => ?_) rfl
      simp only [pairwise_add_op, def_cocorrection_term_alt, zmod_shift_add, Pi.add_apply]
      rw [zmod_val_addition_no_wrap _ _ (hno α).2, zmod_val_addition_no_wrap _ _ (hno α).1]
      push_cast
      ring)
  have hc := le_transfer_across_maps h infimum_related_value (comm_symmetry_direct (q := q) (q' := q')) (comm_symmetry_direct (q := q₁) (q' := q₁')) hb' h_b_elem hcomm
    h_tau0_nonneg hτ₁ hsub
  rw [show product_structure_q_qprime θ q' y = perturbed_element_construction θ Prod.snd (matrix_word_data.preimage_2 _ (comm_symmetry_direct (q := q) (q' := q')) y) from
      bundle_section_ext fun _ => rfl,
    show product_structure_q_qprime θ q₁' η = perturbed_element_construction θ Prod.snd (matrix_word_data.preimage_2 _ (comm_symmetry_direct (q := q₁) (q' := q₁')) η) from
      bundle_section_ext fun _ => rfl]
  have hb : ∀ {Q Q₁ : σ → ℕ} (e : ∀ α, ZMod (Q₁ α)), Function.Injective fun a : (∀ α, ZMod (Q α)) => zmod_shift_add a e :=
    fun e => (bijective_2 e).1
  have h1 := le_act_equivariance hc θ Prod.snd Prod.snd (fun e a => zmod_shift_add a e) hb fun _ _ => rfl
  have h2 := le_act_equivariance h1 2 Prod.fst Prod.fst (fun e a => zmod_shift_add a e) hb fun _ _ => rfl
  have h3 := le_act_equivariance h2 2 Prod.snd Prod.snd (fun e a => zmod_shift_add a e) hb fun _ _ => rfl
  exact le_truncation h3 2

theorem le_single_bound_theta (θ : ℝ≥0) {y : approximation_data_field_sieve_construction w (∀ α, ZMod (q α))} {η : approximation_data_field_sieve_construction w (∀ α, ZMod (q₁ α))}
    {δ S Λ e τ : ℝ} (h : Le zmod_shift_add y η δ) (infimum_related_value : valuation_ordering_property y S Λ e) (h_tau0_nonneg : 0 ≤ τ) (hτ₁ : τ ≤ 1)
    (hτ : ((Finset.univ.filter fun p : ((∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) ×
        ((∀ α, ZMod (q₁ α)) × (∀ α, ZMod (q₁' α))) =>
      ∃ α, q' α ≤ (p.1.2 α).val + (p.2.2 α).val ∨ q₁ α ≤ (p.2.1 α).val + (p.2.2 α).val).card : ℝ) ≤
      τ * (Fintype.card ((∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) *
        Fintype.card ((∀ α, ZMod (q₁ α)) × (∀ α, ZMod (q₁' α))))) :
    Le zmod_shift_add (push_product_fst_snd θ q' y) (push_product_fst_snd θ q₁' η) (δ + e + Λ * sqrt_three_tau_power_plus_tau_h τ S) :=
  le_product_projection (fun d => bijective_2 d) (fun _ _ => rfl) (le_product_bound_theta θ h infimum_related_value h_tau0_nonneg hτ₁ hτ)

theorem le_product_bound_theta2 (θ : ℝ≥0) {y : approximation_data_field_sieve_construction w (∀ α, ZMod (q α))} {η : approximation_data_field_sieve_construction w (∀ α, ZMod (q₁ α))}
    {δ S Λ e τ : ℝ} (h : Le zmod_shift_add y η δ) (infimum_related_value : valuation_ordering_property y S Λ e) (h_tau0_nonneg : 0 ≤ τ) (hτ₁ : τ ≤ 1)
    (hτ : ((Finset.univ.filter fun p : ((∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) ×
        ((∀ α, ZMod (q₁ α)) × (∀ α, ZMod (q₁' α))) =>
      ∃ α, q' α ≤ (p.1.2 α).val + (p.2.2 α).val ∨ q₁ α ≤ (p.2.1 α).val + (p.2.2 α).val).card : ℝ) ≤
      τ * (Fintype.card ((∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) *
        Fintype.card ((∀ α, ZMod (q₁ α)) × (∀ α, ZMod (q₁' α))))) :
    Le (fun (a : (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) (d : (∀ α, ZMod (q₁ α)) × (∀ α, ZMod (q₁' α))) =>
        (zmod_shift_add a.1 d.1, zmod_shift_add a.2 d.2))
      (zmod_equidistribution_main.lift_to_product_zmod θ q' y) (zmod_equidistribution_main.lift_to_product_zmod θ q₁' η) (δ + e + Λ * sqrt_three_tau_power_plus_tau_h τ S) :=
  le_truncation (le_act_equivariance (le_product_bound_theta θ h infimum_related_value h_tau0_nonneg hτ₁ hτ) θ Prod.fst Prod.fst (fun e a => zmod_shift_add a e)
    (fun e => (bijective_2 e).1) fun _ _ => rfl) θ

end valuation_subring_residue_field

end spectral_character_approximation.zmod_equidistribution_main.weight_pushforward_bijectivity
