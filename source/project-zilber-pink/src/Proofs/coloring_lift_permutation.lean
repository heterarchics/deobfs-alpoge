module

public import Proofs.efficient_domain_existence

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding.bounded_approximation_arrays
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

namespace sign_decomposition_obstruction
variable {H D : Type} [Fintype H] [Fintype D] [AddCommGroup H]

def option_bool_swap (p : Option (Bool × H)) (b : Bool) : Bool × H ⊕ Bool :=
  p.elim (.inr b) fun s => cond b (.inr s.1) (.inl s)

lemma coloring_lift_lemma {𝓦 : gate_structure} {Λ : Type} {z : ℕ} (cl : Bool → Fin z → Λ) (s : H → ℕ) :
    lie_algebra_data (11 * ∑ f, s f) option_bool_swap (fun p => p.elim (∑ f, s f) fun t => s t.2)
      fun x : Bool × H ⊕ Bool → Λ → 𝓦.W =>
      lift_equiv (∀ t : Σ f, {j : Fin z // j < s f},
        x (.inl (false, t.1)) (cl false t.2) = x (.inl (true, t.1)) (cl true t.2)) := by
  have left_kernel_of_one_minus_eps : card (Σ f, {j : Fin z // j < s f}) ≤ ∑ f, s f := by
    rw [Fintype.card_sigma]; exact sum_le_sum fun f _ => fin_lt_card_le
  refine ((((unit_congruence_pair.twist_action (en := option_bool_swap (H := H))
    (a := fun t : Σ f, {j : Fin z // j < s f} => .inl (false, t.1))
    (fun t => some (some (false, t.1))) fun _ => ⟨false, true, rfl, rfl⟩).trans
    (unit_congruence_pair.twist_action (fun _ => some none) fun _ => ⟨false, true, rfl, rfl⟩)).trans
    (unit_congruence_pair.twist_action (fun t => some (some (true, t.1))) fun _ => ⟨true, false, rfl, rfl⟩)) Λ
    (cl false ·.2) (cl true ·.2)).mono ?_ ?_
  · omega
  have hf : ∀ f, count_in_set (fun t : Σ f, {j : Fin z // j < s f} => t.1 = f) ≤ s f := fun f =>
    (card_eq_subtype_card _).trans_le ((Fintype.card_congr (Equiv.sigmaSubtype f)).trans_le fin_lt_card_le)
  rintro (_ | ⟨_ | _, f⟩)
  · simpa using left_kernel_of_one_minus_eps
  all_goals simpa using hf f

variable {X X' : Type} [Fintype X] [Fintype X']

def conditional_permutation (π' : D → Equiv.Perm X') (s : D × Bool) : Equiv.Perm X' := cond s.2 (π' s.1) 1
def shift_indicator_def (π' : D → Equiv.Perm X') (v : D → X' → H) (o : X') (s : D × Bool) : H :=
  cond s.2 (v s.1 ((π' s.1)⁻¹ o)) 0
def reindex_map_def (π' : D → Equiv.Perm X') (ε : X' × H ≃ X) (v : D → X' → H) (o : X')
    (p : (D × Bool) × H) : X :=
  ε ((conditional_permutation π' p.1)⁻¹ o, p.2 - shift_indicator_def π' v o p.1)

lemma double_sum_reindexing_identity_bounded_encoding_sum_decomposition (π' : D → Equiv.Perm X') (ε : X' × H ≃ X) (v : D → X' → H) (φ : D → X → ℕ) :
    ∑ o, ∑ p : (D × Bool) × H, φ p.1.1 (reindex_map_def π' ε v o p) = 2 * ∑ k, ∑ x, φ k x := by
  have e : ∀ k b, ∑ o, ∑ h, φ k (reindex_map_def π' ε v o ((k, b), h)) = ∑ x, φ k x := fun k b => by
    rw [← ε.sum_comp, Fintype.sum_prod_type]
    exact Fintype.sum_equiv (conditional_permutation π' (k, b))⁻¹ _ _ fun o =>
      Fintype.sum_equiv (Equiv.subRight (shift_indicator_def π' v o (k, b))) _ _ fun _ => rfl
  rw [sum_comm]
  simp only [Fintype.sum_prod_type]
  rw [mul_sum]
  refine sum_congr rfl fun k _ => ?_
  simp only [Fintype.sum_bool, two_mul]
  rw [sum_comm, e, sum_comm, e]

lemma coloring_lift_with_port (port : D × Bool ↪ H) {𝒜 : augmented_filter_structure} {R Λ : Type} [Fintype R] [Fintype Λ]
    {π : D → Equiv.Perm X}
    {π' : D → Equiv.Perm X'} {ε : X' × H ≃ X} {v : D → X' → H} (hL : Lift π π' ε v) {c c₁ N B : ℕ}
    {hypothesis_structure_nonzero_weights : (R → F) → Prop} {V : (R → F) → (𝒜.auxiliary_structure_hypotheses_transcendence_flatness_framework → 𝒜.W) → p_adic_condition} {cl : D → Bool → Fin 𝒜.z → Λ}
    {n : D → X → (R → F) → ℕ} (ho : ∀ k o, with_gamma_bound 𝒜.Γ c₁ fun ω f => n k (ε (o, f)) ω)
    (hz : ∀ k o ω, 11 * ∑ f, n k (ε (o, f)) ω ≤ 𝒜.z) (hB : ∀ ω, hypothesis_structure_nonzero_weights ω → ∑ k, ∑ x, n k x ω ≤ B)
    (h : good_tuple_structure_polynomial_representation_and_determinant_solvers 𝒜 c N hypothesis_structure_nonzero_weights V fun ω a => lift_equiv (∀ k x (j : Fin 𝒜.z), j < n k x ω →
      a (perm_cond_apply π k false x) (cl k false j) = a (perm_cond_apply π k true x) (cl k true j))) :
    ∃ (Λ' : Type) (_ : Fintype Λ') (ce : D → Bool → Fin 𝒜.z → Λ')
      (ci : X' → (D × Bool) × H → Bool → Fin 𝒜.z → Λ'),
      good_tuple_structure_polynomial_representation_and_determinant_solvers 𝒜 (c + c₁ + (card D * (2 * card H + 2) + 2 * card H + 6))
        (N + (2 * card H + 2) * (11 * B)) hypothesis_structure_nonzero_weights V
        fun ω (a : X → Λ' → 𝒜.W) => lift_equiv ((∀ k o (j : Fin 𝒜.z), j < ∑ f, n k (ε (o, f)) ω →
          a (ε (o, port (k, false))) (ce k false j) =
            a (ε (π' k o, port (k, true))) (ce k true j)) ∧
          ∀ o p (j : Fin 𝒜.z), j < n p.1.1 (reindex_map_def π' ε v o p) ω →
            a (ε (o, select_from_pair port p false)) (ci o p false j) =
              a (ε (o, select_from_pair port p true)) (ci o p true j)) := by
  have hs : ∀ k o ω, ∑ f, n k (ε (o, f)) ω ≤ 𝒜.z := fun k o ω => by have := hz k o ω; omega
  have s := good_tuple_structure_polynomial_representation_and_determinant_solvers.rw (Q := D) (filtration_index_type := Bool × H ⊕ Bool) (P := Option (Bool × H)) (en := option_bool_swap)
    (germ_data_structure := fun _ _ => 1) (N' := 11 * B)
    (fun k v o => Sum.elim (fun s => perm_cond_apply π k s.1 (ε (o, s.2))) (fun b =>
      ε (perm_cond_apply π' k b o, port (k, b))) v)
    (fun k v o o' e => by
      rcases v with ⟨b, f⟩ | b
      exacts [congrArg Prod.fst (ε.injective (action_map_injective π k b e)),
        action_map_injective π' k b (congrArg Prod.fst (ε.injective e))])
    ho (fun k s x => lift_equiv (∀ t : Σ f, {j : Fin 𝒜.z // j < s f},
      x (.inl (false, t.1)) (cl k false t.2) = x (.inl (true, t.1)) (cl k true t.2)))
    (fun k s p => p.elim (∑ f, s f) fun t => s t.2) (fun k s => 11 * ∑ f, s f)
    (fun k o ω => ⟨fun p => by
      rcases p with _ | t
      exacts [hs k o ω,
        (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ t.2)).trans (hs k o ω)]
    , hz k o ω, coloring_lift_lemma (cl k) _⟩)
    (fun ω hω => by
      have e : ∀ k, ∑ o, ∑ f, n k (ε (o, f)) ω = ∑ x, n k x ω := fun k => by
        rw [← ε.sum_comp, Fintype.sum_prod_type]
      simp only [← mul_sum, e]; have := hB ω hω; omega)
    (h.congr fun ω a => by
      simp only [one_mul, indicator_prod_eq_forall]
      refine prop_to_field_indicator_iff ⟨fun H k x j hj => ?_, fun H k o t => H k _ t.2 t.2.2⟩
      obtain ⟨⟨o, f⟩, rfl⟩ := ε.surjective x
      exact H k o ⟨f, j, hj⟩)
  refine ⟨_, inferInstance, fun k b j => .inr ((k, .inr b), .inl (none, j)),
    fun o p b j => .inr ((p.1.1, cond b (.inr p.1.2) (.inl (p.1.2, p.2 - shift_indicator_def π' v o p.1))),
      .inl (some (p.1.2, p.2 - shift_indicator_def π' v o p.1), j)),
    (s.mono (by simp [Fintype.card_sum]; omega) (by simp [Fintype.card_sum])).congr fun ω a => ?_⟩
  simp only [one_mul]
  refine prop_to_field_indicator_iff ⟨fun ⟨H1, H2⟩ k o p j hj => ?_, fun H => ⟨fun k o j hj => H k o none j hj,
    fun o p j hj => ?_⟩⟩
  · rcases p with _ | ⟨b, f⟩
    · exact H1 k o j hj
    have := H2 (perm_cond_apply π' k b o) ((k, b), f + cond b (v k o) 0) j
      (by cases b <;> simpa [reindex_map_def, conditional_permutation, shift_indicator_def, perm_cond_apply] using hj)
    cases b <;> simpa [reindex_map_def, conditional_permutation, shift_indicator_def, select_from_pair, option_bool_swap, perm_cond_apply, hL.1] using this
  · obtain ⟨⟨k, b⟩, h⟩ := p
    have := H k ((conditional_permutation π' (k, b))⁻¹ o) (some (b, h - shift_indicator_def π' v o (k, b))) j hj
    cases b <;> simpa [conditional_permutation, shift_indicator_def, perm_cond_apply, select_from_pair, option_bool_swap, hL.1] using this

end sign_decomposition_obstruction

end
end entropy_decomposition_determinant.circuit_complexity_encoding.bounded_approximation_arrays
