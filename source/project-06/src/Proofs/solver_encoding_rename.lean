module

public import Proofs.bounded_encoding_fiber

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding.theory_with_continuous_lub
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord fin_function_fin_equiv_combinatorics inv_fun_decode encode_decode_roundtrip_combinatorics encode_lt_two_pow encode_injective_combinatorics encode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.valuation_trivial

variable {J P P' C Kv kv_type I : Type} [Fintype J] {s b T : ℕ}

section
variable {O G : Type} {Ψ : O → Option (G × P)} (ρ : P ↪ P')

def rename (Ψ : O → Option (G × P)) (o : O) : Option (G × P') := (Ψ o).map (Prod.map id ρ)

lemma rename_some_iff {o : O} {g : G} {p' : P'} : rename ρ Ψ o = some (g, p') ↔ ∃ p, Ψ o = some (g, p) ∧ ρ p = p' := by
  unfold rename
  rcases Ψ o with _ | ⟨g', p⟩
  · simp
  · simp only [Option.map_some, Prod.map, id, Option.some.injEq, Prod.mk.injEq]; grind

lemma injective_on_some.rename (h : injective_on_some Ψ) : injective_on_some (rename ρ Ψ) := by
  rintro a b ⟨g, p⟩ e e'
  obtain ⟨p, e1, rfl⟩ := (rename_some_iff ρ).1 e
  obtain ⟨p', e2, eval_rename_sum_inr_eq_aeval_map⟩ := (rename_some_iff ρ).1 e'
  exact h _ _ _ e1 (ρ.injective eval_rename_sum_inr_eq_aeval_map ▸ e2)

variable [Fintype O] (v : O → F) (g : G)
lemma rename_counting_identity (p : P) : map_scalar_mult (rename ρ Ψ) v (g, ρ p) = map_scalar_mult Ψ v (g, p) := count_congruence fun _ => by simp [rename_some_iff]
lemma rename_unmatched_gives_zero {p' : P'} (h : ¬ ∃ p, ρ p = p') : map_scalar_mult (rename ρ Ψ) v (g, p') = 0 :=
  count_zero_when_no_match fun _ e => h (((rename_some_iff ρ).1 e).imp fun _ => And.right)
end

lemma parametric_solver_property.rename [Fintype P'] [Fintype C] [Fintype Kv] {good_function_structure_probabilistic_independence_bounds : (bool_vec T × J → C → F) → Prop}
    {Ψ : (bool_vec T × J → C → F) → bool_vec T × J → Option (bool_vec T × P)} (h : parametric_solver_property Kv s good_function_structure_probabilistic_independence_bounds Ψ) (ρ : P ↪ P') :
    parametric_solver_property Kv (s + card P' * (card C + card Kv)) good_function_structure_probabilistic_independence_bounds fun c => rename ρ (Ψ c) := by
  have h1 := compose_lift_function (f := fun (y : (J ⊕ P') × (C ⊕ Kv) → F) (i : (J ⊕ P) × (C ⊕ Kv)) => y (i.1.map id ρ, i.2))
    h fun _ => depends_on_single_coord.block_to_move _
  have h2 := frobenius_power_apply.loc (T := T) (measurable_forall fun i : P' × (C ⊕ Kv) => measurable_ternary_op (ι := (J ⊕ P') × (C ⊕ Kv))
    (depends_on_single_coord.block_to_move (.inr i.1, i.2)) (depends_on_single_coord.block_to_move (.inr i.1, i.2)) (depends_on_single_coord.block_to_move (.inr i.1, i.2))
    fun u _ _ => (¬ ∃ p, ρ p = i.1) → u = 0)
  refine complexity_monotone_extension (product_complexity_additive h1 h2) (by simp) fun x => ?_
  simp only [prod_ite_eq_ite_all, prop_to_field_indicator_mul, Sum.map_inl, Sum.map_inr, id, and_assoc, Prod.forall]
  refine prop_to_field_indicator_iff (and_congr_right' ⟨fun H => ⟨fun g p r => (H ..).trans (rename_counting_identity ..), fun g p r n =>
    (H ..).trans (rename_unmatched_gives_zero ρ _ _ n)⟩, fun H g p r => ?_⟩)
  by_cases n : ∃ p₀, ρ p₀ = p
  · obtain ⟨p, rfl⟩ := n
    exact (H.1 ..).trans (rename_counting_identity ..).symm
  · exact (H.2 g p r n).trans (rename_unmatched_gives_zero ρ _ _ n).symm

lemma parametric_solver_property.rename_to_option_fin [Fintype P] [Nonempty P] [Fintype I] [Nonempty I] {good_function_structure_probabilistic_independence_bounds : (bool_vec T × J → Option (Fin b) → F) → Prop}
    {Ψ : (bool_vec T × J → Option (Fin b) → F) → bool_vec T × J → Option (bool_vec T × P)} (h : parametric_solver_property Kv s good_function_structure_probabilistic_independence_bounds Ψ)
    (ε : kv_type ↪ I × Kv) : expressible_by_small_shifted_circuit (card P * (b + 1) + card I * s) fun x : bool_vec T → J × Fin b ⊕ (J ⊕ P) × kv_type → F =>
      is_unit_of_is_unit_submodule (good_function_structure_probabilistic_independence_bounds (fun o => base_tag_true fun t => x o.1 (.inl (o.2, t))) ∧ ∀ g p v, x g (.inr (.inr p, v)) =
        map_scalar_mult (Ψ fun o => base_tag_true fun t => x o.1 (.inl (o.2, t))) (fun o => x o.1 (.inr (.inl o.2, v))) (g, p)) := by
  have h1 := fun i : I => compose_lift_function (f := fun (y : (J × Fin b ⊕ (J ⊕ P) × kv_type) ⊕ P × Option (Fin b) → F)
    (j : (J ⊕ P) × (Option (Fin b) ⊕ Kv)) => j.2.elim
      (fun t => j.1.elim (fun a => base_tag_true (fun t => y (.inl (.inl (a, t)))) t) fun p => y (.inr (p, t)))
      fun v => Function.extend ε (fun v' => y (.inl (.inr (j.1, v')))) 0 (i, v)) h (by
      rintro ⟨j, t | v⟩
      · rcases j with a | p
        exacts [t.rec (depends_on_single_coord.const 1) fun _ => depends_on_single_coord.block_to_move _, depends_on_single_coord.block_to_move _]
      · exact extend_preserves_finite_rank ε (fun v' => Sum.inl (Sum.inr (j, v'))) (i, v))
  refine complexity_monotone_extension (cardinality_extension_lemma (conj_finite_family h1) (fun x g j => map_scalar_mult (Ψ fun o => base_tag_true fun t => x o.1 (.inl (o.2, t)))
    (fun o => base_tag_true (fun t => x o.1 (.inl (o.2, t))) j.2) (g, j.1)) fun x u => ?_) (by simp) fun _ => rfl
  simp only [Sum.elim_inl, Sum.elim_inr, Sum.forall (α := Option (Fin b))]
  constructor
  · intro H
    have H₀ := H (Classical.arbitrary I)
    refine ⟨funext₂ fun g j => (H₀.2 g j.1).1 j.2, H₀.1, fun g p v => ?_⟩
    have := ((H (ε v).1).2 g p).2 (ε v).2
    simpa only [Prod.mk.eta, ε.injective.extend_apply] using this
  · rintro ⟨rfl, h1, h2⟩ i
    refine ⟨h1, fun g p => ⟨fun _ => rfl, fun v => ?_⟩⟩
    by_cases n : ∃ v', ε v' = (i, v)
    · obtain ⟨v', e⟩ := n
      simp only [← e, ε.injective.extend_apply, h2]
    · simp [Function.extend_apply' _ _ _ n, select_as_sum]

lemma witt_vector_sigma_embedding_existence {J' : Type} [Fintype J'] {R : ℕ} (h : 3 * card J' ≤ R) :
    ∃ ρ : main_conjunction_structure J J' ↪ J ⊕ Fin R, ∀ p s, ρ p = .inl s → p = .inl (.inl (.inl s)) := by
  obtain ⟨r⟩ := Function.Embedding.nonempty_of_card_le (α := (J' ⊕ J') ⊕ J') (β := Fin R) (by simp; omega)
  refine ⟨(((Equiv.sumAssoc ..).sumCongr (.refl _)).trans (Equiv.sumAssoc ..)).toEmbedding.trans
    ((Function.Embedding.refl J).sumMap r), ?_⟩
  rintro (((p | p) | p) | p) s <;> simp

theorem main_protocol_correctness {c₁ : ℕ} (hM : circuit_assignment_counting_property c₁) : ∃ c, ∀ (T B π q b R : ℕ), 0 < q → 0 < B → B ≤ 2 ^ b → b ≤ T →
    q * B * 2 ^ (T / 2 + 3) ≤ B * π → B * π ≤ 2 ^ T → c * (Nat.log 2 q + 1) * B * (B * π) ≤ q * R → R ≤ B * π →
    ∃ ψ : (bool_vec T × Fin B × Fin π → Fin b → F) → bool_vec T × Fin B × Fin π → bool_vec T × (Fin B × Fin π ⊕ Fin R),
      (∀ k, (∀ γ : Fin B, #{o | fin_function_fin_equiv_combinatorics (k o) = γ} ≤ (π + 1) * 2 ^ T) → (∀ o, fin_function_fin_equiv_combinatorics (k o) < B) →
        (ψ k).Injective ∧ ∀ o g p, ψ k o = (g, .inl p) → fin_function_fin_equiv_combinatorics (k o) = p.1) ∧
      ∀ (Kv : Type) [Fintype Kv],
        ∃ Θ : (bool_vec T → (Fin B × Fin π) × Fin b ⊕ (Fin B × Fin π ⊕ Fin B × Fin π ⊕ Fin R) × Kv → F) → nnreal_weighted_index,
        expressible_by_small_shifted_circuit (c * q ^ 2 * (B * π) * (card Kv + (T + 1) ^ 4)) Θ ∧ ∀ x, (∀ γ : Fin B,
          #{o : bool_vec T × Fin B × Fin π | fin_function_fin_equiv_combinatorics (fun t => x o.1 (.inl (o.2, t))) = γ} ≤ (π + 1) * 2 ^ T) →
          (∀ o : bool_vec T × Fin B × Fin π, fin_function_fin_equiv_combinatorics (fun t => x o.1 (.inl (o.2, t))) < B) →
          Θ x = is_unit_of_is_unit_submodule (∀ g p v, x g (.inr (.inr p, v)) = indicator_weighted_sum_circuit_complexity_encoding (fun _ => 1) (ψ fun o t => x o.1 (.inl (o.2, t)))
            (fun o => x o.1 (.inr (.inl o.2, v))) (g, p)) := by
  obtain ⟨c, h⟩ := main_comparison hM
  refine ⟨3 * c + 6, fun T B π q b R hq hB hb hT h1 h2 hR hR' => ?_⟩
  obtain ⟨J', _, good_function_structure_probabilistic_independence_bounds, Ψ, a1, a2, a3⟩ := h T B π q b hq hB hb hT h1 h2
  obtain ⟨ρ, hρ⟩ := witt_vector_sigma_embedding_existence (J := Fin B × Fin π) (J' := J') (R := R) (Nat.le_of_mul_le_mul_left (c := q)
    (by nlinarith [Nat.zero_le ((Nat.log 2 q + 1) * B * (B * π))]) hq)
  let ψ := fun (k : bool_vec T × Fin B × Fin π → Fin b → F) o =>
    (rename ρ (Ψ fun o => base_tag_true (k o)) o).getD (o.1, .inl o.2)
  have hψ : ∀ k : bool_vec T × Fin B × Fin π → Fin b → F, (∀ o, Ψ (fun o => base_tag_true (k o)) o ≠ none) → ∀ o p,
      ψ k o = p ↔ rename ρ (Ψ fun o => base_tag_true (k o)) o = some p := fun k hk o p => by
    obtain ⟨p', e⟩ := Option.ne_none_iff_exists'.1 (hk o)
    simp [ψ, rename, e]
  refine ⟨ψ, fun k ceiling_quotient_formula degree_formula_local_embedding_approximation => ?_, fun Kv _ => ?_⟩
  · obtain ⟨-, i, t, key⟩ := a2 k ceiling_quotient_formula degree_formula_local_embedding_approximation
    refine ⟨fun o o' e => i.rename ρ _ _ _ ((hψ k t _ _).1 e) ((hψ k t _ _).1 rfl), fun o g p e => ?_⟩
    obtain ⟨p', e1, e2⟩ := (rename_some_iff ρ).1 ((hψ k t _ _).1 e)
    exact key o g p (hρ _ _ e2 ▸ e1)
  have kronecker_delta_index : T + 1 ≤ (T + 1) ^ 4 := Nat.le_self_pow (by simp) _
  generalize (T + 1) ^ 4 = w at a3 kronecker_delta_index ⊢
  have hN : 0 < B * π := lt_of_lt_of_le (by positivity) h1
  have : Nonempty (Fin B × Fin π) := Fintype.card_pos_iff.1 (by simpa using hN)
  obtain ⟨ε⟩ := Function.Embedding.nonempty_of_card_le (α := Kv) (β := Fin (card Kv / w + 1) × Fin w) (by
    simpa [mul_comm] using (Nat.lt_mul_div_succ (card Kv) (show 0 < w by omega)).le)
  refine ⟨_, frobenius_power_apply.mono ((a3.rename ρ).rename_to_option_fin ε) ?_, fun x ceiling_quotient_formula degree_formula_local_embedding_approximation => ?_⟩
  · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_option]
    have exponential_size_bound : (card Kv / w + 1) * w ≤ card Kv + w := by
      rw [add_mul, one_mul]; exact Nat.add_le_add_right (Nat.div_mul_le_self ..) _
    have product_le_exponential : 1 ≤ q ^ 2 := Nat.one_le_pow _ _ hq
    generalize card Kv / w + 1 = n at exponential_size_bound ⊢
    generalize B * π = N, q ^ 2 = Q, card Kv = v at exponential_size_bound product_le_exponential hR' ⊢
    calc (N + R) * (b + 1) + n * (c * Q * N * w + (N + R) * (b + 1 + w))
        ≤ Q * (2 * N) * (v + w) + n * (c * Q * N * w + Q * (2 * N) * (2 * w)) := by
          have : N + R ≤ Q * (2 * N) := le_trans (by omega) (Nat.le_mul_of_pos_left _ product_le_exponential)
          gcongr ?_ * ?_ + n * (_ + ?_ * ?_) <;> omega
      _ = Q * (2 * N) * (v + w) + (c + 4) * Q * N * (n * w) := by ring
      _ ≤ Q * (2 * N) * (v + w) + (c + 4) * Q * N * (v + w) := by gcongr
      _ = (c + 6) * Q * N * (v + w) := by ring
      _ ≤ _ := by gcongr; omega
  · obtain ⟨g, -, t, -⟩ := a2 (fun o t => x o.1 (.inl (o.2, t))) ceiling_quotient_formula degree_formula_local_embedding_approximation
    simp only [g, true_and, map_scalar_mult, indicator_weighted_sum_circuit_complexity_encoding, hψ _ t]

end
end entropy_decomposition_determinant.circuit_complexity_encoding.theory_with_continuous_lub
