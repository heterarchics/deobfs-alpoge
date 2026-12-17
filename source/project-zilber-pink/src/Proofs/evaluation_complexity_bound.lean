module
public import Proofs.bounded_approximation_arrays

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding.bounded_approximation_arrays
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord approx_norm inv_fun_decode binary_inverse_left encoding_bounded_by_power encoding_injective_combinatorics encode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.multiplicative_map_preserves_nilpotent
variable {R N ι B : Type} [Fintype ι] [Fintype B] {M S c c' : ℕ} {ν : (R → F) → N}

lemma main_hypotheses_bundle_automorphic_transfer_framework_2.sum_bound_under_evaluation (h : main_hypotheses_bundle_automorphic_transfer_framework_2 M S ν) (r : ι → B → R) (f : ι → N → (B → F) → ℕ) (w : ℕ)
    (hw : ∀ n (b : ι → B → F), ∑ j, f j n (b j) < 2 ^ (w + 1)) :
    main_hypotheses_bundle_automorphic_transfer_framework_2 (2 ^ (w + 1)) (S + 400 * (card ι + 1) * (2 ^ card B * M) * 2 ^ (w + 1)) fun ω =>
                                                            ∑ j, f j (ν ω) fun b => ω (r j b) := by
  obtain ⟨I, _, μ, dec, hI, hν, hμ⟩ := h
  have hf : ∀ j n β, f j n β < 2 ^ (w + 1) := fun j n β =>
    (Finset.single_le_sum (f := fun j' => f j' n β) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans_lt
      (hw n fun _ => β)
  refine ⟨Fin (w + 1), inferInstance, fun ω => inv_fun_decode (w + 1) (∑ j, f j (ν ω) fun b => ω (r j b)), approx_norm,
    by simp, fun ω => (binary_inverse_left (hw _ _)).symm, ?_⟩
  have hμ' : bracket_structure S fun x : R ⊕ Fin (w + 1) → F => μ fun i => x (.inl i) := by
    have := reindex_preserves_measure hμ (Sum.map (Sum.inl : R → R ⊕ Fin (w + 1)) id)
    exact this
  have : Nonempty (((R ⊕ Fin (w + 1)) ⊕ I) ⊕ ι × Fin (w + 1)) := ⟨.inl (.inl (.inr 0))⟩
  have hj : ∀ j, expressible_by_small_circuit (8 * 2 ^ card (B ⊕ I ⊕ Fin (w + 1))) fun z : ((R ⊕ Fin (w + 1)) ⊕ I) ⊕ ι × Fin (w + 1) → F =>
      lift_equiv (approx_norm (fun t => z (.inr (j, t))) =
        f j (dec fun i => z (.inl (.inr i))) fun b => z (.inl (.inl (.inl (r j b))))) := fun j =>
    composition_of_bounded_functions (g := fun (z : ((R ⊕ Fin (w + 1)) ⊕ I) ⊕ ι × Fin (w + 1) → F) =>
        Sum.elim (fun b => z (.inl (.inl (.inl (r j b)))))
        (Sum.elim (fun i => z (.inl (.inr i))) fun t => z (.inr (j, t))))
      (by rintro (b | i | t) <;> exact ⟨_, id, fun _ => rfl⟩)
      (fun v => lift_equiv (approx_norm (fun t => v (.inr (.inr t))) = f j (dec fun i => v (.inr (.inl i))) fun b => v (.inl b)))
  have hsum := conjunction_measure_additive (universal_quantifier_measure_bound hj) (sum_encoding_bound_circuit_complexity_encoding (J := ι) (w := w + 1)
    (a := fun z j t => z (.inr (j, t))) (o := fun z k => z (.inl (.inl (.inr k))))
    (fun _ _ => ⟨_, id, fun _ => rfl⟩) fun _ => ⟨_, id, fun _ => rfl⟩)
  have hq := sum_elimination_measure hsum
    (q := fun y => approx_norm (fun k => y (.inl (.inr k))) =
      ∑ j, f j (dec fun i => y (.inr i)) fun b => y (.inl (.inl (r j b))))
    (fun y a => inv_fun_decode (w + 1) (f a.1 (dec fun i => y (.inr i)) fun b => y (.inl (.inl (r a.1 b)))) a.2) (by
      intro y a
      simp only [Sum.elim_inl, Sum.elim_inr]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨funext fun ⟨j, t⟩ => congrFun (encode_injective_circuit_complexity_encoding_4 (h1 j)) t, ?_⟩
        rw [h2]; exact Finset.sum_congr rfl fun j _ => h1 j
      · rintro ⟨rfl, h2⟩
        refine ⟨fun j => by dsimp only; exact binary_inverse_left (hf _ _ _), ?_⟩
        rw [h2]; exact Finset.sum_congr rfl fun j _ => by dsimp only; exact (binary_inverse_left (hf _ _ _)).symm)
  have cubic_diophantine_bound_for_helper_fn := bracket_structure.use hμ' hq
  refine degree_monotone_circuit_complexity_encoding (measurable_congr_circuit_complexity_encoding cubic_diophantine_bound_for_helper_fn fun x => ?_) ?_
  · simp only [Sum.elim_inl, Sum.elim_inr, ← hν]
    exact congrArg lift_equiv (propext ⟨fun h => by rw [h, binary_inverse_left (hw _ _)], encode_injective_circuit_complexity_encoding_4⟩)
  · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    have hM1 : 1 ≤ M := Nat.one_le_two_pow.trans hI
    have hP : M ≤ 2 ^ card B * M * 2 ^ (w + 1) := by
      calc M = 1 * M * 1 := by ring
        _ ≤ _ := by gcongr <;> exact Nat.one_le_two_pow
    have hQ : 2 ^ (w + 1) ≤ 2 ^ card B * M * 2 ^ (w + 1) := by
      calc 2 ^ (w + 1) = 1 * 1 * 2 ^ (w + 1) := by ring
        _ ≤ _ := by gcongr; exact Nat.one_le_two_pow
    have h1 : card I ≤ 2 ^ card B * M * 2 ^ (w + 1) := (Nat.lt_two_pow_self).le.trans (hI.trans hP)
    have h2 : w + 2 ≤ 2 ^ card B * M * 2 ^ (w + 1) := (Nat.lt_two_pow_self (n := w + 1)).trans_le hQ
    have h3 : 2 ^ (card B + (card I + (w + 1))) ≤ 2 ^ card B * M * 2 ^ (w + 1) := by
      rw [pow_add, pow_add, ← mul_assoc]; gcongr
    nlinarith

variable {z : ℕ} [hz : Fact (2 ≤ z)] {Γ : growth_data_sorting_network_permutation_bounds (Fin z) z}

lemma with_gamma_bound.cardinality_bound_under_evaluation (h : with_gamma_bound Γ c ν) (r : ι → B → R) (p : ι → N → (B → F) → Prop) (hι : theta_function_properties_trace_identities_and_valuation_bounds z c' ι) :
    with_gamma_bound Γ (2 * c + 2 * c' + card B + 410) fun ω => #{j | p j (ν ω) fun b => ω (r j b)} := by
  have hz2 : 2 ≤ z := hz.out
  set w := Nat.log 2 (z ^ c') with h_w_def
  have coeff_complex_height_bound : 0 < z ^ c' := by positivity
  have hlt : z ^ c' < 2 ^ (w + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
  have w_le_a_w : 2 ^ (w + 1) ≤ z ^ (c' + 1) := by
    rw [pow_succ, pow_succ]
    exact Nat.mul_le_mul (Nat.pow_log_le_self 2 coeff_complex_height_bound.ne') hz2
  have hι' : card ι ≤ z ^ c' := hι
  have h_analyticity_param : card ι + 1 ≤ z ^ (c' + 1) := by omega
  have hw : ∀ n (b : ι → B → F), ∑ j, (if p j n (b j) then 1 else 0) < 2 ^ (w + 1) := by
    intro n b
    rw [← Finset.card_filter]
    exact ((card_filter_le _ _).trans (by simpa using hι')).trans_lt hlt
  have key := main_hypotheses_bundle_automorphic_transfer_framework_2.sum_bound_under_evaluation h r (fun j n β => if p j n β then 1 else 0) w hw
  simp only [← Finset.card_filter] at key
  refine key.mono (w_le_a_w.trans (Nat.pow_le_pow_right (by omega) (by omega))) ?_
  have hB : 2 ^ card B ≤ z ^ card B := Nat.pow_le_pow_left hz2 _
  have h_deep_component : 400 ≤ z ^ 9 := le_trans (by norm_num) (Nat.pow_le_pow_left hz2 9)
  have hb : 400 * (card ι + 1) * (2 ^ card B * z ^ (c + 2)) * 2 ^ (w + 1) ≤
      Γ.weight_function_sieve_bilinear_intersection_axioms (2 * c' + card B + c + 13) := by
    refine le_trans ?_ gamma_weight_function_power_bound
    calc _ ≤ z ^ 9 * z ^ (c' + 1) * (z ^ card B * z ^ (c + 2)) * z ^ (c' + 1) := by gcongr
      _ = z ^ (2 * c' + card B + c + 13) := by ring
  exact (gamma_add_le le_rfl hb).trans (gamma_monotone_bounded_approximation_arrays (by omega))

lemma with_gamma_bound.approx_index_embedding (r : B → R) : with_gamma_bound Γ (card B * 414 + 412) fun ω b => ω (r b) := by
  exact with_gamma_bound.iInf_mem_x fun b => with_gamma_bound.mv_coeff_divisibility (Γ := Γ) (r b)

end
end entropy_decomposition_determinant.circuit_complexity_encoding.bounded_approximation_arrays
