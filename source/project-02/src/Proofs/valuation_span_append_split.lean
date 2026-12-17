import Proofs.reduced_basis_valuation
import Proofs.valuation_ring_hom_props_3

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation

namespace fin_append_valuation_split

open Module
open scoped NNReal

section Local

variable {Ω V V' : Type} [Field Ω] [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V']
  {n m : ℕ}

omit [Field Ω] [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V'] in
theorem fin_append_map_commute {α : Type} (g : α → α) (x : Fin n → α) (a : Fin m → α) (i : Fin (n + m)) :
    g (Fin.append x a i) = Fin.append (fun i => g (x i)) (fun j => g (a j)) i := by
  induction i using Fin.addCases <;> simp

theorem fin_append_sum_smul_split (x : Fin n → Ω) (a : Fin m → Ω) (k : Fin n → V) (c : Fin m → V) :
    ∑ i, Fin.append x a i • Fin.append k c i = ∑ i, x i • k i + ∑ j, a j • c j := by
  simp [Fin.sum_univ_add]

theorem span_member_in_submodule {k : Fin n → V} {S : Submodule Ω V} (hk : Submodule.span Ω (Set.range k) = S)
    (i : Fin n) : k i ∈ S :=
  hk ▸ Submodule.subset_span ⟨i, rfl⟩

theorem sup_of_append_eq_max_sup (b : Valuation Ω ℝ≥0) (x : Fin n → Ω) (a : Fin m → Ω) :
    (Finset.univ.sup fun i => b (Fin.append x a i)) =
      (Finset.univ.sup fun i => b (x i)) ⊔ Finset.univ.sup fun j => b (a j) := by
  apply le_antisymm
  · refine Finset.sup_le fun i _ => ?_
    induction i using Fin.addCases with
    | left i => simpa using le_sup_of_le_left (Finset.le_sup (f := fun i => b (x i)) (Finset.mem_univ i))
    | right j => simpa using le_sup_of_le_right (Finset.le_sup (f := fun j => b (a j)) (Finset.mem_univ j))
  · refine sup_le (Finset.sup_le fun i _ => ?_) (Finset.sup_le fun j _ => ?_)
    · simpa using Finset.le_sup (f := fun i => b (Fin.append x a i)) (Finset.mem_univ (Fin.castAdd m i))
    · simpa using Finset.le_sup (f := fun i => b (Fin.append x a i)) (Finset.mem_univ (Fin.natAdd n j))

theorem sup_abs_val_zero (b : Valuation Ω ℝ≥0) : (Finset.univ.sup fun i => b ((0 : Fin n → Ω) i)) = 0 :=
  le_antisymm (Finset.sup_le fun i _ => by simp) (by positivity)

theorem norm_bound_append_left {b : Valuation Ω ℝ≥0} {ν : V → ℝ≥0} {e₀ : Fin n → V} {e₁ : Fin m → V}
    (h : orthogonal_basis b ν (Fin.append e₀ e₁)) : orthogonal_basis b ν e₀ := by
  intro a
  have h1 := h (Fin.append a 0)
  rw [fin_append_sum_smul_split, sup_of_append_eq_max_sup, sup_abs_val_zero] at h1
  simpa using h1

theorem lift_element_from_kernel_complement {f : V →ₗ[Ω] V'} {W : Submodule Ω V} {k : Fin n → V} {c : Fin m → V}
    (hk : Submodule.span Ω (Set.range k) = W ⊓ LinearMap.ker f) (hc : ∀ j, c j ∈ W)
    (a : Fin m → Ω) {v : V} (frame_derivative_formula : v ∈ W) (hf : f v = ∑ j, a j • f (c j)) :
    ∃ x : Fin n → Ω, v = ∑ i, Fin.append x a i • Fin.append k c i := by
  have hm : v - ∑ j, a j • c j ∈ Submodule.span Ω (Set.range k) := by
    rw [hk]
    refine Submodule.mem_inf.mpr ⟨W.sub_mem frame_derivative_formula (W.sum_mem fun j _ => W.smul_mem _ (hc j)), ?_⟩
    simp [LinearMap.mem_ker, map_sub, map_sum, map_smul, hf]
  obtain ⟨x, hx⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).mp hm
  exact ⟨x, by rw [fin_append_sum_smul_split, hx, sub_add_cancel]⟩

theorem induced_valuation_as_sinf (ν : V → ℝ≥0) {f : V →ₗ[Ω] V'} {W : Submodule Ω V} {k : Fin n → V} {c : Fin m → V}
    (hk : Submodule.span Ω (Set.range k) = W ⊓ LinearMap.ker f) (hc : ∀ j, c j ∈ W) (a : Fin m → Ω) :
    derivation_quotient_rule_derivation_quotient_extension ν f W (∑ j, a j • f (c j)) =
      sInf (Set.range fun x : Fin n → Ω => ν (∑ i, Fin.append x a i • Fin.append k c i)) := by
  have local_witness : ∀ i, k i ∈ W := fun i => (Submodule.mem_inf.mp (span_member_in_submodule hk i)).1
  have transition_matrix_existence : ∀ i, f (k i) = 0 := fun i => LinearMap.mem_ker.mp (Submodule.mem_inf.mp (span_member_in_submodule hk i)).2
  unfold derivation_quotient_rule_derivation_quotient_extension
  congr 1
  ext s
  constructor
  · rintro ⟨v, frame_derivative_formula, hfv, rfl⟩
    obtain ⟨x, rfl⟩ := lift_element_from_kernel_complement hk hc a frame_derivative_formula hfv
    exact ⟨x, rfl⟩
  · rintro ⟨x, rfl⟩
    refine ⟨_, ?_, ?_, rfl⟩
    · rw [fin_append_sum_smul_split]
      exact W.add_mem (W.sum_mem fun i _ => W.smul_mem _ (local_witness i)) (W.sum_mem fun j _ => W.smul_mem _ (hc j))
    · simp [fin_append_sum_smul_split, map_add, map_sum, map_smul, transition_matrix_existence]

theorem induced_valuation_preserves_predicate {b : Valuation Ω ℝ≥0} {ν : V → ℝ≥0} {f : V →ₗ[Ω] V'} {W : Submodule Ω V}
    {k : Fin n → V} {c : Fin m → V} (hk : Submodule.span Ω (Set.range k) = W ⊓ LinearMap.ker f)
    (hc : ∀ j, c j ∈ W) (h : orthogonal_basis b ν (Fin.append k c)) : orthogonal_basis b (derivation_quotient_rule_derivation_quotient_extension ν f W) fun j => f (c j) := by
  intro a
  show derivation_quotient_rule_derivation_quotient_extension ν f W (∑ j, a j • f (c j)) = _
  rw [induced_valuation_as_sinf ν hk hc a]
  have h' : ∀ x : Fin n → Ω, ν (∑ i, Fin.append x a i • Fin.append k c i) =
      (Finset.univ.sup fun i => b (x i)) ⊔ Finset.univ.sup fun j => b (a j) := fun x => by
    rw [h, sup_of_append_eq_max_sup]
  simp_rw [h']
  apply IsLeast.csInf_eq
  refine ⟨⟨0, by dsimp only; rw [sup_abs_val_zero]; exact max_eq_right (by positivity)⟩, ?_⟩
  rintro _ ⟨x, rfl⟩
  exact le_sup_right

theorem exists_power_basis (f : V →ₗ[Ω] V') (W : Submodule Ω V) [FiniteDimensional Ω W] :
    ∃ (n m : ℕ) (k : Fin n → V) (c : Fin m → V),
      Submodule.span Ω (Set.range k) = W ⊓ LinearMap.ker f ∧ LinearIndependent Ω k ∧ (∀ j, c j ∈ W) ∧
        LinearIndependent Ω (fun j => f (c j)) ∧ Submodule.span Ω (Set.range fun j => f (c j)) = W.map f := by
  have : FiniteDimensional Ω (W ⊓ LinearMap.ker f : Submodule Ω V) :=
    Submodule.finiteDimensional_of_le inf_le_left
  obtain ⟨from_membership, transfer_prop_a⟩ := basis_linear_independent_and_spans (W ⊓ LinearMap.ker f)
  obtain ⟨hy1, hy2⟩ := basis_linear_independent_and_spans (W.map f)
  choose c s_comp_c_eq hcf using fun j => Submodule.mem_map.mp (basis_element_in_submodule (W.map f) j)
  have he : (fun j => f (c j)) = lift_to_extended_index (W.map f) := funext hcf
  exact ⟨_, _, lift_to_extended_index (W ⊓ LinearMap.ker f), c, transfer_prop_a, from_membership, s_comp_c_eq, he ▸ hy1, he ▸ hy2⟩

theorem append_linear_independent {f : V →ₗ[Ω] V'} {W : Submodule Ω V} {k : Fin n → V} {c : Fin m → V}
    (hk : Submodule.span Ω (Set.range k) = W ⊓ LinearMap.ker f) (hki : LinearIndependent Ω k)
    (hci : LinearIndependent Ω fun j => f (c j)) : LinearIndependent Ω (Fin.append k c) := by
  have transition_matrix_existence : ∀ i, f (k i) = 0 := fun i => LinearMap.mem_ker.mp (Submodule.mem_inf.mp (span_member_in_submodule hk i)).2
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  rw [← Fin.append_castAdd_natAdd (f := g), fin_append_sum_smul_split] at hg
  have h1 : ∑ j, g (Fin.natAdd n j) • f (c j) = 0 := by
    simpa [map_sum, map_smul, transition_matrix_existence] using congrArg f hg
  have h2 := Fintype.linearIndependent_iff.mp hci _ h1
  have h3 : ∑ i, g (Fin.castAdd m i) • k i = 0 := by simpa [h2] using hg
  have h4 := Fintype.linearIndependent_iff.mp hki _ h3
  induction i using Fin.addCases with
  | left i => exact h4 i
  | right j => exact h2 j

theorem append_spans_whole_module {f : V →ₗ[Ω] V'} {W : Submodule Ω V} {k : Fin n → V} {c : Fin m → V}
    (hk : Submodule.span Ω (Set.range k) = W ⊓ LinearMap.ker f) (hc : ∀ j, c j ∈ W)
    (hs : Submodule.span Ω (Set.range fun j => f (c j)) = W.map f) :
    Submodule.span Ω (Set.range (Fin.append k c)) = W := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    induction i using Fin.addCases with
    | left i => simpa using (Submodule.mem_inf.mp (span_member_in_submodule hk i)).1
    | right j => simpa using hc j
  · intro v frame_derivative_formula
    have hfv : f v ∈ Submodule.span Ω (Set.range fun j => f (c j)) := hs ▸ Submodule.mem_map_of_mem frame_derivative_formula
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).mp hfv
    obtain ⟨x, rfl⟩ := lift_element_from_kernel_complement hk hc a frame_derivative_formula ha.symm
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

theorem complement_det_nonzero {r : ℕ} {e : Fin r → V} (g : Matrix (Fin r) (Fin r) Ω)
    (h : LinearIndependent Ω fun i => ∑ j, g i j • e j) : g.det ≠ 0 := by
  intro h0
  obtain ⟨w, hw, hw0⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr h0
  apply hw
  funext i
  refine Fintype.linearIndependent_iff.mp h w ?_ i
  calc ∑ i, w i • ∑ j, g i j • e j = ∑ j, (Matrix.vecMul w g) j • e j := by
        simp only [Finset.smul_sum, smul_smul, Matrix.vecMul, dotProduct, Finset.sum_smul]
        exact Finset.sum_comm
    _ = 0 := by simp [hw0]

theorem valuation_additive_on_split (hN : valuation_lattice_structure_implication) {b : Valuation Ω ℝ≥0} {ν : V → ℝ≥0} {f : V →ₗ[Ω] V'}
    {W : Submodule Ω V} {e₀ k : Fin n → V} {e₁ c : Fin m → V}
    (he₀ : Submodule.span Ω (Set.range e₀) = W ⊓ LinearMap.ker f)
    (he : Submodule.span Ω (Set.range (Fin.append e₀ e₁)) = W) (h_witness_3 : orthogonal_basis b ν (Fin.append e₀ e₁))
    (hk : Submodule.span Ω (Set.range k) = W ⊓ LinearMap.ker f) (hc : ∀ j, c j ∈ W)
    (hi : LinearIndependent Ω (Fin.append k c)) :
    neg_log (atom_2 Ω ν (Fin.append k c)) = neg_log (atom_2 Ω ν k) + neg_log (atom_2 Ω (derivation_quotient_rule_derivation_quotient_extension ν f W) fun j => f (c j)) := by
  have he0 : ∀ i, f (e₀ i) = 0 := fun i => LinearMap.mem_ker.mp (Submodule.mem_inf.mp (span_member_in_submodule he₀ i)).2
  have he1 : ∀ j, e₁ j ∈ W := fun j => by simpa using span_member_in_submodule he (Fin.natAdd n j)
  choose g₁ hg₁ using fun i => (Submodule.mem_span_range_iff_exists_fun Ω).mp
    (show k i ∈ Submodule.span Ω (Set.range e₀) from he₀ ▸ span_member_in_submodule hk i)
  choose g₂ hg₂ using fun j => (Submodule.mem_span_range_iff_exists_fun Ω).mp
    (show c j ∈ Submodule.span Ω (Set.range (Fin.append e₀ e₁)) from he ▸ hc j)
  let h : Matrix (Fin m) (Fin m) Ω := Matrix.of fun j l => g₂ j (Fin.natAdd n l)
  let G : Matrix (Fin (n + m)) (Fin (n + m)) Ω := Matrix.reindex finSumFinEquiv finSumFinEquiv
    (Matrix.fromBlocks (Matrix.of g₁) 0 (Matrix.of fun j l => g₂ j (Fin.castAdd m l)) h)
  have hG : Fin.append k c = fun i => ∑ l, G i l • Fin.append e₀ e₁ l := by
    funext i
    induction i using Fin.addCases with
    | left i => simp [G, Fin.sum_univ_add, ← hg₁ i]
    | right j => simp [G, h, Fin.sum_univ_add, ← hg₂ j]
  have v1 : atom_2 Ω ν k = b (Matrix.of g₁).det := by
    rw [← (hN Ω V V' b).det_divided_formula ν n e₀ (Matrix.of g₁) (norm_bound_append_left h_witness_3)]
    congr 1
    funext i
    exact (hg₁ i).symm
  have v2 : atom_2 Ω (derivation_quotient_rule_derivation_quotient_extension ν f W) (fun j => f (c j)) = b h.det := by
    rw [← (hN Ω V' V' b).det_divided_formula (derivation_quotient_rule_derivation_quotient_extension ν f W) m (fun j => f (e₁ j)) h (induced_valuation_preserves_predicate he₀ he1 h_witness_3)]
    congr 1
    funext j
    rw [← hg₂ j, map_sum, Fin.sum_univ_add]
    simp [h, map_smul, he0]
  have v3 : atom_2 Ω ν (Fin.append k c) = b G.det := by
    rw [hG]
    exact (hN Ω V V' b).det_divided_formula ν (n + m) (Fin.append e₀ e₁) G h_witness_3
  have det_bound_divisibility : G.det = (Matrix.of g₁).det * h.det := by
    simp only [G, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₁₂]
  have h_min_spec : G.det ≠ 0 := complement_det_nonzero G (hG ▸ hi)
  rw [det_bound_divisibility] at h_min_spec
  rw [v1, v2, v3, det_bound_divisibility, map_mul, log_mul_nonneg]
  · exact (Valuation.ne_zero_iff b).mpr (left_ne_zero_of_mul h_min_spec)
  · exact (Valuation.ne_zero_iff b).mpr (right_ne_zero_of_mul h_min_spec)

end Local

section uniform_derivation_witness

variable {L Ω V V' : Type} [Field L] [Field Ω] [Algebra L Ω] [AddCommGroup V] [Module Ω V]
  [AddCommGroup V'] [Module Ω V'] {t : Ω} {n m : ℕ}

theorem norm_preserves_predicate_under_induced {N : finite_intermediate_fields L t} {ν : ring_hom_data L t → V → ℝ≥0} {f : V →ₗ[Ω] V'} {W : Submodule Ω V}
    {k : Fin n → V} {c : Fin m → V} (hk : Submodule.span Ω (Set.range k) = W ⊓ LinearMap.ker f)
    (hc : ∀ j, c j ∈ W) (h : number_field_p_adic_transfer N ν (Fin.append k c)) :
    number_field_p_adic_transfer N (fun b => derivation_quotient_rule_derivation_quotient_extension (ν b) f W) fun j => f (c j) := by
  intro γ b b' alg_hom_result a
  show derivation_quotient_rule_derivation_quotient_extension (ν b') f W (∑ j, a j • f (c j)) = derivation_quotient_rule_derivation_quotient_extension (ν b) f W (∑ j, γ (a j) • f (c j))
  rw [induced_valuation_as_sinf (ν b') hk hc a, induced_valuation_as_sinf (ν b) hk hc fun j => γ (a j)]
  congr 1
  ext s
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨fun i => γ (x i), ?_⟩
    dsimp only
    rw [h γ b b' alg_hom_result (Fin.append x a)]
    exact congrArg (ν b) (Finset.sum_congr rfl fun i _ => by rw [fin_append_map_commute (⇑γ) x a i])
  · rintro ⟨x, rfl⟩
    refine ⟨fun i => γ.symm (x i), ?_⟩
    dsimp only
    rw [h γ b b' alg_hom_result (Fin.append _ a)]
    exact congrArg (ν b) (Finset.sum_congr rfl fun i _ => by rw [fin_append_map_commute (⇑γ) (fun i => γ.symm (x i)) a i]; simp)

end uniform_derivation_witness

end fin_append_valuation_split

open Module fin_append_valuation_split

theorem opaque_five_hypothesis_implication_chain : prop_l_reduced_basis_valuation := by
  intro hN hM hSub h_phi_3 _ L Ω _ _ _ t hB V V' V'' _ _ _ _ _ _ ν f W hW
  have hfin : FiniteDimensional Ω W := by
    obtain ⟨-, N, r, e, hs, -, -⟩ := hW
    rw [← hs]
    exact FiniteDimensional.span_of_finite Ω (Set.finite_range e)
  obtain ⟨n, m, k, c, hk, hki, hc, hfi, bilinear_form_sub_left⟩ := exists_power_basis f W
  have hi := append_linear_independent hk hki hfi
  have hs := append_spans_whole_module hk hc bilinear_form_sub_left
  have applied_3 : admissible_norm ν (Submodule.span Ω (Set.range (Fin.append k c))) := by rw [hs]; exact hW
  obtain ⟨hA1, hA2, ⟨N, term_yadlve⟩, homogeneous_ideal_mem⟩ := h_phi_3 L Ω t hB V V' V'' ν _ _ applied_3 hi
  have hq : admissible_norm (fun b => derivation_quotient_rule_derivation_quotient_extension (ν b) f W) (W.map f) := by
    refine ⟨fun b => ((hN Ω V V' b.1).valuation_preserved_2 (ν b) f W (hW.1 b)).1, N, m, fun j => f (c j), bilinear_form_sub_left,
      norm_preserves_predicate_under_induced hk hc term_yadlve, ?_⟩
    obtain ⟨a, ha, hp⟩ := homogeneous_ideal_mem
    exact ⟨a, ha, fun b hb => induced_valuation_preserves_predicate hk hc (hp b hb)⟩
  refine ⟨hq, ?_⟩
  have hK : admissible_norm ν (Submodule.span Ω (Set.range k)) := by
    rw [hk]; exact hSub L Ω t hB V V' V'' ν W _ hW inf_le_left
  have hq' : admissible_norm (fun b => derivation_quotient_rule_derivation_quotient_extension (ν b) f W) (Submodule.span Ω (Set.range fun j => f (c j))) := by
    rw [bilinear_form_sub_left]; exact hq
  obtain ⟨hK1, hK2, -⟩ := h_phi_3 L Ω t hB V V' V'' ν n k hK hki
  obtain ⟨h_q_plus_one_bound, card_lower_bound_3, -⟩ := h_phi_3 L Ω t hB V' V' V' (fun b => derivation_quotient_rule_derivation_quotient_extension (ν b) f W) m _ hq' hfi
  have existence_special_eigenvector : (fun b : ring_hom_data L t => neg_log (atom_2 Ω (ν b) (Fin.append k c))) =
      (fun b => neg_log (atom_2 Ω (ν b) k)) + fun b => neg_log (atom_2 Ω (derivation_quotient_rule_derivation_quotient_extension (ν b) f W) fun j => f (c j)) := by
    funext b
    obtain ⟨r, s, e₀, e₁, h₀, h₁, h_witness_3⟩ := (hN Ω V V' b.1).sub (ν b) W (W ⊓ LinearMap.ker f) (hW.1 b) inf_le_left
    have hr1 := has_orthogonal_basis.finrank_eq_span_dim (norm_bound_append_left h_witness_3) h₀
    have norm_inv_two_real_le_one : finrank Ω ↥(W ⊓ LinearMap.ker f) = n := by
      rw [← hk, finrank_span_eq_card hki, Fintype.card_fin]
    have hs1 := has_orthogonal_basis.finrank_eq_span_dim h_witness_3 h₁
    have pfaffian_as_determinant_of_submatrix : finrank Ω W = n + m := by
      rw [← hs, finrank_span_eq_card hi, Fintype.card_fin]
    have hrn : r = n := by omega
    have aeval_homogeneous_scaling_span_integrality_transcendence : s = m := by omega
    subst hrn aeval_homogeneous_scaling_span_integrality_transcendence
    exact valuation_additive_on_split hN h₀ h₁ h_witness_3 hk hc hi
  have e1 : volume_of_submodule ν W = step_mean fun b : ring_hom_data L t => neg_log (atom_2 Ω (ν b) (Fin.append k c)) := by
    rw [← hA2, hs]
  have e2 : volume_of_submodule ν (W ⊓ LinearMap.ker f) = step_mean fun b : ring_hom_data L t => neg_log (atom_2 Ω (ν b) k) := by
    rw [← hK2, hk]
  have eval_one_neg_three_sum_twelve : volume_of_submodule (fun b => derivation_quotient_rule_derivation_quotient_extension (ν b) f W) (W.map f) =
      step_mean fun b : ring_hom_data L t => neg_log (atom_2 Ω (derivation_quotient_rule_derivation_quotient_extension (ν b) f W) fun j => f (c j)) := by
    rw [← card_lower_bound_3, bilinear_form_sub_left]
  rw [e1, e2, eval_one_neg_three_sum_twelve, existence_special_eigenvector, (hM L Ω t hB).integral_axioms_2.add _ _ hK1 h_q_plus_one_bound]
  ring

end bounded_height_framework.reduced_basis_valuation
