import Proofs.height_chain_conjecture

set_option autoImplicit false

noncomputable section
namespace height_chain_conjectures
open IntermediateField Filter reduction_valuation_roth E291425 ENNReal

def chain_and_tails_property (σ : ultrafilter_limit_structure_reduction_valuation_roth) (K : σ.I → number_field_data) : Prop := ∀ C : ℕ, σ.limsup_ratio (fun i =>
  C * (Module.finrank ℚ (K i).F : ℝ) ^ (C + 1) * (1 + Real.log |(NumberField.discr (K i).F : ℝ)|)) = 0

theorem transcendence_prop_statement.main_approximation_theorem_height_chain_conjectures {Ω B : Type} [Field Ω] [Algebra dual_algebraic_closure_Q Ω] [Fintype B] {n : ℕ} (hV : height_bound_main_conjecture_height_chain_conjectures)
    (D : Fin n → Derivation dual_algebraic_closure_Q Ω Ω) (y : Fin n → Ω) (hy : ∀ a b, D a (y b) = if a = b then 1 else 0)
    (u : B → Fin n → Ω) (hu : ∀ β, normalized_jacobian_ratio D (u β) ≠ 0) (alg : ∀ β i, IsAlgebraic (adjoin dual_algebraic_closure_Q (Set.range y)) (u β i))
    (ε : ℝ) (hε : 0 < ε) : ∃ G : Finset Ω, (∀ g ∈ G, g ∈ Subfield.closure (Set.range (eval_option_indexed y u))) ∧
      ∀ (σ : ultrafilter_limit_structure_reduction_valuation_roth) (z : bounded_height_framework_2.V.pointed_stalk_hom Ω σ.Q) (K : σ.I → number_field_data), chain_and_tails_property σ K → (∀ g ∈ G, g ∈ z.A) →
        (∀ᶠ i in σ.U, ∀ g ∈ G, σ.rep (z.val g) i ∈ (K i).F) →
        σ.bounded_approximation_def (fun β => z.val (normalized_jacobian_ratio D (u β))) (fun β i => z.val (u β i))
          (ENNReal.ofReal ε * σ.norm_tuple fun o => z.val (eval_option_indexed y u o)) := by
  classical
  obtain ⟨hj, G, hG, C, hC⟩ := hV Ω B n D y u hy hu alg ε hε
  let x : _ ⊕ B → Ω := Sum.elim (eval_option_indexed y u) fun β => normalized_jacobian_ratio D (u β)
  have x0 : ∀ o, x o ≠ 0 := Sum.rec (eval_option_indexed_nonzero hy hu) hu
  have witt_index_inl : ∀ o, x o ∈ Subfield.closure (Set.range (eval_option_indexed y u)) := Sum.rec (fun o => Subfield.subset_closure ⟨o, rfl⟩) hj
  obtain ⟨G', h1, h2, h3⟩ : ∃ G' : Finset Ω, (∀ g ∈ G', g ∈ Subfield.closure (Set.range (eval_option_indexed y u))) ∧ G ⊆ G' ∧
      ∀ o, x o ∈ G' ∧ (x o)⁻¹ ∈ G' := by
    refine ⟨G ∪ (Finset.univ.image x ∪ Finset.univ.image fun o => (x o)⁻¹), fun g hg => ?_, Finset.subset_union_left,
      fun o => ?_⟩
    · simp only [Finset.mem_union, Finset.mem_image] at hg
      obtain hg | ⟨o, -, rfl⟩ | ⟨o, -, rfl⟩ := hg
      exacts [hG g hg, witt_index_inl o, inv_mem (witt_index_inl o)]
    · simp only [Finset.mem_union, Finset.mem_image]
      exact ⟨.inr (.inl ⟨o, Finset.mem_univ _, rfl⟩), .inr (.inr ⟨o, Finset.mem_univ _, rfl⟩)⟩
  refine ⟨G', h1, fun σ z K hT hz hK => ?_⟩
  refine ⟨fun i => ε * weighted_sum_sieve_parameters_and_approximation (fun o => σ.rep (z.val (eval_option_indexed y u o)) i) + C * (Module.finrank ℚ (K i).F : ℝ) ^ (C + 1) *
    (1 + Real.log |(NumberField.discr (K i).F : ℝ)|), ?_, (σ.upper_density_add_le _ _).trans ?_⟩
  · obtain ⟨K', nat_index_eq, pair_two_eq_add⟩ : ∃ K' : σ.I → number_field_data, (∀ i, ∀ g ∈ G', σ.rep (z.val g) i ∈ (K' i).F) ∧ ∀ᶠ i in σ.U, K i = K' i := by
      refine ⟨fun i => if ∀ g ∈ G', σ.rep (z.val g) i ∈ (K i).F then K i else number_field_data.gen fun g : G' => σ.rep (z.val g) i,
        fun i g hg => ?_, hK.mono fun i h => (if_pos h).symm⟩
      beta_reduce
      split_ifs with h
      exacts [h g hg, number_field_data.mem_3 (fun g : G' => σ.rep (z.val g) i) ⟨g, hg⟩]
    filter_upwards [pair_two_eq_add, σ.reduction_mod_p_approximation_reduction_valuation_roth z G' hz K' nat_index_eq] with i e ⟨z', _, existence_of_t_and_pi⟩
    rw [e]
    generalize K' i = K at z' existence_of_t_and_pi ⊢
    have nz : ∀ o, z'.val (x o) ≠ 0 := fun o => by
      rw [bounded_height_framework_2.V.pointed_stalk_hom.val, dif_pos (existence_of_t_and_pi _ (h3 o).1).1]
      refine left_ne_zero_of_mul_eq_one (b := z'.φ ⟨_, (existence_of_t_and_pi _ (h3 o).2).1⟩) ?_
      rw [← map_mul, ← map_one z'.φ]
      exact congrArg _ (Subtype.ext (mul_inv_cancel₀ (x0 o)))
    refine ⟨K, fun β => z'.val (normalized_jacobian_ratio D (u β)), fun β k => z'.val (u β k), fun β => (existence_of_t_and_pi _ (h3 (.inr β)).1).2.symm,
      fun β k => (existence_of_t_and_pi _ (h3 (.inl (some (.inr (β, k))))).1).2.symm, fun β => ⟨nz (.inr β),
        fun k => nz (.inl (some (.inr (β, k))))⟩, fun a b => (hC K.F z' (fun g hg => (existence_of_t_and_pi g (h2 hg)).1) a b).trans ?_⟩
    have d1 : (1 : ℝ) ≤ Module.finrank ℚ K.F := by exact_mod_cast Module.finrank_pos
    have h_zero_smul : 0 ≤ Real.log |(NumberField.discr K.F : ℝ)| := by rw [Real.log_abs]; exact Real.log_intCast_nonneg _
    rw [show (fun o => σ.rep (z.val (eval_option_indexed y u o)) i) = fun o => (z'.val (eval_option_indexed y u o) : dual_algebraic_closure_Q) from
      funext fun o => (existence_of_t_and_pi _ (h3 (.inl o)).1).2.symm, norm_compatible_with_embedding, add_mul, mul_assoc ε, div_mul_cancel₀ _ (by linarith)]
    exact add_le_add le_rfl (le_mul_of_one_le_right (by positivity) d1)
  · have a1 := σ.upper_density_comparison (C := 0) (g := fun i => weighted_sum_sieve_parameters_and_approximation fun o => σ.rep (z.val (eval_option_indexed y u o)) i) zero_le_one hε.le
      (.of_forall fun i => ((one_mul _).trans (add_zero _).symm).le)
    rw [hT C, add_zero]
    rwa [ENNReal.ofReal_one, one_mul] at a1

end height_chain_conjectures
