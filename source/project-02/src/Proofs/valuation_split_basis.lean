import Proofs.reduced_basis_valuation

namespace bounded_height_framework.reduced_basis_valuation

open scoped NNReal

namespace split_sum_valuation

variable {Ω V : Type} [Field Ω] [AddCommGroup V] [Module Ω V] {r s : ℕ}

theorem valuation_of_split_sum {b : Valuation Ω ℝ≥0} {ν : V → ℝ≥0} {e : Fin r → V} {e' : Fin s → V}
    (h : orthogonal_basis b ν (Fin.append e e')) (c : Fin r → Ω) (d : Fin s → Ω) :
    ν (∑ i, c i • e i + ∑ j, d j • e' j) =
      (Finset.univ.sup fun i => b (c i)) ⊔ Finset.univ.sup fun j => b (d j) := by
  have hsum : ∑ i, Fin.append c d i • Fin.append e e' i = ∑ i, c i • e i + ∑ j, d j • e' j := by
    simp [Fin.sum_univ_add]
  rw [← hsum, h (Fin.append c d)]
  apply le_antisymm
  · refine Finset.sup_le fun i _ => ?_
    induction i using Fin.addCases with
    | left i =>
      simpa using le_sup_of_le_left (Finset.le_sup (f := fun i => b (c i)) (Finset.mem_univ i))
    | right j =>
      simpa using le_sup_of_le_right (Finset.le_sup (f := fun j => b (d j)) (Finset.mem_univ j))
  · refine sup_le (Finset.sup_le fun i _ => ?_) (Finset.sup_le fun j _ => ?_)
    · simpa using Finset.le_sup (f := fun k => b (Fin.append c d k)) (Finset.mem_univ (Fin.castAdd s i))
    · simpa using Finset.le_sup (f := fun k => b (Fin.append c d k)) (Finset.mem_univ (Fin.natAdd r j))

end split_sum_valuation

open split_sum_valuation in
theorem prop_a_implies_e_holds : prop_a_implies_e := by
  intro hS Ω V V' _ _ _ _ _ b ν f W hW
  obtain ⟨r, s, e, e', orthogonal_bracket_yields_scalar, h_log_sum_bound, h_witness_3⟩ := hS Ω V b ν W (W ⊓ LinearMap.ker f) hW inf_le_left
  have h_all_e_in_k2 : ∀ i, e i ∈ W ⊓ LinearMap.ker f := fun i => orthogonal_bracket_yields_scalar ▸ Submodule.subset_span ⟨i, rfl⟩
  have h_e_prime_3 : ∀ j, e' j ∈ W := fun j => h_log_sum_bound ▸ Submodule.subset_span ⟨Fin.natAdd r j, by simp⟩
  have h_deformation : Submodule.span Ω (Set.range fun j => f (e' j)) = W.map f := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      exact ⟨e' j, h_e_prime_3 j, rfl⟩
    · rw [Submodule.map_le_iff_le_comap, ← h_log_sum_bound, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      induction i using Fin.addCases with
      | left i =>
        have h0 : f (e i) = 0 := LinearMap.mem_ker.1 (Submodule.mem_inf.1 (h_all_e_in_k2 i)).2
        simp [h0]
      | right j =>
        simpa using Submodule.subset_span (R := Ω) (s := Set.range fun j => f (e' j)) ⟨j, rfl⟩
  have v_le_bound_expr : ∀ a : Fin s → Ω, ∑ j, a j • e' j ∈ W ∧ f (∑ j, a j • e' j) = ∑ j, a j • f (e' j) ∧
      ν (∑ j, a j • e' j) = derivation_quotient_rule_derivation_quotient_extension ν f W (∑ j, a j • f (e' j)) ∧
      ν (∑ j, a j • e' j) = Finset.univ.sup fun j => b (a j) := by
    intro a
    have h_sum_mem : ∑ j, a j • e' j ∈ W := Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (h_e_prime_3 j)
    have h_val_nonzero_2 : f (∑ j, a j • e' j) = ∑ j, a j • f (e' j) := by simp
    have hnorm : ν (∑ j, a j • e' j) = Finset.univ.sup fun j => b (a j) := by
      simpa using valuation_of_split_sum h_witness_3 (fun _ => 0) a
    refine ⟨h_sum_mem, h_val_nonzero_2, ?_, hnorm⟩
    symm
    refine IsLeast.csInf_eq ⟨⟨_, h_sum_mem, h_val_nonzero_2, rfl⟩, ?_⟩
    rintro _ ⟨v, h_t_sub, hfv, rfl⟩
    have hmem : v - ∑ j, a j • e' j ∈ W ⊓ LinearMap.ker f :=
      ⟨Submodule.sub_mem _ h_t_sub h_sum_mem, by simp only [SetLike.mem_coe, LinearMap.mem_ker, map_sub, hfv, h_val_nonzero_2, sub_self]⟩
    rw [← orthogonal_bracket_yields_scalar] at hmem
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).1 hmem
    have frame_derivative_formula : v = ∑ i, c i • e i + ∑ j, a j • e' j := by rw [hc, sub_add_cancel]
    rw [frame_derivative_formula, valuation_of_split_sum h_witness_3, hnorm]
    exact le_sup_right
  refine ⟨⟨s, fun j => f (e' j), h_deformation, fun a => ?_⟩, fun y hy => ?_⟩
  · obtain ⟨-, -, h1, h2⟩ := v_le_bound_expr a
    rw [← h1, h2]
  · rw [← h_deformation] at hy
    obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).1 hy
    obtain ⟨hW', hf, h1, -⟩ := v_le_bound_expr a
    exact ⟨_, hW', hf, h1⟩

end bounded_height_framework.reduced_basis_valuation
