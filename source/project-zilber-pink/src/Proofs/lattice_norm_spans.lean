module

public import Proofs.level_set_submodule
public import Proofs.finitely_generated_submodule

@[expose] public section

set_option linter.unusedSectionVars false
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.lattice_absorption_coefficients
open entropy_decomposition_determinant.probabilistic_independence_bounds

section Lattice
variable {α : Type*} [Lattice α] [BoundedOrder α] [IsModularLattice α] {A A' : α} (c : IsCompl A A')
  (B : α)
include c

theorem lattice_absorption_join : ((B ⊔ A) ⊓ A' ⊔ B ⊓ A) ⊔ A = B ⊔ A := by
  rw [sup_assoc, sup_eq_right.2 (inf_le_right : B ⊓ A ≤ A), inf_sup_assoc_of_le _ le_sup_right,
    c.symm.sup_eq_top, inf_top_eq]

theorem lattice_absorption_law : ((B ⊔ A) ⊓ A' ⊔ B ⊓ A) ⊓ A = B ⊓ A := by
  rw [sup_comm, sup_inf_assoc_of_le _ inf_le_right, inf_assoc, inf_comm A', c.inf_eq_bot,
    inf_bot_eq, sup_bot_eq]
end Lattice

variable {p m : ℕ} [Fact p.Prime] {N N' : theta_function_properties_trace_identities_and_valuation_bounds p m} {a : ℕ}

theorem ideal_structure_zmod_prime_power {n : ℕ} (I : Ideal (ZMod (p ^ n))) :
    ∃ i ≤ n, I = .span {(p : ZMod (p ^ n)) ^ i} := by
  let f := Int.castRingHom (ZMod (p ^ n))
  obtain ⟨d, hd⟩ := IsPrincipalIdealRing.principal (I.comap f)
  have h0 : f ((p : ℤ) ^ n) = 0 := by
    rw [map_pow, map_natCast, ← Nat.cast_pow, ZMod.natCast_self]
  have hmem : (p : ℤ) ^ n ∈ I.comap f := Ideal.mem_comap.2 (by rw [h0]; exact I.zero_mem)
  rw [hd, Ideal.submodule_span_eq, Ideal.mem_span_singleton] at hmem
  obtain ⟨i, hi, e⟩ := (Nat.dvd_prime_pow (Fact.out : p.Prime)).1
    (by simpa [Int.natAbs_pow] using Int.natAbs_dvd_natAbs.2 hmem)
  refine ⟨i, hi, ?_⟩
  rw [← Ideal.map_comap_of_surjective f ZMod.intCast_surjective I, hd, Ideal.submodule_span_eq,
    Ideal.span_singleton_eq_span_singleton.2 (Int.associated_natAbs d), e, Ideal.map_span,
    Set.image_singleton]
  simp [f]

theorem norm_decomposition_exists {v : localization_at_prime_derivation_existence_localization p m} (h : N ≤ closure_transfer_across_spans v) : ∃ j ≤ m + 1, N = height_inv_real_le_two v j := by
  let f := LinearMap.toSpanSingleton (ZMod (p ^ (m + 1))) (localization_at_prime_derivation_existence_localization p m) v
  obtain ⟨i, hi, e⟩ := ideal_structure_zmod_prime_power (N.comap f)
  refine ⟨m + 1 - i, Nat.sub_le _ _, ?_⟩
  rw [← Submodule.map_comap_eq_self (f := f)
    (h.trans (LinearMap.span_singleton_eq_range _ _ v).le), e, ← Ideal.submodule_span_eq, height_inv_real_le_two,
    Nat.sub_sub_self hi, Submodule.map_span, Set.image_singleton]
  simp [f]

theorem norm_upper_bound_lattice_absorption_coefficients (v : localization_at_prime_derivation_existence_localization p m) (j : ℕ) : height_inv_real_le_two v j ≤ closure_transfer_across_spans v :=
  (Submodule.span_singleton_le_iff_mem _ _).2
    (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))

theorem trunc_zero_one_disjoint {g : transfer_structure_congruence p m} {l : ℕ} (h : N ≤ hyp g l) (j : ℕ) :
    Disjoint N (height_inv_real_le_two (probabilistic_independence_bounds.apply_group_element_at_index g l) j) :=
  (isCompl_span_singleton_hyp g l).symm.disjoint.mono h (norm_upper_bound_lattice_absorption_coefficients _ j)

theorem cross_index_norm_bound (g : transfer_structure_congruence p m) {l l' : ℕ} (h : l' ≠ l) : closure_transfer_across_spans (probabilistic_independence_bounds.apply_group_element_at_index g l') ≤ hyp g l :=
  (Submodule.span_singleton_le_iff_mem _ _).2 (Submodule.subset_span ⟨l', h, rfl⟩)

theorem compl_pair_from_nat (a : ℕ) : IsCompl (closure_transfer_across_spans (single_finsupp_probabilistic_independence_bounds a) : theta_function_properties_trace_identities_and_valuation_bounds p m) (hyp 1 a) := isCompl_span_singleton_hyp 1 a

theorem map_decomposition_formula (B : theta_function_properties_trace_identities_and_valuation_bounds p m) (a : ℕ) : B.map (existence_of_commuting_projection a) = (B ⊔ closure_transfer_across_spans (single_finsupp_probabilistic_independence_bounds a)) ⊓ hyp 1 a := by
  have hp (v : localization_at_prime_derivation_existence_localization p m) : existence_of_commuting_projection a v = v - v a • single_finsupp_probabilistic_independence_bounds a := by simp [existence_of_commuting_projection]
  ext w
  simp only [Submodule.mem_map, Submodule.mem_inf, Submodule.mem_sup,
    Submodule.mem_span_singleton, hyp_one_iff_vanishes, hp]
  refine ⟨?_, fun ⟨⟨b, hb, _, ⟨c, e⟩, hw⟩, h0⟩ => ⟨b, hb, ?_⟩⟩
  · rintro ⟨b, hb, rfl⟩
    exact ⟨⟨b, hb, _, ⟨-b a, rfl⟩, by simp [sub_eq_add_neg]⟩, by simp⟩
  · subst e hw
    simp at h0
    simp [eq_neg_of_add_eq_zero_right h0, sub_eq_add_neg]

theorem finsupp_single_coprime_condition (h : N ≤ hyp 1 a) (h' : N' ≤ closure_transfer_across_spans (single_finsupp_probabilistic_independence_bounds a)) (c : ℤ) :
    diophantine_approximation_main_3 (Finsupp.single a c) (N ⊔ N') := by
  refine le_antisymm (sup_le (fun v boolean_component_weight => ?_) fun v boolean_component_weight => ?_) (iSup_le fun _ => inf_le_left)
  · exact Submodule.mem_iSup_of_mem 0 ⟨Submodule.mem_sup_left boolean_component_weight, (Finsupp.mem_supported' _ _).2
      fun x hx => (Finsupp.single_apply_ne_zero.1 hx).1 ▸ hyp_one_iff_vanishes.1 (h boolean_component_weight)⟩
  · exact Submodule.mem_iSup_of_mem c ⟨Submodule.mem_sup_right boolean_component_weight,
      (Submodule.span_singleton_le_iff_mem _ _).2
        (Finsupp.single_mem_supported _ _ (by simp)) (h' boolean_component_weight)⟩

theorem coprimality_at_distinct_index {l : ℕ} (h : l ≠ a) :
    condition_at_index 1 a (closure_transfer_across_spans (single_finsupp_probabilistic_independence_bounds l) : theta_function_properties_trace_identities_and_valuation_bounds p m) ∧ condition_at_index 1 a (hyp 1 l : theta_function_properties_trace_identities_and_valuation_bounds p m) :=
  ⟨.inl ⟨Submodule.fg_span_singleton _, cross_index_norm_bound 1 h⟩,
    .inr ⟨hyp_satisfies_property 1 l, Submodule.subset_span ⟨a, h.symm, rfl⟩⟩⟩

end entropy_decomposition_determinant.module_map_teichmuller.lattice_absorption_coefficients
