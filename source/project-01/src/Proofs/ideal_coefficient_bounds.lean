module

public import Proofs.elementary_row_level_set
public import Proofs.finitely_gen_submodule

@[expose] public section

set_option linter.unusedSectionVars false
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.lattice_absorption_coefficients
open entropy_decomposition_determinant.probabilistic_independence_bounds

section Lattice
variable {α : Type*} [Lattice α] [BoundedOrder α] [IsModularLattice α] {A A' : α} (c : IsCompl A A') (B : α)
include c

theorem lattice_absorption_join : ((B ⊔ A) ⊓ A' ⊔ B ⊓ A) ⊔ A = B ⊔ A := by
  rw [sup_assoc, sup_eq_right.2 (inf_le_right : B ⊓ A ≤ A), inf_sup_assoc_of_le _ le_sup_right,
    c.symm.sup_eq_top, inf_top_eq]

theorem lattice_absorption_meet : ((B ⊔ A) ⊓ A' ⊔ B ⊓ A) ⊓ A = B ⊓ A := by
  rw [sup_comm, sup_inf_assoc_of_le _ inf_le_right, inf_assoc, c.symm.inf_eq_bot, inf_bot_eq, sup_bot_eq]
end Lattice

variable {p m : ℕ} [Fact p.Prime] {N N' : cost_structure p m} {a : ℕ}

theorem ideal_in_zmod_pow_is_principal {n : ℕ} (I : Ideal (ZMod (p ^ n))) : ∃ i ≤ n, I = .span {(p : ZMod (p ^ n)) ^ i} := by
  have mvpoly_eq_sum_monomials_from_support : Function.Surjective (Int.castRingHom (ZMod (p ^ n))) := ZMod.ringHom_surjective _
  obtain ⟨d, hd⟩ := (IsPrincipalIdealRing.principal (I.comap (Int.castRingHom (ZMod (p ^ n))))).principal
  have dvd : d ∣ (p : ℤ) ^ n := by
    rw [← Ideal.mem_span_singleton, ← Ideal.submodule_span_eq, ← hd, Ideal.mem_comap, ← Nat.cast_pow, map_natCast,
      ZMod.natCast_self]
    exact I.zero_mem
  obtain ⟨i, hi, assoc⟩ := (dvd_prime_pow (Nat.prime_iff_prime_int.1 Fact.out) n).1 dvd
  refine ⟨i, hi, ?_⟩
  rw [← I.map_comap_of_surjective _ mvpoly_eq_sum_monomials_from_support, hd, Ideal.submodule_span_eq, Ideal.span_singleton_eq_span_singleton.2 assoc,
    Ideal.map_span, Set.image_singleton, map_pow, map_natCast]

theorem nat_represented_by_coefficient {v : localization_at_prime_derivation_existence_localization p m} (h : N ≤ card_product_bound_T v) : ∃ j ≤ m + 1, N = linear_form_shift v j := by
  obtain ⟨i, hi, e⟩ := ideal_in_zmod_pow_is_principal (N.comap (LinearMap.toSpanSingleton _ _ v))
  refine ⟨m + 1 - i, Nat.sub_le _ _, ?_⟩
  rw [← Submodule.map_comap_eq_self (h.trans (LinearMap.span_singleton_eq_range _ _ v).le), e, linear_form_shift,
    Nat.sub_sub_self hi, ← Ideal.submodule_span_eq, Submodule.map_span, Set.image_singleton]
  rfl

theorem coeff_bounded_by_max (v : localization_at_prime_derivation_existence_localization p m) (j : ℕ) : linear_form_shift v j ≤ card_product_bound_T v :=
  (Submodule.span_singleton_le_iff_mem _ _).2 (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v))

theorem basis_zero_one_disjoint {g : transfer_structure_congruence p m} {l : ℕ} (h : N ≤ hyp g l) (j : ℕ) : Disjoint N (linear_form_shift (probabilistic_independence_bounds.adjugate_matrix_from_b g l) j) :=
  (span_compl_hyp g l).disjoint.symm.mono h (coeff_bounded_by_max _ j)

theorem cross_coefficient_bound (g : transfer_structure_congruence p m) {l l' : ℕ} (h : l' ≠ l) : card_product_bound_T (probabilistic_independence_bounds.adjugate_matrix_from_b g l') ≤ hyp g l :=
  Submodule.span_mono (Set.singleton_subset_iff.2 ⟨l', h, rfl⟩)

theorem compl_pair_from_nat (a : ℕ) : IsCompl (card_product_bound_T (single_finsupp_probabilistic_independence_bounds a) : cost_structure p m) (hyp 1 a) := span_compl_hyp 1 a

theorem map_decomposition_lattice_absorption_coefficients (B : cost_structure p m) (a : ℕ) : B.map (proj_comp_distrib a) = (B ⊔ card_product_bound_T (single_finsupp_probabilistic_independence_bounds a)) ⊓ hyp 1 a := by
  have h_frobenius_complement : ∀ v : localization_at_prime_derivation_existence_localization p m, proj_comp_distrib a v = v - v a • single_finsupp_probabilistic_independence_bounds a := fun v => by simp [proj_comp_distrib]
  have line : ∀ r : ZMod (p ^ (m + 1)), r • single_finsupp_probabilistic_independence_bounds a ∈ (card_product_bound_T (single_finsupp_probabilistic_independence_bounds a) : cost_structure p m) :=
    fun r => Submodule.smul_mem _ r (Submodule.mem_span_singleton_self _)
  ext w
  rw [Submodule.mem_map, Submodule.mem_inf, hyperbolic_fixed_point]
  constructor
  · rintro ⟨v, ratio_le_sum_cross, rfl⟩
    rw [h_frobenius_complement]
    exact ⟨Submodule.sub_mem _ (Submodule.mem_sup_left ratio_le_sum_cross) (Submodule.mem_sup_right (line _)), by simp⟩
  · rintro ⟨hw, h0⟩
    obtain ⟨v, ratio_le_sum_cross, z, hz, rfl⟩ := Submodule.mem_sup.1 hw
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hz
    have hr : r = -v a := eq_neg_of_add_eq_zero_right (by simpa using h0)
    exact ⟨v, ratio_le_sum_cross, by rw [h_frobenius_complement, hr, neg_smul, sub_eq_add_neg]⟩

theorem finsupp_single_bound (h : N ≤ hyp 1 a) (h' : N' ≤ card_product_bound_T (single_finsupp_probabilistic_independence_bounds a)) (c : ℤ) : diophantine_approximation_main_2 (Finsupp.single a c) (N ⊔ N') := by
  refine le_antisymm (sup_le ?_ ?_) (iSup_le fun _ => inf_le_left)
  · refine le_iSup_of_le 0 (le_inf le_sup_left fun v ratio_le_sum_cross => ?_)
    refine (Finsupp.mem_supported' _ _).2 fun l hl => ?_
    obtain rfl : l = a := by_contra fun ne => hl (Finsupp.single_eq_of_ne ne)
    exact hyperbolic_fixed_point.1 (h ratio_le_sum_cross)
  · refine le_iSup_of_le c (le_inf le_sup_right (h'.trans ((Submodule.span_singleton_le_iff_mem _ _).2 ?_)))
    exact Finsupp.single_mem_supported _ _ Finsupp.single_eq_same

theorem orthogonality_condition_lattice_absorption_coefficients {l : ℕ} (h : l ≠ a) : condition_at_index 1 a (card_product_bound_T (single_finsupp_probabilistic_independence_bounds l) : cost_structure p m) ∧ condition_at_index 1 a (hyp 1 l : cost_structure p m) :=
  ⟨.inl ⟨Submodule.fg_span_singleton _, cross_coefficient_bound 1 h⟩, .inr ⟨hyp_preserves_fg 1 l, Submodule.subset_span ⟨a, h.symm, rfl⟩⟩⟩

end entropy_decomposition_determinant.module_map_teichmuller.lattice_absorption_coefficients
