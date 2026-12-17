import Mathlib
import Proofs.congruence_norm_subgroups
import Proofs.cyclotomic_quotient_cardinality
import Proofs.exact_sequence_invariants
import Proofs.finite_group_cardinality
import Proofs.galois_unit_homomorphism
import Proofs.permutation_action_invariants
import Proofs.galois_prime_decomposition
import Proofs.height_one_valuation
import Proofs.unit_quotient_reduction_hom

namespace invariant_function_structure

namespace artin_l_frobenius

namespace congruence_subgroups_units

namespace modular_action_structure

open scoped TensorProduct

open NumberField NumberField.InfinitePlace

open invariant_function_structure.artin_l_frobenius.shift_operator_exact_sequences

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]

private lemma induced_endomorphism_power_agrees {B : Type*} [AddCommGroup B] (ψ : AddMonoid.End B)
    (H : AddSubgroup B) (h : ∀ x ∈ H, ψ x ∈ H) (n : ℕ) (a : H) :
    (((invariant_function_structure.artin_l_frobenius.congruence_subgroups_units.galois_divisor_group.restrict_endomorphism_to_subgroup_galois_divisor_group ψ H h) ^ n) a : B) = (ψ ^ n) a := by
  induction n generalizing a with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ, pow_succ]
    show (((invariant_function_structure.artin_l_frobenius.congruence_subgroups_units.galois_divisor_group.restrict_endomorphism_to_subgroup_galois_divisor_group ψ H h) ^ m)
      (invariant_function_structure.artin_l_frobenius.congruence_subgroups_units.galois_divisor_group.restrict_endomorphism_to_subgroup_galois_divisor_group ψ H h a) : B) = (ψ ^ m) (ψ a)
    rw [ih]
    rfl

theorem galois_quotient_order_formula (σ : Gal(M/K)) (hσ : ∀ τ : Gal(M/K), τ ∈ Subgroup.zpowers σ)
    (p : Ideal (𝓞 K)) (hp : p.IsMaximal) (W : Subgroup Mˣ)
    (range_subset_w : ∀ w ∈ W, Units.map (σ : M →* M) w ∈ W)
    (h_w_nonneg_2 : ∀ Q : Ideal (𝓞 M), Q.IsMaximal → Q.under (𝓞 K) = p → W ≤ congruence_unit_subgroup M Q 0)
    (monic_mapped : ∃ k : ℕ,
      (⨅ (Q : Ideal (𝓞 M)) (_ : Q.IsMaximal ∧ Q.under (𝓞 K) = p), congruence_unit_subgroup M Q k) ≤ W) :
    finite_kernel_image_at_n (comm_group_hom_to_additive_end (QuotientGroup.map W W (Units.map (σ : M →* M)) fun w hw => range_subset_w w hw))
        (orderOf σ) ∧
      rational_cardinality_ratio (comm_group_hom_to_additive_end (QuotientGroup.map W W (Units.map (σ : M →* M)) fun w hw => range_subset_w w hw))
        (orderOf σ) = ((orderOf σ / fiber_cardinality_over_ideal K M p : ℕ) : ℚ) := by
  obtain ⟨π, hπ, h_pi_pow_ne_zero, pred_trace, hfin, pow_g_plus_one_pos, h_consequence⟩ := valuation_at_height_one_2.decomposition_of_primes_via_galois_action σ hσ p hp
  obtain ⟨φ, phi_comp_i_eq_s, h_phi_trans, h_phi_nonzero⟩ := valuation_at_height_one_2.galois_unit_surjection_onto_fiber σ p hp π hπ
  obtain ⟨k, hk⟩ := monic_mapped
  set n := orderOf σ with n_def_2
  have hn : 0 < n := orderOf_pos σ
  set h_shift_result_5 : Mˣ ⧸ W →* Mˣ ⧸ W := QuotientGroup.map W W (Units.map (σ : M →* M)) fun w hw => range_subset_w w hw
    with q_map_sigma_eq
  have h_phi_sum_decomp : W ≤ φ.ker := by
    intro w hw
    rw [MonoidHom.mem_ker, h_phi_trans]
    intro Q
    exact h_w_nonneg_2 Q.1 Q.2.1 Q.2.2 hw
  set L : Mˣ ⧸ W →* Multiplicative ({Q : Ideal (𝓞 M) // Q.IsMaximal ∧ Q.under (𝓞 K) = p} → ℤ) :=
    QuotientGroup.lift W φ h_phi_sum_decomp with hL
  let block_count_with_ceil : Additive (Mˣ ⧸ W) →+ ({Q : Ideal (𝓞 M) // Q.IsMaximal ∧ Q.under (𝓞 K) = p} → ℤ) :=
    { toFun := fun x => Multiplicative.toAdd (L (Additive.toMul x))
      map_zero' := by simp
      map_add' := fun x y => by simp }
  have hgB : ∀ x : Mˣ, block_count_with_ceil (Additive.ofMul (QuotientGroup.mk x)) = Multiplicative.toAdd (φ x) := by
    intro x
    rfl
  have sigma_b_ne_zero : ∀ x : Mˣ, comm_group_hom_to_additive_end h_shift_result_5 (Additive.ofMul (QuotientGroup.mk x)) =
      Additive.ofMul (QuotientGroup.mk (Units.map (σ : M →* M) x)) := fun x => rfl
  have tower_growth_result : ∀ (m : ℕ) (x : Mˣ), ((comm_group_hom_to_additive_end h_shift_result_5) ^ m) (Additive.ofMul (QuotientGroup.mk x)) =
      Additive.ofMul (QuotientGroup.mk (Units.map (((σ ^ m : Gal(M/K)) : M →* M)) x)) := by
    intro m
    induction m with
    | zero =>
      intro x
      have : Units.map (((σ ^ 0 : Gal(M/K)) : M →* M)) x = x := by
        ext
        simp
      rw [this]
      rfl
    | succ m ih =>
      intro x
      rw [pow_succ]
      show ((comm_group_hom_to_additive_end h_shift_result_5) ^ m) (comm_group_hom_to_additive_end h_shift_result_5 (Additive.ofMul (QuotientGroup.mk x))) = _
      rw [sigma_b_ne_zero, ih]
      congr 2
  have hB : (comm_group_hom_to_additive_end h_shift_result_5) ^ n = 1 := by
    ext b
    induction b using QuotientGroup.induction_on with
    | H x =>
      show ((comm_group_hom_to_additive_end h_shift_result_5) ^ n) (Additive.ofMul (QuotientGroup.mk x)) = Additive.ofMul (QuotientGroup.mk x)
      rw [tower_growth_result]
      congr 2
      ext
      simp [n_def_2, pow_orderOf_eq_one]
  have h_succ_embedding : ∀ b, block_count_with_ceil (comm_group_hom_to_additive_end h_shift_result_5 b) = invariant_function_structure.artin_l_frobenius.congruence_subgroups_units.galois_divisor_group.permutation_action_on_functions π (block_count_with_ceil b) := by
    intro b
    induction b using QuotientGroup.induction_on with
    | H x =>
      show block_count_with_ceil (comm_group_hom_to_additive_end h_shift_result_5 (Additive.ofMul (QuotientGroup.mk x))) =
        invariant_function_structure.artin_l_frobenius.congruence_subgroups_units.galois_divisor_group.permutation_action_on_functions π (block_count_with_ceil (Additive.ofMul (QuotientGroup.mk x)))
      rw [sigma_b_ne_zero, hgB, hgB, h_phi_nonzero]
      rfl
  set A : AddSubgroup (Additive (Mˣ ⧸ W)) := block_count_with_ceil.ker with set_a_def
  have h_nonzero : ∀ a ∈ A, comm_group_hom_to_additive_end h_shift_result_5 a ∈ A := by
    intro a ha
    rw [AddMonoidHom.mem_ker] at ha ⊢
    rw [h_succ_embedding, ha, map_zero]
  set σA := invariant_function_structure.artin_l_frobenius.congruence_subgroups_units.galois_divisor_group.restrict_endomorphism_to_subgroup_galois_divisor_group (comm_group_hom_to_additive_end h_shift_result_5) A h_nonzero with h_sigma_2
  have hA : σA ^ n = 1 := by
    refine AddMonoidHom.ext fun a => Subtype.ext ?_
    have h := induced_endomorphism_power_agrees (comm_group_hom_to_additive_end h_shift_result_5) A h_nonzero n a
    rw [hB] at h
    exact h
  have gen_set_finite : Finite A := by
    have := valuation_at_height_one_2.intersection_congruence_subgroups_finite_index (K := K) (M := M) p hp k
    let U := ⨅ (Q : Ideal (𝓞 M)) (_ : Q.IsMaximal ∧ Q.under (𝓞 K) = p), congruence_unit_subgroup M Q 0
    let V := ⨅ (Q : Ideal (𝓞 M)) (_ : Q.IsMaximal ∧ Q.under (𝓞 K) = p), congruence_unit_subgroup M Q k
    let combined_map_first_component : U →* Mˣ ⧸ W := (QuotientGroup.mk' W).comp U.subtype
    have hV : V.subgroupOf U ≤ combined_map_first_component.ker := by
      intro u hu
      rw [Subgroup.mem_subgroupOf] at hu
      rw [MonoidHom.mem_ker]
      exact (QuotientGroup.eq_one_iff _).mpr (hk hu)
    let combined_map_normalized_theta_component := QuotientGroup.lift (V.subgroupOf U) combined_map_first_component hV
    have hrange : (Additive.ofMul '' Set.range combined_map_normalized_theta_component).Finite := (Set.finite_range combined_map_normalized_theta_component).image _
    have hsub : (A : Set (Additive (Mˣ ⧸ W))) ⊆ Additive.ofMul '' Set.range combined_map_normalized_theta_component := by
      intro a ha
      induction a using QuotientGroup.induction_on with
      | H x =>
        have h0 : block_count_with_ceil (Additive.ofMul (QuotientGroup.mk x)) = 0 := AddMonoidHom.mem_ker.mp ha
        rw [hgB] at h0
        have h1 : φ x = 1 := h0
        have hx : x ∈ U := by
          rw [Subgroup.mem_iInf]
          intro Q
          rw [Subgroup.mem_iInf]
          intro hQ
          exact (h_phi_trans x).mp h1 ⟨Q, hQ⟩
        exact ⟨QuotientGroup.mk x, ⟨QuotientGroup.mk ⟨x, hx⟩, rfl⟩, rfl⟩
    exact (hrange.subset hsub).to_subtype
  have := gen_set_finite
  have := hfin
  have kernel_nonzero_2 : Nonempty {Q : Ideal (𝓞 M) // Q.IsMaximal ∧ Q.under (𝓞 K) = p} :=
    (Nat.card_pos_iff.mp pow_g_plus_one_pos).1
  have support_finite := invariant_function_structure.artin_l_frobenius.shift_operator_exact_sequences.finite_order_endomorphism_properties σA n hA
  have dg_deg_bot_eq := invariant_function_structure.artin_l_frobenius.congruence_subgroups_units.galois_divisor_group.permutation_determinant_formula π n hn h_pi_pow_ne_zero (fun _ => ())
    (fun _ => rfl) (fun _ => ⟨kernel_nonzero_2.some, rfl⟩) (fun x y _ => pred_trace x y)
  have hgsurj : Function.Surjective block_count_with_ceil := by
    intro v
    obtain ⟨x, hx⟩ := phi_comp_i_eq_s (Multiplicative.ofAdd v)
    exact ⟨Additive.ofMul (QuotientGroup.mk x), by rw [hgB, hx]; rfl⟩
  have h_flatness_2 : Function.Exact A.subtype block_count_with_ceil := by
    intro y
    constructor
    · intro h
      exact ⟨⟨y, h⟩, rfl⟩
    · rintro ⟨a, rfl⟩
      exact a.2
  have hex := (invariant_function_structure.artin_l_frobenius.shift_operator_exact_sequences.short_exact_sequence_invariant_product σA (comm_group_hom_to_additive_end h_shift_result_5) (invariant_function_structure.artin_l_frobenius.congruence_subgroups_units.galois_divisor_group.permutation_action_on_functions π)
    n A.subtype block_count_with_ceil Subtype.val_injective hgsurj h_flatness_2 (fun a => rfl) h_succ_embedding hA hB dg_deg_bot_eq.1).1
    support_finite.1 dg_deg_bot_eq.2.1
  refine ⟨hex.1, ?_⟩
  rw [hex.2, support_finite.2, dg_deg_bot_eq.2.2, one_mul, Fintype.prod_unique]
  have hc : Nat.card {x : {Q : Ideal (𝓞 M) // Q.IsMaximal ∧ Q.under (𝓞 K) = p} //
      (fun _ => ()) x = (default : Unit)} = fiber_cardinality_over_ideal K M p :=
    Nat.card_congr (Equiv.subtypeUnivEquiv (fun _ => rfl))
  rw [hc, Nat.cast_div h_consequence (by exact_mod_cast pow_g_plus_one_pos.ne')]

end modular_action_structure

end congruence_subgroups_units

end artin_l_frobenius

end invariant_function_structure
