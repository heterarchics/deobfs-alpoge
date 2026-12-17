import Proofs.bounded_set_implication_chain
import Proofs.q_power_monotonicity_2

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.sieve_parameter_context
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space bounded_height_framework.E.structure_lt_m bounded_height_framework.E.global_zeta_properties
open bounded_height_framework.G (partition_block seminorm_structure)

theorem prime_is_unit_mod_prime_pow_main_implication_chain_2 {P q : Nat.Primes} (h : P ≠ q) (n : ℕ) :
    IsUnit (((q : ℕ) : ZMod ((P : ℕ) ^ n))) := by
  refine (ZMod.isUnit_iff_coprime _ _).2 (Nat.Coprime.pow_right n ((Nat.coprime_primes q.2 P.2).2 ?_))
  exact fun e => h (Subtype.ext e.symm)

theorem prop_implication_chain_c_holds : prop_implication_chain_c_sieve_bilinear_intersection_axioms := by
  intro _ hframe A d n ι _ _ K dep τ a
  refine ⟨fun z s t b => ?_, fun U x hU => ?_⟩
  · intro P hP h_pow_bound_3 E hE h hh
    have hF := (hframe ((P : ℕ) ^ n) a.q a.algebraic_structure_data_centralizer_adjoin_approximation z E (prime_is_unit_mod_prime_pow_main_implication_chain_2 h_pow_bound_3 n)).1 hE
    obtain ⟨κ₁, l, hz⟩ := (K.S.exact P hP).zeta
    have hfix : (fun α => loc_action h (modified_evaluation_map a.q a.algebraic_structure_data_centralizer_adjoin_approximation z E α)) = modified_evaluation_map a.q a.algebraic_structure_data_centralizer_adjoin_approximation z E := by
      funext α
      rcases α with ⟨β, _ | _⟩
      · funext ω
        show loc_action h (E (β, false)) ω + ((z (G.partition_block.b_matrix_equality_from_gamma β) : ℤ) : ZMod ((P : ℕ) ^ n)) * loc_action h (E (β, true)) ω =
          E (β, false) ω + ((z (G.partition_block.b_matrix_equality_from_gamma β) : ℤ) : ZMod ((P : ℕ) ^ n)) * E (β, true) ω
        rw [hh, hh]
      · funext ω
        show ((a.q : ℕ) : ZMod ((P : ℕ) ^ n)) ^ a.algebraic_structure_data_centralizer_adjoin_approximation (G.partition_block.b_matrix_equality_from_gamma β) * loc_action h (E (β, true)) ω =
          ((a.q : ℕ) : ZMod ((P : ℕ) ^ n)) ^ a.algebraic_structure_data_centralizer_adjoin_approximation (G.partition_block.b_matrix_equality_from_gamma β) * E (β, true) ω
        rw [hh]
    show ((A.res P).act.hom h).app Unit ((K.S.ζ' P (modified_evaluation_map a.q a.algebraic_structure_data_centralizer_adjoin_approximation z E) (G.wt dep s t)).step b) =
      (K.S.ζ' P (modified_evaluation_map a.q a.algebraic_structure_data_centralizer_adjoin_approximation z E) (G.wt dep s t)).step b
    rw [← admissible_structure_entropy_decomposition_determinant.step_commutes_with_group_action_admissible_group_action, ← admissible_structure_entropy_decomposition_determinant.smul_eq_smul_def, hz.r_equivariance_under_sl2z _ _ h hF, hfix]
  · intro P hP h_pow_bound_3 E hE h hh
    induction x with
    | atom i => exact hU i P hP h_pow_bound_3 E hE h hh
    | sup x y ihx ihy =>
      show ((A.res P).act.hom h).app Unit (x.eval _ ⊔ y.eval _) = x.eval _ ⊔ y.eval _
      rw [matroid_structure_entropy_decomposition_determinant_4.Hom.hom_map_sup_hom_submodule_lattice_action_3, ihx, ihy]
    | inf x y ihx ihy =>
      show ((A.res P).act.hom h).app Unit (x.eval _ ⊓ y.eval _) = x.eval _ ⊓ y.eval _
      rw [matroid_structure_entropy_decomposition_determinant_4.Hom.hom_map_inf_hom_submodule_lattice_action_3, ihx, ihy]

end bounded_height_framework.E.sieve_parameter_context
