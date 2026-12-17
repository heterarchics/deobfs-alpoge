import Proofs.p_adic_congruence_approx
import Proofs.bounded_field_degree_2
import Proofs.p_adic_condition_levels
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [fast_growing_bounds_algebraic.bounded_field_degree_framework.sc_extended_class]
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.isderm_structure
open Matrix data_bundle_almost_complex_lattice_automorphic
open frobenius_lift_framework (OpSubgroupStructure Eqv map_int_to_rat is_clearable_by_scaling)
variable {p n m N N' M : ℕ} {a b : sq_matrix n (contraction_like_map p)} {q : primes_neq_p p} {r : ℝ}
variable {g u x y : U n p}
theorem group_theoretic_result (grp : unit_group_and_sato_tate_property_p_adic_valuation_galois_2) (red : equivalence_relation_and_approximation) (rat : galois_module_property) (leaf_2 : loc_global_hypotheses) : condition_level_15_submonoid_cardinality := fun D C g ite_choice => by
  obtain ⟨c1, -, grp⟩ := grp D C g ite_choice
  obtain ⟨c2, -, red⟩ := red D C g ite_choice
  obtain ⟨abs_le_one_cases, -, rat⟩ := rat D C g ite_choice
  refine ⟨c1 + c2 + abs_le_one_cases + g.s.N * g.s.N + 2, by omega, fun p hp e eg hc P b γ S N bs h => ?_⟩
  have ga := (grp p e eg (by omega)).2.1
  have fr := (red p e eg (by omega)).1
  obtain ⟨-, r1, r2⟩ := rat p e eg (by omega) P b γ bs
  subst eg
  obtain ⟨-, ⟨_, -, -, -, -, _, _, ⟨-, ok, -⟩, -⟩, -⟩ := bs
  choose J left_kernel_of_one_minus_eps using fun η : S => r2 η (h η η.2).1 (h η η.2).2.1
  have delta_x_expansion_sum := fun η η' => (r1 _ _ (left_kernel_of_one_minus_eps η)).1 _ _ (left_kernel_of_one_minus_eps η')
  have delta_eq_difference := fun η : S => (r1 _ _ (left_kernel_of_one_minus_eps η)).2 (h η η.2).2.2.1
  have h_main_implication : ∀ η η', J (η * η') = J η * J η' := fun η η' => ((r1 _ _ (left_kernel_of_one_minus_eps _)).1 _ _ (delta_x_expansion_sum η η').1).2.1 rfl
  let φ : S →* sq_matrix e.s.N e.K := ⟨⟨J, by
    have := (inverse_in_group e.hH.1 (delta_eq_difference 1).1).2.1
    rw [← Matrix.mul_one (J 1), ← this, ← Matrix.mul_assoc, ← h_main_implication, one_mul]⟩, h_main_implication⟩
  have o : ∀ η : S, ∃ m, η ^ (m + 1) = 1 := fun η => by
    obtain ⟨u, hu⟩ := (h η η.2).2.2.2.2.1
    have k := fun j => h _ (S.pow_mem η.2 j)
    simp only [← hu, ← Units.val_pow_eq_pow_val] at k
    obtain ⟨m, a, b⟩ := exp hp.out (fun j => (k j).2.2.2) three_pos
    refine ⟨m, Subtype.ext ?_⟩
    rw [SubmonoidClass.coe_pow, ← hu, ← Units.val_pow_eq_pow_val]
    exact (fr P ok).2.2.2 _ ⟨ga (k _).1, a, unit_criterion_iff.2 fun q => coe_units_inv (u ^ (m + 1)) ▸ (equiv_iff_valuation.1 b q).integral_of_close_and_integral (nat_le_pow_T q 3) rho_identity_quotient_lift_trivial⟩ (k _).2.1
  have i : ∀ η, e.I (φ η) := fun η => algebraic_group_decomposition.G_entries_in_A (e.iterate_R_ge_two (by omega)) (delta_eq_difference η).1
  obtain ⟨f, hf⟩ := e.zmod_char_group_homomorphism e.s.N
  refine (Function.Embedding.encard_le (t := Set.univ) ⟨fun η => ⟨f (φ η), trivial⟩, fun η η' k => ?_⟩).trans ?_
  · obtain ⟨m, hm⟩ := o η
    obtain ⟨m', hm'⟩ := o (η ^ m * η')
    have := root_of_unity_is_one_block_matrix_adjugate_and_integrality leaf_2 e.toLoc (by omega) (i (η ^ m * η')) (by
      rw [← map_one φ, ← hm, pow_succ, map_mul, map_mul, ← Matrix.mul_sub]
      exact .mul (i _) (hf _ _ (i _) (i _) (delta_eq_difference _).2.1 (delta_eq_difference _).2.1 (congrArg Subtype.val k).symm)) m'.succ_ne_zero
      (by rw [← map_pow, hm', map_one])
    replace this : η ^ m * η' = 1 := Subtype.ext ((delta_x_expansion_sum _ 1).2.2 (this.trans (map_one φ).symm))
    exact (show η = η' by rw [← mul_one η, ← this, ← mul_assoc, ← pow_succ', hm, one_mul])
  · rw [Set.encard_univ, ENat.card_eq_coe_fintype_card, ← Nat.cast_pow, Nat.cast_le]
    simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_prod]
    exact Nat.pow_le_pow_right hp.out.pos (by omega)
end almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.isderm_structure
