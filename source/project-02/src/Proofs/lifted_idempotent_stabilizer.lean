module

public import Proofs.quotient_submodule_map
public import Proofs.quantum_group_graded_data

@[expose] public section

noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open matroid_structure_entropy_decomposition_determinant_2 matrix_step_filtration_foundations Matrix
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} {O : M.Sub Unit}

namespace orthogonal_decomposition_probabilistic_independence_bounds
variable (G : orthogonal_decomposition_probabilistic_independence_bounds M) (h : ∀ i, Stab (G.π i) O)

def derivation_quotient_rule_derivation_quotient_extension : orthogonal_decomposition_probabilistic_independence_bounds (matrix_step_filtration_foundations.max_abs_value ⊤ O le_top) where
  π i := alg_equiv O ⟨G.π i, h i⟩
  idem i := by rw [← map_mul]; exact congrArg _ (Subtype.ext (G.idem i))
  greedy_orthogonal_outside i j hij := by rw [← map_mul, ← map_zero (alg_equiv O)]; exact congrArg _ (Subtype.ext (G.greedy_orthogonal_outside i j hij))
  total := by simp only [alg_equiv_ker, ← map_iSup_probabilistic_independence_bounds, G.total, map_a_is_top]
  sq := G.sq.of_nonneg_of_le (fun _ => mul_nonneg (sq_nonneg _) (finite_strict_complete_distance.log_nonneg_le_one _)) fun i =>
    mul_le_mul_of_nonneg_left (by rw [alg_equiv_ker]; exact map_card_le _) (sq_nonneg _)

theorem lifted_pi_component (i : ℤ) : (G.derivation_quotient_rule_derivation_quotient_extension h).π i = alg_equiv O ⟨G.π i, h i⟩ := rfl

theorem lifted_component_filtration_shift_and_stabilization_2 (i : ℤ) : (G.derivation_quotient_rule_derivation_quotient_extension h).upper_tail_sup i = residue_map_abbrev ⊤ O le_top Unit (G.upper_tail_sup i) := by
  simp only [upper_tail_sup, lifted_pi_component, alg_equiv_ker, map_iSup_probabilistic_independence_bounds]

theorem lifted_component_filtration_shift_and_stabilization_3 (i : ℤ) : (G.derivation_quotient_rule_derivation_quotient_extension h).lower_tail_sup i = residue_map_abbrev ⊤ O le_top Unit (G.lower_tail_sup i) := by
  simp only [lower_tail_sup, lifted_pi_component, alg_equiv_ker, map_iSup_probabilistic_independence_bounds]

theorem stab_embedding_commutes (φ : ℤ → K) (hφ : Stab (G.snd_via_image φ) O) : alg_equiv O ⟨G.snd_via_image φ, hφ⟩ = (G.derivation_quotient_rule_derivation_quotient_extension h).snd_via_image φ := by
  refine (G.derivation_quotient_rule_derivation_quotient_extension h).right_cancellation_2 fun i => ?_
  rw [lift_right_action, lifted_pi_component, ← map_mul, ← map_smul]
  exact congrArg _ (Subtype.ext (G.lift_right_action φ i))

theorem lifted_property {n : ℕ} (h₁ : G.upper_tail_sup n ≤ O) (h₂ : G.lower_tail_sup (-n) ≤ O) : (G.derivation_quotient_rule_derivation_quotient_extension h).specialized_witness_weighted_valuation_3 n := by
  rintro i (hi | hi)
  · exact alg_equiv_eq_zero_of_ker_le_O ((G.pi_le_stab_sup (s := Set.Iio _) hi).trans h₂)
  · exact alg_equiv_eq_zero_of_ker_le_O ((G.pi_le_stab_sup (s := Set.Ici _) hi).trans h₁)
end orthogonal_decomposition_probabilistic_independence_bounds

namespace graded_ring_structure_probabilistic_independence_bounds
variable {S : graded_ring_structure_probabilistic_independence_bounds M} {T : M.Sub Unit}

theorem filter_structure_shift_lift_convexity.stabilizer_of_unit_action (h : S.filter_structure_shift_lift_convexity T) (α : K) : Stab (S.u α) T := S.positive_sign_instance.stab_u h.1 (fun l => (h.2 l).1) α

theorem filter_structure_shift_lift_convexity.stab_v_implies_stab_Sv (h : S.filter_structure_shift_lift_convexity T) (β : K) : Stab (S.v β) T := S.negative_sign_instance.stab_u h.1 (fun l => (h.2 l).2) β

def derivation_quotient_rule_derivation_quotient_extension (S : graded_ring_structure_probabilistic_independence_bounds M) (h : S.filter_structure_shift_lift_convexity O) : graded_ring_structure_probabilistic_independence_bounds (matrix_step_filtration_foundations.max_abs_value ⊤ O le_top) where
  toorthogonal_decomposition_probabilistic_independence_bounds := S.toorthogonal_decomposition_probabilistic_independence_bounds.derivation_quotient_rule_derivation_quotient_extension h.1
  U l := alg_equiv O ⟨S.U l, (h.2 l).1⟩
  V l := alg_equiv O ⟨S.V l, (h.2 l).2⟩
  u α := alg_equiv O ⟨S.u α, h.stabilizer_of_unit_action α⟩
  v β := alg_equiv O ⟨S.v β, h.stab_v_implies_stab_Sv β⟩
  U_zero := (congrArg _ (Subtype.ext S.U_zero)).trans (map_one _)
  V_at_zero_is_zero_cone_energy_and_norm_expansion := (congrArg _ (Subtype.ext S.V_at_zero_is_zero_cone_energy_and_norm_expansion)).trans (map_one _)
  natDegree_le_bound i l := by
    simp only [orthogonal_decomposition_probabilistic_independence_bounds.lifted_pi_component, ← map_mul]
    exact congrArg _ (Subtype.ext (S.natDegree_le_bound i l))
  pi_commute i l := by
    simp only [orthogonal_decomposition_probabilistic_independence_bounds.lifted_pi_component, ← map_mul]
    exact congrArg _ (Subtype.ext (S.pi_commute i l))
  pi_mul_u_pi α i l := by
    simp only [orthogonal_decomposition_probabilistic_independence_bounds.lifted_pi_component, ← map_mul, ← map_smul]
    exact congrArg _ (Subtype.ext (S.pi_mul_u_pi α i l))
  update_preserves_domain α i j hij := by
    simp only [orthogonal_decomposition_probabilistic_independence_bounds.lifted_pi_component, ← map_mul]
    exact (congrArg _ (Subtype.ext (S.update_preserves_domain α i j hij))).trans (map_zero _)
  pi_mul_v_pi_eq β i l := by
    simp only [orthogonal_decomposition_probabilistic_independence_bounds.lifted_pi_component, ← map_mul, ← map_smul]
    exact congrArg _ (Subtype.ext (S.pi_mul_v_pi_eq β i l))
  h_cross_term_zero β i j hij := by
    simp only [orthogonal_decomposition_probabilistic_independence_bounds.lifted_pi_component, ← map_mul]
    exact (congrArg _ (Subtype.ext (S.h_cross_term_zero β i j hij))).trans (map_zero _)
  unit_val_mul α β := (congrArg _ (Subtype.ext (S.unit_val_mul α β))).trans (map_mul _ _ _)
  additive_2 α β := (congrArg _ (Subtype.ext (S.additive_2 α β))).trans (map_mul _ _ _)
  join i := by
    rw [orthogonal_decomposition_probabilistic_independence_bounds.lifted_component_filtration_shift_and_stabilization_2, orthogonal_decomposition_probabilistic_independence_bounds.lifted_component_filtration_shift_and_stabilization_3, alg_equiv_comap_submodule, alg_equiv_comap_submodule]
    exact congrArg _ (S.join i)

theorem filter_structure_shift_lift_convexity.derivation_quotient_rule_derivation_quotient_extension (h : S.filter_structure_shift_lift_convexity O) (hT : S.filter_structure_shift_lift_convexity T) : (S.derivation_quotient_rule_derivation_quotient_extension h).filter_structure_shift_lift_convexity (residue_map_abbrev ⊤ O le_top Unit T) :=
  ⟨fun i => Stab.map_stab (hT.1 i), fun l => ⟨Stab.map_stab (hT.2 l).1, Stab.map_stab (hT.2 l).2⟩⟩
end graded_ring_structure_probabilistic_independence_bounds

namespace sl2_compatible_structure
variable (S : sl2_compatible_structure M) (h : S.filter_structure_shift_lift_convexity O) (hρ : ∀ g, Stab (S.ρ g).1 O)

def special_linear_group_to_units_homomorphism : SpecialLinearGroup (Fin 2) K →* stab_subalgebra O :=
  ((Units.coeHom _).comp S.ρ).codRestrict (stab_subalgebra O) hρ

def derivation_quotient_rule_derivation_quotient_extension : sl2_compatible_structure (matrix_step_filtration_foundations.max_abs_value ⊤ O le_top) where
  tograded_ring_structure_probabilistic_independence_bounds := S.tograded_ring_structure_probabilistic_independence_bounds.derivation_quotient_rule_derivation_quotient_extension h
  ρ := ((alg_equiv O).toRingHom.toMonoidHom.comp (S.special_linear_group_to_units_homomorphism hρ)).toHomUnits
  h_rho_lower_tri α := congrArg (alg_equiv O) (Subtype.ext (S.h_rho_lower_tri α))
  upper_unipotent_action_eq β := congrArg (alg_equiv O) (Subtype.ext (S.upper_unipotent_action_eq β))
  diag_unit_action t := (congrArg (alg_equiv O) (Subtype.ext (S.diag_unit_action t))).trans
    (S.toorthogonal_decomposition_probabilistic_independence_bounds.stab_embedding_commutes h.1 _ (S.diag_unit_action t ▸ hρ (diagonal_unit t)))

theorem restrict_commutes_with_map (s : OnePoint K) : (S.derivation_quotient_rule_derivation_quotient_extension h hρ).one_point_to_flag s = step_projection ⊤ O le_top (S.one_point_to_flag s) := by
  refine step_function_structure_entropy_decomposition_determinant.ext (funext fun a => ?_)
  rw [one_point_to_flag, unit_action_step_eq_mul, step_projection, step_function_props.smul_step_commutes, one_point_to_flag, unit_action_step_eq_mul]
  exact (congrArg _ (S.toorthogonal_decomposition_probabilistic_independence_bounds.lifted_component_filtration_shift_and_stabilization_2 h.1 _)).trans (alg_equiv_comap_submodule (S.special_linear_group_to_units_homomorphism hρ (one_point_to_sl2 s)) _)
end sl2_compatible_structure
end entropy_decomposition_determinant.probabilistic_independence_bounds
