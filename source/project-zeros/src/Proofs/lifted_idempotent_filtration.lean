module
public import Proofs.quotient_module_projection
public import Proofs.quantum_group_sign_data

@[expose] public section

noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open matroid_structure_entropy_decomposition_determinant_4 matrix_step_filtration_foundations Matrix
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} {O : M.Sub Unit}

namespace orthogonal_decomposition_probabilistic_independence_bounds
variable (G : orthogonal_decomposition_probabilistic_independence_bounds M) (h : ∀ i, Stab (G.π i) O)

def restrict_structure_morphism : orthogonal_decomposition_probabilistic_independence_bounds (matrix_step_filtration_foundations.quotient_submodule ⊤ O le_top) where
  π i := alg_equiv O ⟨G.π i, h i⟩
  idem i := by rw [← map_mul]; exact congrArg _ (Subtype.ext (G.idem i))
  main_inequality_decay i j hij := by rw [← map_mul, ← map_zero (alg_equiv O)]; exact congrArg _ (Subtype.ext (G.main_inequality_decay i j hij))
  total := by simp only [valuation_of_eq_valuation_of_f, ← image_commutes_with_iSup, G.total, image_top_is_top]
  sq := G.sq.of_nonneg_of_le (fun _ => mul_nonneg (sq_nonneg _) (finite_strict_complete_distance.rank_nonneg_matrix_rank_submodule _)) fun i =>
    mul_le_mul_of_nonneg_left (by rw [valuation_of_eq_valuation_of_f]; exact dimension_nonincreasing _) (sq_nonneg _)

theorem lifted_pi_component (i : ℤ) : (G.restrict_structure_morphism h).π i = alg_equiv O ⟨G.π i, h i⟩ := rfl

theorem eq_top_unit_filtration_shift_and_stabilization_2 (i : ℤ) : (G.restrict_structure_morphism h).upper_tail_sup i = lift_to_power ⊤ O le_top Unit (G.upper_tail_sup i) := by
  show ⨆ l ≥ i, sub_of_unit (alg_equiv O ⟨G.π l, h l⟩) = lift_to_power ⊤ O le_top Unit (⨆ l ≥ i, sub_of_unit (G.π l))
  simp only [valuation_of_eq_valuation_of_f, image_commutes_with_iSup]

theorem eq_top_unit_filtration_shift_and_stabilization_3 (i : ℤ) : (G.restrict_structure_morphism h).lower_tail_sup i = lift_to_power ⊤ O le_top Unit (G.lower_tail_sup i) := by
  show ⨆ l < i, sub_of_unit (alg_equiv O ⟨G.π l, h l⟩) = lift_to_power ⊤ O le_top Unit (⨆ l < i, sub_of_unit (G.π l))
  simp only [valuation_of_eq_valuation_of_f, image_commutes_with_iSup]

theorem stab_mk_eq (φ : ℤ → K) (hφ : Stab (G.of_Over_pair φ) O) : alg_equiv O ⟨G.of_Over_pair φ, hφ⟩ = (G.restrict_structure_morphism h).of_Over_pair φ :=
  (G.restrict_structure_morphism h).right_cancellation_generators fun i => by
    rw [right_mul_pi_as_smul, lifted_pi_component, ← map_mul, ← map_smul]
    exact congrArg _ (Subtype.ext (G.right_mul_pi_as_smul φ i))

theorem of_le_conditions {n : ℕ} (h₁ : G.upper_tail_sup n ≤ O) (h₂ : G.lower_tail_sup (-n) ≤ O) : (G.restrict_structure_morphism h).pi_vanishes_outside_range_filtration_shift_and_stabilization n := fun i hi => by
  rw [lifted_pi_component]
  exact vanishes_when_valuation_bounded (hi.elim (fun hl => (G.pi_le hl).trans h₂) fun hg => (G.pi_le_upper_tail hg).trans h₁)
end orthogonal_decomposition_probabilistic_independence_bounds

namespace filtered_module_structure
variable {S : filtered_module_structure M} {T : M.Sub Unit}

theorem descent_target_property.stab_u_of (h : S.descent_target_property T) (α : K) : Stab (S.u α) T :=
  S.u_one_sign_condition.stab_u_alpha h.1 (fun l => (h.2 l).1) α

theorem descent_target_property.stab_v_of (h : S.descent_target_property T) (β : K) : Stab (S.v β) T :=
  S.v_minus_one_sign_condition.stab_u_alpha h.1 (fun l => (h.2 l).2) β

def restrict_structure_morphism (S : filtered_module_structure M) (h : S.descent_target_property O) : filtered_module_structure (matrix_step_filtration_foundations.quotient_submodule ⊤ O le_top) where
  toorthogonal_decomposition_probabilistic_independence_bounds := S.toorthogonal_decomposition_probabilistic_independence_bounds.restrict_structure_morphism h.1
  U l := alg_equiv O ⟨S.U l, (h.2 l).1⟩
  V l := alg_equiv O ⟨S.V l, (h.2 l).2⟩
  u α := alg_equiv O ⟨S.u α, h.stab_u_of α⟩
  v β := alg_equiv O ⟨S.v β, h.stab_v_of β⟩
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
    rw [orthogonal_decomposition_probabilistic_independence_bounds.eq_top_unit_filtration_shift_and_stabilization_2, orthogonal_decomposition_probabilistic_independence_bounds.eq_top_unit_filtration_shift_and_stabilization_3, valuation_commutes_with_submodule_map, valuation_commutes_with_submodule_map]
    exact congrArg _ (S.join i)

theorem descent_target_property.restrict_structure_morphism (h : S.descent_target_property O) (hT : S.descent_target_property T) : (S.restrict_structure_morphism h).descent_target_property (lift_to_power ⊤ O le_top Unit T) :=
  ⟨fun i => Stab.stab_preserved_under (f := ⟨S.π i, h.1 i⟩) (hT.1 i),
    fun l => ⟨Stab.stab_preserved_under (f := ⟨S.U l, (h.2 l).1⟩) (hT.2 l).1, Stab.stab_preserved_under (f := ⟨S.V l, (h.2 l).2⟩) (hT.2 l).2⟩⟩
end filtered_module_structure

namespace sl2f_structure
variable (S : sl2f_structure M) (h : S.descent_target_property O) (hρ : ∀ g, Stab (S.ρ g).1 O)

def special_linear_group_to_units_homomorphism : SpecialLinearGroup (Fin 2) K →* stab_subalgebra O :=
  ((Units.coeHom _).comp S.ρ).codRestrict (stab_subalgebra O) hρ

def restrict_structure_morphism : sl2f_structure (matrix_step_filtration_foundations.quotient_submodule ⊤ O le_top) where
  tofiltered_module_structure := S.tofiltered_module_structure.restrict_structure_morphism h
  ρ := ((alg_equiv O).toRingHom.toMonoidHom.comp (S.special_linear_group_to_units_homomorphism hρ)).toHomUnits
  h_rho_lower_tri α := congrArg (alg_equiv O) (Subtype.ext (S.h_rho_lower_tri α))
  upper_unipotent_action_eq β := congrArg (alg_equiv O) (Subtype.ext (S.upper_unipotent_action_eq β))
  diag_unit_action t := (congrArg (alg_equiv O) (Subtype.ext (S.diag_unit_action t))).trans
    (S.toorthogonal_decomposition_probabilistic_independence_bounds.stab_mk_eq h.1 _ (S.diag_unit_action t ▸ hρ (diag_embed_units t)))

theorem eq_top_unit_special_linear_group_action (s : OnePoint K) : (S.restrict_structure_morphism h hρ).sl2f_apply_one_point s = step_projection ⊤ O le_top (S.sl2f_apply_one_point s) := by
  refine step_function_structure_entropy_decomposition_determinant.ext (funext fun a => ?_)
  show (unit_action_on_F _ _).step a = lift_to_power ⊤ O le_top Unit ((unit_action_on_F _ _).step a)
  rw [equiv_step_commutes, equiv_step_commutes, orthogonal_decomposition_probabilistic_independence_bounds.upper_step_eval, orthogonal_decomposition_probabilistic_independence_bounds.upper_step_eval]
  show Sub.sub_map_by_endomorphism (alg_equiv O (S.special_linear_group_to_units_homomorphism hρ (sl2f_of_one_point s))) ((S.toorthogonal_decomposition_probabilistic_independence_bounds.restrict_structure_morphism h.1).upper_tail_sup _) = _
  rw [orthogonal_decomposition_probabilistic_independence_bounds.eq_top_unit_filtration_shift_and_stabilization_2, valuation_commutes_with_submodule_map]
  rfl
end sl2f_structure
end entropy_decomposition_determinant.probabilistic_independence_bounds
