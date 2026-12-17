module

public import Proofs.modular_correction_bounds
public import Proofs.crt_residue_uniqueness
public import Proofs.independent_family_props
public import Proofs.coordinate_dependence_reindex

@[expose] public section

noncomputable section
open scoped BigOperators

namespace spectral_character_approximation.modular_action_structure.modular_frame_parameters.poincare_encoding_2

open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure additive_combinatorics_sieve.Field spectral_character_approximation.modular_action_structure.modular_frame_parameters

variable {S : parameter_structure_modular_frame_parameters} {D : Type} [Fintype D] [DecidableEq D]

abbrev poincare_section_data (S : parameter_structure_modular_frame_parameters) (D : Type) : Type := vec_mod_q D S.max_power_def × ((j : Fin S.r) → vec_mod_q D (S.N (j + 1)))

def poincare_coefficient (p : poincare_section_data S D) (j : ℕ) (c : D) : ℤ :=
  if h0 : j = 0 then (S.Ω : ℤ) * ((p.1 c).val : ℤ)
  else if h : j ≤ S.r then ((p.2 ⟨j - 1, by omega⟩ c).val : ℤ) else 0

def poincare_modular_map (p : poincare_section_data S D) : (j : Fin S.r) → vec_mod_q D (S.scaled_N_def j) := fun j c =>
  ((poincare_coefficient p j c / S.P + poincare_coefficient p (j + 1) c : ℤ) : ZMod (S.scaled_N_def j))

theorem poincare_N_formula : S.N S.r = S.w * S.P ^ (S.r + S.a) := by
  simp only [parameter_structure_modular_frame_parameters.N, parameter_structure_modular_frame_parameters.Ω, Nat.sub_self, zero_mul, add_zero]
  ring

def poincare_top_component (p : poincare_section_data S D) : D → Fin (S.P ^ (S.r + S.a)) := fun c =>
  ⟨(p.2 ⟨S.r - 1, by have := S.h_r_ge_one_2; omega⟩ c).val / S.w, by
    refine (Nat.div_lt_iff_lt_mul S.weight_positive).2 ?_
    have h1 : (p.2 ⟨S.r - 1, by have := S.h_r_ge_one_2; omega⟩ c).val < S.N (S.r - 1 + 1) := ZMod.val_lt _
    have h2 : S.r - 1 + 1 = S.r := by have := S.h_r_ge_one_2; omega
    have h3 : S.N (S.r - 1 + 1) = S.w * S.P ^ (S.r + S.a) := by rw [h2, poincare_N_formula]
    rw [mul_comm]
    exact h1.trans_eq h3⟩

def poincare_encoding (S : parameter_structure_modular_frame_parameters) (D : Type) [Fintype D] [DecidableEq D] (p : poincare_section_data S D) :
    ((j : Fin S.r) → vec_mod_q D (S.scaled_N_def j)) × Fin (Fintype.card (D → Fin (S.P ^ (S.r + S.a)))) :=
  (poincare_modular_map p, Fintype.equivFin _ (poincare_top_component p))

theorem poincare_encoding_injective : Function.Injective (poincare_encoding S D) := by
  intro p p' h
  simp only [poincare_encoding, Prod.mk.injEq] at h
  obtain ⟨hH, hT⟩ := h
  have hT' := (Fintype.equivFin _).injective hT
  have key : ∀ c, ∀ j ≤ S.r, poincare_coefficient p j c = poincare_coefficient p' j c := by
    intro c
    refine residue_uniqueness.residue_number_system_uniqueness S (fun j => poincare_coefficient p j c) (fun j => poincare_coefficient p' j c) ?_ ?_ ?_ ?_ ?_ ?_
    · exact ⟨((p.1 c).val : ℤ), Int.natCast_nonneg _, by exact_mod_cast ZMod.val_lt _, by simp [poincare_coefficient]⟩
    · exact ⟨((p'.1 c).val : ℤ), Int.natCast_nonneg _, by exact_mod_cast ZMod.val_lt _, by simp [poincare_coefficient]⟩
    · intro j h1 h2
      have hj0 : j ≠ 0 := by omega
      have e : j - 1 + 1 = j := by omega
      simp only [poincare_coefficient, hj0, h2, dif_neg, dif_pos, not_false_eq_true]
      refine ⟨Int.natCast_nonneg _, ?_⟩
      have := ZMod.val_lt (p.2 ⟨j - 1, by omega⟩ c)
      have e2 : S.N (j - 1 + 1) = S.N j := by rw [e]
      exact_mod_cast this.trans_eq e2
    · intro j h1 h2
      have hj0 : j ≠ 0 := by omega
      have e : j - 1 + 1 = j := by omega
      simp only [poincare_coefficient, hj0, h2, dif_neg, dif_pos, not_false_eq_true]
      refine ⟨Int.natCast_nonneg _, ?_⟩
      have := ZMod.val_lt (p'.2 ⟨j - 1, by omega⟩ c)
      have e2 : S.N (j - 1 + 1) = S.N j := by rw [e]
      exact_mod_cast this.trans_eq e2
    · intro j hj
      exact congrFun (congrFun hH ⟨j, hj⟩) c
    · have hr0 : S.r ≠ 0 := by have := S.h_r_ge_one_2; omega
      have hq := congrArg Fin.val (congrFun hT' c)
      simp only [poincare_top_component] at hq
      simp only [poincare_coefficient, hr0, le_refl, dif_neg, dif_pos, not_false_eq_true]
      rw [← Int.natCast_div, ← Int.natCast_div, hq]
  refine Prod.ext (funext fun c => ?_) (funext fun i => funext fun c => ?_)
  · have h0 := key c 0 (Nat.zero_le _)
    simp only [poincare_coefficient, dif_pos] at h0
    have sym_implies : (S.Ω : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne S.Ω
    exact ZMod.val_injective _ (by exact_mod_cast mul_left_cancel₀ sym_implies h0)
  · have h1 := key c (i + 1) (by omega)
    have kernel_preservation_bounded_height_polynomials_and_eigenform_exi : (i : ℕ) + 1 ≠ 0 := by omega
    have hir : (i : ℕ) + 1 ≤ S.r := by omega
    simp only [poincare_coefficient, kernel_preservation_bounded_height_polynomials_and_eigenform_exi, hir, dif_neg, dif_pos, not_false_eq_true, Nat.add_sub_cancel] at h1
    exact ZMod.val_injective _ (by exact_mod_cast h1)

theorem poincare_card_equality : Fintype.card (poincare_section_data S D) =
    Fintype.card (((j : Fin S.r) → vec_mod_q D (S.scaled_N_def j)) × Fin (Fintype.card (D → Fin (S.P ^ (S.r + S.a))))) := by
  have hN : ∀ j, S.N j = S.P * S.scaled_N_def j := submodule_matrix_relation.norm_recurrence S
  have h0 : ∏ j : Fin S.r, S.N j = S.P ^ S.r * ∏ j : Fin S.r, S.scaled_N_def j := by
    simp only [hN, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have h1 : (∏ j : Fin S.r, S.N j) * S.N S.r = S.N 0 * ∏ j : Fin S.r, S.N (j + 1) := by
    have a := Fin.prod_univ_castSucc (fun j : Fin (S.r + 1) => S.N j)
    have b := Fin.prod_univ_succ (fun j : Fin (S.r + 1) => S.N j)
    simp only [Fin.coe_castSucc, Fin.val_last, Fin.val_zero, Fin.val_succ] at a b
    rw [← a, b]
  rw [submodule_matrix_relation.S_N_zero_eq_omega, poincare_N_formula, h0] at h1
  have hpos : 0 < S.P ^ S.r * S.w := Nat.mul_pos (pow_pos (submodule_matrix_relation.S_P_pos S) _) S.weight_positive
  have hbase : S.max_power_def * ∏ j : Fin S.r, S.N (j + 1) = (∏ j : Fin S.r, S.scaled_N_def j) * S.P ^ (S.r + S.a) := by
    refine Nat.eq_of_mul_eq_mul_left hpos ?_
    calc S.P ^ S.r * S.w * (S.max_power_def * ∏ j : Fin S.r, S.N (j + 1))
        = S.Ω * S.max_power_def * ∏ j : Fin S.r, S.N (j + 1) := by simp only [parameter_structure_modular_frame_parameters.Ω]; ring
      _ = S.P ^ S.r * (∏ j : Fin S.r, S.scaled_N_def j) * (S.w * S.P ^ (S.r + S.a)) := h1.symm
      _ = S.P ^ S.r * S.w * ((∏ j : Fin S.r, S.scaled_N_def j) * S.P ^ (S.r + S.a)) := by ring
  simp only [poincare_section_data, Fintype.card_prod, Fintype.card_pi, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  simp only [Finset.prod_const, Finset.card_univ]
  rw [Finset.prod_pow, Finset.prod_pow, ← mul_pow, ← pow_mul, pow_mul, ← mul_pow, hbase]

def poincare_equiv (S : parameter_structure_modular_frame_parameters) (D : Type) [Fintype D] [DecidableEq D] :
    poincare_section_data S D ≃ ((j : Fin S.r) → vec_mod_q D (S.scaled_N_def j)) × Fin (Fintype.card (D → Fin (S.P ^ (S.r + S.a)))) :=
  Equiv.ofBijective (poincare_encoding S D) ((Fintype.bijective_iff_injective_and_card _).2 ⟨poincare_encoding_injective, poincare_card_equality⟩)

variable (L : local_data_modular_frame_parameters S D)

theorem pair_v_a_is_measurable : uniform_random_variable fun ω => (L.V ω, L.A ω) := by
  have h1 := pair_independent_snd (E := fun ω => L.select_vector ω) (E' := fun ω => (L.V ω, L.A ω, L.U ω)) L.unit_interval_measure
  have h2 := indep_equiv_map h1 (Equiv.prodAssoc _ _ _).symm
  exact indep_fst (E := fun ω => (L.V ω, L.A ω)) (E' := fun ω => L.U ω) h2

theorem equiv_fin_decomposition (ω : product_finite_type) : poincare_equiv S D (L.V ω, L.A ω) =
    ((fun j : Fin S.r => L.H j ω), Fintype.equivFin _ (poincare_top_component (L.V ω, L.A ω))) :=
  rfl

theorem h_family_measurable : uniform_random_variable fun ω (j : Fin S.r) => L.H j ω := by
  have h := indep_equiv_map (pair_v_a_is_measurable L) (poincare_equiv S D)
  simp only [equiv_fin_decomposition] at h
  exact indep_fst h

theorem exists_injective_lifting : ∃ (m : ℕ) (C : product_finite_type → Fin m),
    uniform_random_variable (fun ω => ((fun j : Fin S.r => L.H j ω), C ω)) ∧ measurable_wrt C (fun ω => (L.V ω, L.A ω)) ∧
      measurable_wrt (fun ω => (L.V ω, L.A ω)) (fun ω => ((fun j : Fin S.r => L.H j ω), C ω)) := by
  have h := indep_equiv_map (pair_v_a_is_measurable L) (poincare_equiv S D)
  simp only [equiv_fin_decomposition] at h
  refine ⟨_, fun ω => Fintype.equivFin _ (poincare_top_component (L.V ω, L.A ω)), h,
    loc_composed_measurable (fun ω => (L.V ω, L.A ω)) (fun p => Fintype.equivFin _ (poincare_top_component p)), ?_⟩
  intro ω ω' e
  refine (poincare_equiv S D).injective ?_
  rw [equiv_fin_decomposition, equiv_fin_decomposition]
  exact e

end spectral_character_approximation.modular_action_structure.modular_frame_parameters.poincare_encoding_2
