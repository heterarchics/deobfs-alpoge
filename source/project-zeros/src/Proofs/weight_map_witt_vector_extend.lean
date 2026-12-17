module

public import Proofs.witt_vector_decomposition
public import Proofs.equiv_group_action_support
public import Proofs.teichmuller_projection_ker
public import Proofs.asymptotic_relation_properties
public import Proofs.level_set_submodule
public import Proofs.zmod_embedding_constructions

@[expose] public section

open scoped BigOperators
noncomputable section
namespace spectral_character_approximation.witt_vector_p_adic_framework.witt_vector_fundamentals.main_theorems_and_valuation_conditions
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller spectral_character_approximation.witt_vector_p_adic_framework
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 finsupp_zmod_p_pow transfer_structure_congruence single_finsupp_probabilistic_independence_bounds)
open Matrix

namespace witt_vector_closure_proposition

variable {p : ℕ} [Fact p.Prime]

def lift_to_QD {B : Type} [Fintype B] (ν : B → ℕ) (x : B → witt_vector_over_Zp p) : witt_vector_finsupp p :=
  Finsupp.mapDomain ν (Finsupp.equivFunOnFinite.symm x)

def good_matrix_predicate {B : Type} [Fintype B] (ν : B → ℕ) (C : Set (witt_vector_finsupp p)) (M : Matrix B B (witt_vector_over_Zp p)) : Prop :=
  ∀ x : B → witt_vector_over_Zp p, lift_to_QD ν x ∈ C → lift_to_QD ν (M *ᵥ x) ∈ C

variable {B : Type} [Fintype B] {ν : B → ℕ}

theorem en_sl_theta_eval (hν : ν.Injective) (x : B → witt_vector_over_Zp p) (b : B) : lift_to_QD ν x (ν b) = x b := by
  rw [lift_to_QD, Finsupp.mapDomain_apply' Set.univ _ (Set.subset_univ _) hν.injOn (Set.mem_univ b)]
  simp

theorem extend_zero_outside_range (x : B → witt_vector_over_Zp p) {l : ℕ} (hl : l ∉ Set.range ν) : lift_to_QD ν x l = 0 :=
  Finsupp.mapDomain_of_notMem_range _ _ hl

theorem extend_zero_pointwise (x : B → witt_vector_over_Zp p) {l : ℕ} (hl : ∀ b, ν b ≠ l) : lift_to_QD ν x l = 0 :=
  extend_zero_outside_range x (by rintro ⟨b, rfl⟩; exact hl b rfl)

theorem extend_unique_x (hν : ν.Injective) {w : witt_vector_finsupp p} {x : B → witt_vector_over_Zp p} (h : ∀ b, w (ν b) = x b)
    (h' : ∀ l ∉ Set.range ν, w l = 0) : w = lift_to_QD ν x := by
  ext l
  by_cases hl : l ∈ Set.range ν
  · obtain ⟨b, rfl⟩ := hl
    rw [h, en_sl_theta_eval hν]
  · rw [h' l hl, extend_zero_outside_range x hl]

theorem ghost_component_eq_val {m : ℕ} (a : finsupp_zmod_p_pow p m) (l : ℕ) : finsupp_zmod_to_witt_vector_map a l = ((a l).val : witt_vector_over_Zp p) := by
  simp [finsupp_zmod_to_witt_vector_map]

theorem single_witt_vector_to_zmod {m : ℕ} (l : ℕ) (c : ZMod (p ^ (m + 1))) :
    finsupp_zmod_to_witt_vector_map (Finsupp.single l c) = Finsupp.single l (c.val : witt_vector_over_Zp p) := by
  ext k
  rw [ghost_component_eq_val]
  by_cases h : l = k <;> simp [h]

theorem basis_element_maps_to_single {m : ℕ} (l : ℕ) : finsupp_zmod_to_witt_vector_map (single_finsupp_probabilistic_independence_bounds l : finsupp_zmod_p_pow p m) = Finsupp.single l 1 := by
  have : Fact (1 < p ^ (m + 1)) := ⟨Nat.one_lt_pow (Nat.succ_ne_zero m) (Fact.out : p.Prime).one_lt⟩
  rw [single_witt_vector_to_zmod, ZMod.val_one, Nat.cast_one]

theorem frobenius_action_on_finsupp {m : ℕ} (j : ℕ) (u : finsupp_zmod_p_pow p m) (w : witt_vector_finsupp p) :
    witt_vector_group_action (unit_from_truncation j u) w = w + w j • finsupp_zmod_to_witt_vector_map (u.erase j) := by
  have : Fact (1 < p ^ (m + 1)) := ⟨Nat.one_lt_pow (Nat.succ_ne_zero m) (Fact.out : p.Prime).one_lt⟩
  have key : ∀ l, finsupp_zmod_to_witt_vector_map ((unit_from_truncation j u).1 (single_finsupp_probabilistic_independence_bounds l)) =
      Finsupp.single l 1 + if l = j then finsupp_zmod_to_witt_vector_map (u.erase j) else 0 := by
    intro l
    rcases eq_or_ne l j with rfl | hl
    · simp only [erase_single_index, ↓reduceIte]
      ext k
      rw [ghost_component_eq_val, Finsupp.add_apply, Finsupp.add_apply, ghost_component_eq_val]
      rcases eq_or_ne k l with rfl | hk
      · simp [ZMod.val_one]
      · simp [Ne.symm hk]
    · simp only [erase_fixes_other_single u hl, hl, ↓reduceIte, add_zero, basis_element_maps_to_single]
  unfold witt_vector_group_action
  simp_rw [key, smul_add, smul_ite, smul_zero, Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [Finsupp.sum_add, Finsupp.sum_single, Finsupp.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [Finsupp.notMem_support_iff.1 h, zero_smul]

theorem zmod_val_congruence_weight_map_witt_vector_extension {m : ℕ} (c : ℤ) :
    (p : witt_vector_over_Zp p) ^ (m + 1) ∣ (((c : ZMod (p ^ (m + 1))).val : ℕ) : witt_vector_over_Zp p) - (c : witt_vector_over_Zp p) := by
  have : NeZero (p ^ (m + 1)) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  have h : ((p ^ (m + 1) : ℕ) : ℤ) ∣ ((c : ZMod (p ^ (m + 1))).val : ℤ) - c := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [ZMod.natCast_zmod_val, sub_self]
  simpa using (Int.castRingHom (witt_vector_over_Zp p)).map_dvd h

omit [Fact p.Prime] in
theorem fixes_hyp_one {m j f : ℕ} {u : finsupp_zmod_p_pow p m} (hu : u f = 0) : cyclic_permutation (unit_from_truncation j u) (hyp 1 f) = hyp 1 f :=
  g_map_eq_of_equiv fun v => by
    rw [hyp_one_iff_vanishes, hyp_one_iff_vanishes, elementary_row_equiv_apply, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.erase_apply]
    split_ifs <;> simp [hu]

theorem transvection_action_on_vector [DecidableEq B] (a b : B) (c : witt_vector_over_Zp p) (x : B → witt_vector_over_Zp p) (k : B) :
    (transvection a b c *ᵥ x) k = x k + if k = a then c * x b else 0 := by
  rw [transvection, add_mulVec, one_mulVec, Pi.add_apply, single_mulVec, Function.update_apply, Pi.zero_apply]

variable {m : ℕ} {F : Finset ℕ} {C : Set (witt_vector_finsupp p)}

theorem conjugation_preserves_membership_mod_p (hν : ν.Injective) (hF : ∀ f ∈ F, ∀ b, ν b ≠ f)
    (hcong : ∀ v v' : witt_vector_finsupp p, v ∈ C → (∀ f ∈ F, v f = 0) → (∀ f ∈ F, v' f = 0) → v.SubmoduleRelation (m + 1) v' → v' ∈ C)
    {g h : Matrix B B (witt_vector_over_Zp p)} (hgh : ∀ a b, (p : witt_vector_over_Zp p) ^ (m + 1) ∣ g a b - h a b) (hg : good_matrix_predicate ν C g) :
    good_matrix_predicate ν C h := by
  intro x hx
  refine hcong _ _ (hg x hx) (fun f hf => extend_zero_pointwise _ (hF f hf))
    (fun f hf => extend_zero_pointwise _ (hF f hf)) fun l => ?_
  by_cases hl : l ∈ Set.range ν
  · obtain ⟨k, rfl⟩ := hl
    rw [en_sl_theta_eval hν, en_sl_theta_eval hν]
    simp only [mulVec, dotProduct, ← Finset.sum_sub_distrib, ← sub_mul]
    exact Finset.dvd_sum fun c _ => (hgh k c).mul_right _
  · rw [extend_zero_outside_range _ hl, extend_zero_outside_range _ hl, sub_zero]
    exact dvd_zero _

theorem transvection_in_image [DecidableEq B] (hν : ν.Injective) (hF : ∀ f ∈ F, ∀ b, ν b ≠ f)
    (hcong : ∀ v v' : witt_vector_finsupp p, v ∈ C → (∀ f ∈ F, v f = 0) → (∀ f ∈ F, v' f = 0) → v.SubmoduleRelation (m + 1) v' → v' ∈ C)
    (homogeneous_component_preserved_under_move : ∀ (g : transfer_structure_congruence p m) (v : witt_vector_finsupp p), v ∈ C → (∀ f ∈ F, v f = 0) →
      (∀ f ∈ F, g.1 (single_finsupp_probabilistic_independence_bounds f) = single_finsupp_probabilistic_independence_bounds f ∧ cyclic_permutation g (hyp 1 f) = hyp 1 f) → witt_vector_group_action g v ∈ C)
    {a b : B} (hab : a ≠ b) (c : ℤ) : good_matrix_predicate ν C (transvection a b (c : witt_vector_over_Zp p)) := by
  intro x hx
  have kernel_nonzero_2 : ν a ≠ ν b := hν.ne hab
  have h_homogeneous_in_set : ∀ f ∈ F, lift_to_QD ν x f = 0 := fun f hf => extend_zero_pointwise _ (hF f hf)
  have hm := homogeneous_component_preserved_under_move (unit_from_truncation (ν b) (Finsupp.single (ν a) (c : ZMod (p ^ (m + 1))))) _ hx h_homogeneous_in_set fun f hf =>
    ⟨erase_fixes_other_single _ (hF f hf b).symm, fixes_hyp_one (Finsupp.single_eq_of_ne (hF f hf a).symm)⟩
  rw [frobenius_action_on_finsupp, Finsupp.erase_single_ne kernel_nonzero_2.symm, single_witt_vector_to_zmod, en_sl_theta_eval hν] at hm
  refine hcong _ _ hm (fun f hf => ?_) (fun f hf => extend_zero_pointwise _ (hF f hf)) fun l => ?_
  · simp [h_homogeneous_in_set f hf, Finsupp.single_eq_of_ne (hF f hf a).symm]
  · by_cases hl : l ∈ Set.range ν
    · obtain ⟨k, rfl⟩ := hl
      rw [en_sl_theta_eval hν, transvection_action_on_vector, Finsupp.add_apply, en_sl_theta_eval hν, Finsupp.smul_apply]
      by_cases hk : k = a
      · subst hk
        rw [Finsupp.single_eq_same]
        simp only [↓reduceIte]
        rw [smul_eq_mul, add_sub_add_left_eq_sub, mul_comm (c : witt_vector_over_Zp p),
          ← mul_sub]
        exact (zmod_val_congruence_weight_map_witt_vector_extension c).mul_left _
      · simp [Finsupp.single_eq_of_ne (hν.ne hk), hk]
    · have hla : l ≠ ν a := fun h => hl ⟨a, h.symm⟩
      rw [Finsupp.add_apply, extend_zero_outside_range _ hl, extend_zero_outside_range _ hl, Finsupp.smul_apply,
        Finsupp.single_eq_of_ne hla]
      simp

theorem diagonal_in_congruence_subgroup [DecidableEq B] (hν : ν.Injective) (hF : ∀ f ∈ F, ∀ b, ν b ≠ f)
    (homogeneous_scaling_identity : ∀ (a : ℕ) (t : (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)ˣ) (v : witt_vector_finsupp p), v ∈ C → (∀ f ∈ F, v f = 0) → a ∉ F →
      v.update a (WittVector.teichmuller p (t : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) * v a) ∈ C) (a : B) (t : (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)ˣ) :
    good_matrix_predicate ν C (diagonal (Function.update 1 a (WittVector.teichmuller p (t : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)))) := by
  intro x hx
  have hs := homogeneous_scaling_identity (ν a) t _ hx (fun f hf => extend_zero_pointwise _ (hF f hf)) fun h => hF _ h a rfl
  convert hs using 1
  symm
  refine extend_unique_x hν (fun k => ?_) fun l hl => ?_
  · rw [Finsupp.update_apply, mulVec_diagonal, en_sl_theta_eval hν, en_sl_theta_eval hν]
    by_cases hk : k = a
    · subst hk
      simp
    · simp [hν.ne hk, Function.update_of_ne hk]
  · have hla : l ≠ ν a := by rintro rfl; exact hl ⟨a, rfl⟩
    simp [Finsupp.update_apply, hla, extend_zero_outside_range _ hl]

end witt_vector_closure_proposition

open witt_vector_closure_proposition in
theorem witt_vector_closure_main_theorem : witt_vector_closure_proposition := by
  intro h_bound_87 h_total_deg_zero p _ m F C hint hcong homogeneous_component_preserved_under_move homogeneous_scaling_identity v boolean_component_weight h_boolean_weight
  classical
  obtain ⟨e, he⟩ := Infinite.exists_notMem_finset (F ∪ v.support)
  have heF : e ∉ F := fun h => he (Finset.mem_union_left _ h)
  have homogeneous_form_eval_diophantine_approximation_main_2 : v e = 0 := Finsupp.notMem_support_iff.1 fun h => he (Finset.mem_union_right _ h)
  let ν : Option v.support → ℕ := fun o => o.elim e Subtype.val
  have hν : ν.Injective := by
    rintro (_ | ⟨a, ha⟩) (_ | ⟨b, hb⟩) h
    · rfl
    · exact (Finsupp.mem_support_iff.1 hb ((show b = e from h.symm) ▸ homogeneous_form_eval_diophantine_approximation_main_2)).elim
    · exact (Finsupp.mem_support_iff.1 ha ((show a = e from h) ▸ homogeneous_form_eval_diophantine_approximation_main_2)).elim
    · exact congrArg some (Subtype.ext h)
  have hF : ∀ f ∈ F, ∀ b, ν b ≠ f := by
    rintro f hf (_ | ⟨a, ha⟩) rfl
    · exact heF hf
    · exact Finsupp.mem_support_iff.1 ha (h_boolean_weight _ hf)
  let w : Matrix Unit v.support (witt_vector_over_Zp p) := fun _ l => v l
  have hw : matrix_linear_independent w := by
    obtain ⟨relative_measure_of_cell_submodule, h_last_bound_3⟩ := boolean_component_weight
    rw [matrix_linear_independent, linearIndependent_unique_iff]
    intro h
    have h0 := congrFun h ⟨relative_measure_of_cell_submodule, Finsupp.mem_support_iff.2 h_last_bound_3.ne_zero⟩
    exact (h_last_bound_3.map WittVector.constantCoeff).ne_zero (by simpa [WittVector.constantCoeff_apply, w] using h0)
  obtain ⟨i, g, hg, height_bound_bilinear⟩ := h_total_deg_zero p v.support Unit w hw
  have hQ := (h_bound_87 p (m + 1) (Option v.support) (good_matrix_predicate ν C)
    (fun a b c hab => transvection_in_image hν hF hcong homogeneous_component_preserved_under_move hab c) (fun a t => diagonal_in_congruence_subgroup hν hF homogeneous_scaling_identity a t)
    (fun x hx => by rwa [one_mulVec]) (fun g h hg hh x hx => by rw [← mulVec_mulVec]; exact hg _ (hh x hx))
    (fun g h hgh hg => conjugation_preserves_membership_mod_p hν hF hcong hgh hg)).2 gᵀ (by rw [det_transpose, hg])
  set r : Option v.support := some (i ())
  have hbasis : lift_to_QD ν (Pi.single r 1) ∈ C := by
    have hmem := hint (single_finsupp_probabilistic_independence_bounds (ν r)) ⟨restructure_env p m 0 (ν r), by simp [probabilistic_independence_bounds.no_bad_pair_up_to_r, swap_linear_equiv_on_basis]⟩
      fun f hf => Finsupp.single_eq_of_ne (hF f hf r).symm
    rw [basis_element_maps_to_single] at hmem
    convert hmem using 1
    symm
    refine extend_unique_x hν (fun k => ?_) fun l hl => ?_
    · by_cases hk : k = r
      · subst hk
        simp
      · rw [Finsupp.single_eq_of_ne (hν.ne hk), Pi.single_eq_of_ne hk]
    · exact Finsupp.single_eq_of_ne fun h => hl ⟨r, h.symm⟩
  convert hQ _ hbasis using 1
  rw [mulVec_single_one]
  refine extend_unique_x hν (fun k => ?_) fun l hl => ?_
  · rcases k with _ | l
    · simp [ν, homogeneous_form_eval_diophantine_approximation_main_2, r, (height_bound_bilinear ()).1]
    · simp [ν, r, (height_bound_bilinear ()).2, w]
  · by_contra h
    exact hl ⟨some ⟨l, Finsupp.mem_support_iff.2 h⟩, rfl⟩

end spectral_character_approximation.witt_vector_p_adic_framework.witt_vector_fundamentals.main_theorems_and_valuation_conditions
