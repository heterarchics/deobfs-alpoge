module
public import Proofs.submodule_lattice_homomorphism
public import Proofs.submodule_matrix_evaluation
import Proofs.step_function_integral_3

@[expose] public section

open MeasureTheory Filter Topology
noncomputable section
namespace entropy_decomposition_determinant

theorem step_function_structure_entropy_decomposition_determinant.val_sup_add_inf_eq_val_add {L : Type*} [valued_complete_lattice L] (y y' : step_function_structure_entropy_decomposition_determinant L) :
    (y ⊔ y').step_mean + (y ⊓ y').step_mean = y.step_mean + y'.step_mean := by
  simp only [step_function_structure_entropy_decomposition_determinant.as_integral_orthogonal_pair_lattice_steps, ← integral_add (step_function_structure_entropy_decomposition_determinant.step_function_integrable_orthogonal_pair_lattice_steps_3 _) (step_function_structure_entropy_decomposition_determinant.step_function_integrable_orthogonal_pair_lattice_steps_3 _)]
  congr 1; funext a; have := valued_lattice.val_add_modular (y.step a) (y'.step a); simp only [step_function_structure_entropy_decomposition_determinant.sup_step_distrib, step_function_structure_entropy_decomposition_determinant.inf_step_distrib]; linarith

theorem step_function_structure_entropy_decomposition_determinant.sup_inf_zero_distributes {L : Type*} [valued_complete_lattice L] (y y' : step_function_structure_entropy_decomposition_determinant L) : (y ⊔ y') ⊓ 0 = y ⊓ 0 ⊔ y' ⊓ 0 := by
  ext a; simp only [step_function_structure_entropy_decomposition_determinant.inf_step_distrib, step_function_structure_entropy_decomposition_determinant.sup_step_distrib, step_function_structure_entropy_decomposition_determinant.zero_step_in_distinguished_subset]; split_ifs <;> simp

namespace ring_like_structure_on_relation
variable {T : ring_like_structure_on_relation} {ι : Type} [Fintype ι] {S S' : T.Sub ι}

private theorem is_infimum_in_C.lift_ae_eq_implies_eq {s : Set (T.Sub ι)} (h : T.is_infimum_in_C s S) (h' : T.is_infimum_in_C s S') : S = S' :=
  le_antisymm (h.2.2 _ h'.1 h'.2.1) (h'.2.2 _ h.1 h.2.1)

private theorem height_modular_law (hS : S ∈ T.L ι) (hS' : S' ∈ T.L ι) :
    T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.atom_2 (S ⊔ S') + T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.atom_2 (S ⊓ S') = T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.atom_2 S + T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.atom_2 S' :=
  T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.height_modular_law ⟨S, hS⟩ ⟨S', hS'⟩

private theorem sup_commutes_with_scaling (t : ℝ) {s : Set (T.Sub ι)} (hs : ∀ A ∈ s, A ∈ T.C ι) (h : T.is_infimum_in_C s S) :
    T.is_infimum_in_C ((fun A => T.nat_poly_bound_growth_bound_predicates t A) '' s) (T.nat_poly_bound_growth_bound_predicates t S) := by
  refine ⟨T.power_in_span t S h.1, ?_, fun B hB ub => ?_⟩
  · rintro _ ⟨A, hA, rfl⟩; exact (strict_mono_iff t (hs A hA) h.1).2 (h.2.1 A hA)
  · have hB' := T.power_in_span (-t) B hB
    have e : T.nat_poly_bound_growth_bound_predicates t (T.nat_poly_bound_growth_bound_predicates (-t) B) = B := by rw [← add_apply_2 _ _ hB, add_neg_cancel, shift_zero_eq_id_shift_lift_convexity hB]
    rw [← e, strict_mono_iff t h.1 hB']
    exact h.2.2 _ hB' fun A hA => (strict_mono_iff t (hs A hA) hB').1 (by rw [e]; exact ub _ ⟨A, hA, rfl⟩)

private theorem zero_mem_C : T.o ∈ T.C Unit := by simpa only [sub_pow_unit_eq_id] using (pow_in_class : T.o.pow Unit ∈ T.C Unit)
private theorem zero_mem_L : T.o ∈ T.L Unit := by simpa only [sub_pow_unit_eq_id] using T.o_in_C_unit Unit
private theorem rank_zero_eq_zero : T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.atom_2 T.o = 0 := by simpa only [sub_pow_unit_eq_id] using T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.rank_zero_eq_zero Unit

end ring_like_structure_on_relation

namespace sub_module_morphism_entropy_decomposition_determinant
variable {M : finite_strict_complete_distance.{0} ℚ} {T : ring_like_structure_on_relation} (b : sub_module_morphism_entropy_decomposition_determinant M T)

private theorem box_limit (S : M.Sub Unit) : b.conjugate_tau S ∈ T.C Unit := (b.pure S).1.1
private theorem b_image_le_T_o (S : M.Sub Unit) : b.conjugate_tau S ≤ T.o := (b.pure S).1.2.1.trans_eq (ring_like_structure_on_relation.sub_pow_unit_eq_id _)

def integral_as_lub (y : M.F) (n : T.Sub Unit) : Prop := T.is_infimum_in_C (Set.range fun β => T.nat_poly_bound_growth_bound_predicates (-β) (b.conjugate_tau (y.step β))) n

variable {b} {y y' : M.F} {n n' : T.Sub Unit}

theorem integral_as_lub.le (h : b.integral_as_lub y n) (β : ℝ) : T.nat_poly_bound_growth_bound_predicates (-β) (b.conjugate_tau (y.step β)) ≤ n := h.2.1 _ ⟨β, rfl⟩

theorem integral_as_lub.step_zero_bound (h : b.integral_as_lub y n) : b.conjugate_tau (y.step 0) ≤ n := by
  have := h.le 0; rwa [neg_zero, ring_like_structure_on_relation.shift_zero_eq_id_shift_lift_convexity (b.box_limit _)] at this

theorem integral_as_lub.mono (h : b.integral_as_lub y n) (h' : b.integral_as_lub y' n') (le : y ≤ y') : n ≤ n' :=
  h.2.2 n' h'.1 <| by
    rintro _ ⟨β, rfl⟩; exact ((ring_like_structure_on_relation.strict_mono_iff _ (b.box_limit _) (b.box_limit _)).2 (b.conjugate_tau.mono (le β))).trans (h'.le β)

theorem integral_as_lub.translate_step (h : b.integral_as_lub y n) (c : ℝ) : b.integral_as_lub (y.translate_step c) (T.nat_poly_bound_growth_bound_predicates (-c) n) := by
  unfold integral_as_lub
  convert ring_like_structure_on_relation.sup_commutes_with_scaling (-c) (by rintro _ ⟨β, rfl⟩; exact T.power_in_span _ _ (b.box_limit _)) h using 1
  rw [← Set.range_comp, ← (Equiv.addRight c).surjective.range_comp]
  congr 1; funext β
  show T.nat_poly_bound_growth_bound_predicates (-(β + c)) (b.conjugate_tau (y.step (β + c - c))) = T.nat_poly_bound_growth_bound_predicates (-c) (T.nat_poly_bound_growth_bound_predicates (-β) (b.conjugate_tau (y.step β)))
  rw [add_sub_cancel_right, ← ring_like_structure_on_relation.add_apply_2 _ _ (b.box_limit _), neg_add_rev]

variable (hm : M.lift_sum_formula = 1)
include hm

variable (b) in
theorem exists_witness_for_y (y : M.F) : ∃ n ∈ T.L Unit, b.integral_as_lub y n ∧ T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.atom_2 n = y.step_mean := by
  have f : (fun β => T.rank_in_subset (b.conjugate_tau (y.step β)) - if β < 0 then (Fintype.card Unit : ℝ) else 0) =
      fun β => val (y.step β) - if β < 0 then entropy_decomposition_determinant.lift_sum_formula (M.Sub Unit) else 0 := by
    funext β; rw [(b.pure _).2, ← finite_strict_complete_distance.val_unfold, finite_strict_complete_distance.val_eq_M_val, hm, Fintype.card_unit, Nat.cast_one]
  obtain ⟨n, hn, hj, boolean_component_weight⟩ := ring_like_structure_on_relation.exists_minimal_integral (fun β => (b.pure (y.step β)).1)
    (fun β β' h => b.conjugate_tau.mono (y.anti h)) (by rw [f]; exact y.step_function_integrable_orthogonal_pair_lattice_steps_3)
  exact ⟨n, hn, hj, by rw [boolean_component_weight, f, ← step_function_structure_entropy_decomposition_determinant.as_integral_orthogonal_pair_lattice_steps]⟩

theorem zero_has_witness : b.integral_as_lub 0 T.o := by
  obtain ⟨n, hn, hj, boolean_component_weight⟩ := exists_witness_for_y b hm 0
  have := hj.step_zero_bound
  simp [step_function_structure_entropy_decomposition_determinant.zero_step_in_distinguished_subset, b.matrix_sub_top_eq_pow hm, ring_like_structure_on_relation.sub_pow_unit_eq_id] at this
  rwa [ring_like_structure_on_relation.weight_antisymm_on_levels ring_like_structure_on_relation.zero_mem_L hn this (by rw [boolean_component_weight, step_function_structure_entropy_decomposition_determinant.F_map_mean_zero, ring_like_structure_on_relation.rank_zero_eq_zero])]

theorem integral_as_lub.lift_zero_mem (h : b.integral_as_lub y n) : n ∈ T.L Unit := by
  obtain ⟨n', hn', h', -⟩ := exists_witness_for_y b hm y; rwa [ring_like_structure_on_relation.is_infimum_in_C.lift_ae_eq_implies_eq h h']

theorem integral_as_lub.atom_2 (h : b.integral_as_lub y n) : T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.atom_2 n = y.step_mean := by
  obtain ⟨n', -, h', boolean_component_weight⟩ := exists_witness_for_y b hm y; rwa [ring_like_structure_on_relation.is_infimum_in_C.lift_ae_eq_implies_eq h h']

theorem integral_as_lub.sup_zero_x (h : b.integral_as_lub y n) : b.integral_as_lub (y ⊔ 0) (n ⊔ T.o) := by
  have term : ∀ β, T.nat_poly_bound_growth_bound_predicates (-β) (b.conjugate_tau ((y ⊔ 0).step β)) =
      if β ≤ 0 then T.nat_poly_bound_growth_bound_predicates (-β) T.o else T.nat_poly_bound_growth_bound_predicates (-β) (b.conjugate_tau (y.step β)) := fun β => by
    rw [step_function_structure_entropy_decomposition_determinant.sup_step_distrib, step_function_structure_entropy_decomposition_determinant.zero_step_in_distinguished_subset]; split_ifs <;> simp [b.matrix_sub_top_eq_pow hm, ring_like_structure_on_relation.sub_pow_unit_eq_id]
  refine ⟨(T.C Unit).sup_mem h.1 ring_like_structure_on_relation.zero_mem_C, ?_, fun B hB ub => sup_le (h.2.2 B hB ?_) ?_⟩
  · rintro _ ⟨β, rfl⟩; simp only [term]; split_ifs
    exacts [(T.infl_bound_via _ (by linarith) _ ring_like_structure_on_relation.zero_mem_C).trans le_sup_right, (h.le β).trans le_sup_left]
  · rintro _ ⟨β, rfl⟩; have := ub _ ⟨β, rfl⟩; simp only [term] at this; split_ifs at this
    exacts [((ring_like_structure_on_relation.strict_mono_iff _ (b.box_limit _) ring_like_structure_on_relation.zero_mem_C).2 (b.b_image_le_T_o _)).trans this, this]
  · simpa [ring_like_structure_on_relation.shift_zero_eq_id_shift_lift_convexity ring_like_structure_on_relation.zero_mem_C] using (term 0).symm.trans_le (ub _ ⟨0, rfl⟩)

theorem integral_as_lub.inf_zero_eval (h : b.integral_as_lub y n) : T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.atom_2 (n ⊓ T.o) = (y ⊓ 0).step_mean := by
  have e := ring_like_structure_on_relation.height_modular_law (h.lift_zero_mem hm) ring_like_structure_on_relation.zero_mem_L
  have := step_function_structure_entropy_decomposition_determinant.val_sup_add_inf_eq_val_add y 0
  rw [(h.sup_zero_x hm).atom_2 hm, h.atom_2 hm, ring_like_structure_on_relation.rank_zero_eq_zero] at e; rw [step_function_structure_entropy_decomposition_determinant.F_map_mean_zero] at this; linarith

theorem integral_as_lub.good_map_inter (h : b.integral_as_lub y n) (h' : b.integral_as_lub y' n') (e : (y ⊔ y').step_mean ≤ T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.atom_2 (n ⊔ n')) :
    b.integral_as_lub (y ⊓ y') (n ⊓ n') := by
  obtain ⟨m, h_support_finite_6, hj, boolean_component_weight⟩ := exists_witness_for_y b hm (y ⊓ y')
  have mod := ring_like_structure_on_relation.height_modular_law (h.lift_zero_mem hm) (h'.lift_zero_mem hm)
  have := step_function_structure_entropy_decomposition_determinant.val_sup_add_inf_eq_val_add y y'
  rw [h.atom_2 hm, h'.atom_2 hm] at mod
  rwa [← ring_like_structure_on_relation.weight_antisymm_on_levels h_support_finite_6 ((T.L Unit).inf_mem (h.lift_zero_mem hm) (h'.lift_zero_mem hm))
    (le_inf (hj.mono h inf_le_left) (hj.mono h' inf_le_right)) (by rw [boolean_component_weight]; linarith)]

theorem integral_as_lub.valuation_sup_le_sup_valuation (h : b.integral_as_lub y n) (h' : b.integral_as_lub y' n')
    (e : (y ⊔ y').step_mean ≤ T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.atom_2 (n ⊔ n')) : b.conjugate_tau (y.step 0 ⊔ y'.step 0) ≤ n ⊓ T.o ⊔ n' ⊓ T.o := by
  obtain ⟨N, hN, hj, -⟩ := exists_witness_for_y b hm (y ⊔ y')
  have ho {x} (hx : x ∈ T.L Unit) : x ⊓ T.o ∈ T.L Unit := (T.L Unit).inf_mem hx ring_like_structure_on_relation.zero_mem_L
  have m1 := ring_like_structure_on_relation.height_modular_law (ho (h.lift_zero_mem hm)) (ho (h'.lift_zero_mem hm))
  rw [inf_inf_inf_comm, inf_idem, (h.good_map_inter hm h' e).inf_zero_eval hm, h.inf_zero_eval hm, h'.inf_zero_eval hm] at m1
  have double_poly_map := step_function_structure_entropy_decomposition_determinant.val_sup_add_inf_eq_val_add (y ⊓ 0) (y' ⊓ 0)
  rw [← step_function_structure_entropy_decomposition_determinant.sup_inf_zero_distributes, inf_inf_inf_comm, inf_idem] at double_poly_map
  rw [ring_like_structure_on_relation.weight_antisymm_on_levels ((T.L Unit).sup_mem (ho (h.lift_zero_mem hm)) (ho (h'.lift_zero_mem hm))) (ho hN)
    (sup_le (inf_le_inf_right _ (h.mono hj le_sup_left)) (inf_le_inf_right _ (h'.mono hj le_sup_right)))
    (by rw [hj.inf_zero_eval hm]; linarith), ← step_function_structure_entropy_decomposition_determinant.sup_step_distrib]
  exact le_inf hj.step_zero_bound (b.b_image_le_T_o _)
end sub_module_morphism_entropy_decomposition_determinant

end entropy_decomposition_determinant
