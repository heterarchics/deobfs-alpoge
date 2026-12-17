module

public import Proofs.submodule_lattice_morphism
public import Proofs.matrix_eval_decomposition
import Proofs.path_step_valuation

@[expose] public section

open MeasureTheory Filter Topology
noncomputable section
namespace entropy_decomposition_determinant

theorem step_function_structure_entropy_decomposition_determinant.add_add_entropy_decomposition_determinant {L : Type*} [valued_complete_lattice L] (y y' : step_function_structure_entropy_decomposition_determinant L) :
    (y ⊔ y').step_mean + (y ⊓ y').step_mean = y.step_mean + y'.step_mean := by
  simp only [step_function_structure_entropy_decomposition_determinant.value_equals_integral_of_step]
  rw [← integral_add (step_function_structure_entropy_decomposition_determinant.integrable_step_minus_threshold _) (step_function_structure_entropy_decomposition_determinant.integrable_step_minus_threshold _),
    ← integral_add (step_function_structure_entropy_decomposition_determinant.integrable_step_minus_threshold _) (step_function_structure_entropy_decomposition_determinant.integrable_step_minus_threshold _)]
  refine integral_congr_ae (.of_forall fun a => ?_)
  simp only [step_function_structure_entropy_decomposition_determinant.sup_step_distrib, step_function_structure_entropy_decomposition_determinant.inf_step_distrib]
  linarith [valued_lattice.val_add_lattice (y.step a) (y'.step a)]

theorem step_function_structure_entropy_decomposition_determinant.join_meet_zero_distrib {L : Type*} [valued_complete_lattice L] (y y' : step_function_structure_entropy_decomposition_determinant L) : (y ⊔ y') ⊓ 0 = y ⊓ 0 ⊔ y' ⊓ 0 := by
  ext a
  simp only [step_function_structure_entropy_decomposition_determinant.sup_step_distrib, step_function_structure_entropy_decomposition_determinant.inf_step_distrib, step_function_structure_entropy_decomposition_determinant.zero_step_eq_ite]
  split_ifs <;> simp

namespace ring_like_structure_on_relation
variable {T : ring_like_structure_on_relation} {ι : Type} [Fintype ι] {S S' : T.Sub ι}

private theorem is_infimum_in_C.unique_2 {s : Set (T.Sub ι)} (h : T.is_infimum_in_C s S) (h' : T.is_infimum_in_C s S') : S = S' :=
  le_antisymm (h.2.2 S' h'.1 h'.2.1) (h'.2.2 S h.1 h.2.1)

private theorem rank_modular_eq (hS : S ∈ T.L ι) (hS' : S' ∈ T.L ι) :
    T.tonorm_structure_entropy_decomposition_determinant.atom_2 (S ⊔ S') + T.tonorm_structure_entropy_decomposition_determinant.atom_2 (S ⊓ S') = T.tonorm_structure_entropy_decomposition_determinant.atom_2 S + T.tonorm_structure_entropy_decomposition_determinant.atom_2 S' :=
  norm_structure_entropy_decomposition_determinant.rank_modular_eq ⟨S, hS⟩ ⟨S', hS'⟩
end ring_like_structure_on_relation

namespace sub_module_morphism_entropy_decomposition_determinant
variable {M : finite_strict_complete_distance.{0} ℚ} {T : ring_like_structure_on_relation} (b : sub_module_morphism_entropy_decomposition_determinant M T)

def integral_as_lub (y : M.F) (n : T.Sub Unit) : Prop := T.is_infimum_in_C (Set.range fun β => T.power_sum_product_bound (-β) (b.d_minus (y.step β))) n

variable {b} {y y' : M.F} {n n' : T.Sub Unit}

private theorem step_mem_chain (S : M.Sub Unit) : b.d_minus S ∈ T.C Unit := (b.pure S).1.1

theorem integral_as_lub.le (h : b.integral_as_lub y n) (β : ℝ) : T.power_sum_product_bound (-β) (b.d_minus (y.step β)) ≤ n := h.2.1 _ ⟨β, rfl⟩

theorem integral_as_lub.submodule_order_reflects_mod_p (h : b.integral_as_lub y n) : b.d_minus (y.step 0) ≤ n := by
  simpa only [neg_zero, ring_like_structure_on_relation.shift_zero_eq_id_shift_lift_convexity (step_mem_chain _)] using h.le 0

theorem integral_as_lub.mono (h : b.integral_as_lub y n) (h' : b.integral_as_lub y' n') (le : y ≤ y') : n ≤ n' :=
  h.2.2 _ h'.1 <| Set.forall_mem_range.2 fun β =>
    ((ring_like_structure_on_relation.shift_le_iff _ (step_mem_chain _) (step_mem_chain _)).2 (b.d_minus.mono (le β))).trans (h'.le β)

theorem integral_as_lub.is_unit_translation (h : b.integral_as_lub y n) (c : ℝ) : b.integral_as_lub (y.is_unit_translation c) (T.power_sum_product_bound (-c) n) := by
  have term : ∀ β, T.power_sum_product_bound (-(β + c)) (b.d_minus ((y.is_unit_translation c).step (β + c))) =
      T.power_sum_product_bound (-c) (T.power_sum_product_bound (-β) (b.d_minus (y.step β))) := fun β => by
    rw [step_function_structure_entropy_decomposition_determinant.shift_step_eq_translate, add_sub_cancel_right, ← ring_like_structure_on_relation.sum_le_exp_ge_two _ _ (step_mem_chain _), neg_add, add_comm]
  refine ⟨T.power_in_span _ _ h.1, ?_, fun B hB up => ?_⟩
  · refine Set.forall_mem_range.2 ((add_right_surjective c).forall.2 fun β => ?_)
    rw [term]
    exact (ring_like_structure_on_relation.shift_le_iff _ (T.power_in_span _ _ (step_mem_chain _)) h.1).2 (h.le β)
  · have back : B = T.power_sum_product_bound (-c) (T.power_sum_product_bound c B) := by rw [← ring_like_structure_on_relation.sum_le_exp_ge_two _ _ hB, neg_add_cancel, ring_like_structure_on_relation.shift_zero_eq_id_shift_lift_convexity hB]
    have h_nonvanishing_6 := T.power_in_span c B hB
    rw [back, ring_like_structure_on_relation.shift_le_iff _ h.1 h_nonvanishing_6]
    refine h.2.2 _ h_nonvanishing_6 (Set.forall_mem_range.2 fun    β => ?_)
    rw [← ring_like_structure_on_relation.shift_le_iff (-c) (T.power_in_span _ _ (step_mem_chain    _)) h_nonvanishing_6, ← back, ← term]
    exact up _ ⟨β + c, rfl⟩

variable (hm : M.top_val = 1)
include hm

theorem step_bound_zero : b.integral_as_lub 0 T.o := by
  have ho : T.o ∈ T.C Unit := matroid_structure_entropy_decomposition_determinant_2.Sub.sub_pow_unit_eq_id T.o ▸ ring_like_structure_on_relation.pow_in_class
  have top : b.d_minus (⊤ : M.Sub Unit) = T.o := (b.colon_top_eq_top hm).trans (matroid_structure_entropy_decomposition_determinant_2.Sub.sub_pow_unit_eq_id _)
  refine ⟨ho, Set.forall_mem_range.2 fun β => ?_, fun B _ up => ?_⟩
  · rw [step_function_structure_entropy_decomposition_determinant.zero_step_eq_ite]
    split_ifs with hβ
    · rw [top]
      exact T.pow_le_pow_of_le_exponent_algebraic_independence_heights_3 _ (neg_nonneg.2 hβ) _ ho
    · rw [b.lattice_map_bot_is_bot, ring_like_structure_on_relation.shift_bot_x]
      exact bot_le
  · simpa only [step_function_structure_entropy_decomposition_determinant.zero_step_eq_ite, le_refl, ite_true, top, neg_zero, ring_like_structure_on_relation.shift_zero_eq_id_shift_lift_convexity ho] using up _ ⟨0, rfl⟩

variable (b) in
theorem step_bound_exists (y : M.F) : ∃ n ∈ T.L Unit, b.integral_as_lub y n ∧ T.tonorm_structure_entropy_decomposition_determinant.atom_2 n = y.step_mean := by
  have mass : top_val (M.Sub Unit) = 1 := hm
  have e : (fun β => T.rank_in_subset (b.d_minus (y.step β)) - if β < 0 then (Fintype.card Unit : ℝ) else 0) =
      fun β => val (y.step β) - if β < 0 then entropy_decomposition_determinant.top_val (M.Sub Unit) else 0 := by
    simp only [(b.pure _).2, Fintype.card_unit, Nat.cast_one, mass, finite_strict_complete_distance.val_unfold]
  rw [step_function_structure_entropy_decomposition_determinant.value_equals_integral_of_step, ← e]
  exact ring_like_structure_on_relation.exists_lub_full_integral (fun β => (b.pure _).1) (fun _ _ le => b.d_minus.mono (y.anti le))
    (e ▸ step_function_structure_entropy_decomposition_determinant.integrable_step_minus_threshold y)

theorem integral_as_lub.mem_2 (h : b.integral_as_lub y n) : n ∈ T.L Unit :=
  let ⟨_, mem, h', _⟩ := b.step_bound_exists hm y
  ring_like_structure_on_relation.is_infimum_in_C.unique_2 h' h ▸ mem

theorem integral_as_lub.atom_2 (h : b.integral_as_lub y n) : T.tonorm_structure_entropy_decomposition_determinant.atom_2 n = y.step_mean :=
  let ⟨_, _, h', atom_2⟩ := b.step_bound_exists hm y
  ring_like_structure_on_relation.is_infimum_in_C.unique_2 h' h ▸ atom_2

theorem integral_as_lub.step_bound_join_zero (h : b.integral_as_lub y n) : b.integral_as_lub (y ⊔ 0) (n ⊔ T.o) := by
  have zero := step_bound_zero (b := b) hm
  obtain ⟨N, -, hN, -⟩ := b.step_bound_exists hm (y ⊔ 0)
  suffices e : N = n ⊔ T.o from e ▸ hN
  refine le_antisymm (hN.2.2 _ ((T.C _).sup_mem h.1 zero.1) (Set.forall_mem_range.2 fun β => ?_))
    (sup_le (h.mono hN le_sup_left) (zero.mono hN le_sup_right))
  have term := zero.le β
  rw [step_function_structure_entropy_decomposition_determinant.zero_step_eq_ite] at term
  rw [step_function_structure_entropy_decomposition_determinant.sup_step_distrib, step_function_structure_entropy_decomposition_determinant.zero_step_eq_ite]
  split_ifs at term ⊢
  · exact le_sup_of_le_right (by rwa [sup_top_eq])
  · exact le_sup_of_le_left (by simpa only [sup_bot_eq] using h.le β)

theorem integral_as_lub.step_bound_meet_zero_tower (h : b.integral_as_lub y n) : T.tonorm_structure_entropy_decomposition_determinant.atom_2 (n ⊓ T.o) = (y ⊓ 0).step_mean := by
  have zero := step_bound_zero (b := b) hm
  have e := ring_like_structure_on_relation.rank_modular_eq (h.mem_2 hm) (zero.mem_2 hm)
  rw [(h.step_bound_join_zero hm).atom_2 hm, h.atom_2 hm, zero.atom_2 hm] at e
  linarith [step_function_structure_entropy_decomposition_determinant.add_add_entropy_decomposition_determinant y 0]

theorem integral_as_lub.combine_x (h : b.integral_as_lub y n) (h' : b.integral_as_lub y' n') (e : (y ⊔ y').step_mean ≤ T.tonorm_structure_entropy_decomposition_determinant.atom_2 (n ⊔ n')) :
    b.integral_as_lub (y ⊓ y') (n ⊓ n') := by
  obtain ⟨m, mem, hm', atom_2⟩ := b.step_bound_exists hm (y ⊓ y')
  refine ring_like_structure_on_relation.eq_of_le_and_rank_le_shift_lift_convexity mem ((T.L _).inf_mem (h.mem_2 hm) (h'.mem_2 hm))
    (le_inf (hm'.mono h inf_le_left) (hm'.mono h' inf_le_right)) ?_ ▸ hm'
  have val_add_lattice := ring_like_structure_on_relation.rank_modular_eq (h.mem_2 hm) (h'.mem_2 hm)
  rw [h.atom_2 hm, h'.atom_2 hm] at val_add_lattice
  linarith [step_function_structure_entropy_decomposition_determinant.add_add_entropy_decomposition_determinant y y']

theorem integral_as_lub.step_bound_meet_step_zero (h : b.integral_as_lub y n) (h' : b.integral_as_lub y' n')
    (e : (y ⊔ y').step_mean ≤ T.tonorm_structure_entropy_decomposition_determinant.atom_2 (n ⊔ n')) : b.d_minus (y.step 0 ⊔ y'.step 0) ≤ n ⊓ T.o ⊔ n' ⊓ T.o := by
  have ho := (step_bound_zero (b := b) hm).mem_2 hm
  have hn := (T.L _).inf_mem (h.mem_2 hm) ho
  have hn' := (T.L _).inf_mem (h'.mem_2 hm) ho
  obtain ⟨N, mem, hN, -⟩ := b.step_bound_exists hm (y ⊔ y')
  have eq : n ⊓ T.o ⊔ n' ⊓ T.o = N ⊓ T.o := by
    refine ring_like_structure_on_relation.eq_of_le_and_rank_le_shift_lift_convexity ((T.L _).sup_mem hn hn') ((T.L _).inf_mem mem ho)
      (sup_le (inf_le_inf_right _ (h.mono hN le_sup_left)) (inf_le_inf_right _ (h'.mono hN le_sup_right))) ?_
    have val_add_lattice := ring_like_structure_on_relation.rank_modular_eq hn hn'
    have h_add_entropy_decomp := step_function_structure_entropy_decomposition_determinant.add_add_entropy_decomposition_determinant (y ⊓ 0) (y' ⊓ 0)
    rw [← inf_inf_distrib_right, h.step_bound_meet_zero_tower hm, h'.step_bound_meet_zero_tower hm, (h.combine_x hm h' e).step_bound_meet_zero_tower hm] at val_add_lattice
    rw [← inf_inf_distrib_right, ← step_function_structure_entropy_decomposition_determinant.join_meet_zero_distrib] at h_add_entropy_decomp
    rw [hN.step_bound_meet_zero_tower hm]
    linarith
  rw [eq]
  exact le_inf hN.submodule_order_reflects_mod_p ((b.pure _).1.2.1.trans (matroid_structure_entropy_decomposition_determinant_2.Sub.sub_pow_unit_eq_id _).le)
end sub_module_morphism_entropy_decomposition_determinant

end entropy_decomposition_determinant
