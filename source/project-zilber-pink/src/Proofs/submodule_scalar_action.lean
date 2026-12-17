module
public import Proofs.submodule_matrix_evaluation
public import Proofs.submodule_relation_properties

@[expose] public section

open Filter Topology Matrix
open scoped ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant

namespace matroid_structure_entropy_decomposition_determinant_4.Sub
variable {R : Type} [CommRing R] {M : matroid_structure_entropy_decomposition_determinant_4.{0} R} {ι κ : Type} [Fintype ι] [Fintype κ]

open Classical in
def smul (q : R) (S : M.Sub ι) : M.Sub ι := S.map (q • 1)

theorem sub_smul_eq_map_diag [DecidableEq ι] (q : R) (S : M.Sub ι) : S.smul q = S.map (q • (1 : Matrix ι ι R)) :=
  sub_ext_submodule_lattice_operations fun y => by simp [smul, Sub.map, matrix_vec_mul_smul]
theorem sub_smul_mem_iff {q : R} {S : M.Sub ι} {y} : y ∈ (S.smul q).1 ↔ ∃ x ∈ S.1, q • x = y := by
  simp [smul, Sub.map, matrix_vec_mul_smul]
theorem smul_monotone (q : R) (S : M.Sub ι) : S.smul q ≤ S := fun y hy => by
  obtain ⟨x, hx, rfl⟩ := sub_smul_mem_iff.1 hy; exact S.1.smul_mem q hx
theorem sub_smul_sup_distrib (q : R) (S S' : M.Sub ι) : (S ⊔ S').smul q = S.smul q ⊔ S'.smul q :=
  Subtype.ext (Submodule.map_sup S.1 S'.1 _)
theorem sub_smul_one_eq_self (S : M.Sub ι) : S.smul 1 = S := sub_ext_submodule_lattice_operations fun y => by simp [sub_smul_mem_iff]
theorem sub_smul_mul_distrib (p q : R) (S : M.Sub ι) : S.smul (p * q) = (S.smul q).smul p :=
  sub_ext_submodule_lattice_operations fun y => by simp [sub_smul_mem_iff, mul_smul]
theorem sub_smul_map_commute (q : R) (t : Matrix κ ι R) (S : M.Sub ι) : (S.map t).smul q = (S.smul q).map t :=
  sub_ext_submodule_lattice_operations fun y => by simp [sub_smul_mem_iff]
theorem sub_smul_prod_commute (q : R) (S : M.Sub ι) (B : M.Sub κ) : (S.sum_submodule B).smul q = (S.smul q).sum_submodule (B.smul q) := by
  refine sub_ext_submodule_lattice_operations fun y => ⟨fun hy => ?_, fun ⟨h₁, h₂⟩ => ?_⟩
  · obtain ⟨x, ⟨h₁, h₂⟩, rfl⟩ := sub_smul_mem_iff.1 hy
    exact ⟨sub_smul_mem_iff.2 ⟨_, h₁, rfl⟩, sub_smul_mem_iff.2 ⟨_, h₂, rfl⟩⟩
  · obtain ⟨a, ha, idempotent_commutes_with_a⟩ := sub_smul_mem_iff.1 h₁
    obtain ⟨b, hb, prime_bound⟩ := sub_smul_mem_iff.1 h₂
    exact sub_smul_mem_iff.2 ⟨Sum.elim a b, ⟨ha, hb⟩, funext (Sum.rec (congrFun idempotent_commutes_with_a) (congrFun prime_bound))⟩
theorem sub_smul_pow_commute (q : R) (U : M.Sub Unit) : (U.pow ι).smul q = (U.smul q).pow ι := by
  refine sub_ext_submodule_lattice_operations fun y => ⟨fun hy => ?_, fun hy => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := sub_smul_mem_iff.1 hy
    exact mem_sub_pow.2 fun i => sub_smul_mem_iff.2 ⟨_, mem_sub_pow.1 hx i, rfl⟩
  · choose a ha e using fun i => sub_smul_mem_iff.1 (mem_sub_pow.1 hy i)
    exact sub_smul_mem_iff.2 ⟨fun i => a i (), mem_sub_pow.2 ha, funext fun i => congrFun (e i) ()⟩
theorem sub_smul_inf_map_commute [DecidableEq κ] {q : R} (t : Matrix κ ι R) {S : M.Sub ι} {B : M.Sub κ}
    (h : (S.map t ⊔ B) ⊓ preimage_2 (q • (1 : Matrix κ κ R)) ⊥ = ⊥) :
    (S ⊓ B.preimage_2 t).smul q = S.smul q ⊓ (B.smul q).preimage_2 t := by
  refine sub_ext_submodule_lattice_operations fun y => ⟨fun hy => ?_, fun ⟨hy, hy'⟩ => ?_⟩
  · obtain ⟨x, ⟨hx, hx'⟩, rfl⟩ := sub_smul_mem_iff.1 hy
    exact ⟨sub_smul_mem_iff.2 ⟨x, hx, rfl⟩, sub_smul_mem_iff.2 ⟨_, hx', (map_smul _ q x).symm⟩⟩
  obtain ⟨x, hx, rfl⟩ := sub_smul_mem_iff.1 hy
  obtain ⟨b, hb, prime_bound⟩ := sub_smul_mem_iff.1 hy'
  have hz : multiplicative_action_instance M.W t x - b ∈ (⊥ : M.Sub κ).1 :=
    h ▸ ⟨sub_mem (Submodule.mem_sup_left ⟨x, hx, rfl⟩) (Submodule.mem_sup_right hb), by simp [matrix_vec_mul_smul, smul_sub, prime_bound]⟩
  exact sub_smul_mem_iff.2 ⟨x, ⟨hx, show multiplicative_action_instance M.W t x ∈ B.1 from sub_eq_zero.1 (mem_bot_iff_x.1 hz) ▸ hb⟩, rfl⟩
theorem sub_coprime_decompose {p q : R} (h : IsCoprime p q) (S : M.Sub ι) : S ≤ S.smul p ⊔ S.smul q := by
  obtain ⟨a, b, e⟩ := h
  refine fun x hx => sub_sup_mem_iff.2 ⟨_, sub_smul_mem_iff.2 ⟨a • x, S.1.smul_mem a hx, rfl⟩, _,
    sub_smul_mem_iff.2 ⟨b • x, S.1.smul_mem b hx, rfl⟩, ?_⟩
  rw [smul_smul, smul_smul, ← add_smul, mul_comm p, mul_comm q, e, one_smul]
end matroid_structure_entropy_decomposition_determinant_4.Sub

namespace ring_like_structure_on_relation
open matroid_structure_entropy_decomposition_determinant_4.Sub
variable {T : ring_like_structure_on_relation} {ι κ : Type} [Fintype ι] [Fintype κ] {S S' : T.Sub ι} {q : ℤ} {t : ℝ}

theorem sub_smul_mem_closure (q : ℤ) (hS : S ∈ T.C ι) : S.smul q ∈ T.C ι := T.map_preserves _ _ hS
theorem map_smul_commute (t : ℝ) (q : ℤ) (hS : S ∈ T.C ι) : T.nat_poly_bound_growth_bound_predicates t (S.smul q) = (T.nat_poly_bound_growth_bound_predicates t S).smul q := phi_map_matrix_commutes t _ hS
private theorem rel_smul_le_rel (q : ℤ) (X Y : T.Sub ι) : T.rel (X.smul q) (Y.smul q) ≤ T.rel X Y := by
  classical
  rw [sub_smul_eq_map_diag, sub_smul_eq_map_diag, T.todistance_structure_entropy_decomposition_determinant.rel_map_both_sides]; exact T.todistance_structure_entropy_decomposition_determinant.rel_antitone_right_submodule_relation_properties _ le_sup_left

variable (T q t) in
structure good_shift_structure (S : T.Sub ι) : Prop where
  mem : S ∈ T.C ι
  eq : S.smul q = T.nat_poly_bound_growth_bound_predicates t S

namespace good_shift_structure
theorem nat_poly_bound_growth_bound_predicates (h : T.good_shift_structure q t S) (s : ℝ) : T.good_shift_structure q t (T.nat_poly_bound_growth_bound_predicates s S) :=
  ⟨T.power_in_span s S h.mem, by rw [← map_smul_commute s q h.mem, h.eq, ← add_apply_2 _ _ h.mem, ← add_apply_2 _ _ h.mem, add_comm]⟩
theorem height_sup_le_bounded_arithmetic_instances_3 (h : T.good_shift_structure q t S) (h' : T.good_shift_structure q t S') : T.good_shift_structure q t (S ⊔ S') :=
  ⟨(T.C ι).supClosed h.mem h'.mem, by rw [sub_smul_sup_distrib, h.eq, h'.eq, sup_shift_lift_convexity t h.mem h'.mem]⟩
theorem map (h : T.good_shift_structure q t S) (g : Matrix κ ι ℤ) : T.good_shift_structure q t (S.map g) :=
  ⟨T.map_preserves g S h.mem, by rw [sub_smul_map_commute, h.eq, phi_map_matrix_commutes t g h.mem]⟩
theorem sum_submodule (h : T.good_shift_structure q t S) {B : T.Sub κ} (h' : T.good_shift_structure q t B) : T.good_shift_structure q t (S.sum_submodule B) :=
  ⟨T.sum_submodule_mem_2 S h.mem B h'.mem, by rw [sub_smul_prod_commute, h.eq, h'.eq, translate_preserves_operation t h.mem h'.mem]⟩
theorem pow {U : T.Sub Unit} (h : T.good_shift_structure q t U) (ι : Type) [Fintype ι] : T.good_shift_structure q t (U.pow ι) :=
  ⟨ring_like_structure_on_relation.pow_mem_closed h.mem, by rw [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_smul_pow_commute, h.eq, power_le_exp_ge_two t h.mem]⟩

variable (ho : T.good_shift_structure q t T.o)
include ho
theorem inf_complement_bot [DecidableEq ι] (h : T.good_shift_structure q t S) : S ⊓ preimage_2 (q • (1 : Matrix ι ι ℤ)) ⊥ = ⊥ := by
  refine le_bot_iff.1 (le_of_shift_le (T.inf_map_2 _ S h.mem ⊥ (T.bot_mem' ι)) (T.bot_mem' ι) fun φ => ?_)
  have hP := (ho.pow ι).nat_poly_bound_growth_bound_predicates φ
  have hA := h.height_sup_le_bounded_arithmetic_instances_3 hP
  have e := T.todistance_structure_entropy_decomposition_determinant.rel_decomposition_map (q • (1 : Matrix ι ι ℤ)) (le_sup_right : T.nat_poly_bound_growth_bound_predicates φ (T.o.pow ι) ≤ S ⊔ _)
  rw [← sub_smul_eq_map_diag, ← sub_smul_eq_map_diag, hA.eq, hP.eq, rel_scaled_by_t t hA.mem hP.mem] at e
  have fin := relation_finite_on_levels (shift_maps_into_level_set φ h.mem) (eval_of_le_member_in_le φ (T.o_in_C_unit ι))
  have z := (ENNReal.add_right_inj fin).1 (e.symm.trans (add_zero _).symm)
  exact (inf_le_inf_right _ le_sup_left).trans ((T.strict z).trans le_sup_right)
theorem inf_map_2 (h : T.good_shift_structure q t S) (g : Matrix κ ι ℤ) {B : T.Sub κ} (h' : T.good_shift_structure q t B) :
    T.good_shift_structure q t (S ⊓ B.preimage_2 g) := by
  classical
  refine ⟨T.inf_map_2 g S h.mem B h'.mem, ?_⟩
  rw [sub_smul_inf_map_commute g (inf_complement_bot ho ((h.map g).height_sup_le_bounded_arithmetic_instances_3 h')), h.eq, h'.eq, translate_inf_matrix_action t g h.mem h'.mem]
theorem eval {A : Type} {U : A → T.Sub Unit} (hU : ∀ a, T.good_shift_structure q t (U a)) (e : FullRankSubmoduleExpression ℤ A ι) :
    T.good_shift_structure q t (e.eval U) := by
  induction e with
  | gen a => exact hU a
  | sum_submodule e e' ih ih' => exact ih.sum_submodule ih'
  | map g _ e ih => exact ih.map g
  | mixed_transform g e e' ih ih' => exact inf_map_2 ho ih g ih'
theorem of_L {A : Type} {U : A → T.Sub Unit} (gen : T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.field_data U) (hU : ∀ a, T.good_shift_structure q t (U a))
    (hS : S ∈ T.L ι) : T.good_shift_structure q t S := by
  have hC := T.pointwise_bound ι hS
  refine ⟨hC, le_antisymm (T.tostrict_complete_distance.rel_le_all_eps_imp_le fun ε hε => ?_)
    (T.tostrict_complete_distance.rel_le_all_eps_imp_le fun ε hε => ?_)⟩ <;> obtain ⟨e, he⟩ := gen.2 ι S hS ε hε
  · have hE := eval ho hU e
    refine (T.rel_triangle_ineq _ ((e.eval U).smul q) _).trans ((add_le_add (rel_smul_le_rel q S _) ?_).trans he.le)
    rw [hE.eq, rel_scaled_by_t t hE.mem hC]
  · have hE := eval ho hU e
    refine (T.rel_triangle_ineq _ ((e.eval U).smul q) _).trans ((add_le_add ?_ (rel_smul_le_rel q _ S)).trans he.le)
    rw [hE.eq, rel_scaled_by_t t hC hE.mem]
theorem of_C {A : Type} {U : A → T.Sub Unit} (gen : T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.field_data U) (hU : ∀ a, T.good_shift_structure q t (U a))
    (hS : S ∈ T.C ι) : T.good_shift_structure q t S := by
  have hW : ∀ ψ : ℝ, T.holds_for_small_eta ψ (S.smul q) = T.holds_for_small_eta ψ (T.nat_poly_bound_growth_bound_predicates t S) := fun ψ => by
    have hP := (ho.pow ι).nat_poly_bound_growth_bound_predicates (ψ - t)
    have hw := (of_L ho gen hU (shift_maps_into_level_set (ψ - t) hS)).eq
    unfold holds_for_small_eta at hw ⊢
    rwa [sub_smul_sup_distrib, hP.eq, sup_shift_lift_convexity t hS hP.mem, ← add_apply_2 _ _ pow_in_class, add_sub_cancel] at hw
  exact ⟨hS, le_antisymm (le_of_shift_le (sub_smul_mem_closure q hS) (T.power_in_span t S hS) fun φ => hW φ ▸ shift_zero_le_id _ _)
    (le_of_shift_le (T.power_in_span t S hS) (sub_smul_mem_closure q hS) fun φ => hW φ ▸ shift_zero_le_id _ _)⟩
end good_shift_structure

theorem rel_iterate_tendsto_zero (hS : S ∈ T.C ι) (φ : ℝ) :
    Tendsto (fun k : ℕ => T.rel (T.nat_poly_bound_growth_bound_predicates k S) (T.nat_poly_bound_growth_bound_predicates φ (T.o.pow ι))) atTop (𝓝 0) := by
  have drop_prefix_x := T.tails _ (shift_maps_into_level_set 0 hS)
  have tl' : Tendsto (fun ψ : ℝ => T.rel (T.holds_for_small_eta 0 S) (T.nat_poly_bound_growth_bound_predicates (-ψ) (T.o.pow ι))) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds drop_prefix_x (fun _ => zero_le) fun _ => le_self_add
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tl'.comp (tendsto_atTop_add_const_right _ (-φ) tendsto_natCast_atTop_atTop)) (fun _ => zero_le) fun k => ?_
  have e : T.nat_poly_bound_growth_bound_predicates φ (T.o.pow ι) = T.nat_poly_bound_growth_bound_predicates k (T.nat_poly_bound_growth_bound_predicates (-((k : ℝ) + -φ)) (T.o.pow ι)) := by
    rw [← add_apply_2 _ _ pow_in_class]; congr 1; ring
  show _ ≤ T.rel (T.holds_for_small_eta 0 S) (T.nat_poly_bound_growth_bound_predicates (-((k : ℝ) + -φ)) (T.o.pow ι))
  rw [e, rel_scaled_by_t _ hS (T.power_in_span _ _ pow_in_class)]
  exact T.todistance_structure_entropy_decomposition_determinant.rel_mono_left_modular_lattice_metric_3 (shift_zero_le_id 0 S) _

section Prime
variable {ℓ : ℕ} (h : ∀ {ι : Type} [Fintype ι], ∀ S ∈ T.C ι, S.smul (ℓ : ℤ) = T.nat_poly_bound_growth_bound_predicates 1 S)
include h
theorem smul_pow_eq_iterate (hS : S ∈ T.C ι) (k : ℕ) : S.smul ((ℓ : ℤ) ^ k) = T.nat_poly_bound_growth_bound_predicates k S := by
  induction k with
  | zero => simp [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_smul_one_eq_self, shift_zero_eq_id_shift_lift_convexity hS]
  | succ k ih =>
    rw [pow_succ', matroid_structure_entropy_decomposition_determinant_4.Sub.sub_smul_mul_distrib, ih, h _ (T.power_in_span _ _ hS), ← add_apply_2 _ _ hS]
    congr 1; push_cast; ring
theorem smul_coprime_id (hq : IsCoprime q ℓ) (hS : S ∈ T.C ι) : S.smul q = S := by
  refine le_antisymm (smul_monotone q S) (le_of_shift_le hS (sub_smul_mem_closure q hS) fun φ => T.strict ?_)
  refine le_antisymm (ge_of_tendsto' (rel_iterate_tendsto_zero hS φ) fun k => ?_) zero_le
  calc T.rel S (T.holds_for_small_eta φ (S.smul q)) ≤ T.rel (S.smul q ⊔ T.nat_poly_bound_growth_bound_predicates k S) (S.smul q ⊔ T.nat_poly_bound_growth_bound_predicates φ (T.o.pow ι)) :=
        T.todistance_structure_entropy_decomposition_determinant.rel_mono_left_modular_lattice_metric_3 (by rw [← smul_pow_eq_iterate h hS k]; exact sub_coprime_decompose hq.pow_right S) _
    _ ≤ T.rel (S.smul q) (S.smul q) + T.rel (T.nat_poly_bound_growth_bound_predicates k S) (T.nat_poly_bound_growth_bound_predicates φ (T.o.pow ι)) := T.todistance_structure_entropy_decomposition_determinant.rel_sup_add_le _ _ _ _
    _ = _ := by rw [T.todistance_structure_entropy_decomposition_determinant.rel_self_zero_ultrafilter_limit_completeness, zero_add]
theorem prime_implies_shift_lift_convexity_3 (hℓ : ℓ.Prime) : T.scalar_map_padic_val_property ℓ := by
  intro ι _ _ S hS q hq
  have hp := Nat.prime_iff_prime_int.mp hℓ
  obtain ⟨r, hr, hnd⟩ := (FiniteMultiplicity.of_prime_left hp hq).exists_eq_pow_mul_and_not_dvd
  rw [← sub_smul_eq_map_diag, padicValInt.of_ne_one_ne_zero, ← smul_pow_eq_iterate h hS]
  nth_rw 1 [hr]
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_smul_mul_distrib, smul_coprime_id h (hp.coprime_iff_not_dvd.2 hnd).symm hS]
end Prime
end ring_like_structure_on_relation

end entropy_decomposition_determinant
