module

public import Proofs.matrix_eval_decomposition
public import Proofs.submodule_rel_tendsto

@[expose] public section

open Filter Topology Matrix
open scoped ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant

namespace matroid_structure_entropy_decomposition_determinant_2.Sub
variable {R : Type} [CommRing R] {M : matroid_structure_entropy_decomposition_determinant_2.{0} R} {ι κ : Type} [Fintype ι] [Fintype κ]

open Classical in
def smul (q : R) (S : M.Sub ι) : M.Sub ι := S.map (q • 1)

theorem submodule_smul_eq_map [DecidableEq ι] (q : R) (S : M.Sub ι) : S.smul q = S.map (q • (1 : Matrix ι ι R)) := by
  unfold smul
  congr!
theorem submodule_smul_mem_iff {q : R} {S : M.Sub ι} {y} : y ∈ (S.smul q).1 ↔ ∃ x ∈ S.1, q • x = y := by
  simp only [smul, mem_sub_map, matrix_toLin_smul_apply, mulVec_one_x]
theorem submodule_smul_le_self (q : R) (S : M.Sub ι) : S.smul q ≤ S := fun _ hy =>
  let ⟨_, hx, e⟩ := submodule_smul_mem_iff.1 hy
  e ▸ S.1.smul_mem q hx
theorem submodule_smul_sup (q : R) (S S' : M.Sub ι) : (S ⊔ S').smul q = S.smul q ⊔ S'.smul q := map_sup_2 _ S S'
theorem submodule_smul_one_eq_self (S : M.Sub ι) : S.smul 1 = S := by classical rw [submodule_smul_eq_map, one_smul, sub_map_one]
theorem submodule_smul_mul (p q : R) (S : M.Sub ι) : S.smul (p * q) = (S.smul q).smul p := by
  classical simp only [submodule_smul_eq_map, map_map_composition_hahn_series_coefficients_and_embeddings, Matrix.smul_mul, Matrix.one_mul, smul_smul]
theorem submodule_smul_map_commute (q : R) (t : Matrix κ ι R) (S : M.Sub ι) : (S.map t).smul q = (S.smul q).map t := by
  classical simp only [submodule_smul_eq_map, map_map_composition_hahn_series_coefficients_and_embeddings, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
theorem submodule_smul_kronecker (q : R) (S : M.Sub ι) (B : M.Sub κ) : (S.Sub_sum B).smul q = (S.smul q).Sub_sum (B.smul q) := by
  classical
  rw [submodule_smul_eq_map, submodule_smul_eq_map, submodule_smul_eq_map, ← sub_map_fromBlocks, ← fromBlocks_one, fromBlocks_smul, smul_zero, smul_zero]
theorem submodule_smul_pow (q : R) (U : M.Sub Unit) : (U.pow ι).smul q = (U.smul q).pow ι := by
  refine ext_of_mem fun y => ?_
  simp only [submodule_smul_mem_iff, mem_sub_pow]
  refine ⟨fun ⟨x, hx, e⟩ i => ⟨_, hx i, e ▸ rfl⟩, fun h => ?_⟩
  choose x hx e using h
  exact ⟨fun i => x i (), hx, funext fun i => congrFun (e i) ()⟩
theorem submodule_smul_inf_comap [DecidableEq κ] {q : R} (t : Matrix κ ι R) {S : M.Sub ι} {B : M.Sub κ}
    (h : (S.map t ⊔ B) ⊓ reindex_T (q • (1 : Matrix κ κ R)) ⊥ = ⊥) :
    (S ⊓ B.reindex_T t).smul q = S.smul q ⊓ (B.smul q).reindex_T t := by
  refine ext_of_mem fun y => ?_
  simp only [submodule_smul_mem_iff, mem_submodule_inf_iff, mem_sub_comap]
  constructor
  · rintro ⟨x, ⟨hx, hx'⟩, rfl⟩
    exact ⟨⟨x, hx, rfl⟩, _, hx', (map_smul _ _ _).symm⟩
  · rintro ⟨⟨x, hx, rfl⟩, b, hb, e⟩
    have : base_tag_true M.W t x - b ∈ (⊥ : M.Sub κ).1 := h ▸ mem_submodule_inf_iff.2
      ⟨Submodule.sub_mem_sup ⟨x, hx, rfl⟩ hb, mem_sub_comap.2 (mem_submodule_bot_iff.2 (by
        rw [matrix_toLin_smul_apply, mulVec_one_x, smul_sub, e, map_smul, sub_self]))⟩
    exact ⟨x, ⟨hx, sub_eq_zero.1 (mem_submodule_bot_iff.1 this) ▸ hb⟩, rfl⟩
theorem submodule_coprime_cover {p q : R} (h : IsCoprime p q) (S : M.Sub ι) : S ≤ S.smul p ⊔ S.smul q := by
  obtain ⟨a, b, e⟩ := h
  refine fun x hx => submodule_sup_mem_iff.2
    ⟨_, submodule_smul_mem_iff.2 ⟨_, S.1.smul_mem a hx, rfl⟩, _, submodule_smul_mem_iff.2 ⟨_, S.1.smul_mem b hx, rfl⟩, ?_⟩
  rw [smul_smul, smul_smul, ← add_smul, mul_comm p, mul_comm q, e, one_smul]
end matroid_structure_entropy_decomposition_determinant_2.Sub

namespace ring_like_structure_on_relation
open matroid_structure_entropy_decomposition_determinant_2.Sub
variable {T : ring_like_structure_on_relation} {ι κ : Type} [Fintype ι] [Fintype κ] {S S' : T.Sub ι} {q : ℤ} {t : ℝ}

theorem int_smul_preserves_chain (q : ℤ) (hS : S ∈ T.C ι) : S.smul q ∈ T.C ι := T.map_preserves _ S hS
theorem powered_norm_smul (t : ℝ) (q : ℤ) (hS : S ∈ T.C ι) : T.power_2 t (S.smul q) = (T.power_2 t S).smul q := shift_map_shift_lift_convexity t _ hS

variable (T q t) in
structure good_shift_structure (S : T.Sub ι) : Prop where
  mem : S ∈ T.C ι
  eq : S.smul q = T.power_2 t S

namespace good_shift_structure
theorem power_2 (h : T.good_shift_structure q t S) (s : ℝ) : T.good_shift_structure q t (T.power_2 s S) :=
  ⟨T.power_in_span_2 s S h.mem, by rw [← powered_norm_smul s q h.mem, h.eq, ← power_additive_equiv _ _ h.mem, ← power_additive_equiv _ _ h.mem, add_comm]⟩
theorem sup_2 (h : T.good_shift_structure q t S) (h' : T.good_shift_structure q t S') : T.good_shift_structure q t (S ⊔ S') :=
  ⟨(T.C ι).sup_mem h.mem h'.mem, by rw [submodule_smul_sup, h.eq, h'.eq, shift_sup_x t h.mem h'.mem]⟩
theorem map (h : T.good_shift_structure q t S) (g : Matrix κ ι ℤ) : T.good_shift_structure q t (S.map g) :=
  ⟨T.map_preserves g S h.mem, by rw [submodule_smul_map_commute, h.eq, shift_map_shift_lift_convexity t g h.mem]⟩
theorem Sub_sum (h : T.good_shift_structure q t S) {B : T.Sub κ} (h' : T.good_shift_structure q t B) : T.good_shift_structure q t (S.Sub_sum B) :=
  ⟨T.sum_submodule_mem_2 S h.mem B h'.mem, by rw [submodule_smul_kronecker, h.eq, h'.eq, shift_transpose t h.mem h'.mem]⟩
theorem pow {U : T.Sub Unit} (h : T.good_shift_structure q t U) (ι : Type) [Fintype ι] : T.good_shift_structure q t (U.pow ι) :=
  ⟨beta_pow_bound h.mem, by rw [matroid_structure_entropy_decomposition_determinant_2.Sub.submodule_smul_pow, h.eq, eval_commutes_with_pow t h.mem]⟩

variable (ho : T.good_shift_structure q t T.o)
include ho
theorem is_q_t_inf_smul_eq_bot [DecidableEq ι] (h : T.good_shift_structure q t S) : S ⊓ reindex_T (q • (1 : Matrix ι ι ℤ)) ⊥ = ⊥ := by
  refine le_bot_iff.1 (le_of_forall_shift_le (T.inf_map_2 _ S h.mem ⊥ (T.bot_mem' ι)) (T.bot_mem' ι) fun φ => ?_)
  have hB := (ho.pow ι).power_2 φ
  have hS := h.sup_2 hB
  have e := T.rel_decomposition_submodule_relation_properties (q • (1 : Matrix ι ι ℤ)) (le_sup_right : T.power_2 φ (T.o.pow ι) ≤ S ⊔ _)
  rw [← submodule_smul_eq_map, ← submodule_smul_eq_map, hB.eq, hS.eq, rel_scaled_by_t t hS.mem hB.mem] at e
  have fin := rel_finite_on_level_set (shift_maps_into_level_set φ h.mem) (eval_of_le_member_in_le φ (T.T_o_in_C_unit ι))
  have e₀ := (ENNReal.add_right_inj fin).1 ((add_zero _).trans e)
  exact (inf_le_inf_right _ le_sup_left).trans ((T.strict e₀.symm).trans le_sup_right)
theorem inf_map_2 (h : T.good_shift_structure q t S) (g : Matrix κ ι ℤ) {B : T.Sub κ} (h' : T.good_shift_structure q t B) :
    T.good_shift_structure q t (S ⊓ B.reindex_T g) := by
  classical
  exact ⟨T.inf_map_2 g S h.mem B h'.mem, by
    rw [submodule_smul_inf_comap g (ho.is_q_t_inf_smul_eq_bot ((h.map g).sup_2 h')), h.eq, h'.eq, shift_inf_comap_shift_lift_convexity t g h.mem h'.mem]⟩
theorem eval {A : Type} {U : A → T.Sub Unit} (hU : ∀ a, T.good_shift_structure q t (U a)) (e : FullRankSubmoduleExpression ℤ A ι) :
    T.good_shift_structure q t (e.eval U) := by
  induction e with
  | gen a => exact hU a
  | Sub_sum _ _ ih ih' => exact ih.Sub_sum ih'
  | map g _ _ ih => exact ih.map g
  | mixed_transform g _ _ ih ih' => exact ho.inf_map_2 ih g ih'
theorem is_q_t_of_mem_L {A : Type} {U : A → T.Sub Unit} (gen : T.tonorm_structure_entropy_decomposition_determinant.good_element_structure_derivation_valuation_approximation U) (hU : ∀ a, T.good_shift_structure q t (U a))
    (hS : S ∈ T.L ι) : T.good_shift_structure q t S := by
  have hC := T.pointwise_bound ι hS
  refine ⟨hC, le_antisymm ?_ ?_⟩
  all_goals
    refine T.le_of_rel_le_all_eps fun ε hε => ?_
    obtain ⟨e, he⟩ := gen.2 ι S hS ε hε
    have hE := ho.eval hU e
    refine (T.rel_triangle_inequality_modular_lattice_metric_3 _ ((e.eval U).smul q) _).trans (le_trans (add_le_add ?_ ?_) he.le)
  · exact T.rel_le_of_monotone_val_preserving _ _ _
  · rw [hE.eq, rel_scaled_by_t t hE.mem hC]
  · rw [hE.eq, rel_scaled_by_t t hC hE.mem]
  · exact T.rel_le_of_monotone_val_preserving _ _ _
theorem is_q_t_of_mem_C {A : Type} {U : A → T.Sub Unit} (gen : T.tonorm_structure_entropy_decomposition_determinant.good_element_structure_derivation_valuation_approximation U) (hU : ∀ a, T.good_shift_structure q t (U a))
    (hS : S ∈ T.C ι) : T.good_shift_structure q t S := by
  have hw : ∀ φ, (T.shift_join φ S).smul q = T.power_2 t (T.shift_join φ S) := fun φ => (ho.is_q_t_of_mem_L gen hU (shift_maps_into_level_set φ hS)).eq
  have hq := int_smul_preserves_chain q hS
  have ht := T.power_in_span_2 t S hS
  refine ⟨hS, le_antisymm (le_of_forall_shift_le hq ht fun φ => ?_) (le_of_forall_shift_le ht hq fun φ => ?_)⟩
  · rw [shift_join, T.shift_sup_decomposition_filtration_submodule_transfer_2 t φ S hS, ← shift_join, ← hw]
    exact sub_map_mono _ (f_monotone_in_scaling _ S)
  · refine ((shift_le_iff t hS (shift_maps_into_C φ hS)).2 (f_monotone_in_scaling φ S)).trans ?_
    rw [← hw, shift_join, submodule_smul_sup]
    exact sup_le_sup_left (submodule_smul_le_self _ _) _
end good_shift_structure

theorem rel_scaled_pow_tendsto_zero (hS : S ∈ T.C ι) (φ : ℝ) :
    Tendsto (fun k : ℕ => T.rel (T.power_2 k S) (T.power_2 φ (T.o.pow ι))) atTop (𝓝 0) := by
  have h := (T.tails _ (shift_maps_into_level_set 0 hS)).comp
    (tendsto_atTop_add_const_right _ (-φ) (tendsto_natCast_atTop_atTop (R := ℝ)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le) fun k => ?_
  refine le_trans ?_ le_self_add
  rw [show φ = k + -(k + -φ) by ring, power_additive_equiv _ _ pow_in_class, rel_scaled_by_t _ hS (T.power_in_span_2 _ _ pow_in_class)]
  simpa using T.rel_mono_left_modular_lattice_metric_2 (f_monotone_in_scaling 0 S) _

section Prime
variable {ℓ : ℕ} (h : ∀ {ι : Type} [Fintype ι], ∀ S ∈ T.C ι, S.smul (ℓ : ℤ) = T.power_2 1 S)
include h
theorem smul_pow_eq_scale (hS : S ∈ T.C ι) (k : ℕ) : S.smul ((ℓ : ℤ) ^ k) = T.power_2 k S := by
  induction k with
  | zero => rw [pow_zero, matroid_structure_entropy_decomposition_determinant_2.Sub.submodule_smul_one_eq_self, Nat.cast_zero, shift_zero_eq_id_shift_lift_convexity hS]
  | succ k ih => rw [pow_succ', matroid_structure_entropy_decomposition_determinant_2.Sub.submodule_smul_mul, ih, h _ (T.power_in_span_2 _ S hS), ← power_additive_equiv _ _ hS, Nat.cast_succ, add_comm]
theorem smul_coprime_eq_self (hq : IsCoprime q ℓ) (hS : S ∈ T.C ι) : S.smul q = S := by
  refine le_antisymm (submodule_smul_le_self q S) (le_of_forall_shift_le hS (int_smul_preserves_chain q hS) fun φ => T.strict (le_zero_iff.1 ?_))
  refine ge_of_tendsto' (rel_scaled_pow_tendsto_zero hS φ) fun k => ?_
  have e := submodule_coprime_cover (hq.pow_right (n := k)) S
  rw [smul_pow_eq_scale h hS] at e
  refine (T.rel_mono_left_modular_lattice_metric_2 e _).trans ((T.rel_sup_sup_le _ _ _ _).trans ?_)
  rw [T.rel_self_zero_submodule_relation_properties, zero_add]
theorem prime_implies_shift_lift_convexity_2 (hℓ : ℓ.Prime) : T.scalar_map_padic_val_property ℓ := fun {ι} _ _ S hS q hq => by
  have := Fact.mk hℓ
  obtain ⟨q', e⟩ := padicValInt_dvd (p := ℓ) q
  have hq' : IsCoprime q' ℓ := ((Nat.prime_iff_prime_int.1 hℓ).coprime_iff_not_dvd.2 fun ⟨c, hc⟩ => by
    have : (ℓ : ℤ) ^ (padicValInt ℓ q + 1) ∣ q := ⟨c, by rw [pow_succ, mul_assoc, ← hc, ← e]⟩
    simpa [hq] using (padicValInt_dvd_iff _ q).1 this).symm
  rw [← submodule_smul_eq_map, ← smul_pow_eq_scale h hS]
  nth_rw 1 [e]
  rw [matroid_structure_entropy_decomposition_determinant_2.Sub.submodule_smul_mul, smul_coprime_eq_self h hq' hS]
end Prime
end ring_like_structure_on_relation

end entropy_decomposition_determinant
