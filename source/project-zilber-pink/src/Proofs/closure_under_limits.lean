module
public import Proofs.scalar_submodule_action

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
open Filter Topology
namespace additive_combinatorics_sieve.Field
open entropy_decomposition_determinant

variable {O : Type} [CommRing O] {D : Type} [Fintype D]


namespace closure_under_limit

theorem closure_under_limit_of_subsets {T : ring_like_structure_on_relation} {ι : Type} [Fintype ι] (X : ℕ → T.Sub ι) (Y : T.Sub ι)
    (hX : ∀ n, X n ∈ T.C ι) (h : Tendsto (fun n => T.rel (X n) Y + T.rel Y (X n)) atTop (𝓝 0)) :
    Y ∈ T.C ι := by
  have ho : T.o.pow ι ∈ T.C ι := ring_like_structure_on_relation.pow_in_class
  have hw : ∀ A A' P : T.Sub ι, T.rel (A ⊔ P) (A' ⊔ P) ≤ T.rel A A' := fun A A' P => by
    rw [rel_sup_left_absorb A (le_sup_right : P ≤ A' ⊔ P)]
    exact rel_anti_right_field_valuation_galois A le_sup_left
  have h_ball_bound_2 : ∀ N : ℕ, Y ⊔ T.nat_poly_bound_growth_bound_predicates N (T.o.pow ι) ∈ T.L ι := by
    intro N
    refine T.closed (fun n => X n ⊔ T.nat_poly_bound_growth_bound_predicates N (T.o.pow ι)) _ (fun n => T.sup_power_mem N _ (hX n)) ?_
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => bot_le)
      (fun n => add_le_add (hw _ _ _) (hw _ _ _))
  have hcomp : ∀ n : ℕ, Y ⊔ T.nat_poly_bound_growth_bound_predicates n (T.o.pow ι) =
      (Y ⊔ T.nat_poly_bound_growth_bound_predicates (n + 1 : ℕ) (T.o.pow ι)) ⊔ T.nat_poly_bound_growth_bound_predicates n (T.o.pow ι) := by
    intro n
    rw [sup_assoc, sup_eq_right.2 (ring_like_structure_on_relation.antitone_in_time (by exact_mod_cast Nat.le_succ n) ho)]
  obtain ⟨Y', hY', h_limit_exists⟩ := T.limit (fun n => Y ⊔ T.nat_poly_bound_growth_bound_predicates n (T.o.pow ι)) h_ball_bound_2 hcomp
  have h_sup_power_eq : ∀ n : ℕ, Y' ⊔ T.nat_poly_bound_growth_bound_predicates n (T.o.pow ι) = Y ⊔ T.nat_poly_bound_growth_bound_predicates n (T.o.pow ι) := h_limit_exists
  have hb1 : ∀ n, T.rel Y' (X n) ≤ T.rel Y (X n) := fun n => by
    rw [T.rel_pow_join_formula Y' hY' (X n) (hX n)]
    refine iSup_le fun φ => ?_
    rw [sup_right_comm, h_sup_power_eq φ, sup_right_comm, sup_assoc, rel_sup_right_eq_field_valuation_galois]
    exact rel_anti_right_field_valuation_galois Y le_sup_left
  have hb2 : ∀ n, T.rel (X n) Y' ≤ T.rel (X n) Y := fun n => by
    rw [T.rel_pow_join_formula (X n) (hX n) Y' hY']
    refine iSup_le fun φ => ?_
    rw [sup_assoc, h_sup_power_eq φ, rel_sup_right_eq_field_valuation_galois]
    exact rel_anti_right_field_valuation_galois (X n) le_sup_left
  have h1 : T.rel Y' Y ≤ 0 := ge_of_tendsto' h fun n =>
    calc T.rel Y' Y ≤ T.rel Y' (X n) + T.rel (X n) Y := T.rel_triangle_ineq _ _ _
      _ ≤ T.rel Y (X n) + T.rel (X n) Y := add_le_add (hb1 n) le_rfl
      _ = T.rel (X n) Y + T.rel Y (X n) := add_comm _ _
  have h2 : T.rel Y Y' ≤ 0 := ge_of_tendsto' h fun n =>
    calc T.rel Y Y' ≤ T.rel Y (X n) + T.rel (X n) Y' := T.rel_triangle_ineq _ _ _
      _ ≤ T.rel Y (X n) + T.rel (X n) Y := add_le_add le_rfl (hb2 n)
      _ = T.rel (X n) Y + T.rel Y (X n) := add_comm _ _
  have e : Y = Y' := le_antisymm (T.strict (le_antisymm h2 bot_le)) (T.strict (le_antisymm h1 bot_le))
  rw [e]
  exact hY'

end closure_under_limit

namespace jacobian_semimodule_scaling
variable {T : ring_like_structure_on_relation} {ω : Module.Basis D ℤ O} {f : ℕ} {p_ne_o : measure_preserving_embedding_structure T ω f} {B : field_structure_field_valuation_galois T ω f}

theorem membership_in_via_limit (hf : 0 < f) {ι : Type} [Fintype ι] (A : ℕ → p_ne_o.Q.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι) (A' : p_ne_o.Q.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι)
    (hA : ∀ n, A n ∈ finite_rel_sublattice p_ne_o B ι)
    (h : Tendsto (fun n => p_ne_o.Q.rel (A n) A' + p_ne_o.Q.rel A' (A n)) atTop (𝓝 0)) : A' ∈ finite_rel_sublattice p_ne_o B ι := by
  have hT : Tendsto (fun n => T.rel (p_ne_o.J ι (A n)) (p_ne_o.J ι A') + T.rel (p_ne_o.J ι A') (p_ne_o.J ι (A n)))
      atTop (𝓝 0) := by
    simp_rw [p_ne_o.rel_scaling, ← mul_add]
    simpa using ENNReal.Tendsto.const_mul h (Or.inr (ENNReal.natCast_ne_top f))
  have hC : p_ne_o.J ι A' ∈ T.C (ι × D) := closure_under_limit.closure_under_limit_of_subsets _ _ (fun n => (hA n).1.1) hT
  have hIn : B.monotone_predicate_le (p_ne_o.J ι A') := by
    show Tendsto (fun φ : ℝ => T.rel (p_ne_o.J ι A') (T.nat_poly_bound_growth_bound_predicates (-φ) (B.u ι))) atTop (𝓝 0)
    rw [ENNReal.tendsto_nhds_zero]
    intro ε hε
    obtain ⟨n, hn⟩ := ((ENNReal.tendsto_nhds_zero.1 hT) (ε / 2) (ENNReal.half_pos hε.ne')).exists
    filter_upwards [(ENNReal.tendsto_nhds_zero.1 (hA n).1.2) (ε / 2) (ENNReal.half_pos hε.ne')] with φ hφ
    calc T.rel (p_ne_o.J ι A') (T.nat_poly_bound_growth_bound_predicates (-φ) (B.u ι))
        ≤ T.rel (p_ne_o.J ι A') (p_ne_o.J ι (A n)) + T.rel (p_ne_o.J ι (A n)) (T.nat_poly_bound_growth_bound_predicates (-φ) (B.u ι)) := T.rel_triangle_ineq _ _ _
      _ ≤ ε / 2 + ε / 2 := add_le_add (le_add_self.trans hn) hφ
      _ = ε := ENNReal.add_halves ε
  obtain ⟨n, hn⟩ := ((ENNReal.tendsto_nhds_zero.1 hT) 1 zero_lt_one).exists
  refine ⟨⟨hC, hIn⟩, ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨(hA n).2, ?_⟩)
    (T.rel_triangle_ineq _ (p_ne_o.J ι (A n)) _)⟩
  exact ne_top_of_le_ne_top ENNReal.one_ne_top (le_self_add.trans hn)

theorem existence_of_sup_decomposition (hf : 0 < f) {ι : Type} [Fintype ι] (S : ℕ → p_ne_o.Q.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι) (hS : ∀ n, S n ∈ finite_rel_sublattice p_ne_o B ι)
    (h : ∀ n : ℕ, S n = S (n + 1) ⊔ scale_submodule p_ne_o (n : ℝ) ((p_ne_o.unit_of_not_dvd_O B).pow ι)) :
    ∃ S' ∈ all_germs_degenerate p_ne_o B ι, ∀ n : ℕ, S' ⊔ scale_submodule p_ne_o (n : ℝ) ((p_ne_o.unit_of_not_dvd_O B).pow ι) = S n := by
  classical
  have ho : T.o.pow (ι × D) ∈ T.C (ι × D) := ring_like_structure_on_relation.pow_in_class
  have hu := B.u_is_closed (κ := ι)
  have hu' := B.u_prime_is_closed (κ := ι)
  have h_order : B.u' ι ≤ T.o.pow (ι × D) := (le_sup_right : B.u' ι ≤ B.u ι ⊔ B.u' ι).trans (B.sup ι).le
  have hXC : ∀ n, p_ne_o.J ι (S n) ∈ T.C (ι × D) := fun n => (hS n).1.1
  have h_closure_under_ops : ∀ n, B.monotone_predicate_le (p_ne_o.J ι (S n)) := fun n => (hS n).1.2
  have hX : ∀ n : ℕ, p_ne_o.J ι (S n) = p_ne_o.J ι (S (n + 1)) ⊔ T.nat_poly_bound_growth_bound_predicates n (B.u ι) := fun n => by
    rw [h n, p_ne_o.embedding_preserves_sup, scale_pow_equals_u]
  have hanti : ∀ n, p_ne_o.J ι (S n) ≤ p_ne_o.J ι (S 0) := by
    intro n
    induction n with
    | zero => exact le_rfl
    | succ k ih => exact (le_sup_left.trans (hX k).ge).trans ih
  have aeval_rename_eq : ∀ N : ℕ, p_ne_o.J ι (S N) ⊔ T.nat_poly_bound_growth_bound_predicates N (B.u' ι) ∈ T.L (ι × D) := by
    intro N
    have h_second_3 : p_ne_o.J ι (S N) ⊔ T.nat_poly_bound_growth_bound_predicates N (B.u' ι) ∈ T.C (ι × D) := (T.C _).sup_mem (hXC N) (T.power_in_span _ _ hu')
    refine (ring_like_structure_on_relation.le_iff_rel_pow_ne_infinity h_second_3).2 ?_
    rw [← B.sup ι]
    refine ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨?_, ?_⟩) (rel_sup_left_subadditive _ _ _)
    · exact ne_top_of_le_ne_top (hS N).2 (rel_anti_right_field_valuation_galois _ le_sup_left)
    · refine ne_top_of_le_ne_top ?_ (rel_anti_right_field_valuation_galois _ le_sup_right)
      rw [(B.pure' ι).rel_scaled_by_t (Nat.cast_nonneg N)]
      exact ENNReal.ofReal_ne_top
  have hcomp : ∀ n : ℕ, p_ne_o.J ι (S n) ⊔ T.nat_poly_bound_growth_bound_predicates n (B.u' ι) =
      (p_ne_o.J ι (S (n + 1)) ⊔ T.nat_poly_bound_growth_bound_predicates (n + 1 : ℕ) (B.u' ι)) ⊔ T.nat_poly_bound_growth_bound_predicates n (T.o.pow (ι × D)) := by
    intro n
    rw [B.smul_pow_decomposition, hX n]
    have hle : T.nat_poly_bound_growth_bound_predicates ((n + 1 : ℕ) : ℝ) (B.u' ι) ≤ T.nat_poly_bound_growth_bound_predicates n (B.u' ι) :=
      ring_like_structure_on_relation.antitone_in_time (by exact_mod_cast Nat.le_succ n) hu'
    apply le_antisymm
    · exact sup_le (sup_le (le_sup_left.trans le_sup_left) (le_sup_left.trans le_sup_right))
        (le_sup_right.trans le_sup_right)
    · exact sup_le (sup_le (le_sup_left.trans le_sup_left) (hle.trans le_sup_right))
        (sup_le (le_sup_right.trans le_sup_left) le_sup_right)
  obtain ⟨U, complement_exists_2, h_u_first⟩ := T.limit (fun N => p_ne_o.J ι (S N) ⊔ T.nat_poly_bound_growth_bound_predicates N (B.u' ι)) aeval_rename_eq hcomp
  have h_pow_eq_3 : ∀ n : ℕ, U ⊔ T.nat_poly_bound_growth_bound_predicates n (T.o.pow (ι × D)) = p_ne_o.J ι (S n) ⊔ T.nat_poly_bound_growth_bound_predicates n (B.u' ι) := h_u_first
  have h_bound_57 : U ≤ p_ne_o.J ι (S 0) := by
    refine ring_like_structure_on_relation.le_of_shift_le complement_exists_2 (hXC 0) fun φ => ?_
    calc U ≤ U ⊔ T.nat_poly_bound_growth_bound_predicates φ (T.o.pow (ι × D)) := le_sup_left
      _ = p_ne_o.J ι (S φ) ⊔ T.nat_poly_bound_growth_bound_predicates φ (B.u' ι) := h_pow_eq_3 φ
      _ ≤ p_ne_o.J ι (S 0) ⊔ T.nat_poly_bound_growth_bound_predicates φ (T.o.pow (ι × D)) :=
        sup_le_sup (hanti φ) ((ring_like_structure_on_relation.strict_mono_iff _ hu' ho).2 h_order)
  have analytic_closure_ops : B.monotone_predicate_le U := field_structure_field_valuation_galois.monotone_predicate_le.mono B (h_closure_under_ops 0) h_bound_57
  have stable_under_scalars_3 : stable_under_scalars T ω U := fun a => by
    have h_eq_7 : ∀ φ : ℕ, stable_under_scalars T ω (p_ne_o.J ι (S φ) ⊔ T.nat_poly_bound_growth_bound_predicates φ (B.u' ι)) := fun φ =>
      closed_under_sup_field_valuation_galois T ω (p_ne_o.J_maps_into_closed _) (smul_preserved hu' (B.stable_under_scalars_2 ι) _)
    refine ring_like_structure_on_relation.le_of_shift_le (T.map_preserves _ _ complement_exists_2) complement_exists_2 fun φ => ?_
    calc scalar_matrix_subobject_map T ω a U ≤ scalar_matrix_subobject_map T ω a (p_ne_o.J ι (S φ) ⊔ T.nat_poly_bound_growth_bound_predicates φ (B.u' ι)) :=
          matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_mono _ (le_sup_left.trans (h_pow_eq_3 φ).le)
      _ ≤ p_ne_o.J ι (S φ) ⊔ T.nat_poly_bound_growth_bound_predicates φ (B.u' ι) := h_eq_7 φ a
      _ = U ⊔ T.nat_poly_bound_growth_bound_predicates φ (T.o.pow (ι × D)) := (h_pow_eq_3 φ).symm
  have h_u_nonempty : ∀ n : ℕ, U ⊔ T.nat_poly_bound_growth_bound_predicates n (B.u ι) = p_ne_o.J ι (S n) := by
    intro n
    have closure_under_ops_2 : B.monotone_predicate_le (U ⊔ T.nat_poly_bound_growth_bound_predicates n (B.u ι)) :=
      field_structure_field_valuation_galois.monotone_predicate_le.height_sup_le_bounded_arithmetic_instances_3 B analytic_closure_ops (field_structure_field_valuation_galois.monotone_predicate_le.nat_poly_bound_growth_bound_predicates B hu (field_structure_field_valuation_galois.u_is_transverse B) _)
    have he : U ⊔ T.nat_poly_bound_growth_bound_predicates n (B.u ι) ⊔ T.nat_poly_bound_growth_bound_predicates n (B.u' ι) = p_ne_o.J ι (S n) ⊔ T.nat_poly_bound_growth_bound_predicates n (B.u' ι) := by
      rw [sup_assoc, ← B.smul_pow_decomposition, h_pow_eq_3]
    have h1 := field_structure_field_valuation_galois.transverse_sup_rel_preserved B closure_under_ops_2 (h_closure_under_ops n) (n : ℝ)
    have h2 := field_structure_field_valuation_galois.transverse_sup_rel_preserved B (h_closure_under_ops n) closure_under_ops_2 (n : ℝ)
    rw [he, T.rel_zero_of_le (le_refl (p_ne_o.J ι (S n) ⊔ T.nat_poly_bound_growth_bound_predicates n (B.u' ι)))] at h1 h2
    exact le_antisymm (T.strict h1.symm) (T.strict h2.symm)
  have left_kernel_of_one_minus_eps : p_ne_o.J ι (p_ne_o.J_inverse_jacobian_operator U) = U := p_ne_o.j_k_involutive_on_range stable_under_scalars_3
  refine ⟨p_ne_o.J_inverse_jacobian_operator U, ?_, fun n => ?_⟩
  · refine ⟨?_, ?_⟩ <;> rw [left_kernel_of_one_minus_eps]
    exacts [complement_exists_2, analytic_closure_ops]
  · apply (p_ne_o.J ι).injective
    rw [p_ne_o.embedding_preserves_sup, scale_pow_equals_u, left_kernel_of_one_minus_eps, h_u_nonempty n]

end jacobian_semimodule_scaling

end additive_combinatorics_sieve.Field
