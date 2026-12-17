module

public import Proofs.prime_reduction_compat
import Proofs.scaled_power_increment_density
import Proofs.step_convolution_sup
import Proofs.permutation_matrix_submodule_eval
import Proofs.projection_orth_decomp
import Proofs.lattice_step_functions

@[expose] public section

noncomputable section
open scoped NNReal ENNReal
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant normed_smul_metric_space

namespace ring_like_structure_on_relation
variable {T : entropy_decomposition_determinant.ring_like_structure_on_relation}

theorem inf_complement_unit {U : T.Sub Unit} (hU : T.is_admissible_sub U) {t : ℝ} (ht : 0 ≤ t) : T.power_2 (-t) U ⊓ T.o = U := by
  have h_valuation_eq : T.o ∈ T.C Unit := by simpa [entropy_decomposition_determinant.ring_like_structure_on_relation.sub_pow_unit_eq_id] using (entropy_decomposition_determinant.ring_like_structure_on_relation.pow_in_class (T := T) (ι := Unit))
  have h1 : T.power_2 (-t) (T.power_2 t T.o) = T.o := by
    rw [← entropy_decomposition_determinant.ring_like_structure_on_relation.add_apply_2 _ _ h_valuation_eq, neg_add_cancel, entropy_decomposition_determinant.ring_like_structure_on_relation.shift_zero_eq_id_shift_lift_convexity h_valuation_eq]
  have h2 : T.power_2 (-t) (T.power_2 t U) = U := by
    rw [← entropy_decomposition_determinant.ring_like_structure_on_relation.add_apply_2 _ _ hU.1, neg_add_cancel, entropy_decomposition_determinant.ring_like_structure_on_relation.shift_zero_eq_id_shift_lift_convexity hU.1]
  have hp : U ⊓ T.power_2 t T.o = T.power_2 t U := by
    simpa [entropy_decomposition_determinant.ring_like_structure_on_relation.sub_pow_unit_eq_id] using hU.2.2 t ht
  calc T.power_2 (-t) U ⊓ T.o = T.power_2 (-t) U ⊓ T.power_2 (-t) (T.power_2 t T.o) := by rw [h1]
    _ = T.power_2 (-t) (U ⊓ T.power_2 t T.o) := (entropy_decomposition_determinant.ring_like_structure_on_relation.inf_shift_lift_convexity _ hU.1 (T.power_in_span_2 t _ h_valuation_eq)).symm
    _ = U := by rw [hp, h2]

theorem zero_mem_C : T.o ∈ T.C Unit := by
  simpa [entropy_decomposition_determinant.ring_like_structure_on_relation.sub_pow_unit_eq_id] using (entropy_decomposition_determinant.ring_like_structure_on_relation.pow_in_class (T := T) (ι := Unit))

theorem translate_meet_bound {S U n : T.Sub Unit} (hS : T.is_admissible_sub S) (hU : T.is_admissible_sub U) (hn : n ∈ T.C Unit) {b N : ℝ}
    (h_b_le_n : b ≤ N) (bound_monotone_exponent : n ≤ T.power_2 (1 - b) T.o ⊔ T.power_2 (-N) U) :
    T.power_2 b (n ⊓ T.power_2 (-b) S) ≤ S ⊓ T.shift_join 1 U := by
  have h_valuation_eq := zero_mem_C (T := T)
  have hSo : S ≤ T.o := by simpa [entropy_decomposition_determinant.ring_like_structure_on_relation.sub_pow_unit_eq_id] using hS.2.1
  have hmem : T.power_2 (1 - b) T.o ⊔ T.power_2 (-N) U ∈ T.C Unit :=
    (T.C Unit).sup_mem (T.power_in_span_2 _ _ h_valuation_eq) (T.power_in_span_2 _ _ hU.1)
  have e1 : T.power_2 b (n ⊓ T.power_2 (-b) S) = T.power_2 b n ⊓ S := by
    rw [entropy_decomposition_determinant.ring_like_structure_on_relation.inf_shift_lift_convexity _ hn (T.power_in_span_2 _ _ hS.1), ← entropy_decomposition_determinant.ring_like_structure_on_relation.add_apply_2 _ _ hS.1, add_neg_cancel,
      entropy_decomposition_determinant.ring_like_structure_on_relation.shift_zero_eq_id_shift_lift_convexity hS.1]
  have e2 : T.power_2 b (T.power_2 (1 - b) T.o ⊔ T.power_2 (-N) U) = T.power_2 1 T.o ⊔ T.power_2 (-(N - b)) U := by
    rw [entropy_decomposition_determinant.ring_like_structure_on_relation.sup_shift_lift_convexity _ (T.power_in_span_2 _ _ h_valuation_eq) (T.power_in_span_2 _ _ hU.1), ← entropy_decomposition_determinant.ring_like_structure_on_relation.add_apply_2 _ _ h_valuation_eq,
      ← entropy_decomposition_determinant.ring_like_structure_on_relation.add_apply_2 _ _ hU.1]
    congr 2 <;> ring
  have h1 : T.power_2 b n ≤ T.power_2 1 T.o ⊔ T.power_2 (-(N - b)) U := by
    rw [← e2]; exact (entropy_decomposition_determinant.ring_like_structure_on_relation.strict_mono_iff b hn hmem).2 bound_monotone_exponent
  have h2 : (T.power_2 1 T.o ⊔ T.power_2 (-(N - b)) U) ⊓ T.o = T.power_2 1 T.o ⊔ U := by
    rw [sup_inf_assoc_of_le _ (T.infl_bound_via 1 zero_le_one _ h_valuation_eq), inf_complement_unit hU (by linarith)]
  rw [e1]
  refine le_inf inf_le_right ?_
  calc T.power_2 b n ⊓ S ≤ (T.power_2 1 T.o ⊔ T.power_2 (-(N - b)) U) ⊓ T.o := inf_le_inf h1 hSo
    _ = T.power_2 1 T.o ⊔ U := h2
    _ = T.shift_join 1 U := by simp [entropy_decomposition_determinant.ring_like_structure_on_relation.shift_join, entropy_decomposition_determinant.ring_like_structure_on_relation.sub_pow_unit_eq_id, sup_comm]

theorem inductive_meet_bound_sum {S n : T.Sub Unit} (hS : T.is_admissible_sub S) (hn : n ∈ T.C Unit) (hon : T.o ≤ n) {N : ℕ}
    {U : ℕ → T.Sub Unit} (hU : ∀ b, T.is_admissible_sub (U b))
    (bound_monotone_exponent : ∀ b : ℕ, 1 ≤ b → b ≤ N → n ≤ T.power_2 (1 - (b : ℝ)) T.o ⊔ T.power_2 (-(N : ℝ)) (U b)) :
    ∀ m : ℕ, m ≤ N → T.rel (n ⊓ T.power_2 (-(m : ℝ)) S) S ≤
      ∑ b ∈ Finset.Icc 1 m, ENNReal.ofReal (T.rank_in_subset (T.shift_join 1 S ⊓ T.shift_join 1 (U b))) := by
  have h_valuation_eq := zero_mem_C (T := T)
  have hSo : S ≤ T.o := by simpa [entropy_decomposition_determinant.ring_like_structure_on_relation.sub_pow_unit_eq_id] using hS.2.1
  intro m
  induction m with
  | zero =>
    intro _
    have : n ⊓ T.power_2 (-((0 : ℕ) : ℝ)) S = S := by
      rw [Nat.cast_zero, neg_zero, entropy_decomposition_determinant.ring_like_structure_on_relation.shift_zero_eq_id_shift_lift_convexity hS.1]; exact inf_eq_right.2 (hSo.trans hon)
    rw [this, distance_structure_entropy_decomposition_determinant.rel_self_zero_ultrafilter_limit_completeness]; exact bot_le
  | succ m ih =>
    intro hm
    have hmN : m ≤ N := Nat.le_of_succ_le hm
    have a1 : T.power_2 (-(m : ℝ)) S ≤ T.power_2 (-((m + 1 : ℕ) : ℝ)) S :=
      entropy_decomposition_determinant.ring_like_structure_on_relation.antitone_in_time (by push_cast; linarith) hS.1
    have a2 : T.power_2 (-((m + 1 : ℕ) : ℝ)) S ⊓ T.power_2 (-(m : ℝ)) T.o = T.power_2 (-(m : ℝ)) S := by
      have : T.power_2 (-((m + 1 : ℕ) : ℝ)) S = T.power_2 (-(m : ℝ)) (T.power_2 (-1) S) := by
        rw [← entropy_decomposition_determinant.ring_like_structure_on_relation.add_apply_2 _ _ hS.1]; congr 1; push_cast; ring
      rw [this, ← entropy_decomposition_determinant.ring_like_structure_on_relation.inf_shift_lift_convexity _ (T.power_in_span_2 _ _ hS.1) h_valuation_eq, inf_complement_unit hS zero_le_one]
    have third_component_5 : (n ⊓ T.power_2 (-((m + 1 : ℕ) : ℝ)) S) ⊓ (n ⊓ T.power_2 (-(m : ℝ)) S) =
        (n ⊓ T.power_2 (-((m + 1 : ℕ) : ℝ)) S) ⊓ T.power_2 (-(m : ℝ)) T.o := by
      rw [inf_eq_right.2 (inf_le_inf_left n a1), inf_assoc, a2]
    have hXC : n ⊓ T.power_2 (-((m + 1 : ℕ) : ℝ)) S ∈ T.C Unit := (T.C Unit).inf_mem hn (T.power_in_span_2 _ _ hS.1)
    have hle : T.power_2 ((m + 1 : ℕ) : ℝ) (n ⊓ T.power_2 (-((m + 1 : ℕ) : ℝ)) S) ≤ T.shift_join 1 S ⊓ T.shift_join 1 (U (m + 1)) :=
      (translate_meet_bound hS (hU _) hn (by exact_mod_cast hm) (bound_monotone_exponent (m + 1) (by omega) hm)).trans
        (inf_le_inf_right _ (by simp only [entropy_decomposition_determinant.ring_like_structure_on_relation.shift_join]; exact le_sup_left))
    have hwo : T.shift_join 1 S ⊓ T.shift_join 1 (U (m + 1)) ≤ T.o.pow Unit := by
      rw [entropy_decomposition_determinant.ring_like_structure_on_relation.sub_pow_unit_eq_id]
      exact inf_le_left.trans (sup_le hSo (by simpa [entropy_decomposition_determinant.ring_like_structure_on_relation.sub_pow_unit_eq_id] using T.infl_bound_via 1 zero_le_one _ h_valuation_eq))
    have hfin := entropy_decomposition_determinant.scaled_increment_density.rel_finite_for_pow_element hwo zero_le_one
    have reduce_polynomial_identity_to_S : T.rel (n ⊓ T.power_2 (-((m + 1 : ℕ) : ℝ)) S) (n ⊓ T.power_2 (-(m : ℝ)) S) ≤
        ENNReal.ofReal (T.rank_in_subset (T.shift_join 1 S ⊓ T.shift_join 1 (U (m + 1)))) := by
      rw [distance_structure_entropy_decomposition_determinant.rel_meet_congr _ third_component_5, ← entropy_decomposition_determinant.ring_like_structure_on_relation.rel_scaled_by_t ((m + 1 : ℕ) : ℝ) hXC (T.power_in_span_2 _ _ h_valuation_eq),
        ← entropy_decomposition_determinant.ring_like_structure_on_relation.add_apply_2 _ _ h_valuation_eq]
      have e : ((m + 1 : ℕ) : ℝ) + -(m : ℝ) = 1 := by push_cast; ring
      rw [e, entropy_decomposition_determinant.ring_like_structure_on_relation.rank_in_subset, ENNReal.ofReal_toReal hfin]
      simpa [entropy_decomposition_determinant.ring_like_structure_on_relation.sub_pow_unit_eq_id] using distance_structure_entropy_decomposition_determinant.rel_monotone_left _ hle (T.power_2 1 T.o)
    calc T.rel (n ⊓ T.power_2 (-((m + 1 : ℕ) : ℝ)) S) S
        ≤ T.rel (n ⊓ T.power_2 (-((m + 1 : ℕ) : ℝ)) S) (n ⊓ T.power_2 (-(m : ℝ)) S) +
            T.rel (n ⊓ T.power_2 (-(m : ℝ)) S) S := distance_structure_entropy_decomposition_determinant.rel_triangle_ineq _ _ _ _
      _ ≤ ENNReal.ofReal (T.rank_in_subset (T.shift_join 1 S ⊓ T.shift_join 1 (U (m + 1)))) +
            ∑ b ∈ Finset.Icc 1 m, ENNReal.ofReal (T.rank_in_subset (T.shift_join 1 S ⊓ T.shift_join 1 (U b))) :=
          add_le_add reduce_polynomial_identity_to_S (ih hmN)
      _ = ∑ b ∈ Finset.Icc 1 (m + 1), ENNReal.ofReal (T.rank_in_subset (T.shift_join 1 S ⊓ T.shift_join 1 (U b))) := by
          rw [Finset.sum_Icc_succ_top (by omega), add_comm]

theorem submodule_measure_upper_bound {S n : T.Sub Unit} (hS : T.is_admissible_sub S) (hn : n ∈ T.L Unit) (hon : T.o ≤ n) {N : ℕ}
    (hnN : n ≤ T.power_2 (-(N : ℝ)) T.o) {U : ℕ → T.Sub Unit} (hU : ∀ b, T.is_admissible_sub (U b))
    (bound_monotone_exponent : ∀ b : ℕ, 1 ≤ b → b ≤ N → n ≤ T.power_2 (1 - (b : ℝ)) T.o ⊔ T.power_2 (-(N : ℝ)) (U b)) :
    T.limit_under_at_top_def S n ≤ ∑ b ∈ Finset.Icc 1 N, T.rank_in_subset (T.shift_join 1 S ⊓ T.shift_join 1 (U b)) := by
  rw [entropy_decomposition_determinant.ring_like_structure_on_relation.limit_equals_meet_under_bound hS hn hnN, entropy_decomposition_determinant.ring_like_structure_on_relation.sub_pow_unit_eq_id, entropy_decomposition_determinant.ring_like_structure_on_relation.top_index]
  have hch := inductive_meet_bound_sum hS (T.pointwise_bound Unit hn) hon hU bound_monotone_exponent N le_rfl
  have hnn : ∀ b, 0 ≤ T.rank_in_subset (T.shift_join 1 S ⊓ T.shift_join 1 (U b)) := fun b => ENNReal.toReal_nonneg
  rw [← ENNReal.ofReal_sum_of_nonneg (fun b _ => hnn b)] at hch
  have h1 := ENNReal.toReal_le_of_le_ofReal (Finset.sum_nonneg (fun b _ => hnn b)) hch
  linarith [ENNReal.toReal_nonneg (a := T.rel S (n ⊓ T.power_2 (-(N : ℝ)) S))]

end ring_like_structure_on_relation

section Arith
variable {A : matroid_structure_entropy_decomposition_determinant_3}

theorem sieve_pointwise_bounds (P : Nat.Primes) {z : A.M.F} (hz : (Set.range z.step).Finite)
    (hzi : ∀ a : ℝ, z.step a = z.step ((⌈a⌉ : ℤ) : ℝ)) {R : ℕ} (hR : step_function_structure_entropy_decomposition_determinant.bounded_support_step z R) :
    (A.pl P).T.o ≤ ((A.pl P).step_function_map (z.translate_step R)).pt.1 ∧
    ((A.pl P).step_function_map (z.translate_step R)).pt.1 ≤ (A.pl P).T.power_2 (-((2 * R : ℕ) : ℝ)) (A.pl P).T.o ∧
    ∀ b : ℕ, 1 ≤ b → b ≤ 2 * R → ((A.pl P).step_function_map (z.translate_step R)).pt.1 ≤
      (A.pl P).T.power_2 (1 - (b : ℝ)) (A.pl P).T.o ⊔
        (A.pl P).T.power_2 (-((2 * R : ℕ) : ℝ)) (A.stab_preserved_under P ((z.translate_step R).step b)) := by
  have h_valuation_eq : (A.pl P).T.o ∈ (A.pl P).T.C Unit := ring_like_structure_on_relation.zero_mem_C
  have hfin : (Set.range (z.translate_step R).step).Finite := by
    refine hz.subset ?_
    rintro _ ⟨a, rfl⟩
    exact ⟨a - R, by simp⟩
  have h_shift_translation := (A.pl P).range_finite_x (z.translate_step R) hfin
  have h_uniform_avg_in : ∀ S, (A.pl P).stab_preserved_under S ∈ (A.pl P).T.C Unit := fun S => ((A.pl P).pure S).1
  have uniform_avg_bound : ∀ S, (A.pl P).stab_preserved_under S ≤ (A.pl P).T.o := fun S => by
    simpa [entropy_decomposition_determinant.ring_like_structure_on_relation.sub_pow_unit_eq_id] using ((A.pl P).pure S).2.1
  have support_is_pwo : ∀ β S, (A.pl P).T.power_2 (-β) ((A.pl P).stab_preserved_under S) ≤ (A.pl P).T.power_2 (-β) (A.pl P).T.o := fun β S =>
    (entropy_decomposition_determinant.ring_like_structure_on_relation.strict_mono_iff _ (h_uniform_avg_in S) h_valuation_eq).2 (uniform_avg_bound S)
  have h_det_norm_lower_bound : ∀ β : ℝ, ((2 * R : ℕ) : ℝ) < β → (A.pl P).T.power_2 (-β) ((A.pl P).stab_preserved_under ((z.translate_step R).step β)) = ⊥ := by
    intro β hβ
    have : (z.translate_step R).step β = ⊥ := by
      simp only [step_function_structure_entropy_decomposition_determinant.shift_step_eq_translate]; exact hR.high _ (by push_cast at hβ; linarith)
    rw [this, (A.pl P).bot_eq_bot, entropy_decomposition_determinant.ring_like_structure_on_relation.shift_preserves_bot]
  refine ⟨?_, ?_, ?_⟩
  · apply h_shift_translation.1
    refine ⟨0, ?_⟩
    have : (z.translate_step R).step 0 = ⊤ := by
      simp only [step_function_structure_entropy_decomposition_determinant.shift_step_eq_translate, zero_sub]; exact hR.low _ le_rfl
    dsimp only
    rw [this, (A.pl P).top_equals_T_o, neg_zero]
    exact entropy_decomposition_determinant.ring_like_structure_on_relation.shift_zero_eq_id_shift_lift_convexity h_valuation_eq
  · apply h_shift_translation.2
    rintro _ ⟨β, rfl⟩
    dsimp only
    by_cases hβ : ((2 * R : ℕ) : ℝ) < β
    · rw [h_det_norm_lower_bound β hβ]; exact bot_le
    · push_neg at hβ
      exact (support_is_pwo β _).trans (entropy_decomposition_determinant.ring_like_structure_on_relation.antitone_in_time (by linarith) h_valuation_eq)
  · intro b hb1 hb2
    rw [matroid_structure_entropy_decomposition_determinant_3.uniform_avg_eq]
    have complement_exists_2 := h_uniform_avg_in ((z.translate_step R).step b)
    apply h_shift_translation.2
    rintro _ ⟨β, rfl⟩
    dsimp only
    by_cases hβ : ((2 * R : ℕ) : ℝ) < β
    · rw [h_det_norm_lower_bound β hβ]; exact bot_le
    · push_neg at hβ
      by_cases h_bounded_height_3 : β ≤ (b : ℝ) - 1
      · exact ((support_is_pwo β _).trans (entropy_decomposition_determinant.ring_like_structure_on_relation.antitone_in_time (by linarith) h_valuation_eq)).trans le_sup_left
      · push_neg at h_bounded_height_3
        refine le_sup_of_le_right ?_
        have reduce_polynomial_identity_to_S : (z.translate_step R).step β ≤ (z.translate_step R).step b := by
          simp only [step_function_structure_entropy_decomposition_determinant.shift_step_eq_translate]
          rw [hzi (β - R)]
          apply z.anti
          have : ((b : ℤ) - R) ≤ ⌈β - R⌉ := by
            rw [Int.le_ceil_iff]; push_cast; linarith
          exact_mod_cast this
        calc (A.pl P).T.power_2 (-β) ((A.pl P).stab_preserved_under ((z.translate_step R).step β))
            ≤ (A.pl P).T.power_2 (-β) ((A.pl P).stab_preserved_under ((z.translate_step R).step b)) :=
              (entropy_decomposition_determinant.ring_like_structure_on_relation.strict_mono_iff _ (h_uniform_avg_in _) complement_exists_2).2 ((A.pl P).stab_preserved_under.monotone reduce_polynomial_identity_to_S)
          _ ≤ (A.pl P).T.power_2 (-((2 * R : ℕ) : ℝ)) ((A.pl P).stab_preserved_under ((z.translate_step R).step b)) :=
              entropy_decomposition_determinant.ring_like_structure_on_relation.antitone_in_time (by linarith) complement_exists_2

theorem sum_reindex_reverse (N : ℕ) (f : ℕ → ℝ) :
    ∑ b ∈ Finset.Icc 1 N, f b = ∑ i ∈ Finset.range N, f (N - i) := by
  apply Finset.sum_nbij' (fun b => N - b) (fun i => N - i)
  · intro b hb; simp only [Finset.mem_coe, Finset.mem_Icc, Finset.mem_range] at *; omega
  · intro i hi; simp only [Finset.mem_coe, Finset.mem_Icc, Finset.mem_range] at *; omega
  · intro b hb; simp only [Finset.mem_coe, Finset.mem_Icc, Finset.mem_range] at *; omega
  · intro i hi; simp only [Finset.mem_coe, Finset.mem_Icc, Finset.mem_range] at *; omega
  · intro b hb; simp only [Finset.mem_Icc] at hb; congr 1; omega

theorem sieve_measure_upper_bound (hW : prime_reduction_compatibility A) (P : Nat.Primes) (S : A.M.Sub Unit) {z : A.M.F}
    (hz : (Set.range z.step).Finite) (hzi : ∀ a : ℝ, z.step a = z.step ((⌈a⌉ : ℤ) : ℝ)) :
    A.local_weight_at_prime P S ((A.pl P).base_point z) ≤ inner_product_form (step_function_structure_entropy_decomposition_determinant.of_submodule (A.red P S)) (A.field_map P z).is_rat_of := by
  obtain ⟨pair_relation_def, r_nonneg⟩ := step_function_structure_entropy_decomposition_determinant.finite_range_step_has_bounded_variation hz
  set R : ℕ := ⌈(pair_relation_def : ℝ)⌉₊ with r_def
  have h_matrix_eq : (pair_relation_def : ℝ) ≤ R := Nat.le_ceil _
  have hR : step_function_structure_entropy_decomposition_determinant.bounded_support_step z R := ⟨fun a ha => r_nonneg.low a (by linarith), fun a ha => r_nonneg.high a (by linarith)⟩
  obtain ⟨h1, h2, h3⟩ := sieve_pointwise_bounds P hz hzi hR
  have hpure := A.approx_dual_basis P S
  have construction_bound := ring_like_structure_on_relation.submodule_measure_upper_bound hpure.1 ((A.pl P).step_function_map (z.translate_step R)).pt.2 h1 h2
    (U := fun b => A.stab_preserved_under P ((z.translate_step R).step b)) (fun b => (A.approx_dual_basis P _).1) h3
  simp only [hW P S] at construction_bound
  have hnz := ((A.pl P).step_function_map z).pt.2
  have e2 : ((A.pl P).base_point z).pt.1 = (A.pl P).T.power_2 (-(-z.step_mean)) ((A.pl P).step_function_map z).pt.1 := by
    rw [neg_neg]; exact (A.pl P).g_first_coord_via_T z
  have choice_a_n1_bound := entropy_decomposition_determinant.ring_like_structure_on_relation.height_shift_by_scaling hpure.1 hnz (-z.step_mean)
  have card_le_two_pow_T := entropy_decomposition_determinant.ring_like_structure_on_relation.height_shift_by_scaling hpure.1 hnz (R : ℝ)
  rw [(A.pl P).translation_conjugates_f z R, card_le_two_pow_T] at construction_bound
  have computable_bound_existence_established : A.red P (⊥ : A.M.Sub Unit) = ⊥ :=
    (finite_strict_complete_distance.rank_antisymm_matroid_filtration_valuation_3 bot_le (by rw [A.preserves_lattice_configuration_box_element, finite_strict_complete_distance.rank_bot_zero, finite_strict_complete_distance.rank_bot_zero])).symm
  have hIS : matrix_step_filtration_foundations.integer_valued_step_convolution.step_is_integer_valued (A.field_map P z) := by
    intro a; rw [matroid_structure_entropy_decomposition_determinant_3.red_step_commutes, matroid_structure_entropy_decomposition_determinant_3.red_step_commutes, hzi a]
  have h_witness_12 : step_function_structure_entropy_decomposition_determinant.bounded_support_step (A.field_map P z) R :=
    ⟨fun a ha => by rw [matroid_structure_entropy_decomposition_determinant_3.red_step_commutes, hR.low a ha, A.red_preserves_top_submodule_elimination_and_entropy_4 P],
     fun a ha => by rw [matroid_structure_entropy_decomposition_determinant_3.red_step_commutes, hR.high a ha, computable_bound_existence_established]⟩
  have hip := matrix_step_filtration_foundations.integer_valued_step_convolution.step_is_integer_valued.meet_val_sum_identity hIS h_witness_12 (A.red P S)
  have hsum : ∑ b ∈ Finset.Icc 1 (2 * R), finite_strict_complete_distance.is_pow_of_succ (M := (A.res P).M)
      (A.red P S ⊓ A.red P ((z.translate_step R).step b)) =
      ∑ i ∈ Finset.range (2 * R), val (A.red P S ⊓ (A.field_map P z).step (R - i)) := by
    rw [sum_reindex_reverse]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    have hi' : i ≤ 2 * R := by simp only [Finset.mem_range] at hi; omega
    have hc : ((2 * R - i : ℕ) : ℝ) - R = R - i := by rw [Nat.cast_sub hi']; push_cast; ring
    rw [finite_strict_complete_distance.val_unfold, matroid_structure_entropy_decomposition_determinant_3.red_step_commutes, step_function_structure_entropy_decomposition_determinant.shift_step_eq_translate, hc]
  have h_sieve_weight_2 : inner_product_form (step_function_structure_entropy_decomposition_determinant.of_submodule (A.red P S)) (A.field_map P z).is_rat_of =
      inner_product_form (step_function_structure_entropy_decomposition_determinant.of_submodule (A.red P S)) (A.field_map P z) + (-(A.field_map P z).step_mean) * (step_function_structure_entropy_decomposition_determinant.of_submodule (A.red P S)).step_mean :=
    step_function_structure_entropy_decomposition_determinant.pairing_add_const_left _ _ _
  have complex_sign_to_zmod2 : val (A.red P S) = finite_strict_complete_distance.is_pow_of_succ S := by rw [finite_strict_complete_distance.val_unfold, A.preserves_lattice_configuration_box_element]
  rw [step_function_structure_entropy_decomposition_determinant.step_mean_eq_val, complex_sign_to_zmod2, matroid_structure_entropy_decomposition_determinant_3.restriction_preserves_invariants] at h_sieve_weight_2
  have local_weight_eq : A.local_weight_at_prime P S ((A.pl P).base_point z) =
      (A.pl P).T.limit_under_at_top_def (A.stab_preserved_under P S) ((A.pl P).step_function_map z).pt.1 + -z.step_mean * (A.pl P).T.rank_in_subset (A.stab_preserved_under P S) := by
    rw [← choice_a_n1_bound, ← e2]; rfl
  rw [local_weight_eq, h_sieve_weight_2, hpure.2]
  rw [hpure.2] at construction_bound
  rw [complex_sign_to_zmod2] at hip
  linarith

theorem bilinear_sieve_bound (hW : prime_reduction_compatibility A) (P : Nat.Primes) {y z : A.M.F} (hy : (Set.range y.step).Finite)
    (hz : (Set.range z.step).Finite) (hzi : ∀ a : ℝ, z.step a = z.step ((⌈a⌉ : ℤ) : ℝ)) :
    (A.pl P).b y ((A.pl P).base_point z) ≤ inner_product_form (A.field_map P y) (A.field_map P z).is_rat_of := by
  have quadratic_form_real_part_nonnegativity : (A.pl P).lub_value ((A.pl P).base_point z) = 0 := ((A.pl P).g_lipschitz_and_bilinear_bound z z).2.1
  rw [matroid_structure_entropy_decomposition_determinant_3.eval_integral_formula P hy quadratic_form_real_part_nonnegativity]
  obtain ⟨pair_relation_def, r_nonneg⟩ := step_function_structure_entropy_decomposition_determinant.finite_range_step_has_bounded_variation hy
  have hR : (0 : ℝ) ≤ pair_relation_def := pair_relation_def.2
  have ideal_restriction_norm_bound : (A.field_map P y).step (-(pair_relation_def : ℝ)) = ⊤ := by
    rw [matroid_structure_entropy_decomposition_determinant_3.red_step_commutes, r_nonneg.low _ le_rfl, A.red_preserves_top_submodule_elimination_and_entropy_4 P]
  have computable_bound_existence_established : A.red P (⊥ : A.M.Sub Unit) = ⊥ :=
    (finite_strict_complete_distance.rank_antisymm_matroid_filtration_valuation_3 bot_le (by rw [A.preserves_lattice_configuration_box_element, finite_strict_complete_distance.rank_bot_zero, finite_strict_complete_distance.rank_bot_zero])).symm
  have h_pow_bound_20 : ∀ a > (pair_relation_def : ℝ), (A.field_map P y).step a = ⊥ := fun a ha => by
    rw [matroid_structure_entropy_decomposition_determinant_3.red_step_commutes, r_nonneg.high a ha, computable_bound_existence_established]
  have h_m_le_n_3 : top_val ((A.res P).M.Sub Unit) = 1 := by rw [finite_strict_complete_distance.val_eq_M_val]; exact (A.res P).mass
  rw [step_function_structure_entropy_decomposition_determinant.step_integral_formula_orthogonal_pair_lattice_steps_2 hR ideal_restriction_norm_bound h_pow_bound_20, step_function_structure_entropy_decomposition_determinant.step_function_component_is_zero h_m_le_n_3, mul_zero, zero_add]
  have house_zero_eq_zero_house_function_and_theta_polynomials : ∀ a ∉ Set.Ioc (-(pair_relation_def : ℝ)) pair_relation_def, A.local_weight_at_prime P (y.step a) ((A.pl P).base_point z) = 0 := by
    intro a ha
    simp only [Set.mem_Ioc, not_and_or, not_lt, not_le] at ha
    rcases ha with ha | ha
    · rw [r_nonneg.low a ha]; exact matroid_structure_entropy_decomposition_determinant_3.eval_zero_of_pl_zero P quadratic_form_real_part_nonnegativity
    · rw [r_nonneg.high a ha]; exact matroid_structure_entropy_decomposition_determinant_3.trivial_submodule_eval_zero P _
  rw [← MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero house_zero_eq_zero_house_function_and_theta_polynomials,
    ← intervalIntegral.integral_of_le (by linarith)]
  have hfi : MeasureTheory.Integrable fun a => A.local_weight_at_prime P (y.step a) ((A.pl P).base_point z) :=
    step_function_structure_entropy_decomposition_determinant.step_function_character_composition_integrable hy (fun S => A.local_weight_at_prime P S ((A.pl P).base_point z)) (matroid_structure_entropy_decomposition_determinant_3.trivial_submodule_eval_zero P _) (matroid_structure_entropy_decomposition_determinant_3.eval_zero_of_pl_zero P quadratic_form_real_part_nonnegativity)
  refine intervalIntegral.integral_mono_on (by linarith) hfi.intervalIntegrable
    (step_function_structure_entropy_decomposition_determinant.interval_integrable_step_composition_orthogonal_pair_lattice_steps_3 (A.field_map P y) _ _ _) (fun a _ => ?_)
  rw [matroid_structure_entropy_decomposition_determinant_3.red_step_commutes]
  exact sieve_measure_upper_bound hW P _ hz hzi

theorem property_holds_additive_combinatorics_sieve_4 {A : matroid_structure_entropy_decomposition_determinant_3} (h : prime_reduction_compatibility A) : step_function_bound_prop A := by
  intro P y z hz hzi
  have quadratic_form_real_part_nonnegativity : (A.pl P).lub_value ((A.pl P).base_point z) = 0 := ((A.pl P).g_lipschitz_and_bilinear_bound z z).2.1
  have h_m_le_n_3 : top_val ((A.res P).M.Sub Unit) = 1 := by rw [finite_strict_complete_distance.val_eq_M_val]; exact (A.res P).mass
  have monomial_in_a : top_val (A.M.Sub Unit) = 1 := probabilistic_independence_bounds.submodule_index_one A
  have hf : Continuous fun y : A.M.F => (A.pl P).b y ((A.pl P).base_point z) := by
    refine (LipschitzWith.of_dist_le_mul (K := Real.toNNReal (dist ((A.pl P).base_point z) filtration_data_field_galois_approximation.o))
      fun y y' => ?_).continuous
    have h4 := ((A.pl P).g_lipschitz_and_bilinear_bound y y').2.2.2.2 _ filtration_data_field_galois_approximation.o quadratic_form_real_part_nonnegativity (A.pl P).rank_zero_eq_zero
    rw [(A.pl P).b_at_origin_is_zero, (A.pl P).b_at_origin_is_zero, sub_zero, sub_zero] at h4
    rw [Real.dist_eq, Real.coe_toNNReal _ dist_nonneg, mul_comm]
    exact h4.trans (mul_le_mul_of_nonneg_right (step_function_structure_entropy_decomposition_determinant.proj_dist_le_dist monomial_in_a y y') dist_nonneg)
  have hg : Continuous fun y : A.M.F => inner_product_form (A.field_map P y).is_rat_of (A.field_map P z).is_rat_of := by
    have hc : Continuous fun y : A.M.F => (A.field_map P y).is_rat_of :=
      (LipschitzWith.of_dist_le_mul (K := 1) fun y y' => by
        rw [NNReal.coe_one, one_mul]
        exact (step_function_structure_entropy_decomposition_determinant.proj_dist_le_dist h_m_le_n_3 _ _).trans (probabilistic_independence_bounds.restriction_is_contraction P y y')).continuous
    unfold normed_smul_metric_space.inner_product_form normed_smul_metric_space.norm_from_origin
    fun_prop
  have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat : IsClosed {y : A.M.F | (A.pl P).b y ((A.pl P).base_point z) ≤ inner_product_form (A.field_map P y).is_rat_of (A.field_map P z).is_rat_of} :=
    isClosed_le hf hg
  have hsub : {y : A.M.F | (Set.range y.step).Finite} ⊆
      {y : A.M.F | (A.pl P).b y ((A.pl P).base_point z) ≤ inner_product_form (A.field_map P y).is_rat_of (A.field_map P z).is_rat_of} := by
    intro y hy
    have e : inner_product_form (A.field_map P y).is_rat_of (A.field_map P z).is_rat_of = inner_product_form (A.field_map P y) (A.field_map P z).is_rat_of := by
      rw [step_function_structure_entropy_decomposition_determinant.proj_mul_sub h_m_le_n_3]
      have := step_function_structure_entropy_decomposition_determinant.pairing_add_const_left (A.field_map P y) (A.field_map P z) (-(A.field_map P z).step_mean)
      change _ = inner_product_form (A.field_map P y) ((A.field_map P z).translate_step (-(A.field_map P z).step_mean))
      rw [this]; ring
    simp only [Set.mem_setOf_eq, e]
    exact bilinear_sieve_bound h P hy hz hzi
  have hd : closure {y : A.M.F | (Set.range y.step).Finite} = Set.univ := step_function_structure_entropy_decomposition_determinant.finite_range_step_dense_orthogonal_pair_lattice_steps_3.closure_eq
  exact nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat.closure_subset_iff.2 hsub (hd ▸ Set.mem_univ y)

end Arith

end additive_combinatorics_sieve
