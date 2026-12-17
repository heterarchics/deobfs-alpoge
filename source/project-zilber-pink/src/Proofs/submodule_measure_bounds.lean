module
public import Proofs.matroid_field_bridge
public import Proofs.step_function_lattice_metric
import Proofs.reduction_preserves_lattice
import Proofs.reduction_map_monotonicity
import Proofs.scaled_power_increment_density
import Proofs.step_convolution_sup
import Proofs.permutation_matrix_submodule_eval
import Proofs.projection_orth_decomp
import Proofs.lattice_step_functions

@[expose] public section

noncomputable section
namespace additive_combinatorics_sieve.Field.field_bridge_data
open entropy_decomposition_determinant normed_smul_metric_space
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : finite_strict_complete_distance.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : field_bridge_data 𝔽 O M P 𝔓} {ι : O →+* algebraic_closure_zmod P} {R : finite_strict_complete_distance.{0} (algebraic_closure_zmod P)}

theorem inf_complement_unit {T : entropy_decomposition_determinant.ring_like_structure_on_relation} {U : T.Sub Unit} (hU : T.is_admissible_sub U) {t : ℝ} (ht : 0 ≤ t) :
    T.nat_poly_bound_growth_bound_predicates (-t) U ⊓ T.o = U := by
  have h_valuation_eq : T.o ∈ T.C Unit := by simpa [entropy_decomposition_determinant.ring_like_structure_on_relation.sub_pow_unit_eq_id] using (entropy_decomposition_determinant.ring_like_structure_on_relation.pow_in_class (T := T) (ι := Unit))
  have h1 : T.nat_poly_bound_growth_bound_predicates (-t) (T.nat_poly_bound_growth_bound_predicates t T.o) = T.o := by
    rw [← entropy_decomposition_determinant.ring_like_structure_on_relation.add_apply_2 _ _ h_valuation_eq, neg_add_cancel, entropy_decomposition_determinant.ring_like_structure_on_relation.shift_zero_eq_id_shift_lift_convexity h_valuation_eq]
  have h2 : T.nat_poly_bound_growth_bound_predicates (-t) (T.nat_poly_bound_growth_bound_predicates t U) = U := by
    rw [← entropy_decomposition_determinant.ring_like_structure_on_relation.add_apply_2 _ _ hU.1, neg_add_cancel, entropy_decomposition_determinant.ring_like_structure_on_relation.shift_zero_eq_id_shift_lift_convexity hU.1]
  have hp : U ⊓ T.nat_poly_bound_growth_bound_predicates t T.o = T.nat_poly_bound_growth_bound_predicates t U := by
    simpa [entropy_decomposition_determinant.ring_like_structure_on_relation.sub_pow_unit_eq_id] using hU.2.2 t ht
  calc T.nat_poly_bound_growth_bound_predicates (-t) U ⊓ T.o = T.nat_poly_bound_growth_bound_predicates (-t) U ⊓ T.nat_poly_bound_growth_bound_predicates (-t) (T.nat_poly_bound_growth_bound_predicates t T.o) := by rw [h1]
    _ = T.nat_poly_bound_growth_bound_predicates (-t) (U ⊓ T.nat_poly_bound_growth_bound_predicates t T.o) := (entropy_decomposition_determinant.ring_like_structure_on_relation.inf_shift_lift_convexity _ hU.1 (T.power_in_span t _ h_valuation_eq)).symm
    _ = U := by rw [hp, h2]

theorem zero_mem_C {T : entropy_decomposition_determinant.ring_like_structure_on_relation} : T.o ∈ T.C Unit := by
  simpa [entropy_decomposition_determinant.ring_like_structure_on_relation.sub_pow_unit_eq_id] using (entropy_decomposition_determinant.ring_like_structure_on_relation.pow_in_class (T := T) (ι := Unit))

theorem translate_meet_bound {T : entropy_decomposition_determinant.ring_like_structure_on_relation} {S U n : T.Sub Unit} (hS : T.is_admissible_sub S) (hU : T.is_admissible_sub U) (hn : n ∈ T.C Unit)
    {b N : ℝ} (h_b_le_n : b ≤ N) (bound_monotone_exponent : n ≤ T.nat_poly_bound_growth_bound_predicates (1 - b) T.o ⊔ T.nat_poly_bound_growth_bound_predicates (-N) U) :
    T.nat_poly_bound_growth_bound_predicates b (n ⊓ T.nat_poly_bound_growth_bound_predicates (-b) S) ≤ S ⊓ T.holds_for_small_eta 1 U := by
  have h_valuation_eq := zero_mem_C (T := T)
  have hSo : S ≤ T.o := by simpa [entropy_decomposition_determinant.ring_like_structure_on_relation.sub_pow_unit_eq_id] using hS.2.1
  have hmem : T.nat_poly_bound_growth_bound_predicates (1 - b) T.o ⊔ T.nat_poly_bound_growth_bound_predicates (-N) U ∈ T.C Unit :=
    (T.C Unit).sup_mem (T.power_in_span _ _ h_valuation_eq) (T.power_in_span _ _ hU.1)
  have e1 : T.nat_poly_bound_growth_bound_predicates b (n ⊓ T.nat_poly_bound_growth_bound_predicates (-b) S) = T.nat_poly_bound_growth_bound_predicates b n ⊓ S := by
    rw [entropy_decomposition_determinant.ring_like_structure_on_relation.inf_shift_lift_convexity _ hn (T.power_in_span _ _ hS.1), ← entropy_decomposition_determinant.ring_like_structure_on_relation.add_apply_2 _ _ hS.1, add_neg_cancel,
      entropy_decomposition_determinant.ring_like_structure_on_relation.shift_zero_eq_id_shift_lift_convexity hS.1]
  have e2 : T.nat_poly_bound_growth_bound_predicates b (T.nat_poly_bound_growth_bound_predicates (1 - b) T.o ⊔ T.nat_poly_bound_growth_bound_predicates (-N) U) = T.nat_poly_bound_growth_bound_predicates 1 T.o ⊔ T.nat_poly_bound_growth_bound_predicates (-(N - b)) U := by
    rw [entropy_decomposition_determinant.ring_like_structure_on_relation.sup_shift_lift_convexity _ (T.power_in_span _ _ h_valuation_eq) (T.power_in_span _ _ hU.1), ← entropy_decomposition_determinant.ring_like_structure_on_relation.add_apply_2 _ _ h_valuation_eq,
      ← entropy_decomposition_determinant.ring_like_structure_on_relation.add_apply_2 _ _ hU.1]
    congr 2 <;> ring
  have h1 : T.nat_poly_bound_growth_bound_predicates b n ≤ T.nat_poly_bound_growth_bound_predicates 1 T.o ⊔ T.nat_poly_bound_growth_bound_predicates (-(N - b)) U := by
    rw [← e2]; exact (entropy_decomposition_determinant.ring_like_structure_on_relation.strict_mono_iff b hn hmem).2 bound_monotone_exponent
  have h2 : (T.nat_poly_bound_growth_bound_predicates 1 T.o ⊔ T.nat_poly_bound_growth_bound_predicates (-(N - b)) U) ⊓ T.o = T.nat_poly_bound_growth_bound_predicates 1 T.o ⊔ U := by
    rw [sup_inf_assoc_of_le _ (T.infl_bound_via 1 zero_le_one _ h_valuation_eq), inf_complement_unit hU (by linarith)]
  rw [e1]
  refine le_inf inf_le_right ?_
  calc T.nat_poly_bound_growth_bound_predicates b n ⊓ S ≤ (T.nat_poly_bound_growth_bound_predicates 1 T.o ⊔ T.nat_poly_bound_growth_bound_predicates (-(N - b)) U) ⊓ T.o := inf_le_inf h1 hSo
    _ = T.nat_poly_bound_growth_bound_predicates 1 T.o ⊔ U := h2
    _ = T.holds_for_small_eta 1 U := by simp [entropy_decomposition_determinant.ring_like_structure_on_relation.holds_for_small_eta, entropy_decomposition_determinant.ring_like_structure_on_relation.sub_pow_unit_eq_id, sup_comm]

theorem inductive_meet_bound_sum {T : entropy_decomposition_determinant.ring_like_structure_on_relation} {S n : T.Sub Unit} (hS : T.is_admissible_sub S) (hn : n ∈ T.C Unit) (hon : T.o ≤ n)
    {N : ℕ} {U : ℕ → T.Sub Unit} (hU : ∀ b, T.is_admissible_sub (U b))
    (bound_monotone_exponent : ∀ b : ℕ, 1 ≤ b → b ≤ N → n ≤ T.nat_poly_bound_growth_bound_predicates (1 - (b : ℝ)) T.o ⊔ T.nat_poly_bound_growth_bound_predicates (-(N : ℝ)) (U b)) :
    ∀ m : ℕ, m ≤ N → T.rel (n ⊓ T.nat_poly_bound_growth_bound_predicates (-(m : ℝ)) S) S ≤
      ∑ b ∈ Finset.Icc 1 m, ENNReal.ofReal (T.rank_in_subset (T.holds_for_small_eta 1 S ⊓ T.holds_for_small_eta 1 (U b))) := by
  have h_valuation_eq := zero_mem_C (T := T)
  have hSo : S ≤ T.o := by simpa [entropy_decomposition_determinant.ring_like_structure_on_relation.sub_pow_unit_eq_id] using hS.2.1
  intro m
  induction m with
  | zero =>
    intro _
    have : n ⊓ T.nat_poly_bound_growth_bound_predicates (-((0 : ℕ) : ℝ)) S = S := by
      rw [Nat.cast_zero, neg_zero, entropy_decomposition_determinant.ring_like_structure_on_relation.shift_zero_eq_id_shift_lift_convexity hS.1]; exact inf_eq_right.2 (hSo.trans hon)
    rw [this, distance_structure_entropy_decomposition_determinant.rel_self_zero_ultrafilter_limit_completeness]; exact bot_le
  | succ m ih =>
    intro hm
    have hmN : m ≤ N := Nat.le_of_succ_le hm
    have a1 : T.nat_poly_bound_growth_bound_predicates (-(m : ℝ)) S ≤ T.nat_poly_bound_growth_bound_predicates (-((m + 1 : ℕ) : ℝ)) S :=
      entropy_decomposition_determinant.ring_like_structure_on_relation.antitone_in_time (by push_cast; linarith) hS.1
    have a2 : T.nat_poly_bound_growth_bound_predicates (-((m + 1 : ℕ) : ℝ)) S ⊓ T.nat_poly_bound_growth_bound_predicates (-(m : ℝ)) T.o = T.nat_poly_bound_growth_bound_predicates (-(m : ℝ)) S := by
      have : T.nat_poly_bound_growth_bound_predicates (-((m + 1 : ℕ) : ℝ)) S = T.nat_poly_bound_growth_bound_predicates (-(m : ℝ)) (T.nat_poly_bound_growth_bound_predicates (-1) S) := by
        rw [← entropy_decomposition_determinant.ring_like_structure_on_relation.add_apply_2 _ _ hS.1]; congr 1; push_cast; ring
      rw [this, ← entropy_decomposition_determinant.ring_like_structure_on_relation.inf_shift_lift_convexity _ (T.power_in_span _ _ hS.1) h_valuation_eq, inf_complement_unit hS zero_le_one]
    have third_component_7 : (n ⊓ T.nat_poly_bound_growth_bound_predicates (-((m + 1 : ℕ) : ℝ)) S) ⊓ (n ⊓ T.nat_poly_bound_growth_bound_predicates (-(m : ℝ)) S) =
        (n ⊓ T.nat_poly_bound_growth_bound_predicates (-((m + 1 : ℕ) : ℝ)) S) ⊓ T.nat_poly_bound_growth_bound_predicates (-(m : ℝ)) T.o := by
      rw [inf_eq_right.2 (inf_le_inf_left n a1), inf_assoc, a2]
    have hXC : n ⊓ T.nat_poly_bound_growth_bound_predicates (-((m + 1 : ℕ) : ℝ)) S ∈ T.C Unit := (T.C Unit).inf_mem hn (T.power_in_span _ _ hS.1)
    have hle : T.nat_poly_bound_growth_bound_predicates ((m + 1 : ℕ) : ℝ) (n ⊓ T.nat_poly_bound_growth_bound_predicates (-((m + 1 : ℕ) : ℝ)) S) ≤
        T.holds_for_small_eta 1 S ⊓ T.holds_for_small_eta 1 (U (m + 1)) :=
      (translate_meet_bound hS (hU _) hn (by exact_mod_cast hm) (bound_monotone_exponent (m + 1) (by omega) hm)).trans
        (inf_le_inf_right _ (by simp only [entropy_decomposition_determinant.ring_like_structure_on_relation.holds_for_small_eta]; exact le_sup_left))
    have hwo : T.holds_for_small_eta 1 S ⊓ T.holds_for_small_eta 1 (U (m + 1)) ≤ T.o.pow Unit := by
      rw [entropy_decomposition_determinant.ring_like_structure_on_relation.sub_pow_unit_eq_id]
      exact inf_le_left.trans (sup_le hSo (by simpa [entropy_decomposition_determinant.ring_like_structure_on_relation.sub_pow_unit_eq_id] using T.infl_bound_via 1 zero_le_one _ h_valuation_eq))
    have hfin := entropy_decomposition_determinant.scaled_increment_density.rel_finite_for_pow_element hwo zero_le_one
    have reduce_polynomial_identity_to_S : T.rel (n ⊓ T.nat_poly_bound_growth_bound_predicates (-((m + 1 : ℕ) : ℝ)) S) (n ⊓ T.nat_poly_bound_growth_bound_predicates (-(m : ℝ)) S) ≤
        ENNReal.ofReal (T.rank_in_subset (T.holds_for_small_eta 1 S ⊓ T.holds_for_small_eta 1 (U (m + 1)))) := by
      rw [distance_structure_entropy_decomposition_determinant.rel_meet_congr _ third_component_7, ← entropy_decomposition_determinant.ring_like_structure_on_relation.rel_scaled_by_t ((m + 1 : ℕ) : ℝ) hXC (T.power_in_span _ _ h_valuation_eq),
        ← entropy_decomposition_determinant.ring_like_structure_on_relation.add_apply_2 _ _ h_valuation_eq]
      have e : ((m + 1 : ℕ) : ℝ) + -(m : ℝ) = 1 := by push_cast; ring
      rw [e, entropy_decomposition_determinant.ring_like_structure_on_relation.rank_in_subset, ENNReal.ofReal_toReal hfin]
      simpa [entropy_decomposition_determinant.ring_like_structure_on_relation.sub_pow_unit_eq_id] using distance_structure_entropy_decomposition_determinant.rel_mono_left_modular_lattice_metric_3 _ hle (T.nat_poly_bound_growth_bound_predicates 1 T.o)
    calc T.rel (n ⊓ T.nat_poly_bound_growth_bound_predicates (-((m + 1 : ℕ) : ℝ)) S) S
        ≤ T.rel (n ⊓ T.nat_poly_bound_growth_bound_predicates (-((m + 1 : ℕ) : ℝ)) S) (n ⊓ T.nat_poly_bound_growth_bound_predicates (-(m : ℝ)) S) +
            T.rel (n ⊓ T.nat_poly_bound_growth_bound_predicates (-(m : ℝ)) S) S := distance_structure_entropy_decomposition_determinant.rel_triangle_ineq _ _ _ _
      _ ≤ ENNReal.ofReal (T.rank_in_subset (T.holds_for_small_eta 1 S ⊓ T.holds_for_small_eta 1 (U (m + 1)))) +
            ∑ b ∈ Finset.Icc 1 m, ENNReal.ofReal (T.rank_in_subset (T.holds_for_small_eta 1 S ⊓ T.holds_for_small_eta 1 (U b))) :=
          add_le_add reduce_polynomial_identity_to_S (ih hmN)
      _ = ∑ b ∈ Finset.Icc 1 (m + 1), ENNReal.ofReal (T.rank_in_subset (T.holds_for_small_eta 1 S ⊓ T.holds_for_small_eta 1 (U b))) := by
          rw [Finset.sum_Icc_succ_top (by omega), add_comm]

theorem submodule_measure_upper_bound {T : entropy_decomposition_determinant.ring_like_structure_on_relation} {S n : T.Sub Unit} (hS : T.is_admissible_sub S) (hn : n ∈ T.L Unit) (hon : T.o ≤ n)
    {N : ℕ} (hnN : n ≤ T.nat_poly_bound_growth_bound_predicates (-(N : ℝ)) T.o) {U : ℕ → T.Sub Unit} (hU : ∀ b, T.is_admissible_sub (U b))
    (bound_monotone_exponent : ∀ b : ℕ, 1 ≤ b → b ≤ N → n ≤ T.nat_poly_bound_growth_bound_predicates (1 - (b : ℝ)) T.o ⊔ T.nat_poly_bound_growth_bound_predicates (-(N : ℝ)) (U b)) :
    T.limit_under_at_top_def S n ≤ ∑ b ∈ Finset.Icc 1 N, T.rank_in_subset (T.holds_for_small_eta 1 S ⊓ T.holds_for_small_eta 1 (U b)) := by
  rw [entropy_decomposition_determinant.ring_like_structure_on_relation.limit_equals_meet_under_bound hS hn hnN, entropy_decomposition_determinant.ring_like_structure_on_relation.sub_pow_unit_eq_id, entropy_decomposition_determinant.ring_like_structure_on_relation.property_R_monotone_with_params]
  have hch := inductive_meet_bound_sum hS (T.pointwise_bound Unit hn) hon hU bound_monotone_exponent N le_rfl
  have hnn : ∀ b, 0 ≤ T.rank_in_subset (T.holds_for_small_eta 1 S ⊓ T.holds_for_small_eta 1 (U b)) := fun b => ENNReal.toReal_nonneg
  rw [← ENNReal.ofReal_sum_of_nonneg (fun b _ => hnn b)] at hch
  have h1 := ENNReal.toReal_le_of_le_ofReal (Finset.sum_nonneg (fun b _ => hnn b)) hch
  linarith [ENNReal.toReal_nonneg (a := T.rel S (n ⊓ T.nat_poly_bound_growth_bound_predicates (-(N : ℝ)) S))]

theorem step_function_point_bounds {𝔏 : Type} [valued_complete_lattice 𝔏] (v : entropy_decomposition_determinant.theory_with_continuous_lub 𝔏) {z : step_function_structure_entropy_decomposition_determinant 𝔏}
    (hz : (Set.range z.step).Finite) (hzi : ∀ a : ℝ, z.step a = z.step ((⌈a⌉ : ℤ) : ℝ)) {N : ℕ}
    (hR : step_function_structure_entropy_decomposition_determinant.bounded_support_step z N) :
    v.T.o ≤ (v.step_function_map (z.translate_step N)).pt.1 ∧
    (v.step_function_map (z.translate_step N)).pt.1 ≤ v.T.nat_poly_bound_growth_bound_predicates (-((2 * N : ℕ) : ℝ)) v.T.o ∧
    ∀ b : ℕ, 1 ≤ b → b ≤ 2 * N → (v.step_function_map (z.translate_step N)).pt.1 ≤
      v.T.nat_poly_bound_growth_bound_predicates (1 - (b : ℝ)) v.T.o ⊔ v.T.nat_poly_bound_growth_bound_predicates (-((2 * N : ℕ) : ℝ)) (v.conjugate_tau ((z.translate_step N).step b)) := by
  have h_valuation_eq : v.T.o ∈ v.T.C Unit := zero_mem_C
  have hfin : (Set.range (z.translate_step N).step).Finite := by
    refine hz.subset ?_
    rintro _ ⟨a, rfl⟩
    exact ⟨a - N, by simp⟩
  have h_shift_translation := v.range_finite_2 (z.translate_step N) hfin
  have h_uniform_avg_in : ∀ S, v.conjugate_tau S ∈ v.T.C Unit := fun S => (v.pure S).1
  have uniform_avg_bound : ∀ S, v.conjugate_tau S ≤ v.T.o := fun S => by
    simpa [entropy_decomposition_determinant.ring_like_structure_on_relation.sub_pow_unit_eq_id] using (v.pure S).2.1
  have support_is_pwo : ∀ β S, v.T.nat_poly_bound_growth_bound_predicates (-β) (v.conjugate_tau S) ≤ v.T.nat_poly_bound_growth_bound_predicates (-β) v.T.o := fun β S =>
    (entropy_decomposition_determinant.ring_like_structure_on_relation.strict_mono_iff _ (h_uniform_avg_in S) h_valuation_eq).2 (uniform_avg_bound S)
  have h_det_norm_lower_bound : ∀ β : ℝ, ((2 * N : ℕ) : ℝ) < β → v.T.nat_poly_bound_growth_bound_predicates (-β) (v.conjugate_tau ((z.translate_step N).step β)) = ⊥ := by
    intro β hβ
    have : (z.translate_step N).step β = ⊥ := by
      simp only [step_function_structure_entropy_decomposition_determinant.shift_step_eq_translate]; exact hR.high _ (by push_cast at hβ; linarith)
    rw [this, v.lattice_map_bot_is_bot, entropy_decomposition_determinant.ring_like_structure_on_relation.shift_preserves_bot]
  refine ⟨?_, ?_, ?_⟩
  · apply h_shift_translation.1
    refine ⟨0, ?_⟩
    have : (z.translate_step N).step 0 = ⊤ := by
      simp only [step_function_structure_entropy_decomposition_determinant.shift_step_eq_translate, zero_sub]; exact hR.low _ le_rfl
    dsimp only
    rw [this, v.matrix_sub_top_eq_pow, neg_zero]
    exact entropy_decomposition_determinant.ring_like_structure_on_relation.shift_zero_eq_id_shift_lift_convexity h_valuation_eq
  · apply h_shift_translation.2
    rintro _ ⟨β, rfl⟩
    dsimp only
    by_cases hβ : ((2 * N : ℕ) : ℝ) < β
    · rw [h_det_norm_lower_bound β hβ]; exact bot_le
    · push Not at hβ
      exact (support_is_pwo β _).trans (entropy_decomposition_determinant.ring_like_structure_on_relation.antitone_in_time (by linarith) h_valuation_eq)
  · intro b hb1 hb2
    have complement_exists_2 := h_uniform_avg_in ((z.translate_step N).step b)
    apply h_shift_translation.2
    rintro _ ⟨β, rfl⟩
    dsimp only
    by_cases hβ : ((2 * N : ℕ) : ℝ) < β
    · rw [h_det_norm_lower_bound β hβ]; exact bot_le
    · push Not at hβ
      by_cases h_bounded_height_3 : β ≤ (b : ℝ) - 1
      · exact ((support_is_pwo β _).trans (entropy_decomposition_determinant.ring_like_structure_on_relation.antitone_in_time (by linarith) h_valuation_eq)).trans le_sup_left
      · push Not at h_bounded_height_3
        refine le_sup_of_le_right ?_
        have reduce_polynomial_identity_to_S : (z.translate_step N).step β ≤ (z.translate_step N).step b := by
          simp only [step_function_structure_entropy_decomposition_determinant.shift_step_eq_translate]
          rw [hzi (β - N)]
          apply z.anti
          have : ((b : ℤ) - N) ≤ ⌈β - N⌉ := by
            rw [Int.le_ceil_iff]; push_cast; linarith
          exact_mod_cast this
        calc v.T.nat_poly_bound_growth_bound_predicates (-β) (v.conjugate_tau ((z.translate_step N).step β))
            ≤ v.T.nat_poly_bound_growth_bound_predicates (-β) (v.conjugate_tau ((z.translate_step N).step b)) :=
              (entropy_decomposition_determinant.ring_like_structure_on_relation.strict_mono_iff _ (h_uniform_avg_in _) complement_exists_2).2 (v.conjugate_tau.monotone reduce_polynomial_identity_to_S)
          _ ≤ v.T.nat_poly_bound_growth_bound_predicates (-((2 * N : ℕ) : ℝ)) (v.conjugate_tau ((z.translate_step N).step b)) :=
              entropy_decomposition_determinant.ring_like_structure_on_relation.antitone_in_time (by linarith) complement_exists_2

theorem sum_reindex_reverse (N : ℕ) (f : ℕ → ℝ) :
    ∑ b ∈ Finset.Icc 1 N, f b = ∑ i ∈ Finset.range N, f (N - i) := by
  apply Finset.sum_nbij' (fun b => N - b) (fun i => N - i)
  · intro b hb; simp only [Finset.mem_Icc, Finset.mem_range] at *; omega
  · intro i hi; simp only [Finset.mem_Icc, Finset.mem_range] at *; omega
  · intro b hb; simp only [Finset.mem_Icc] at *; omega
  · intro i hi; simp only [Finset.mem_range] at *; omega
  · intro b hb; simp only [Finset.mem_Icc] at hb; congr 1; omega

theorem measure_bound_via_reduction (Z : reduction_data_field_valuation_galois B ι R) (S : M.Sub Unit) {z : M.F} (hz : (Set.range z.step).Finite)
    (hzi : ∀ a : ℝ, z.step a = z.step ((⌈a⌉ : ℤ) : ℝ)) :
    B.T.limit_under_at_top_def (B.conjugate_tau S) (B.valuation_subring_from_prime_ideal_valuation_galois_descent.nonunit_iff_valuation_lt_one z).pt.1 ≤ fin_sum_inclusion (step_function_structure_entropy_decomposition_determinant.lift_equiv (Z.red S)) (Z.field_map z).is_rat_of := by
  obtain ⟨pair_relation_def, r_nonneg⟩ := step_function_structure_entropy_decomposition_determinant.finite_range_step_has_bounded_variation hz
  set N : ℕ := ⌈(pair_relation_def : ℝ)⌉₊ with card_def_2
  have h_matrix_eq : (pair_relation_def : ℝ) ≤ N := Nat.le_ceil _
  have hR : step_function_structure_entropy_decomposition_determinant.bounded_support_step z N := ⟨fun a ha => r_nonneg.low a (by linarith), fun a ha => r_nonneg.high a (by linarith)⟩
  obtain ⟨h1, h2, h3⟩ := step_function_point_bounds B.valuation_subring_from_prime_ideal_valuation_galois_descent hz hzi hR
  have hpure := B.approx_dual_basis S
  have construction_bound := submodule_measure_upper_bound hpure.1 (B.valuation_subring_from_prime_ideal_valuation_galois_descent.step_function_map (z.translate_step N)).pt.2 h1 h2
    (U := fun b => B.conjugate_tau ((z.translate_step N).step b)) (fun b => (B.approx_dual_basis _).1) h3
  simp only [red_preserves_meet Z] at construction_bound
  have hnz : (B.valuation_subring_from_prime_ideal_valuation_galois_descent.step_function_map z).pt.1 ∈ B.T.L Unit := (B.valuation_subring_from_prime_ideal_valuation_galois_descent.step_function_map z).pt.2
  have e2 : (B.valuation_subring_from_prime_ideal_valuation_galois_descent.nonunit_iff_valuation_lt_one z).pt.1 = B.T.nat_poly_bound_growth_bound_predicates (-(-z.step_mean)) (B.valuation_subring_from_prime_ideal_valuation_galois_descent.step_function_map z).pt.1 := by
    rw [neg_neg]; exact B.valuation_subring_from_prime_ideal_valuation_galois_descent.g_first_coord_via_T z
  have hna : (B.valuation_subring_from_prime_ideal_valuation_galois_descent.step_function_map (z.translate_step N)).pt.1 = B.T.nat_poly_bound_growth_bound_predicates (-(N : ℝ)) (B.valuation_subring_from_prime_ideal_valuation_galois_descent.step_function_map z).pt.1 :=
    B.valuation_subring_from_prime_ideal_valuation_galois_descent.translation_conjugates_f z N
  have k_leq_R_bound := entropy_decomposition_determinant.ring_like_structure_on_relation.height_shift_by_scaling hpure.1 hnz (-z.step_mean)
  have card_le_two_pow_T := entropy_decomposition_determinant.ring_like_structure_on_relation.height_shift_by_scaling hpure.1 hnz (N : ℝ)
  rw [hna, card_le_two_pow_T] at construction_bound
  have computable_bound_existence_established : Z.red (⊥ : M.Sub Unit) = ⊥ :=
    (finite_strict_complete_distance.rank_antisymm_matroid_filtration_valuation_3 bot_le (by rw [Z.preserves_lattice_configuration_box_element, finite_strict_complete_distance.rank_bot_zero, finite_strict_complete_distance.rank_bot_zero])).symm
  have hIS : matrix_step_filtration_foundations.integer_valued_step_convolution.step_is_integer_valued (Z.field_map z) := by
    intro a; rw [reduction_data_field_valuation_galois.red_step_commutes, reduction_data_field_valuation_galois.red_step_commutes, hzi a]
  have h_witness_20 : step_function_structure_entropy_decomposition_determinant.bounded_support_step (Z.field_map z) N :=
    ⟨fun a ha => by rw [reduction_data_field_valuation_galois.red_step_commutes, hR.low a ha, Z.red_top_is_top_ring_hom_reduction_properties],
     fun a ha => by rw [reduction_data_field_valuation_galois.red_step_commutes, hR.high a ha, computable_bound_existence_established]⟩
  have hip := matrix_step_filtration_foundations.integer_valued_step_convolution.step_is_integer_valued.meet_val_sum_identity hIS h_witness_20 (Z.red S)
  have hsum : ∑ b ∈ Finset.Icc 1 (2 * N), finite_strict_complete_distance.theta_log_map (M := R)
      (Z.red S ⊓ Z.red ((z.translate_step N).step b)) =
      ∑ i ∈ Finset.range (2 * N), entropy_decomposition_determinant.val (Z.red S ⊓ (Z.field_map z).step (N - i)) := by
    rw [sum_reindex_reverse]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    have hi' : i ≤ 2 * N := by simp only [Finset.mem_range] at hi; omega
    have hc : ((2 * N - i : ℕ) : ℝ) - N = N - i := by rw [Nat.cast_sub hi']; push_cast; ring
    rw [finite_strict_complete_distance.val_unfold, reduction_data_field_valuation_galois.red_step_commutes, step_function_structure_entropy_decomposition_determinant.shift_step_eq_translate, hc]
  have h_sieve_weight_2 : fin_sum_inclusion (step_function_structure_entropy_decomposition_determinant.lift_equiv (Z.red S)) (Z.field_map z).is_rat_of =
      fin_sum_inclusion (step_function_structure_entropy_decomposition_determinant.lift_equiv (Z.red S)) (Z.field_map z) + (-(Z.field_map z).step_mean) * (step_function_structure_entropy_decomposition_determinant.lift_equiv (Z.red S)).step_mean :=
    step_function_structure_entropy_decomposition_determinant.pairing_add_const_left _ _ _
  have complex_sign_to_zmod2 : entropy_decomposition_determinant.val (Z.red S) = finite_strict_complete_distance.theta_log_map S := by rw [finite_strict_complete_distance.val_unfold, Z.preserves_lattice_configuration_box_element]
  rw [step_function_structure_entropy_decomposition_determinant.step_mean_eq_val, complex_sign_to_zmod2, (Z.map_preserves_lattice_configuration_box_element_3 z).1] at h_sieve_weight_2
  have local_weight_eq : B.T.limit_under_at_top_def (B.conjugate_tau S) (B.valuation_subring_from_prime_ideal_valuation_galois_descent.nonunit_iff_valuation_lt_one z).pt.1 =
      B.T.limit_under_at_top_def (B.conjugate_tau S) (B.valuation_subring_from_prime_ideal_valuation_galois_descent.step_function_map z).pt.1 + -z.step_mean * B.T.rank_in_subset (B.conjugate_tau S) := by
    rw [e2]; exact k_leq_R_bound
  rw [local_weight_eq, h_sieve_weight_2, hpure.2]
  rw [hpure.2] at construction_bound
  rw [complex_sign_to_zmod2] at hip
  linarith

end additive_combinatorics_sieve.Field.field_bridge_data
