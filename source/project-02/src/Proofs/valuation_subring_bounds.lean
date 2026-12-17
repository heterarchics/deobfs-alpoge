import Proofs.valuation_approximation_hierarchy

namespace bounded_height_framework.filter_structure_shift_lift_convexity.valuation_approximation_hierarchy
open valuation_derivation_degree.V IsLocalRing WithZero
open scoped Classical LaurentSeries
namespace valuation_coefficient_membership
variable {K L : Type} [Field K] [Field L] [Algebra K L]

theorem unit_val_eq_exp_neg_one {P : place_type_measure_minkowski_constructions K L} {u : L} (h : P.to_fin_conversion u = 1) : P.1 u = exp (-1) := by
  have u0 : u ≠ 0 := fun e => by simp [e, place_type_measure_minkowski_constructions.to_fin_conversion] at h
  rw [P.v_factors_through_W u0, h]

theorem entry_le_one {P x : place_type_measure_minkowski_constructions K L} {k : ℕ} {z : L} (hz : z ∈ bounded_element_submodule (k • scaled_y0 x)) (h : P ≠ x) : P.1 z ≤ 1 := by
  simpa [Finsupp.single_eq_of_ne h] using mem_bounded_iff_valuation_bound.1 hz P

theorem scaled_val_bound {x : place_type_measure_minkowski_constructions K L} {k : ℕ} {z : L} (hz : z ∈ bounded_element_submodule (k • scaled_y0 x)) : x.1 z ≤ exp (k : ℤ) := by
  simpa using mem_bounded_iff_valuation_bound.1 hz x

theorem alg_hom_smul_coeff (J : L →ₐ[K] K⸨X⸩) (a : K) (z : L) (l : ℤ) : (J (a • z)).coeff l = a * (J z).coeff l := by
  rw [Algebra.smul_def, map_mul, AlgHom.commutes]
  simp [HahnSeries.algebraMap_apply', HahnSeries.C_apply]

variable [IsAlgClosed K] [transcendence_cone_data K L]

theorem maps_to_zero {y : L} (h : ∀ P : place_type_measure_minkowski_constructions K L, P.1 y ≤ 1) {P : place_type_measure_minkowski_constructions K L} (hP : P.1 y < 1) : y = 0 := by
  have : y ∈ bounded_element_submodule (-scaled_y0 P) := mem_bounded_iff_valuation_bound.2 fun R => by
    rcases eq_or_ne R P with rfl | c
    · simpa using transcendental_valuation_approximation.uniformizer_valuation_lt_one.1 hP
    · simpa [Finsupp.single_eq_of_ne c] using h R
  rwa [negative_degree_divisor_is_bot (by simp), Submodule.mem_bot] at this

variable [CharZero K] {W : ValuationSubring K} {f : L} {m : ℕ} {Q : Fin m → place_type_measure_minkowski_constructions K L} {ν : counting_bound_axioms W f Q} {i : Fin m}
  {k : ℕ} {z : L} (h : prop_level_5_valuation_approximation_hierarchy_2) (hW : ∀ q : ℚ, (q : K) ∈ W)
include h hW

theorem scaled_elem_in_val_subring (ht : ν.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation) (hz : z ∈ bounded_element_submodule (k • scaled_y0 (Q i))) (hV : z ∈ (ν.log_val_sum_bound i).1.V) :
    z * evaluation_residual (Q i) f ^ k ∈ reference_subring ν i := by
  obtain ⟨⟨o, u, -⟩, -, p, -⟩ := h.valuation_data_axioms_2 K L W hW f m Q ν ht i
  obtain ⟨u1, primrec_snd_unpair⟩ := (p _).1 u
  refine (p _).2 ⟨mul_mem hV (pow_mem u1 k), fun P hP => ?_⟩
  rw [map_mul, map_pow]
  rcases eq_or_ne P (Q i) with rfl | c
  · rw [unit_val_eq_exp_neg_one o]
    refine (mul_le_mul_left (scaled_val_bound hz) _).trans_eq ?_
    rw [← exp_nsmul, ← exp_add]; simp
  · exact mul_le_one' (entry_le_one hz c) (pow_le_one' (primrec_snd_unpair P hP) k)

theorem mem_iff_exists_s (hz : z ∈ bounded_element_submodule (k • scaled_y0 (Q i))) (hV : ∀ V ∈ relevant_valuations_set W f, z ∈ V.V) {U : ValuationSubring L}
    (hU : weighted_homogeneous_support_condition W U) (hf : ¬ row_op_closed_property K U f) (c : center_subring W f U ≠ reference_subring ν i) : z ∈ center_subring W f U :=
  h.locality K L W hW f ν.tr U hU hf z (fun b hb _ => hV _ hb) fun P hP => entry_le_one hz fun e =>
    c (by rw [← hP, e]; exact (ν.centre i).symm)

theorem residue_hahn_series_zero_iff (ht : ν.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation) {J : L →ₐ[K] K⸨X⸩} (left_kernel_of_one_minus_eps : compatible_extension (Q i) (evaluation_residual (Q i) f) J)
    (hz : z ∈ bounded_element_submodule (k • scaled_y0 (Q i))) (hV : ∀ V ∈ relevant_valuations_set W f, z ∈ V.V) (hc : ∀ l ≤ 0, W.valuation ((J z).coeff l) < 1) :
    ∀ V ∈ relevant_valuations_set W f, V.subgroup_map z = 0 := by
  obtain ⟨⟨-, u, o⟩, one, p, -⟩ := h.valuation_data_axioms_2 K L W hW f m Q ν ht i
  obtain ⟨_, _, bV, tower_function_growth_tower_construction, -⟩ := h.basic K L W hW
  have z0 := hV _ (ν.log_sum_in_factorization i)
  have a0 : (ν.log_val_sum_bound i).2.1 ((ν.log_val_sum_bound i).1.subgroup_map z) < 1 := by
    have := ((h.coeff_val_equiv K L W hW f m Q ν ht i J left_kernel_of_one_minus_eps _ (scaled_elem_in_val_subring h hW ht hz z0)).2 (k + 1)).1 fun l hl => by
      have := ((h.has_laurent_expansion K L _ _).2 J left_kernel_of_one_minus_eps z).2.2 k (l - k)
      rw [zpow_natCast, sub_add_cancel] at this
      rw [this]
      exact hc _ (by omega)
    have u1 := ((p _).1 u).1
    rw [lifted_valuation.cast_zmod_mul _ z0 (pow_mem u1 k), lifted_valuation.red_pow_nat _ u1, map_mul, map_pow, unit_val_eq_exp_neg_one o, ← exp_nsmul,
      ← le_div_iff₀ exp_pos, ← exp_sub] at this
    refine transcendental_valuation_approximation.uniformizer_valuation_lt_one.2 (this.trans_eq ?_)
    congr 1; simp
  have integral_closure_via_factorization : ∀ b : tower_solution L W, b.center_subring f ≠ reference_subring ν i → z ∈ b.center_subring f := fun b c =>
    mem_iff_exists_s h hW hz hV (tower_function_growth_tower_construction b).1 ((tower_function_growth_tower_construction b).2 f).1 c
  have reg : ∀ b : tower_solution L W, b.1 ∈ relevant_valuations_set W f → b.2.1 (b.1.subgroup_map z) ≤ 1 := fun b hb => by
    by_cases c : b.center_subring f = reference_subring ν i
    · rw [one b hb c]; exact a0.le
    · exact (((tower_function_growth_tower_construction b).2 z).2.1.1 ((h.valuation_subring_set K L W hW f ν.tr _ (tower_function_growth_tower_construction b).1).2.2.1 (integral_closure_via_factorization b c))).2
  have zero : ∀ b : tower_solution L W, b.1 ∈ relevant_valuations_set W f → b.2.1 (b.1.subgroup_map z) < 1 → b.1.subgroup_map z = 0 := fun b hb hl => by
    have := (bV b.1).1
    exact maps_to_zero (fun P => reg ⟨b.1, P⟩ hb) hl
  have := h.connected K L W hW f ν.tr {V ∈ relevant_valuations_set W f | V.subgroup_map z = 0} (fun _ a => a.1)
    ⟨_, ν.log_sum_in_factorization i, zero _ (ν.log_sum_in_factorization i) a0⟩ fun b b' hb hb' e => by
      by_cases c : b.center_subring f = reference_subring ν i
      · rw [one b' hb' (e ▸ c), ← one b hb.1 c]; exact hb
      · have := ((h.valuation_subring_set K L W hW f ν.tr _ (tower_function_growth_tower_construction b).1).2.2.2.2.2.2.2.1 _ (tower_function_growth_tower_construction b').1).1 e z (integral_closure_via_factorization b c)
        exact ⟨hb', zero b' hb' (((tower_function_growth_tower_construction b').2 z).2.2.1 (this.2 (((tower_function_growth_tower_construction b).2 z).2.2.2 ⟨hV _ hb.1, by
          rw [hb.2]; simp⟩))).2⟩
  exact fun V a => (this.ge a).2

theorem coeff_in_W_implies_val_membership (ht : ν.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation) {J : L →ₐ[K] K⸨X⸩} (left_kernel_of_one_minus_eps : compatible_extension (Q i) (evaluation_residual (Q i) f) J)
    (hz : z ∈ bounded_element_submodule (k • scaled_y0 (Q i))) (hc : ∀ l ≤ 0, (J z).coeff l ∈ W) : ∀ V ∈ relevant_valuations_set W f, z ∈ V.V := by
  obtain ⟨-, -, bV, -⟩ := h.basic K L W hW
  obtain ⟨fin, ne, -⟩ := h.closure K L W hW f ν.tr
  choose a ha using fun V => (bV V).2.1 z
  obtain ⟨V₀, h₀, interleave_sequences_transcendental_element_existence⟩ := Set.exists_max_image _ (fun V => W.valuation (a V)) fin ne
  have key : ∀ (c : K) V, c * a V ∈ W → c • z ∈ V.V := fun c V e => by
    rw [← V.V.valuation_le_one_iff, Algebra.smul_def, map_mul, ha, ← map_mul, ← map_mul, V.V.valuation_le_one_iff]
    exact (V.above _).2 e
  rcases le_or_gt (W.valuation (a V₀)) 1 with c | c
  · intro V hV
    simpa using key 1 V (by rw [one_mul, ← W.valuation_le_one_iff]; exact (interleave_sequences_transcendental_element_existence V hV).trans c)
  have p := zero_lt_one.trans c
  have a0 : a V₀ ≠ 0 := fun e => by simp [e] at p
  refine absurd (residue_hahn_series_zero_iff h hW ht left_kernel_of_one_minus_eps (Submodule.smul_mem _ (a V₀)⁻¹ hz) (fun V hV => key _ V ?_)
    (fun l hl => ?_) V₀ h₀) (V₀.valuation_eq_one_iff_unit_map_nonzero.2 ?_)
  · rw [← W.valuation_le_one_iff, map_mul, map_inv₀, inv_mul_le_one₀ p]; exact interleave_sequences_transcendental_element_existence V hV
  · rw [alg_hom_smul_coeff, map_mul, map_inv₀, inv_mul_lt_one₀ p]
    exact ((W.valuation_le_one_iff _).2 (hc l hl)).trans_lt c
  · rw [Algebra.smul_def, map_mul, ha, ← map_mul, ← map_mul, inv_mul_cancel₀ a0, map_one, map_one]

end valuation_coefficient_membership
open valuation_coefficient_membership

theorem main_result_valuation_approximation_hierarchy (h : prop_level_5_valuation_approximation_hierarchy_2) : valuation_approximation_hierarchy.theta_map_rational_linear := by
  intro K L _ _ _ _ _ _ W hW f m Q ν ht i J left_kernel_of_one_minus_eps k z hz hc
  have hV := coeff_in_W_implies_val_membership h hW ht left_kernel_of_one_minus_eps hz hc
  refine ⟨scaled_elem_in_val_subring h hW ht hz (hV _ (ν.log_sum_in_factorization i)), fun j => ?_⟩
  rcases eq_or_ne j i with rfl | c
  · rcases le_or_gt ((Q j).1 z) 1 with e | e
    · have := ((h.has_laurent_expansion K L _ _).2 J left_kernel_of_one_minus_eps z).2.1 0 e
      rw [zpow_zero, mul_one] at this
      exact this ▸ hc _ (by simp)
    · rw [place_type_measure_minkowski_constructions.ev_eq_zero_of_val_gt_one _ e]; exact zero_mem _
  · obtain ⟨a, b⟩ := (h.basic K L W hW).2.2.2.2 (Q j)
    refine ((b z).2.1.1 ((h.valuation_subring_set K L W hW f ν.tr _ a).2.2.1 (mem_iff_exists_s (ν := ν) h hW hz hV a (b f).1 fun e =>
      c (ν.inj ?_)))).2
    exact (h.valuation_data_axioms_2 K L W hW f m Q ν ht i).2.1 _ (ν.log_sum_in_factorization j) ((ν.centre j).trans e)

end bounded_height_framework.filter_structure_shift_lift_convexity.valuation_approximation_hierarchy
