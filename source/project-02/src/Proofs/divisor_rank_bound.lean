import Proofs.submodule_rank_pair_property
import Proofs.laurent_series_valuation_3

namespace bounded_height_framework.reduced_basis_valuation.Pair.divisor_rank_bound

open Module

variable {k F : Type} [Field k] [Field F] [Algebra k F] [alg_closed_char_zero_with_transcendental_ext k F]
  (L : IntermediateField k F) [alg_closed_char_zero_with_transcendental_ext k L] [FiniteDimensional L F]

theorem exists_chart_structure (hL : conjecture_bundle_reduced_basis_valuation) (D : divisor_data k F) (hD : ∀ Q, 0 ≤ D Q) :
    ∃ E₀ : divisor_data k L, 0 ≤ E₀.degree_2 ∧
      (∀ P : valuation_subring_data_reduced_basis_valuation k L, ∃ Q : valuation_subring_data_reduced_basis_valuation k F, Q.restrict_2 L = P ∧ 0 < Q.restricted_degree L ∧
        D Q < (Q.restricted_degree L : ℤ) * (E₀ P + 1)) ∧
      (finrank L F : ℤ) * E₀.degree_2 ≤ D.degree_2 := by
  classical
  choose S s_in_sublattice h_finite_support_7 using fun P : valuation_subring_data_reduced_basis_valuation k L => hL.place_split_sum_eq_deg k L F P
  have hpos : 0 < finrank L F := Module.finrank_pos
  have exists_orthogonal_nilpotent_element : ∀ P : valuation_subring_data_reduced_basis_valuation k L, ∃ Q ∈ S P, 0 < Q.restricted_degree L ∧
      ∀ Q' ∈ S P, 0 < Q'.restricted_degree L → D Q / (Q.restricted_degree L : ℤ) ≤ D Q' / (Q'.restricted_degree L : ℤ) := by
    intro P
    have kernel_nonzero : ((S P).filter fun Q => 0 < Q.restricted_degree L).Nonempty := by
      obtain ⟨Q, hQ, h_log_height_nonneg_2⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s := S P)
        (f := fun Q => Q.restricted_degree L) (by rw [h_finite_support_7 P]; omega)
      exact ⟨Q, Finset.mem_filter.mpr ⟨hQ, Nat.pos_of_ne_zero h_log_height_nonneg_2⟩⟩
    obtain ⟨Q, hQ, min_image_witness_2⟩ := Finset.exists_min_image _ (fun Q => D Q / (Q.restricted_degree L : ℤ)) kernel_nonzero
    rw [Finset.mem_filter] at hQ
    exact ⟨Q, hQ.1, hQ.2, fun Q' hQ' h' => min_image_witness_2 Q' (Finset.mem_filter.mpr ⟨hQ', h'⟩)⟩
  choose quasi_parallelogram_law orthogonal_nilpotent h_orthogonal_2 orthogonal_nilpotent_3 using exists_orthogonal_nilpotent_element
  set φ : valuation_subring_data_reduced_basis_valuation k L → ℤ := fun P => D (quasi_parallelogram_law P) / ((quasi_parallelogram_law P).restricted_degree L : ℤ) with hφ
  have h_phi_nonneg : ∀ P, 0 ≤ φ P := fun P => Int.ediv_nonneg (hD _) (Int.natCast_nonneg _)
  have valuation_bound_19 : ∀ Q : valuation_subring_data_reduced_basis_valuation k F, (Q.restricted_degree L : ℤ) * φ (Q.restrict_2 L) ≤ D Q := by
    intro Q
    have h_q_lt_two_pow : Q ∈ S (Q.restrict_2 L) := (s_in_sublattice _ Q).mp rfl
    rcases Nat.eq_zero_or_pos (Q.restricted_degree L) with h0 | h0
    · simp [h0, hD Q]
    · calc (Q.restricted_degree L : ℤ) * φ (Q.restrict_2 L) ≤ (Q.restricted_degree L : ℤ) * (D Q / (Q.restricted_degree L : ℤ)) :=
            mul_le_mul_of_nonneg_left (orthogonal_nilpotent_3 _ Q h_q_lt_two_pow h0) (Int.natCast_nonneg _)
        _ ≤ D Q := Int.mul_ediv_self_le (by omega)
  set B : Finset (valuation_subring_data_reduced_basis_valuation k L) := D.support.image fun Q => Q.restrict_2 L with hB
  have hsupp : ∀ P, φ P ≠ 0 → P ∈ B := by
    intro P hP
    have hQ : D (quasi_parallelogram_law P) ≠ 0 := fun h => hP (by simp [hφ, h])
    exact Finset.mem_image.mpr ⟨quasi_parallelogram_law P, Finsupp.mem_support_iff.mpr hQ, (s_in_sublattice P (quasi_parallelogram_law P)).mpr (orthogonal_nilpotent P)⟩
  have total_coeff_degree : divisor_data.degree_2 (Finsupp.onFinset B φ hsupp : divisor_data k L) = ∑ P ∈ B, φ P := by
    unfold divisor_data.degree_2
    exact Finsupp.onFinset_sum _ fun _ => rfl
  refine ⟨Finsupp.onFinset B φ hsupp, ?_, ?_, ?_⟩
  · rw [total_coeff_degree]
    exact Finset.sum_nonneg fun P _ => h_phi_nonneg P
  · intro P
    refine ⟨quasi_parallelogram_law P, (s_in_sublattice P (quasi_parallelogram_law P)).mpr (orthogonal_nilpotent P), h_orthogonal_2 P, ?_⟩
    rw [Finsupp.onFinset_apply, mul_comm]
    exact Int.lt_ediv_add_one_mul_self _ (by exact_mod_cast h_orthogonal_2 P)
  · rw [total_coeff_degree, Finset.mul_sum]
    calc ∑ P ∈ B, (finrank L F : ℤ) * φ P
        = ∑ P ∈ B, ∑ Q ∈ S P, (Q.restricted_degree L : ℤ) * φ P := by
          refine Finset.sum_congr rfl fun P _ => ?_
          rw [← h_finite_support_7 P, Nat.cast_sum, Finset.sum_mul]
      _ ≤ ∑ P ∈ B, ∑ Q ∈ S P, D Q := by
          refine Finset.sum_le_sum fun P _ => Finset.sum_le_sum fun Q hQ => ?_
          have hb : Q.restrict_2 L = P := (s_in_sublattice P Q).mpr hQ
          exact hb ▸ valuation_bound_19 Q
      _ = ∑ P ∈ B, ∑ Q ∈ D.support with Q.restrict_2 L = P, D Q := by
          refine Finset.sum_congr rfl fun P _ => (Finset.sum_subset ?_ ?_).symm
          · intro Q hQ
            rw [Finset.mem_filter] at hQ
            exact (s_in_sublattice P Q).mp hQ.2
          · intro Q h_q_lt_two_pow h_intro_59
            by_contra h
            exact h_intro_59 (Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr h, (s_in_sublattice P Q).mpr h_q_lt_two_pow⟩)
      _ = ∑ Q ∈ D.support, D Q :=
          Finset.sum_fiberwise_of_maps_to (fun Q hQ => Finset.mem_image_of_mem _ hQ) _
      _ = D.degree_2 := rfl

theorem rank_bound_via_divisor_comparison (hL : conjecture_bundle_reduced_basis_valuation) (D : divisor_data k F) (E₀ : divisor_data k L)
    (hE : ∀ P : valuation_subring_data_reduced_basis_valuation k L, ∃ Q : valuation_subring_data_reduced_basis_valuation k F, Q.restrict_2 L = P ∧ 0 < Q.restricted_degree L ∧
      D Q < (Q.restricted_degree L : ℤ) * (E₀ P + 1))
    (V : Submodule k F) (h_approximation_3 : ∀ v ∈ V, v ∈ L) (h_third_2 : V ≤ bounded_element_submodule k D) :
    finrank k V ≤ finrank k (bounded_element_submodule k E₀) := by
  have hmem : ∀ v (frame_derivative_formula : v ∈ V), (⟨v, h_approximation_3 v frame_derivative_formula⟩ : L) ∈ bounded_element_submodule k E₀ := by
    intro v frame_derivative_formula
    rw [hL.valuation_ring_membership k L]
    intro P
    by_cases h0 : v = 0
    · subst h0
      exact Or.inl rfl
    obtain ⟨Q, hQP, q_pos_2, transc_rank_props⟩ := hE P
    have h_v_ne_zero_3 : (⟨v, h_approximation_3 v frame_derivative_formula⟩ : L) ≠ 0 := fun h => h0 (congrArg Subtype.val h)
    have add_order_eq_n := hL.valuation_compat_ext k L F Q _ h_v_ne_zero_3
    have h_denominator_one := (hL.valuation_ring_membership k F D v).mp (h_third_2 frame_derivative_formula) Q
    rw [valuation_subring_data_reduced_basis_valuation.iff_le_valuation _ h0] at h_denominator_one
    change Q.to_fin_conversion v = _ at add_order_eq_n
    rw [hQP] at add_order_eq_n
    refine Or.inr ?_
    have hlt : (Q.restricted_degree L : ℤ) * (-(E₀ P) - 1) < (Q.restricted_degree L : ℤ) * P.to_fin_conversion ⟨v, h_approximation_3 v frame_derivative_formula⟩ := by
      rw [← add_order_eq_n]; linarith
    have := lt_of_mul_lt_mul_left hlt (Int.natCast_nonneg _)
    omega
  have := hL.h_finite_dim_7 k L E₀
  let f : V →ₗ[k] bounded_element_submodule k E₀ :=
    { toFun := fun v => ⟨⟨v.1, h_approximation_3 v.1 v.2⟩, hmem v.1 v.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine LinearMap.finrank_le_finrank_of_injective (f := f) fun a b h => ?_
  exact Subtype.ext (congrArg (fun x : bounded_element_submodule k E₀ => ((x : L) : F)) h)

end bounded_height_framework.reduced_basis_valuation.Pair.divisor_rank_bound
