import Proofs.transcendence_witness
import Proofs.logarithmic_derivative_laws
import Proofs.valuation_and_adjoin
set_option autoImplicit false

namespace transcendence_main_conjectures.wronskian_derivation_frames
section
open IntermediateField GT reduction_valuation_roth transcendence_bounded_freeness.dual_basis_structure_galois_valuation_descent.J Set Filter derivation_approximation_framework

theorem frames {k K σ ι : Type} [Field k] [Field K] [Algebra k K] [Fintype σ] [DecidableEq σ] [Finite ι] (D : σ → Derivation k K K)
    {m : ℕ} (hm : 0 < m) (g : ι → K) (i₀ : ι) (h0 : g i₀ ≠ 0) (h : ∀ i O, Over k O → tale_point_data D O m (g i) 1) :
    ∃ U : Finset (σ → K), (∀ u ∈ U, wronskian_2x2 D u ≠ 0 ∧ ∀ j, u j ≠ 0) ∧ ∀ O : ValuationSubring K, Over k O →
      ∃ u ∈ U, (∀ j, u j ∈ O ∧ (u j)⁻¹ ∈ O) ∧ ∀ i, g i / wronskian_2x2 D u ^ m ∈ O := by
  classical
  obtain ⟨U, hU⟩ := transcendence_bounded_freeness.Val.compact_set_of_matrices (k := k) (fun (u : σ → K) (O : ValuationSubring K) => (wronskian_2x2 D u ≠ 0 ∧ ∀ j, u j ≠ 0) ∧
    (∀ j, u j ∈ O ∧ (u j)⁻¹ ∈ O) ∧ ∀ i, g i / wronskian_2x2 D u ^ m ∈ O) fun O hO => by
      have : Nonempty ι := ⟨i₀⟩
      obtain ⟨i₁, h1⟩ := Finite.exists_max fun i => O.valuation (g i)
      obtain ⟨u, hu, hg⟩ := h i₁ O hO
      rw [one_mul] at hg
      let u' : σ → K := fun j => if O.valuation (u j) = 1 then u j else 1 + u j
      have e : wronskian_2x2 D u' = wronskian_2x2 D u := congrArg Matrix.det (Matrix.ext fun a b => by
        simp only [Matrix.of_apply, u']
        split_ifs <;> simp)
      have v : ∀ j, O.valuation (u' j) = 1 := fun j => by
        simp only [u']
        split_ifs with hj
        · exact hj
        · exact O.valuation.map_one_add_of_lt (lt_of_le_of_ne ((O.valuation_le_one_iff _).2 (hu j)) hj)
      have ring_int_embedding : wronskian_2x2 D u ≠ 0 := fun z => h0 (by
        have := (h1 i₀).trans hg
        rwa [z, map_zero, zero_pow hm.ne', le_zero_iff, map_eq_zero] at this)
      refine ⟨u', range u' ∪ range (fun j => (u' j)⁻¹) ∪ range fun i => g i / wronskian_2x2 D u' ^ m,
        ((finite_range _).union (finite_range _)).union (finite_range _), ?_, fun O' hT => ⟨⟨e ▸ ring_int_embedding, fun j z => ?_⟩,
          fun j => ⟨hT (.inl (.inl ⟨j, rfl⟩)), hT (.inl (.inr ⟨j, rfl⟩))⟩, fun i => hT (.inr ⟨i, rfl⟩)⟩⟩
      · rintro _ ((⟨j, rfl⟩ | ⟨j, rfl⟩) | ⟨i, rfl⟩) <;> refine (O.valuation_le_one_iff _).1 ?_
        · exact (v j).le
        · rw [map_inv₀, v j, inv_one]
        · rw [map_div₀, map_pow, e]
          exact div_le_one_of_le₀ ((h1 i).trans hg) zero_le
      · have := v j
        rw [z, map_zero] at this
        exact zero_ne_one this
  refine ⟨U.filter fun u => wronskian_2x2 D u ≠ 0 ∧ ∀ j, u j ≠ 0, fun u hu => (Finset.mem_filter.1 hu).2, fun O hO => ?_⟩
  obtain ⟨u, hu, h1, h2⟩ := hU O hO
  exact ⟨u, Finset.mem_filter.2 ⟨hu, h1⟩, h2⟩

theorem wronskian_derivation_identity {k L : Type} [Field k] [Field L] [Algebra k L] {n : ℕ} (D : Fin n → Derivation k L L) (u : Fin n → L) :
    derivation_frame_existence.primcodable_structure.to_matrix u (fun a i => D a (u i)) = (∏ i, (u i)⁻¹) * wronskian_2x2 D u := by
  rw [wronskian_2x2, ← Matrix.det_mul_row]
  exact congrArg Matrix.det (Matrix.ext fun a b => div_eq_inv_mul _ _)

theorem gt_implies_trivial_gt {k L : Type} [Field k] [Field L] [Algebra k L] {n m : ℕ} {D : Fin n → Derivation k L L} {g : L} (h : analytic_extension_into_cone D m g) :
    full_data_transcendence_bounded_freeness D m (fun _ => 1) g := fun O d => by
  obtain ⟨a, u, rfl⟩ := h O d.1 d.2
  refine ⟨fun i => u i, fun i => (u i).2, ?_⟩
  rw [map_mul, map_pow]
  exact mul_le_mul' (O.valuation_le_one a) le_rfl
end

theorem up_composition_law (submatrix_top_left_sum_type : derivation_approximation_framework.derivation_trivial_action_derivation_approximation_framework) (sz : derivation_frame_existence.primcodable_structure.conditions) (cc : derivation_frame_existence.primcodable_structure.valuation_ring_approximation_computable_height_bounds_4) : transcendence_main_conjectures.lie_algebra_height_and_submodule := by
  rintro E W _ _ ⟨fg, p, z, D, m, g, tb, du, m0, g_at_base, poly_f, r1⟩ r_log_bound
  refine tb.isEmpty_iff_isAlgebraic.1 ⟨fun i₀ => ?_⟩
  have dual_deriv_bound : ∀ a b, D a (z b) = if a = b then 1 else 0 := fun a b => (Matrix.ext_iff.2 du a b).trans Matrix.one_apply
  have z0 : ∀ a, z a ≠ 0 := tb.1.ne_zero
  obtain ⟨U, hU, hO⟩ := frames D m0 (fun i : Option (Fin p) => g * i.elim 1 z) none (mul_ne_zero g_at_base one_ne_zero) fun i O o =>
    submatrix_top_left_sum_type ℚ W fg (Fin p) z D ⟨fg, tb, dual_deriv_bound⟩ m m0 _ (gt_implies_trivial_gt (by cases i; exacts [(mul_one g).symm ▸ poly_f, r1 _])) O o
  obtain ⟨c, u, -, uniform_exponent_for_power_equality_in_number_fields⟩ := U.finite_toSet.fin_param
  have mu := fun j => hU (u j) (uniform_exponent_for_power_equality_in_number_fields.le ⟨j, rfl⟩)
  have e1 := Filter.eventually_all.2 fun j => Filter.eventually_all.2 fun i =>
    ((sz (Fin p) W z (u j i)).2 (tb.isAlgebraic_field.isAlgebraic _)).2 D dual_deriv_bound
  have e2 := cc Unit _ W c (fun _ => 0) (fun j => derivation_frame_existence.primcodable_structure.sigma_tendsto_at_top (derivation_frame_existence.primcodable_structure.to_matrix (u j) (fun a i => D a (u j i)) ^ m / g) z (u j) 1) (fun _ _ => 0)
    fun O o _ => by
      obtain ⟨_, mv, a, b⟩ := hO O o
      obtain ⟨j, rfl⟩ := uniform_exponent_for_power_equality_in_number_fields.ge mv
      refine ⟨j, fun k _ => ?_⟩
      rw [wronskian_derivation_identity]
      exact valuation_adjoin_evaluation.stab_sup_pi (mu j).2 (mu j).1 g_at_base z0 a b k
  obtain ⟨b, ⟨h1, h2⟩, h3⟩ := ((e1.and e2).and (Filter.eventually_ge_atTop (p + c + m))).exists
  exact r_log_bound b m p c z u g ⟨i₀.pos, by omega, by omega, by omega, fun P _ => valuation_adjoin_evaluation.image_of_e_as_finset tb.1 P, g_at_base, z0, fun j a i => D a (u j i),
    fun j => ⟨(wronskian_derivation_identity D (u j)).trans_ne (mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => inv_ne_zero ((mu j).2 i)) (mu j).1), h1 j⟩, h2⟩

end transcendence_main_conjectures.wronskian_derivation_frames
