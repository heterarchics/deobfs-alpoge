import Proofs.gram_schmidt_orthogonality
import Proofs.minimal_norm_integer_span
import Proofs.lattice_basis_prescribed_element

namespace bounded_height_framework.algebraic_number_theory_minkowski
open scoped InnerProductSpace
open InnerProductSpace Submodule

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private noncomputable def orthogonal_projection_complement_algebraic_number_theory_minkowski_2 (v : E) : E →ₗ[ℝ] E where
  toFun x := x - (⟪v, x⟫_ℝ / ‖v‖ ^ 2) • v
  map_add' x y := by simp only [inner_add_right, add_div, add_smul]; abel
  map_smul' r x := by simp only [inner_smul_right, mul_div_assoc, mul_smul, smul_sub, RingHom.id_apply]

private theorem orthogonal_projection_complement_apply (v x : E) : orthogonal_projection_complement_algebraic_number_theory_minkowski_2 v x = x - (⟪v, x⟫_ℝ / ‖v‖ ^ 2) • v := rfl

private theorem orthogonal_projection_complement_orthogonal {v : E} (frame_derivative_formula : v ≠ 0) (x : E) : ⟪v, orthogonal_projection_complement_algebraic_number_theory_minkowski_2 v x⟫_ℝ = 0 := by
  have : ‖v‖ ^ 2 ≠ 0 := by positivity
  rw [orthogonal_projection_complement_apply, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, div_mul_cancel₀ _ this, sub_self]

private theorem orthogonal_projection_complement_vanishes_on_v {v : E} (frame_derivative_formula : v ≠ 0) : orthogonal_projection_complement_algebraic_number_theory_minkowski_2 v v = 0 := by
  have : ‖v‖ ^ 2 ≠ 0 := by positivity
  rw [orthogonal_projection_complement_apply, real_inner_self_eq_norm_sq, div_self this, one_smul, sub_self]

private theorem orthogonal_projection_complement_residual_in_span (v x : E) : x - orthogonal_projection_complement_algebraic_number_theory_minkowski_2 v x ∈ ℝ ∙ v := by
  rw [orthogonal_projection_complement_apply, sub_sub_cancel]
  exact mem_span_singleton.2 ⟨_, rfl⟩

private theorem orthogonal_projection_complement_norm_le {v : E} (frame_derivative_formula : v ≠ 0) (x : E) : ‖orthogonal_projection_complement_algebraic_number_theory_minkowski_2 v x‖ ≤ ‖x‖ := by
  have h0 : ⟪orthogonal_projection_complement_algebraic_number_theory_minkowski_2 v x, (⟪v, x⟫_ℝ / ‖v‖ ^ 2) • v⟫_ℝ = 0 := by
    rw [inner_smul_right, real_inner_comm v (orthogonal_projection_complement_algebraic_number_theory_minkowski_2 v x), orthogonal_projection_complement_orthogonal frame_derivative_formula, mul_zero]
  have h2 := norm_add_sq_eq_norm_sq_add_norm_sq_real h0
  rw [orthogonal_projection_complement_apply, sub_add_cancel, ← orthogonal_projection_complement_apply] at h2
  rw [← pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero, pow_two, pow_two]
  nlinarith [mul_self_nonneg ‖(⟪v, x⟫_ℝ / ‖v‖ ^ 2) • v‖]

theorem main_instance_or_result : reduced_basis_exists := by
  intro E _ _ d
  induction d with
  | zero => intro b hb; exact ⟨b, hb, rfl, fun i => i.elim0⟩
  | succ d ih =>
    intro b hb
    obtain ⟨v, h_minimal_norm, cons_le_sum_pairs, min_image_witness_3⟩ := exists_minimal_norm_in_integer_span b hb d.succ_pos
    have hprim : ∀ t : ℝ, t • v ∈ span ℤ (Set.range b) → ∃ m : ℤ, t = m := by
      intro t ht
      refine ⟨round t, ?_⟩
      have hw : (t - round t) • v ∈ span ℤ (Set.range b) := by
        rw [sub_smul, Int.cast_smul_eq_zsmul]
        exact sub_mem ht (smul_mem _ _ h_minimal_norm)
      by_contra kernel_nonzero
      have h1 := min_image_witness_3 _ hw (smul_ne_zero (sub_ne_zero.2 kernel_nonzero) cons_le_sum_pairs)
      rw [norm_smul, Real.norm_eq_abs] at h1
      have h2 := abs_sub_round t
      have h3 : 0 < ‖v‖ := norm_pos_iff.2 cons_le_sum_pairs
      nlinarith
    obtain ⟨b', hb', h_deformation, h_basis_prop⟩ := lattice_basis_with_prescribed_element b hb v h_minimal_norm hprim
    rw [← h_deformation] at h_minimal_norm min_image_witness_3 hprim
    have h_lin_indep_12 : LinearIndependent ℝ fun j : Fin d => orthogonal_projection_complement_algebraic_number_theory_minkowski_2 v (b' j.succ) := by
      rw [Fintype.linearIndependent_iff] at hb' ⊢
      intro g hg
      have key := hb' (Fin.cons (-∑ j, g j * (⟪v, b' j.succ⟫_ℝ / ‖v‖ ^ 2)) g : Fin (d + 1) → ℝ) ?_
      · intro j; simpa using key j.succ
      rw [Fin.sum_univ_succ, ← hg]
      simp only [Fin.cons_zero, Fin.cons_succ, h_basis_prop, orthogonal_projection_complement_apply, smul_sub, Finset.sum_sub_distrib,
        Finset.sum_smul, mul_smul, neg_smul]
      abel
    obtain ⟨c', h_c_prime_5, h_c_exists_4, h_c_prime_4⟩ := ih _ h_lin_indep_12
    have proj_complement_in_span : ∀ x ∈ span ℤ (Set.range b'), orthogonal_projection_complement_algebraic_number_theory_minkowski_2 v x ∈ span ℤ (Set.range c') := by
      intro x hx
      rw [h_c_exists_4]
      induction hx using span_induction with
      | mem y hy =>
        obtain ⟨k, rfl⟩ := hy
        cases k using Fin.cases with
        | zero => rw [h_basis_prop, orthogonal_projection_complement_vanishes_on_v cons_le_sum_pairs]; exact zero_mem _
        | succ j => exact subset_span ⟨j, rfl⟩
      | zero => rw [map_zero]; exact zero_mem _
      | add y z _ _ hy hz => rw [map_add]; exact add_mem hy hz
      | smul n y _ hy => rw [map_zsmul]; exact smul_mem _ n hy
    have hlift : ∀ y ∈ span ℤ (Set.range fun j : Fin d => orthogonal_projection_complement_algebraic_number_theory_minkowski_2 v (b' j.succ)),
        ∃ l ∈ span ℤ (Set.range b'), orthogonal_projection_complement_algebraic_number_theory_minkowski_2 v l = y := by
      intro y hy
      induction hy using span_induction with
      | mem y hy => obtain ⟨k, rfl⟩ := hy; exact ⟨b' k.succ, subset_span ⟨k.succ, rfl⟩, rfl⟩
      | zero => exact ⟨0, zero_mem _, map_zero _⟩
      | add y z _ _ hy hz =>
        obtain ⟨l, hl, rfl⟩ := hy
        obtain ⟨m, hm, rfl⟩ := hz
        exact ⟨l + m, add_mem hl hm, map_add _ _ _⟩
      | smul n y _ hy =>
        obtain ⟨l, hl, rfl⟩ := hy
        exact ⟨n • l, smul_mem _ n hl, map_zsmul _ _ _⟩
    choose l h_lift_mem_span h_lift_13 using fun j => hlift (c' j) (h_c_exists_4 ▸ subset_span ⟨j, rfl⟩)
    obtain ⟨B, hB0, hBs⟩ : ∃ B : Fin (d + 1) → E, B 0 = v ∧ ∀ j, B j.succ = l j :=
      ⟨Fin.cons v l, rfl, fun j => rfl⟩
    have h_span_eq_2 : span ℤ (Set.range B) = span ℤ (Set.range b') := by
      apply le_antisymm
      · rw [span_le]
        rintro _ ⟨k, rfl⟩
        cases k using Fin.cases with
        | zero => rw [hB0]; exact h_minimal_norm
        | succ j => rw [hBs]; exact h_lift_mem_span j
      · intro x hx
        obtain ⟨n, hn⟩ := (mem_span_range_iff_exists_fun ℤ).1 (proj_complement_in_span x hx)
        have hy : x - ∑ j, n j • l j ∈ span ℤ (Set.range b') :=
          sub_mem hx (sum_mem fun j _ => smul_mem _ _ (h_lift_mem_span j))
        have hy0 : orthogonal_projection_complement_algebraic_number_theory_minkowski_2 v (x - ∑ j, n j • l j) = 0 := by
          simp only [map_sub, map_sum, map_zsmul, h_lift_13, hn, sub_self]
        have hyv : x - ∑ j, n j • l j = (⟪v, x - ∑ j, n j • l j⟫_ℝ / ‖v‖ ^ 2) • v :=
          sub_eq_zero.1 (by rw [← orthogonal_projection_complement_apply]; exact hy0)
        obtain ⟨m, hm⟩ := hprim _ (hyv ▸ hy)
        have hx' : x = (m : ℝ) • B 0 + ∑ j, n j • B j.succ := by
          simp only [hBs]
          rw [hB0, ← hm, ← hyv, sub_add_cancel]
        rw [hx', Int.cast_smul_eq_zsmul]
        exact add_mem (smul_mem _ _ (subset_span ⟨0, rfl⟩))
          (sum_mem fun j _ => smul_mem _ _ (subset_span ⟨j.succ, rfl⟩))
    have lin_indep_b : LinearIndependent ℝ B := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have h_vf_bound := congrArg (orthogonal_projection_complement_algebraic_number_theory_minkowski_2 v) hg
      rw [map_sum, Fin.sum_univ_succ, map_zero] at h_vf_bound
      simp only [map_smul, hB0, hBs, orthogonal_projection_complement_vanishes_on_v cons_le_sum_pairs, h_lift_13, smul_zero, zero_add] at h_vf_bound
      have hs := Fintype.linearIndependent_iff.1 h_c_prime_5 _ h_vf_bound
      rw [Fin.sum_univ_succ] at hg
      simp only [hB0, hs, zero_smul, Finset.sum_const_zero, add_zero] at hg
      intro k
      cases k using Fin.cases with
      | zero => exact (smul_eq_zero.1 hg).resolve_right cons_le_sum_pairs
      | succ j => exact hs j
    have h_gram_schmidt_bot : gramSchmidt ℝ B 0 = v := by rw [← hB0]; exact gramSchmidt_bot ℝ B
    have gram_schmidt_succ_eq : ∀ j, gramSchmidt ℝ B j.succ = gramSchmidt ℝ c' j := by
      intro j
      rw [gram_schmidt_shift_by_first]
      congr 1
      funext k
      rw [hB0, hBs, ← orthogonal_projection_complement_apply, h_lift_13]
    refine ⟨B, lin_indep_b, h_span_eq_2.trans h_deformation, fun i x hx hxS y hy => ?_⟩
    rw [h_span_eq_2] at hx
    cases i using Fin.cases with
    | zero =>
      have hS : B '' Set.Iio 0 = ∅ := by
        ext z
        simp only [Set.mem_image, Set.mem_Iio, Set.mem_empty_iff_false, iff_false]
        rintro ⟨k, hk, _⟩
        exact absurd hk (by simp)
      rw [hS, span_empty, mem_bot] at hxS hy
      rw [h_gram_schmidt_bot, hy, sub_zero]
      exact min_image_witness_3 x hx hxS
    | succ j =>
      rw [gram_schmidt_succ_eq]
      have h_mem_set_6 : ℝ ∙ v ≤ span ℝ (B '' Set.Iio j.succ) :=
        (span_singleton_le_iff_mem _ _).2 (subset_span ⟨0, Fin.succ_pos j, hB0⟩)
      have h_proj_in_span : ∀ z ∈ span ℝ (B '' Set.Iio j.succ), orthogonal_projection_complement_algebraic_number_theory_minkowski_2 v z ∈ span ℝ (c' '' Set.Iio j) := by
        intro z hz
        have hz' := mem_map_of_mem (f := orthogonal_projection_complement_algebraic_number_theory_minkowski_2 v) hz
        rw [map_span] at hz'
        refine (span_le.2 ?_) hz'
        rintro _ ⟨_, ⟨k, hk, rfl⟩, rfl⟩
        cases k using Fin.cases with
        | zero => rw [hB0, orthogonal_projection_complement_vanishes_on_v cons_le_sum_pairs]; exact zero_mem _
        | succ k => rw [hBs, h_lift_13]; exact subset_span ⟨k, Fin.succ_lt_succ_iff.1 hk, rfl⟩
      have hpre : ∀ z, orthogonal_projection_complement_algebraic_number_theory_minkowski_2 v z ∈ span ℝ (c' '' Set.Iio j) → z ∈ span ℝ (B '' Set.Iio j.succ) := by
        intro z hz
        have hT : span ℝ (c' '' Set.Iio j) ≤ (span ℝ (B '' Set.Iio j.succ)).map (orthogonal_projection_complement_algebraic_number_theory_minkowski_2 v) := by
          rw [span_le]
          rintro _ ⟨k, hk, rfl⟩
          exact ⟨B k.succ, subset_span ⟨k.succ, Fin.succ_lt_succ_iff.2 hk, rfl⟩, by rw [hBs, h_lift_13]⟩
        obtain ⟨s, hs, log_height_upper_bound_height_bounds_and_monotonicity⟩ := hT hz
        have hz' : z = s - (s - orthogonal_projection_complement_algebraic_number_theory_minkowski_2 v s) + (z - orthogonal_projection_complement_algebraic_number_theory_minkowski_2 v z) := by rw [log_height_upper_bound_height_bounds_and_monotonicity]; abel
        rw [hz']
        exact add_mem (sub_mem hs (h_mem_set_6 (orthogonal_projection_complement_residual_in_span v s))) (h_mem_set_6 (orthogonal_projection_complement_residual_in_span v z))
      calc ‖gramSchmidt ℝ c' j‖ ≤ ‖orthogonal_projection_complement_algebraic_number_theory_minkowski_2 v x - orthogonal_projection_complement_algebraic_number_theory_minkowski_2 v y‖ :=
            h_c_prime_4 j _ (proj_complement_in_span x hx) (fun h => hxS (hpre x h)) _ (h_proj_in_span y hy)
        _ = ‖orthogonal_projection_complement_algebraic_number_theory_minkowski_2 v (x - y)‖ := by rw [map_sub]
        _ ≤ ‖x - y‖ := orthogonal_projection_complement_norm_le cons_le_sum_pairs _

end bounded_height_framework.algebraic_number_theory_minkowski
