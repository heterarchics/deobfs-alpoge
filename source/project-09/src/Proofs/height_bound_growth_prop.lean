import Proofs.height_bound_growth
import Proofs.maps_to_ring_hom

noncomputable section
namespace bounded_height_framework.decomposition_data_divisor_weight_renamings
open elimination_height_bounds diophantine_approximation_height_bounds NumberField Height MvPolynomial Module V V.height_bound_system V.height_bound_system.pair_nonvanishing_indexed_family

theorem opaque_proposition_holds_height_bound_growth_functions : implies_height_bound_growth_functions := by
  intro 𝒟 err h_height_bound_12 S lead M ε hε
  classical
  obtain ⟨G₀, hG₀⟩ := h_height_bound_12 M.P
    {k : S.Frame // (∀ i, nonvanishing_extension M k i ≠ 0) ∧ M.P.determinant_ratio (nonvanishing_extension M k) ≠ 0} (fun k => nonvanishing_extension M k.1)
    (fun k => k.2.1) (fun k => k.2.2) ε hε
  refine ⟨G₀ ∪ Finset.univ.image (fun l => (M.X l)⁻¹) ∪
    Finset.univ.image (fun p : Fin M.P.n × (S.σ ⊕ S.ν) => M.P.shift_deriv p.1 (M.X p.2)) ∪
    Finset.univ.image (fun p : S.Frame × Fin M.P.n => (nonvanishing_extension M p.1 p.2)⁻¹), fun d hd => ?_⟩
  obtain ⟨C, hC⟩ := hG₀ d hd
  refine ⟨C, ?_⟩
  intro F _ _ h_g_bound_2 x v z hx _ hG hq hX a b ha hb
  have maps_to_approx : ∀ l, maps_to_approximation_maps z (M.X l) (x l) := hX
  have hinv : ∀ l, (M.X l)⁻¹ ∈ z.A := fun l => hG _ (Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ l)))))
  have shift_deriv_mem : ∀ j l, M.P.shift_deriv j (M.X l) ∈ z.A := fun j l => hG _ (Finset.mem_union_left _
    (Finset.mem_union_right _ (Finset.mem_image_of_mem
      (fun p : Fin M.P.n × (S.σ ⊕ S.ν) => M.P.shift_deriv p.1 (M.X p.2)) (Finset.mem_univ (j, l)))))
  have hUinv : ∀ k i, (nonvanishing_extension M k i)⁻¹ ∈ z.A := fun k i => hG _ (Finset.mem_union_right _
    (Finset.mem_image_of_mem (fun p : S.Frame × Fin M.P.n => (nonvanishing_extension M p.1 p.2)⁻¹) (Finset.mem_univ (k, i))))
  have homogeneous_poly_deriv_at_zero : ∀ j l, maps_to_approximation_maps z (M.P.shift_deriv j (M.X l)) (v (M.free j).1 l) := by
    intro j
    have hw : (fun l => z.φ ⟨_, shift_deriv_mem j l⟩) = v (M.free j).1 := by
      refine jacobian_uniqueness S hx _ _ (fun t => ?_) (fun i => ?_)
      · have e := M.dual j t
        by_cases h : (M.free j).1 = t
        · rw [if_pos h] at e
          have e' : (⟨_, shift_deriv_mem j (.inl t)⟩ : z.A) = 1 := Subtype.ext e
          simp only [e', map_one, if_pos h]
        · rw [if_neg h] at e
          have e' : (⟨_, shift_deriv_mem j (.inl t)⟩ : z.A) = 0 := Subtype.ext e
          simp only [e', map_zero, if_neg h]
      · have boolean_component_weight := maps_to_approximation_maps.finsum_x Finset.univ fun l =>
          (maps_to_approximation_maps.aeval maps_to_approx (pderiv l (S.ρ i))).mul (maps_to_approximation_maps.maps_to_self (z := z) ⟨_, shift_deriv_mem j l⟩)
        rw [← derivation_of_aeval_pderiv, M.zero i, map_zero] at boolean_component_weight
        rw [← boolean_component_weight.maps_to_zero]
        exact Finset.sum_congr rfl fun l _ => mul_comm _ _
    exact fun l => ⟨shift_deriv_mem j l, congrFun hw l⟩
  have hU : ∀ k i, maps_to_approximation_maps z (nonvanishing_extension M k i) (S.frame_ratio lead x k (M.free i)) := by
    intro k i
    simp only [nonvanishing_extension, System.frame_ratio, div_eq_mul_inv]
    exact ((maps_to_approx _).mul ((maps_to_approx _).mem_inv_x (hinv _))).add (maps_to_approximation_maps.natCast _)
  have left_kernel_of_one_minus_eps : ∀ k, maps_to_approximation_maps z (M.P.determinant_ratio (nonvanishing_extension M k)) (S.frame_determinant_system_frame lead x v k) := by
    intro k
    have h := maps_to_approximation_maps.det (z := z) (M := Matrix.of fun i j => M.P.shift_deriv j (nonvanishing_extension M k i) / nonvanishing_extension M k i)
      fun i j => approx_log_derivative_quotient (M.P.shift_deriv j) (k.2.2 (M.free i) : ℕ) (maps_to_approx _) (maps_to_approx _) (hinv _) (homogeneous_poly_deriv_at_zero j _)
        (homogeneous_poly_deriv_at_zero j _) (hUinv k i)
    refine h.maps_to_congr ?_
    rw [System.frame_determinant_system_frame, ← Matrix.det_submatrix_equiv_self M.free, ← Matrix.det_transpose]
    rfl
  have h_frame_cond : ∀ k, (S.frame_determinant_system_frame lead x v k ≠ 0 ∧ ∀ t, S.frame_ratio lead x k t ≠ 0) →
      (∀ i, nonvanishing_extension M k i ≠ 0) ∧ M.P.determinant_ratio (nonvanishing_extension M k) ≠ 0 := by
    rintro k ⟨hj, hu⟩
    refine ⟨fun i h0 => hu (M.free i) ?_, fun h0 => hj ?_⟩
    · have h := hU k i
      rw [h0] at h
      exact h.maps_to_zero
    · have h := left_kernel_of_one_minus_eps k
      rw [h0] at h
      exact h.maps_to_zero
  have key := hC F h_g_bound_2 z (fun g hg => hG g (Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_union_left _ hg)))) hq (fun w => ⟨a w, h_frame_cond _ (ha w)⟩) (fun w => ⟨b w, h_frame_cond _ (hb w)⟩)
  refine le_trans (le_of_eq ?_) key
  unfold height_sum_diophantine_approximation_framework_2_2
  refine congrArg₂ HAdd.hAdd ?_ ?_
  · exact Finset.sum_congr rfl fun w _ => by dsimp only; rw [(left_kernel_of_one_minus_eps (a w)).maps_to_val_eq]
  · refine finsum_congr fun w => ?_
    dsimp only
    have hiff : (∃ t, w (S.frame_ratio lead x (b w) t) ≠ 1) ↔ ∃ i, w (z.val (nonvanishing_extension M (b w) i)) ≠ 1 := by
      have boolean_component_weight : ∀ i, z.val (nonvanishing_extension M (b w) i) = S.frame_ratio lead x (b w) (M.free i) := fun i => (hU (b w) i).maps_to_val_eq
      simp only [boolean_component_weight]
      exact ⟨fun ⟨t, h⟩ => ⟨M.free.symm t, by simpa using h⟩, fun ⟨i, h⟩ => ⟨_, h⟩⟩
    rw [(left_kernel_of_one_minus_eps (b w)).maps_to_val_eq]
    by_cases h : ∃ t, w (S.frame_ratio lead x (b w) t) ≠ 1
    · rw [if_pos h, if_pos (hiff.1 h)]
    · rw [if_neg h, if_neg (mt hiff.2 h)]

end bounded_height_framework.decomposition_data_divisor_weight_renamings
