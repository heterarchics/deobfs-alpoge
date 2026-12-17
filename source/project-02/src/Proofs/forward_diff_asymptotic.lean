import Proofs.multiplicity_chart_invariance

noncomputable section

open Filter

namespace bounded_height_framework.height_bound_conjectures_2.valuation_dimension_and_covering_bounds

private lemma fwd_diff_commutes_with_add_hom {G G' : Type*} [AddCommGroup G] [AddCommGroup G'] (g : G →+ G')
    (n : ℕ) (f : ℕ → G) : (fwdDiff 1)^[n] (fun k => g (f k)) = fun k => g ((fwdDiff 1)^[n] f k) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ← ih]
    congr 1
    funext k
    simp [fwdDiff, map_sub]

private lemma fwd_diff_linearity_valuation_dimension_and_covering_bounds_2 (n : ℕ) (f g : ℕ → ℝ) (m : ℕ) :
    (fwdDiff 1)^[n] (fun k => f k - g k) m = (fwdDiff 1)^[n] f m - (fwdDiff 1)^[n] g m := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, ← ih]
    rw [show (fwdDiff 1 fun k => f k - g k) = fun k => fwdDiff 1 f k - fwdDiff 1 g k from
      funext fun k => by simp only [fwdDiff]; ring]

variable {n : ℕ} {X : Type} {U : structure_with_polynomial_data X (n + 1)}

private lemma limit_function_constant (hl : adelic_height_approximation) {φ : X → ℝ} {b : ℝ}
    (h : ∀ᶠ L in integer_real_part_set n, (U.line_chart L).frame_degree φ = b) : U.limit_valuation φ = b := by
  have := (hl n).1
  have hs : {b' | ∀ᶠ L in integer_real_part_set n, (U.line_chart L).frame_degree φ = b'} = {b} := by
    ext b'
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · intro h'
      obtain ⟨L, hL, hL'⟩ := (h.and h').exists
      exact hL'.symm.trans hL
    · rintro rfl
      exact h
  unfold structure_with_polynomial_data.limit_valuation
  rw [hs, csSup_singleton]

variable [TopologicalSpace X]

private lemma iterated_fwd_diff_dim_formula (hl : entropy_admissibility) (hc : full_structural_bundle_height_bound_conjectures_3) (hU : U.valid_branch_chart) {B : X → ℝ}
    (hB : U.admissible_data_condition_linear_recurrence_and_polynomial_bounds B) : ∀ᶠ L in integer_real_part_set n, ∀ m : ℕ, 1 ≤ m →
      (fwdDiff 1)^[n] (fun k : ℕ => (dim (U.submatrix_adjugate_row (B + (k : ℝ) • U.α)) : ℝ)) m =
        m * U.degree_2 + (U.line_chart L).frame_degree B + (U.line_chart L).genus_2 := by
  filter_upwards [(hl.line n).2.2.2.2.2 X U hU, hc.cond_implication_2 n X U B hU hB] with L hL hG m hm
  obtain ⟨homogeneous_submodule_as_span, total_coeff_degree, -, -, h_generic, -⟩ := hL
  have h := congrFun (fwd_diff_commutes_with_add_hom (Int.castAddHom ℝ) n
    (fun k : ℕ => (dim (U.submatrix_adjugate_row (B + (k : ℝ) • U.α)) : ℤ))) m
  simp only [Int.coe_castAddHom, Int.cast_natCast] at h
  rw [h, hG m hm, Int.cast_natCast, hc.linear_dim_growth X (U.line_chart L) B m homogeneous_submodule_as_span (h_generic B hB) hm, total_coeff_degree]

private lemma limit_function_zero_is_zero (hl : entropy_admissibility) (hU : U.valid_branch_chart) :
    ∀ᶠ L in integer_real_part_set n, (U.line_chart L).frame_degree 0 = 0 := by
  filter_upwards [(hl.line n).2.2.2.2.2 X U hU] with L hL
  have h := ((hl.degree X (U.line_chart L) hL.1).2.2.2.2 0 (Submodule.zero_mem _)).2.1 0
  simpa using h

private lemma limit_function_exists (hl : entropy_admissibility) (hc : full_structural_bundle_height_bound_conjectures_3) (hU : U.valid_branch_chart) {φ : X → ℝ}
    (hφ : U.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation φ) : ∃ b : ℝ, ∀ᶠ L in integer_real_part_set n, (U.line_chart L).frame_degree φ = b := by
  induction hφ using Submodule.span_induction with
  | mem B hB =>
    have h0 := iterated_fwd_diff_dim_formula hl hc hU ((hl.weakly_differentiable_of_norm_bounded (n + 1) X U hU).2.2.2.2.2.1)
    refine ⟨(fwdDiff 1)^[n] (fun k : ℕ => (dim (U.submatrix_adjugate_row (B + (k : ℝ) • U.α)) : ℝ)) 1 -
      (fwdDiff 1)^[n] (fun k : ℕ => (dim (U.submatrix_adjugate_row ((0 : X → ℝ) + (k : ℝ) • U.α)) : ℝ)) 1, ?_⟩
    filter_upwards [iterated_fwd_diff_dim_formula hl hc hU hB, h0, limit_function_zero_is_zero hl hU] with L h1 h2 h3
    rw [h1 1 le_rfl, h2 1 le_rfl, h3]
    ring
  | zero => exact ⟨0, limit_function_zero_is_zero hl hU⟩
  | add φ ψ hφ hψ h_exists_b b_prime_exists =>
    obtain ⟨b, hb⟩ := h_exists_b
    obtain ⟨b', hb'⟩ := b_prime_exists
    refine ⟨b + b', ?_⟩
    filter_upwards [hb, hb', (hl.line n).2.2.2.2.2 X U hU] with L h1 h2 hL
    obtain ⟨homogeneous_submodule_as_span, -, -, -, -, h_cong_lift, -⟩ := hL
    rw [(((hl.degree X (U.line_chart L) homogeneous_submodule_as_span).2.2.2.2 φ (h_cong_lift φ hφ)).2.2.1 ψ (h_cong_lift ψ hψ)).1, h1, h2]
  | smul a φ hφ ih =>
    obtain ⟨b, hb⟩ := ih
    refine ⟨a * b, ?_⟩
    filter_upwards [hb, (hl.line n).2.2.2.2.2 X U hU] with L h1 hL
    obtain ⟨homogeneous_submodule_as_span, -, -, -, -, h_cong_lift, -⟩ := hL
    rw [((hl.degree X (U.line_chart L) homogeneous_submodule_as_span).2.2.2.2 φ (h_cong_lift φ hφ)).2.1 a, h1]

theorem box_twist_len_weight_asymptotic : prop_c_weight_limit_implication := by
  intro hl hc hd n X _ U hU
  have := (hl.line n).1
  have key : ∀ φ, U.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation φ → ∀ᶠ L in integer_real_part_set n, (U.line_chart L).frame_degree φ = U.limit_valuation φ := fun φ hφ => by
    obtain ⟨b, hb⟩ := limit_function_exists hl hc hU hφ
    rwa [limit_function_constant hl.line hb]
  have kernel_witness := (hl.line n).2.2.2.2.2 X U hU
  refine ⟨fun φ hφ => ⟨key φ hφ, fun a => ?_, fun ψ hψ => ?_⟩, fun B hB => ⟨?_, ?_, ?_⟩⟩
  · apply limit_function_constant hl.line
    filter_upwards [key φ hφ, kernel_witness] with L h1 hL
    obtain ⟨homogeneous_submodule_as_span, -, -, -, -, h_cong_lift, -⟩ := hL
    rw [((hl.degree X (U.line_chart L) homogeneous_submodule_as_span).2.2.2.2 φ (h_cong_lift φ hφ)).2.1 a, h1]
  · apply limit_function_constant hl.line
    filter_upwards [key φ hφ, key ψ hψ, kernel_witness] with L h1 h2 hL
    obtain ⟨homogeneous_submodule_as_span, -, -, -, -, h_cong_lift, -⟩ := hL
    rw [(((hl.degree X (U.line_chart L) homogeneous_submodule_as_span).2.2.2.2 φ (h_cong_lift φ hφ)).2.2.1 ψ (h_cong_lift ψ hψ)).1, h1, h2]
  · obtain ⟨L, h1, hL⟩ := ((key B (Submodule.subset_span hB)).and kernel_witness).exists
    obtain ⟨homogeneous_submodule_as_span, -, -, -, h_generic, -⟩ := hL
    rw [← h1]
    exact (hl.degree X (U.line_chart L) homogeneous_submodule_as_span).2.2.2.1 B (h_generic B hB)
  · obtain ⟨L, h1⟩ := (iterated_fwd_diff_dim_formula hl hc hU hB).exists
    exact ((hd n _).1 U.degree_2 ((U.line_chart L).frame_degree B + (U.line_chart L).genus_2) fun m hm => by
      rw [h1 m hm, add_assoc]).1
  · have h0 := iterated_fwd_diff_dim_formula hl hc hU ((hl.weakly_differentiable_of_norm_bounded (n + 1) X U hU).2.2.2.2.2.1)
    obtain ⟨L, h1, h2, h3, h4⟩ := ((iterated_fwd_diff_dim_formula hl hc hU hB).and
      (h0.and ((limit_function_zero_is_zero hl hU).and (key B (Submodule.subset_span hB))))).exists
    simp only [zero_add] at h2
    have h := ((hd n (fun m : ℕ => (dim (U.submatrix_adjugate_row (B + (m : ℝ) • U.α)) : ℝ) - dim (U.submatrix_adjugate_row ((m : ℝ) • U.α)))).1 0
      (U.limit_valuation B) fun m hm => by
        rw [fwd_diff_linearity_valuation_dimension_and_covering_bounds_2, h1 m hm, h2 m hm, h3, h4]
        ring).2 rfl
    exact h

end bounded_height_framework.height_bound_conjectures_2.valuation_dimension_and_covering_bounds
