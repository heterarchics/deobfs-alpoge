import Proofs.scaled_span_lattice
import Proofs.norm_bound_span
import Proofs.extended_scheme_cofinal_bounds_2

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.extended_scheme_cofinal_bounds.field_setup

open Module reduced_basis_valuation IntermediateField main_theorems_and_valuation_conditions
open scoped NNReal Classical Matrix

namespace sum_bound_case

variable {Ω V : Type} [Field Ω] [AddCommGroup V] [Module Ω V] {b : Valuation Ω ℝ≥0}

theorem valuation_of_scaled_vector {ρ : ℕ} {ν : V → ℝ≥0} {e : Fin ρ → V} (he : orthogonal_basis b ν e) (i : Fin ρ) (z : Ω) :
    ν (z • e i) = b z := by
  have h := he (Pi.single i z)
  have hs : ∑ j, (Pi.single i z : Fin ρ → Ω) j • e j = z • e i := by
    rw [Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
    simp
  rw [hs] at h
  rw [h]
  refine le_antisymm (Finset.sup_le fun j _ => ?_) (Finset.le_sup_of_le (Finset.mem_univ i) (by simp))
  by_cases hj : j = i
  · subst hj; simp
  · simp [hj]

end sum_bound_case

theorem degree_injection_implies_prop_e : prop_d_degree_injection_implies_sum_bound := by
  intro o L Ω F _ _ _ _ _ _ t hB hg ρ r E η ξ hE b S M P w io hP hA f lam n N G k ω la c d d' hF hG hc hN hk hs
    hd y hy
  classical
  have hpre := hP.model.pre
  have hR := o.valuation_extension_property_via_adjoin.rings L Ω F t hB E.X b S M hpre
  have h_proportionality := o.k.def_X
  have := hB.char
  have h2 : b.1 (2 : Ω) = 1 := by
    have h := b.2.1 (2 : L) two_ne_zero
    rwa [map_ofNat] at h
  have valuation_char : ∀ β (z : Ω), b.1 z ≤ 1 → algebraMap Ω F z ∈ M.computable_with_exp_bound β := fun β z hz =>
    ((hR.2 β).2.2.1 _).2 fun V hV _ => hV z hz
  have closure_under_mul : ∀ β, ∀ a ∈ M.computable_with_exp_bound β, ∀ a' ∈ M.computable_with_exp_bound β, a * a' ∈ M.computable_with_exp_bound β := fun β a ha a' ha' =>
    ((hR.2 β).2.2.1 _).2 fun V _ hV => mul_mem (hV a ha) (hV a' ha')
  have h_dim_result : ∀ β, ∀ a ∈ M.computable_with_exp_bound β, ∀ a' ∈ M.computable_with_exp_bound β, a - a' ∈ M.computable_with_exp_bound β := fun β a ha a' ha' =>
    ((hR.2 β).2.2.1 _).2 fun V _ hV => sub_mem (hV a ha) (hV a' ha')
  have sum_in_set : ∀ β (g : Fin ρ → F), (∀ j, g j ∈ M.computable_with_exp_bound β) → ∑ j, g j ∈ M.computable_with_exp_bound β := fun β g hg =>
    ((hR.2 β).2.2.1 _).2 fun V _ hV => sum_mem fun j _ => hV _ (hg j)
  have h_eta_in_span : ∀ j, η j ∈ E.X.R 2 0 := fun j => hE.span ▸ Submodule.subset_span ⟨j, rfl⟩
  have hw0 : ∀ i, w i ≠ 0 := by
    intro i h0
    have h1 : frame_sup_norm_reduced_basis_valuation E.X 2 b.1 ((w i)⁻¹ • η i) = 1 := by simpa using sum_bound_case.valuation_of_scaled_vector hA.on i 1
    have h_val_bound_17 : frame_sup_norm_reduced_basis_valuation E.X 2 b.1 0 = 0 := by simpa using sum_bound_case.valuation_of_scaled_vector hA.on i 0
    rw [h0, inv_zero, zero_smul, h_val_bound_17] at h1
    exact zero_ne_one h1
  have derivation_valuation_transfer_from_hypotheses : ∀ i (z : Ω), frame_sup_norm_reduced_basis_valuation E.X 2 b.1 (z • η i) = b.1 (z * w i) := by
    intro i z
    have h := sum_bound_case.valuation_of_scaled_vector hA.on i (z * w i)
    rwa [smul_smul, mul_assoc, mul_inv_cancel₀ (hw0 i), mul_one] at h
  have h_la_ne_zero : ∀ j, la j ≠ 0 := fun j h0 => by
    have := hs.size j
    rw [h0, map_zero] at this
    exact absurd this (by simp)
  have analyticity_hyp : ∀ β ∈ P, la (io β) * w (io β) = ω := by
    intro β hβ
    have h := hs.node β hβ
    rw [hA.width β hβ, Algebra.smul_def, ← map_mul] at h
    exact (algebraMap Ω F).injective h
  have p_j_eq_two_false : ∀ j, (∃ β ∈ P, io β = j) ∨ (la j = 1 ∧ w j = 1) := by
    intro j
    by_cases h : ∃ β ∈ P, io β = j
    · exact Or.inl h
    · push_neg at h
      exact Or.inr ⟨hs.one j h, hA.one j h⟩
  have h_weight_bound_10 : ∀ β ∈ P, b.1 ω ≤ 1 := by
    intro β hβ
    have h := (hk.pow β hβ).2
    have h1 : M.v (S.H_dominates_image β).1 (M.par β) ≤ 1 := (hpre.par β).1.2.2
    have h3 : b.1 ω ^ N ≤ 1 := h ▸ pow_le_one' h1 _
    exact (pow_le_one_iff_of_nonneg zero_le hN.ne').1 h3
  have h_scaled_bounded : ∀ j, b.1 (la j * w j) ≤ 1 := by
    intro j
    rcases p_j_eq_two_false j with ⟨β, hβ, rfl⟩ | ⟨h1, h_coeff_eq_15⟩
    · rw [analyticity_hyp β hβ]; exact h_weight_bound_10 β hβ
    · simp [h1, h_coeff_eq_15]
  set η₂ : Fin ρ → F := fun j => la j • η j with hη₂
  have hind : LinearIndependent Ω η₂ := by
    have := hE.ind.units_smul (fun j => Units.mk0 (la j) (h_la_ne_zero j))
    convert this using 1
    ext j
    simp [hη₂]
  have opaque_X_property_from_group_data : ∀ j, η₂ j ∈ eta_set_definition E.X b.1 M P ω := by
    intro j
    refine ⟨Submodule.smul_mem _ _ (h_eta_in_span j), (derivation_valuation_transfer_from_hypotheses j (la j)).le.trans (h_scaled_bounded j), fun β hβ => ?_⟩
    obtain ⟨a, ha, a', ha', frame_derivative_formula⟩ := hA.value β hβ j
    have hw' : algebraMap Ω F (w j) ≠ 0 := (map_ne_zero _).2 (hw0 j)
    refine ⟨if j = io β then la j * w j else 0, ?_, algebraMap Ω F (la j * w j) * a,
      closure_under_mul _ _ (valuation_char _ _ (h_scaled_bounded j)) _ ha, algebraMap Ω F (la j * w j) * a', closure_under_mul _ _ (valuation_char _ _ (h_scaled_bounded j)) _ ha', ?_⟩
    · split_ifs with hj
      · subst hj; rw [analyticity_hyp β hβ]
      · simp
    · have e1 : η₂ j * M.gen E.X β ^ 2 - algebraMap Ω F (if j = io β then la j * w j else 0) =
          algebraMap Ω F (la j * w j) * ((w j)⁻¹ • η j * M.gen E.X β ^ 2 - if j = io β then 1 else 0) := by
        simp only [hη₂, Algebra.smul_def, map_mul, map_inv₀]
        split_ifs <;> simp only [map_mul, map_zero, sub_zero] <;> field_simp <;> ring
      rw [e1, frame_derivative_formula]
      ring
  have hcov : ∀ q ∈ eta_set_definition E.X b.1 M P ω, ∃ one_then_delta : Fin ρ → Ω, (∀ i, b.1 (one_then_delta i) ≤ 1) ∧ q = ∑ i, one_then_delta i • η₂ i := by
    rintro q ⟨hq, hn, h_q_bound_3⟩
    obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).1 (show q ∈ Submodule.span Ω (Set.range η)
      by rw [hE.span]; exact hq)
    have hsum : ∑ i, a i • η i = ∑ i, (a i * w i) • ((w i)⁻¹ • η i) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_smul, mul_assoc, mul_inv_cancel₀ (hw0 i), mul_one]
    have hb1 : ∀ i, b.1 (a i * w i) ≤ 1 := fun i => by
      have h := hA.on (fun i => a i * w i)
      rw [← hsum] at h
      exact (Finset.le_sup (f := fun i => b.1 (a i * w i)) (Finset.mem_univ i)).trans (h ▸ hn)
    have hai : ∀ i, b.1 (a i) ≤ b.1 (la i) := by
      intro i
      rcases p_j_eq_two_false i with ⟨β, hβ, rfl⟩ | ⟨h1, h_coeff_eq_15⟩
      ·
        obtain ⟨e, he, a1, imaginary_part_inequality, a2, main_implication_one_holds_number_theoretic_transfer, h_approx_4⟩ := h_q_bound_3 β hβ
        choose A1 hA1 A2 hA2 frame_derivative_formula using fun j => hA.value β hβ j
        set α : Fin ρ → Ω := fun j => a j * w j with hα
        have automorphic_transfer_3 : ∀ j, algebraMap Ω F (α j) ∈ M.computable_with_exp_bound β := fun j => valuation_char β _ (hb1 j)
        have exp_nilpotent_intertiner : (∑ i, a i • η i) * M.gen E.X β ^ 2 - algebraMap Ω F (α (io β)) =
            M.par β * ∑ j, algebraMap Ω F (α j) * A1 j + M.par (S.H_dominates_image β) * ∑ j, algebraMap Ω F (α j) * A2 j := by
          have e1 : (∑ i, a i • η i) * M.gen E.X β ^ 2 =
              ∑ j, algebraMap Ω F (α j) * ((w j)⁻¹ • η j * M.gen E.X β ^ 2) := by
            rw [hsum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ => ?_
            simp only [hα, Algebra.smul_def, map_mul]
            ring
          have e2 : algebraMap Ω F (α (io β)) = ∑ j, algebraMap Ω F (α j) * (if j = io β then 1 else 0) := by
            simp [mul_ite]
          rw [e1, e2, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← mul_sub, frame_derivative_formula j]
          ring
        have hd : algebraMap Ω F (α (io β) - e) = M.par β * (a1 - ∑ j, algebraMap Ω F (α j) * A1 j) +
            M.par (S.H_dominates_image β) * (a2 - ∑ j, algebraMap Ω F (α j) * A2 j) := by
          rw [map_sub]
          linear_combination h_approx_4 - exp_nilpotent_intertiner
        have hbe : b.1 (α (io β) - e) ≤ 1 :=
          (Valuation.map_sub _ _ _).trans (max_le (hb1 _) (he.trans (h_weight_bound_10 β hβ)))
        obtain ⟨parameter_y_at_least_one, y2, -, -, -, -, hiff, -⟩ :=
          o.mean L Ω F t hB E.X b S M hpre β (hP.sub hβ) (w (io β)) (hA.width β hβ)
        have hm := (hiff _ (valuation_char β _ hbe)).1 ⟨_, h_dim_result β _ imaginary_part_inequality _ (sum_in_set β _ fun j => closure_under_mul β _ (automorphic_transfer_3 j) _ (hA1 j)),
          _, h_dim_result β _ main_implication_one_holds_number_theoretic_transfer _ (sum_in_set β _ fun j => closure_under_mul β _ (automorphic_transfer_3 j) _ (hA2 j)), hd⟩
        rw [parameter_y_at_least_one.val_algebraMap_eq_id h_proportionality.valuation_log_index_multiplicative_height_valuation_decompositio h_proportionality.multiplicative_to_additive_valuation h_proportionality.trivial_on_base h_proportionality.val_residue_approx,
          y2.val_algebraMap_eq_id h_proportionality.valuation_log_index_multiplicative_height_valuation_decompositio h_proportionality.multiplicative_to_additive_valuation h_proportionality.trivial_on_base h_proportionality.val_residue_approx, ← two_mul, map_mul, h2, one_mul] at hm
        have h_bound_at_io : b.1 (w (io β)) ≤ b.1 ω := by
          rw [← analyticity_hyp β hβ, map_mul]
          exact le_mul_of_one_le_left zero_le (hs.size _)
        have h_bounded_by_omega : b.1 (α (io β)) ≤ b.1 ω := by
          have : α (io β) = (α (io β) - e) + e := by ring
          rw [this]
          exact (Valuation.map_add _ _ _).trans (max_le (hm.trans h_bound_at_io) he)
        have h_ne_zero_8 : 0 < b.1 (w (io β)) := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 (hw0 _))
        rw [← analyticity_hyp β hβ, hα] at h_bounded_by_omega
        simp only [map_mul] at h_bounded_by_omega
        exact le_of_mul_le_mul_right h_bounded_by_omega h_ne_zero_8
      · have := hb1 i
        rw [h_coeff_eq_15, mul_one] at this
        rw [h1, map_one]
        exact this
    refine ⟨fun i => a i / la i, fun i => ?_, ?_⟩
    · rw [map_div₀]
      exact div_le_one_of_le₀ (hai i) zero_le
    · refine Finset.sum_congr rfl fun i _ => ?_
      simp only [hη₂, smul_smul, div_mul_cancel₀ _ (h_la_ne_zero i)]
  have h_witness_3 : orthogonal_basis b.1 (norm_closure b.1 (eta_set_definition E.X b.1 M P ω)) η₂ :=
    norm_valuation_module_bounds.norm_bound_from_spanning_set b.1 _ η₂ hind opaque_X_property_from_group_data hcov
  have h_span_eq_3 : Submodule.span Ω (Set.range η₂) = E.X.R 2 0 := by
    rw [← hE.span]
    refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
    · rintro _ ⟨j, rfl⟩
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    · rintro _ ⟨j, rfl⟩
      have : η j = (la j)⁻¹ • η₂ j := by simp [hη₂, smul_smul, inv_mul_cancel₀ (h_la_ne_zero j)]
      rw [SetLike.mem_coe, this]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  set ν := norm_closure b.1 (eta_set_definition E.X b.1 M P ω) with hν
  set μ : F → ℝ≥0 := ν ⊔ fun q => Finset.univ.sup fun a => b.1 (ξ a q) with hμ
  have hN := o.k.combined_axioms.norm Ω F Ω b.1
  have h1 : has_orthogonal_basis b.1 ν (E.X.R 2 0) := ⟨ρ, η₂, h_span_eq_3, h_witness_3⟩
  have h2' : has_orthogonal_basis b.1 μ (E.X.R 2 0) :=
    base_field_approximation.norm_bound_via_span_and_duals (o.k.combined_axioms.norm Ω (F × (Fin r → Ω)) Ω b.1) h_witness_3 h_span_eq_3 ξ
  obtain ⟨r', e, cc, orthogonal_bracket_yields_scalar, norm_append_left, h_orthogonal_8, h_annulus_bound⟩ := hN.common ν μ _ h1 h2'
  obtain rfl : ρ = r' := (has_orthogonal_basis.finrank_eq_span_dim h_witness_3 h_span_eq_3).symm.trans (has_orthogonal_basis.finrank_eq_span_dim norm_append_left orthogonal_bracket_yields_scalar)
  have hmem : ∀ i, cc i • e i ∈ Submodule.span Ω (Set.range η₂) := fun i => by
    rw [h_span_eq_3, ← orthogonal_bracket_yields_scalar]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  choose m hm using fun i => orthogonal_basis.basis_image_in_span (e := η₂) _ (hmem i)
  have hcc : ∀ i, cc i ≠ 0 := fun i h0 => by
    have h3 := h_orthogonal_8.apply i
    rw [h0, zero_smul, h_orthogonal_8.witt_map_zero] at h3
    exact zero_ne_one h3
  have det_bound_divisibility : b.1 (Matrix.det (m : Matrix (Fin ρ) (Fin ρ) Ω)) = ∏ i, b.1 (cc i) := by
    have h3 := hN.det_divided_formula ν ρ η₂ m h_witness_3
    have h4 := hN.det_divided_formula ν ρ e (Matrix.diagonal cc) norm_append_left
    have h5 : (fun i => ∑ j, Matrix.diagonal cc i j • e j) = fun i => ∑ j, m i j • η₂ j := by
      funext i
      rw [← hm i]
      simp [Matrix.diagonal_apply, ite_smul]
    rw [← h3, ← h5, h4, Matrix.det_diagonal, map_prod]
  have h_scalar_det_zero : Matrix.det (m : Matrix (Fin ρ) (Fin ρ) Ω) ≠ 0 := fun h0 => by
    have h3 : ∏ i, b.1 (cc i) = 0 := by rw [← det_bound_divisibility, h0, map_zero]
    obtain ⟨i, -, hi⟩ := Finset.prod_eq_zero_iff.1 h3
    exact hcc i ((Valuation.zero_iff _).1 hi)
  have h_is_unit_5 : Matrix.det (Matrix.diagonal la) ≠ 0 := by
    rw [Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.2 fun j _ => h_la_ne_zero j
  obtain ⟨hc1, transcendence_linear_dependence_from_unique_derivation⟩ := hd.analytic_factorization_through_s
  have height_bound_bilinear : Set.range (Matrix.diagonal la) = Set.range fun j : Fin ρ => (Pi.single j (la j) : Fin ρ → Ω) := by
    congr 1
    funext j i
    simp [Matrix.diagonal_apply, Pi.single_apply, eq_comm]
  have h_span_eq_6 : Submodule.span b.1.integer (e_image_finset d : Set (Fin ρ → Ω)) =
      Submodule.span b.1.integer (Set.range (Matrix.diagonal la)) := by
    rw [transcendence_linear_dependence_from_unique_derivation, Submodule.span_insert_zero, height_bound_bilinear]
  refine ⟨Matrix.diagonal la, Matrix.of m * Matrix.diagonal la, fun v frame_derivative_formula => ?_, fun j => ⟨?_, fun a => ?_⟩, ?_, ?_⟩
  · obtain ⟨i₀, hi₀, -⟩ := Finset.mem_image.1 (show (0 : Fin ρ → Ω) ∈ e_image_finset d from by
      have : (0 : Fin ρ → Ω) ∈ (e_image_finset d : Set (Fin ρ → Ω)) := transcendence_linear_dependence_from_unique_derivation ▸ Set.mem_insert _ _
      exact this)
    have := frame_derivative_formula i₀ hi₀
    rw [hc1 i₀ hi₀, one_smul, h_span_eq_6] at this
    exact this
  · intro i hi
    rw [hc1 i hi, one_smul, h_span_eq_6]
    have hint : ∀ l, b.1 (m j l) ≤ 1 := fun l => by
      have h7 : ν (cc j • e j) ≤ 1 := le_sup_left.trans (h_orthogonal_8.apply j).le
      have z_sub_x_ne_zero : ν (∑ i, m j i • η₂ i) = Finset.univ.sup fun i => b.1 (m j i) := h_witness_3 (m j)
      rw [hm j, z_sub_x_ne_zero] at h7
      exact (Finset.le_sup (f := fun l => b.1 (m j l)) (Finset.mem_univ l)).trans h7
    have hrw : (Matrix.of m * Matrix.diagonal la) j =
        ∑ l, (⟨m j l, hint l⟩ : b.1.integer) • Matrix.diagonal la l := by
      ext x
      simp only [Matrix.mul_apply, Matrix.of_apply, Finset.sum_apply, Pi.smul_apply]
      rfl
    rw [hrw]
    exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
  · have h7 : b.1 (ξ a (cc j • e j)) ≤ 1 :=
      (le_sup_of_le_right (Finset.le_sup (f := fun a => b.1 (ξ a (cc j • e j))) (Finset.mem_univ a))).trans
        (h_orthogonal_8.apply j).le
    convert h7 using 2
    rw [hm j, map_sum]
    simp only [Matrix.mulVec, dotProduct, hE.triple_from_pair, map_smul, smul_eq_mul, hη₂, Matrix.mul_diagonal, Matrix.of_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  · rw [Matrix.det_mul]
    exact mul_ne_zero h_scalar_det_zero h_is_unit_5
  · rw [Matrix.det_mul, map_mul, show (Matrix.of m).det = Matrix.det m from rfl,
      log_mul_nonneg ((Valuation.ne_zero_iff b.1).2 h_scalar_det_zero) ((Valuation.ne_zero_iff b.1).2 h_is_unit_5),
      add_sub_cancel_right, det_bound_divisibility, valuation_finset_prod_reduced_basis_valuation _ _ fun i _ => (Valuation.ne_zero_iff b.1).2 (hcc i), ← h_annulus_bound]
    exact hy

end bounded_height_framework.scheme_height_bounds.extended_scheme_cofinal_bounds.field_setup
