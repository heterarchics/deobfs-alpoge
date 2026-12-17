import Proofs.hypothesis_chain_props

namespace bounded_height_framework.height_bound_conjectures_2.adelic_structure
open main_multivariable_approximation

section

variable {k K : Type} [Field k] [Field K] [Algebra k K]

private theorem approx_scaling_invariance {κ : Type} {g : κ → K} {f : K} (h : valuation_dominance_condition_main_multivariable_approximation k g f) (c : K) :
    valuation_dominance_condition_main_multivariable_approximation k (fun j => g j / c) (f / c) := by
  intro O hO
  obtain ⟨j, hj⟩ := h O hO
  refine ⟨j, ?_⟩
  simp only [div_eq_inv_mul, map_mul]
  exact IsOrderedMonoid.mul_le_mul_right _ _ hj _

private theorem approx_span_membership {κ : Type} [Finite κ] [Nonempty κ] {m : ℕ} {g : κ → K}
    {v : Fin m → K} (frame_derivative_formula : ∀ i, valuation_dominance_condition_main_multivariable_approximation k g (v i)) {f : K}
    (hf : f ∈ Submodule.span k (Set.range v)) : valuation_dominance_condition_main_multivariable_approximation k g f := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun k).1 hf
  intro O hO
  obtain ⟨j, hj⟩ := Finite.exists_max fun j => O.valuation (g j)
  refine ⟨j, Valuation.map_sum_le _ fun i _ => ?_⟩
  obtain ⟨j', hj'⟩ := frame_derivative_formula i O hO
  rw [Algebra.smul_def, map_mul]
  have hc : O.valuation (algebraMap k K (c i)) ≤ 1 := (O.valuation_le_one_iff _).2 (hO _)
  calc O.valuation (algebraMap k K (c i)) * O.valuation (v i) ≤ O.valuation (v i) :=
        mul_le_of_le_one_left' hc
    _ ≤ O.valuation (g j') := hj'
    _ ≤ O.valuation (g j) := hj j'

private theorem append_span_irrelevance {m l : ℕ} (w : Fin m → K) (ζ : Fin l → K)
    (hζ : ∀ i, ζ i ∈ Submodule.span k (Set.range w)) (t : K) :
    delta_implies_algebraic_independence k (Fin.append ζ w) t = delta_implies_algebraic_independence k w t := by
  unfold delta_implies_algebraic_independence
  apply le_antisymm
  · refine Algebra.adjoin_le ?_
    rintro _ ⟨i, rfl⟩
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun k).1 (hζ j)
      simp only [Fin.append_left, SetLike.mem_coe, ← hc, Finset.sum_div, smul_div_assoc]
      exact Subalgebra.sum_mem _ fun i _ =>
        Subalgebra.smul_mem _ (Algebra.subset_adjoin (Set.mem_range_self (f := fun i => w i / t) i)) _
    · simp only [Fin.append_right, SetLike.mem_coe]
      exact Algebra.subset_adjoin (Set.mem_range_self (f := fun i => w i / t) j)
  · refine Algebra.adjoin_le ?_
    rintro _ ⟨i, rfl⟩
    apply Algebra.subset_adjoin
    exact ⟨Fin.natAdd l i, by simp⟩

end

theorem main_result_147 : implication_to_covering := by
  intro h_shift_integrality h_theta_transform h_extend_scalars_2 h_r h_morphism_data h_inj k K _ _ _ _ n d y hY hn hinj h0 h1
  obtain ⟨Y, h_y_exists_2⟩ := h_extend_scalars_2 k K n d y hY hn hinj h0 h1
  obtain ⟨M, N, w, s, hw0, htop, hdom, hch⟩ := h_inj k K Y
    (fun R => ∃ (z : Fin n → K) (a : Fin n → ℕ), good_parametrization_structure y R z a) fun b q hq => by
      obtain ⟨aeval_homogeneous_scaling_span_integrality_transcendence, hloc⟩ := h_y_exists_2 b
      obtain ⟨z, a, hz⟩ := hloc q hq
      obtain ⟨u, hu, hzu⟩ := h_morphism_data k K n (d + 2) y (Y.local_deriv_bound b) q z a
        (Subalgebra.fg_def.2 ⟨_, Set.finite_range _, rfl⟩) hz
      have hu0 : (u : K) ≠ 0 := fun h => hu (by
        rw [show u = 0 from Subtype.ext h]; exact q.asIdeal.zero_mem)
      exact ⟨u, hu, z, a, (h_r k K (Y.local_deriv_bound b) u u.2 hu0).2.1 aeval_homogeneous_scaling_span_integrality_transcendence, hzu⟩
  obtain ⟨ζ, h_trans_degree_2, zeta_nonneg, h_degree_7, trans_degree_result⟩ := h_shift_integrality k K (Fin (M + 1)) n w 0 hn (by simp [hw0])
    (by simpa [hw0] using htop)
  obtain ⟨D, hD⟩ := (h_theta_transform k K n).1 _ h_degree_7
  choose z a hza using fun b => (hch b).2
  have : Nonempty (Fin N) := by
    obtain ⟨j, -⟩ := hdom 0 ⊤ fun _ => ValuationSubring.mem_top _
    exact ⟨j⟩
  have h_zeta_3 : ∀ i, valuation_dominance_condition_main_multivariable_approximation k ζ (Fin.append ζ w i) := by
    intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [Fin.append_left]
      exact fun O _ => ⟨j, le_rfl⟩
    · simpa only [Fin.append_right] using trans_degree_result j
  have theta_series_eq : ∀ i, valuation_dominance_condition_main_multivariable_approximation k (w ∘ s) (Fin.append ζ w i) := by
    intro i
    refine approx_span_membership hdom ?_
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa only [Fin.append_left] using h_trans_degree_2 j
    · rw [Fin.append_right]
      exact Submodule.subset_span (Set.mem_range_self (f := w) j)
  have hr : ∀ b, delta_implies_algebraic_independence k (fun i => Fin.append ζ w i / ζ 0)
      (Fin.append ζ w (Fin.natAdd (n + 1) (s b)) / ζ 0) = delta_implies_algebraic_independence k w (w (s b)) := by
    intro b
    rw [← append_span_irrelevance w ζ h_trans_degree_2 (w (s b))]
    unfold delta_implies_algebraic_independence
    congr 2
    funext i
    simp only [Fin.append_right, div_div_div_cancel_right₀ zeta_nonneg]
  exact ⟨{
    M := n + 1 + (M + 1)
    N := N
    w := fun i => Fin.append ζ w i / ζ 0
    o := Fin.castAdd (M + 1)
    s := fun b => Fin.natAdd (n + 1) (s b)
    z := z
    a := a
    D := D
    one := by simp only [Fin.append_left]; exact div_self zeta_nonneg
    basis := by simpa only [Fin.append_left] using h_degree_7
    dual := fun i j => by simpa only [Fin.append_left] using hD i j
    ne := fun b => div_ne_zero (by simpa only [Fin.append_right] using (hch b).1) zeta_nonneg
    top := by
      rw [eq_top_iff, ← htop, IntermediateField.adjoin_le_iff]
      rintro _ ⟨i, rfl⟩
      have h1 : w i / ζ 0 ∈ IntermediateField.adjoin k (Set.range fun i => Fin.append ζ w i / ζ 0) :=
        IntermediateField.subset_adjoin _ _ ⟨Fin.natAdd (n + 1) i, by simp⟩
      have h2 : 1 / ζ 0 ∈ IntermediateField.adjoin k (Set.range fun i => Fin.append ζ w i / ζ 0) :=
        IntermediateField.subset_adjoin _ _ ⟨Fin.natAdd (n + 1) 0, by simp [hw0]⟩
      have h3 := IntermediateField.div_mem _ h1 h2
      rwa [div_div_div_cancel_right₀ zeta_nonneg, div_one] at h3
    dom := fun i => ⟨by
        convert approx_scaling_invariance (h_zeta_3 i) (ζ 0) using 1
        funext j
        simp,
      by
        convert approx_scaling_invariance (theta_series_eq i) (ζ 0) using 1
        funext j
        simp⟩
    local_deriv_bound := fun b => by
      obtain ⟨aeval_homogeneous_scaling_span_integrality_transcendence, hc⟩ := hza b
      exact ⟨by rw [hr b]; exact aeval_homogeneous_scaling_span_integrality_transcendence, by rw [hr b]; exact hc⟩ }⟩

end bounded_height_framework.height_bound_conjectures_2.adelic_structure
