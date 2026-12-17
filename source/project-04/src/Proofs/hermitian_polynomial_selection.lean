import Proofs.viscosity_solution_equiv
import Proofs.density_matrix_constructions

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex Matrix
open scoped ComplexOrder
open bounded_height_framework.main_multivariable_approximation.smooth_approximation_tools_2.hermitian_matrix_identities.density_matrix_constructions

namespace bounded_height_framework.main_multivariable_approximation.smooth_approximation_tools_2.hermitian_matrix_identities.hermitian_polynomial_selection

open bounded_height_framework.main_multivariable_approximation

variable {N R : ℕ}

private def rank_one_matrix_map (y : complex_vector_main_multivariable_approximation N) : Fin N × Fin N → ℂ := fun p => y p.1 * star (y p.2)

private lemma rank_one_matrix_map_continuous : Continuous (rank_one_matrix_map (N := N)) := by
  unfold rank_one_matrix_map
  fun_prop

private lemma rank_one_matrix_injective_up_to_phase {y y' : complex_vector_main_multivariable_approximation N} (hy : squared_norm_sum_main_multivariable_approximation y = 1) (hy' : squared_norm_sum_main_multivariable_approximation y' = 1)
    (h : rank_one_matrix_map y = rank_one_matrix_map y') : ∃ a : ℂ, ‖a‖ = 1 ∧ y' = a • y := by
  set a : ℂ := ∑ l, y' l * star (y l) with ha
  have hsq : ∀ v : complex_vector_main_multivariable_approximation N, (∑ l, v l * star (v l)) = ((squared_norm_sum_main_multivariable_approximation v : ℝ) : ℂ) := by
    intro v
    simp only [squared_norm_sum_main_multivariable_approximation, Complex.ofReal_sum, Complex.ofReal_pow]
    refine Finset.sum_congr rfl fun l _ => ?_
    exact Complex.mul_conj' _
  have h_eq_smul : y' = a • y := by
    funext p
    have hp : ∀ l, y' l * star (y l) * y p = y' l * (y' p * star (y' l)) := by
      intro l
      have := congrFun h (p, l)
      simp only [rank_one_matrix_map] at this
      rw [← this]
      ring
    simp only [Pi.smul_apply, smul_eq_mul, ha, Finset.sum_mul, hp]
    have := hsq y'
    rw [hy', Complex.ofReal_one] at this
    calc y' p = y' p * ∑ l, y' l * star (y' l) := by rw [this, mul_one]
      _ = _ := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring
  refine ⟨a, ?_, h_eq_smul⟩
  have hn : squared_norm_sum_main_multivariable_approximation y' = ‖a‖ ^ 2 * squared_norm_sum_main_multivariable_approximation y := by
    rw [h_eq_smul]
    simp only [squared_norm_sum_main_multivariable_approximation, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]
  rw [hy, hy', mul_one] at hn
  have h0 : 0 ≤ ‖a‖ := norm_nonneg a
  nlinarith [sq_nonneg (‖a‖ - 1), sq_nonneg (‖a‖ + 1)]

private lemma eval_swap_star_identity (y : complex_vector_main_multivariable_approximation N) (Q : MvPolynomial (Fin N × Fin N) ℂ) :
    MvPolynomial.eval (rank_one_matrix_map y) (MvPolynomial.rename Prod.swap (MvPolynomial.map (starRingEnd ℂ) Q)) =
      star (MvPolynomial.eval (rank_one_matrix_map y) Q) := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp_all
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.map_X, MvPolynomial.rename_X, MvPolynomial.eval_X, hp, star_mul]
    simp [rank_one_matrix_map, mul_comm]

private lemma approx_hermitian_symmetric_matrices {K : Set (Fin N × Fin N → ℂ)} (hK : IsCompact K)
    (hKs : ∀ M ∈ K, ∀ p, star (M p) = M p.swap) (g : (Fin N × Fin N → ℂ) → ℂ) (hg : ContinuousOn g K)
    {ε : ℝ} (hε : 0 < ε) : ∃ P : MvPolynomial (Fin N × Fin N) ℂ, ∀ M ∈ K, ‖MvPolynomial.eval M P - g M‖ < ε := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let coords : Fin N × Fin N → C(K, ℂ) := fun p => ⟨fun M => M.1 p, (continuous_apply p).comp continuous_subtype_val⟩
  have heval : ∀ (Q : MvPolynomial (Fin N × Fin N) ℂ) (M : K),
      MvPolynomial.aeval coords Q M = MvPolynomial.eval M.1 Q := by
    intro Q M
    induction Q using MvPolynomial.induction_on with
    | C a => simp [Algebra.algebraMap_eq_smul_one]
    | add p q hp hq => simp [hp, hq]
    | mul_X p i hp => simp [hp, coords]
  let A : StarSubalgebra ℂ C(K, ℂ) :=
    { (MvPolynomial.aeval coords).range with
      star_mem' := by
        rintro f ⟨Q, rfl⟩
        refine ⟨MvPolynomial.rename Prod.swap (MvPolynomial.map (starRingEnd ℂ) Q), ?_⟩
        ext M
        change MvPolynomial.aeval coords _ M = star (MvPolynomial.aeval coords Q M)
        rw [heval, heval]
        obtain ⟨M, hM⟩ := M
        have finite_prod_swap : ∀ Q' : MvPolynomial (Fin N × Fin N) ℂ,
            MvPolynomial.eval M (MvPolynomial.rename Prod.swap (MvPolynomial.map (starRingEnd ℂ) Q')) =
              star (MvPolynomial.eval M Q') := by
          intro Q'
          induction Q' using MvPolynomial.induction_on with
          | C a => simp
          | add p q hp hq => simp_all
          | mul_X p i hp =>
            simp only [map_mul, MvPolynomial.map_X, MvPolynomial.rename_X, MvPolynomial.eval_X, hp, star_mul]
            rw [hKs M hM i, mul_comm]
        exact finite_prod_swap Q }
  have hsep : A.SeparatesPoints := by
    intro M M' kernel_nonzero
    have : M.1 ≠ M'.1 := fun h => kernel_nonzero (Subtype.ext h)
    obtain ⟨p, hp⟩ := Function.ne_iff.mp this
    refine ⟨coords p, ⟨coords p, ⟨MvPolynomial.X p, by simp⟩, rfl⟩, hp⟩
  have h_second_component_14 := ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints A hsep
  let unit_inverse_in_group : C(K, ℂ) := ⟨K.domRestrict g, hg.domRestrict⟩
  have hmem : unit_inverse_in_group ∈ closure (A : Set C(K, ℂ)) := by
    rw [← StarSubalgebra.topologicalClosure_coe, h_second_component_14]
    trivial
  obtain ⟨b, bound_le_t, hb⟩ := Metric.mem_closure_iff.mp hmem ε hε
  obtain ⟨Q, rfl⟩ := bound_le_t
  refine ⟨Q, fun M hM => ?_⟩
  have h1 := ContinuousMap.dist_apply_le_dist (f := unit_inverse_in_group) (g := MvPolynomial.aeval coords Q) ⟨M, hM⟩
  rw [heval, dist_comm, dist_eq_norm] at h1
  exact lt_of_le_of_lt h1 hb

private lemma continuous_hermitian_selection_via_polynomials {S : Set (complex_vector_main_multivariable_approximation N)} (hS : IsCompact S)
    (hS1 : ∀ y ∈ S, squared_norm_sum_main_multivariable_approximation y = 1) (G : complex_vector_main_multivariable_approximation N → Matrix (Fin R) (Fin R) ℂ → Prop)
    (hconv : ∀ y ∈ S, Convex ℝ {c | c.IsHermitian ∧ G y c})
    (hloc : ∀ y ∈ S, ∀ c, G y c → ∀ᶠ y' in 𝓝 y, y' ∈ S → G y' c)
    (kernel_nonzero : ∀ y ∈ S, ∃ c, c.IsHermitian ∧ G y c)
    (trace_bound_condition : ∀ y ∈ S, ∀ c, G y c → ∀ a : ℂ, ‖a‖ = 1 → a • y ∈ S → G (a • y) c) :
    ∃ F : (Fin N × Fin N → ℂ) → Matrix (Fin R) (Fin R) ℂ, Continuous F ∧
      ∀ y ∈ S, (F (rank_one_matrix_map y)).IsHermitian ∧ G y (F (rank_one_matrix_map y)) := by
  classical
  choose! c0 h_bound_59 kernel_witness using kernel_nonzero
  let V : complex_vector_main_multivariable_approximation N → Set (complex_vector_main_multivariable_approximation N) := fun y => {z | ∀ᶠ z' in 𝓝 z, z' ∈ S → G z' (c0 y)}
  have hVo : ∀ y, IsOpen (V y) := fun y => isOpen_setOfPred_eventually_nhds
  let O : S → Set (Fin N × Fin N → ℂ) := fun y => (rank_one_matrix_map '' (S \ V y))ᶜ
  have hOo : ∀ y, IsOpen (O y) := fun y =>
    ((hS.diff (hVo y)).image rank_one_matrix_map_continuous).isClosed.isOpen_compl
  have cone_satisfaction : ∀ (y : S), ∀ z ∈ S, rank_one_matrix_map z ∈ O y → G z (c0 y) := by
    intro y z hz h_xj_in_o
    have hzV : z ∈ V y := by
      by_contra hn
      exact h_xj_in_o ⟨z, ⟨hz, hn⟩, rfl⟩
    exact hzV.self_of_nhds hz
  have hcover : rank_one_matrix_map '' S ⊆ ⋃ y : S, O y := by
    rintro _ ⟨z, hz, rfl⟩
    refine mem_iUnion.mpr ⟨⟨z, hz⟩, ?_⟩
    rintro ⟨w, ⟨hw, hwV⟩, hwz⟩
    obtain ⟨a, ha, rfl⟩ := rank_one_matrix_injective_up_to_phase (hS1 z hz) (hS1 w hw) hwz.symm
    exact hwV (hloc _ hw _ (trace_bound_condition z hz _ (kernel_witness z hz) a ha hw))
  obtain ⟨t, ht⟩ := (hS.image rank_one_matrix_map_continuous).elim_finite_subcover O hOo hcover
  let ι : Fin t.card → S := fun k => (t.equivFin.symm k : S)
  have ultrafilter_prod_subset : rank_one_matrix_map '' S ⊆ ⋃ k, O (ι k) := by
    intro M hM
    obtain ⟨y, specialization_transfer_preservation_polynomial_evaluation_and_n, h_key_input⟩ := mem_iUnion₂.mp (ht hM)
    exact mem_iUnion.mpr ⟨t.equivFin ⟨y, specialization_transfer_preservation_polynomial_evaluation_and_n⟩, by simpa [ι] using h_key_input⟩
  obtain ⟨f, exists_f, h_f_property_5, hf01, -⟩ :=
    exists_continuous_sum_one_of_isOpen_isCompact (fun k => hOo (ι k)) (hS.image rank_one_matrix_map_continuous) ultrafilter_prod_subset
  refine ⟨fun M => ∑ k, f k M • c0 (ι k), ?_, fun y hy => ?_⟩
  · exact continuous_finsetSum _ fun k _ => (f k).continuous.smul continuous_const
  · have hsum : ∑ k, f k (rank_one_matrix_map y) = 1 := by
      have := h_f_property_5 ⟨y, hy, rfl⟩
      simpa using this
    set T := Finset.univ.filter fun k => f k (rank_one_matrix_map y) ≠ 0
    have h1 : ∑ k ∈ T, f k (rank_one_matrix_map y) • c0 (ι k) = ∑ k, f k (rank_one_matrix_map y) • c0 (ι k) :=
      Finset.sum_filter_of_ne fun k _ hk h0 => hk (by rw [h0, zero_smul])
    have h2 : ∑ k ∈ T, f k (rank_one_matrix_map y) = 1 := by
      rw [Finset.sum_filter_ne_zero, hsum]
    have hmem := (hconv y hy).sum_mem (t := T) (fun k _ => (hf01 k _).1) h2 (fun k hk => by
      have hk' : f k (rank_one_matrix_map y) ≠ 0 := (Finset.mem_filter.mp hk).2
      have : rank_one_matrix_map y ∈ O (ι k) := exists_f k (subset_tsupport _ hk')
      exact ⟨h_bound_59 _ (ι k).2, cone_satisfaction (ι k) y hy this⟩)
    rw [h1] at hmem
    exact hmem

private lemma uniform_margin_for_open_condition {S : Set (complex_vector_main_multivariable_approximation N)} (hS : IsCompact S) (G : complex_vector_main_multivariable_approximation N → Matrix (Fin R) (Fin R) ℂ → Prop)
    (hopen : ∀ y ∈ S, ∀ c, G y c → ∀ᶠ p in 𝓝 (y, c), p.1 ∈ S → G p.1 p.2)
    (F : complex_vector_main_multivariable_approximation N → Matrix (Fin R) (Fin R) ℂ) (hF : Continuous F) (hFG : ∀ y ∈ S, G y (F y)) :
    ∃ ε > 0, ∀ y ∈ S, ∀ c : Matrix (Fin R) (Fin R) ℂ, (∀ i j, ‖c i j - F y i j‖ < ε) → G y c := by
  let W : Set (complex_vector_main_multivariable_approximation N × (Fin R → Fin R → ℂ)) :=
    {q | ∀ᶠ q' in 𝓝 q, q'.1 ∈ S → G q'.1 (Matrix.of q'.2)}
  have h_is_open_w : IsOpen W := isOpen_setOfPred_eventually_nhds
  let T : Set (complex_vector_main_multivariable_approximation N × (Fin R → Fin R → ℂ)) := (fun y => (y, Matrix.of.symm (F y))) '' S
  have hT : IsCompact T := hS.image (continuous_id.prodMk hF)
  have h_kernel_bound_3 : T ⊆ W := by
    rintro _ ⟨y, hy, rfl⟩
    exact hopen y hy (F y) (hFG y hy)
  obtain ⟨ε, hε, h_thickening_subset⟩ := hT.exists_thickening_subset_open h_is_open_w h_kernel_bound_3
  refine ⟨ε, hε, fun y hy c hc => ?_⟩
  have hmem : ((y, Matrix.of.symm c) : complex_vector_main_multivariable_approximation N × (Fin R → Fin R → ℂ)) ∈ thickening ε T := by
    refine mem_thickening_iff.mpr ⟨(y, Matrix.of.symm (F y)), ⟨y, hy, rfl⟩, ?_⟩
    rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
    refine (dist_pi_lt_iff hε).mpr fun i => (dist_pi_lt_iff hε).mpr fun j => ?_
    rw [dist_eq_norm]
    exact hc i j
  exact (h_thickening_subset hmem).self_of_nhds hy

theorem polynomial_hermitian_selection_theorem {N R : ℕ} {S : Set (complex_vector_main_multivariable_approximation N)} (hS : IsCompact S)
    (hS1 : ∀ y ∈ S, squared_norm_sum_main_multivariable_approximation y = 1) (G : complex_vector_main_multivariable_approximation N → Matrix (Fin R) (Fin R) ℂ → Prop)
    (hconv : ∀ y ∈ S, Convex ℝ {c | c.IsHermitian ∧ G y c})
    (hopen : ∀ y ∈ S, ∀ c, G y c → ∀ᶠ p in 𝓝 (y, c), p.1 ∈ S → G p.1 p.2)
    (kernel_nonzero : ∀ y ∈ S, ∃ c, c.IsHermitian ∧ G y c)
    (trace_bound_condition : ∀ y ∈ S, ∀ c, G y c → ∀ a : ℂ, ‖a‖ = 1 → a • y ∈ S → G (a • y) c) :
    ∃ c : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ, ∀ y ∈ S,
      (Matrix.of fun i j => MvPolynomial.eval (fun p => y p.1 * star (y p.2)) (c i j)).IsHermitian ∧
      G y (Matrix.of fun i j => MvPolynomial.eval (fun p => y p.1 * star (y p.2)) (c i j)) := by
  classical
  have hloc : ∀ y ∈ S, ∀ c, G y c → ∀ᶠ y' in 𝓝 y, y' ∈ S → G y' c := fun y hy c h =>
    ((continuous_id.prodMk continuous_const).tendsto y).eventually (hopen y hy c h)
  obtain ⟨F, hFc, hF⟩ := continuous_hermitian_selection_via_polynomials hS hS1 G hconv hloc kernel_nonzero trace_bound_condition
  obtain ⟨ε, hε, h_uniform_margin⟩ := uniform_margin_for_open_condition hS G hopen (fun y => F (rank_one_matrix_map y)) (hFc.comp rank_one_matrix_map_continuous)
    fun y hy => (hF y hy).2
  have hKs : ∀ M ∈ rank_one_matrix_map '' S, ∀ p, star (M p) = M p.swap := by
    rintro _ ⟨y, -, rfl⟩ p
    simp [rank_one_matrix_map, mul_comm]
  have h_poly_exists : ∀ i j, ∃ P : MvPolynomial (Fin N × Fin N) ℂ, ∀ M ∈ rank_one_matrix_map '' S,
      ‖MvPolynomial.eval M P - F M i j‖ < ε := fun i j =>
    approx_hermitian_symmetric_matrices (hS.image rank_one_matrix_map_continuous) hKs (fun M => F M i j)
      ((continuous_apply j).comp ((continuous_apply i).comp hFc)).continuousOn hε
  choose P hP using h_poly_exists
  refine ⟨fun i j => (1 / 2 : ℂ) • (P i j + MvPolynomial.rename Prod.swap
    (MvPolynomial.map (starRingEnd ℂ) (P j i))), fun y hy => ?_⟩
  have hE : ∀ i j, MvPolynomial.eval (fun p => y p.1 * star (y p.2)) ((1 / 2 : ℂ) • (P i j +
      MvPolynomial.rename Prod.swap (MvPolynomial.map (starRingEnd ℂ) (P j i)))) =
      (1 / 2 : ℂ) * (MvPolynomial.eval (rank_one_matrix_map y) (P i j) + star (MvPolynomial.eval (rank_one_matrix_map y) (P j i))) := by
    intro i j
    change MvPolynomial.eval (rank_one_matrix_map y) _ = _
    simp only [MvPolynomial.smul_eval, map_add, eval_swap_star_identity]
  have h_f_prop := (hF y hy).1
  refine ⟨?_, h_uniform_margin y hy _ fun i j => ?_⟩
  · ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.of_apply, hE, star_mul', star_add, star_star]
    simp only [one_div, star_inv₀, RCLike.star_def, map_ofNat]
    ring
  · simp only [Matrix.of_apply, hE]
    have h1 := hP i j (rank_one_matrix_map y) ⟨y, hy, rfl⟩
    have h2 := hP j i (rank_one_matrix_map y) ⟨y, hy, rfl⟩
    have h_self_adjoint : F (rank_one_matrix_map y) i j = (1 / 2 : ℂ) * (F (rank_one_matrix_map y) i j + star (F (rank_one_matrix_map y) j i)) := by
      rw [h_f_prop.apply i j]
      ring
    rw [h_self_adjoint]
    have : (1 / 2 : ℂ) * (MvPolynomial.eval (rank_one_matrix_map y) (P i j) + star (MvPolynomial.eval (rank_one_matrix_map y) (P j i))) -
        (1 / 2 : ℂ) * (F (rank_one_matrix_map y) i j + star (F (rank_one_matrix_map y) j i)) =
        (1 / 2 : ℂ) * ((MvPolynomial.eval (rank_one_matrix_map y) (P i j) - F (rank_one_matrix_map y) i j) +
          star (MvPolynomial.eval (rank_one_matrix_map y) (P j i) - F (rank_one_matrix_map y) j i)) := by
      rw [star_sub]
      ring
    rw [this, norm_mul]
    calc ‖(1 / 2 : ℂ)‖ * ‖(MvPolynomial.eval (rank_one_matrix_map y) (P i j) - F (rank_one_matrix_map y) i j) +
          star (MvPolynomial.eval (rank_one_matrix_map y) (P j i) - F (rank_one_matrix_map y) j i)‖
        ≤ (1 / 2) * (‖MvPolynomial.eval (rank_one_matrix_map y) (P i j) - F (rank_one_matrix_map y) i j‖ +
          ‖MvPolynomial.eval (rank_one_matrix_map y) (P j i) - F (rank_one_matrix_map y) j i‖) := by
          rw [show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
          gcongr
          exact (norm_add_le _ _).trans (by rw [norm_star])
      _ < (1 / 2) * (ε + ε) := by gcongr
      _ = ε := by ring

end bounded_height_framework.main_multivariable_approximation.smooth_approximation_tools_2.hermitian_matrix_identities.hermitian_polynomial_selection
