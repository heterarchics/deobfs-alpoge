import Proofs.p_adic_valuation_witt

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.p_adic_galois_framework.U
open Cardinal Polynomial Filter Function Topology UniformSpace
def polynomial_data_structure {K C : Type} [Field K] [Field C] (f : K →+* C) : Set C := {a | ∃ q : K[X], q ≠ 0 ∧ q.eval₂ f a = 0}
theorem polynomial_data_structure.map {K C C' : Type} [Field K] [Field C] [Field C'] {f : K →+* C} {a : C} (h : a ∈ polynomial_data_structure f) (g : C →+* C') :
    g a ∈ polynomial_data_structure (g.comp f) := h.imp fun q c => ⟨c.1, by rw [← hom_eval₂, c.2, map_zero]⟩
theorem polynomial_data_structure.to {K C : Type} [Field K] [Field C] {f : K →+* C} {a : C} (h : a ∈ polynomial_data_structure f) {E : Subfield C} (m : ∀ b, f b ∈ E) :
    IsAlgebraic E a := h.elim fun q c => ⟨q.map (f.codRestrict E m), map_ne_zero c.1, by rw [aeval_def, eval₂_map]; exact c.2⟩
theorem polynomial_data_structure.of_exists_and_bound {K C : Type} [Field K] [Field C] {f : K →+* C} {a : C} {E : Subfield C} (h : IsAlgebraic E a)
    (m : ∀ b ∈ E, ∃ c, f c = b) : a ∈ polynomial_data_structure f := by
  obtain ⟨q, q0, e⟩ := h
  obtain ⟨q', w⟩ := (mem_lifts (f := f) (q.map (algebraMap E C))).1 ((lifts_iff_coeff_lifts _).2 fun n => by
    rw [coeff_map]; exact m _ (q.coeff n).2)
  exact ⟨q', fun z => map_ne_zero q0 (w.symm.trans (by rw [z, Polynomial.map_zero])), by rwa [← eval_map, w, eval_map_algebraMap]⟩
variable {C C' : Type} [NormedField C] [CompleteSpace C] [NormedField C'] [CompleteSpace C']
theorem continuous_seminorm_extension {L : Type} [NormedField L] (F : L →+* C) (G : L →+* C') (f : ∀ x, ‖F x‖ = ‖x‖) (g : ∀ x, ‖G x‖ = ‖x‖)
    (relation_monotone_zero_level : DenseRange F) (dg : DenseRange G) : ∃ τ : C ≃+* C', (∀ a, ‖τ a‖ = ‖a‖) ∧ ∀ x, τ (F x) = G x := by
  have nonunit_shift_preserves_nonunit := (AddMonoidHomClass.isometry_of_norm G g).uniformContinuous
  have neg_units_bounded := (AddMonoidHomClass.isometry_of_norm F f).isUniformInducing
  obtain ⟨T, t1, t2⟩ : ∃ T : C →+* C', Continuous T ∧ ∀ x, T (F x) = G x := ⟨IsDenseInducing.extendRingHom neg_units_bounded relation_monotone_zero_level nonunit_shift_preserves_nonunit,
    (uniformContinuous_uniformly_extend neg_units_bounded relation_monotone_zero_level nonunit_shift_preserves_nonunit).continuous, (neg_units_bounded.isDenseInducing relation_monotone_zero_level).extend_eq nonunit_shift_preserves_nonunit.continuous⟩
  have n : ∀ a, ‖T a‖ = ‖a‖ := fun a => relation_monotone_zero_level.induction_on a (isClosed_eq t1.norm continuous_norm) fun b => by rw [t2, f, g]
  exact ⟨RingEquiv.ofBijective T ⟨T.injective, fun a => dg.induction_on (p := (· ∈ Set.range T)) a
    (AddMonoidHomClass.isometry_of_norm T n).isClosedEmbedding.isClosed_range fun b => ⟨_, t2 b⟩⟩, n, t2⟩
variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [IsAlgClosed C] [IsAlgClosed C']
theorem up (f : K →+* C) (h : ∀ a, ‖f a‖ = ‖a‖) (d : Dense (polynomial_data_structure f)) : ∃ F : AlgebraicClosure K →+* C,
    (∀ a, F (algebraMap K _ a) = f a) ∧ (∀ x, ‖F x‖ = spectralNorm K (AlgebraicClosure K) x) ∧ DenseRange F := by
  obtain ⟨F, e⟩ : ∃ F : AlgebraicClosure K →+* C, F.comp (algebraMap K _) = f :=
    letI := f.toAlgebra
    ⟨_, (IsAlgClosed.lift : AlgebraicClosure K →ₐ[K] C).comp_algebraMap⟩
  exact ⟨F, RingHom.congr_fun e, spectralNorm_unique_field_norm_ext (f := (ad_orthogonality C).comp F.injective) fun x =>
    (congrArg norm (RingHom.congr_fun e x)).trans (h x), d.mono (by
      rintro a ⟨q, q0, c⟩
      exact (IsAlgClosed.splits (q.map (algebraMap K (AlgebraicClosure K)))).mem_range_of_isRoot (map_ne_zero q0) (i := F) (by
        rwa [IsRoot, Polynomial.map_map, eval_map, e]))⟩
theorem ext (f : K →+* C) (g : K →+* C') (hf : ∀ a, ‖f a‖ = ‖a‖) (hg : ∀ a, ‖g a‖ = ‖a‖) (relation_monotone_zero_level : Dense (polynomial_data_structure f))
    (dg : Dense (polynomial_data_structure g)) : ∃ τ : C ≃+* C', (∀ a, ‖τ a‖ = ‖a‖) ∧ ∀ a, τ (f a) = g a := by
  obtain ⟨F, f1, f2, l_fixes_vector_c⟩ := up f hf relation_monotone_zero_level
  obtain ⟨G, g1, g2, eta2_over_eta3_cubed⟩ := up g hg dg
  obtain ⟨τ, a, b⟩ := @continuous_seminorm_extension C C' _ _ _ _ _ (spectralNorm.normedField K (AlgebraicClosure K)) F G f2 g2 l_fixes_vector_c eta2_over_eta3_cubed
  exact ⟨τ, a, fun x => (congrArg τ (f1 x)).symm.trans ((b _).trans (g1 x))⟩
theorem ultrametric_alg_closed_embedding (L : Type) [NontriviallyNormedField L] [IsUltrametricDist L] [IsAlgClosed L] [CharZero L] (c : #L ≤ 𝔠) :
    ∃ (C : Type) (_ : NormedField C) (_ : IsUltrametricDist C) (_ : CompleteSpace C) (_ : IsAlgClosed C) (_ : ℂ ≃+* C)
      (F : L →+* C), (∀ x, ‖F x‖ = ‖x‖) ∧ DenseRange F := by
  have : IsUltrametricDist (Completion L) := .of_normedAlgebra L
  have : CharZero (Completion L) := charZero_of_injective_algebraMap (algebraMap L (Completion L)).injective
  let _ : NontriviallyNormedField (Completion L) := ⟨(NontriviallyNormedField.non_trivial (α := L)).elim fun x h =>
    ⟨x, h.trans_eq (Completion.norm_coe x).symm⟩⟩
  have a : IsAlgClosed (Completion L) := IsAlgClosed.of_denseRange (K := L) Completion.denseRange_coe
  obtain ⟨J⟩ : Nonempty (ℂ ≃+* Completion L) := IsAlgClosed.ringEquiv_of_equiv_of_charZero
    (aleph0_lt_continuum.trans_eq mk_complex.symm) (Cardinal.eq.1 (mk_complex.trans
      ((continuum_le_cardinal_of_nontriviallyNormedField _).antisymm ((mk_le_of_surjective
        (f := fun u : ℕ → L => limUnder atTop fun n => (u n : Completion L)) fun x => by
          obtain ⟨u, u1, double_submodule_via_product⟩ := mem_closure_iff_seq_limit.1 (Completion.denseRange_coe x)
          choose y hy using u1
          exact ⟨y, by simp only [hy]; exact double_submodule_via_product.limUnder_eq⟩).trans (cardinality_seq_bound c)))))
  exact ⟨Completion L, inferInstance, inferInstance, inferInstance, a, J, Completion.coeRingHom, Completion.norm_coe,
    Completion.denseRange_coe⟩
theorem swap_sum_components [CharZero K] (c : #K ≤ 𝔠) : ∃ (C : Type) (_ : NormedField C) (_ : IsUltrametricDist C) (_ : CompleteSpace C)
    (_ : IsAlgClosed C) (_ : ℂ ≃+* C) (f : K →+* C), (∀ a, ‖f a‖ = ‖a‖) ∧
      Dense {a | ∃ q : K[X], q.Monic ∧ q.eval₂ f a = 0 ∧ (‖a‖ ≤ 1 → ∀ n, ‖q.coeff n‖ ≤ 1)} := by
  let _ := spectralNorm.nontriviallyNormedField K (AlgebraicClosure K)
  have : IsUltrametricDist (AlgebraicClosure K) := IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm
    (isNonarchimedean_spectralNorm (K := K) (L := AlgebraicClosure K))
  obtain ⟨C, a1, a2, a3, a_le_t_minus_invR_times_J_with_Q, J, F, f, d⟩ := ultrametric_alg_closed_embedding (AlgebraicClosure K) (cardinality_alg_closure_bound c)
  refine ⟨C, a1, a2, a3, a_le_t_minus_invR_times_J_with_Q, J, F.comp (algebraMap K _), fun a => (f _).trans (spectralNorm_extends a), d.mono ?_⟩
  rintro _ ⟨x, rfl⟩
  have m := minpoly.monic (Algebra.IsIntegral.isIntegral (R := K) x)
  exact ⟨_, m, (hom_eval₂ _ _ F x).symm.trans ((congrArg F (minpoly.aeval K x)).trans F.map_zero), fun l =>
    (spectralValue_le_one_iff m).1 ((f x).symm.trans_le l)⟩
theorem main_application_U {Ω : Type} [Field Ω] [IsAlgClosed Ω] (ν : AbsoluteValue Ω ℝ) (exists_compl_x : ∀ x : ℕ → Ω,
    Tendsto (fun i => ν (x (i + 1) - x i)) atTop (𝓝 0) → ∃ a, Tendsto (fun i => ν (x i - a)) atTop (𝓝 0)) :
    ∃ (C : Type) (_ : NormedField C) (_ : CompleteSpace C) (_ : IsAlgClosed C) (J : Ω ≃+* C), ∀ a, ‖J a‖ = ν a := by
  let n := ν.toNormedField
  refine ⟨Ω, n, Metric.complete_of_cauchySeq_tendsto fun u c => (exists_compl_x u ?_).imp fun a h =>
    tendsto_iff_norm_sub_tendsto_zero.2 h, ‹_›, RingEquiv.refl Ω, fun _ => rfl⟩
  exact ((cauchySeq_iff_tendsto_dist_atTop_0.1 c).comp (tendsto_atTop_mono (f := fun i => (i, i)) (g := fun i => (i + 1, i))
    (fun i => ⟨i.le_succ, le_rfl⟩) tendsto_atTop_diagonal)).congr fun i => dist_eq_norm _ _
omit [IsAlgClosed C] in
theorem ultrametric_cauchy_sequence_convergence [IsUltrametricDist C] (J : ℂ ≃+* C) {x : ℕ → ℂ} (h : Tendsto (fun i => ‖J (x (i + 1) - x i)‖) atTop (𝓝 0)) :
    ∃ a, Tendsto (fun i => ‖J (x i - a)‖) atTop (𝓝 0) ∧ Tendsto (fun i => J (x i)) atTop (𝓝 (J a)) := by
  simp only [map_sub] at h ⊢
  obtain ⟨a, c⟩ := cauchySeq_tendsto_of_complete (NonarchimedeanAddGroup.cauchySeq_of_tendsto_sub_nhds_zero
    (f := fun i => J (x i)) (tendsto_zero_iff_norm_tendsto_zero.2 h))
  obtain ⟨a, rfl⟩ := J.surjective a
  exact ⟨a, tendsto_iff_norm_sub_tendsto_zero.1 c, c⟩

end almost_complex_lattice_automorphic.p_adic_galois_framework.U
