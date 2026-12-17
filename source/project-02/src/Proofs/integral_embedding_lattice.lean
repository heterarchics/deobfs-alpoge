import Proofs.compatible_morphism_props
import Proofs.quadratic_form_matrix_bounds
import Proofs.bounded_embedding_density
import Proofs.isomorphic_module_pigeonhole

namespace lattice_embedding_norm_bounds

open RealInnerProductSpace Module

structure integral_embedding_with_dual_lattice_embedding_norm_bounds_3 {M V : Type} [AddCommGroup M] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (ι : M →+ V)
    (d : ℕ) : Prop where
  injective : Function.Injective ι
  integral : ∀ a b, ∃ z : ℤ, ⟪ι a, ι b⟫ = z
  dual : ∀ φ : M →+ ℤ, ∃ χ, ∀ m, ⟪ι m, ι χ⟫ = d * φ m

theorem integral_embedding_with_dual_lattice_embedding_norm_bounds_3.separated_of_map_to_affine {M V : Type} [AddCommGroup M] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V]
    {ι : M →+ V} {d : ℕ} (h : integral_embedding_with_dual_lattice_embedding_norm_bounds_3 ι d) : branch_separation_bound ι := fun a ha => by
  obtain ⟨z, hz⟩ := h.integral a a
  have h0 : 0 < ‖ι a‖ := norm_pos_iff.2 ((map_ne_zero_iff _ h.injective).2 ha)
  rw [real_inner_self_eq_norm_sq] at hz
  have h1 : 0 < z := Int.cast_pos.1 (hz ▸ pow_pos h0 2)
  rw [← one_le_sq_iff₀ h0.le, hz]
  exact_mod_cast h1

theorem integral_embedding_with_dual_lattice_embedding_norm_bounds_3.partial_encoding_roundtrip {M V : Type} [AddCommGroup M] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {ι : M →+ V} {d t : ℕ} (h : integral_embedding_with_dual_lattice_embedding_norm_bounds_3 ι d) (d₀ : d ≠ 0)
      (ht : finrank ℝ V ≤ t) :
    ∃ r ≤ t, ∃ x : Fin r → M, good_frame_structure_lattice_embedding_norm_bounds ι x (d * two_m_times_m_factorial t) ∧
      ∃ n : ℕ, n ≠ 0 ∧ ∀ m, ∃ c : Fin r → ℤ, n • m = ∑ i, c i • x i := by
  classical
  obtain ⟨κ, b, -, hs, hi⟩ :=
    exists_linearIndependent' ℝ fun b : {b // ‖ι b‖ ≤ (d * two_m_times_m_factorial t : ℕ)} => ι b
  have := hi.finite
  have := Fintype.ofFinite κ
  let e := (Fintype.equivFin κ).symm
  have basis : good_frame_structure_lattice_embedding_norm_bounds ι (fun k => (b (e k)).1) (d * two_m_times_m_factorial t) := by
    refine ⟨hi.comp e e.injective, fun m => ?_, fun k => (b _).2⟩
    obtain ⟨n, n₀, hn⟩ := torsion_via_dual_pairing ht h.separated_of_map_to_affine d₀ h.dual m
    rw [show Set.range (fun k => ι (b (e k))) = _ from e.surjective.range_comp fun k => ι (b k)]
    have key : ι (n • m) ∈ Submodule.span ℝ (Set.range fun k => ι (b k)) :=
      (AddSubgroup.closure_le ((Submodule.span ℝ (Set.range fun k =>
        ι (b k))).toAddSubgroup.comap ι)).2
        (fun c hc => hs.ge (Submodule.subset_span ⟨⟨c, hc⟩, rfl⟩)) hn
    rwa [map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ,
      Submodule.smul_mem_iff _ (Nat.cast_ne_zero.2 n₀)] at key
  obtain ⟨c, hc, -⟩ := basis.exists_chart_data h.separated_of_map_to_affine le_rfl
  exact ⟨_, hi.fintype_card_le_finrank.trans ht, _, basis, _, Nat.factorial_ne_zero _, fun m =>
    ⟨_, hc m⟩⟩

section zeta_distance_bilinear_bounds
open Matrix quadratic_form_bounds

variable {M V κ σ : Type} [AddCommGroup M] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [Fintype κ] [DecidableEq κ]
  (b : Basis κ ℤ M) {ι : M →+ V} {d t T : ℕ}

omit [DecidableEq κ] in
private theorem gram_matrix_quadratic_form_lattice_embedding_norm_bounds_3 (v : κ → V) (x y : κ → ℝ) :
    x ⬝ᵥ gram ℝ v *ᵥ y = ⟪Fintype.linearCombination ℝ v x, Fintype.linearCombination ℝ v y⟫ := by
  simp only [Fintype.linearCombination_apply, sum_inner, inner_sum, real_inner_smul_left,
    real_inner_smul_right,
    dotProduct, mulVec, gram_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

omit [DecidableEq κ] in
private theorem gram_matrix_norm_squared (v : κ → V) (x : κ → ℝ) :
    gen_element_of_index_schanuel_main_existence (gram ℝ v) x = ‖Fintype.linearCombination ℝ v x‖ ^ 2 := by
  rw [gen_element_of_index_schanuel_main_existence, gram_matrix_quadratic_form_lattice_embedding_norm_bounds_3, real_inner_self_eq_norm_sq]

omit [DecidableEq κ] in
private theorem linear_combination_recovers_embedding_lattice_embedding_norm_bounds_3 (ι : M →+ V) (m : M) :
    Fintype.linearCombination ℝ (fun k => ι (b k)) ((↑) ∘ b.equivFun m) = ι m := by
  conv_rhs => rw [← b.sum_equivFun m]
  simp only [Fintype.linearCombination_apply, Function.comp_apply, map_sum, map_zsmul,
    Int.cast_smul_eq_zsmul]

private theorem integral_embedding_with_dual_lattice_embedding_norm_bounds_3.linear_independent_preserved (h : integral_embedding_with_dual_lattice_embedding_norm_bounds_3 ι d) :
    LinearIndependent ℝ fun k => ι (b k) := by
  choose g hg using h.integral
  have cast : gram ℝ (fun k => ι (b k)) = (of fun i j => g (b i) (b j)).map (↑) :=
    Matrix.ext fun i j => hg _ _
  refine det_gram_ne_zero_iff_linearIndependent.1 ?_
  rw [cast, ← Int.cast_det, Int.cast_ne_zero]
  intro e
  obtain ⟨z, z₀, hz⟩ := exists_mulVec_eq_zero_iff.2 e
  obtain ⟨m, rfl⟩ := b.equivFun.surjective z
  have h1 := gram_matrix_norm_squared (fun k => ι (b k)) ((↑) ∘ b.equivFun m)
  have h2 : (of fun i j => g (b i) (b j)).map (↑) *ᵥ ((↑) ∘ b.equivFun m : κ → ℝ) = 0 := by
    ext i
    exact ((Int.castRingHom ℝ).map_mulVec _ _ i).symm.trans (by rw [hz]; simp)
  rw [linear_combination_recovers_embedding_lattice_embedding_norm_bounds_3, gen_element_of_index_schanuel_main_existence, cast, h2, dotProduct_zero] at h1
  have := h.separated_of_map_to_affine m fun m₀ => z₀ (by simp [m₀])
  nlinarith

private theorem matrix_vector_product_commutes_with_embedding_lattice_embedding_norm_bounds {A : M →+ M} {B : V →ₗ[ℝ] V} (hA : ∀ m,
    ι (A m) = B (ι m)) (x : κ → ℝ) :
    Fintype.linearCombination ℝ (fun k => ι (b k)) ((LinearMap.toMatrix b b A.toIntLinearMap).map
      (↑) *ᵥ x) =
      B (Fintype.linearCombination ℝ (fun k => ι (b k)) x) := by
  rw [mulVec_eq_sum, map_sum, Fintype.linearCombination_apply ℝ _ x, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [op_smul_eq_smul, map_smul, map_smul, ← hA, ← linear_combination_recovers_embedding_lattice_embedding_norm_bounds_3 b ι (A (b j))]
  congr 2
  ext i
  simp [LinearMap.toMatrix_apply]

private theorem integral_embedding_with_dual_lattice_embedding_norm_bounds_3.gram_matrix_positive_definite_under_conditions (h : integral_embedding_with_dual_lattice_embedding_norm_bounds_3 ι d) {A : σ →
    M →+ M} {B : σ → V →ₗ[ℝ] V}
    {adj : σ → σ} (hA : ∀ a m, ι (A a m) = B a (ι m)) (adjoint : ∀ a u v, ⟪B a u, v⟫ = ⟪u,
      B (adj a) v⟫)
    (bound : ∀ a v, ‖B a v‖ ≤ T * ‖v‖) :
    pos_def_separated_adjoint_bounded (fun a => LinearMap.toMatrix b b (A a).toIntLinearMap) adj T (gram ℝ fun k =>
      ι (b k)) where
  posDef := posDef_gram_iff_linearIndependent.2 (h.linear_independent_preserved b)
  separated z z₀ := by
    obtain ⟨m, rfl⟩ := b.equivFun.surjective z
    rw [gram_matrix_norm_squared, linear_combination_recovers_embedding_lattice_embedding_norm_bounds_3]
    exact one_le_pow₀ (h.separated_of_map_to_affine m fun m₀ => z₀ (by simp [m₀]))
  adjoint a := by
    refine ext_iff_mulVec.2 fun y => dotProduct_eq _ _ fun x => ?_
    rw [dotProduct_comm, dotProduct_comm _ x, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
      vecMul_transpose,
      gram_matrix_quadratic_form_lattice_embedding_norm_bounds_3, gram_matrix_quadratic_form_lattice_embedding_norm_bounds_3, matrix_vector_product_commutes_with_embedding_lattice_embedding_norm_bounds b (hA _),
        matrix_vector_product_commutes_with_embedding_lattice_embedding_norm_bounds b (hA _), adjoint]
  bounded a x := by
    rw [gram_matrix_norm_squared, gram_matrix_norm_squared, matrix_vector_product_commutes_with_embedding_lattice_embedding_norm_bounds b (hA _), ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (bound _ _) 2

private theorem integral_embedding_with_dual_lattice_embedding_norm_bounds_3.perturbed_point [FiniteDimensional ℝ V] (h : integral_embedding_with_dual_lattice_embedding_norm_bounds_3 ι d)
    (d₀ : d ≠ 0)
    (ht : finrank ℝ V ≤ t) (hT : (d * two_m_times_m_factorial t) ^ 2 ≤ T) :
      section_data T (gram ℝ fun k => ι (b k)) := by
  obtain ⟨r, -, x, basis, -⟩ := h.partial_encoding_roundtrip d₀ ht
  have span : Submodule.span ℝ (Set.range fun k => ι (b k)) = Submodule.span ℝ (Set.range fun k =>
    ι (x k)) := by
    refine le_antisymm (Submodule.span_le.2 (Set.range_subset_iff.2 fun k => basis.span_by _))
      (Submodule.span_le.2 (Set.range_subset_iff.2 fun k => ?_))
    rw [← Fintype.range_linearCombination]
    exact ⟨_, linear_combination_recovers_embedding_lattice_embedding_norm_bounds_3 b ι _⟩
  let e : κ ≃ Fin r := Fintype.equivOfCardEq <| by
    rw [← finrank_span_eq_card (h.linear_independent_preserved b), span,
      finrank_span_eq_card basis.independent]
  refine ⟨of fun i => b.equivFun (x (e i)), fun e₀ => ?_, fun i => ?_⟩
  · obtain ⟨z, z₀, hz⟩ := exists_vecMul_eq_zero_iff.2 e₀
    have h1 : ∑ k, z (e.symm k) • x k = ∑ k, (0 : Fin r → ℤ) k • x k := b.equivFun.injective <| by
      rw [map_sum, ← e.sum_comp]
      simp only [map_smul, e.symm_apply_apply, Pi.zero_apply, zero_smul, Finset.sum_const_zero,
        map_zero]
      exact (vecMul_eq_sum _ _).symm.trans hz
    exact z₀ (funext fun i => by simpa using congrFun (basis.integer_coefficients_unique h1) (e i))
  · refine ((gram_matrix_norm_squared _ _).trans (congrArg (‖·‖ ^ 2) (linear_combination_recovers_embedding_lattice_embedding_norm_bounds_3 b ι _))).trans_le ?_
    refine (pow_le_pow_left₀ (norm_nonneg _) (basis.short _) 2).trans ?_
    exact_mod_cast hT

end zeta_distance_bilinear_bounds

theorem lattice_isomorphism_bound_computable : Computable lattice_isomorphism_bound := by
  have hH := quadratic_form_bounds.computable_aux_expression
  have hc := computable_auxiliary_function
  unfold lattice_isomorphism_bound
  fun_prop

theorem existence_of_commuting_isomorphism_with_norm_bound : ∀ (M V σ : Type) [AddCommGroup M] [Module.Free ℤ M]
    [Module.Finite ℤ M] [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
      [Fintype σ]
    (A : σ → M →+ M) (B : σ → V →ₗ[ℝ] V) (adj : σ → σ) (ι ι' : M →+ V) (d t : ℕ), finrank ℝ V ≤ t →
    Fintype.card σ ≤ t → d ≠ 0 → d ≤ t → integral_embedding_with_dual_lattice_embedding_norm_bounds_3 ι d → integral_embedding_with_dual_lattice_embedding_norm_bounds_3 ι' d →
    (∀ a m, ι (A a m) = B a (ι m)) → (∀ a m, ι' (A a m) = B a (ι' m)) → (∀ a u v, ⟪B a u, v⟫ = ⟪u,
      B (adj a) v⟫) →
    (∀ a v, ‖B a v‖ ≤ t * ‖v‖) →
    ∃ u : M ≃+ M, (∀ a m, u (A a m) = A a (u m)) ∧ ∀ m,
      ‖ι' (u m)‖ ^ 2 ≤ lattice_isomorphism_bound t * ‖ι m‖ ^ 2 := by
  classical
  intro M V σ _ _ _ _ _ _ _ A B adj ι ι' d t ht hσ d₀ hd h h' hA hA' adjoint bound
  let b := Free.chooseBasis ℤ M
  have bound' : ∀ a v, ‖B a v‖ ≤ (t + (t * two_m_times_m_factorial t) ^ 2 : ℕ) * ‖v‖ := fun a v =>
    (bound a v).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Nat.le_add_right _ _))
      (norm_nonneg _))
  have hT : (d * two_m_times_m_factorial t) ^ 2 ≤ t + (t * two_m_times_m_factorial t) ^ 2 := le_add_left (by gcongr)
  obtain ⟨u, hu, comm, le⟩ := quadratic_form_bounds.unit_exists_in_ring
    (((h.linear_independent_preserved b).fintype_card_le_finrank.trans ht).trans (Nat.le_add_right _ _))
    (hσ.trans (Nat.le_add_right _ _)) (h.gram_matrix_positive_definite_under_conditions b hA adjoint bound')
      (h'.gram_matrix_positive_definite_under_conditions b hA' adjoint bound')
    (h.perturbed_point b d₀ ht hT) (h'.perturbed_point b d₀ ht hT)
  let f := Matrix.toLinAlgEquiv b u
  refine ⟨AddEquiv.ofBijective f.toAddMonoidHom ((End.isUnit_iff _).1
    (hu.map (Matrix.toLinAlgEquiv b))),
    fun a m => ?_, fun m => ?_⟩
  · have := congrArg (Matrix.toLinAlgEquiv b · m) (comm a)
    have e : Matrix.toLinAlgEquiv b (LinearMap.toMatrix b b (A a).toIntLinearMap) =
      (A a).toIntLinearMap :=
      Matrix.toLin_toMatrix b b _
    simp only [map_mul, e] at this
    exact this
  · have e : Matrix.mulVec (u.map ((↑) : ℤ → ℝ)) ((↑) ∘ b.equivFun m) = (↑) ∘ b.equivFun (f m) := by
      ext i
      refine ((Int.castRingHom ℝ).map_mulVec _ _ i).symm.trans ?_
      exact congrArg Int.cast (congrFun (Matrix.repr_toLin b b u m) i).symm
    have := le ((↑) ∘ b.equivFun m)
    rwa [e, gram_matrix_norm_squared, gram_matrix_norm_squared, linear_combination_recovers_embedding_lattice_embedding_norm_bounds_3, linear_combination_recovers_embedding_lattice_embedding_norm_bounds_3] at this

end lattice_embedding_norm_bounds

section

open multivariate_polynomial_homogeneous multivariate_polynomial_homogeneous.galois_scheme_definitions multivariate_polynomial_homogeneous.computable_height_bounds multivariate_polynomial_homogeneous.galois_automorphisms_alg_closure
namespace matrix_quadratic_forms

open NumberField IntermediateField

theorem isomorphic_modules_with_compatible_map.torsion_data_dim_unfold {K : intermediate_field_Q_galois_scheme_definitions} {A B : proper_integral_group_obj K} (h : isomorphic_modules_with_compatible_map A B) :
    topological_krull_dim A = topological_krull_dim B := by
  obtain ⟨f, -⟩ := h
  exact congrArg (fun x => (WithBot.unbotD 0 x).toNat) (IsHomeomorph.topologicalKrullDim_eq _
    (AlgebraicGeometry.Scheme.homeoOfIso ((CategoryTheory.Over.forget _).mapIso f)).isHomeomorph)

end matrix_quadratic_forms

end
