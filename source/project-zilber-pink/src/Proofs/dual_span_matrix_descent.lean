import Proofs.idempotent_filtration_decomposition
import Proofs.matrix_embedding_lattice
import Proofs.semisimple_eigenspace
import Proofs.ultrametric_valuation_frobenius
import Proofs.admissible_ring_torsion
import Proofs.eigenvalue_ring_hom
import Proofs.adjugate_matrix_idempotent

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.E7
open Matrix almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.lie_adjugation_intertwining almost_complex_lattice_automorphic.E.centralizer_idempotent_matrix_embedding almost_complex_lattice_automorphic.Top.U Module
section
variable {A B : Type} [Field A] [Field B] [Algebra A B] {ι κ μ : Type} [Fintype ι]
variable (A) in
theorem finite_dual_decomposition (y : ι → B) : ∃ (κ : Type) (s : Finset κ) (c : κ → B) (φ : κ → B →ₗ[A] A),
    ∀ i, y i = ∑ k ∈ s, c k * algebraMap A B (φ k (y i)) := by
  classical
  have b := Basis.ofVectorSpace A B
  exact ⟨_, Finset.univ.biUnion fun i => (b.repr (y i)).support, b, b.coord, fun i =>
    (b.linearCombination_repr (y i)).symm.trans ((Finsupp.sum_of_support_subset _
      (Finset.subset_biUnion_of_mem (fun i => (b.repr (y i)).support) (Finset.mem_univ i)) _ fun _ _ => by simp).trans
        (by simp [Algebra.smul_def, mul_comm]))⟩
theorem linear_map_mul_compat (φ : B →ₗ[A] A) (a : A) (x : B) : φ (algebraMap A B a * x) = a * φ x := by
  rw [← Algebra.smul_def, map_smul, smul_eq_mul]
theorem span_dual_characterization {V : Submodule A (ι → A)} {y : ι → B} :
    y ∈ Submodule.span B ((algebraMap A B ∘ ·) '' (V : Set (ι → A))) ↔ ∀ φ : B →ₗ[A] A, φ ∘ y ∈ V := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · induction h using Submodule.span_induction with
    | mem y h =>
      obtain ⟨x, h, rfl⟩ := h
      exact fun φ => (congrArg (· ∈ V) (funext fun i => ((mul_comm _ _).trans (linear_map_mul_compat φ (x i) 1).symm).trans
        (congrArg φ (mul_one _)))).mp (V.smul_mem (φ 1) h)
    | zero => exact fun φ => (congrArg (· ∈ V) (funext fun i => φ.map_zero)).mpr V.zero_mem
    | add y z _ _ hy hz => exact fun φ => (congrArg (· ∈ V) (funext fun i => φ.map_add _ _)).mpr (V.add_mem (hy φ) (hz φ))
    | smul c y _ hy => exact fun φ => hy (φ ∘ₗ LinearMap.mulLeft A c)
  · obtain ⟨κ, s, c, φ, e⟩ := finite_dual_decomposition A y
    rw [show y = ∑ k ∈ s, c k • (algebraMap A B ∘ (φ k ∘ y)) from funext fun i => (e i).trans (by simp)]
    exact sum_mem fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, h (φ k), rfl⟩)
theorem span_descent {V : Submodule A (ι → A)} {x : ι → A}
    (h : algebraMap A B ∘ x ∈ Submodule.span B ((algebraMap A B ∘ ·) '' (V : Set (ι → A)))) : x ∈ V := by
  obtain ⟨φ, e⟩ := (Algebra.linearMap A B).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (algebraMap A B).injective)
  exact (congrArg (· ∈ V) (funext fun i => LinearMap.congr_fun e (x i))).mp (span_dual_characterization.1 h φ)
theorem map_mulVec_rational_matrix (φ : B →ₗ[A] A) (M : Matrix κ ι A) (y : ι → B) : φ ∘ (M.map (algebraMap A B) *ᵥ y) = M *ᵥ (φ ∘ y) :=
  funext fun i => by simp [mulVec, dotProduct, linear_map_mul_compat]
theorem map_mul_coe_commute (φ : B →ₗ[A] A) (M : Matrix κ ι A) (X : Matrix ι μ B) : (M.map (algebraMap A B) * X).map φ = M * X.map φ :=
  Matrix.ext fun i j => by simp [mul_apply, linear_map_mul_compat]
theorem right_mul_map_phi_commutes (φ : B →ₗ[A] A) (X : Matrix μ ι B) (M : Matrix ι κ A) : (X * M.map (algebraMap A B)).map φ = X.map φ * M :=
  Matrix.ext fun i j => by simp [mul_apply, mul_comm (X _ _), linear_map_mul_compat, mul_comm (φ _)]
end

variable {n m : ℕ} {L : structure_alt_jac n} {K : Type} [Field K] {V N I : is_symplectic_form n K} {x y a b : vec_2 n K} {g ε ε' X : sq_matrix n K}
theorem predicate_iff : x ∈ top_divides_y0 L V ↔ ∀ b ∈ V, ad L K x *ᵥ b ∈ V := by
  simp only [top_divides_y0, Submodule.mem_iInf, Submodule.mem_comap, mulVecLin_apply]
  exact forall₂_congr fun b _ => by rw [ad_antisymmetric_simultaneous_diagonalization_lie b, neg_mem_iff]
theorem top_contains_X : top_divides_y0 L V = ⊤ ↔ ∀ x, ∀ b ∈ V, ad L K x *ᵥ b ∈ V := by simp only [Submodule.eq_top_iff', predicate_iff]
theorem stabilizer_is_lie_subalgebra : Lie.Sub L (top_divides_y0 L V) := fun x u y v => predicate_iff.2 fun b w => by
  rw [Lie.commutator_x, ad_antisymmetry_lie_algebra_adjoint_properties, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
  exact sub_mem (predicate_iff.1 u _ (predicate_iff.1 v b w)) (predicate_iff.1 v _ (predicate_iff.1 u b w))
theorem idempotent_range_iff_fixed (i : ε * ε = ε) : x ∈ LinearMap.range ε.mulVecLin ↔ ε *ᵥ x = x :=
  ⟨fun ⟨y, e⟩ => by rw [← e, mulVecLin_apply, mulVec_mulVec, i], fun e => ⟨x, e⟩⟩
theorem ad_commutes_with_embed (c : ε ∈ compose_single L K) (x y : vec_2 n K) : ε *ᵥ ad L K x *ᵥ y = ad L K x *ᵥ ε *ᵥ y := by
  rw [mulVec_mulVec, mem_centralizer_iff_commute_eigenspace_valuation_conjugation.1 c, mulVec_mulVec]
theorem central_element_adjoint_shift (c : ε ∈ compose_single L K) (x y : vec_2 n K) : ad L K (ε *ᵥ x) *ᵥ y = ad L K x *ᵥ ε *ᵥ y := by
  rw [ad_embed_eq_mapMatrix c, ← mulVec_mulVec, ad_commutes_with_embed c]
theorem stabilizer_forces_range_equality (c : ε ∈ compose_single L K) (i : ε * ε = ε) (h : is_ad_invariant L (LinearMap.range ε.mulVecLin)) (z : V ≠ ⊥)
    (l : V ≤ LinearMap.range ε.mulVecLin) (k : ∀ x, ε *ᵥ x ∈ top_divides_y0 L V) : V = LinearMap.range ε.mulVecLin :=
  l.antisymm (h.2 ⟨z, top_contains_X.2 fun x b u => by
    have := predicate_iff.1 (k x) b u
    rwa [central_element_adjoint_shift c, (idempotent_range_iff_fixed i).1 (l u)] at this⟩ l)
theorem transitive_via {S : Set (sq_matrix n K)} (h : ∀ g ∈ S, ∀ v ∈ V, g *ᵥ v ∈ V) (m : g ∈ Algebra.adjoin K S) : ∀ v ∈ V, g *ᵥ v ∈ V := by
  induction m using Algebra.adjoin_induction with
  | mem g m => exact h g m
  | algebraMap c => exact fun v u => by rw [Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec]; exact V.smul_mem c u
  | add a b _ _ p q => exact fun v u => by rw [add_mulVec]; exact add_mem (p v u) (q v u)
  | mul a b _ _ p q => exact fun v u => by rw [← mulVec_mulVec]; exact p _ (q v u)
theorem relation_preserved_under_ring_map_e7_padic_matrix_and_dense_action {R S : Type} [CommRing R] [CommRing S] {L' : structure_alt_jac m} (f : R →+* S) {P : Matrix (Fin n) (Fin m) R} (l : intertwines_ad L' L P) :
    intertwines_ad L' L (P.map f) := fun y => by
  have e : ∀ i, P.map f * ad_linear_map_simultaneous_diagonalization_lie L' S (Pi.single i 1) = ad_linear_map_simultaneous_diagonalization_lie L S (P.map f *ᵥ Pi.single i 1) * P.map f := fun i => by
    have := congrArg (·.map f) (l (Pi.single i 1))
    simp only [Matrix.map_mul, map_ad_map, ring_hom_map_matVec_mul] at this
    rwa [show f ∘ Pi.single i 1 = Pi.single i 1 from funext fun a => by by_cases q : a = i <;> simp [Pi.single_apply, q]] at this
  rw [ad_eq_linear_map, ad_eq_linear_map, pi_eq_sum_univ' y]
  simp only [map_sum, map_smul, mulVec_sum, mulVec_smul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, e]
variable [CharZero K]
theorem rational_matrix_map_field_hom {K' : Type} [Field K'] [CharZero K'] (f : K →+* K') {a b : Type} (A : Matrix a b ℚ) : (map_int_poly_to_rat K A).map f = map_int_poly_to_rat K' A :=
  Matrix.ext fun _ _ => map_ratCast f _
theorem vector_map_field_hom {K' : Type} [Field K'] [CharZero K'] (f : K →+* K') (x : vec_2 n ℚ) : f ∘ p_adic_val K x = p_adic_val K' x :=
  funext fun _ => map_ratCast f _
theorem central_element_map_field_hom {K' : Type} [Field K'] [CharZero K'] (f : K →+* K') (c : X ∈ compose_single L K) : X.map f ∈ compose_single L K' := commute_with_ad_implies_centralizer fun x => by
  rw [← rational_matrix_map_field_hom f, ← Matrix.map_mul, ← Matrix.map_mul, ← ad_commutes_with_cast, mem_centralizer_iff_commute_eigenspace_valuation_conjugation.1 c]
theorem submodule_span_contains_image (h : X ∈ compose_single L K) : X ∈ Submodule.span K (map_int_poly_to_rat K '' (compose_single L ℚ : Set (sq_matrix n ℚ))) := by
  obtain ⟨κ, s, c, φ, e⟩ := finite_dual_decomposition ℚ fun p : Fin n × Fin n => X p.1 p.2
  rw [show X = ∑ k ∈ s, c k • map_int_poly_to_rat K (X.map (φ k)) from Matrix.ext fun i j => (e (i, j)).trans (by simp [map_int_poly_to_rat, Matrix.sum_apply])]
  refine sum_mem fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, mem_centralizer_iff_commute_eigenspace_valuation_conjugation.2 fun x => ?_, rfl⟩)
  rw [← right_mul_map_phi_commutes, ← map_mul_coe_commute]
  have := mem_centralizer_iff_commute_eigenspace_valuation_conjugation.1 h (p_adic_val K x)
  rw [ad_commutes_with_cast] at this
  exact congrArg (·.map (φ k)) this
theorem central_element_in_submodule_if_generators {S : Submodule K (sq_matrix n K)} (k : ∀ ω ∈ compose_single L ℚ, map_int_poly_to_rat K ω ∈ S) (h : X ∈ compose_single L K) : X ∈ S :=
  (Submodule.span_le.2 (Set.image_subset_iff.2 k)) (submodule_span_contains_image h)
theorem commute_with_rational_scalars_implies_commute_with_field (k : ∀ ω ∈ compose_single L ℚ, g * map_int_poly_to_rat K ω = map_int_poly_to_rat K ω * g) (h : X ∈ compose_single L K) : g * X = X * g :=
  central_element_in_submodule_if_generators (S := LinearMap.eqLocus (LinearMap.mulLeft K g) (LinearMap.mulRight K g)) k h
theorem invariant_subspace_from_rational_scalars (k : ∀ ω ∈ compose_single L ℚ, ∀ v ∈ V, map_int_poly_to_rat K ω *ᵥ v ∈ V) (h : X ∈ compose_single L K) : ∀ v ∈ V, X *ᵥ v ∈ V :=
  show X ∈ E.mod_three_cancellation_stabilizer.compatible_embedding_structure (V : Set _) V from central_element_in_submodule_if_generators k h
theorem annihilated_vector_in_span_of_ad_images {D : data_bundle_almost_complex_lattice_automorphic} {U : nat_le_mul_class D.n} {y : vec_2 D.n K} (h : ∀ t ∈ U, ad D.L K (p_adic_val K t) *ᵥ y = 0) :
    y ∈ Submodule.span K (p_adic_val K '' (D.exists_commute U : Set _)) := span_rational_characterization.2 fun φ => mem_iff_ad_zero.2 fun t u => by
  rw [← map_mulVec_rational_matrix]
  have := h t u
  rw [ad_commutes_with_cast] at this
  exact (congrArg (φ ∘ ·) this).trans (funext fun _ => φ.map_zero)
variable {J : vec_2 n ℝ} (left_kernel_of_one_minus_eps : J ∈ special_mu_set L)
include left_kernel_of_one_minus_eps
theorem existence_of_commuting_projection (h : top_divides_y0 L N = ⊤) : ∃ ε ∈ compose_single L K, ε * ε = ε ∧ LinearMap.range ε.mulVecLin = N := by
  letI := LT.left_right_mul L K; letI := LT.la L K
  haveI := LT.membership_implies_lie_property L K left_kernel_of_one_minus_eps
  let N' : LieIdeal K (vec_2 n K) := ⟨N, fun {x b} u => top_contains_X.1 h x b u⟩
  obtain ⟨M, c⟩ := exists_isCompl N'
  have c' : IsCompl N M.toSubmodule := LieSubmodule.isCompl_toSubmodule.2 c
  let f := N.subtype ∘ₗ N.linearProjOfIsCompl _ c'
  have f1 : ∀ x ∈ N, f x = x := fun x u => congrArg Subtype.val (Submodule.linearProjOfIsCompl_apply_left c' ⟨x, u⟩)
  have f2 : ∀ x ∈ M, f x = 0 := fun x u => congrArg Subtype.val (Submodule.linearProjOfIsCompl_apply_right c' ⟨x, u⟩)
  have l_fixes_vector_c : ∀ x, f x ∈ N := fun x => Subtype.prop _
  have e : ∀ z, LinearMap.toMatrix' f *ᵥ z = f z := LinearMap.toMatrix'_mulVec _
  refine ⟨LinearMap.toMatrix' f, mem_centralizer_iff_commute_eigenspace_valuation_conjugation.2 fun x => ext_iff_mulVec.2 fun z => ?_, ext_iff_mulVec.2 fun z => by
    rw [← mulVec_mulVec, e, e, f1 _ (l_fixes_vector_c z)], le_antisymm (fun _ ⟨z, w⟩ => ((e z).symm.trans w) ▸ l_fixes_vector_c z) fun z w => ⟨z, (e z).trans (f1 z w)⟩⟩
  obtain ⟨u, hu, v, boolean_component_weight, rfl⟩ := Submodule.mem_sup.1 (c'.sup_eq_top.ge (Submodule.mem_top (x := z)))
  rw [← mulVec_mulVec, ← mulVec_mulVec, e, e, mulVec_add, map_add, map_add, f1 u hu, f2 v boolean_component_weight, f1 _ (top_contains_X.1 h x u hu),
    f2 (ad L K x *ᵥ v) (M.lie_mem (x := x) boolean_component_weight), add_zero, add_zero]
theorem idempotent_times_element_is_scalar_multiple [IsAlgClosed K] (c : ε ∈ compose_single L K) (i : ε * ε = ε) (h : is_ad_invariant L (LinearMap.range ε.mulVecLin)) (u : X ∈ compose_single L K) :
    ∃ z : K, ε * X = z • ε := by
  have k : ∀ v ∈ LinearMap.range ε.mulVecLin, X.mulVecLin v ∈ LinearMap.range ε.mulVecLin := fun v w => (idempotent_range_iff_fixed i).2 (by
    rw [mulVecLin_apply, mulVec_mulVec, centralizer_elements_commute_under_action left_kernel_of_one_minus_eps c u, ← mulVec_mulVec, (idempotent_range_iff_fixed i).1 w])
  haveI := Submodule.nontrivial_iff_ne_bot.2 h.1.1
  obtain ⟨z, e⟩ := End.exists_eigenvalue (X.mulVecLin.restrict k)
  obtain ⟨v, e1, e2⟩ := e.exists_hasEigenvector
  have g_inverse_lipschitz : X *ᵥ v.1 = z • v.1 := congrArg Subtype.val (End.mem_eigenspace_iff.1 e1)
  have := stabilizer_forces_range_equality (V := LinearMap.range ε.mulVecLin ⊓ End.eigenspace X.mulVecLin z) c i h
    ((Submodule.ne_bot_iff _).2 ⟨v.1, ⟨v.2, End.mem_eigenspace_iff.2 g_inverse_lipschitz⟩, fun z => e2 (Subtype.ext z)⟩) inf_le_left fun x =>
      predicate_iff.2 fun b w => ⟨top_contains_X.1 h.1.2 _ b w.1, End.mem_eigenspace_iff.2 (by
        rw [mulVecLin_apply, ad_commutes_with_embed u, show X *ᵥ b = z • b from End.mem_eigenspace_iff.1 w.2, mulVec_smul])⟩
  refine ⟨z, ext_iff_mulVec.2 fun y => ?_⟩
  rw [centralizer_elements_commute_under_action left_kernel_of_one_minus_eps c u, ← mulVec_mulVec, smul_mulVec]
  exact End.mem_eigenspace_iff.1 (this.ge ⟨y, rfl⟩).2
theorem submodule_is_top_from_idempotent_invariance (h : ∀ ε ∈ compose_single L K, ε * ε = ε → is_ad_invariant L (LinearMap.range ε.mulVecLin) → ∀ x, ε *ᵥ x ∈ V) : V = ⊤ := by
  let N : is_symplectic_form n K := sSup {W | top_divides_y0 L W = ⊤ ∧ W ≤ V}
  have n1 : top_divides_y0 L N = ⊤ := top_contains_X.2 fun x => (sSup_le (a := N.comap (ad L K x).mulVecLin) fun W w b u =>
    (le_sSup w : W ≤ N) (top_contains_X.1 w.1 x b u))
  obtain ⟨ε, c, i, r⟩ := existence_of_commuting_projection left_kernel_of_one_minus_eps n1
  by_cases z : LinearMap.ker ε.mulVecLin = ⊥
  · exact top_le_iff.1 ((r.symm.trans (LinearMap.ker_eq_bot_iff_range_eq_top.1 z)).ge.trans (sSup_le fun _ w => w.2))
  obtain ⟨M, l, m⟩ := exists_minimal_le_of_wellFoundedLT (fun V : is_symplectic_form n K => V ≠ ⊥ ∧ top_divides_y0 L V = ⊤) _ ⟨z, top_contains_X.2 fun x b
    (u : ε *ᵥ b = 0) => show ε *ᵥ _ = 0 by rw [ad_commutes_with_embed c, u, mulVec_zero]⟩
  obtain ⟨ε', c', i', r'⟩ := existence_of_commuting_projection left_kernel_of_one_minus_eps m.1.2
  have : M ≤ N := le_sSup ⟨m.1.2, r' ▸ fun _ ⟨x, e⟩ => e ▸ h ε' c' i' (r' ▸ m) x⟩
  exact absurd (eq_bot_iff.2 fun x u => ((idempotent_range_iff_fixed i).1 (r.ge (this u))).symm.trans (l u)) m.1.1
omit left_kernel_of_one_minus_eps
open Polynomial in
theorem semisimple_adjoint_from_real_eigenvector {D : data_bundle_almost_complex_lattice_automorphic} {x : vec_2 D.n ℝ} (p : x ∈ special_mu_set D.L) {t : vec_2 D.n ℚ} (h : ad D.L ℝ x *ᵥ int_to_rat_coe t = 0) :
    End.IsSemisimple (toLinAlgEquiv' (ad D.L K (p_adic_val K t))) := by
  have z : minpoly ℚ (ad D.L ℚ t) ≠ 0 := minpoly.ne_zero (Algebra.IsIntegral.isIntegral _)
  obtain ⟨P, s, k, d⟩ : ∃ P : ℚ[X], Squarefree P ∧ ∃ k, minpoly ℚ (ad D.L ℚ t) ∣ P ^ k := by
    obtain ⟨P, k, s, -, d⟩ := exists_squarefree_dvd_pow_of_ne_zero z
    exact ⟨P, s, k, d⟩
  have c : ad D.L ℝ x * ad D.L ℝ (int_to_rat_coe t) = ad D.L ℝ (int_to_rat_coe t) * ad D.L ℝ x := sub_eq_zero.1 (by rw [← ad_antisymmetry_lie_algebra_adjoint_properties, h, ad_zero_simultaneous_diagonalization_lie])
  have e : aeval (ad D.L ℚ t) P = 0 := Matrix.map_injective (Rat.cast_injective (α := ℂ)) (transfer_structure_congruence.eigenvalue_polynomial_evaluation.ad_L_anticommutes_with p.2 (A := ad D.L ℝ (int_to_rat_coe t)) (by
      rw [mul_neg, neg_mul, ← mul_assoc, ad_transpose_anti_commute, neg_mul, mul_assoc, mul_assoc, mul_add, add_mul, mul_smul_comm, smul_mul_assoc,
        mul_one, one_mul, (Commute.pow_left c 2).eq]) fun μ v u => by
    have u' : (ad D.L ℚ t).map (Rat.cast : ℚ → ℂ) *ᵥ v = μ • v := by rw [← u, ad_real_commutes_with_coe]; rfl
    have e1 := transfer_structure_congruence.eigenvalue_polynomial_evaluation.ev u' (P ^ k)
    rw [(minpoly.dvd_iff.1 d :), Matrix.map_zero _ Rat.cast_zero, zero_mulVec, map_pow] at e1
    simp only [Matrix.map_zero _ Rat.cast_zero, zero_mulVec]
    rw [transfer_structure_congruence.eigenvalue_polynomial_evaluation.ev u' P]
    exact smul_eq_zero.2 ((smul_eq_zero.1 e1.symm).imp_left eq_zero_of_pow_eq_zero))
  refine End.isSemisimple_of_squarefree_aeval_eq_zero (p := P.map (algebraMap ℚ K))
    (PerfectField.separable_iff_squarefree.2 s).map.squarefree ?_
  rw [aeval_algHom_apply, aeval_map_algebraMap, ad_commutes_with_cast]
  have := aeval_algHom_apply (Algebra.ofId ℚ K).mapMatrix (ad D.L ℚ t) P
  rw [e, map_zero] at this
  exact (congrArg _ this).trans (map_zero _)
theorem span_of_commuting_semisimple_is_semisimple {E : Type} [AddCommGroup E] [Module K E] [FiniteDimensional K E] {S : Set (End K E)} (s : ∀ f ∈ S, f.IsSemisimple)
    (c : ∀ f ∈ S, ∀ g ∈ S, Commute f g) {f : End K E} (m : f ∈ Submodule.span K S) : f.IsSemisimple := by
  have c1 : ∀ f ∈ Submodule.span K S, ∀ g ∈ Submodule.span K S, Commute f g := fun f u g v =>
    Submodule.span_le (p := LinearMap.eqLocus (LinearMap.mulRight K g) (LinearMap.mulLeft K g)) |>.2 (fun f u =>
      Submodule.span_le (p := LinearMap.eqLocus (LinearMap.mulLeft K f) (LinearMap.mulRight K f)) |>.2 (c f u) v) u
  induction m using Submodule.span_induction with
  | mem f m => exact s f m
  | zero => exact End.isSemisimple_zero
  | add a b u v p q => exact p.add_of_commute (c1 a u b v) q
  | smul t a _ p => exact End.IsSemisimple_smul t p
theorem minpoly_separable_from_torus_condition {D : data_bundle_almost_complex_lattice_automorphic} {x : vec_2 D.n ℝ} {𝔱 : nat_le_mul_class D.n} (p : D.good_sequence_properties 𝔱 x) (c : D.exists_commute 𝔱 = 𝔱) {W : sq_matrix D.n K} (w : Lie.is_good_transform D.L W)
    {a : vec_2 D.n K} (m : W⁻¹ *ᵥ a ∈ Submodule.span K (p_adic_val K '' (𝔱 : Set _))) : (minpoly K (ad D.L K a)).Separable := by
  have i := mul_nonsing_inv W ((isUnit_iff_isUnit_det W).1 w.1)
  have s : End.IsSemisimple (toLinAlgEquiv' (ad D.L K (W⁻¹ *ᵥ a))) := by
    generalize W⁻¹ *ᵥ a = b at m
    have := Submodule.apply_mem_span_image_of_mem_span ((toLinAlgEquiv' : sq_matrix D.n K ≃ₐ[K] _).toLinearMap ∘ₗ ad_linear_map_simultaneous_diagonalization_lie D.L K) m
    refine span_of_commuting_semisimple_is_semisimple ?_ ?_ this
    · rintro _ ⟨_, ⟨t, u, rfl⟩, rfl⟩
      exact semisimple_adjoint_from_real_eigenvector (connectedComponentIn_subset _ _ p.1) (mem_span_iff_ad_zero.1 (c.symm ▸ coe_mem_real_span u : int_to_rat_coe t ∈ real_span_lie (D.exists_commute 𝔱)) x p.2.2)
    · rintro _ ⟨_, ⟨t, u, rfl⟩, rfl⟩ _ ⟨_, ⟨t', u', rfl⟩, rfl⟩
      have : Commute (ad D.L K (p_adic_val K t)) (ad D.L K (p_adic_val K t')) := sub_eq_zero.1 (by
        rw [← ad_antisymmetry_lie_algebra_adjoint_properties, ad_commutes_with_cast, matrix_rat_cast_vec_mul, mem_iff_ad_zero.1 (c.ge u') t u, ad_commutes_with_cast, ad_zero_simultaneous_diagonalization_lie, matrix_rat_cast_zero])
      exact this.map (toLinAlgEquiv' : sq_matrix D.n K ≃ₐ[K] _)
  have e := s.minpoly_squarefree
  rw [minpoly.algEquiv_eq] at e
  refine (PerfectField.separable_iff_squarefree.2 e).of_dvd (minpoly.dvd _ _ ?_)
  have : ad D.L K a = MulSemiringAction.toAlgHom K _ (ConjAct.toConjAct w.1.unit) (ad D.L K (W⁻¹ *ᵥ a)) := by
    rw [MulSemiringAction.toAlgHom_apply, ConjAct.units_smul_def, ConjAct.ofConjAct_toConjAct, coe_units_inv, IsUnit.unit_spec,
      ← parabolic_automorphism_structure.ad_linear_expansion w.2 i, mulVec_mulVec, i, one_mulVec]
  rw [this, Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]
end almost_complex_lattice_automorphic.E7
