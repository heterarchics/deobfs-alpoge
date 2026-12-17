import Proofs.theta_abelian_heights
set_option autoImplicit false

noncomputable section
namespace theta_abelian_variety_heights.P.linear_map_extension_bilinear_forms
open galois_stabilizer_arithmetic group_action_lifting.T ring_automorphism_lifting.K vanishing_ideal_cone_geometry generic_point_structure lattice_reindexing_linear_maps lattice_reindexing_linear_maps.finite_cover_structure Matrix Module
variable {g h : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {W : Matrix (Fin h) (Fin h) ℂ}
theorem real_linear_map_extensionality {Z : Type} [AddCommGroup Z] [Module ℝ Z] {f f' : V (Fin g) →ₗ[ℝ] Z} (e : ∀ a, f (replace_form a) = f' (replace_form a)) : f = f' :=
  LinearMap.ext (lattice_spans_V (p := fun x => f x = f' x) (by rw [map_zero, map_zero]) (fun x y a b => by rw [map_add, map_add, a, b]) fun t a => by rw [map_smul, map_smul, e])
theorem rational_linear_map_extensionality {Z : Type} [AddCommGroup Z] [Module ℚ Z] {f f' : pair_of_rational_vectors (Fin g) →ₗ[ℚ] Z} {m : ℕ} (m0 : m ≠ 0) (e : ∀ a ∈ growth_condition_transcendence_degree_bounds_6 (Fin g), f (m • a) = f' (m • a)) : f = f' := by
  have e' : ∀ a ∈ growth_condition_transcendence_degree_bounds_6 (Fin g), f a = f' a := fun a q => smul_right_injective Z (Nat.cast_ne_zero (R := ℚ).2 m0) (by
    simpa only [map_nsmul, Nat.cast_smul_eq_nsmul] using e a q)
  have u : ∀ i : Fin g, Pi.single i (1 : ℚ) ∈ AddSubgroup.pi Set.univ fun _ : Fin g => AddSubgroup.zmultiples (1 : ℚ) := fun i k _ => by
    rw [Pi.single_apply]
    split_ifs
    exacts [AddSubgroup.mem_zmultiples 1, (AddSubgroup.zmultiples (1 : ℚ)).zero_mem]
  exact LinearMap.prod_ext (LinearMap.pi_ext' fun i => LinearMap.ext_ring (e' (Pi.single i 1, 0) (AddSubgroup.mem_prod.2 ⟨u i, AddSubgroup.zero_mem _⟩)))
    (LinearMap.pi_ext' fun i => LinearMap.ext_ring (e' (0, Pi.single i 1) (AddSubgroup.mem_prod.2 ⟨AddSubgroup.zero_mem _, u i⟩)))
def symmetric_bilinear_form (g : ℕ) : V (Fin g) →ₗ[ℝ] V (Fin g) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ sym (fun _ _ _ => by simp [sym]; ring) (fun _ _ _ => by simp [sym]; ring) (fun _ _ _ => by simp [sym]; ring) fun _ _ _ => by simp [sym]; ring
theorem one_2 (hW : symmetric_positive_definite_imaginary W) : good_intermediate_field W W 1 .id := by
  obtain ⟨P, J, j, t⟩ := hermitian_structure_exists hW
  refine ⟨1, fun a => (one_mulVec _).symm, fun a a' b b' _ p q => ?_⟩
  rw [one_mulVec, ← t.p, ← t.p] at p q
  rw [P.injective p, P.injective q, Nat.cast_one, one_mul]
theorem bounded_cover_monotone (sym_implies : symmetric_positive_definite_imaginary Ω) (hW : symmetric_positive_definite_imaginary W) {ψ : pair_of_rational_vectors (Fin g) →ₗ[ℚ] pair_of_rational_vectors (Fin h)} (l : matrix_equivalence_via_linear_map Ω W ψ) (i : ∀ a b, cross_term_matrix (ψ a) (ψ b) = cross_term_matrix a b) {C : ℕ} {y : pair_of_rational_vectors (Fin h) →ₗ[ℚ] pair_of_rational_vectors (Fin h)}
    (s : good_intermediate_field W W C y) : good_intermediate_field Ω W C (y ∘ₗ ψ) := by
  obtain ⟨P, J, j, t⟩ := hermitian_structure_exists sym_implies
  obtain ⟨P', J', j', t'⟩ := hermitian_structure_exists hW
  obtain ⟨N, hN⟩ := l
  obtain ⟨M, hM, s⟩ := s
  obtain ⟨ψ', e, -⟩ := extend_lattice_hom ψ
  have e1 : ∀ x, affine_transform W (ψ' x) = N *ᵥ affine_transform Ω x := fun x => by
    rw [← t.p, ← t'.p]
    exact LinearMap.congr_fun (real_linear_map_extensionality (f := P'.toLinearMap ∘ₗ ψ') (f' := N.mulVecLin.restrictScalars ℝ ∘ₗ P.toLinearMap) fun a =>
      show P' (ψ' (replace_form a)) = N *ᵥ P (replace_form a) by rw [e, t.p, t'.p, hN]) x
  have e2 : ∀ x z, sym (ψ' x) (ψ' z) = sym x z := fun x z => LinearMap.congr_fun₂ (real_linear_map_extensionality (f := (symmetric_bilinear_form h).compl₁₂ ψ' ψ') (f' := symmetric_bilinear_form g) fun a => real_linear_map_extensionality fun b =>
    show sym (ψ' (replace_form a)) (ψ' (replace_form b)) = sym (replace_form a) (replace_form b) by rw [e, e, sym_eq_inner_product, sym_eq_inner_product, i]) x z
  refine ⟨M * N, fun a => by rw [LinearMap.comp_apply, hM, hN, mulVec_mulVec], fun a a' b b' o p q => ?_⟩
  rw [← e2 a' a]
  exact s _ _ b b' (by rw [e1, e1, o, mulVec_smul]) (by rw [e1, p, mulVec_mulVec]) (by rw [e1, q, mulVec_mulVec])
theorem inv_2 {ι : Type} [Fintype ι] [DecidableEq ι] (sym_implies : symmetric_positive_definite_imaginary Ω) (hW : symmetric_positive_definite_imaginary W) {φ : ι → pair_of_rational_vectors (Fin h) →ₗ[ℚ] pair_of_rational_vectors (Fin g)} {l : ℕ} (iso : structure_sigma_decomposition_and_lattice W Ω φ l) (on : ∀ x : ι → pair_of_rational_vectors (Fin g), ∃ a, ∀ i, φ i a = x i) :
    ∃ ψ : ι → pair_of_rational_vectors (Fin g) →ₗ[ℚ] pair_of_rational_vectors (Fin h), (∀ i k a, φ k (ψ i a) = (Pi.single i a : ι → pair_of_rational_vectors (Fin g)) k) ∧ (∀ b, b = ∑ i, ψ i (φ i b)) ∧
      ∀ i, matrix_equivalence_via_linear_map Ω W (ψ i) ∧ ∀ a b, cross_term_matrix (ψ i a) (ψ i b) = cross_term_matrix a b := by
  obtain ⟨P, J, j, t⟩ := hermitian_structure_exists sym_implies
  obtain ⟨P', J', j', t'⟩ := hermitian_structure_exists hW
  have inj : Function.Injective (LinearMap.pi φ) := (injective_iff_map_eq_zero _).2 fun a z => by
    have u : ∀ b, cross_term_matrix a b = 0 := fun b => (iso.sum a b).symm.trans (Finset.sum_eq_zero fun i _ => by rw [show φ i a = 0 from congrFun z i]; simp [cross_term_matrix])
    exact Prod.ext (dotProduct_self_eq_zero.1 (by simpa [cross_term_matrix] using u (0, a.1))) (dotProduct_self_eq_zero.1 (by simpa [cross_term_matrix] using u (a.2, 0)))
  obtain ⟨E, hE⟩ : ∃ E : pair_of_rational_vectors (Fin h) ≃ₗ[ℚ] (ι → pair_of_rational_vectors (Fin g)), ∀ a i, E a i = φ i a :=
    ⟨.ofBijective (LinearMap.pi φ) ⟨inj, fun x => (on x).imp fun _ => funext⟩, fun _ _ => rfl⟩
  obtain ⟨ψ, hψ⟩ : ∃ ψ : ι → pair_of_rational_vectors (Fin g) →ₗ[ℚ] pair_of_rational_vectors (Fin h), ∀ i a, E (ψ i a) = Pi.single i a :=
    ⟨fun i => E.symm.toLinearMap ∘ₗ LinearMap.single ℚ (fun _ => pair_of_rational_vectors (Fin g)) i, fun i a => E.apply_symm_apply _⟩
  have k : ∀ i k a, φ k (ψ i a) = (Pi.single i a : ι → pair_of_rational_vectors (Fin g)) k := fun i k a => by rw [← hE, hψ]
  refine ⟨ψ, k, fun b => E.injective ?_, fun i => ⟨(t.linear_map_preserves_reduction t').2 fun r a => E.injective (funext fun q => ?_), fun a b => ?_⟩⟩
  · simp only [map_sum, hψ, ← hE, Finset.univ_sum_single]
  · rw [hE, hE, (t'.linear_map_preserves_reduction t).1 (iso.lin q), k, k]
    exact (Pi.apply_single (fun _ => j r) (fun _ => map_zero _) i a q).symm
  · rw [← iso.sum, Finset.sum_eq_single i (fun q _ n => by rw [k, k, Pi.single_eq_of_ne n, Pi.single_eq_of_ne n]; simp [cross_term_matrix]) (by simp), k, k, Pi.single_eq_same, Pi.single_eq_same]
theorem composition_linear_map_extension_bilinear_forms {ψ : pair_of_rational_vectors (Fin g) →ₗ[ℚ] pair_of_rational_vectors (Fin h)} {a : pair_of_rational_vectors (Fin g) →ₗ[ℚ] pair_of_rational_vectors (Fin g)} {φ : pair_of_rational_vectors (Fin h) →ₗ[ℚ] pair_of_rational_vectors (Fin g)} (sym_implies : symmetric_positive_definite_imaginary Ω) (hW : symmetric_positive_definite_imaginary W) (l : ℕ)
    (p : matrix_equivalence_via_linear_map Ω W ψ) (q : matrix_equivalence_via_linear_map Ω Ω a) (r : matrix_equivalence_via_linear_map W Ω φ) : matrix_equivalence_via_linear_map W W (ψ ∘ₗ a ∘ₗ (l • φ)) := by
  obtain ⟨P, J, j, t⟩ := hermitian_structure_exists sym_implies
  obtain ⟨P', J', j', t'⟩ := hermitian_structure_exists hW
  refine (t'.linear_map_preserves_reduction t').2 fun s b => ?_
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, map_nsmul, (t'.linear_map_preserves_reduction t).1 r, (t.linear_map_preserves_reduction t).1 q, (t.linear_map_preserves_reduction t').1 p]
theorem ratio_in_field (sym_implies : symmetric_positive_definite_imaginary Ω) (N : Matrix (Fin g) (Fin g) ℂ) {m : ℕ} (m0 : m ≠ 0) (e : ∀ b ∈ growth_condition_transcendence_degree_bounds_6 (Fin g), ∀ x, affine_transform Ω x = N *ᵥ affine_transform Ω (replace_form (m • b)) → ∃ c, x = replace_form c) :
    ∃ a : pair_of_rational_vectors (Fin g) →ₗ[ℚ] pair_of_rational_vectors (Fin g), ∀ b, affine_transform Ω (replace_form (a b)) = N *ᵥ affine_transform Ω (replace_form b) := by
  obtain ⟨P, J, j, t⟩ := hermitian_structure_exists sym_implies
  obtain ⟨r, hr⟩ := (Algebra.linearMap ℚ ℝ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (algebraMap ℚ ℝ).injective)
  have r1 : r 1 = 1 := by simpa using LinearMap.congr_fun hr 1
  obtain ⟨T, hT⟩ : ∃ T : pair_of_rational_vectors (Fin g) →ₗ[ℚ] V (Fin g), ∀ b, affine_transform Ω (T b) = N *ᵥ affine_transform Ω (replace_form b) :=
    ⟨(P.symm.toLinearMap ∘ₗ N.mulVecLin.restrictScalars ℝ ∘ₗ P.toLinearMap).restrictScalars ℚ ∘ₗ to_rat_linear_map, fun b => by
      rw [← t.p, ← t.p]
      exact P.apply_symm_apply _⟩
  have q : to_rat_linear_map ∘ₗ linear_map_prod_comp r ∘ₗ T = T := rational_linear_map_extensionality m0 fun b o => by
    obtain ⟨c, u⟩ := e b o _ (hT _)
    have := coordinate_smul_lattice r 1 c
    rw [one_smul, r1, one_smul] at this
    rw [LinearMap.comp_apply, LinearMap.comp_apply, u, this]
    rfl
  exact ⟨linear_map_prod_comp r ∘ₗ T, fun b => (congrArg (affine_transform Ω) (LinearMap.congr_fun q b)).trans (hT b)⟩
theorem linear_form_shift {x : V (Fin g)} (m : x ∈ fiber_structure g) : ∃ c, x = replace_form c := by
  have : fiber_structure g ≤ (to_rat_linear_map (n := Fin g)).toAddMonoidHom.range := (AddSubgroup.closure_le _).2 (Set.range_subset_iff.2 fun z =>
    ⟨(fun i => z.1 i, fun i => z.2 i), Prod.ext (funext fun i => Rat.cast_intCast (z.1 i)) (funext fun i => Rat.cast_intCast (z.2 i))⟩)
  exact (this m).imp fun _ => Eq.symm
end theta_abelian_variety_heights.P.linear_map_extension_bilinear_forms
