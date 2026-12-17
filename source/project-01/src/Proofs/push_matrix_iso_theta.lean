import Proofs.abelian_variety_heights_2
import Proofs.linear_map_bilinear_extension
set_option autoImplicit false

noncomputable section
namespace theta_abelian_variety_heights.P
open CategoryTheory AlgebraicGeometry galois_stabilizer_arithmetic group_action_lifting.T ring_automorphism_lifting.K vanishing_ideal_cone_geometry generic_point_structure lattice_reindexing_linear_maps lattice_reindexing_linear_maps.finite_cover_structure Matrix

theorem linear_map_extension_bilinear_forms.linear_map_preserves_reduction (pushforward_lattice_stability_instance : theta_abelian_variety_heights.pushforward_lattice_stability) {K : intermediate_field_Q_abelian_variety_classification} [NumberField K] {A : bounded_height_framework_2.gaussian_theta_transformations.proper_integral_group_scheme K} {m : ℕ} {c : cover_data_theta_abelian_variety_heights A m} (s : extended_period_data c) (f : has_injective_code A) (hf : IsMonHom f) :
    push f 0 = 0 ∧ ∃ a : growth_bound_schwarz A.dim A.dim, matrix_equivalence_via_linear_map s.X.Ω s.X.Ω a ∧ ∀ b, push f (s.π b) = s.π (a b) := by
  have := s.reduction_map_nonvanishing_coefficient
  obtain ⟨add, -, -, N, hN⟩ := pushforward_lattice_stability_instance K A m c s f hf
  have z : push f 0 = 0 := left_eq_add.1 ((congrArg (push f) (add_zero 0)).symm.trans (add 0 0))
  have u : ∀ b, (affine_transform s.X.Ω (replace_form b), s.π b) ∈ s.u := fun b => (s.emb.subring_of_pairs.2 _ _).2 (s.and_of_pred b).symm
  obtain ⟨n, n0, hn⟩ := s.un.sc_iterate_predicate.ker.2
  obtain ⟨a, ha⟩ := linear_map_extension_bilinear_forms.ratio_in_field s.emb.tr.sg N n0 fun b o x e => by
    have := hN _ _ (u (n • b))
    rw [hn b o, z, ← e] at this
    exact linear_map_extension_bilinear_forms.linear_form_shift (s.emb.tr.ker.1 ((s.emb.subring_of_pairs.1 x).1 ((s.emb.base.ker.1 _).1 this)))
  refine ⟨z, a, ⟨N, ha⟩, fun b => sub_eq_zero.1 (s.emb.base.ker.2 _ ?_)⟩
  have := sub_mem (hN _ _ (u b)) (u (a b))
  rwa [Prod.mk_sub_mk, ha, sub_self] at this

theorem linear_map_extension_bilinear_forms.shear_map {g : ℕ} {L : AddSubgroup (pair_of_rational_vectors (Fin g))} {φ : Fin 8 → growth_bound_schwarz (8 * g) g} (h : bounded_height_framework_2.gaussian_theta_transformations.Dual.dual_lattice_condition L φ) {b : pair_of_rational_vectors (Fin (8 * g))} {a : pair_of_rational_vectors (Fin g)}
    (k : ∀ q, φ q b = (Pi.single 4 a : Fin 8 → pair_of_rational_vectors (Fin g)) q) (m : b ∈ growth_condition_transcendence_degree_bounds_6 _) : a ∈ L := by
  obtain ⟨t, ht⟩ := h
  have := ((ht b).1 m 0).2
  have z : ∀ j : Fin 4, φ (j.castAdd 4) b = 0 := fun j => (k _).trans (Pi.single_eq_of_ne (M := fun _ : Fin 8 => pair_of_rational_vectors (Fin g)) (i := 4) (i' := j.castAdd 4) (Fin.ne_of_val_ne j.2.ne) a)
  have w : φ (Fin.natAdd 4 (0 : Fin 4)) b = a := (k 4).trans (by rw [Pi.single_eq_same])
  simpa only [z, w, smul_zero, Finset.sum_const_zero, sub_zero] using this
theorem linear_map_extension_bilinear_forms.index_type_constructor {g h : ℕ} {G : Type} [AddCommGroup G] {Ω : Matrix (Fin g) (Fin g) ℂ} {W : Matrix (Fin h) (Fin h) ℂ} (o : symmetric_positive_definite_imaginary Ω) (o' : symmetric_positive_definite_imaginary W) {φ : Fin 8 → growth_bound_schwarz h g} {l : ℕ}
    (iso : structure_sigma_decomposition_and_lattice W Ω φ l) (on : ∀ x : Fin 8 → pair_of_rational_vectors (Fin g), ∃ a, ∀ i, φ i a = x i) {π : pair_of_rational_vectors (Fin g) →+ G} (low : ∀ a, (∀ i, π (φ i a) = 0) → a ∈ growth_condition_transcendence_degree_bounds_6 (Fin h))
    (up : ∀ a ∈ growth_condition_transcendence_degree_bounds_6 (Fin h), ∀ i, π (l • φ i a) = 0) : ∃ ψ : Fin 8 → growth_bound_schwarz g h, (∀ i k a, φ k (ψ i a) = (Pi.single i a : Fin 8 → pair_of_rational_vectors (Fin g)) k) ∧
      (∀ i, (matrix_equivalence_via_linear_map Ω W (ψ i) ∧ ∀ a, π a = 0 → ψ i a ∈ growth_condition_transcendence_degree_bounds_6 (Fin h)) ∧ good_intermediate_field Ω W 1 (ψ i)) ∧ (∀ b, b = ∑ i, ψ i (φ i b)) ∧ (∀ C y, good_intermediate_field W W C y → good_intermediate_field Ω W C (y ∘ₗ ψ 4)) ∧
      ∀ i (a : growth_bound_schwarz g g), matrix_equivalence_via_linear_map Ω Ω a → (∀ b, π b = 0 → π (a b) = 0) → ∃ y : growth_bound_schwarz h h, matrix_equivalence_via_linear_map W W y ∧ (∀ b ∈ growth_condition_transcendence_degree_bounds_6 (Fin h), y b ∈ growth_condition_transcendence_degree_bounds_6 (Fin h)) ∧ y ∘ₗ ψ 4 = l • (ψ i ∘ₗ a) := by
  obtain ⟨ψ, k, sum_is_type_fn, li⟩ := linear_map_extension_bilinear_forms.inv_2 o o' iso on
  have la : ∀ i a, π a = 0 → ψ i a ∈ growth_condition_transcendence_degree_bounds_6 (Fin h) := fun i a z => low _ fun q => by
    rw [k]
    obtain rfl | n := eq_or_ne q i
    · rwa [Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne n, map_zero]
  refine ⟨ψ, k, fun i => ⟨⟨(li i).1, la i⟩, ?_⟩, sum_is_type_fn, fun C y => linear_map_extension_bilinear_forms.bounded_cover_monotone o o' (li 4).1 (li 4).2, fun i a p e =>
    ⟨ψ i ∘ₗ a ∘ₗ (l • φ 4), linear_map_extension_bilinear_forms.composition_linear_map_extension_bilinear_forms o o' l (li i).1 p (iso.lin 4), fun b q => la i (a (l • φ 4 b)) (e _ (up b q 4)), LinearMap.ext fun b => ?_⟩⟩
  · have := linear_map_extension_bilinear_forms.bounded_cover_monotone o o' (li i).1 (li i).2 (linear_map_extension_bilinear_forms.one_2 o')
    rwa [LinearMap.id_comp] at this
  · simp only [LinearMap.comp_apply, LinearMap.smul_apply, k, Pi.single_eq_same, map_nsmul]

theorem eigenvector_derivation (pushforward_lattice_stability_instance : theta_abelian_variety_heights.pushforward_lattice_stability) : theta_abelian_variety_heights.morphism_compatibility_theta_abelian_variety_heights := by
  intro K _ A m c s
  have := s.reduction_map_nonvanishing_coefficient
  obtain ⟨ψ, k, h1, h2, h3, h4⟩ := linear_map_extension_bilinear_forms.index_type_constructor s.emb.tr.sg s.un.sg s.un.iso s.un.mvpoly_eq_sum_monomials_from_support s.un.low s.un.up
  refine ⟨ψ, h1, h2, fun a q => AddMonoidHom.mem_ker.1 (linear_map_extension_bilinear_forms.shear_map s.shear_map (fun r => k 4 r a) q), h3, fun f i hf => ?_⟩
  obtain ⟨z, a, l, e⟩ := linear_map_extension_bilinear_forms.linear_map_preserves_reduction pushforward_lattice_stability_instance s f hf
  obtain ⟨y, hy⟩ := h4 i a l fun b q => (e b).symm.trans ((congrArg (push f) q).trans z)
  exact ⟨a, y, l, e, hy⟩
end theta_abelian_variety_heights.P
