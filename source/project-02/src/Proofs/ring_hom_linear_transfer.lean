module
public import Proofs.valuation_poly_annihilation

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.derivation_height_main.transitive_chain_implication

open Matrix

private theorem ring_hom_commutes_with_matrix_vec_mul_ultrafilter_companion_and_periodicity {S S' : Type} [CommRing S] [CommRing S'] [Algebra ℚ S] [Algebra ℚ S']
    {n : Type} [Fintype n] (f : S →+* S') (M : Matrix n n ℚ) (x : n → S) :
    (fun p => f ((M.map (algebraMap ℚ S) *ᵥ x) p)) = M.map (algebraMap ℚ S') *ᵥ fun p => f (x p) := by
  funext p
  have h : (M.map (algebraMap ℚ S)).map f = M.map (algebraMap ℚ S') := by
    ext a b
    exact RingHom.congr_fun (RingHom.ext_rat (f.comp (algebraMap ℚ S)) (algebraMap ℚ S')) (M a b)
  rw [RingHom.map_mulVec, h]
  rfl

private theorem transfer_linear_relation {E Ω N : Type} [Field E] [CharZero E] [Field Ω] [CharZero Ω] [Fintype N] [DecidableEq N] (σ : E ≃+* E)
    (s : Ω ≃+* Ω) (A : Matrix N N ℚ) (hA : IsUnit A) (V : Submodule Ω (N → Ω))
    (hV : ∀ v ∈ V, ∃ u ∈ V, (fun i => s (v i)) = (A.map (algebraMap ℚ Ω)).mulVec u) (R : Subalgebra ℚ Ω)
    (φ : R →ₐ[ℚ] E) {m : ℕ} (e : Fin m → N → Ω) (h_partition_block : Fin m → N) (h_intro_97 : ∀ t, e t ∈ V)
    (h_deformation : ∀ v ∈ V, v = ∑ t, v (h_partition_block t) • e t)
    (heR : ∀ t i, e t i ∈ R) (h_s_maps_to_r : ∀ t i, s (e t i) ∈ R)
    (phi_comp_i_eq_s : ∀ t i, φ ⟨s (e t i), h_s_maps_to_r t i⟩ = σ (φ ⟨e t i, heR t i⟩)) (t : Fin m) :
    ∃ c : Fin m → E, (fun i => σ (φ ⟨e t i, heR t i⟩)) =
      A.map (algebraMap ℚ E) *ᵥ ∑ t', c t' • fun i => φ ⟨e t' i, heR t' i⟩ := by
  have inv_mul_cancel_2 : (A⁻¹).map (algebraMap ℚ Ω) * A.map (algebraMap ℚ Ω) = 1 := by
    rw [← Matrix.map_mul, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det A).mp hA),
      Matrix.map_one _ (map_zero _) (map_one _)]
  obtain ⟨u, huV, transcendence_basis_implies_intermediate_field_generation⟩ := hV (e t) (h_intro_97 t)
  have hu : u = (A⁻¹).map (algebraMap ℚ Ω) *ᵥ fun i => s (e t i) := by
    rw [transcendence_basis_implies_intermediate_field_generation, Matrix.mulVec_mulVec, inv_mul_cancel_2, Matrix.one_mulVec]
  set unit_valuation_one_implies_isometry : N → R := (A⁻¹).map (algebraMap ℚ R) *ᵥ fun q => ⟨s (e t q), h_s_maps_to_r t q⟩
  have nonvanishing_on_closed_ball : ∀ p, (unit_valuation_one_implies_isometry p : Ω) = u p := by
    intro p
    rw [hu]
    exact congrFun (ring_hom_commutes_with_matrix_vec_mul_ultrafilter_companion_and_periodicity (R.val : R →+* Ω) A⁻¹ fun q => ⟨s (e t q), h_s_maps_to_r t q⟩) p
  set xR : N → R := ∑ t', unit_valuation_one_implies_isometry (h_partition_block t') • fun i => (⟨e t' i, heR t' i⟩ : R) with xr_def
  have hx : (fun p => (R.val : R →+* Ω) (xR p)) = u := by
    rw [h_deformation u huV]
    funext p
    simp only [xr_def, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul]
    exact Finset.sum_congr rfl fun x _ => by rw [← nonvanishing_on_closed_ball]; rfl
  have h_vec_eq : ∀ i, (⟨s (e t i), h_s_maps_to_r t i⟩ : R) = (A.map (algebraMap ℚ R) *ᵥ xR) i := by
    intro i
    apply Subtype.ext
    have h := congrFun (ring_hom_commutes_with_matrix_vec_mul_ultrafilter_companion_and_periodicity (R.val : R →+* Ω) A xR) i
    rw [hx, ← transcendence_basis_implies_intermediate_field_generation] at h
    exact h.symm
  refine ⟨fun t' => φ (unit_valuation_one_implies_isometry (h_partition_block t')), ?_⟩
  funext i
  rw [← phi_comp_i_eq_s, h_vec_eq i]
  have h := congrFun (ring_hom_commutes_with_matrix_vec_mul_ultrafilter_companion_and_periodicity (φ : R →+* E) A xR) i
  refine h.trans (congrArg (fun w => (A.map (algebraMap ℚ E) *ᵥ w) i) ?_)
  funext p
  simp only [xr_def, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul]
  rfl

theorem iterated_sigma_fixes_element {G : ℕ → ℕ} (h_applied_result_2 : matrix_eigenvector_invariance G) {E Ω N : Type} [Field E] [CharZero E] [IsAlgClosed E]
    [Field Ω] [CharZero Ω] [Fintype N] [DecidableEq N] (σ : E ≃+* E) (hσ : ∀ a, ∃ j : ℕ, j ≠ 0 ∧ (σ ^ j) a = a)
    (s : Ω ≃+* Ω) (A : Matrix N N ℚ) (hA : IsUnit A) (V : Submodule Ω (N → Ω))
    (hV : ∀ v ∈ V, ∃ u ∈ V, (fun i => s (v i)) = (A.map (algebraMap ℚ Ω)).mulVec u) (R : Subalgebra ℚ Ω)
    (φ : R →ₐ[ℚ] E) {m : ℕ} (e : Fin m → N → Ω) (h_partition_block : Fin m → N) (h_intro_97 : ∀ t, e t ∈ V)
    (h_height_bound_34 : ∀ t t', e t (h_partition_block t') = if t = t' then 1 else 0) (h_deformation : ∀ v ∈ V, v = ∑ t, v (h_partition_block t) • e t)
    (heR : ∀ t i, e t i ∈ R) (h_s_maps_to_r : ∀ t i, s (e t i) ∈ R)
    (phi_comp_i_eq_s : ∀ t i, φ ⟨s (e t i), h_s_maps_to_r t i⟩ = σ (φ ⟨e t i, heR t i⟩)) (t : Fin m) (i : N) :
    (σ ^ (G (Fintype.card N)).factorial) (φ ⟨e t i, heR t i⟩) = φ ⟨e t i, heR t i⟩ := by
  set f : Fin m → N → E := fun t i => φ ⟨e t i, heR t i⟩ with h_def_f
  choose c hc using transfer_linear_relation σ s A hA V hV R φ e h_partition_block h_intro_97 h_deformation heR h_s_maps_to_r phi_comp_i_eq_s
  have hT : ∀ v ∈ Submodule.span E (Set.range f), ∃ u ∈ Submodule.span E (Set.range f),
      (fun p => σ (v p)) = A.map (algebraMap ℚ E) *ᵥ u := by
    intro v frame_derivative_formula
    obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun E).mp frame_derivative_formula
    refine ⟨∑ k, σ (a k) • ∑ l, c k l • f l, Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _
      (Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self l))), ?_⟩
    rw [Matrix.mulVec_sum]
    funext p
    simp only [Matrix.mulVec_smul, ← hc, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul, h_def_f]
  have left_kernel_of_one_minus_eps := h_applied_result_2 E σ hσ N A hA _ hT (f t) (Submodule.subset_span (Set.mem_range_self t))
  obtain ⟨d, hd⟩ := (Submodule.mem_span_range_iff_exists_fun E).mp left_kernel_of_one_minus_eps
  have orthogonality_eq_2 : ∀ k l, f k (h_partition_block l) = if k = l then 1 else 0 := by
    intro k l
    have h : (⟨e k (h_partition_block l), heR k (h_partition_block l)⟩ : R) = if k = l then 1 else 0 := by
      apply Subtype.ext
      change e k (h_partition_block l) = _
      rw [h_height_bound_34 k l]
      split_ifs <;> rfl
    simp only [h_def_f, h]
    split_ifs <;> simp
  have hdl : ∀ l, d l = if t = l then 1 else 0 := by
    intro l
    have h := congrFun hd (h_partition_block l)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, orthogonality_eq_2, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
    rw [h]
    split_ifs <;> simp
  have h := congrFun hd i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hdl, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true] at h
  exact h.symm

end valuation_height_bounds_3.derivation_height_main.transitive_chain_implication
