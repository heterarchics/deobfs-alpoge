module
public import Proofs.local_galois_implications

@[expose] public section

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.height_bound_implications.Loc
open Polynomial entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions bounded_height_framework.height_bound_implications.Core

theorem witt_polynomial_rename_compat {γ ι ι' S : Type} [CommRing S] (c : γ → ℤ) (x : ι' → S) (e : ι → ι') :
    (mv_eval_with_integer_and_ring_vars c x).comp (MvPolynomial.rename (R := ℤ) (Sum.map (id : γ → γ) e)).toRingHom = mv_eval_with_integer_and_ring_vars c (x ∘ e) := by
  refine RingHom.ext fun P => ?_
  show MvPolynomial.eval₂ _ _ (MvPolynomial.rename _ P) = MvPolynomial.eval₂ _ _ P
  rw [MvPolynomial.eval₂_rename, Sum.elim_comp_map]
  rfl

theorem unit_implies_nonzero_constant_coeff {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] [Nontrivial S]
    {w : WittVector p S} (hw : IsUnit w) : w.coeff 0 ≠ 0 :=
  (hw.map (WittVector.constantCoeff (p := p) (R := S))).ne_zero

theorem unit_witt_vector_zero_coeff_unit {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] {w : WittVector p S} (hw : IsUnit w) :
    IsUnit (w.coeff 0) :=
  hw.map (WittVector.constantCoeff (p := p) (R := S))

theorem eval_mvar_polynomial_X_eq {γ ι S : Type} [CommRing S] (c : γ → ℤ) (x : ι → S) (v : ι) :
    mv_eval_with_integer_and_ring_vars c x (MvPolynomial.X (Sum.inr v)) = x v := by
  show MvPolynomial.eval₂ _ _ (MvPolynomial.X _) = _
  rw [MvPolynomial.eval₂_X]
  rfl

theorem local_existence_proposition : loc_prop_e := by
  intro h_delta_intro h_delta_bound_8 δ n
  obtain ⟨combined_param, hermitian_matrix_eq⟩ := h_delta_intro δ n
  refine ⟨combined_param, ?_⟩
  intro γ σ ν η ζ φ _ _ 𝒜 infinite_place_coefficient_data k M N f D' b c p _ Ω _ _ _ x r Q₀ R hn hW h_convolution_2 h_analytic_at_7 h_extra_45 hR1 valuation_compat group_convolution_form hD' hr
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) Ω).injective p
  set up := (MvPolynomial.rename (R := ℤ) (Sum.map (id : γ → γ) (sum_map_inl_x (σ := σ) (ν := ν) (ζ := ζ) (φ := φ) (δ := δ)))).toRingHom
  set x' : σ ⊕ ν → WittVector p Ω := x ∘ sum_map_inl_x
  have hcomp : (mv_eval_with_integer_and_ring_vars c x).comp up = mv_eval_with_integer_and_ring_vars c x' := witt_polynomial_rename_compat c x sum_map_inl_x
  have coefficients_realizable_as_mvpolynomials : ∀ (P : (MvPolynomial (γ ⊕ (σ ⊕ ν)) ℤ)[X]) (t : WittVector p Ω),
      (P.map up).eval₂ (mv_eval_with_integer_and_ring_vars c x) t = eval_mod_p c x' t P := by
    intro P t
    rw [eval₂_map, hcomp]
    rfl
  have h_extend_w : (extend_polynomial_system 𝒜 δ f).W = 𝒜.W.map up := rfl
  have h_substitution_eq : ∀ i, (extend_polynomial_system 𝒜 δ f).substitution_preserves_property i = (𝒜.substitution_preserves_property (f.getD 𝒜.inf) i).map up := fun _ => rfl
  have h_coeff_map : ∀ i, (extend_polynomial_system 𝒜 δ f).coefficient_true_branch i = (𝒜.coefficient_true_branch (f.getD 𝒜.inf) i).map up := fun _ => rfl
  have h_off_diag_eq : ∀ i, (extend_polynomial_system 𝒜 δ f).off_diagonal_block i = (𝒜.off_diagonal_block (f.getD 𝒜.inf) i).map up := fun _ => rfl
  have h_extend_poly_y : ∀ j, (extend_polynomial_system 𝒜 δ f).y j = (𝒜.y (f.getD 𝒜.inf) j).map up := fun _ => rfl
  have h_extend_be_eq : (extend_polynomial_system 𝒜 δ f).be = (𝒜.be (f.getD 𝒜.inf)).map up := rfl
  have rep_zero_witness : mv_eval_with_integer_and_ring_vars c x (extend_polynomial_system 𝒜 δ f).D = mv_eval_with_integer_and_ring_vars c x' 𝒜.D := by
    rw [← hcomp]
    rfl
  have h_mv_eval_eq : mv_eval_with_integer_and_ring_vars c x (extend_polynomial_system 𝒜 δ f).β = x (build_triple f (.inr (.inr 1))) := eval_mvar_polynomial_X_eq c x _
  have hunit : IsUnit (mv_eval_with_integer_and_ring_vars c x D') := WittVector.isUnit_of_coeff_zero_ne_zero _ hD'
  obtain ⟨h_dual_deriv_2, h_witt_eval_2, h_witt_result, h_unit_result⟩ := (h_analytic_at_7 (WittVector p Ω) (mv_eval_with_integer_and_ring_vars c x)).1 hunit
  have h_is_unit_4 : IsUnit (mv_eval_with_integer_and_ring_vars c x' 𝒜.D) := rep_zero_witness ▸ h_dual_deriv_2
  have roots : ∀ P : (WittVector p Ω)[X], P.Monic → P.Separable →
      ∃ Θ : Fin P.natDegree → WittVector p Ω, P = ∏ i, (X - C (Θ i)) ∧ Function.Injective Θ := by
    intro P hP hs
    obtain ⟨Θ, h, hinj⟩ := h_delta_bound_8 p Ω P hP hs.map
    exact ⟨Θ, h, fun i j hij => hinj (congrArg (fun w : WittVector p Ω => w.coeff 0) hij)⟩
  have h_mapped_monic_2 : ((extend_polynomial_system 𝒜 δ f).W.map (mv_eval_with_integer_and_ring_vars c x)).Monic := by
    rw [h_extend_w]
    exact (𝒜.monic.1.map up).map _
  have monic_substitution : ∀ i, (((extend_polynomial_system 𝒜 δ f).substitution_preserves_property i).map (mv_eval_with_integer_and_ring_vars c x)).Monic := by
    intro i
    rw [h_substitution_eq]
    exact ((𝒜.monic.2 _ i).map up).map _
  obtain ⟨Θ, hΘ, h_roots_2⟩ := roots _ h_mapped_monic_2 h_witt_result
  choose ρ hρ h_roots_3 using fun i => roots _ (monic_substitution i) (h_unit_result i)
  have nat_degree_preserved : ((extend_polynomial_system 𝒜 δ f).W.map (mv_eval_with_integer_and_ring_vars c x)).natDegree = 𝒜.W.natDegree := by
    rw [h_extend_w, (𝒜.monic.1.map up).natDegree_map, 𝒜.monic.1.natDegree_map]
  have h_degree_preserved : ∀ i, (((extend_polynomial_system 𝒜 δ f).substitution_preserves_property i).map (mv_eval_with_integer_and_ring_vars c x)).natDegree = (𝒜.substitution_preserves_property (f.getD 𝒜.inf) i).natDegree := by
    intro i
    rw [h_substitution_eq, ((𝒜.monic.2 _ i).map up).natDegree_map, (𝒜.monic.2 _ i).natDegree_map]
  have : Nonempty (Fin ((extend_polynomial_system 𝒜 δ f).W.map (mv_eval_with_integer_and_ring_vars c x)).natDegree) := ⟨⟨0, by rw [nat_degree_preserved]; exact hW⟩⟩
  have eval_mod_p_zero : ∀ a, eval_mod_p c x' (Θ a) 𝒜.W = 0 := by
    intro a
    have h0 : ((extend_polynomial_system 𝒜 δ f).W.map (mv_eval_with_integer_and_ring_vars c x)).eval (Θ a) = 0 := by
      rw [hΘ, eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ a) (by simp)
    rw [eval_map, h_extend_w, coefficients_realizable_as_mvpolynomials] at h0
    exact h0
  have hs : ∀ i a, ∃ s, ((extend_polynomial_system 𝒜 δ f).coefficient_true_branch i).eval₂ (mv_eval_with_integer_and_ring_vars c x) (Θ a) = ρ i s := by
    intro i a
    have h0 : (((extend_polynomial_system 𝒜 δ f).substitution_preserves_property i).map (mv_eval_with_integer_and_ring_vars c x)).eval (((extend_polynomial_system 𝒜 δ f).coefficient_true_branch i).eval₂ (mv_eval_with_integer_and_ring_vars c x) (Θ a)) = 0 := by
      rw [eval_map, h_substitution_eq, h_coeff_map, coefficients_realizable_as_mvpolynomials, coefficients_realizable_as_mvpolynomials]
      exact (h_extra_45 (WittVector p Ω) x' (Θ a) h_is_unit_4 (eval_mod_p_zero a)).2 _ i
    rw [hρ i, eval_prod, Finset.prod_eq_zero_iff] at h0
    obtain ⟨s, -, hs⟩ := h0
    exact ⟨s, by simpa [sub_eq_zero] using hs⟩
  choose s hs using hs
  let S : (extend_polynomial_system 𝒜 δ f).specialization_data_local_embedding_approximation (mv_eval_with_integer_and_ring_vars c x) (Fin ((extend_polynomial_system 𝒜 δ f).W.map (mv_eval_with_integer_and_ring_vars c x)).natDegree)
      (fun i => Fin (((extend_polynomial_system 𝒜 δ f).substitution_preserves_property i).map (mv_eval_with_integer_and_ring_vars c x)).natDegree) :=
    { Θ := Θ, ρ := ρ, s := s, inj := ⟨h_roots_2, h_roots_3⟩, complement_implies_zeta_complement := ⟨hΘ, hρ⟩, coefficient_true_branch := hs }
  obtain ⟨T, r', h_witt, h_theta_param, hr', hrange⟩ := ((h_analytic_at_7 (WittVector p Ω) (mv_eval_with_integer_and_ring_vars c x)).2 _ _ S).2 hunit
  obtain ⟨hTs, h_second_component_9, h_bound_68, w_matrix_bound, last_component_3⟩ := h_witt
  have h_r_le_r_prime : r' = r := funext fun a => (hunit.pow N).mul_left_cancel ((hr' a).trans (hr a).symm)
  have h_bound_57 : T.triple_from_pair ⊆ Set.range r := by
    rw [← h_r_le_r_prime, hrange]
  have h_coeff_zero_ne : T.vp.coeff 0 ≠ 0 := by
    rw [h_second_component_9]
    exact unit_implies_nonzero_constant_coeff h_witt_eval_2
  have hcard : ∀ i, Fintype.card (Fin (((extend_polynomial_system 𝒜 δ f).substitution_preserves_property i).map (mv_eval_with_integer_and_ring_vars c x)).natDegree) ≤ δ := by
    intro i
    rw [Fintype.card_fin, h_degree_preserved]
    exact h_convolution_2 i
  have log_bound : ∀ a, ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (fun l => x (.inl l)) Q₀ = (T.be a).coeff 0 ^ p ^ (n - 1) *
      ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (Sum.elim (fun j => WittVector.teichmuller p ((T.y j a).coeff 0))
        fun i => T.z i (T.s i a)) R := by
    intro a
    refine group_convolution_form Ω x' (Θ a) (fun j => (T.y j a).coeff 0) (fun i => T.z i (T.s i a)) ((T.be a).coeff 0)
      (unit_witt_vector_zero_coeff_unit h_is_unit_4) (fun j _ => by rw [eval_mod_p_zero a]) ?_ ?_ ?_
    · intro j
      have h := (last_component_3 a).2.2 j
      rw [rep_zero_witness, h_extend_poly_y, coefficients_realizable_as_mvpolynomials] at h
      rw [← WittVector.mul_coeff_zero]
      exact congrArg (fun w : WittVector p Ω => w.coeff 0) h
    · intro i
      have e : mv_eval_with_integer_and_ring_vars c x' 𝒜.D * T.z i (T.s i a) =
          eval_mod_p c x' (eval_mod_p c x' (Θ a) (𝒜.coefficient_true_branch (f.getD 𝒜.inf) i)) (𝒜.off_diagonal_block (f.getD 𝒜.inf) i) := by
        have h := (w_matrix_bound i (T.s i a)).2.2
        rw [rep_zero_witness] at h
        rw [h, hTs]
        show ((extend_polynomial_system 𝒜 δ f).off_diagonal_block i).eval₂ (mv_eval_with_integer_and_ring_vars c x) (ρ i (s i a)) = _
        rw [← hs i a, h_off_diag_eq, h_coeff_map, coefficients_realizable_as_mvpolynomials, coefficients_realizable_as_mvpolynomials]
      exact fun j _ => by rw [e]
    · have h := (last_component_3 a).2.1
      rw [rep_zero_witness, h_extend_be_eq, coefficients_realizable_as_mvpolynomials] at h
      rw [← WittVector.mul_coeff_zero]
      exact congrArg (fun w : WittVector p Ω => w.coeff 0) h
  obtain ⟨c₁, hc₁, hc₀⟩ := hermitian_matrix_eq p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) Ω infinite_place_coefficient_data k η ζ _ (Fin M) _ T r
    (ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (fun l => x (.inl l)) Q₀) R hn hcard h_theta_param h_coeff_zero_ne h_bound_57 hR1 valuation_compat log_bound
  obtain ⟨R', hR', rfl⟩ := Submodule.mem_map.1 hc₁
  refine ⟨R', hR', ?_⟩
  rw [hc₀, h_bound_68, h_mv_eval_eq]
  rfl

end bounded_height_framework.height_bound_implications.Loc
