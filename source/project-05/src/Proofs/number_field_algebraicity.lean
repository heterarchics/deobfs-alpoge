module
public import Proofs.derivation_restriction
public import Proofs.commuting_dual_derivations
public import Proofs.power_series_root_sep
public import Proofs.transcendence_power_series_independence

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main
open NumberField Height Module MvPolynomial derivations_and_power_series_independence

theorem gluing_data_structure_derivation_height_main.number_field_algebraicity_result (h_option_equiv_eq : commuting_derivations_kernel_condition)
    {g : ℕ} {k : Type} [Field k] [NumberField k] {θ : k} {r : ℕ} {w_type : Type}
    {ρ : w_type → MvPolynomial (Fin (r + 1)) k} (ω : gluing_data_structure_derivation_height_main ρ) (hω : ω.ring_like_structure_on_relation)
    (hD : derivations_and_power_series_independence.bounded_complexity_condition_derivation_height_main g θ _ ω.trivial_index_instantiation)
    {F : Type} [Field F] [NumberField F] [Algebra k F] (z : Fin (r + 1) → F) (o : Fin (r + 1))
    (h_cross_block : z o = 1) (hΛ : ω.Λ o = ∅) {ι : Type} [Fintype ι] (T : Finset ι)
    (poly_ring : ι → MvPolynomial ι ℤ) (x : ι → F) (hx : bounded_height_framework.V.algebraic_independence_bounding.jacobian_nondegeneracy_algebraic_independence_bounding T poly_ring x) (m : ℕ)
    (hm : ∀ i ∉ T, bounded_height_framework.V.algebraic_independence_bounding.bounded_height_number_field_structure m (poly_ring i)) (hcard : Fintype.card ι ≤ m) (hgm : g ≤ m)
    (witt_index_inr_inr_inr_inl : Fin (r + 1) → ι) (n_dim : ι) (hxc : ∀ l, x (witt_index_inr_inr_inr_inl l) = z l) (linear_term_eq : x n_dim = algebraMap k F θ)
    (hcov : ∀ i, i = n_dim ∨ ∃ l, i = witt_index_inr_inr_inr_inl l)
    (w : ι → MvPowerSeries T F) (hw0 : ∀ l, MvPowerSeries.constantCoeff (w l) = x l)
    (h_w_mem_t : ∀ t : T, w t = algebraMap F (MvPowerSeries T F) (x t) + MvPowerSeries.X t)
    (hw : ∀ i ∉ T, aeval w (poly_ring i) = 0) (wt_eq_prod_formula : w n_dim = algebraMap F (MvPowerSeries T F) (x n_dim))
    (Z : number_field_data_structure_derivations_and_power_series_independence k r) (e : Z.K →ₐ[k] FractionRing (MvPowerSeries T F)) (ν : Fin Z.n ≃ T)
    (h_ev_and_height_bound : Z.o = o) (h_e_on_witt_generators : ∀ l, e (Z.ξ l) = algebraMap _ _ (w (witt_index_inr_inr_inr_inl l)))
    (h_z_eq_eval : ∀ (s : Fin Z.n) (y : Z.K) (Y : MvPowerSeries T F), e y = algebraMap _ _ Y →
      e (Z.D s y) = algebraMap _ _ (MvPowerSeries.pderiv (ν s) Y))
    (rho_negative : ∀ i, aeval Z.ξ (ρ i) = 0) (I₀ : Fin Z.n → Fin ω.g)
    (hI₀ : Z.cross_product_symmetry (fun a i => Z.submodule_x ω.trivial_index_instantiation a (Z.D i)) I₀ ≠ 0)
    (hnew : ∀ h : MvPolynomial ι ℤ, bounded_height_framework.V.algebraic_independence_bounding.bounded_height_number_field_structure (algebraic_independence_bounding.tower_double_exponential_extension_existence_and_growth_bounds m) h →
      aeval (fun i => algebraMap _ (FractionRing (MvPowerSeries T F)) (w i)) h ≠ 0 →
        aeval x h ≠ 0)
    (hnot : ¬ (∀ l, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range fun I =>
      Z.cross_product_symmetry (fun a i => Z.submodule_x ω.trivial_index_instantiation a (Z.D i)) I / Z.cross_product_symmetry (fun a i => Z.submodule_x ω.trivial_index_instantiation a (Z.D i)) I₀))
        (Z.ξ l))) :
    ω.schneider_transcendence_height fun l => algebraMap F (AlgebraicClosure F) (z l) := by
  classical
  have hinj : Function.Injective
      (algebraMap (MvPowerSeries T F) (FractionRing (MvPowerSeries T F))) :=
    IsFractionRing.injective _ _
  have he : Function.Injective e := (e : Z.K →+* FractionRing (MvPowerSeries T F)).injective
  have morphism_evaluation_at_points : ω.base_point_condition Z.o Z.ξ := ⟨by rw [h_ev_and_height_bound]; exact hΛ, Z.one, rho_negative⟩
  have hnot' : ¬ ∀ l, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range (Z.ratio_def ω.trivial_index_instantiation I₀))) (Z.ξ l) :=
    hnot
  obtain ⟨c, d, R, C, hd, hμK, existence_of_differentiable_determinant_function, height_one_integral_cond⟩ :=
    existence_of_commuting_dual_derivations (ω := ω.trivial_index_instantiation) (Z := Z) h_option_equiv_eq (ω.derivation_commutator_identity_derivation_height_main hω Z morphism_evaluation_at_points) I₀ hI₀ hnot'
  have group_convolution_form := e_D_commutes_pderiv ω.trivial_index_instantiation o Z T w witt_index_inr_inr_inr_inl e h_ev_and_height_bound h_e_on_witt_generators ν h_z_eq_eval
  have hf₀ : jacobian_determinant_derivations_and_power_series_independence ω.trivial_index_instantiation o w witt_index_inr_inr_inr_inl ν I₀ ≠ 0 := by
    intro h
    apply hI₀
    apply he
    rw [e_commutes_derivations_and_power_series_independence_2 ω.trivial_index_instantiation o Z T w witt_index_inr_inr_inr_inl e h_ev_and_height_bound h_e_on_witt_generators ν h_z_eq_eval, h, map_zero, map_zero]
  have h₀ := constant_coeff_nonzero_derivations_and_power_series_independence ω.trivial_index_instantiation hD o T poly_ring x hx m hm hcard hgm witt_index_inr_inr_inr_inl n_dim linear_term_eq w hw0
    h_w_mem_t hw wt_eq_prod_formula hnew ν I₀ hf₀
  have h_ratio_in_oval := fun I => e_commutes_derivations_and_power_series_independence_3 ω.trivial_index_instantiation o Z T w witt_index_inr_inr_inr_inl e h_ev_and_height_bound h_e_on_witt_generators ν h_z_eq_eval I₀ I h₀
  have hμ0 : (Matrix.of fun i j =>
      MvPowerSeries.pderiv (ν (C (.inl j))) (jacobian_ratio ω.trivial_index_instantiation o w witt_index_inr_inr_inr_inl ν I₀ (R i))).det ≠ 0 := by
    intro h
    apply hμK
    apply he
    rw [map_zero, AlgHom.map_det]
    have hM : e.mapMatrix (Matrix.of fun i j => Z.D (C (.inl j)) (Z.ratio_def ω.trivial_index_instantiation I₀ (R i))) =
        (algebraMap (MvPowerSeries T F) (FractionRing (MvPowerSeries T F))).mapMatrix
          (Matrix.of fun i j =>
            MvPowerSeries.pderiv (ν (C (.inl j))) (jacobian_ratio ω.trivial_index_instantiation o w witt_index_inr_inr_inr_inl ν I₀ (R i))) := by
      ext i j
      exact h_z_eq_eval _ _ _ (h_ratio_in_oval _)
    rw [hM, ← RingHom.map_det, h, map_zero]
  have hμ := jacobian_det_constant_coeff_nonzero ω.trivial_index_instantiation hD o T poly_ring x hx m hm hcard hgm witt_index_inr_inr_inr_inl n_dim
    linear_term_eq w hw0 h_w_mem_t hw wt_eq_prod_formula hnew ν I₀ h₀ R (fun j => ν (C (.inl j))) hμ0
  obtain ⟨P, V, param_bound_2, hcU, hV, h_integrality_prop, v_dvd_p⟩ :=
    existence_of_dual_derivations_derivations_and_power_series_independence ω.trivial_index_instantiation o Z T poly_ring x hx w hw0 h_w_mem_t hw witt_index_inr_inr_inr_inl e ν h_z_eq_eval I₀ group_convolution_form h_ratio_in_oval h₀ R C existence_of_differentiable_determinant_function hμ
  obtain ⟨hcomm, hconst⟩ := height_one_integral_cond P V h_integrality_prop v_dvd_p
  have h_deg := commuting_derivations_symmetry Z T w witt_index_inr_inr_inr_inl e h_e_on_witt_generators n_dim hcov x h_w_mem_t wt_eq_prod_formula V param_bound_2 hV hcomm
  let U : Fin d → Derivation F (MvPowerSeries T F) (MvPowerSeries T F) :=
    fun j => ∑ t, param_bound_2 j t • MvPowerSeries.pderiv t
  have hU (j : Fin d) (f : MvPowerSeries T F) : U j f = ∑ t, param_bound_2 j t * MvPowerSeries.pderiv t f := by
    simp [U]
  have hUc : ∀ i j f, U i (U j f) = U j (U i f) := pderiv_operators_commute_under_symmetry param_bound_2 h_deg
  let ε : MvPowerSeries T F →ₐ[F] AlgebraicClosure F :=
    { (algebraMap F (AlgebraicClosure F)).comp MvPowerSeries.constantCoeff with
      commutes' := fun a => by simp [MvPowerSeries.algebraMap_apply] }
  obtain ⟨Φ, phi_zero, phi_in_coset⟩ := existence_of_formal_power_series_solution U hUc ε
  have h_pow_le_2 : ∀ i j, ∑ t, param_bound_2 j t * MvPowerSeries.pderiv t (jacobian_ratio ω.trivial_index_instantiation o w witt_index_inr_inr_inr_inl ν I₀ (R i)) = 0 := by
    intro i j
    apply hinj
    rw [← hV j _ _ (h_ratio_in_oval _), h_integrality_prop, map_zero, map_zero]
  have hP : ∀ i j, ∑ t, param_bound_2 j t * pderiv_eval_matrix_entry ω.trivial_index_instantiation o w witt_index_inr_inr_inr_inl (P i) t = if i = j then 1 else 0 := by
    intro i j
    apply hinj
    rw [← e_derivation_commutes ω.trivial_index_instantiation o Z T w witt_index_inr_inr_inr_inl e h_ev_and_height_bound h_e_on_witt_generators (V j) (param_bound_2 j) (hV j), v_dvd_p]
    split_ifs <;> simp
  have hκ : ∀ i j a,
      ∑ t, param_bound_2 i t * MvPowerSeries.pderiv t (∑ t', param_bound_2 j t' * pderiv_eval_matrix_entry ω.trivial_index_instantiation o w witt_index_inr_inr_inr_inl a t') = 0 := by
    intro i j a
    apply hinj
    rw [← hV i _ _ (e_derivation_commutes ω.trivial_index_instantiation o Z T w witt_index_inr_inr_inr_inl e h_ev_and_height_bound h_e_on_witt_generators (V j) (param_bound_2 j) (hV j) a), hconst,
      map_zero, map_zero]
  have norm_rho_w_lt : ∀ i, aeval (fun l => w (witt_index_inr_inr_inr_inl l)) (ρ i) = 0 := by
    intro i
    apply hinj
    have h1 := MvPolynomial.comp_aeval_apply (fun l => w (witt_index_inr_inr_inr_inl l))
      (IsScalarTower.toAlgHom k (MvPowerSeries T F) (FractionRing (MvPowerSeries T F))) (ρ i)
    have h2 := MvPolynomial.comp_aeval_apply Z.ξ e (ρ i)
    rw [IsScalarTower.coe_toAlgHom'] at h1
    rw [map_zero, h1, ← map_zero e, ← rho_negative i, h2]
    simp only [h_e_on_witt_generators]
  have hwo : w (witt_index_inr_inr_inr_inl o) = 1 := by
    apply hinj
    rw [map_one, ← h_e_on_witt_generators, ← h_ev_and_height_bound, Z.one, map_one]
  exact ω.multivariate_power_series_root_separation z o h_cross_block hΛ T poly_ring x hx witt_index_inr_inr_inr_inl n_dim hxc hcov w hw0 h_w_mem_t hw wt_eq_prod_formula hwo norm_rho_w_lt hd (C.trans ν)
    param_bound_2 hcU Φ (fun f => phi_zero f) (fun j f => by rw [phi_in_coset, hU])
    (fun i => jacobian_ratio ω.trivial_index_instantiation o w witt_index_inr_inr_inr_inl ν I₀ (R i))
    (fun i => ratio_of_indexed_families_satisfies_predicate ω.trivial_index_instantiation o hx hw0 h_w_mem_t hw witt_index_inr_inr_inr_inl ν I₀ (R i) h₀) h_pow_le_2 hμ P hP hκ

end valuation_height_bounds_4.derivation_height_main
