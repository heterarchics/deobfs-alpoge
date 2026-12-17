import Mathlib
import Proofs.representation_invariant_mean
import Proofs.symmetric_matrix_foundation_2
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace theta_series_lie_algebra.good_uniformization_hypotheses
open Matrix Complex Filter Topology Metric matrix_quadratic_form_bounds matrix_quadratic_form_bounds.good_uniformization_hypotheses
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {g : ℕ}
theorem norm_mul_group_action_estimates (R : Type) [CommRing R] (γ δ : multiplicative_submultiplicative g) : coord_is_special R (γ * δ) = coord_is_special R γ * coord_is_special R δ :=
  Matrix.map_mul (f := Int.castRingHom R)
theorem norm_one_group_action_estimates (R : Type) [CommRing R] : coord_is_special R (1 : multiplicative_submultiplicative g) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
def ad_linear_map_simultaneous_diagonalization_lie (R : Type) [Field R] (γ : multiplicative_submultiplicative g) : Module.End R (matrix_over g R) :=
  LinearMap.mulRight R (coord_is_special R γ⁻¹) ∘ₗ LinearMap.mulLeft R (coord_is_special R γ)
theorem mul_right_composition (R : Type) [CommRing R] (γ δ : multiplicative_submultiplicative g) (b : matrix_over g R) : conjugate_by_gamma_group_action_analytic_solution R γ (conjugate_by_gamma_group_action_analytic_solution R δ b) = conjugate_by_gamma_group_action_analytic_solution R (γ * δ) b := by
  simp only [conjugate_by_gamma_group_action_analytic_solution, _root_.mul_inv_rev, norm_mul_group_action_estimates, Matrix.mul_assoc]
theorem mul_right_one (R : Type) [CommRing R] (b : matrix_over g R) : conjugate_by_gamma_group_action_analytic_solution R 1 b = b := by
  simp only [conjugate_by_gamma_group_action_analytic_solution, inv_one, norm_one_group_action_estimates, Matrix.one_mul, Matrix.mul_one]
theorem mul_right_mul (R : Type) [CommRing R] (γ : multiplicative_submultiplicative g) (a b : matrix_over g R) : conjugate_by_gamma_group_action_analytic_solution R γ (a * b) = conjugate_by_gamma_group_action_analytic_solution R γ a * conjugate_by_gamma_group_action_analytic_solution R γ b := by
  simp only [conjugate_by_gamma_group_action_analytic_solution, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (coord_is_special R γ⁻¹), ← norm_mul_group_action_estimates, inv_mul_cancel, norm_one_group_action_estimates, Matrix.one_mul]
theorem mul_right_map_rat_cast (γ : multiplicative_submultiplicative g) : (coord_is_special ℚ γ).map (Rat.castHom ℝ) = coord_is_special ℝ γ := by
  ext i j
  simp [coord_is_special]
theorem mul_right_commutes_rat_cast (γ : multiplicative_submultiplicative g) (b : matrix_over g ℚ) : (conjugate_by_gamma_group_action_analytic_solution ℚ γ b).map (Rat.castHom ℝ) = conjugate_by_gamma_group_action_analytic_solution ℝ γ (b.map (Rat.castHom ℝ)) := by
  simp only [conjugate_by_gamma_group_action_analytic_solution, Matrix.map_mul, mul_right_map_rat_cast]

theorem main_implication_chain_four_good_uniformization_hypotheses : main_implication_chain_4_good_uniformization_hypotheses := by
  intro delta_x_expansion_sum h_main_implication nilpotency_transfer_2 a3 exists_intermediate_set G d e _ _ h S Γ hcov hconn g X 𝔫 hn
  constructor
  · have hle : ∀ a ∈ commutator_span (𝔫 : Set (matrix_over g ℚ)), a ∈ 𝔫 := fun a ha => Submodule.span_le (p := 𝔫.toSubmodule) |>.2 (by
      rintro _ ⟨x, hx, y, hy, rfl⟩
      exact 𝔫.lie_mem hx hy) ha
    let 𝔡 : Lie g := { commutator_span (𝔫 : Set (matrix_over g ℚ)) with
      lie_mem' := fun hx hy => Submodule.subset_span ⟨_, hle _ hx, _, hle _ hy, rfl⟩ }
    obtain ⟨p, hp⟩ := hconn.nonempty
    refine exists_intermediate_set G d e h S Γ hcov hconn g X 𝔫 hn p hp 𝔡 ((a3 g _ _ (delta_x_expansion_sum g _ (X.analytic p hp).2).2.1 ((nilpotency_transfer_2 g 𝔫).2 hn.sp)
      (nilpotency_transfer_2 g 𝔫).1 (hn.normal _ ⟨p, hp, rfl⟩)).trans (Submodule.span_le.2 ?_))
    rintro _ ⟨x, hx, y, hy, rfl⟩
    show x * y - y * x ∈ real_span_of_rational_set (𝔡 : Set (matrix_over g ℚ))
    clear hp hn
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, ha, rfl⟩ := hx
      induction hy using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨b, hb, rfl⟩ := hy
        refine Submodule.subset_span ⟨a * b - b * a, Submodule.subset_span ⟨a, ha, b, hb, rfl⟩, ?_⟩
        ext i j
        simp [Matrix.mul_apply]
      | zero => simp
      | add y z _ _ h1 h2 => rw [mul_add, add_mul, add_sub_add_comm]; exact Submodule.add_mem _ h1 h2
      | smul t y _ h1 => rw [mul_smul_comm, smul_mul_assoc, ← smul_sub]; exact Submodule.smul_mem _ _ h1
    | zero => simp
    | add x z _ _ h1 h2 => rw [mul_add, add_mul, add_sub_add_comm]; exact Submodule.add_mem _ h1 h2
    | smul t x _ h1 => rw [mul_smul_comm, smul_mul_assoc, ← smul_sub]; exact Submodule.smul_mem _ _ h1
  · intro γ
    let 𝔪 : Lie g := { 𝔫.toSubmodule.comap (ad_linear_map_simultaneous_diagonalization_lie ℚ (X.π γ)) with
      lie_mem' := fun {x y} hx hy => by
        show ad_linear_map_simultaneous_diagonalization_lie ℚ (X.π γ) (x * y - y * x) ∈ 𝔫
        rw [map_sub]
        show conjugate_by_gamma_group_action_analytic_solution ℚ _ _ - conjugate_by_gamma_group_action_analytic_solution ℚ _ _ ∈ 𝔫
        rw [mul_right_mul, mul_right_mul]
        exact 𝔫.lie_mem hx hy }
    refine hn.least 𝔪 ?_
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
    have h1 := Submodule.span_le (p := (real_span_of_rational_set 𝔪).comap (ad_linear_map_simultaneous_diagonalization_lie ℝ (X.π γ)⁻¹)) |>.2 (by
      rintro _ ⟨a, ha, rfl⟩
      refine Submodule.subset_span ⟨conjugate_by_gamma_group_action_analytic_solution ℚ (X.π γ)⁻¹ a, ?_, mul_right_commutes_rat_cast _ a⟩
      show conjugate_by_gamma_group_action_analytic_solution ℚ _ _ ∈ 𝔫
      rwa [mul_right_composition, mul_inv_cancel, mul_right_one])
      (hn.diff _ ⟨_, hcov.u_range_countable γ.1 γ.2 p hp, rfl⟩ _ ⟨_, hcov.u_range_countable γ.1 γ.2 q hq, rfl⟩)
    rw [Submodule.mem_comap, map_sub] at h1
    have h2 : ∀ p ∈ S, ad_linear_map_simultaneous_diagonalization_lie ℝ (X.π γ)⁻¹ (upper_to_real_block (X.pr (extend_action γ.1 p.2.1))) = upper_to_real_block (X.pr p.2.1) := fun p hp => by
      show conjugate_by_gamma_group_action_analytic_solution ℝ _ _ = _
      rw [X.r_equivariance_under_sl2z γ p hp, ((h_main_implication g).2.2 _).2 _ (X.analytic p hp).2, mul_right_composition, inv_mul_cancel, mul_right_one]
    rw [← h2 p hp, ← h2 q hq]
    exact h1

theorem main_implication_chain_two_good_uniformization_hypotheses : main_implication_chain_2_good_uniformization_hypotheses_3 := by
  intro boolean_component_weight ht pair_four_eq_neg_2 G d e _ _ h S Γ hcov hconn g X p _ _ R q hq q' hq'
  obtain ⟨bad_reduction_condition, h1, h_coeff_eq_15⟩ := (boolean_component_weight g).2
  obtain ⟨Z, hρ, hd⟩ := ((ht g p Unit R).1 bad_reduction_condition).1
  obtain ⟨Z', h_one_le_rho_2, hd', -⟩ := (ht g _ (p ⊕ Unit) Z).2
  have h_reindex : ∀ (K : Type) [CommRing K] (A B : Matrix (p ⊕ Unit) (p ⊕ Unit) K),
      (blockDiagonal fun _ : p ⊕ Unit => A) *ᵥ (fun x => B x.1 x.2) = fun x => (A * B) x.1 x.2 := by
    intro K _ A B
    funext x
    simp only [mulVec, dotProduct, Matrix.mul_apply]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [blockDiagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  let Λ : Submodule ℤ ((p ⊕ Unit) × (p ⊕ Unit) → ℤ) :=
    Submodule.span ℤ (Set.range fun γ : Γ => fun x => Z.ρ (X.π γ) x.1 x.2)
  have hΛ : ∀ γ : Γ, ∀ b ∈ Λ, Z'.ρ (X.π γ) *ᵥ b ∈ Λ := fun γ b hb => by
    refine Submodule.span_le (p := Λ.comap (Z'.ρ (X.π γ)).mulVecLin) |>.2 ?_ hb
    rintro _ ⟨δ, rfl⟩
    refine Submodule.subset_span ⟨γ * δ, ?_⟩
    simp only [mulVecLin_apply, h_one_le_rho_2, h_reindex, map_mul]
  have key := pair_four_eq_neg_2 G d e h S Γ hcov hconn g X _ Z' Λ hΛ q hq q' hq' _ (Submodule.subset_span ⟨1, rfl⟩)
  let Φ : ((p ⊕ Unit) × (p ⊕ Unit) → ℝ) →ₗ[ℝ] Matrix p p ℝ :=
    { toFun := fun t => (of fun i j => t (.inl i, .inl j)) - t (.inr (), .inr ()) • 1
      map_add' := fun t t' => by ext i j; simp; ring
      map_smul' := fun c t => by ext i j; simp; ring }
  set A := Submodule.span ℝ (Set.range fun γ : Γ => int_to_real_matrix_map (R.ρ (X.π γ)) - 1) with hA
  let ι : ((p ⊕ Unit) × (p ⊕ Unit) → ℤ) →ₗ[ℤ] ((p ⊕ Unit) × (p ⊕ Unit) → ℝ) :=
    (Int.castAddHom ℝ).toIntLinearMap.compLeft _
  have h2 := Submodule.span_le (p := A.comap Φ) |>.2 (by
    rintro _ ⟨b, hb, rfl⟩
    refine Submodule.span_le (p := ((A.comap Φ).restrictScalars ℤ).comap ι) |>.2 ?_ hb
    rintro _ ⟨γ, rfl⟩
    refine Submodule.subset_span ⟨γ, ?_⟩
    ext i j
    simp [Φ, ι, hρ, h1, int_to_real_matrix_map]) key
  have h3 : (fun x : (p ⊕ Unit) × (p ⊕ Unit) => ((Z.ρ (X.π 1) x.1 x.2 : ℤ) : ℝ)) =
      fun x => (1 : Matrix _ _ ℝ) x.1 x.2 := by
    funext x
    simp [one_apply]
  rw [Submodule.mem_comap, h3, hd', h_reindex, mul_one, hd, h_coeff_eq_15] at h2
  convert h2 using 1
  ext i j
  simp [Φ]

theorem ad_pair_in_span_iff_membership {Γ : Type} [Group Γ] (π : Γ →* multiplicative_submultiplicative g) (R : Type) [Field R] (a : matrix_over g R) : derivation_element π R a ↔
    (a, LieAlgebra.ad R _ a) ∈ Submodule.span R (Set.range fun γ => (coord_is_special R (π γ), ad_linear_map_simultaneous_diagonalization_lie R (π γ)) - 1) := by
  have h : ∀ (s : Finset Γ) (t : Γ → R), (a, LieAlgebra.ad R _ a) = ∑ γ ∈ s, t γ • ((coord_is_special R (π γ), ad_linear_map_simultaneous_diagonalization_lie R (π γ)) - 1) ↔
      a = ∑ γ ∈ s, t γ • (coord_is_special R (π γ) - 1) ∧ ∀ b, a * b - b * a = ∑ γ ∈ s, t γ • (conjugate_by_gamma_group_action_analytic_solution R (π γ) b - b) := fun s t => by
    rw [Prod.ext_iff, Prod.fst_sum, Prod.snd_sum, LinearMap.ext_iff]
    simp only [LinearMap.sum_apply]
    rfl
  refine ⟨fun ⟨s, t, h1⟩ => (h s t).2 h1 ▸ sum_mem fun γ _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨γ, rfl⟩),
    fun h1 => ?_⟩
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 h1
  exact ⟨c.support, c, (h _ _).1 hc.symm⟩

theorem hypothesis_set_for_false_case : false_case_hypothesis_bundle := by
  intro block_sign_matrix boolean_component_weight ht nonvanishing_bound_abc h_block_sign_matrix G d e _ _ h S Γ hcov hconn g X
  obtain ⟨R, hρ, hd⟩ := block_sign_matrix g
  obtain ⟨V, hV, hV', -⟩ := (boolean_component_weight g).1
  obtain ⟨Z, one_point_weighted_sum_probabilistic_independence_bounds, hZ'⟩ := ((ht g _ _ V).1 R).1
  have h_p_divides : ∀ γ (x y : topologically_generates g × topologically_generates g), R.ρ γ x y = γ.1 x.1 y.1 * (γ⁻¹).1 y.2 x.2 := fun γ x y => by
    have := congrFun (hρ γ (single y.1 y.2 1)) x
    have h2 : (fun e : topologically_generates g × topologically_generates g => (single y.1 y.2 1 : matrix_over g ℤ) e.1 e.2) = Pi.single y 1 := by
      funext e
      simp only [single, of_apply, Pi.single_apply, Prod.ext_iff, eq_comm]
    rw [h2, mulVec_single_one] at this
    rw [show R.ρ γ x y = _ from this, Matrix.mul_apply, Finset.sum_eq_single y.2]
    · rw [mul_single_apply_same, mul_one]
    · intro k _ hk
      rw [mul_single_apply_of_ne _ _ _ _ _ hk, zero_mul]
    · simp
  have h_rho_bound_5 : ∀ γ (b : matrix_over g ℝ) i j, (int_to_real_matrix_map (R.ρ γ) *ᵥ fun e => b e.1 e.2) (i, j) = conjugate_by_gamma_group_action_analytic_solution ℝ γ b i j := fun γ b i j => by
    simp only [int_to_real_matrix_map, mulVec, dotProduct, conjugate_by_gamma_group_action_analytic_solution, coord_is_special, h_p_divides, Matrix.mul_apply, map_apply, Int.cast_mul, Finset.sum_mul]
    rw [Fintype.sum_prod_type_right]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  have h1 : ∀ q ∈ S, ∀ q' ∈ S, derivation_element X.π ℝ (upper_to_real_block (X.pr q.2.1) - upper_to_real_block (X.pr q'.2.1)) := fun q hq q' hq' => by
    obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 (h_block_sign_matrix G d e h S Γ hcov hconn g X _ Z q hq q' hq')
    rw [hZ', hV', Finsupp.sum] at hc
    refine ⟨c.support, c, ?_, fun b => ?_⟩
    · ext i j
      have := congrFun (congrFun hc (.inl i)) (.inl j)
      simpa [Matrix.sum_apply, one_point_weighted_sum_probabilistic_independence_bounds, hV, int_to_real_matrix_map, coord_is_special, one_apply] using this.symm
    · have h2 : R.to_matrix_map (upper_to_real_block (X.pr q.2.1) - upper_to_real_block (X.pr q'.2.1)) = ∑ γ ∈ c.support, c γ • (int_to_real_matrix_map (R.ρ (X.π γ)) - 1) := by
        ext i j
        have := congrFun (congrFun hc (.inr i)) (.inr j)
        simpa [Matrix.sum_apply, one_point_weighted_sum_probabilistic_independence_bounds, int_to_real_matrix_map, one_apply] using this.symm
      ext i j
      rw [← congrFun (hd _ b) (i, j), h2, sum_mulVec]
      simp only [Finset.sum_apply, Matrix.sum_apply, smul_mulVec, sub_mulVec, one_mulVec, Pi.smul_apply, Pi.sub_apply,
        h_rho_bound_5, Matrix.smul_apply, Matrix.sub_apply]
  refine ⟨h1, fun 𝔫 hn a ha => (ad_pair_in_span_iff_membership _ _ _).2 ?_⟩
  set I := Submodule.span ℚ (Set.range fun γ : Γ => (coord_is_special ℚ (X.π γ), ad_linear_map_simultaneous_diagonalization_lie ℚ (X.π γ)) - 1) with hI
  have hmul : ∀ x ∈ I, ∀ y ∈ I, x * y ∈ I := fun x hx y hy => by
    have := Submodule.mul_mem_mul hx hy
    rw [hI, Submodule.span_mul_span] at this
    refine Submodule.span_le.2 ?_ this
    rintro _ ⟨_, ⟨γ, rfl⟩, _, ⟨δ, rfl⟩, rfl⟩
    have h2 : (coord_is_special ℚ (X.π (γ * δ)), ad_linear_map_simultaneous_diagonalization_lie ℚ (X.π (γ * δ))) =
        (coord_is_special ℚ (X.π γ), ad_linear_map_simultaneous_diagonalization_lie ℚ (X.π γ)) * (coord_is_special ℚ (X.π δ), ad_linear_map_simultaneous_diagonalization_lie ℚ (X.π δ)) := by
      rw [map_mul]
      exact Prod.ext (norm_mul_group_action_estimates _ _ _) (LinearMap.ext fun b => (mul_right_composition ℚ _ _ b).symm)
    have h3 := I.sub_mem (I.sub_mem (Submodule.subset_span ⟨γ * δ, rfl⟩) (Submodule.subset_span ⟨γ, rfl⟩))
      (Submodule.subset_span ⟨δ, rfl⟩)
    beta_reduce at h3 ⊢
    rw [h2] at h3
    have h4 : ∀ u w : matrix_over g ℚ × Module.End ℚ (matrix_over g ℚ), (u - 1) * (w - 1) = u * w - 1 - (u - 1) - (w - 1) :=
      fun u w => by noncomm_ring
    rw [h4]
    exact h3
  let 𝔪 : Lie g := { I.comap (LinearMap.id.prod (LieAlgebra.ad ℚ (matrix_over g ℚ)).toLinearMap) with
    lie_mem' := fun {x y} hx hy => by
      show (⁅x, y⁆, LieAlgebra.ad ℚ _ ⁅x, y⁆) ∈ I
      rw [LieHom.map_lie]
      exact I.sub_mem (hmul _ hx _ hy) (hmul _ hy _ hx) }
  refine hn.least 𝔪 ?_ ha
  rintro _ ⟨q, hq, rfl⟩ _ ⟨q', hq', rfl⟩
  refine (nonvanishing_bound_abc g _ _).2 fun l => Submodule.subset_span ((ad_pair_in_span_iff_membership _ _ (Matrix.map _ l)).1 ?_)
  obtain ⟨s, t, h2, h3⟩ := h1 q hq q' hq'
  have hl : ∀ (x : ℝ) (y : ℚ), l (x * y) = l x * y := fun x y => by
    rw [mul_comm, ← Rat.smul_def, map_smul, smul_eq_mul, mul_comm]
  have hs : ∀ F : Γ → matrix_over g ℚ, (∑ γ ∈ s, t γ • (F γ).map (Rat.castHom ℝ)).map l = ∑ γ ∈ s, l (t γ) • F γ := fun F => by
    ext i j
    simp only [map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_sum, Rat.coe_castHom, hl]
  have hsub : ∀ A B : matrix_over g ℚ, (A - B).map (Rat.castHom ℝ) = A.map (Rat.castHom ℝ) - B.map (Rat.castHom ℝ) :=
    fun A B => by ext i j; simp
  beta_reduce
  generalize upper_to_real_block (X.pr q.2.1) - upper_to_real_block (X.pr q'.2.1) = a at h2 h3
  clear * - hl hs hsub h2 h3
  refine ⟨s, fun γ => l (t γ), ?_, fun b => ?_⟩
  · rw [← hs, h2]
    simp only [hsub, mul_right_map_rat_cast, Matrix.map_one _ (map_zero (Rat.castHom ℝ)) (map_one (Rat.castHom ℝ))]
  · rw [← hs]
    simp only [hsub, mul_right_commutes_rat_cast]
    rw [← h3]
    ext i j
    simp only [map_apply, Matrix.sub_apply, Matrix.mul_apply, map_sub, map_sum, Rat.coe_castHom, mul_comm ((b i _ : ℚ) : ℝ),
      hl, mul_comm (b i _)]

end theta_series_lie_algebra.good_uniformization_hypotheses
