import Proofs.hahn_series_algebra_map
import Proofs.laurent_pole_approximation

noncomputable section

namespace bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main_3

open MeasureTheory Set Filter Topology Metric Polynomial
open scoped LaurentSeries ENNReal ComplexOrder
open integral_covering_and_lifting discriminant_fiber_algebra
open main_multivariable_approximation (lifting_data_valuation_ring_axioms squared_norm_sum_main_multivariable_approximation)
open integral_covering_and_lifting discriminant_fiber_algebra
open main_multivariable_approximation (lifting_data_valuation_ring_axioms squared_norm_sum_main_multivariable_approximation)

theorem psd_matrix_factorization_hahn_series_approximation {g : ℕ} (H : Matrix (Fin g) (Fin g) ℂ) (hH : H.PosSemidef) :
    ∃ B : Matrix (Fin g) (Fin g) ℂ, H = B.conjTranspose * B := by
  open scoped MatrixOrder in
  obtain ⟨X, hX, -, h_idempotent_eq⟩ := CFC.exists_sqrt_of_isSelfAdjoint_of_quasispectrumRestricts
    hH.isHermitian (QuasispectrumRestricts.nnreal_of_nonneg hH.nonneg)
  refine ⟨X, ?_⟩
  rw [← h_idempotent_eq, ← Matrix.star_eq_conjTranspose, hX.star_eq]

theorem integral_congr_ae_on_set {X : Type} {n : ℕ} (U : structure_with_polynomial_data X n) {f f' : X → ℝ≥0∞}
    (h : ∀ x ∈ U.Ω, f x = f' x) : U.top_val f = U.top_val f' := by
  unfold structure_with_polynomial_data.top_val
  congr 1
  ext ξ
  exact tsum_congr fun x => h x.1 x.2.1

theorem integral_zero_on_set {X : Type} {n : ℕ} (U : structure_with_polynomial_data X n) {f : X → ℝ≥0∞}
    (h : ∀ x ∈ U.Ω, f x = 0) : U.top_val f = 0 := by
  rw [integral_congr_ae_on_set U (f' := fun _ => 0) h]
  simp [structure_with_polynomial_data.top_val]

theorem integral_linear_combination_hahn_series_approximation {Y : Type} [TopologicalSpace Y] {g : ℕ} (F : structure_with_polynomial_data Y 1)
    (h : Fin g → Y → ℂ) (hh : ∀ i, F.monodromy_around_circle (h i)) (c : Fin g → ℂ) :
    F.monodromy_around_circle fun y => ∑ i, c i * h i y := by
  intro O σ hσ
  have e : ((fun y => ∑ i, c i * h i y) ∘ σ) = fun ξ => ∑ i, c i * (h i ∘ σ) ξ := rfl
  rw [e]
  have hs := DifferentiableOn.sum (u := Finset.univ) fun i _ => (hh i O σ hσ).const_mul (c i)
  convert hs using 1
  ext ξ
  simp

theorem exists_nonsingular_matrix_from_spanning {Y : Type} {g : ℕ} (Ω : Set Y) (h : Fin g → Y → ℂ)
    (hind : ∀ c : Fin g → ℂ, (∀ y ∈ Ω, ∑ i, c i * h i y = 0) → c = 0) :
    ∃ y : Fin g → Y, (∀ j, y j ∈ Ω) ∧ (Matrix.of fun i j => h i (y j)).det ≠ 0 := by
  classical
  let v : Ω → (Fin g → ℂ) := fun y i => h i y.1
  have h_deformation : Submodule.span ℂ (Set.range v) = ⊤ := by
    by_contra kernel_nonzero
    obtain ⟨f, rational_in_zmultiples_implies_zero, hfp⟩ :=
      Submodule.exists_dual_map_eq_bot_of_lt_top (lt_top_iff_ne_top.2 kernel_nonzero) inferInstance
    apply rational_in_zmultiples_implies_zero
    have hc := hind (fun i => f (fun j => if i = j then 1 else 0)) (by
      intro y hy
      have h1 : f (v ⟨y, hy⟩) = 0 := by
        have hm : f (v ⟨y, hy⟩) ∈ Submodule.map f (Submodule.span ℂ (Set.range v)) :=
          Submodule.mem_map_of_mem (Submodule.subset_span ⟨⟨y, hy⟩, rfl⟩)
        rw [hfp] at hm
        exact (Submodule.mem_bot ℂ).1 hm
      rw [LinearMap.pi_apply_eq_sum_univ f] at h1
      refine Eq.trans ?_ h1
      exact Finset.sum_congr rfl fun i _ => by rw [smul_eq_mul, mul_comm])
    refine LinearMap.ext fun x => ?_
    rw [LinearMap.pi_apply_eq_sum_univ f x]
    simp only [LinearMap.zero_apply]
    exact Finset.sum_eq_zero fun i _ => by rw [congrFun hc i]; simp
  obtain ⟨κ, a, -, h_b_prime, hli⟩ := exists_linearIndependent' ℂ v
  let b := Module.Basis.mk hli (by rw [h_b_prime, h_deformation])
  let e : κ ≃ Fin g := b.indexEquiv (Pi.basisFun ℂ (Fin g))
  refine ⟨fun j => (a (e.symm j)).1, fun j => (a (e.symm j)).2, ?_⟩
  have h_lin_indep_22 : LinearIndependent ℂ (Matrix.of fun i j => h i (a (e.symm j)).1).col :=
    hli.comp e.symm e.symm.injective
  rw [Matrix.linearIndependent_cols_iff_isUnit] at h_lin_indep_22
  exact ((Matrix.isUnit_iff_isUnit_det _).1 h_lin_indep_22).ne_zero

open Matrix in
theorem integral_basis_change_factorization {Y : Type} [TopologicalSpace Y] {g : ℕ} (F : structure_with_polynomial_data Y 1)
    (h : Fin g → Y → ℂ) (H : Matrix (Fin g) (Fin g) ℂ) (hF : positive_definite_span_condition F h H) :
    ∃ (h' : Fin g → Y → ℂ) (B N : Matrix (Fin g) (Fin g) ℂ), positive_definite_span_condition F h' 1 ∧
      (∀ j y, h j y = ∑ i, B i j * h' i y) ∧ (∀ i y, h' i y = ∑ j, N j i * h j y) ∧
      ‖N.det‖ ^ 2 * H.det.re = 1 := by
  classical
  obtain ⟨B, sum_nonneg_3⟩ := psd_matrix_factorization_hahn_series_approximation H hF.1.posSemidef
  have det_identity : H.det = star B.det * B.det := by
    rw [sum_nonneg_3, Matrix.det_mul, Matrix.det_conjTranspose]
  have h_h_le_u : H.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det H).1 hF.1.isUnit).ne_zero
  have hd : B.det ≠ 0 := fun h0 => h_h_le_u (by rw [det_identity, h0, mul_zero])
  have h_bounded_6 : IsUnit B.det := isUnit_iff_ne_zero.2 hd
  have hNB : B⁻¹ * B = 1 := Matrix.nonsing_inv_mul B h_bounded_6
  have hBN : B * B⁻¹ = 1 := Matrix.mul_nonsing_inv B h_bounded_6
  have derivation_comb_zero : ∀ (c : Fin g → ℂ) y,
      ∑ i, c i * (∑ j, B⁻¹ j i * h j y) = ∑ j, (B⁻¹ *ᵥ c) j * h j y := by
    intro c y
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
  refine ⟨fun i y => ∑ j, B⁻¹ j i * h j y, B, B⁻¹,
    ⟨Matrix.PosDef.one, fun i => integral_linear_combination_hahn_series_approximation F h hF.2.1 _, ?_, ?_⟩, ?_, fun i y => rfl, ?_⟩
  · intro f hf
    obtain ⟨c, hc⟩ := hF.2.2.1 f hf
    refine ⟨B *ᵥ c, fun y hy => ?_⟩
    rw [hc y hy, derivation_comb_zero, Matrix.mulVec_mulVec, hNB, Matrix.one_mulVec]
  · intro c
    have e : (fun y => ‖∑ i, c i * ∑ j, B⁻¹ j i * h j y‖ₑ ^ 2) =
        fun y => ‖∑ j, (B⁻¹ *ᵥ c) j * h j y‖ₑ ^ 2 := by
      funext y
      rw [derivation_comb_zero]
    have hq : star (B⁻¹ *ᵥ c) ⬝ᵥ H *ᵥ (B⁻¹ *ᵥ c) =
        star c ⬝ᵥ (1 : Matrix (Fin g) (Fin g) ℂ) *ᵥ c := by
        rw [sum_nonneg_3, Matrix.mulVec_mulVec, Matrix.mul_assoc, hBN, Matrix.mul_one,
          Matrix.dotProduct_mulVec, ← Matrix.star_mulVec, Matrix.mulVec_mulVec, hBN,
          Matrix.one_mulVec]
    rw [e, hF.2.2.2 (B⁻¹ *ᵥ c), hq]
  · intro j y
    calc h j y = ∑ k, (B⁻¹ * B) k j * h k y := by rw [hNB]; simp [Matrix.one_apply]
      _ = ∑ i, B i j * ∑ k, B⁻¹ k i * h k y := by
        simp only [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
  · rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv', det_identity, Complex.star_def, Complex.conj_mul',
      norm_inv]
    have hn : ‖B.det‖ ≠ 0 := norm_ne_zero_iff.2 hd
    norm_cast
    field_simp

def principal_minor_determinant {g : ℕ} (f : Fin g → Fin g) : ℂ :=
  ((1 : Matrix (Fin g) (Fin g) ℂ).submatrix f id).det

theorem submatrix_det_factorization {g : ℕ} (A : Matrix (Fin g) (Fin g) ℂ) (f : Fin g → Fin g) :
    (A.submatrix f id).det = principal_minor_determinant f * A.det := by
  rw [principal_minor_determinant, ← Matrix.det_mul]
  congr 1
  ext i j
  simp [Matrix.mul_apply, Matrix.one_apply]

theorem sum_principal_minor_norm_sq (g : ℕ) :
    ∑ f : Fin g → Fin g, ‖principal_minor_determinant f‖ ^ 2 = (g.factorial : ℝ) := by
  classical
  have hz : ∀ f ∈ (Finset.univ : Finset (Fin g → Fin g)),
      f ∉ Finset.univ.image (fun σ : Equiv.Perm (Fin g) => (σ : Fin g → Fin g)) →
        ‖principal_minor_determinant f‖ ^ 2 = 0 := by
    intro f _ hf
    have hni : ¬ Function.Injective f := by
      intro hinj
      exact hf (Finset.mem_image.2
        ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.1 hinj), Finset.mem_univ _, rfl⟩)
    simp only [Function.Injective, not_forall] at hni
    obtain ⟨i, j, hij, kernel_nonzero⟩ := hni
    have h0 : principal_minor_determinant f = 0 :=
      Matrix.det_zero_of_row_eq kernel_nonzero (by
        show (fun k => (1 : Matrix (Fin g) (Fin g) ℂ) (f i) (id k)) =
          fun k => (1 : Matrix (Fin g) (Fin g) ℂ) (f j) (id k)
        rw [hij])
    simp [h0]
  rw [← Finset.sum_subset (Finset.subset_univ _) hz,
    Finset.sum_image (fun σ _ τ _ h => DFunLike.coe_injective h)]
  have h1 : ∀ σ : Equiv.Perm (Fin g), ‖principal_minor_determinant (σ : Fin g → Fin g)‖ ^ 2 = 1 := by
    intro σ
    rw [principal_minor_determinant, Matrix.det_permute, Matrix.det_one, mul_one]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  simp [h1, Fintype.card_perm]

def curry_fin_prod_fin (l g : ℕ) : (Fin (l * g) → Fin g) ≃ (Fin l → Fin g → Fin g) :=
  (Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl _)).trans (Equiv.curry _ _ _)

theorem curry_fin_prod_fin_apply {l g : ℕ} (I : Fin (l * g) → Fin g) (m : Fin l) (k : Fin g) :
    curry_fin_prod_fin l g I m k = I (finProdFinEquiv (m, k)) := rfl

theorem product_sum_factorization_hahn_series_approximation {l g : ℕ} (φ : (Fin g → Fin g) → ℝ) :
    ∑ I : Fin (l * g) → Fin g, ∏ m, φ (curry_fin_prod_fin l g I m) = (∑ f, φ f) ^ l := by
  classical
  rw [Equiv.sum_comp (curry_fin_prod_fin l g) (fun J => ∏ m, φ (J m)),
    ← Fintype.prod_sum (fun (_ : Fin l) f => φ f), Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]

theorem perm_sum_det_identity {Y : Type} {l g : ℕ} (h' : Fin g → Y → ℂ) (y : Fin g → Y)
    (I : Fin (l * g) → Fin g) :
    ∑ σ : Fin l → Equiv.Perm (Fin g), (∏ m, (Equiv.Perm.sign (σ m) : ℂ)) *
      ∏ j, h' (I j) (y (σ (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2)) =
    ∏ m, ((Matrix.of fun i j => h' i (y j)).submatrix (curry_fin_prod_fin l g I m) id).det := by
  classical
  have e1 : ∀ σ : Fin l → Equiv.Perm (Fin g),
      ∏ j, h' (I j) (y (σ (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2)) =
        ∏ m, ∏ k, h' (curry_fin_prod_fin l g I m k) (y (σ m k)) := by
    intro σ
    rw [← Equiv.prod_comp finProdFinEquiv, Fintype.prod_prod_type]
    simp only [Equiv.symm_apply_apply]
    rfl
  simp_rw [e1, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun m (τ : Equiv.Perm (Fin g)) =>
    (Equiv.Perm.sign τ : ℂ) * ∏ k, h' (curry_fin_prod_fin l g I m k) (y (τ k)))]
  refine Finset.prod_congr rfl fun m _ => ?_
  rw [← Matrix.det_transpose, Matrix.det_apply']
  rfl

theorem prop_implication_chain_j_main : box_twist_len_to_determinant_nonvanishing_implication := by
  intro _ hT g l Y _ F h H hF hB
  classical
  obtain ⟨h', B, N, hB', card_bound_11, hh', det_bound_divisibility⟩ := integral_basis_change_factorization F h H hB
  have hT' := hT g (l * g) Y F h' hF hB'
  refine ⟨exists_nonsingular_matrix_from_spanning F.Ω h ?_, ?_, ?_⟩
  · intro c hc
    by_contra kernel_nonzero
    have hm := hB.2.2.2 c
    rw [integral_zero_on_set F (fun y hy => by simp [hc y hy])] at hm
    have hpos := hB.1.re_dotProduct_pos kernel_nonzero
    have hle := ENNReal.ofReal_eq_zero.1 hm.symm
    simp only [RCLike.re_to_complex] at hpos
    linarith
  · have e : (fun y : Fin (l * g) → Y => ‖∏ j, h (finProdFinEquiv.symm j).2 (y j)‖ₑ ^ 2) =
        fun y => ‖∑ I : Fin (l * g) → Fin g,
          (∏ j, B (I j) (finProdFinEquiv.symm j).2) * ∏ j, h' (I j) (y j)‖ₑ ^ 2 := by
      funext y
      simp_rw [card_bound_11]
      rw [Fintype.prod_sum]
      simp_rw [Finset.prod_mul_distrib]
    rw [e, hT'.1]
    exact ENNReal.ofReal_lt_top
  · intro G hG measurable_g
    obtain ⟨d, hd⟩ := hT'.2 G hG measurable_g
    have top_val_eq : (omega_tprod F (l * g)).top_val (fun y => ‖G y‖ₑ ^ 2) = ENNReal.ofReal (squared_norm_sum_main_multivariable_approximation d) := by
      rw [← hT'.1 d]
      exact integral_congr_ae_on_set _ fun y hy => by rw [hd y hy]
    set h_k_witness : ℂ := ∑ I, d I * ∏ m, principal_minor_determinant (curry_fin_prod_fin l g I m) with xi_ne_zero
    refine ⟨h_k_witness * N.det ^ l, fun y hy => ?_, ?_⟩
    · have hA : (Matrix.of fun i j => h' i (y j)).det =
          N.det * (Matrix.of fun i j => h i (y j)).det := by
        rw [← Matrix.det_transpose N, ← Matrix.det_mul]
        congr 1
        ext i j
        simp [Matrix.mul_apply, hh']
      calc alternation_sum G y = ∑ σ : Fin l → Equiv.Perm (Fin g),
            ∑ I, d I * ((∏ m, (Equiv.Perm.sign (σ m) : ℂ)) *
            ∏ j, h' (I j) (y (σ (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2))) := by
            unfold alternation_sum
            refine Finset.sum_congr rfl fun σ _ => ?_
            rw [hd (fun j => y (σ (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2))
              (fun j => hy _), Finset.mul_sum]
            exact Finset.sum_congr rfl fun I _ => by ring
        _ = ∑ I, d I * ∑ σ : Fin l → Equiv.Perm (Fin g), (∏ m, (Equiv.Perm.sign (σ m) : ℂ)) *
            ∏ j, h' (I j) (y (σ (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2)) := by
            rw [Finset.sum_comm]
            simp_rw [Finset.mul_sum]
        _ = ∑ I, d I * ((∏ m, principal_minor_determinant (curry_fin_prod_fin l g I m)) *
            (Matrix.of fun i j => h' i (y j)).det ^ l) := by
            refine Finset.sum_congr rfl fun I _ => ?_
            rw [perm_sum_det_identity]
            simp_rw [submatrix_det_factorization]
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        _ = h_k_witness * N.det ^ l * (Matrix.of fun i j => h i (y j)).det ^ l := by
            rw [hA, mul_pow, xi_ne_zero, Finset.sum_mul, Finset.sum_mul]
            exact Finset.sum_congr rfl fun I _ => by ring
    · have hnorm : ‖h_k_witness * N.det ^ l‖ ^ 2 * H.det.re ^ l = ‖h_k_witness‖ ^ 2 := by
        rw [norm_mul, norm_pow]
        have e : (‖h_k_witness‖ * ‖N.det‖ ^ l) ^ 2 * H.det.re ^ l =
            ‖h_k_witness‖ ^ 2 * (‖N.det‖ ^ 2 * H.det.re) ^ l := by ring
        rw [e, det_bound_divisibility, one_pow, mul_one]
      have h1 : ‖h_k_witness‖ ≤ ∑ I, ‖d I‖ * ‖∏ m, principal_minor_determinant (curry_fin_prod_fin l g I m)‖ := by
        rw [xi_ne_zero]
        refine (norm_sum_le _ _).trans (le_of_eq ?_)
        simp_rw [norm_mul]
      have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun I => ‖d I‖)
        (fun I => ‖∏ m, principal_minor_determinant (curry_fin_prod_fin l g I m)‖)
      have h3 : ∑ I : Fin (l * g) → Fin g, ‖∏ m, principal_minor_determinant (curry_fin_prod_fin l g I m)‖ ^ 2 =
          (g.factorial : ℝ) ^ l := by
        simp_rw [norm_prod, ← Finset.prod_pow]
        rw [product_sum_factorization_hahn_series_approximation (fun f => ‖principal_minor_determinant f‖ ^ 2), sum_principal_minor_norm_sq]
      have hcs : ‖h_k_witness‖ ^ 2 ≤ (g.factorial : ℝ) ^ l * squared_norm_sum_main_multivariable_approximation d := by
        calc ‖h_k_witness‖ ^ 2 ≤ (∑ I, ‖d I‖ * ‖∏ m, principal_minor_determinant (curry_fin_prod_fin l g I m)‖) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) h1 2
          _ ≤ _ := h2
          _ = (g.factorial : ℝ) ^ l * squared_norm_sum_main_multivariable_approximation d := by rw [h3, mul_comm]; rfl
      rw [hnorm, top_val_eq]
      calc ENNReal.ofReal (‖h_k_witness‖ ^ 2) ≤ ENNReal.ofReal ((g.factorial : ℝ) ^ l * squared_norm_sum_main_multivariable_approximation d) :=
            ENNReal.ofReal_le_ofReal hcs
        _ = (g.factorial : ℝ≥0∞) ^ l * ENNReal.ofReal (squared_norm_sum_main_multivariable_approximation d) := by
            rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity),
              ENNReal.ofReal_natCast]

end bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main_3
