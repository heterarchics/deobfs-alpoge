module
public import Proofs.height_bound_degree_split
public import Proofs.double_exponential_growth_bounds
public import Proofs.jacobian_determinant_ratio
public import Proofs.auxiliary_vanishing_order
public import Proofs.constant_coeff_nonvanishing
public import Proofs.polynomial_growth_bounds
public import Proofs.jacobian_adjugate_degree_bound
import Proofs.poly_representation_theta

@[expose] public section


noncomputable section
namespace valuation_height_bounds_3.derivations_and_power_series_independence
open NumberField Height Module MvPolynomial

theorem constant_coeff_nonzero_derivations_and_power_series_independence {g : ℕ} {k : Type} [Field k] [NumberField k] {θ : k}
    {r : ℕ} {w_type : Type} [Fintype w_type] {ρ : w_type → MvPolynomial (Fin (r + 1)) k} (ω : gluing_data ρ)
    (hD : bounded_complexity_condition_derivation_height_main g θ ρ ω) {F : Type} [Field F] [Algebra k F] (o : Fin (r + 1)) {ι : Type}
    [Fintype ι] (T : Finset ι)
    (poly_ring : ι → MvPolynomial ι ℤ) (x : ι → F) (hx : bounded_height_framework.V.algebraic_independence_bounding.jacobian_nondegeneracy_algebraic_independence_bounding T poly_ring x) (m : ℕ)
    (hm : ∀ i ∉ T, bounded_height_framework.V.algebraic_independence_bounding.bounded_height_number_field_structure m (poly_ring i)) (hcard : Fintype.card ι ≤ m) (hgm : g ≤ m)
    (witt_index_inr_inr_inr_inl : Fin (r + 1) → ι) (n_dim : ι) (linear_term_eq : x n_dim = algebraMap k F θ) (w : ι → MvPowerSeries T F)
    (hw0 : ∀ l, MvPowerSeries.constantCoeff (w l) = x l)
    (h_w_mem_t : ∀ t : T, w t = algebraMap F (MvPowerSeries T F) (x t) + MvPowerSeries.X t)
    (hw : ∀ i ∉ T, aeval w (poly_ring i) = 0) (wt_eq_prod_formula : w n_dim = algebraMap F (MvPowerSeries T F) (x n_dim))
    (hnew : ∀ h : MvPolynomial ι ℤ, bounded_height_framework.V.algebraic_independence_bounding.bounded_height_number_field_structure (algebraic_independence_bounding.tower_double_exponential_extension_existence_and_growth_bounds m) h →
      aeval (fun i => algebraMap _ (FractionRing (MvPowerSeries T F)) (w i)) h ≠ 0 →
        aeval x h ≠ 0)
    {n : ℕ} (ν : Fin n ≃ T) (I : Fin n → Fin ω.g) (hI : jacobian_determinant_derivations_and_power_series_independence ω o w witt_index_inr_inr_inr_inl ν I ≠ 0) :
    MvPowerSeries.constantCoeff (jacobian_determinant_derivations_and_power_series_independence ω o w witt_index_inr_inr_inr_inl ν I) ≠ 0 := by
  classical
  obtain ⟨J, A, left_kernel_of_one_minus_eps, hA, hJx, comap_eq_p⟩ :=
    schmidt_bunnell_jacobian.jacobi_analytic_dependence_degree_bound T poly_ring x hx m hm hcard w h_w_mem_t hw
  have hn : n ≤ m := by
    rw [← Fintype.card_fin n, Fintype.card_congr ν, Fintype.card_coe]
    exact T.card_le_univ.trans hcard
  have hm1 : 1 ≤ m := by have := hD.r_plus_one_le_g; omega
  have hs := power_series_vanishing_and_divisibility.auxiliary_vanishing_order_n (arithmetic_expression_p_a_N := A) hD hgm o witt_index_inr_inr_inr_inl n_dim linear_term_eq wt_eq_prod_formula hA comap_eq_p ν I
  exact hs.constant_coeff_nonvanishing_criterion hw0 hJx hI fun P hP =>
    hnew P (hP.mono (power_series_vanishing_and_divisibility.quadratic_bound_in_n_m hm1 hn))

theorem jacobian_det_constant_coeff_nonzero {g : ℕ} {k : Type} [Field k]
    [NumberField k] {θ : k} {r : ℕ} {w_type : Type} [Fintype w_type]
    {ρ : w_type → MvPolynomial (Fin (r + 1)) k} (ω : gluing_data ρ) (hD : bounded_complexity_condition_derivation_height_main g θ ρ ω)
    {F : Type} [Field F] [Algebra k F] (o : Fin (r + 1)) {ι : Type} [Fintype ι] (T : Finset ι)
    (poly_ring : ι → MvPolynomial ι ℤ) (x : ι → F)
    (hx : bounded_height_framework.V.algebraic_independence_bounding.jacobian_nondegeneracy_algebraic_independence_bounding T poly_ring x) (m : ℕ) (hm : ∀ i ∉ T, bounded_height_framework.V.algebraic_independence_bounding.bounded_height_number_field_structure m (poly_ring i))
    (hcard : Fintype.card ι ≤ m) (hgm : g ≤ m) (witt_index_inr_inr_inr_inl : Fin (r + 1) → ι) (n_dim : ι)
    (linear_term_eq : x n_dim = algebraMap k F θ) (w : ι → MvPowerSeries T F)
    (hw0 : ∀ l, MvPowerSeries.constantCoeff (w l) = x l)
    (h_w_mem_t : ∀ t : T, w t = algebraMap F (MvPowerSeries T F) (x t) + MvPowerSeries.X t)
    (hw : ∀ i ∉ T, aeval w (poly_ring i) = 0) (wt_eq_prod_formula : w n_dim = algebraMap F (MvPowerSeries T F) (x n_dim))
    (hnew : ∀ h : MvPolynomial ι ℤ, bounded_height_framework.V.algebraic_independence_bounding.bounded_height_number_field_structure (algebraic_independence_bounding.tower_double_exponential_extension_existence_and_growth_bounds m) h →
      aeval (fun i => algebraMap _ (FractionRing (MvPowerSeries T F)) (w i)) h ≠ 0 →
        aeval x h ≠ 0)
    {n : ℕ} (ν : Fin n ≃ T) (I₀ : Fin n → Fin ω.g)
    (h₀ : MvPowerSeries.constantCoeff (jacobian_determinant_derivations_and_power_series_independence ω o w witt_index_inr_inr_inr_inl ν I₀) ≠ 0) {c : ℕ}
    (R : Fin c → Fin n → Fin ω.g) (C : Fin c → T)
    (hR : (Matrix.of fun i j =>
      MvPowerSeries.pderiv (C j) (jacobian_ratio ω o w witt_index_inr_inr_inr_inl ν I₀ (R i))).det ≠ 0) :
    MvPowerSeries.constantCoeff (Matrix.of fun i j =>
      MvPowerSeries.pderiv (C j) (jacobian_ratio ω o w witt_index_inr_inr_inr_inl ν I₀ (R i))).det ≠ 0 := by
  classical
  obtain ⟨J, A, left_kernel_of_one_minus_eps, hA, hJx, comap_eq_p⟩ :=
    schmidt_bunnell_jacobian.jacobi_analytic_dependence_degree_bound T poly_ring x hx m hm hcard w h_w_mem_t hw
  have hTm : T.card ≤ m := T.card_le_univ.trans hcard
  have hn : n ≤ m := by
    rw [← Fintype.card_fin n, Fintype.card_congr ν, Fintype.card_coe]
    exact hTm
  have hm1 : 1 ≤ m := by have := hD.r_plus_one_le_g; omega
  have hC : Function.Injective C := by
    intro i j hij
    by_contra kernel_nonzero
    exact hR (Matrix.det_zero_of_column_eq kernel_nonzero fun l => by simp [hij])
  have hc : c ≤ m := by
    have h := Fintype.card_le_of_injective C hC
    rw [Fintype.card_fin, Fintype.card_coe] at h
    exact h.trans hTm
  set μ := jacobian_determinant_derivations_and_power_series_independence ω o w witt_index_inr_inr_inr_inl ν
  have hs := fun I => power_series_vanishing_and_divisibility.auxiliary_vanishing_order_n (arithmetic_expression_p_a_N := A) hD hgm o witt_index_inr_inr_inr_inl n_dim linear_term_eq wt_eq_prod_formula hA comap_eq_p ν I
  have det_bound_divisibility := power_series_vanishing_and_divisibility.field_extension_data.det (M := Matrix.of fun i j =>
      μ I₀ * MvPowerSeries.pderiv (C j) (μ (R i)) - μ (R i) * MvPowerSeries.pderiv (C j) (μ I₀))
    fun i j => ((hs I₀).mul ((hs (R i)).bounded_pderiv hcard left_kernel_of_one_minus_eps hA comap_eq_p (C j))).sub_2
      ((hs (R i)).mul ((hs I₀).bounded_pderiv hcard left_kernel_of_one_minus_eps hA comap_eq_p (C j)))
  have heq : (Matrix.of fun i j =>
      μ I₀ * MvPowerSeries.pderiv (C j) (μ (R i)) - μ (R i) * MvPowerSeries.pderiv (C j) (μ I₀)) =
      (μ I₀ ^ 2) • Matrix.of fun i j =>
        MvPowerSeries.pderiv (C j) (jacobian_ratio ω o w witt_index_inr_inr_inr_inl ν I₀ (R i)) := by
    refine Matrix.ext fun i j => ?_
    simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, jacobian_ratio]
    rw [power_series_vanishing_and_divisibility.pderiv_quotient_rule h₀]
  rw [heq, Matrix.det_smul, Fintype.card_fin] at det_bound_divisibility
  have hu : IsUnit ((μ I₀ ^ 2) ^ c) :=
    ((MvPowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr h₀)).pow 2).pow c
  have hcc := det_bound_divisibility.constant_coeff_nonvanishing_criterion hw0 hJx (fun h0 => hR (hu.mul_right_eq_zero.mp h0))
    fun P hP =>
      hnew P (hP.mono (power_series_vanishing_and_divisibility.triple_nested_polynomial_bound hm1 hn hc))
  rw [map_mul] at hcc
  exact right_ne_zero_of_mul hcc

end valuation_height_bounds_3.derivations_and_power_series_independence
