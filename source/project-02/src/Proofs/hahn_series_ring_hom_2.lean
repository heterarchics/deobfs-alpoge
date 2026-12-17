import Proofs.hensel_dvr_implications

noncomputable section

open NumberField MvPolynomial Module
open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main.laurent_series_map_properties
open integral_covering_and_lifting

section Map

variable {R S : Type} [CommRing R] [CommRing S]

private def map_data (φ : R →+* S) : R⸨X⸩ →+* S⸨X⸩ where
  toFun f := f.map φ
  map_one' := by ext n; simp [HahnSeries.coeff_one]
  map_mul' x y := HahnSeries.map_mul (f := (φ : R →ₙ+* S))
  map_zero' := by ext n; simp
  map_add' x y := by ext n; simp

private lemma hahn_series_map_coeff_laurent_series_map_properties (φ : R →+* S) (f : R⸨X⸩) (n : ℤ) : (map_data φ f).coeff n = φ (f.coeff n) := rfl

private lemma hahn_series_map_const (φ : R →+* S) (r : R) : map_data φ (HahnSeries.C r) = HahnSeries.C (φ r) :=
  HahnSeries.map_C r φ

private lemma laurent_derivative_coeff_laurent_series_map_coefficients (f : R⸨X⸩) (n : ℤ) :
    (LaurentSeries.derivative R f).coeff n = (n + 1) • f.coeff (n + 1) := by
  have := LaurentSeries.derivative_iterate_coeff (R := R) 1 f n
  simp only [Function.iterate_one] at this
  rw [this]
  simp

private lemma algebra_map_hahn_series_fiber_integral_analyticity (r : R) : algebraMap R R⸨X⸩ r = HahnSeries.C r := by
  rw [HahnSeries.algebraMap_apply']
  simp

private lemma laurent_map_commutes_with_derivative (φ : R →+* S) (f : R⸨X⸩) :
    map_data φ (LaurentSeries.derivative R f) = LaurentSeries.derivative S (map_data φ f) := by
  ext n
  simp only [hahn_series_map_coeff_laurent_series_map_properties, laurent_derivative_coeff_laurent_series_map_coefficients, map_zsmul]

private lemma hahn_series_map_ring_hom_aeval {σ : Type} (φ : R →+* S) (Y : σ → R⸨X⸩) (P : MvPolynomial σ R) :
    map_data φ (aeval Y P) = aeval (fun i => map_data φ (Y i)) (map φ P) := by
  rw [aeval_def, aeval_def, eval₂_map, eval₂_comp_left]
  congr 1
  ext r : 1
  simp only [RingHom.comp_apply, algebra_map_hahn_series_fiber_integral_analyticity, hahn_series_map_const]

private lemma laurent_map_injective_for_fields {K L : Type} [Field K] [Field L] (φ : K →+* L) : Function.Injective (map_data φ) := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  ext n
  have := congrArg (fun g : L⸨X⸩ => g.coeff n) hf
  simpa [hahn_series_map_coeff_laurent_series_map_properties] using this

private lemma cross_product_commutes_with_ring_map {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (u w : Fin 3 → A) :
    crossProduct (fun i => f (u i)) (fun i => f (w i)) = fun i => f (crossProduct u w i) := by
  ext i; fin_cases i <;> simp [cross_apply]

end Map

theorem main_valuation_bound_laurent_series_map_properties {δ : ℕ} {Δ : MvPolynomial (Fin 3 →₀ ℕ) ℤ} (hδ : 3 ≤ δ) (hΔ : delta_polynomial_smooth_singularity_equivalence δ Δ)
    (gb : simple_derivative_bound) (inf : laurent_series_analysis) {E : Type} [Field E] [NumberField E] (v : InfinitePlace E)
    (G : quotient_etale_pderiv_vanishing E) (hG : G.IsHomogeneous δ) (hs : nonzero_solution_implies_nonvanishing_jacobian G) (a : E) (ha0 : a ≠ 0)
    (ha : ∀ m, v (a * G.coeff m) ≤ 1) (x : Fin 3 → E) (hx : x ≠ 0) (X' : Fin 3 → E⸨X⸩) (ρ' c y z : E⸨X⸩)
    (n : ℕ) (H H' : quotient_etale_pderiv_vanishing E) (hb : hensel_lift_data G x X' ρ') (hy1 : leading_term_at_k (2 * genus_2 δ) y)
    (coordinate_satisfies_H : leading_term_at_k (2 * genus_2 δ + 1) z) (hy : bounded_support_step {t | v t ≤ 1} y) (hz : bounded_support_step {t | v t ≤ 1} z)
    (hc : c ≠ 0) (c_le_x : ∀ j, c * X' j ∈ Algebra.adjoin E {y, z}) (hH : H.IsHomogeneous n)
    (h_apply_27 : H'.IsHomogeneous n) (kernel_nonzero : aeval X' H' ≠ 0) (heq : y * aeval X' H' = z * aeval X' H) :
    v (gen_element_of_index_schanuel_main_existence Δ (C a * G)) ≤ 2 ^ (3 * δ) ^ 5 ∧
      ((⨆ i, v (x i)) ^ (δ - 3) * v (ρ'.coeff 0) / v a) ^ 2 * v (gen_element_of_index_schanuel_main_existence Δ (C a * G)) ≤
        (10 ^ 4 * δ) ^ 2 * 2 ^ (3 * δ) ^ 7 := by
  set φ : E →+* ℂ := v.embedding
  have frame_derivative_formula : ∀ t, v t = ‖φ t‖ := fun t => (InfinitePlace.norm_embedding_eq v t).symm
  set Φ := map_data φ with hΦ
  have card_bound_12 : ∀ r, Φ (HahnSeries.C r) = HahnSeries.C (φ r) := hahn_series_map_const φ
  have h_coeff_eq_10 : ∀ (f : E⸨X⸩) k, (Φ f).coeff k = φ (f.coeff k) := hahn_series_map_coeff_laurent_series_map_properties φ
  have phi_cont_diff : ∀ (Y : Fin 3 → E⸨X⸩) (P : quotient_etale_pderiv_vanishing E), Φ (aeval Y P) = aeval (fun i => Φ (Y i)) (map φ P) :=
    hahn_series_map_ring_hom_aeval φ
  have h_nat_degree_le : ∀ f, Φ (LaurentSeries.derivative E f) = LaurentSeries.derivative ℂ (Φ f) := laurent_map_commutes_with_derivative φ
  have h_phi_y : Function.Injective Φ := laurent_map_injective_for_fields φ
  set Gc : quotient_etale_pderiv_vanishing ℂ := map φ (C a * G)
  have h_continuous_on_4 : Gc.IsHomogeneous δ := by
    exact (hG.C_mul a).map φ
  have h_deg : ∀ m, ‖Gc.coeff m‖ ≤ 1 := by
    intro m
    simp only [Gc, coeff_map, coeff_C_mul]
    rw [← frame_derivative_formula]; exact ha m
  have complex_sign_to_zmod2 : gen_element_of_index_schanuel_main_existence Δ Gc = φ (gen_element_of_index_schanuel_main_existence Δ (C a * G)) := by
    unfold gen_element_of_index_schanuel_main_existence
    simp only [Gc, coeff_map]
    rw [aeval_def, aeval_def, eval₂_comp_left]
    congr 1
    exact RingHom.ext_int _ _
  have val_evaluate_eq : v (gen_element_of_index_schanuel_main_existence Δ (C a * G)) = ‖gen_element_of_index_schanuel_main_existence Δ Gc‖ := by rw [complex_sign_to_zmod2, frame_derivative_formula]
  refine ⟨?_, ?_⟩
  · rw [val_evaluate_eq]; exact (gb δ Δ hδ hΔ Gc 0 h_continuous_on_4 h_deg).1
  have hφa : φ a ≠ 0 := (map_ne_zero φ).2 ha0
  have eval2_homogeneous_scaling_compatible_embedding_lifting : nonzero_solution_implies_nonvanishing_jacobian Gc := by
    intro L _ ρ w h0 hpd
    have h_tsupport_subset_2 : (ρ.comp φ) a ≠ 0 := by simpa using (map_ne_zero ρ).2 hφa
    apply hs L (ρ.comp φ) w
    · simp only [Gc, eval₂_map, eval₂_mul, eval₂_C] at h0
      exact (mul_eq_zero.mp h0).resolve_left h_tsupport_subset_2
    · intro i
      have := hpd i
      simp only [Gc, pderiv_map, pderiv_C_mul, eval₂_map, eval₂_mul, eval₂_C] at this
      exact (mul_eq_zero.mp this).resolve_left h_tsupport_subset_2
  set continuous_x : Fin 3 → ℂ⸨X⸩ := fun i => Φ (X' i) with h_analytic_at_3
  set h_radius_4 : ℂ⸨X⸩ := HahnSeries.C (φ a)⁻¹ * Φ ρ' with h_teichmuller_mem
  have log_height_eq_2 : ∀ i, braid_vector Gc continuous_x i = HahnSeries.C (φ a) * Φ (braid_vector G X' i) := by
    intro i
    have : braid_vector Gc continuous_x i = Φ (aeval X' (pderiv i (C a * G))) := by
      simp only [braid_vector, Gc, pderiv_map, continuous_x]; rw [phi_cont_diff]
    rw [this, pderiv_C_mul]
    simp only [map_mul, aeval_C, algebra_map_hahn_series_fiber_integral_analyticity, card_bound_12]
    rfl
  have hbc : hensel_lift_data Gc (φ ∘ x) continuous_x h_radius_4 := by
    obtain ⟨h1, h2, h3, h4, h5⟩ := hb
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp only [Gc, continuous_x]
      rw [← phi_cont_diff, map_mul, aeval_C, h1, mul_zero, map_zero]
    · intro i
      refine ⟨?_, fun n hn => ?_⟩
      · simp [continuous_x, h_coeff_eq_10, (h2 i).1]
      · simp [continuous_x, h_coeff_eq_10, (h2 i).2 n hn]
    · intro n hn
      simp [h_radius_4, HahnSeries.C_mul_eq_smul, h_coeff_eq_10, h3 n hn]
    · simp only [h_radius_4, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul]
      exact isUnit_iff_ne_zero.mpr (mul_ne_zero (inv_ne_zero hφa) ((map_ne_zero φ).2 h4.ne_zero))
    · have hd : (fun i => LaurentSeries.derivative ℂ (continuous_x i)) =
          fun i => Φ (LaurentSeries.derivative E (X' i)) := by
        funext i; simp only [continuous_x]; rw [h_nat_degree_le]
      rw [hd, h_analytic_at_3, cross_product_commutes_with_ring_map]
      funext i
      have := congrFun h5 i
      simp only [Pi.smul_apply, smul_eq_mul] at this ⊢
      rw [this, log_height_eq_2, map_mul]
      have hC : HahnSeries.C (φ a)⁻¹ * HahnSeries.C (φ a) = (1 : ℂ⸨X⸩) := by
        rw [← map_mul, inv_mul_cancel₀ hφa, map_one]
      linear_combination (-(Φ ρ' * Φ (braid_vector G X' i))) * hC
  have hxc : (φ ∘ x) ≠ 0 := by
    intro h; apply hx; funext i
    have := congrFun h i
    simpa using this
  have hyc : leading_term_at_k (2 * genus_2 δ) (Φ y) :=
    ⟨by rw [h_coeff_eq_10, hy1.1, map_one], fun n hn => by rw [h_coeff_eq_10, hy1.2 n hn, map_zero]⟩
  have coeff_complex_height_bound : leading_term_at_k (2 * genus_2 δ + 1) (Φ z) :=
    ⟨by rw [h_coeff_eq_10, coordinate_satisfies_H.1, map_one], fun n hn => by rw [h_coeff_eq_10, coordinate_satisfies_H.2 n hn, map_zero]⟩
  have hy_witness : bounded_support_step {w : ℂ | ‖w‖ ≤ 1} (Φ y) := fun k => by
    show ‖(Φ y).coeff k‖ ≤ 1
    rw [h_coeff_eq_10, ← frame_derivative_formula]; exact hy k
  have h_witness_141 : bounded_support_step {w : ℂ | ‖w‖ ≤ 1} (Φ z) := fun k => by
    show ‖(Φ z).coeff k‖ ≤ 1
    rw [h_coeff_eq_10, ← frame_derivative_formula]; exact hz k
  have hcc : Φ c ≠ 0 := fun h => hc (h_phi_y (by rw [h, map_zero]))
  have hadj : ∀ f ∈ Algebra.adjoin E ({y, z} : Set E⸨X⸩),
      Φ f ∈ Algebra.adjoin ℂ ({Φ y, Φ z} : Set ℂ⸨X⸩) := by
    intro f hf
    induction hf using Algebra.adjoin_induction with
    | mem f hf =>
      rcases hf with rfl | rfl
      · exact Algebra.subset_adjoin (by simp)
      · exact Algebra.subset_adjoin (by simp)
    | algebraMap e =>
      rw [algebra_map_hahn_series_fiber_integral_analyticity, hahn_series_map_const, ← algebra_map_hahn_series_fiber_integral_analyticity]
      exact Subalgebra.algebraMap_mem _ _
    | add f g _ _ hf hg => rw [map_add]; exact add_mem hf hg
    | mul f g _ _ hf hg => rw [map_mul]; exact mul_mem hf hg
  have compact_space_of_map : ∀ j, Φ c * continuous_x j ∈ Algebra.adjoin ℂ ({Φ y, Φ z} : Set ℂ⸨X⸩) := fun j => by
    simp only [continuous_x]; rw [← map_mul]; exact hadj _ (c_le_x j)
  have aeval_map_ne_zero : aeval continuous_x (map φ H') ≠ 0 := by
    simp only [continuous_x]; rw [← phi_cont_diff]
    intro h; exact kernel_nonzero (h_phi_y (by rw [h, map_zero]))
  have phi_y_aeval_eq : Φ y * aeval continuous_x (map φ H') = Φ z * aeval continuous_x (map φ H) := by
    simp only [continuous_x]; rw [← phi_cont_diff, ← phi_cont_diff, ← map_mul, ← map_mul, heq]
  have h_monomial_decomp : (0 : ℝ) < 2 ^ (3 * δ) ^ 7 := by positivity
  set m := Real.sqrt (‖gen_element_of_index_schanuel_main_existence Δ Gc‖ / 2 ^ (3 * δ) ^ 7)
  have hm : ∀ w : Fin 3 → ℂ, ‖w‖ = 1 → eval w Gc = 0 → m ≤ ‖braid_vector Gc w‖ := by
    intro w hw h0
    have := (gb δ Δ hδ hΔ Gc w h_continuous_on_4 h_deg).2 hw h0
    calc m ≤ Real.sqrt (‖braid_vector Gc w‖ ^ 2) :=
          Real.sqrt_le_sqrt ((div_le_iff₀ h_monomial_decomp).2 (by rw [mul_comm]; exact this))
      _ = ‖braid_vector Gc w‖ := Real.sqrt_sq (norm_nonneg _)
  have key := inf δ (2 * genus_2 δ) n Gc (map φ H) (map φ H') (φ ∘ x) continuous_x h_radius_4 (Φ c) (Φ y) (Φ z) m hδ h_continuous_on_4 eval2_homogeneous_scaling_compatible_embedding_lifting hxc
    hbc hyc coeff_complex_height_bound hy_witness h_witness_141 hcc compact_space_of_map (hH.map φ) (h_apply_27.map φ) aeval_map_ne_zero phi_y_aeval_eq hm
  have hS : 0 ≤ ⨆ i, v (x i) := Real.iSup_nonneg fun i => by rw [frame_derivative_formula]; exact norm_nonneg _
  have hnx : ‖φ ∘ x‖ = ⨆ i, v (x i) := by
    apply le_antisymm
    · refine (pi_norm_le_iff_of_nonneg hS).2 fun i => ?_
      rw [Function.comp_apply, ← frame_derivative_formula]
      exact le_ciSup (f := fun i => v (x i)) (Finite.bddAbove_range _) i
    · refine ciSup_le fun i => ?_
      rw [frame_derivative_formula]; exact norm_le_pi_norm (φ ∘ x) i
  have h_delta_bound_3 : ‖h_radius_4.coeff 0‖ = v (ρ'.coeff 0) / v a := by
    simp only [h_radius_4, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul, h_coeff_eq_10, norm_mul,
      norm_inv, frame_derivative_formula]
    ring
  rw [hnx, h_delta_bound_3] at key
  rw [val_evaluate_eq]
  have hA : 0 ≤ (⨆ i, v (x i)) ^ (δ - 3) * v (ρ'.coeff 0) / v a := by
    have h1 : 0 ≤ v (ρ'.coeff 0) := by rw [frame_derivative_formula]; exact norm_nonneg _
    have h2 : 0 ≤ v a := by rw [frame_derivative_formula]; exact norm_nonneg _
    exact div_nonneg (mul_nonneg (pow_nonneg hS _) h1) h2
  have v_le_bound_expr : (⨆ i, v (x i)) ^ (δ - 3) * v (ρ'.coeff 0) / v a * m ≤ 10 ^ 4 * δ := by
    rw [mul_div_assoc]; exact key
  have hsq := pow_le_pow_left₀ (mul_nonneg hA (Real.sqrt_nonneg _)) v_le_bound_expr 2
  rw [mul_pow, Real.sq_sqrt (div_nonneg (norm_nonneg _) h_monomial_decomp.le)] at hsq
  calc ((⨆ i, v (x i)) ^ (δ - 3) * v (ρ'.coeff 0) / v a) ^ 2 * ‖gen_element_of_index_schanuel_main_existence Δ Gc‖
      = ((⨆ i, v (x i)) ^ (δ - 3) * v (ρ'.coeff 0) / v a) ^ 2 * (‖gen_element_of_index_schanuel_main_existence Δ Gc‖ / (2 : ℝ) ^ (3 * δ) ^ 7) *
          (2 : ℝ) ^ (3 * δ) ^ 7 := by field_simp
    _ ≤ ((10 : ℝ) ^ 4 * δ) ^ 2 * (2 : ℝ) ^ (3 * δ) ^ 7 := by gcongr

end bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main.laurent_series_map_properties
