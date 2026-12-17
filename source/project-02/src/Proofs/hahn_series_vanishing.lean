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

namespace hahn_vanishing_order

theorem hahn_order_preserved {x : ℂ⸨X⸩} {n : ℤ} (hx : ∀ m < n, x.coeff m = 0) (hn : x.coeff n ≠ 0) :
    x.order = n := by
  have h0 : x ≠ 0 := HahnSeries.ne_zero_of_coeff_ne_zero hn
  refine le_antisymm (HahnSeries.order_le_of_coeff_ne_zero hn) (not_lt.1 fun h => ?_)
  have := HahnSeries.leadingCoeff_ne_zero.2 h0
  rw [HahnSeries.leadingCoeff_eq, hx _ h] at this
  exact this rfl

theorem product_coeff_at_sum_of_orders {x y : ℂ⸨X⸩} {n n' : ℤ} {a b : ℂ} (hx : ∀ m < n, x.coeff m = 0)
    (hxn : x.coeff n = a) (ha : a ≠ 0) (hy : ∀ m < n', y.coeff m = 0) (h_y_pow_ne_zero : y.coeff n' = b)
    (hb : b ≠ 0) : (∀ m < n + n', (x * y).coeff m = 0) ∧ (x * y).coeff (n + n') = a * b := by
  have j_invariant_formula := hahn_order_preserved hx (hxn ▸ ha)
  have growth_bound_member := hahn_order_preserved hy (h_y_pow_ne_zero ▸ hb)
  have hl : x.leadingCoeff * y.leadingCoeff = a * b := by
    rw [HahnSeries.leadingCoeff_eq, HahnSeries.leadingCoeff_eq, j_invariant_formula, growth_bound_member, hxn, h_y_pow_ne_zero]
  have hxy := HahnSeries.order_mul_of_ne_zero (x := x) (y := y)
    (by rw [hl]; exact mul_ne_zero ha hb)
  refine ⟨fun m hm => HahnSeries.coeff_eq_zero_of_lt_order (by rw [hxy, j_invariant_formula, growth_bound_member]; exact hm), ?_⟩
  rw [← j_invariant_formula, ← growth_bound_member, HahnSeries.coeff_mul_order_add_order, hl]

theorem power_product_valuation_bound {φ : ℂ⸨X⸩} {k : ℕ} (h : integral_covering_and_lifting.leading_term_at_k k φ) (m : ℕ) :
    (∀ n < -(k * m : ℤ), (φ ^ m).coeff n = 0) ∧ (φ ^ m).coeff (-(k * m : ℤ)) = 1 := by
  induction m with
  | zero =>
    refine ⟨fun n hn => ?_, by simp⟩
    rw [pow_zero, HahnSeries.coeff_one]
    split_ifs <;> first | omega | rfl
  | succ m ih =>
    have := product_coeff_at_sum_of_orders ih.1 ih.2 one_ne_zero h.2 h.1 one_ne_zero
    rw [pow_succ]
    have e : -(k * m : ℤ) + -(k : ℤ) = -(k * (m + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [e, one_mul] at this
    exact this

theorem scalar_mul_coeff_hahn_series (r : ℂ) (y : ℂ⸨X⸩) (n : ℤ) :
    (algebraMap ℂ ℂ⸨X⸩ r * y).coeff n = r * y.coeff n := by
  simp [HahnSeries.algebraMap_apply']

theorem aeval_nonvanishing {φ : ℂ⸨X⸩} {k : ℕ} (h : integral_covering_and_lifting.leading_term_at_k k φ) (hk : 0 < k) {D : ℂ[X]}
    (hD : D ≠ 0) : aeval φ D ≠ 0 := by
  intro h0
  have hc := congrArg (fun y : ℂ⸨X⸩ => y.coeff (-(k * D.natDegree : ℤ))) h0
  simp only [aeval_eq_sum_range, HahnSeries.coeff_sum, Algebra.smul_def, scalar_mul_coeff_hahn_series,
    HahnSeries.coeff_zero] at hc
  rw [Finset.sum_eq_single D.natDegree] at hc
  · rw [(power_product_valuation_bound h _).2, mul_one] at hc
    exact hD (Polynomial.leadingCoeff_eq_zero.1 hc)
  · intro i hi kernel_nonzero
    have hlt : i < D.natDegree := by
      have := Finset.mem_range.1 hi; omega
    have : (k : ℤ) * i < k * D.natDegree :=
      mul_lt_mul_of_pos_left (by exact_mod_cast hlt) (by exact_mod_cast hk)
    rw [(power_product_valuation_bound h i).1 (-(k * D.natDegree : ℤ)) (by omega), mul_zero]
  · intro hn; exact absurd (Finset.mem_range.2 (Nat.lt_succ_self _)) hn

theorem order_of_vanishing_series {φ : ℂ⸨X⸩} {k : ℕ} (h : integral_covering_and_lifting.leading_term_at_k k φ) : φ.order = -(k : ℤ) :=
  hahn_order_preserved h.2 (by rw [h.1]; exact one_ne_zero)


theorem local_ring_element_coeff_vanishing {g : ℕ} {C : step_function_structure_matrix_step_filtration_foundations ℂ g} (hV : C.good_hypotheses) (hX : C.global_zeta_properties) (a : Fin g)
    (hp : 1 ≤ to_nat_primrec C a) (sieve_nonzero_cond : to_nat_primrec C a ∈ C.cardinality_delta_norm_bounds) :
    (∀ m < (to_nat_primrec C a : ℤ) - 1, (inv_sq C a).coeff m = 0) ∧ (inv_sq C a).coeff ((to_nat_primrec C a : ℤ) - 1) = 1 := by
  refine ⟨fun m hm => ?_, ?_⟩
  · unfold inv_sq
    rw [PowerSeries.coeff_coe]
    split_ifs with h0
    · rfl
    rw [PowerSeries.coeff_mk]
    have hn : m.natAbs + 1 < to_nat_primrec C a := by omega
    have hc := hX (m.natAbs + 1) (((m.natAbs + 1 : ℕ) : ℤ) - to_nat_primrec C a) (by omega)
    simp only [step_function_structure_matrix_step_filtration_foundations.c] at hc
    rw [show ((m.natAbs + 1 : ℕ) : ℤ) - to_nat_primrec C a - ((m.natAbs + 1 : ℕ) : ℤ) = -(to_nat_primrec C a : ℤ) by ring]
      at hc
    rw [hc, if_neg (by omega), sub_zero]
  · unfold inv_sq
    rw [PowerSeries.coeff_coe, if_neg (by omega), PowerSeries.coeff_mk]
    have e : ((to_nat_primrec C a : ℤ) - 1).natAbs + 1 = to_nat_primrec C a := by omega
    rw [e, hV.zero _ sieve_nonzero_cond, if_pos rfl, HahnSeries.coeff_zero, sub_zero]

theorem charevskiy_automorphism_coeff_formula {μ : ℂˣ} {Φ : ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩} (hch : integral_covering_and_lifting.graded_automorphism μ Φ) {y : ℂ⸨X⸩} {n : ℤ}
    (hy : ∀ m < n, y.coeff m = 0) (h_y_pow_ne_zero : y.coeff n = 1) :
    (∀ m < n, (Φ y * shift_deriv (Φ (HahnSeries.single 1 1))).coeff m = 0) ∧
      (Φ y * shift_deriv (Φ (HahnSeries.single 1 1))).coeff n = ((μ ^ (n + 1) : ℂˣ) : ℂ) := by
  obtain ⟨h1, h2⟩ := hch n y hy
  have hs : ∀ m < (1 : ℤ), (HahnSeries.single (1 : ℤ) (1 : ℂ)).coeff m = 0 := fun m hm => by
    rw [HahnSeries.coeff_single_of_ne (by omega)]
  obtain ⟨h3, h4⟩ := hch 1 _ hs
  have hd : ∀ m < (0 : ℤ), (shift_deriv (Φ (HahnSeries.single 1 1))).coeff m = 0 := fun m hm => by
    simp only [shift_deriv, LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff, Nat.cast_one]
    rw [h3 (m + 1) (by omega), smul_zero]
  have moller_character_formula : (shift_deriv (Φ (HahnSeries.single 1 1))).coeff 0 = ((μ ^ (1 : ℤ) : ℂˣ) : ℂ) := by
    simp only [shift_deriv, LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff, zero_add,
      Nat.cast_one]
    rw [h4, HahnSeries.coeff_single_same, mul_one]
    simp
  have := product_coeff_at_sum_of_orders h1 (by rw [h2, h_y_pow_ne_zero, mul_one]) (Units.ne_zero _) hd moller_character_formula (Units.ne_zero _)
  rw [add_zero] at this
  refine ⟨this.1, ?_⟩
  rw [this.2, ← Units.val_mul, ← zpow_add]

theorem charevskiy_preserves_order {μ : ℂˣ} {Φ : ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩} (hch : integral_covering_and_lifting.graded_automorphism μ Φ) {y : ℂ⸨X⸩} {k : ℕ}
    (hy : integral_covering_and_lifting.leading_term_at_k k y) : (Φ y).order = -(k : ℤ) := by
  obtain ⟨h1, h2⟩ := hch _ y hy.2
  exact hahn_order_preserved h1 (by rw [h2, hy.1, mul_one]; exact Units.ne_zero _)

theorem q_cross_term (a b : ℂ) : star a * b = (1 / 4 : ℂ) * ∑ k ∈ Finset.range 4,
    Complex.I ^ k * ((‖Complex.I ^ k * a + b‖ ^ 2 : ℝ) : ℂ) := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Complex.sq_norm]
  apply Complex.ext <;>
    simp [Complex.normSq_apply, pow_succ] <;> ring

def color_branch_selection {g : ℕ} (i j : Fin g) (k : ℕ) : Fin g → ℂ := Pi.single i (Complex.I ^ k) + Pi.single j 1

theorem dot_product_single_i_k_plus_single_j {g : ℕ} (i j : Fin g) (k : ℕ) (w : Fin g → ℂ) :
    ∑ l, color_branch_selection i j k l * w l = Complex.I ^ k * w i + w j := by
  simp [color_branch_selection, add_mul, Finset.sum_add_distrib, Pi.single_apply]

open MeasureTheory in
theorem gram_matrix_positive_definite_existence {g : ℕ} {Y : Type} [MeasurableSpace Y] (μ : Measure Y) (w : Y → Fin g → ℂ)
    (hm : ∀ i, Measurable fun z => w z i)
    (hfin : ∀ c : Fin g → ℂ, ∫⁻ z, ‖∑ i, c i * w z i‖ₑ ^ 2 ∂μ < ⊤)
    (hpos : ∀ c : Fin g → ℂ, c ≠ 0 → 0 < ∫⁻ z, ‖∑ i, c i * w z i‖ₑ ^ 2 ∂μ) :
    ∃ H : Matrix (Fin g) (Fin g) ℂ, H.PosDef ∧ ∀ c : Fin g → ℂ,
      ∫⁻ z, ‖∑ i, c i * w z i‖ₑ ^ 2 ∂μ = ENNReal.ofReal (star c ⬝ᵥ H.mulVec c).re := by
  have hmeas : ∀ c : Fin g → ℂ, Measurable fun z => ∑ i, c i * w z i := fun c =>
    Finset.measurable_sum _ fun i _ => (hm i).const_mul _
  have hint : ∀ c : Fin g → ℂ, Integrable (fun z => ‖∑ i, c i * w z i‖ ^ 2) μ := by
    intro c
    refine (integrable_toReal_of_lintegral_ne_top ((hmeas c).enorm.pow_const 2).aemeasurable
      (hfin c).ne).congr (ae_of_all _ fun z => ?_)
    simp [ENNReal.toReal_pow]
  have H_product_rule : ∀ i j, Integrable (fun z => star (w z i) * w z j) μ := by
    intro i j
    have e : (fun z => star (w z i) * w z j) = fun z => (1 / 4 : ℂ) * ∑ k ∈ Finset.range 4,
        Complex.I ^ k * ((‖∑ l, color_branch_selection i j k l * w z l‖ ^ 2 : ℝ) : ℂ) := by
      funext z; simp only [dot_product_single_i_k_plus_single_j]; exact q_cross_term _ _
    rw [e]
    exact (integrable_finsetSum _ fun k _ => ((hint (color_branch_selection i j k)).ofReal).const_mul _).const_mul _
  let H : Matrix (Fin g) (Fin g) ℂ := fun i j => ∫ z, star (w z i) * w z j ∂μ
  have key : ∀ c : Fin g → ℂ,
      star c ⬝ᵥ H.mulVec c = ∫ z, ((‖∑ i, c i * w z i‖ ^ 2 : ℝ) : ℂ) ∂μ := by
    intro c
    have e1 : ∀ z, ((‖∑ i, c i * w z i‖ ^ 2 : ℝ) : ℂ) =
        ∑ i, ∑ j, star (c i) * (star (w z i) * w z j) * c j := by
      intro z
      rw [Complex.ofReal_pow, ← Complex.conj_mul', map_sum, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      simp only [map_mul, Complex.star_def]
      ring
    simp_rw [e1]
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      ((H_product_rule i j).const_mul _).mul_const _]
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => ((H_product_rule i j).const_mul _).mul_const _]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_mul_const, integral_const_mul]
    simp only [Pi.star_apply, H]
    ring
  have hasFDeriv_re_of_hasDerivAt : ∀ c : Fin g → ℂ,
      star c ⬝ᵥ H.mulVec c = ((∫ z, ‖∑ i, c i * w z i‖ ^ 2 ∂μ : ℝ) : ℂ) := by
    intro c; rw [key]; exact integral_complex_ofReal
  have h_linear_map_2 : ∀ c : Fin g → ℂ, ∫⁻ z, ‖∑ i, c i * w z i‖ₑ ^ 2 ∂μ =
      ENNReal.ofReal (∫ z, ‖∑ i, c i * w z i‖ ^ 2 ∂μ) := by
    intro c
    rw [ofReal_integral_eq_lintegral_ofReal (hint c) (ae_of_all _ fun z => by positivity)]
    refine lintegral_congr fun z => ?_
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  refine ⟨H, Matrix.posDef_iff_dotProduct_mulVec.2 ⟨?_, fun c hc => ?_⟩, fun c => ?_⟩
  · ext i j
    show star (H j i) = H i j
    simp only [H, Complex.star_def]
    rw [← integral_conj]
    congr 1; funext z
    simp [mul_comm]
  · rw [hasFDeriv_re_of_hasDerivAt, Complex.zero_lt_real]
    have := hpos c hc
    rw [h_linear_map_2] at this
    exact ENNReal.ofReal_pos.1 this
  · rw [hasFDeriv_re_of_hasDerivAt, Complex.ofReal_re, h_linear_map_2]

theorem algebraMap_mul_eq_smul_hahn (r : ℂ) (y : ℂ⸨X⸩) : algebraMap ℂ ℂ⸨X⸩ r * y = r • y := by
  ext n
  rw [HahnSeries.coeff_smul]
  simp [HahnSeries.algebraMap_apply']

open discriminant_fiber_algebra in
theorem weight_function_derivative_formula {A : Subalgebra ℂ ℂ⸨X⸩} {k : ℕ} {φ f : A} {u : integral_data k 0}
    {Δ : MvPolynomial (Fin 1) ℂ} {x : ℂ × ℂ → A →ₐ[ℂ] ℂ}
    (hsep : ∀ᶠ T in cofinite, (u.F T).Separable)
    (hbij : ∀ T, (u.F T).Separable →
      BijOn (fun x : A →ₐ[ℂ] ℂ => x f) (adjoin_element_of_sequence φ T) ((u.F T).rootSet ℂ))
    (hx : ∀ z ∈ u.def_X univ, x z φ = z.1 ∧ x z f = z.2) (y : A) (D : ℂ[X]) :
    winding_number_integral φ y D = (convex_hull_of_map u Δ).top_val (fun z => ‖x z y / D.eval z.1‖ₑ ^ 2) := by
  unfold winding_number_integral structure_with_polynomial_data.top_val
  refine Eq.trans ?_ (((volume_preserving_funUnique (Fin 1) ℂ).symm).lintegral_comp_emb
    (MeasurableEquiv.measurableEmbedding _) _)
  have hae : ∀ᵐ T : ℂ, (u.F T).Separable := by
    rw [ae_iff]
    exact (Filter.eventually_cofinite.1 hsep).measure_zero _
  refine lintegral_congr_ae ?_
  filter_upwards [hae] with T hs
  have hξ : (MeasurableEquiv.funUnique (Fin 1) ℂ).symm T = fun _ => T := by
    funext i
    rw [MeasurableEquiv.funUnique_symm_apply, Subsingleton.elim i default]
    rfl
  rw [hξ]
  have hmem : ∀ z : (convex_hull_of_map u Δ).fiber_of_p (fun _ => T), z.1 ∈ u.def_X univ ∧ z.1.1 = T := by
    intro z
    obtain ⟨h1, h2⟩ := z.2
    exact ⟨h1, congrFun h2 0⟩
  let e : (convex_hull_of_map u Δ).fiber_of_p (fun _ => T) → adjoin_element_of_sequence φ T := fun z =>
    ⟨x z.1, by simp only [adjoin_element_of_sequence, Set.mem_ofPred_eq]; rw [(hx _ (hmem z).1).1, (hmem z).2]⟩
  have hinj : Function.Injective e := by
    intro z z' h
    have h' : x z.1 = x z'.1 := congrArg Subtype.val h
    apply Subtype.ext
    have a1 := hx _ (hmem z).1
    have a2 := hx _ (hmem z').1
    refine Prod.ext ?_ ?_
    · rw [← a1.1, ← a2.1, h']
    · rw [← a1.2, ← a2.2, h']
  have hsurj : Function.Surjective e := by
    intro w
    have hr := (hbij T hs).mapsTo w.2
    have bounded_integral_power_and_root : (u.F T).IsRoot (w.1 f) := by
      rw [Polynomial.mem_rootSet] at hr
      simpa using hr.2
    have hz : ((T, w.1 f) : ℂ × ℂ) ∈ u.def_X univ := ⟨trivial, hs, bounded_integral_power_and_root⟩
    have hf : ((T, w.1 f) : ℂ × ℂ) ∈ (convex_hull_of_map u Δ).fiber_of_p (fun _ => T) := ⟨hz, rfl⟩
    refine ⟨⟨_, hf⟩, Subtype.ext ?_⟩
    have h3 := hx _ hz
    have hp : x (T, w.1 f) ∈ adjoin_element_of_sequence φ T := by
      simp only [adjoin_element_of_sequence, Set.mem_ofPred_eq]; exact h3.1
    exact (hbij T hs).injOn hp w.2 h3.2
  rw [← (Equiv.ofBijective e ⟨hinj, hsurj⟩).tsum_eq]
  refine tsum_congr fun z => ?_
  rw [(hmem z).2]
  rfl

theorem valuation_genus_zero_isomorphism (hL : entropy_admissibility) (hE : core_hypotheses_bundle) (hF : bundled_prop_structure_with_evaluation_and_reduction) (hD : valuation_implication_chain) (hFE : integrality_membership_criterion)
    {g : ℕ} (C : step_function_structure_matrix_step_filtration_foundations ℂ g) (hV : C.good_hypotheses) (hI : IsIntegrallyClosed C.ring) :
    ∃ (φ : C.ring) (D : ℂ[X]) (a : Fin g → C.ring), φ.1.order < 0 ∧
      (∀ c : Fin g → ℂ, multiplicative_homomorphism_structure φ (∑ i, c i • a i) D (∑ i, c i • inv_sq C i)) ∧
      ∃ H : Matrix (Fin g) (Fin g) ℂ, H.PosDef ∧ ∀ c : Fin g → ℂ,
        winding_number_integral φ (∑ i, c i • a i) D = ENNReal.ofReal (star c ⬝ᵥ H.mulVec c).re := by
  have orbit_separation := hE.lattice_reduction_axioms g ℂ C hV
  have hmem : ∀ j ≥ 2 * g, C.f j ∈ C.ring ∧ integral_covering_and_lifting.leading_term_at_k j (C.f j) := fun j hj =>
    (orbit_separation.2.2.2.1 j hj (C.f j)).2 ⟨0, by simp [discriminant_fiber_algebra.shift]⟩
  have hk : 0 < 2 * g + 1 := by omega
  let φ : C.ring := ⟨C.f (2 * g + 1), (hmem _ (by omega)).1⟩
  let f : C.ring := ⟨C.f (2 * g + 1 + 1), (hmem _ (by omega)).1⟩
  have h_max_ideal_prop : integral_covering_and_lifting.leading_term_at_k (2 * g + 1) φ.1 := (hmem _ (by omega)).2
  have hfm : integral_covering_and_lifting.leading_term_at_k (2 * g + 1 + 1) f.1 := (hmem _ (by omega)).2
  have hr_intro := hE.subalgebra_genus_properties_2.1 g C hV
  obtain ⟨-, ⟨c0, hc0, -⟩, -, last_component_3⟩ := hE.disc_and_sep C.ring g (2 * g + 1) φ f hr_intro hk h_max_ideal_prop hfm
  let u : integral_data (2 * g + 1) 0 := (c0, fun i => i.elim0)
  obtain ⟨hsep, h_obtain_4⟩ := last_component_3 0 u hc0
  obtain ⟨Δ, x, homogeneous_submodule_as_span, -, hx, house_zero_eq_zero_house_function_and_theta_polynomials, infimum_related_value⟩ :=
    hE.section_space_on_open C.ring g (2 * g + 1) 0 φ f u hr_intro hk h_max_ideal_prop hfm hc0 hI
  obtain ⟨⟨D, ⟨h_sum_le_height, h_norm_bound_6⟩, -⟩, -⟩ := hE.monic_discriminant C.ring g (2 * g + 1) φ f hr_intro hk h_max_ideal_prop hfm
  obtain ⟨hδ, exp_nilpotent_intertiner, -⟩ := hF g C hV
  have hcoeff : ∀ (c : Fin g → ℂ) b, (∑ i, c i • inv_sq C i).coeff (to_nat_primrec C b - 1 : ℤ) = c b := by
    intro c b
    rw [HahnSeries.coeff_sum]
    simp only [HahnSeries.coeff_smul, hδ, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have h_bound_97 : ∀ c : Fin g → ℂ, ∑ i, c i • inv_sq C i ∈ triple_from_pair C.ring := fun c =>
    (exp_nilpotent_intertiner _).2 (by simp only [hcoeff])
  have new_bound : ∀ i, ∃ a, multiplicative_homomorphism_structure φ a D (inv_sq C i) := by
    intro i
    have hi : inv_sq C i ∈ triple_from_pair C.ring := (exp_nilpotent_intertiner _).2 (by simp [hδ])
    exact ((hD C.ring g (2 * g + 1) φ f (inv_sq C i) hr_intro hk h_max_ideal_prop hfm).1 hi.2).1 D h_norm_bound_6
  choose a ha using new_bound
  have hrep : ∀ c : Fin g → ℂ, multiplicative_homomorphism_structure φ (∑ i, c i • a i) D (∑ i, c i • inv_sq C i) := by
    intro c
    refine ⟨h_sum_le_height.ne_zero, ?_⟩
    simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul]
    simp only [Algebra.smul_def, algebraMap_mul_eq_smul_hahn, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [← algebraMap_mul_eq_smul_hahn]
    rw [mul_assoc, (ha i).2]
    ring
  have h_approx_cond_2 := hL.lintegral_tsum_ite_eq_change_of_vars 1 (ℂ × ℂ) (discriminant_fiber_algebra.convex_hull_of_map u Δ) homogeneous_submodule_as_span
  have hcont : ∀ y : C.ring, ContinuousOn (fun z => x z y) (discriminant_fiber_algebra.convex_hull_of_map u Δ).Ω := fun y =>
    h_approx_cond_2.2.2.2.2.2.1 _ ((infimum_related_value _).1 ⟨y, fun z _ => rfl⟩).1.1
  let _ : MeasurableSpace (discriminant_fiber_algebra.convex_hull_of_map u Δ).Ω := borel _
  have : BorelSpace (discriminant_fiber_algebra.convex_hull_of_map u Δ).Ω := ⟨rfl⟩
  obtain ⟨μ, -, mu_pos, top_val_eq⟩ := (hL.mass 1 (ℂ × ℂ) (discriminant_fiber_algebra.convex_hull_of_map u Δ) homogeneous_submodule_as_span).1.2.2.2
  have h_wm_formula : ∀ y : C.ring,
      Measurable fun z : (discriminant_fiber_algebra.convex_hull_of_map u Δ).Ω => x z.1 y / D.eval z.1.1 := by
    intro y
    have h1 : Continuous fun z : (discriminant_fiber_algebra.convex_hull_of_map u Δ).Ω => x z.1 y := (hcont y).domRestrict
    have h2 : Continuous fun z : (discriminant_fiber_algebra.convex_hull_of_map u Δ).Ω => D.eval z.1.1 :=
      (Polynomial.continuous D).comp (continuous_fst.comp continuous_subtype_val)
    simp only [div_eq_mul_inv]
    exact h1.measurable.mul h2.measurable.inv
  let w : (discriminant_fiber_algebra.convex_hull_of_map u Δ).Ω → Fin g → ℂ := fun z i => x z.1 (a i) / D.eval z.1.1
  have lift_zeros_mod_nilpotent : ∀ c : Fin g → ℂ,
      winding_number_integral φ (∑ i, c i • a i) D = ∫⁻ z, ‖∑ i, c i * w z i‖ₑ ^ 2 ∂μ := by
    intro c
    rw [weight_function_derivative_formula hsep (fun T hT => (h_obtain_4 T).2.2 hT) hx,
      (top_val_eq _ ((h_wm_formula _).enorm.pow_const 2)).2]
    refine lintegral_congr fun z => ?_
    simp only [w, map_sum, map_smul, smul_eq_mul, Finset.sum_div, mul_div_assoc]
  have hfin : ∀ c : Fin g → ℂ, ∫⁻ z, ‖∑ i, c i * w z i‖ₑ ^ 2 ∂μ < ⊤ := fun c => by
    rw [← lift_zeros_mod_nilpotent]
    exact (hFE C.ring g (2 * g + 1) φ f _ D _ hr_intro hk h_max_ideal_prop hfm hI (hrep c)).2 (h_bound_97 c)
  have hpos : ∀ c : Fin g → ℂ, c ≠ 0 → 0 < ∫⁻ z, ‖∑ i, c i * w z i‖ₑ ^ 2 ∂μ := by
    intro c hc
    obtain ⟨b, hb⟩ := Function.ne_iff.1 hc
    have hω : ∑ i, c i • inv_sq C i ≠ 0 := fun h0 =>
      hb (by rw [← hcoeff c b, h0, HahnSeries.coeff_zero]; rfl)
    have hA : aeval φ.1 D ≠ 0 := aeval_nonvanishing h_max_ideal_prop hk h_sum_le_height.ne_zero
    have ha0 : ((∑ i, c i • a i : C.ring) : ℂ⸨X⸩) ≠ 0 := by
      intro h0
      have h3 := (hrep c).2
      rw [h0, zero_mul, Polynomial.aeval_subalgebra_coe] at h3
      exact mul_ne_zero hA hω h3.symm
    let indexed_scalar_family : C.ring := (∑ i, c i • a i) * aeval φ D
    have h_eval_pair : indexed_scalar_family ≠ 0 := fun h0 => by
      have h4 : (indexed_scalar_family : ℂ⸨X⸩) = 0 := by rw [h0]; rfl
      simp only [indexed_scalar_family, Subalgebra.coe_mul, Polynomial.aeval_subalgebra_coe] at h4
      exact mul_ne_zero ha0 hA h4
    obtain ⟨z0, norm_nonneg_z, h_nonzero_scalar⟩ : ∃ z ∈ u.def_X univ, x z indexed_scalar_family ≠ 0 := by
      by_contra kernel_nonzero
      push Not at kernel_nonzero
      exact h_eval_pair (house_zero_eq_zero_house_function_and_theta_polynomials _ kernel_nonzero)
    have := mu_pos
    let W : Set (discriminant_fiber_algebra.convex_hull_of_map u Δ).Ω := {z | x z.1 indexed_scalar_family ≠ 0}
    have h_is_open_w : IsOpen W := isOpen_ne_fun (hcont indexed_scalar_family).domRestrict continuous_const
    have h_w_none_eq : W.Nonempty := ⟨⟨z0, norm_nonneg_z⟩, h_nonzero_scalar⟩
    have h_irreducible_dim3 : W ⊆ Function.support fun z => ‖∑ i, c i * w z i‖ₑ ^ 2 := by
      intro z hz
      have hsplit : x z.1 indexed_scalar_family = x z.1 (∑ i, c i • a i) * D.eval z.1.1 := by
        simp only [indexed_scalar_family]
        rw [map_mul, ← Polynomial.aeval_algHom_apply, (hx _ z.2).1, Polynomial.coe_aeval_eq_eval]
      have hw : ∑ i, c i * w z i = x z.1 (∑ i, c i • a i) / D.eval z.1.1 := by
        simp only [w, map_sum, map_smul, smul_eq_mul, Finset.sum_div, mul_div_assoc]
      have hz' : x z.1 indexed_scalar_family ≠ 0 := hz
      rw [hsplit] at hz'
      obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 hz'
      simp only [Function.mem_support, hw]
      exact pow_ne_zero _ (enorm_ne_zero.2 (div_ne_zero h1 h2))
    rw [lintegral_pos_iff_support ((Finset.measurable_sum _ fun i _ =>
      (h_wm_formula (a i)).const_mul _).enorm.pow_const 2)]
    exact lt_of_lt_of_le (h_is_open_w.measure_pos μ h_w_none_eq) (measure_mono h_irreducible_dim3)
  obtain ⟨H, hH, h_ring_hypothesis⟩ := gram_matrix_positive_definite_existence μ w (fun i => h_wm_formula (a i)) hfin hpos
  refine ⟨φ, D, a, ?_, hrep, H, hH, fun c => (lift_zeros_mod_nilpotent c).trans (h_ring_hypothesis c)⟩
  rw [order_of_vanishing_series h_max_ideal_prop]
  omega

theorem hermitian_matrix_determined_by_quadratic_form_hahn_vanishing_order {g : ℕ} {A B : Matrix (Fin g) (Fin g) ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (h : ∀ c : Fin g → ℂ, (star c ⬝ᵥ A.mulVec c).re = (star c ⬝ᵥ B.mulVec c).re) : A = B := by
  rw [← sub_eq_zero]
  have h_nonneg_mul_2 : (A - B).IsHermitian := hA.sub hB
  have h0 : ∀ c : Fin g → ℂ, (star c ⬝ᵥ (A - B).mulVec c).re = 0 := fun c => by
    simp only [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re, h c, sub_self]
  have hq : ∀ (i j : Fin g) (α : ℂ), i ≠ j →
      star (Pi.single i 1 + Pi.single j α : Fin g → ℂ) ⬝ᵥ
          (A - B).mulVec (Pi.single i 1 + Pi.single j α)
        = (A - B) i i + (A - B) i j * α + star α * (A - B) j i + star α * (A - B) j j * α := by
    intro i j α hij
    have hs : ∀ (l : Fin g) (b : ℂ), star (Pi.single l b : Fin g → ℂ) = Pi.single l (star b) := by
      intro l b; funext x; simp only [Pi.star_apply, Pi.single_apply]; split_ifs <;> simp
    rw [star_add, hs, hs, star_one]
    simp only [dotProduct, Matrix.mulVec, Pi.add_apply, Pi.single_apply, mul_add,
      add_mul, Finset.sum_add_distrib, ite_mul, mul_ite, zero_mul, mul_zero,
      one_mul, mul_one, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    ring
  have hd : ∀ i : Fin g, (A - B) i i = 0 := by
    intro i
    have h1 := h0 (Pi.single i 1)
    have h2 : star (Pi.single i 1 : Fin g → ℂ) ⬝ᵥ (A - B).mulVec (Pi.single i 1) = (A - B) i i := by
      simp [dotProduct, Matrix.mulVec, Pi.single_apply]
    rw [h2] at h1
    have h3 := h_nonneg_mul_2.apply i i
    apply Complex.ext h1
    have := congrArg Complex.im h3
    simp only [Complex.star_def, Complex.conj_im] at this
    simp only [Complex.zero_im]; linarith
  ext i j
  by_cases hij : i = j
  · subst hij; simpa using hd i
  have e1 := h0 (Pi.single i 1 + Pi.single j 1)
  have e2 := h0 (Pi.single i 1 + Pi.single j Complex.I)
  rw [hq i j _ hij] at e1 e2
  have h3 := h_nonneg_mul_2.apply i j
  rw [hd i, hd j] at e1 e2
  rw [← h3] at e1 e2
  simp only [Complex.star_def, star_one, Complex.conj_I] at e1 e2
  have hz : (A - B) j i = 0 := by
    apply Complex.ext
    · simp at e1
      simp only [Matrix.sub_apply, Complex.sub_re, Complex.zero_re]; linarith
    · simp at e2
      simp only [Matrix.sub_apply, Complex.sub_im, Complex.zero_im]; linarith
  rw [← h3, hz, star_zero]
  rfl

theorem algebra_equiv_invariance_of {A A' : Subalgebra ℂ ℂ⸨X⸩} (e : A ≃ₐ[ℂ] A') (φ a : A) (D : ℂ[X]) :
    winding_number_integral (e φ) (e a) D = winding_number_integral φ a D := by
  unfold winding_number_integral
  congr 1; funext T
  let q : discriminant_fiber_algebra.adjoin_element_of_sequence (e φ) T ≃ discriminant_fiber_algebra.adjoin_element_of_sequence φ T :=
    { toFun := fun x => ⟨(x.1).comp e.toAlgHom, by simpa [discriminant_fiber_algebra.adjoin_element_of_sequence] using x.2⟩
      invFun := fun x => ⟨(x.1).comp e.symm.toAlgHom, by simpa [discriminant_fiber_algebra.adjoin_element_of_sequence] using x.2⟩
      left_inv := fun x => by ext y; simp
      right_inv := fun x => by ext y; simp }
  exact Eq.trans (tsum_congr fun x => rfl)
    (q.tsum_eq (fun x : discriminant_fiber_algebra.adjoin_element_of_sequence φ T => ‖x.1 a / D.eval T‖ₑ ^ 2))

theorem character_preserves_order {μ : ℂˣ} {Φ : ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩} (hch : integral_covering_and_lifting.graded_automorphism μ Φ) {y : ℂ⸨X⸩}
    (hy : y ≠ 0) : (Φ y).order = y.order := by
  obtain ⟨h1, h2⟩ := hch y.order y (fun m hm => HahnSeries.coeff_eq_zero_of_lt_order hm)
  refine hahn_order_preserved h1 ?_
  rw [h2]
  refine mul_ne_zero (Units.ne_zero _) ?_
  have := HahnSeries.leadingCoeff_ne_zero.2 hy
  rwa [HahnSeries.leadingCoeff_eq] at this

theorem computable_matrix_det (hL : entropy_admissibility) (hE : core_hypotheses_bundle) (hF : bundled_prop_structure_with_evaluation_and_reduction) (hD : valuation_implication_chain) (hFE : integrality_membership_criterion)
    {g : ℕ} (C : step_function_structure_matrix_step_filtration_foundations ℂ g) (hV : C.good_hypotheses) (hI : IsIntegrallyClosed C.ring) (C' : step_function_structure_matrix_step_filtration_foundations ℂ g)
    (μ : ℂˣ) (Φ : ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩) (H H' : Matrix (Fin g) (Fin g) ℂ) (hX : C.global_zeta_properties)
    (hV' : C'.good_hypotheses) (poly_eval_hypothesis : C.matroid_isomorphism C' μ Φ) (hG : positive_definite_integral_identity C H) (hG' : positive_definite_integral_identity C' H') :
    H.det.re * ‖reindexed_matrix_det C' C‖ ^ 2 = ‖(μ : ℂ)‖ ^ (2 * ∑ a, to_nat_primrec C a) * H'.det.re := by
  obtain ⟨φ, D, a, add_order_eq_n, hrep, -, -, -⟩ := valuation_genus_zero_isomorphism hL hE hF hD hFE C hV hI
  obtain ⟨hδ, exp_nilpotent_intertiner, ⟨-, hmono, hrange⟩, hiso⟩ := hF g C hV
  obtain ⟨-, h_psi_bound_2, -, -⟩ := hF g C' hV'
  obtain ⟨homogeneous_poly_deriv_at_zero, hfo⟩ := hiso C' μ Φ poly_eval_hypothesis
  let e : C.ring ≃ₐ[ℂ] C'.ring :=
    (Φ.subalgebraMap C.ring).trans (Subalgebra.equivOfEq _ _ poly_eval_hypothesis.2)
  have he : ∀ y : C.ring, (e y : ℂ⸨X⸩) = Φ y := fun y => rfl
  have inv_log_sq_bound : ∀ i, inv_sq C i ∈ triple_from_pair C.ring := fun i => (exp_nilpotent_intertiner _).2 (by simp [hδ])
  let M : Matrix (Fin g) (Fin g) ℂ := fun b i =>
    (Φ (inv_sq C i) * shift_deriv (Φ (HahnSeries.single 1 1))).coeff (to_nat_primrec C' b - 1 : ℤ)
  have shift_deriv_expansion : ∀ i, Φ (inv_sq C i) * shift_deriv (Φ (HahnSeries.single 1 1)) = ∑ b, M b i • inv_sq C' b :=
    fun i => (h_psi_bound_2 _).1 (hfo _ (inv_log_sq_bound i))
  have h_push_eq : ∀ c : Fin g → ℂ, Φ (∑ i, c i • inv_sq C i) * shift_deriv (Φ (HahnSeries.single 1 1)) =
      ∑ b, (M.mulVec c) b • inv_sq C' b := by
    intro c
    simp only [← algebraMap_mul_eq_smul_hahn, map_sum, map_mul, AlgEquiv.commutes, Finset.sum_mul, Matrix.mulVec,
      dotProduct]
    simp only [mul_assoc, shift_deriv_expansion, ← algebraMap_mul_eq_smul_hahn, Finset.mul_sum, map_sum, map_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun i _ => ?_
    ring
  have hnn : ∀ (K : Matrix (Fin g) (Fin g) ℂ), K.PosDef → ∀ c : Fin g → ℂ,
      0 ≤ (star c ⬝ᵥ K.mulVec c).re := fun K hK c => by
    have h := hK.posSemidef.dotProduct_mulVec_nonneg c
    simpa using (Complex.le_def.1 h).1
  have hq : ∀ c : Fin g → ℂ, (star c ⬝ᵥ H.mulVec c).re =
      (star c ⬝ᵥ (M.conjTranspose * H' * M).mulVec c).re := by
    intro c
    have h1 := hG.2 c φ (∑ i, c i • a i) D add_order_eq_n (hrep c)
    have eventually_nhdd : multiplicative_homomorphism_structure (e φ) (e (∑ i, c i • a i)) D (∑ b, (M.mulVec c) b • inv_sq C' b) := by
      refine ⟨(hrep c).1, ?_⟩
      rw [← h_push_eq, he, he, homogeneous_poly_deriv_at_zero, ← mul_assoc, ← map_mul, (hrep c).2, map_mul,
        Polynomial.aeval_subalgebra_coe, Polynomial.aeval_subalgebra_coe, he,
        Polynomial.aeval_algHom_apply]
      ring
    have phi_bound : (φ : ℂ⸨X⸩) ≠ 0 := fun h0 => by
      rw [h0, HahnSeries.order_zero] at add_order_eq_n; exact lt_irrefl _ add_order_eq_n
    have h_base_change_4 : (e φ : ℂ⸨X⸩).order < 0 := by rw [he, character_preserves_order poly_eval_hypothesis.1 phi_bound]; exact add_order_eq_n
    have h2 := hG'.2 (M.mulVec c) (e φ) (e (∑ i, c i • a i)) D h_base_change_4 eventually_nhdd
    rw [algebra_equiv_invariance_of, h1] at h2
    rw [(ENNReal.ofReal_eq_ofReal_iff (hnn H hG.1 c) (hnn H' hG'.1 _)).1 h2]
    congr 1
    simp only [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul]
  have hHK : H = M.conjTranspose * H' * M :=
    hermitian_matrix_determined_by_quadratic_form_hahn_vanishing_order hG.1.1 (Matrix.isHermitian_conjTranspose_mul_mul M hG'.1.1) hq
  have pow_pow_pos : ∀ i, 1 ≤ to_nat_primrec C i ∧ to_nat_primrec C i ∈ C.cardinality_delta_norm_bounds := fun i => by
    have hm' : to_nat_primrec C i ∈ (C.cardinality_delta_norm_bounds : Set ℕ) := by rw [← hrange]; exact ⟨i, rfl⟩
    have hm : to_nat_primrec C i ∈ C.cardinality_delta_norm_bounds := hm'
    exact ⟨(hV.range _ hm).1, hm⟩
  have hlead : ∀ i, (∀ m < (to_nat_primrec C i : ℤ) - 1,
      (Φ (inv_sq C i) * shift_deriv (Φ (HahnSeries.single 1 1))).coeff m = 0) ∧
      (Φ (inv_sq C i) * shift_deriv (Φ (HahnSeries.single 1 1))).coeff ((to_nat_primrec C i : ℤ) - 1) =
        ((μ ^ ((to_nat_primrec C i : ℤ) - 1 + 1) : ℂˣ) : ℂ) := fun i =>
    charevskiy_automorphism_coeff_formula poly_eval_hypothesis.1 (local_ring_element_coeff_vanishing hV hX i (pow_pow_pos i).1 (pow_pow_pos i).2).1
      (local_ring_element_coeff_vanishing hV hX i (pow_pow_pos i).1 (pow_pow_pos i).2).2
  let P : Matrix (Fin g) (Fin g) ℂ := fun r b => (inv_sq C' b).coeff (to_nat_primrec C r - 1 : ℤ)
  let N : Matrix (Fin g) (Fin g) ℂ := fun r i =>
    (Φ (inv_sq C i) * shift_deriv (Φ (HahnSeries.single 1 1))).coeff (to_nat_primrec C r - 1 : ℤ)
  have eq_inv_right : P * M = N := by
    ext r i
    rw [Matrix.mul_apply]
    have := congrArg (fun y : ℂ⸨X⸩ => y.coeff (to_nat_primrec C r - 1 : ℤ)) (shift_deriv_expansion i)
    simp only [HahnSeries.coeff_sum, HahnSeries.coeff_smul, smul_eq_mul] at this
    rw [show N r i = _ from this]
    exact Finset.sum_congr rfl fun b _ => mul_comm (P r b) (M b i)
  have eval_det_eq_matrix_det : N.det = (μ : ℂ) ^ (∑ a, to_nat_primrec C a) := by
    rw [Matrix.det_of_isLowerTriangular N (fun r i hri => ?_)]
    · rw [← Finset.prod_pow_eq_pow_sum]
      refine Finset.prod_congr rfl fun i _ => ?_
      simp only [N]
      rw [(hlead i).2, sub_add_cancel, zpow_natCast, Units.val_pow_eq_pow_val]
    · simp only [N]
      have : to_nat_primrec C r < to_nat_primrec C i := hmono hri
      exact (hlead i).1 _ (by omega)
  have h_det_formula : reindexed_matrix_det C' C = P.det := by
    rw [reindexed_matrix_det, ← Matrix.det_transpose]
    rfl
  have det_bound_divisibility : H.det = star M.det * H'.det * M.det := by
    rw [hHK, Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose]
  have hnorm : ‖reindexed_matrix_det C' C‖ * ‖M.det‖ = ‖(μ : ℂ)‖ ^ (∑ a, to_nat_primrec C a) := by
    rw [h_det_formula, ← norm_mul, ← Matrix.det_mul, eq_inv_right, eval_det_eq_matrix_det, norm_pow]
  have hasFDeriv_re_of_hasDerivAt : H.det.re = ‖M.det‖ ^ 2 * H'.det.re := by
    rw [det_bound_divisibility, show star M.det * H'.det * M.det = star M.det * M.det * H'.det by ring,
      Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.re_ofReal_mul]
  rw [hasFDeriv_re_of_hasDerivAt, pow_mul', ← hnorm]
  ring

end hahn_vanishing_order

theorem hahn_vanishing_order : prop_implication_chain_c_hahn_series_approximation := by
  intro hL hE hF hD hFE hInv g C hV hI
  refine ⟨?_, fun C' μ Φ H H' hX hV' poly_eval_hypothesis hG hG' =>
    hahn_vanishing_order.computable_matrix_det hL hE hF hD hFE C hV hI C' μ Φ H H' hX hV' poly_eval_hypothesis hG hG'⟩
  obtain ⟨φ, D, a, add_order_eq_n, hrep, H, hH, lift_zeros_mod_nilpotent⟩ := hahn_vanishing_order.valuation_genus_zero_isomorphism hL hE hF hD hFE C hV hI
  refine ⟨H, hH, fun c φ' a' D' hφ' hr => ?_⟩
  rw [← lift_zeros_mod_nilpotent c]
  exact hInv C.ring g φ' a' φ (∑ i, c i • a i) D' D _ (hE.subalgebra_genus_properties_2.1 g C hV) hI hφ' add_order_eq_n hr (hrep c)

end bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main_3
