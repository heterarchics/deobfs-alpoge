module
public import Proofs.number_field_p_adic
public import Proofs.algebraic_integer_height_norm

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.number_field_p_adic_transfer.valuation_height_log_inequalities
open NumberField Module diophantine_approximation_height_bounds Height
open bounded_height_framework.height_bound_monomial_system (log_house discr_log_bound_height_bound_monomial_system)
open bounded_height_framework.V.number_field_p_adic_transfer.place_valuation_height_bounds bounded_height_framework.V.number_field_p_adic_transfer.algebraic_integer_height_norm_bounds

variable {F : Type} [Field F] [NumberField F]

theorem exp_bound_sum_lower_bound {φ : Type} [Fintype φ] (v : InfinitePlace F) (t : φ → F) (f₀ : φ) (c : ℝ)
    (h0 : Real.exp c ≤ v (t f₀)) (h1 : ∀ f ≠ f₀, v (t f) ≤ Real.exp c / (2 * Fintype.card φ)) :
    Real.exp c / 2 ≤ v (∑ f, t f) := by
  classical
  have : Nonempty φ := ⟨f₀⟩
  have hcard : (0 : ℝ) < Fintype.card φ := by exact_mod_cast Fintype.card_pos
  set R := ∑ f ∈ Finset.univ.erase f₀, t f with hR
  have hsplit : ∑ f, t f = t f₀ + R := (Finset.add_sum_erase _ _ (Finset.mem_univ f₀)).symm
  have distance_triangle_ineq : v (t f₀) ≤ v (∑ f, t f) + v R := by
    have e : t f₀ = ∑ f, t f + -R := by rw [hsplit]; ring
    calc v (t f₀) = v.1 (∑ f, t f + -R) := by rw [InfinitePlace.coe_apply, ← e]
      _ ≤ v.1 (∑ f, t f) + v.1 (-R) := v.1.add_le _ _
      _ = v (∑ f, t f) + v R := by rw [AbsoluteValue.map_neg]; rfl
  have h_eventually_bound : v R ≤ Real.exp c / 2 := by
    calc v R = v.1 (∑ f ∈ Finset.univ.erase f₀, t f) := rfl
      _ ≤ ∑ f ∈ Finset.univ.erase f₀, v.1 (t f) := v.1.sum_le _ _
      _ ≤ ∑ f ∈ Finset.univ.erase f₀, Real.exp c / (2 * Fintype.card φ) :=
          Finset.sum_le_sum fun f hf => h1 f (Finset.ne_of_mem_erase hf)
      _ ≤ ∑ f : φ, Real.exp c / (2 * Fintype.card φ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) (fun _ _ _ => by positivity)
      _ = Real.exp c / 2 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; field_simp
  linarith

theorem height_inequality_with_log_terms {ζ φ : Type} [Fintype ζ] [Fintype φ] (A : ℕ) (z : φ → ζ → F)
    (β : φ → F) (a : InfinitePlace F → φ) (b : FinitePlace F → φ)
    (hzb : ∀ (w : FinitePlace F) i, w (z (b w) i) ≤ 1) (hβ : ∀ f, β f ≠ 0) (Θ E : F) (hΘ : Θ ≠ 0)
    (hE : E ≠ 0) (n' : φ → 𝓞 F) (hn' : ∀ f, n' f ≠ 0) (m : φ → Option ζ → 𝓞 F)
    (hm0 : ∀ f, m f none = n' f) (hm : ∀ f i, (m f (some i) : F) = n' f * z f i)
    (L₀ : 𝓞 F) (L : φ → 𝓞 F) (l_nonneg : (L₀ : F) = E * Θ) (hL : ∀ f, (L f : F) = E * n' f ^ A / β f)
    (psi_alpha : Ideal (𝓞 F))
    (h_u_le_pow13 : Ideal.absNorm (Ideal.span (Set.range fun o : Option φ => Option.elim o L₀ L)) *
      Ideal.absNorm psi_alpha = Ideal.absNorm (Ideal.span {L₀})) :
    ∑ v : InfinitePlace F, v.mult * (Real.log (v Θ) + Real.log (v (β (a v)))) + logarithmic_height_sum_diophantine_approximation_framework_2 β a b
      - A * ∑ f, Real.log (Ideal.absNorm (Ideal.span (Set.range (m f)))) ≤
      Real.log (Ideal.absNorm psi_alpha) := by
  classical
  have h_nf_nonzero : ∀ f, (n' f : F) ≠ 0 := fun f h => hn' f (by exact_mod_cast h)
  have l0_ne_zero_2 : L₀ ≠ 0 := fun h => mul_ne_zero hE hΘ (by rw [← l_nonneg, h]; simp)
  obtain ⟨S1, hS1⟩ := finite_places_trivial_outside_finset β hβ
  obtain ⟨kth_power_subalgebra_galois_action, hS2⟩ := finite_places_trivial_outside_finset (fun f => (n' f : F)) h_nf_nonzero
  obtain ⟨sup_det_linear_independence, det_diophantine⟩ := finite_places_trivial_outside_finset (fun _ : Unit => Θ) (fun _ => hΘ)
  obtain ⟨algebraic_dependence_matroid_closure, alg_dep_matroid_closure⟩ := finite_places_trivial_outside_finset (fun _ : Unit => E) (fun _ => hE)
  set S := S1 ∪ kth_power_subalgebra_galois_action ∪ sup_det_linear_independence ∪ algebraic_dependence_matroid_closure with hS
  have h_outside_eq_one : ∀ w ∉ S, ∀ f, w (β f) = 1 := fun w hw => hS1 w (by simp [hS] at hw; tauto)
  have hSn : ∀ w ∉ S, ∀ f, w (n' f : F) = 1 := fun w hw => hS2 w (by simp [hS] at hw; tauto)
  have trivial_action : ∀ w ∉ S, w Θ = 1 := fun w hw => det_diophantine w (by simp [hS] at hw; tauto) ()
  have hSE : ∀ w ∉ S, w E = 1 := fun w hw => alg_dep_matroid_closure w (by simp [hS] at hw; tauto) ()
  have h_w_eval_one : ∀ w ∉ S, w (L₀ : F) = 1 := fun w hw => by rw [l_nonneg, map_mul, hSE w hw, trivial_action w hw, one_mul]
  have finite_place_pos : ∀ w : FinitePlace F, 0 < w Θ := fun w => FinitePlace.pos_iff.mpr hΘ
  have pE : ∀ w : FinitePlace F, 0 < w E := fun w => FinitePlace.pos_iff.mpr hE
  have pβ : ∀ (w : FinitePlace F) f, 0 < w (β f) := fun w f => FinitePlace.pos_iff.mpr (hβ f)
  have def_valuation_family_main_theorem_6 : ∀ (w : FinitePlace F) f, 0 < w (n' f : F) := fun w f => FinitePlace.pos_iff.mpr (h_nf_nonzero f)
  set x : Option φ → 𝓞 F := fun o => Option.elim o L₀ L with hx
  have hgg := log_abs_norm_ideal_span_formula x none l0_ne_zero_2 S h_w_eval_one
  have h_log_norm_formula := log_abs_norm_ideal_span_formula (fun _ : Unit => L₀) () l0_ne_zero_2 S h_w_eval_one
  rw [Set.range_const] at h_log_norm_formula
  simp only [ciSup_const] at h_log_norm_formula
  have hmn : ∀ f, Real.log (Ideal.absNorm (Ideal.span (Set.range (m f)))) =
      - ∑ w ∈ S, Real.log (⨆ j, w (m f j : F)) := fun f =>
    log_abs_norm_ideal_span_formula (m f) none (by rw [hm0]; exact hn' f) S (fun w hw => by rw [hm0]; exact hSn w hw f)
  have h_norm_ne_zero_7 : Ideal.absNorm (Ideal.span (Set.range x)) ≠ 0 := by
    intro h; rw [h, zero_mul] at h_u_le_pow13
    have : Ideal.span {L₀} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
    exact this (Ideal.absNorm_eq_zero_iff.mp h_u_le_pow13.symm)
  have h_psi_alpha : Ideal.absNorm psi_alpha ≠ 0 := by
    intro h; rw [h, mul_zero] at h_u_le_pow13
    have : Ideal.span {L₀} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
    exact this (Ideal.absNorm_eq_zero_iff.mp h_u_le_pow13.symm)
  have nonvanishing_log_representation : Real.log (Ideal.absNorm psi_alpha) =
      Real.log (Ideal.absNorm (Ideal.span {L₀})) - Real.log (Ideal.absNorm (Ideal.span (Set.range x))) := by
    rw [← h_u_le_pow13]; push_cast
    rw [Real.log_mul (by exact_mod_cast h_norm_ne_zero_7) (by exact_mod_cast h_psi_alpha)]; ring
  have graph_subalgebra : ∀ (w : FinitePlace F) f, 0 < w (L f : F) := fun w f => by
    rw [hL]
    exact FinitePlace.pos_iff.mpr (div_ne_zero (mul_ne_zero hE (pow_ne_zero _ (h_nf_nonzero f))) (hβ f))
  have h_place_bound_3 : ∀ w : FinitePlace F, w (L (b w) : F) ≤ ⨆ o, w (x o : F) := fun w =>
    le_ciSup (f := fun o => w (x o : F)) (Set.finite_range fun o => w (x o : F)).bddAbove (some (b w))
  have reduce_polynomial_identity_to_S : ∀ w : FinitePlace F, Real.log (w (L (b w) : F)) - Real.log (w (L₀ : F)) =
      A * Real.log (w (n' (b w) : F)) - Real.log (w (β (b w))) - Real.log (w Θ) := fun w => by
    rw [hL, l_nonneg, map_div₀, map_mul, map_mul, map_pow,
      Real.log_div (mul_pos (pE w) (pow_pos (def_valuation_family_main_theorem_6 w _) _)).ne' (pβ w _).ne',
      Real.log_mul (pE w).ne' (pow_pos (def_valuation_family_main_theorem_6 w _) _).ne', Real.log_mul (pE w).ne' (finite_place_pos w).ne', Real.log_pow]
    ring
  have sup_eq_valuation : ∀ w : FinitePlace F, (⨆ j, w (m (b w) j : F)) = w (n' (b w) : F) := fun w => by
    apply le_antisymm
    · apply ciSup_le
      intro j
      cases j with
      | none => rw [hm0]
      | some i => rw [hm, map_mul]; exact mul_le_of_le_one_right (def_valuation_family_main_theorem_6 w _).le (hzb w i)
    · have h := le_ciSup (f := fun j => w (m (b w) j : F))
        (Set.finite_range fun j => w (m (b w) j : F)).bddAbove none
      simpa [hm0] using h
  have place_log_nonpos : ∀ (w : FinitePlace F) f, Real.log (⨆ j, w (m f j : F)) ≤ 0 := fun w f =>
    Real.log_nonpos ((apply_nonneg w _).trans (le_ciSup (f := fun j => w (m f j : F))
        (Set.finite_range fun j => w (m f j : F)).bddAbove none))
      (ciSup_le fun j => finite_place_bound_on_special_elements w (m f j))
  have hn_ge : ∀ w : FinitePlace F, ∑ f, Real.log (⨆ j, w (m f j : F)) ≤ Real.log (w (n' (b w) : F)) :=
    fun w => by
      rw [← sup_eq_valuation w]
      have h := Finset.single_le_sum (f := fun f => -Real.log (⨆ j, w (m f j : F)))
        (fun f _ => neg_nonneg.mpr (place_log_nonpos w f)) (Finset.mem_univ (b w))
      simp only [Finset.sum_neg_distrib] at h
      linarith
  have log_sum_height_bound := product_formula_log_sum_place_valuation_height_bounds hΘ S trivial_action
  have horder : logarithmic_height_sum_diophantine_approximation_framework_2 β a b =
      -(∑ v : InfinitePlace F, v.mult * Real.log (v (β (a v))) + ∑ w ∈ S, Real.log (w (β (b w)))) := by
    unfold logarithmic_height_sum_diophantine_approximation_framework_2
    congr 2
    apply finsum_eq_sum_of_support_subset
    intro w hw
    rw [Finset.mem_coe]
    by_contra h
    exact (Function.mem_support.mp hw) (by rw [h_outside_eq_one w h (b w), Real.log_one])
  have log_bound : ∑ w ∈ S, (A * Real.log (w (n' (b w) : F)) - Real.log (w (β (b w))) - Real.log (w Θ)) ≤
      Real.log (Ideal.absNorm psi_alpha) := by
    rw [nonvanishing_log_representation, hgg, h_log_norm_formula]
    have h1 : ∀ w ∈ S, A * Real.log (w (n' (b w) : F)) - Real.log (w (β (b w))) - Real.log (w Θ) ≤
        Real.log (⨆ o, w (x o : F)) - Real.log (w (L₀ : F)) := fun w _ => by
      rw [← reduce_polynomial_identity_to_S w]
      have h := Real.log_le_log (graph_subalgebra w (b w)) (h_place_bound_3 w)
      linarith
    calc _ ≤ ∑ w ∈ S, (Real.log (⨆ o, w (x o : F)) - Real.log (w (L₀ : F))) := Finset.sum_le_sum h1
      _ = _ := by rw [Finset.sum_sub_distrib]; ring
  have hnS : -(∑ f, Real.log (Ideal.absNorm (Ideal.span (Set.range (m f))))) ≤
      ∑ w ∈ S, Real.log (w (n' (b w) : F)) := by
    simp only [hmn]
    rw [Finset.sum_neg_distrib, neg_neg, Finset.sum_comm]
    exact Finset.sum_le_sum fun w _ => hn_ge w
  have hA : (0 : ℝ) ≤ A := Nat.cast_nonneg A
  have e1 : ∑ v : InfinitePlace F, v.mult * (Real.log (v Θ) + Real.log (v (β (a v)))) =
      ∑ v : InfinitePlace F, v.mult * Real.log (v Θ) + ∑ v : InfinitePlace F, v.mult * Real.log (v (β (a v))) := by
    rw [← Finset.sum_add_distrib]; congr 1; ext v; ring
  have e2 : ∑ w ∈ S, (A * Real.log (w (n' (b w) : F)) - Real.log (w (β (b w))) - Real.log (w Θ)) =
      A * ∑ w ∈ S, Real.log (w (n' (b w) : F)) - ∑ w ∈ S, Real.log (w (β (b w))) -
        ∑ w ∈ S, Real.log (w Θ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
  rw [horder]
  nlinarith [log_bound, e1, e2, log_sum_height_bound, mul_le_mul_of_nonneg_left hnS hA]

end bounded_height_framework.V.number_field_p_adic_transfer.valuation_height_log_inequalities
