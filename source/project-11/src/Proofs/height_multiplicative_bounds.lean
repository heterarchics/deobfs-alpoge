import Proofs.weighted_polynomial_construction
import Proofs.poslog_height_finite_places
import Proofs.hensel_lifting_filtration
import Proofs.weight_filtration_properties
import Proofs.homogeneous_polynomial_vanishing

noncomputable section

namespace multivariate_polynomial_homogeneous.approximation_teichmuller

open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions NumberField Module _root_.diophantine_approximation_height_bounds Height

private theorem log_support_finite_height_bound_existence {F φ : Type} [Field F] [NumberField F]
    [Finite φ] (x : φ → F) (hx : ∀ f, x f ≠ 0) (b : FinitePlace F → φ) :
    (Function.support fun w : FinitePlace F ↦ Real.log (w (x (b w)))).Finite := by
  refine (Set.finite_iUnion (f := fun f ↦ Function.mulSupport fun w : FinitePlace F ↦ w (x f))
    fun f ↦ FinitePlace.hasFiniteMulSupport (hx f)).subset fun w hw ↦ Set.mem_iUnion.2 ⟨b w, ?_⟩
  rw [Function.mem_support] at hw
  rw [Function.mem_mulSupport]
  intro h1
  exact hw (by rw [h1, Real.log_one])

theorem height_multiplicative_powers {F φ : Type} [Field F] [NumberField F] [Finite φ]
    (x y : φ → F) (hx : ∀ f, x f ≠ 0) (hy : ∀ f, y f ≠ 0) (m k : ℕ) (a : InfinitePlace F → φ)
    (b : FinitePlace F → φ) :
    logarithmic_height_sum_multivariate_polynomial_homogeneous (fun f ↦ x f ^ m * y f ^ k) a b = m * logarithmic_height_sum_multivariate_polynomial_homogeneous x a b + k * logarithmic_height_sum_multivariate_polynomial_homogeneous y a b := by
  have key (r t : ℝ) (hr : r ≠ 0) (ht : t ≠ 0) :
      Real.log (r ^ m * t ^ k) = m * Real.log r + k * Real.log t := by
    rw [Real.log_mul (pow_ne_zero _ hr) (pow_ne_zero _ ht), Real.log_pow, Real.log_pow]
  have e1 : ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (x (a v) ^ m * y (a v) ^ k)) =
      m * ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (x (a v))) +
        k * ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (y (a v))) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [map_mul, map_pow, map_pow, key _ _ (InfinitePlace.pos_iff.2 (hx _)).ne'
      (InfinitePlace.pos_iff.2 (hy _)).ne']
    ring
  have hs (z : φ → F) (c : ℝ) (hz : ∀ f, z f ≠ 0) :
      (Function.support fun w : FinitePlace F ↦ c * Real.log (w (z (b w)))).Finite :=
    (log_support_finite_height_bound_existence z hz b).subset fun w hw ↦ by
      rw [Function.mem_support] at hw ⊢
      exact right_ne_zero_of_mul hw
  have e2 : ∑ᶠ w : FinitePlace F, Real.log (w (x (b w) ^ m * y (b w) ^ k)) =
      m * ∑ᶠ w : FinitePlace F, Real.log (w (x (b w))) +
        k * ∑ᶠ w : FinitePlace F, Real.log (w (y (b w))) := by
    rw [mul_finsum, mul_finsum, ← finsum_add_distrib (hs x m hx) (hs y k hy)]
    refine finsum_congr fun w ↦ ?_
    rw [map_mul, map_pow, map_pow, key _ _ (FinitePlace.pos_iff.2 (hx _)).ne'
      (FinitePlace.pos_iff.2 (hy _)).ne']
  simp only [logarithmic_height_sum_multivariate_polynomial_homogeneous]
  rw [e1, e2]
  ring

theorem main_height_bound_existence_height_bound_existence (family : hensel_lifting_filtration.finite_family_existence_condition)
    (product : main_parametric_statement_multivariate_polynomial_homogeneous fun _ ↦ True) (γ Φ B : Type) [Finite γ] [Finite Φ] [Finite B]
    (s : ℕ) (𝓜 : number_field_height_closure.recursive_system_structure γ s Φ B) (I : Ideal (MvPolynomial γ ℤ))
    (hI : root_system_properties_multivariate_polynomial_homogeneous 𝓜 I) (hI' : existence_of_special_elements_multivariate_polynomial_homogeneous 𝓜 I) (n k : ℕ) (hn : 0 < n) (C : ℝ) :
    ∃ e : ℕ, ∀ (𝒞 : Set (frame_data_structure_height_bound_existence Φ B s)) (l D p₀ d : ℕ) (C' : ℝ), 𝒞.Finite →
      witt_vector_approximation_condition 𝓜 I 𝒞 l D n k p₀ →
      ∀ r > (0 : ℝ), ∃ ρ > (0 : ℝ),
        ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
          ∀ (J : ℝ) (c : γ → F) (t : Fin s → F) (ϑ : F) (v : Φ → F) (u : Bool → Fˣ)
            (a : InfinitePlace F → frame_data_structure_height_bound_existence Φ B s) (b : FinitePlace F → frame_data_structure_height_bound_existence Φ B s),
            1 + Real.log |(discr F : ℝ)| ≤ ρ * J → ideal_vanishes_at_point_multivariate_polynomial_homogeneous I c →
            (∀ g, ht (c g) ≤ ρ * J) → ht ϑ ≤ C * J →
            (∀ f, ht (v f) ≤ C * J) → (∀ j, ht (u j : F) ≤ C' * J) →
            mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c t 𝓜.dl ≠ 0 → polynomial_eval_via_hom c t ϑ 𝓜.W = 0 →
            (∀ f, mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c t 𝓜.dl * v f = polynomial_eval_via_hom c t ϑ (𝓜.el f)) →
            (∀ w, a w ∈ 𝒞 ∧ ∀ i, w ((a w).sub_fin_succ 𝓜 v u i) ≤ 1) →
            (∀ w, b w ∈ 𝒞 ∧ ∀ i, w ((b w).sub_fin_succ 𝓜 v u i) ≤ 1) →
            d * J ≤ logarithmic_height_sum_multivariate_polynomial_homogeneous (fun κ : frame_data_structure_height_bound_existence Φ B s ↦ κ.power_param 𝓜 l D v u) a b →
            small_height_root_exists e (r * J) t := by
  have := Fintype.ofFinite γ
  have := Fintype.ofFinite Φ
  have := Fintype.ofFinite B
  obtain ⟨D', hD'⟩ := family γ Φ B s 𝓜 I hI hI' n hn
  set power_2 : ℕ := ⌈(D' : ℝ) * Fintype.card Φ * max C 0⌉₊ + 1 with h_power_def
  obtain ⟨e, he⟩ := hD' k power_2
  refine ⟨e, fun 𝒞 l D p₀ d C' h𝒞 h_bound_39 r hr ↦ ?_⟩
  have : Fintype 𝒞 := h𝒞.fintype
  obtain ⟨𝒜, jacobian_nondegenerate, height_with_unity_prepended, h_bound_26⟩ :=
    existence_of_approximation_family γ Φ B s 𝓜 𝒞 (fun f ↦ { f.1 with N := power_2 * f.1.N }) (power_2 * l) (power_2 * D + D')
  have has_fderiv_series : 𝒜.p_adic_factorization_property I n (max e p₀) e := by
    intro p _ hp c hc
    obtain ⟨Q₀, prod_monic, h_q0_bound, hR₀⟩ := h_bound_39 p (lt_of_le_of_lt (le_max_right _ _) hp) c hc
    obtain ⟨m, Q, A, h, hh, total_coeff_degree, scaled_eval_bound_2, hA⟩ :=
      he p (lt_of_le_of_lt (le_max_left _ _) hp) c hc Q₀ prod_monic h_q0_bound
    have hR (i : Fin m) (f : 𝒞) : ∃ R, R ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 e ∧
        frame_data_structure_height_bound_existence.monic_homogeneous_degree_condition 𝓜 { f.1 with N := power_2 * f.1.N } (power_2 * l) (power_2 * D + D') p n c (Q i) R := by
      obtain ⟨R₀, h_radius_bound, hr0_property⟩ := hR₀ f.1 f.2
      exact (hA i).2 f.1 l D R₀ h_radius_bound hr0_property
    choose R r_expression h_mem_span using hR
    refine ⟨m, Q, A, R, h, hh, total_coeff_degree, scaled_eval_bound_2, fun i ↦ ⟨graded_ideal_witt_constructions.ball_monotonicity (hA i).1 ?_,
      fun f ↦ ⟨graded_ideal_witt_constructions.ball_monotonicity (r_expression i f) ?_,
        height_with_unity_prepended p n c f (Q i) (R i f) (h_mem_span i f)⟩⟩⟩ <;>
      exact Nat.cast_le.2 (le_max_left _ _)
  obtain ⟨ρ, hρ, h_product_result⟩ := product γ (Fin s) Bool (tower_data_probabilistic_independence_bounds Φ s) 𝒞 𝒜 I n (max e p₀) e d trivial hn
    (jacobian_nondegenerate I hI) has_fderiv_series 1 one_pos (max (max C C') 0) r hr
  refine ⟨ρ, hρ, ?_⟩
  intro F _ _ hd J c t ϑ v u a b hdisc hc hcg h_threshold_pos boolean_component_weight hu hdl hW slope_eq_lambda ha hb horder
  have left_kernel_of_one_minus_eps : 0 ≤ J := by
    have h1 : (1 : ℝ) ≤ |(discr F : ℝ)| := by
      exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero (K := F))
    have h2 : 0 ≤ Real.log |(discr F : ℝ)| := Real.log_nonneg h1
    have h3 : 0 < ρ * J := by linarith
    exact (pos_of_mul_pos_right h3 hρ.le).le
  have moller_character_formula : (0 : ℝ) < d := by rw [← hd]; exact_mod_cast (Module.finrank_pos : 0 < finrank ℚ F)
  obtain ⟨-, hinv, bounded_integral_power_and_root, -, -⟩ := hI F c t ϑ v hc (isUnit_iff_ne_zero.2 hdl) hW slope_eq_lambda
  have cons_le_sum_pairs (g : Φ) : v g ≠ 0 := fun h0 ↦ by
    have h1 := hinv g
    rw [h0, zero_mul] at h1
    exact zero_ne_one h1
  have h_defect_nonzero (κ : frame_data_structure_height_bound_existence Φ B s) (l₀ D₀ : ℕ) : κ.power_param 𝓜 l₀ D₀ v u ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero _ (cons_le_sum_pairs _)) (pow_ne_zero _ (cons_le_sum_pairs _))) (Units.ne_zero _)
  obtain ⟨hD0, h_w_nonneg, hz, hβ⟩ := h_bound_26 F c t ϑ v u hdl hW slope_eq_lambda
  have hle (x : ℝ) (hx : x ≤ max (max C C') 0) : x * J ≤ max (max C C') 0 * J :=
    mul_le_mul_of_nonneg_right hx left_kernel_of_one_minus_eps
  let a' : InfinitePlace F → 𝒞 := fun w ↦ ⟨a w, (ha w).1⟩
  let b' : FinitePlace F → 𝒞 := fun w ↦ ⟨b w, (hb w).1⟩
  have h_sum_elim_eq : (fun f : 𝒞 ↦ polynomial_eval_via_hom c (Sum.elim t fun j ↦ (u j : F)) ϑ (𝒜.β f) /
      mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c (Sum.elim t fun j ↦ (u j : F)) 𝒜.D) =
      fun f : 𝒞 ↦ f.1.power_param 𝓜 l D v u ^ power_2 * v f.1.top ^ D' := by
    funext f
    rw [hβ f]
    simp only [frame_data_structure_height_bound_existence.power_param, Units.val_pow_eq_pow_val]
    ring
  have hsum := height_multiplicative_powers (fun f : 𝒞 ↦ f.1.power_param 𝓜 l D v u) (fun f : 𝒞 ↦ v f.1.top)
    (fun f ↦ h_defect_nonzero _ _ _) (fun f ↦ cons_le_sum_pairs _) power_2 D' a' b'
  have hS : logarithmic_height_sum_multivariate_polynomial_homogeneous (fun f : 𝒞 ↦ f.1.power_param 𝓜 l D v u) a' b' =
      logarithmic_height_sum_multivariate_polynomial_homogeneous (fun κ : frame_data_structure_height_bound_existence Φ B s ↦ κ.power_param 𝓜 l D v u) a b := rfl
  have hT : -(∑ g, logHeight₁ (v g)) ≤ logarithmic_height_sum_multivariate_polynomial_homogeneous (fun f : 𝒞 ↦ v f.1.top) a' b' := by
    have := valuation_transfer_main.product_formula_height_bound_log v cons_le_sum_pairs (fun w ↦ (a w).top) (fun w ↦ (b w).top)
    change -(∑ g, logHeight₁ (v g)) ≤ -(∑ w : InfinitePlace F, (w.mult : ℝ) *
      Real.log (w (v (a w).top)) + ∑ᶠ w : FinitePlace F, Real.log (w (v (b w).top)))
    linarith
  have hH : ∑ g, logHeight₁ (v g) ≤ Fintype.card Φ * (d * (max C 0 * J)) := by
    have hg (g : Φ) : logHeight₁ (v g) ≤ d * (max C 0 * J) := by
      have h1 := boolean_component_weight g
      rw [diophantine_approximation_height_bounds.ht, hd, div_le_iff₀ moller_character_formula] at h1
      have h2 : C * J ≤ max C 0 * J := mul_le_mul_of_nonneg_right (le_max_left _ _) left_kernel_of_one_minus_eps
      calc logHeight₁ (v g) ≤ C * J * d := h1
        _ ≤ max C 0 * J * d := mul_le_mul_of_nonneg_right h2 moller_character_formula.le
        _ = d * (max C 0 * J) := by ring
    calc ∑ g, logHeight₁ (v g) ≤ ∑ _g : Φ, (d : ℝ) * (max C 0 * J) :=
          Finset.sum_le_sum fun g _ ↦ hg g
      _ = Fintype.card Φ * (d * (max C 0 * J)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h_submodule_pow_le : (D' : ℝ) * Fintype.card Φ * max C 0 + 1 ≤ power_2 := by
    rw [h_power_def]; push_cast; linarith [Nat.le_ceil ((D' : ℝ) * Fintype.card Φ * max C 0)]
  have add_order_eq_n : 1 * J ≤ logarithmic_height_sum_multivariate_polynomial_homogeneous (fun f : 𝒞 ↦ polynomial_eval_via_hom c (Sum.elim t fun j ↦ (u j : F)) ϑ
      (𝒜.β f) / mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c (Sum.elim t fun j ↦ (u j : F)) 𝒜.D) a' b' := by
    rw [h_sum_elim_eq, hsum, hS]
    have nonneg_product : 0 ≤ (d : ℝ) * J := mul_nonneg moller_character_formula.le left_kernel_of_one_minus_eps
    have h1 : (power_2 : ℝ) * (d * J) ≤
        power_2 * logarithmic_height_sum_multivariate_polynomial_homogeneous (fun κ : frame_data_structure_height_bound_existence Φ B s ↦ κ.power_param 𝓜 l D v u) a b :=
      mul_le_mul_of_nonneg_left horder (Nat.cast_nonneg _)
    have h2 : (D' : ℝ) * -(∑ g, logHeight₁ (v g)) ≤ D' * logarithmic_height_sum_multivariate_polynomial_homogeneous (fun f : 𝒞 ↦ v f.1.top) a' b' :=
      mul_le_mul_of_nonneg_left hT (Nat.cast_nonneg _)
    have h3 : (D' : ℝ) * ∑ g, logHeight₁ (v g) ≤ D' * (Fintype.card Φ * (d * (max C 0 * J))) :=
      mul_le_mul_of_nonneg_left hH (Nat.cast_nonneg _)
    have h4 : ((D' : ℝ) * Fintype.card Φ * max C 0 + 1) * (d * J) ≤ power_2 * (d * J) :=
      mul_le_mul_of_nonneg_right h_submodule_pow_le nonneg_product
    have moller_column_decomposition : (1 : ℝ) ≤ d := by exact_mod_cast (show 0 < d by exact_mod_cast moller_character_formula)
    have h5 : J ≤ d * J := le_mul_of_one_le_left left_kernel_of_one_minus_eps moller_column_decomposition
    linarith
  exact h_product_result F hd J c (Sum.elim t fun j ↦ (u j : F)) ϑ a' b' hdisc hc hcg
    (fun i ↦ match i with
      | .inl i => by
        change ht (t i) ≤ _
        rw [← bounded_integral_power_and_root i]
        exact (boolean_component_weight _).trans (hle _ ((le_max_left C C').trans (le_max_left _ 0)))
      | .inr j => (hu j).trans (hle _ ((le_max_right C C').trans (le_max_left _ 0))))
    (h_threshold_pos.trans (hle _ ((le_max_left C C').trans (le_max_left _ 0)))) hD0 h_w_nonneg
    (fun f h0 ↦ h_defect_nonzero _ _ _ (by rw [← hβ f, h0, zero_div]))
    (fun w i ↦ by rw [hz (b' w) i]; exact (hb w).2 i)
    (fun w i ↦ by rw [hz (a' w) i]; exact (ha w).2 i) add_order_eq_n

end multivariate_polynomial_homogeneous.approximation_teichmuller

end
