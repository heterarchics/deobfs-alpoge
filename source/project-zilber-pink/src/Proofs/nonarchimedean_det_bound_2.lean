import Proofs.height_theta_series_approximation

set_option autoImplicit false

noncomputable section

namespace theta_series_lie_algebra.approximation_height_bounds.nonarchimedean_bounds_2
open NumberField Finset

section gen
variable {K : Type} [Field K]

theorem nonarchimedean_sum_bound_nonarchimedean_bounds_2 {ι : Type} (v : AbsoluteValue K ℝ) (boolean_component_weight : IsNonarchimedean v) (s : Finset ι)
    (f : ι → K) (B : ℝ) (hB : 0 ≤ B) (h : ∀ i ∈ s, v (f i) ≤ B) : v (∑ i ∈ s, f i) ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hB
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (boolean_component_weight _ _).trans (max_le (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem unit_scalar_abs_value_invariant (v : AbsoluteValue K ℝ) (u : ℤˣ) (p : K) : v (u • p) = v p := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simp
  · rw [Units.smul_def]; simp

theorem matrix_det_abs_value_bound {r : ℕ} (v : AbsoluteValue K ℝ) (A : Matrix (Fin r) (Fin r) K) (M : Fin r → ℝ)
    (hA : ∀ i j, v (A i j) ≤ M j) : v A.det ≤ r.factorial * ∏ j, M j := by
  rw [Matrix.det_apply]
  calc v (∑ σ : Equiv.Perm (Fin r), Equiv.Perm.sign σ • ∏ i, A (σ i) i)
      ≤ ∑ σ : Equiv.Perm (Fin r), v (Equiv.Perm.sign σ • ∏ i, A (σ i) i) := v.sum_le _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin r), ∏ j, M j := by
        refine Finset.sum_le_sum fun σ _ => ?_
        rw [unit_scalar_abs_value_invariant, map_prod]
        exact Finset.prod_le_prod₀ (fun i _ => v.nonneg _) (fun i _ => hA (σ i) i)
    _ = r.factorial * ∏ j, M j := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]

theorem nonarchimedean_det_bound_nonarchimedean_bounds_2 {r : ℕ} (v : AbsoluteValue K ℝ) (boolean_component_weight : IsNonarchimedean v)
    (A : Matrix (Fin r) (Fin r) K) (M : Fin r → ℝ) (hM : ∀ j, 0 ≤ M j)
    (hA : ∀ i j, v (A i j) ≤ M j) : v A.det ≤ ∏ j, M j := by
  rw [Matrix.det_apply]
  refine nonarchimedean_sum_bound_nonarchimedean_bounds_2 v boolean_component_weight _ _ _ (Finset.prod_nonneg fun j _ => hM j) fun σ _ => ?_
  rw [unit_scalar_abs_value_invariant, map_prod]
  exact Finset.prod_le_prod₀ (fun i _ => v.nonneg _) (fun i _ => hA (σ i) i)

theorem product_sup_bound {r : ℕ} {R : Type} [Fintype R] (v : AbsoluteValue K ℝ) (x : Fin r → R → K)
    (f : Fin r → R) : v (∏ j, x j (f j)) ≤ ∏ j, ⨆ a, v (x j a) := by
  rw [map_prod]
  exact Finset.prod_le_prod₀ (fun j _ => v.nonneg _)
    (fun j _ => le_ciSup (Finite.bddAbove_range (fun a => v (x j a))) (f j))

theorem product_sup_achieved {r : ℕ} {R : Type} [Fintype R] (v : AbsoluteValue K ℝ) (x : Fin r → R → K)
    (kernel_nonzero : ∀ j, ∃ a, x j a ≠ 0) : ∃ f : Fin r → R, ∏ j, ⨆ a, v (x j a) ≤ v (∏ j, x j (f j)) := by
  have hm : ∀ j, ∃ a, ∀ a', v (x j a') ≤ v (x j a) := by
    intro j
    obtain ⟨a0, -⟩ := kernel_nonzero j
    haveI : Nonempty R := ⟨a0⟩
    exact Finite.exists_max (fun a => v (x j a))
  choose f hf using hm
  refine ⟨f, ?_⟩
  rw [map_prod]
  refine Finset.prod_le_prod₀ (fun j _ => ?_) (fun j _ => ?_)
  · obtain ⟨a0, -⟩ := kernel_nonzero j
    exact (v.nonneg _).trans (le_ciSup (Finite.bddAbove_range (fun a => v (x j a))) a0)
  · obtain ⟨a0, -⟩ := kernel_nonzero j
    haveI : Nonempty R := ⟨a0⟩
    exact ciSup_le (hf j)

theorem sup_of_nonzero_is_positive {R : Type} [Fintype R] (v : AbsoluteValue K ℝ) (y : R → K) (a0 : R) (h : y a0 ≠ 0) :
    0 < ⨆ a, v (y a) := (v.pos h).trans_le (le_ciSup (Finite.bddAbove_range (fun a => v (y a))) a0)

theorem finprod_one_le {α : Type} (f : α → ℝ) (h : ∀ a, 1 ≤ f a) : 1 ≤ ∏ᶠ a, f a :=
  finprod_induction (fun t => 1 ≤ t) le_rfl (fun _ _ hx hy => one_le_mul_of_one_le_of_one_le hx hy) h

theorem infinite_place_multiset_product [NumberField K] (g : AbsoluteValue K ℝ → ℝ) :
    ((NumberField.multisetInfinitePlace K).map g).prod =
      ∏ w : InfinitePlace K, g w.1 ^ w.mult := by
  simp only [NumberField.multisetInfinitePlace, Multiset.map_bind, Multiset.prod_bind,
    Multiset.map_replicate, Multiset.prod_replicate]
  rfl

theorem fiber_card_le_kernel_card {G H : Type} [Group G] [Fintype G] [Group H] [DecidableEq H]
    (s : G →* H) (σ : H) :
    ((Finset.univ : Finset G).filter fun e => s e = σ).card ≤ Nat.card s.ker := by
  classical
  rcases ((Finset.univ : Finset G).filter fun e => s e = σ).eq_empty_or_nonempty with h | ⟨e₀, he₀⟩
  · simp [h]
  · have hk : Nat.card s.ker = ((Finset.univ : Finset G).filter fun e => s e = 1).card := by
      rw [Nat.card_eq_fintype_card, ← Fintype.card_subtype]
      exact Fintype.card_congr (Equiv.subtypeEquivRight fun e => MonoidHom.mem_ker)
    rw [hk]
    refine card_le_card_of_injOn (fun e => e₀⁻¹ * e) ?_ ?_
    · intro e he
      simp only [mem_coe, Finset.mem_univ, true_and, mem_filter] at he₀ he ⊢
      rw [map_mul, map_inv, he₀, he, inv_mul_cancel]
    · intro a _ b _ hab
      exact mul_left_cancel hab

end gen

section p_adic_main_theorem
variable {K : IntermediateField ℚ ℂ} [NumberField K]

def pair_shift (τ : K ≃ₐ[ℚ] K) : K →+* ℂ := (K.val : K →+* ℂ).comp (τ : K →+* K)

theorem infinite_place_norm_via_automorphism (τ : K ≃ₐ[ℚ] K) (y : K) :
    (InfinitePlace.mk (pair_shift τ)).1 y = ‖((τ y : K) : ℂ)‖ :=
  InfinitePlace.apply _ _

theorem galois_sum_over_infinite_places [IsGalois ℚ K] (g : AbsoluteValue K ℝ → ℝ) :
    ∑ τ : K ≃ₐ[ℚ] K, g (InfinitePlace.mk (pair_shift τ)).1 =
      ∑ w : InfinitePlace K, (w.mult : ℝ) * g w.1 := by
  classical
  have hinj : Function.Injective (pair_shift : (K ≃ₐ[ℚ] K) → (K →+* ℂ)) := by
    intro τ τ' h
    exact AlgEquiv.ext fun y => Subtype.ext (RingHom.congr_fun h y)
  have hcard : Fintype.card (K ≃ₐ[ℚ] K) = Fintype.card (K →+* ℂ) := by
    rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank, NumberField.Embeddings.card]
  have hb : Function.Bijective (pair_shift : (K ≃ₐ[ℚ] K) → (K →+* ℂ)) :=
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, hcard⟩
  calc ∑ τ : K ≃ₐ[ℚ] K, g (InfinitePlace.mk (pair_shift τ)).1
      = ∑ φ : K →+* ℂ, g (InfinitePlace.mk φ).1 :=
        hb.sum_comp (fun φ => g (InfinitePlace.mk φ).1)
    _ = ∑ w : InfinitePlace K, ∑ φ ∈ (Finset.univ : Finset (K →+* ℂ)).filter (fun φ => InfinitePlace.mk φ = w),
          g (InfinitePlace.mk φ).1 :=
        (Finset.sum_fiberwise Finset.univ InfinitePlace.mk _).symm
    _ = ∑ w : InfinitePlace K, (w.mult : ℝ) * g w.1 := by
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [Finset.sum_congr rfl fun φ hφ => by rw [(Finset.mem_filter.mp hφ).2], Finset.sum_const,
          nsmul_eq_mul, InfinitePlace.card_filter_mk_eq]

end p_adic_main_theorem

end theta_series_lie_algebra.approximation_height_bounds.nonarchimedean_bounds_2

namespace theta_series_lie_algebra.approximation_height_bounds.nonarchimedean_bounds_2

def option_elim_type (r : ℕ) (R : Type) : Option (Fin r) → Type := fun o => Option.elim o (Fin r → R) (fun _ => R)

instance option_elim_fintype (r : ℕ) (R : Type) [Fintype R] : ∀ o, Fintype (option_elim_type r R o)
  | none => inferInstanceAs (Fintype (Fin r → R))
  | some _ => inferInstanceAs (Fintype R)

def option_elim_fun {K : Type} {r : ℕ} {R : Type} (Y : (Fin r → R) → K) (x : Fin r → R → K) : ∀ o, option_elim_type r R o → K
  | none => Y
  | some j => x j

def option_sign_int (r : ℕ) : Option (Fin r) → ℤ := fun o => Option.elim o 1 (fun _ => -1)

end theta_series_lie_algebra.approximation_height_bounds.nonarchimedean_bounds_2

namespace theta_series_lie_algebra.approximation_height_bounds

open NumberField Finset theta_series_lie_algebra.approximation_height_bounds.nonarchimedean_bounds_2
open theta_series_lie_algebra.height_bounds_and_theta_series_approximation (minimal_height_height_bounds_and_theta_series_approximation)

theorem galois_height_sum_bound_main : theta_series_lie_algebra.height_bounds_and_theta_series_approximation.quotient_ker_one_minus_sigma_mod_range → theta_series_lie_algebra.height_bounds_and_theta_series_approximation.lie_adjoint_and_bilinear_forms := by
  intro h_alg_indep_apply K _ _ G R _ _ _ s d r x A η γ total_coeff_degree differentiability_of_matrix_determinant hη hA hx hσ
  classical
  obtain ⟨D, hD⟩ : ∃ D : K, D = A.det := ⟨_, rfl⟩
  rw [← hD] at differentiability_of_matrix_determinant hσ
  set kernel_vanishes_on_range_complement : AbsoluteValue K ℝ := (InfinitePlace.mk (pair_shift (1 : K ≃ₐ[ℚ] K))).1
  have kernel_nonzero : ∀ j, ∃ a, x j a ≠ 0 := by
    intro j
    by_contra hc
    push_neg at hc
    apply differentiability_of_matrix_determinant
    rw [hD]
    apply Matrix.det_eq_zero_of_column_eq_zero j
    intro i
    have h1 : kernel_vanishes_on_range_complement (A i j) ≤ 0 :=
      (hA i j kernel_vanishes_on_range_complement).trans (Real.iSup_le (fun a => by rw [hc a, map_zero]) le_rfl)
    exact (AbsoluteValue.eq_zero kernel_vanishes_on_range_complement).mp (le_antisymm h1 (kernel_vanishes_on_range_complement.nonneg _))
  set n : ℕ := Module.finrank ℚ K with n_def
  have hn : 0 < n := Module.finrank_pos
  obtain ⟨Y, h_y_def_4⟩ : ∃ Y : (Fin r → R) → K, Y = fun f => ∏ j, x j (f j) := ⟨_, rfl⟩
  obtain ⟨W, h_span⟩ : ∃ W : (Fin r → R) → K, W = fun f => D⁻¹ * Y f := ⟨_, rfl⟩
  have hsup : ∀ (v : AbsoluteValue K ℝ) j, 0 < ⨆ a, v (x j a) := fun v j => by
    obtain ⟨a, ha⟩ := kernel_nonzero j
    exact sup_of_nonzero_is_positive v (x j) a ha
  have hY : ∀ v : AbsoluteValue K ℝ, ∃ f, ∏ j, ⨆ a, v (x j a) ≤ v (Y f) := fun v => by
    rw [h_y_def_4]; exact product_sup_achieved v x kernel_nonzero
  have h_card_sum_bound_2 : ∀ (v : AbsoluteValue K ℝ) f, v (Y f) ≤ ∏ j, ⨆ a, v (x j a) := fun v f => by
    rw [h_y_def_4]; exact product_sup_bound v x f
  have sup_equals_prod : ∀ v : AbsoluteValue K ℝ, ⨆ f, v (Y f) = ∏ j, ⨆ a, v (x j a) := by
    intro v
    obtain ⟨f_i_nonzero, rational_in_zmultiples_implies_zero⟩ := hY v
    haveI : Nonempty (Fin r → R) := ⟨f_i_nonzero⟩
    exact le_antisymm (ciSup_le (h_card_sum_bound_2 v)) (rational_in_zmultiples_implies_zero.trans (le_ciSup (Finite.bddAbove_range (fun f => v (Y f))) f_i_nonzero))
  have h_prod_pos : ∀ v : AbsoluteValue K ℝ, 0 < ∏ j, ⨆ a, v (x j a) :=
    fun v => Finset.prod_pos fun j _ => hsup v j
  have h_second_5 : Y ≠ 0 := by
    intro h0
    obtain ⟨f, hf⟩ := hY kernel_vanishes_on_range_complement
    rw [congrFun h0 f] at hf
    have := h_prod_pos kernel_vanishes_on_range_complement
    simp only [Pi.zero_apply, map_zero] at hf
    linarith
  have h_etale_chart : ∀ v : AbsoluteValue K ℝ, 0 < v D := fun v => v.pos differentiability_of_matrix_determinant
  have term_aogivv : W ≠ 0 := by
    intro h0
    apply h_second_5
    funext f
    have h1 := congrFun h0 f
    rw [h_span] at h1
    simp only [Pi.zero_apply, mul_eq_zero, inv_eq_zero] at h1 ⊢
    exact h1.resolve_left differentiability_of_matrix_determinant
  have hWY : ∀ (v : AbsoluteValue K ℝ) f, v (W f) = v (Y f) / v D := by
    intro v f
    rw [h_span]
    simp only [map_mul, map_inv₀]
    ring
  have hB : minimal_height_height_bounds_and_theta_series_approximation (fun f => (Y f : ℂ)) ≤ ∑ j, minimal_height_height_bounds_and_theta_series_approximation (fun a => (x j a : ℂ)) := by
    have nonvanishing_log_representation : ∀ v : AbsoluteValue K ℝ,
        ∑ o, (option_sign_int r o : ℝ) * Real.log (⨆ k, v (option_elim_fun Y x o k)) ≤ 0 := by
      intro v
      rw [Fintype.sum_option]
      simp only [option_sign_int, option_elim_fun, Option.elim, Int.cast_one, Int.cast_neg, one_mul, neg_one_mul,
        Finset.sum_neg_distrib]
      change Real.log (⨆ f : Fin r → R, v (Y f)) + -∑ j, Real.log (⨆ a, v (x j a)) ≤ 0
      rw [sup_equals_prod v, Real.log_prod (fun j _ => (hsup v j).ne')]
      linarith
    have h2 := h_alg_indep_apply.2 K (Option (Fin r)) (option_elim_type r R) (option_elim_fun Y x) (option_sign_int r) 0
      (fun o => by
        cases o with
        | none => exact h_second_5
        | some j =>
          intro h
          obtain ⟨a, ha⟩ := kernel_nonzero j
          exact ha (congrFun h a))
      nonvanishing_log_representation (fun v _ => nonvanishing_log_representation v)
    rw [Fintype.sum_option] at h2
    simp only [option_sign_int, option_elim_fun, Option.elim, Int.cast_one, Int.cast_neg, one_mul, neg_one_mul,
      Finset.sum_neg_distrib] at h2
    change minimal_height_height_bounds_and_theta_series_approximation (fun f : Fin r → R => (Y f : ℂ)) + -∑ j, minimal_height_height_bounds_and_theta_series_approximation (fun a => (x j a : ℂ)) ≤ 0 at h2
    linarith
  have h_height_bound_23 : minimal_height_height_bounds_and_theta_series_approximation (fun f => (Y f : ℂ)) = Height.logHeight W / n := by
    refine ((h_alg_indep_apply.1 (Fin r → R) (fun f => (Y f : ℂ))).1 (Height.logHeight W / n)
      ⟨K, inferInstance, W, (D : ℂ), by exact_mod_cast differentiability_of_matrix_determinant, term_aogivv, fun f => ?_, ?_⟩).1
    · have e : D * W f = Y f := by rw [h_span]; exact mul_inv_cancel_left₀ differentiability_of_matrix_determinant _
      show ((Y f : K) : ℂ) = (D : ℂ) * ((W f : K) : ℂ)
      rw [← e]
      norm_cast
    · rw [div_mul_cancel₀]
      exact_mod_cast hn.ne'
  have h_sup_w_pos : ∀ v : AbsoluteValue K ℝ, 0 < ⨆ f, v (W f) := by
    intro v
    obtain ⟨f_i_nonzero, rational_in_zmultiples_implies_zero⟩ : ∃ f, W f ≠ 0 := by
      by_contra hc
      push_neg at hc
      exact term_aogivv (funext hc)
    exact sup_of_nonzero_is_positive v W f_i_nonzero rational_in_zmultiples_implies_zero
  have scale_step_degree : ∀ v : AbsoluteValue K ℝ,
      ∑ j, Real.log (⨆ a, v (x j a)) - Real.log (v D) ≤ Real.log (⨆ f, v (W f)) := by
    intro v
    obtain ⟨f, hf⟩ := hY v
    rw [← Real.log_prod (fun j _ => (hsup v j).ne'), ← Real.log_div (h_prod_pos v).ne' (h_etale_chart v).ne']
    apply Real.log_le_log (div_pos (h_prod_pos v) (h_etale_chart v))
    calc (∏ j, ⨆ a, v (x j a)) / v D ≤ v (Y f) / v D := div_le_div_of_nonneg_right hf (h_etale_chart v).le
      _ = v (W f) := (hWY v f).symm
      _ ≤ ⨆ f, v (W f) := le_ciSup (Finite.bddAbove_range (fun f => v (W f))) f
  have hnon : ∀ v : AbsoluteValue K ℝ, IsNonarchimedean v → 1 ≤ ⨆ f, v (W f) := by
    intro v boolean_component_weight
    obtain ⟨f, hf⟩ := hY v
    have h_obtain_mid : v D ≤ ∏ j, ⨆ a, v (x j a) := by
      rw [hD]; exact nonarchimedean_det_bound_nonarchimedean_bounds_2 v boolean_component_weight A _ (fun j => (hsup v j).le) (fun i j => hA i j v)
    calc (1 : ℝ) ≤ v (Y f) / v D := by rw [le_div_iff₀ (h_etale_chart v), one_mul]; linarith
      _ = v (W f) := (hWY v f).symm
      _ ≤ ⨆ f, v (W f) := le_ciSup (Finite.bddAbove_range (fun f => v (W f))) f
  have l_le_l_plus_kq : ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (⨆ f, w.1 (W f)) ≤
      Height.logHeight W := by
    unfold Height.logHeight
    rw [Height.mulHeight_eq term_aogivv]
    have e : (Height.AdmissibleAbsValues.archAbsVal : Multiset (AbsoluteValue K ℝ)) =
      NumberField.multisetInfinitePlace K := rfl
    rw [e, infinite_place_multiset_product]
    have hP : 0 < ∏ w : InfinitePlace K, (⨆ f, w.1 (W f)) ^ w.mult :=
      Finset.prod_pos fun w _ => pow_pos (h_sup_w_pos _) _
    have hF : 1 ≤ ∏ᶠ v : (Height.AdmissibleAbsValues.nonarchAbsVal : Set (AbsoluteValue K ℝ)),
        ⨆ f, (v : AbsoluteValue K ℝ) (W f) :=
      finprod_one_le _ fun v => hnon v (Height.AdmissibleAbsValues.isNonarchimedean _ v.2)
    rw [Real.log_mul hP.ne' (by linarith), Real.log_prod (fun w _ => (pow_pos (h_sup_w_pos _) _).ne')]
    have := Real.log_nonneg hF
    simp only [Real.log_pow]
    linarith
  obtain ⟨quasi_regular_sequence, hGf⟩ : ∃ quasi_regular_sequence : AbsoluteValue K ℝ → ℝ,
      quasi_regular_sequence = fun v => ∑ j, Real.log (⨆ a, v (x j a)) - Real.log (v D) := ⟨_, rfl⟩
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have h_in_span_4 : ∑ τ : K ≃ₐ[ℚ] K, quasi_regular_sequence (InfinitePlace.mk (pair_shift τ)).1 ≤ n * (r * η) := by
    rw [galois_sum_over_infinite_places]
    calc ∑ w : InfinitePlace K, (w.mult : ℝ) * quasi_regular_sequence w.1
        ≤ ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (⨆ f, w.1 (W f)) :=
          Finset.sum_le_sum fun w _ =>
            mul_le_mul_of_nonneg_left (by rw [hGf]; exact scale_step_degree w.1) (Nat.cast_nonneg _)
      _ ≤ Height.logHeight W := l_le_l_plus_kq
      _ = n * minimal_height_height_bounds_and_theta_series_approximation (fun f => (Y f : ℂ)) := by rw [h_height_bound_23]; field_simp
      _ ≤ n * (r * η) := by
          refine mul_le_mul_of_nonneg_left (hB.trans ?_) (Nat.cast_nonneg _)
          calc ∑ j, minimal_height_height_bounds_and_theta_series_approximation (fun a => (x j a : ℂ)) ≤ ∑ _j : Fin r, η := Finset.sum_le_sum fun j _ => hx j
            _ = r * η := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h_r_le_r_prime : Real.log ((r : ℝ) ^ r) = r * Real.log r := Real.log_pow _ _
  have finrank_pos_6 : (0 : ℝ) < (r : ℝ) ^ r := by
    rcases Nat.eq_zero_or_pos r with h | h
    · rw [h]; simp
    · exact pow_pos (by exact_mod_cast h) _
  have quasi_reg_bound : ∀ v : AbsoluteValue K ℝ, 0 ≤ quasi_regular_sequence v + r * Real.log r := by
    intro v
    have h1 := matrix_det_abs_value_bound v A (fun j => ⨆ a, v (x j a)) (fun i j => hA i j v)
    rw [← hD] at h1
    have h2 : (r.factorial : ℝ) ≤ (r : ℝ) ^ r := by exact_mod_cast Nat.factorial_le_pow r
    have h3 : v D ≤ (r : ℝ) ^ r * ∏ j, ⨆ a, v (x j a) :=
      h1.trans (mul_le_mul_of_nonneg_right h2 (h_prod_pos v).le)
    have h4 := Real.log_le_log (h_etale_chart v) h3
    rw [Real.log_mul finrank_pos_6.ne' (h_prod_pos v).ne', h_r_le_r_prime, Real.log_prod (fun j _ => (hsup v j).ne')] at h4
    rw [hGf]
    linarith
  have hγ : ∀ e : G, γ e ≤ quasi_regular_sequence (InfinitePlace.mk (pair_shift (s e))).1 + r * Real.log r := by
    intro e
    have h1 := hσ e
    have hp : 0 < ∏ j, ⨆ a, ‖((s e (x j a) : K) : ℂ)‖ := by
      have := h_prod_pos (InfinitePlace.mk (pair_shift (s e))).1
      simpa only [infinite_place_norm_via_automorphism] using this
    have h_prime_2 : 0 < ‖((s e D : K) : ℂ)‖ := by
      have := h_etale_chart (InfinitePlace.mk (pair_shift (s e))).1
      simpa only [infinite_place_norm_via_automorphism] using this
    have hsj : ∀ j, 0 < ⨆ a, ‖((s e (x j a) : K) : ℂ)‖ := by
      intro j
      have := hsup (InfinitePlace.mk (pair_shift (s e))).1 j
      simpa only [infinite_place_norm_via_automorphism] using this
    have h4 := Real.log_le_log h_prime_2 h1
    rw [Real.log_mul (mul_pos finrank_pos_6 (Real.exp_pos _)).ne' hp.ne',
      Real.log_mul finrank_pos_6.ne' (Real.exp_pos _).ne', Real.log_exp, h_r_le_r_prime,
      Real.log_prod (fun j _ => (hsj j).ne')] at h4
    rw [hGf]
    simp only [infinite_place_norm_via_automorphism]
    linarith
  set Q : (K ≃ₐ[ℚ] K) → ℝ := fun τ => quasi_regular_sequence (InfinitePlace.mk (pair_shift τ)).1 + r * Real.log r
    with hQ
  have h_log_height_nonneg_2 : ∀ τ, 0 ≤ Q τ := fun τ => quasi_reg_bound _
  have last_component_5 : ∑ e, Q (s e) ≤ Nat.card s.ker * ∑ τ, Q τ := by
    rw [← sum_fiberwise (Finset.univ : Finset G) s (fun e => Q (s e)), mul_sum]
    refine sum_le_sum fun τ _ => ?_
    have : ∑ e ∈ (Finset.univ : Finset G) with s e = τ, Q (s e) =
        ((Finset.univ : Finset G).filter fun e => s e = τ).card * Q τ := by
      rw [sum_congr rfl fun e he => by rw [(mem_filter.1 he).2], sum_const, nsmul_eq_mul]
    rw [this]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast fiber_card_le_kernel_card s τ) (h_log_height_nonneg_2 τ)
  have h_card_eq_d : (Fintype.card (K ≃ₐ[ℚ] K) : ℝ) = n := by
    rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank]
  have h_sum_zero : ∑ τ, Q τ ≤ n * (r * (η + Real.log r)) := by
    simp only [hQ, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, h_card_eq_d]
    linarith [h_in_span_4]
  have hGcard : Nat.card G = Nat.card s.ker * Nat.card s.range := by
    rw [← Subgroup.index_ker, Subgroup.card_mul_index]
  have h_factorization_13 : ((Nat.card s.ker : ℝ) * n) ≤ d * Nat.card G := by
    have : Nat.card s.ker * n ≤ d * Nat.card G := by
      rw [hGcard]
      calc Nat.card s.ker * n ≤ Nat.card s.ker * (d * Nat.card s.range) := Nat.mul_le_mul_left _ total_coeff_degree
        _ = d * (Nat.card s.ker * Nat.card s.range) := by ring
    exact_mod_cast this
  have hr0 : 0 ≤ (r : ℝ) * (η + Real.log r) :=
    mul_nonneg (Nat.cast_nonneg _) (add_nonneg hη (Real.log_natCast_nonneg r))
  calc ∑ e, γ e ≤ ∑ e, Q (s e) := Finset.sum_le_sum fun e _ => hγ e
    _ ≤ Nat.card s.ker * ∑ τ, Q τ := last_component_5
    _ ≤ Nat.card s.ker * (n * (r * (η + Real.log r))) :=
        mul_le_mul_of_nonneg_left h_sum_zero (Nat.cast_nonneg _)
    _ = (Nat.card s.ker * n) * (r * (η + Real.log r)) := by ring
    _ ≤ d * Nat.card G * (r * (η + Real.log r)) := mul_le_mul_of_nonneg_right h_factorization_13 hr0

end theta_series_lie_algebra.approximation_height_bounds

end
