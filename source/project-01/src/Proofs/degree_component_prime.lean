import Proofs.irreducibility_framework
import Proofs.resultant_substitution_estimates
import Proofs.homogeneous_eval_decomposition

set_option autoImplicit false
noncomputable section

open MvPolynomial derivation_frame_existence

namespace ideal_saturation_main_theorems.homogeneous_component_evaluation
variable {s N n d a b : ℕ}

theorem linear_map_preserves_reduction {k : Type} [Field k] {f : exponential_map_posdef N k} (p : f.IsHomogeneous 1) : ∃ c : Fin N → k, f = ∑ j, C (c j) * X j := by
  have p : f ∈ homogeneousSubmodule (Fin N) k 1 := p
  rw [homogeneousSubmodule_one_eq_span_X] at p
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun k).1 p
  exact ⟨c, by simp only [smul_eq_C_mul]⟩

theorem gl_one_section_exists (o : auxiliary_data_spectral_sl2_analytic) {k : Type} [Field k] [CharZero k] {F : approximate_eigen_valuation s N k} (holds_commutation_under_algebra_map : good_polynomial_structure_ideal_saturation_main_theorems n d a b F) (Y : Matrix (Fin N) (Fin N) k)
    (h : ∀ f ∈ witt_ideal d F, f.IsHomogeneous d → H_det_one Y f ∈ witt_ideal d F) : ∃ μ : k, Y = μ • (1 : Matrix (Fin N) (Fin N) k) := by
  obtain ⟨G, lift_upper_half_plane, hG⟩ := o.nonvanishing_det s N n d a b k F holds_commutation_under_algebra_map
  have hh := fun j => (hG _).1 (Submodule.subset_span ⟨j, rfl⟩)
  have power_eight_le_two_pow := (o.matrix_determinant_polynomial_ideal_saturation_main_theorems s N d k G fun j => (hh j).2).2.2.2.2.2.2.2.1 Y
  choose c hc using fun j => completion_lipschitz_norm_bounds.update_resultant_additivity G j (G j) (sub_mem ((hG _).2 ⟨h _ (hh j).1 (hh j).2, completion_lipschitz_norm_bounds.substitution_preserves_homogeneity_resultant_substitution_properties Y (hh j).2 holds_commutation_under_algebra_map.pos⟩) (Submodule.subset_span ⟨j, rfl⟩))
  simp only [add_sub_cancel, Function.update_eq_self] at hc
  simp only [hc, ← lift_upper_half_plane] at power_eight_le_two_pow
  have z : matrix_differential_operator_ideal_saturation_main_theorems (Y + (-((∑ j, (1 + c j)) / (((s + 1) * d : ℕ) : k))) • 1) F = 0 := by
    rw [completion_lipschitz_norm_bounds.resultant_additive_in_matrix, ((o.matrix_substitution_polynomial s N k F).2.2.2.1 d holds_commutation_under_algebra_map.additive_map_vanishes_on_closure).2.2.1, ← mul_assoc, ← map_mul, neg_mul, div_mul_cancel₀ _ (Nat.cast_ne_zero.2 (Nat.mul_pos s.succ_pos holds_commutation_under_algebra_map.pos).ne'), power_eight_le_two_pow,
      map_neg, neg_mul, map_sum, Finset.sum_mul, add_neg_eq_zero]
    exact Finset.sum_congr rfl fun j _ => by rw [map_add, map_one, add_mul, one_mul]
  generalize (∑ j, (1 + c j)) / (((s + 1) * d : ℕ) : k) = μ at z
  obtain ⟨I, hI⟩ := holds_commutation_under_algebra_map.trans
  have := Matrix.eq_zero_of_mulVec_eq_zero hI (v := fun r => (Y + (-μ) • (1 : Matrix (Fin N) (Fin N) k)) r.1 r.2) (funext fun q =>
    ((o.matrix_substitution_polynomial s N k F).2.2.2.2.2.2.1 _ I q).symm.trans (by rw [z]; rfl))
  refine ⟨μ, ?_⟩
  rw [← add_neg_eq_zero, ← neg_smul]
  exact Matrix.ext fun i j => congrFun this (i, j)

theorem height_one_ideal (o : auxiliary_data_spectral_sl2_analytic) {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {F : approximate_eigen_valuation s N k} (holds_commutation_under_algebra_map : good_polynomial_structure_ideal_saturation_main_theorems n d a b F) : (witt_ideal d F).IsPrime := by
  obtain ⟨⟨hG, sum_is_type_fn, -⟩, sp, ln, -⟩ := holds_commutation_under_algebra_map.nice
  have sc := gl_one_section_exists o holds_commutation_under_algebra_map
  have st := o.sat N k (gen (logHeight_sum_bound d F))
  have det_nonzero_adjoin := (o.gen N k _ (logHeight_sum_bound d F)).1 k (RingHom.id k)
  have decode_index := fun f => o.radical N _ k _ (logHeight_sum_bound d F) sum_is_type_fn f k (RingHom.id k)
  have hI : ∀ f ∈ witt_ideal d F, ∀ x, is_pull_family (gen (logHeight_sum_bound d F)) (RingHom.id k) x → eval x f = 0 := fun f hf x hx => ((st.2.2.2.1 k _ x).1.2 hx).2 f hf
  obtain ⟨x₀, h₀⟩ : ∃ x, is_pull_family (gen (logHeight_sum_bound d F)) (RingHom.id k) x := by
    by_contra hn
    obtain ⟨α, hα⟩ := support_nonempty.2 holds_commutation_under_algebra_map.ne
    have := (Finset.mem_filter.1 (holds_commutation_under_algebra_map.additive_map_vanishes_on_closure hα)).2 0
    obtain ⟨i, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero (this.trans_ne holds_commutation_under_algebra_map.pos.ne')
    exact one_ne_zero (congrFun (sp k (RingHom.id k) (fun _ => 1) fun x hx => (hn ⟨x, hx⟩).elim) i)
  obtain ⟨P, e, u, analytic_shift, le, hu, u₀, hs⟩ := split {x | is_pull_family (gen (logHeight_sum_bound d F)) (RingHom.id k) x} (witt_ideal d F) hI (fun x x0 h => ⟨x0, fun f hf => h f (st.1 hf)⟩)
    (fun x hx c c0 => (det_nonzero_adjoin _).1.2 ⟨smul_ne_zero c0 hx.1, fun j => (ideal_containment_preserved_under_scaling (hG j) c x).trans (mul_eq_zero_of_left (((det_nonzero_adjoin x).1.1 hx).2 j) _)⟩) (fun x hx => by
      obtain ⟨ι, κ, h, h1, h2⟩ := sum_is_type_fn k _ x hx
      have h3 : eval x h * eval x (det_update_col_def (logHeight_sum_bound d F) ι κ) ≠ 0 := (map_mul (eval x) _ _).symm.trans_ne h2
      obtain ⟨P, analytic_shift, hP⟩ := o.prime_ideal_existence N _ k (logHeight_sum_bound d F ∘ ι) κ x (fun i => ((det_nonzero_adjoin x).1.1 hx).2 _) (right_ne_zero_of_mul h3)
      refine ⟨P, analytic_shift, fun f => (hP f).trans ⟨fun ⟨g, g1, g2⟩ => ⟨g, g1, st.1 (Ideal.span_mono (Set.range_comp_subset_range _ _) g2)⟩, fun ⟨g, g1, g2⟩ => ?_⟩⟩
      obtain ⟨l, hl⟩ := Function.ne_iff.1 hx.1
      obtain ⟨e, he⟩ := g2 l
      refine ⟨h * (X l ^ e * g), ?_, ?_⟩
      · rw [map_mul, map_mul, map_pow, eval_X]
        exact mul_ne_zero (left_ne_zero_of_mul h3) (mul_ne_zero (pow_ne_zero _ hl) g1)
      · rw [mul_assoc, mul_assoc]
        exact (Submodule.span_le (p := Submodule.comap (LinearMap.mulLeft _ h) (gen (logHeight_sum_bound d F ∘ ι)))).2 (Set.forall_mem_range.2 h1) he) h₀
  have : ∀ i, ∃ c : Fin N → k, ∀ x, is_pull_family (gen (logHeight_sum_bound d F)) (RingHom.id k) x → ∀ l, eval x (u l) * x i = x l ^ e * ∑ j, c j * x j := fun i => by
    obtain ⟨f, p, q⟩ := ln e (fun l => u l * X i) (fun l => (hu l).mul (isHomogeneous_X _ _)) fun l l' => decode_index _ fun x hx => by
      show eval x _ = 0
      rcases hs x hx with h | h
      · simp [h.2]
      · simp only [map_sub, map_mul, map_pow, eval_X, h]
        ring
    obtain ⟨c, rfl⟩ := linear_map_preserves_reduction p
    exact ⟨c, fun x hx l => by simpa [sub_eq_zero] using hI _ (q l) x hx⟩
  choose Y hY using this
  have residual_vector : ∀ x, is_pull_family (gen (logHeight_sum_bound d F)) (RingHom.id k) x → (∀ l, eval x (u l) = 0) → ∀ i, ∑ j, Y i j * x j = 0 := fun x hx h i => by
    obtain ⟨l, hl⟩ := Function.ne_iff.1 hx.1
    exact (mul_eq_zero.1 ((hY i x hx l).symm.trans (by rw [h, zero_mul]))).resolve_left (pow_ne_zero _ hl)
  have parameter_y_at_least_one : ∀ x, is_pull_family (gen (logHeight_sum_bound d F)) (RingHom.id k) x → (∀ l, eval x (u l) = x l ^ e) → ∀ i, ∑ j, Y i j * x j = x i := fun x hx h i => by
    obtain ⟨l, hl⟩ := Function.ne_iff.1 hx.1
    exact mul_left_cancel₀ (pow_ne_zero e hl) ((hY i x hx l).symm.trans (by rw [h]))
  obtain ⟨μ, hμ⟩ := sc (.of Y) fun f hf hd => decode_index _ fun x hx => by
    have ev : eval x (H_det_one (.of Y) f) = ∑ i, (∑ j, Y i j * x j) * eval x (pderiv i f) := by
      simp only [H_det_one, map_sum, map_mul, eval_C, eval_X, Matrix.of_apply, Finset.sum_mul, mul_assoc]
    refine ev.trans ?_
    rcases hs x hx with h | h
    · simp [residual_vector x hx h.2]
    · have := congrArg (eval x) hd.sum_X_mul_pderiv
      simpa [parameter_y_at_least_one x hx h, hI f hf x hx] using this
  have monomial_product_foundations : ∀ (x : Fin N → k) i, ∑ j, Y i j * x j = μ * x i := fun x i => by
    have : ∀ j, Y i j = (μ • (1 : Matrix (Fin N) (Fin N) k)) i j := fun j => congrFun (congrFun hμ i) j
    simp [this, Matrix.one_apply]
  obtain ⟨l, hl⟩ := Function.ne_iff.1 h₀.1
  have m0 : μ = 0 := (mul_eq_zero.1 ((monomial_product_foundations x₀ l).symm.trans (residual_vector x₀ h₀ u₀ l))).resolve_right hl
  have : witt_ideal d F = P := le_antisymm le fun p hp => decode_index p fun x hx => (hs x hx).elim (fun h => h.1 p hp) fun h =>
    (hx.1 (funext fun i => (parameter_y_at_least_one x hx h i).symm.trans ((monomial_product_foundations x i).trans (by rw [m0, zero_mul]; rfl)))).elim
  exact this ▸ analytic_shift

theorem up (o : auxiliary_data_spectral_sl2_analytic) {K L : Type} [Field K] [Field L] (ψ : K →+* L) (F : approximate_eigen_valuation s N K) : witt_ideal d (map ψ F) = (witt_ideal d F).map (map ψ) := by
  letI := ψ.toAlgebra
  obtain ⟨⟨ε, -, hε⟩, -⟩ := o.logHeight_sum_bound s N d
  have e : logHeight_sum_bound d (map ψ F) = span_2 ψ (logHeight_sum_bound d F) := funext fun β => MvPolynomial.ext _ _ fun α => by rw [hε, span_2, coeff_map, coeff_map, hε]
  rw [witt_ideal, e, ((o.gen N K _ (logHeight_sum_bound d F)).2.2.2 L ψ).1]
  exact (o.field N K L _).2.1
end ideal_saturation_main_theorems.homogeneous_component_evaluation

namespace ideal_saturation_main_theorems
open homogeneous_component_evaluation
theorem main_result_from_ordering_hypothesis : auxiliary_data_spectral_sl2_analytic → is_prime_variety := by
  intro o s N n d a b K _ _ F holds_commutation_under_algebra_map
  have st := o.sat N K (gen (logHeight_sum_bound d F))
  refine ⟨fun f => ⟨fun h => st.2.2.1 _ (Ideal.span_mono ?_) h, fun h => st.2.1.le ((o.sat N K _).2.2.1 _ (Ideal.span_le.2 fun g hg => hg.1) h)⟩, fun k _ φ => ?_, ?_⟩
  · rintro _ ⟨j, rfl⟩
    exact ⟨st.1 (Ideal.subset_span ⟨j, rfl⟩), holds_commutation_under_algebra_map.nice.1.1 j⟩
  · haveI : CharZero k := charZero_of_injective_ringHom φ.injective
    have g1 := ((o.h_invariance_props s N n d a b K F).2 k φ).2 holds_commutation_under_algebra_map
    have g2 := ((o.h_invariance_props s N n d a b k _).2 _ (algebraMap k (AlgebraicClosure k))).2 g1
    have s1 := o.sat N k (gen (logHeight_sum_bound d (map φ F)))
    refine ⟨witt_ideal d (map φ F), ?_, fun f => ?_, fun f hf p => ?_⟩
    · have := height_one_ideal o g2
      rw [up o] at this
      rw [← (o.field N k (AlgebraicClosure k) (witt_ideal d (map φ F))).1]
      exact Ideal.comap_isPrime _ _
    · rw [← up o]
      exact ⟨fun h => s1.2.1.ge h, fun h => s1.2.1.le h⟩
    · obtain ⟨c, rfl⟩ := linear_map_preserves_reduction p
      have := g1.nice.2.1 _ (algebraMap k (AlgebraicClosure k)) (fun i => algebraMap k _ (c i)) fun x hx => by
        have := ((s1.2.2.2.1 _ _ x).1.2 hx).2 _ hf
        simpa [eval₂_sum] using this
      exact Finset.sum_eq_zero fun i _ => by rw [(map_eq_zero _).1 (congrFun this i), map_zero, zero_mul]
  · obtain ⟨e, γ, h⟩ := holds_commutation_under_algebra_map.nice.1.2.2
    exact ⟨e, γ, (st.2.2.2.2.2.1 n a b e γ).2 h⟩
theorem main_result_with_ordering_and_auxiliary : auxiliary_data_spectral_sl2_analytic → irreducibility_data → is_prime_variety := fun o _ => main_result_from_ordering_hypothesis o
end ideal_saturation_main_theorems
