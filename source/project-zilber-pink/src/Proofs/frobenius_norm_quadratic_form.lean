import Proofs.lie_algebra_projection
import Proofs.adjoin_conjugate_bounds

set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra.height_bounds_and_theta_series_approximation
open Matrix Complex matrix_quadratic_form_bounds NumberField
variable {g r : ℕ}

lemma conj_implies_same_norm {κ : Type} {x y : κ → ℂ} (h : valid_params_probabilistic_independence_bounds x y) : scaling_factor_existence y = scaling_factor_existence x := by
  obtain ⟨s, s0, rfl⟩ := h
  ext k; simp [scaling_factor_existence, mul_div_mul_left _ _ s0]
lemma same_norm_implies_conj {κ : Type} {x y : κ → ℂ} (hx : x ≠ 0) (h : scaling_factor_existence y = scaling_factor_existence x) : valid_params_probabilistic_independence_bounds x y := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hx
  have hj : x j ≠ 0 := hj
  have yj : y j ≠ 0 := fun c => by simpa [scaling_factor_existence, c, hj] using congrFun h (j, j)
  refine ⟨y j / x j, div_ne_zero yj hj, funext fun i => ?_⟩
  have : y i / y j = x i / x j := congrFun h (i, j)
  rw [div_eq_iff yj] at this
  rw [Pi.smul_apply, smul_eq_mul, this]; ring
lemma frobenius_twist_norm {A κ : Type} {X : Set A} {θ : A → κ → ℂ} {σ : ℂ ≃+* ℂ} {p p' : A} (h : F.filtered_module_data X θ σ p p') :
    scaling_factor_existence (θ p') = fun i => σ (scaling_factor_existence (θ p) i) := by
  rw [conj_implies_same_norm h.2.2]; ext i; simp [scaling_factor_existence]
lemma frobenius_extension_to_submodule {M : ℕ} {𝔲 : Sub r} (D : cell_lifting_data g r M 𝔲) {σ : ℂ ≃+* ℂ} {T T' : triplet_structure (g + r)}
    (h : F.filtered_module_data (extended_siegel_domain g r) (theta_series_lie_algebra.co M) σ T T') : F.filtered_module_data (extended_siegel_domain g r) D.θ σ T T' := by
  obtain ⟨h1, h2, s, s0, e⟩ := h
  obtain ⟨j, -⟩ := Function.ne_iff.1 (D.spectrum_ncard h1)
  refine ⟨h1, h2, s ^ (D.α j).degree, pow_ne_zero _ s0, funext fun i => ?_⟩
  rw [(D.hom j i).1]
  simp only [cell_lifting_data.θ, monomial_two_var, e, Finsupp.prod, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, map_prod, map_pow, Finsupp.degree_apply]
lemma ex_power_identity {M : ℕ} (h : 0 < M) : ex (1 / (2 * M ^ 2)) = height_bounds_and_theta_series_approximation.epsilon_M M ^ (4 : ℤ) := by
  have : (M : ℂ) ≠ 0 := by exact_mod_cast h.ne'
  rw [height_bounds_and_theta_series_approximation.epsilon_M, ← matrix_quadratic_form_bounds.valuation_gauss_sum_transcendence.exp_int_one]; congr 1; push_cast; field_simp; norm_num

def evaluate_symmetric_form (S : triplet_structure r) (o : optional_ordered_pair r) : ℂ := (fun j => (fin_enum_to_poly_ring o j : ℂ)) ⬝ᵥ S *ᵥ fun j => (fin_enum_to_poly_ring o j : ℂ)
lemma map_rat_cast_eval_eq (S : neighborhood_structure r ℚ) (m : algebraic_structure_data_centralizer_adjoin_approximation r) : evaluate_symmetric_form (S.map (Rat.cast : ℚ → ℂ)) (some m) = mod_p_map S m := by
  simp only [evaluate_symmetric_form, mod_p_map, fin_enum_to_poly_ring, Option.elim, dotProduct, mulVec, map_apply]; push_cast; rfl
lemma eval_additive_height_bounds_and_theta_series_approximation (S S' : triplet_structure r) (o : optional_ordered_pair r) : evaluate_symmetric_form (S + S') o = evaluate_symmetric_form S o + evaluate_symmetric_form S' o := by simp [evaluate_symmetric_form, add_mulVec]
lemma evaluate_symmetric_form_smul (c : ℂ) (S : triplet_structure r) (o : optional_ordered_pair r) : evaluate_symmetric_form (c • S) o = c * evaluate_symmetric_form S o := by simp [evaluate_symmetric_form, smul_mulVec]
lemma evaluate_symmetric_form_none_zero (S : triplet_structure r) : evaluate_symmetric_form S none = 0 := by simp [evaluate_symmetric_form, fin_enum_to_poly_ring, dotProduct]
lemma co_add_symmetric_offset (l : symplectic_orbit_axioms_bundle) (bound_iterated : germ_valuation_axioms) (M : ℕ) {𝔲 : Sub r} (hu : automorphic_data_structure_automorphic_equivariance_bounds 𝔲) {T : triplet_structure (g + r)} (hT : T ∈ extended_siegel_domain g r) {S : triplet_structure r}
    (hS : S ∈ extend_scalars_submodule_theta_series_lie_algebra ℂ 𝔲) (k : coefficient_sum_type g r M) : theta_series_lie_algebra.co M (T + corner_pair g S) k = theta_series_lie_algebra.co M T k * ex (evaluate_symmetric_form S k.1 / 2) := by
  have witt_trunc_lift : S.IsSymm := by
    induction hS using Submodule.span_induction with
    | mem x hx => obtain ⟨A, hA, rfl⟩ := hx; exact (hu A hA).map _
    | zero => exact isSymm_zero
    | add x y _ _ a b => exact a.add b
    | smul c x _ a => exact a.smul c
  obtain ⟨-, s, -, e⟩ := (l.orbit_decomposition_axioms_2 g r).1 T hT
  obtain ⟨m, e1, e2, g_inverse_lipschitz, -⟩ := (l.orbit_decomposition_axioms_2 g r).2.1 (delta_i T) hT.2 (abs_ev T) _ (s.add witt_trunc_lift)
  rw [e S, (((bound_iterated g r).1 _ m).2.2.2 M k).1, (((bound_iterated g r).1 _ hT).2.2.2 M k).1, e1, e2, g_inverse_lipschitz, mul_assoc, ← matrix_quadratic_form_bounds.valuation_gauss_sum_transcendence.exp_addition_formula]
  congr 2
  rw [← add_div]; exact congrArg (· / 2) (eval_additive_height_bounds_and_theta_series_approximation _ _ _)
lemma matrix_cast_injective {S : neighborhood_structure r ℚ} (h : S.IsSymm) (z : ∀ m, mod_p_map S m = 0) : S = 0 := by
  have d : ∀ i, S i i = 0 := fun i => by
    have := z ⟨(i, i), le_rfl⟩
    simpa [mod_p_map, dotProduct, mulVec] using this
  have o : ∀ i j, i < j → S i j = 0 := fun i j nat_log_eval => by
    have := z ⟨(i, j), nat_log_eval.le⟩
    have e : (fun k => if k = i ∨ k = j then (1 : ℚ) else 0) = Pi.single i 1 + Pi.single j 1 := by
      ext k
      by_cases a : k = i
      · subst a; simp [Pi.single_apply, nat_log_eval.ne]
      · by_cases b : k = j
        · subst b; simp [Pi.single_apply, a]
        · simp [Pi.single_apply, a, b]
    simp only [mod_p_map, e, mulVec_add, add_dotProduct, dotProduct_add, single_dotProduct, mulVec_single_one, col_apply, d,
      Pi.add_apply, h.apply i j] at this
    linarith
  ext i j
  rcases lt_trichotomy i j with c | rfl | c
  exacts [o i j c, d i, (h.apply j i).trans (o j i c)]
lemma bijective_eval_on_finite_set {𝔲 : Sub r} (hu : automorphic_data_structure_automorphic_equivariance_bounds 𝔲) : ∃ s : Finset (algebraic_structure_data_centralizer_adjoin_approximation r), Function.Bijective fun (S : 𝔲) (m : s) => mod_p_map S.1 m.1 := by
  classical
  let f : algebraic_structure_data_centralizer_adjoin_approximation r → Module.Dual ℚ 𝔲 := fun m =>
    { toFun := fun S => mod_p_map S.1 m
      map_add' := fun a b => by simp [mod_p_map, add_mulVec]
      map_smul' := fun c a => by simp [mod_p_map, smul_mulVec] }
  obtain ⟨κ, a, inverse_map_roundtrip, sp, li⟩ := exists_linearIndependent' ℚ f
  have : Fintype κ := Fintype.ofInjective a inverse_map_roundtrip
  let s := Finset.univ.image a
  let Φ : 𝔲 →ₗ[ℚ] s → ℚ := LinearMap.pi fun m => f m.1
  have inj : Function.Injective Φ := (injective_iff_map_eq_zero Φ).2 fun S h => Subtype.ext (matrix_cast_injective (hu _ S.2) fun m => by
    have : Submodule.span ℚ (Set.range (f ∘ a)) ≤ LinearMap.ker (Module.Dual.eval ℚ 𝔲 S) := Submodule.span_le.2 (by
      rintro _ ⟨i, rfl⟩; exact congrFun h ⟨a i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩)
    rw [sp] at this
    exact this (Submodule.subset_span (Set.mem_range_self m)))
  refine ⟨s, inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := Φ)
    (le_antisymm (LinearMap.finrank_le_finrank_of_injective inj) ?_)).1 inj⟩
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, Finset.card_image_of_injective _ inverse_map_roundtrip, ← Subspace.dual_finrank_eq]
  exact li.fintype_card_le_finrank

theorem every_group_element_has_lift (G : composite_prop_bundle) (l : symplectic_orbit_axioms_bundle) (b : frobenius_lift_theta_axioms_bundle) {M : ℕ} {c : ℝ} {𝒯 : Finset (Finset (separating_model_data g M))} (hg : good_function_structure_probabilistic_independence_bounds g M c 𝒯)
    {𝔲 : Sub r} (D : cell_lifting_data g r M 𝔲) : ∃ n : ℕ, ∀ p ∈ extended_siegel_domain g r, ∃ T ∈ theta_series_lie_algebra.shifted_set (pair_well_formed g 𝔲) p, seminorm_structure M 𝔲 T ∧
      ∀ (k : vector_field_and_frame_conditions) [NumberField k], height_bounds_and_theta_series_approximation.epsilon_M M ∈ k → (∀ i, scaling_factor_existence (D.θ T) i ∈ k) →
        (∀ i, IsAlgebraic ℚ (scaling_factor_existence (theta_series_lie_algebra.co M T) i)) ∧ (compatible_data k (scaling_factor_existence (theta_series_lie_algebra.co M T))).ncard ≤ n := by
  classical
  have hu : automorphic_data_structure_automorphic_equivariance_bounds 𝔲 := D.symm
  have graded_alg_hom_iterated := b.ps_val_galois g r M c 𝒯 hg
  obtain ⟨s, hs⟩ := bijective_eval_on_finite_set hu
  choose e he using fun m : s => hs.2 (Pi.single m 1)
  have exp : ∀ S ∈ extend_scalars_submodule_theta_series_lie_algebra ℂ 𝔲, ∀ m', evaluate_symmetric_form S (some m') = ∑ m : s, evaluate_symmetric_form S (some m.1) * mod_p_map (e m).1 m' := fun S hS m' => by
    induction hS using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨A, hA, rfl⟩ := hx
      have lin : ∀ m', mod_p_map (∑ m : s, mod_p_map A m.1 • e m).1 m' = ∑ m : s, mod_p_map A m.1 * mod_p_map (e m).1 m' := fun m' => by
        simp [mod_p_map, sum_mulVec, dotProduct_sum, smul_mulVec]
      have : (⟨A, hA⟩ : 𝔲) = ∑ m : s, mod_p_map A m.1 • e m := hs.1 (funext fun m => by
        simp only [lin, show ∀ a : s, mod_p_map (e a).1 m.1 = (Pi.single a 1 : s → ℚ) m from fun a => congrFun (he a) m]
        simp [Pi.single_apply])
      simp only [map_rat_cast_eval_eq]
      rw [← this] at lin
      exact_mod_cast lin m'
    | zero => simp [evaluate_symmetric_form]
    | add x y _ _ a b => simp only [eval_additive_height_bounds_and_theta_series_approximation, add_mul, Finset.sum_add_distrib, ← a, ← b]
    | smul c x _ a => simp only [evaluate_symmetric_form_smul, mul_assoc, ← Finset.mul_sum, ← a]
  let q : ℕ := ∏ x : s × algebraic_structure_data_centralizer_adjoin_approximation r, (mod_p_map (e x.1).1 x.2).den
  have q0 : 0 < q := Finset.prod_pos fun _ _ => Rat.den_pos _
  let Ω := Fintype.piFinset fun _ : optional_ordered_pair r => Polynomial.nthRootsFinset q (1 : ℂ)
  refine ⟨Ω.card, fun p hp => ?_⟩
  choose cc hc using (graded_alg_hom_iterated.off p hp).2
  let t : s → ℂ := fun m => Complex.log (theta_series_lie_algebra.co M p (none, cc none) / theta_series_lie_algebra.co M p (some m.1, cc (some m.1))) / (Real.pi * I)
  let S : triplet_structure r := ∑ m : s, t m • (e m).1.map (Rat.cast : ℚ → ℂ)
  have hS : S ∈ extend_scalars_submodule_theta_series_lie_algebra ℂ 𝔲 := Submodule.sum_mem _ fun m _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, (e m).2, rfl⟩)
  have W : ∀ T ∈ extended_siegel_domain g r, theta_series_lie_algebra.shifted_set (pair_well_formed g 𝔲) T = _ := fun T h => (((l.orbit_stabilizer_axioms_2 g r).2.2 T h).2.2.2.2.2 𝔲 hu).2.2.2
  have image_in_domain : p + corner_pair g S ∈ theta_series_lie_algebra.shifted_set (pair_well_formed g 𝔲) p := W p hp ▸ ⟨S, hS, rfl⟩
  have x0 : ex (0 / 2) = 1 := by simp [ex]
  have projection_existence : (Real.pi : ℂ) * I ≠ 0 := mul_ne_zero (by exact_mod_cast Real.pi_ne_zero) I_ne_zero
  have n0 : theta_series_lie_algebra.co M (p + corner_pair g S) (none, cc none) ≠ 0 := by
    rw [co_add_symmetric_offset l b.hB1 M hu hp hS, evaluate_symmetric_form_none_zero, x0, mul_one]; exact hc none
  have n1 : ∀ m ∈ s, theta_series_lie_algebra.co M (p + corner_pair g S) (some m, cc (some m)) = theta_series_lie_algebra.co M (p + corner_pair g S) (none, cc none) := fun m hm => by
    have : evaluate_symmetric_form S (some m) = t ⟨m, hm⟩ := by
      have : evaluate_symmetric_form S (some m) = ∑ a : s, t a * evaluate_symmetric_form ((e a).1.map (Rat.cast : ℚ → ℂ)) (some m) := by
        simp [S, evaluate_symmetric_form, sum_mulVec, dotProduct_sum, smul_mulVec]
      simp only [this, map_rat_cast_eval_eq, show ∀ a : s, mod_p_map (e a).1 m = (Pi.single a 1 : s → ℚ) ⟨m, hm⟩ from fun a => congrFun (he a) ⟨m, hm⟩]
      simp [Pi.single_apply, apply_ite]
    rw [co_add_symmetric_offset l b.hB1 M hu hp hS, co_add_symmetric_offset l b.hB1 M hu hp hS, evaluate_symmetric_form_none_zero, x0, mul_one, this, ex,
      show 2 * Real.pi * I * (t ⟨m, hm⟩ / 2) = t ⟨m, hm⟩ * (Real.pi * I) by ring, div_mul_cancel₀ _ projection_existence,
      Complex.exp_log (div_ne_zero (hc _) (hc _)), mul_div_cancel₀ _ (hc _)]
  refine ⟨_, image_in_domain, ⟨s, cc, hs, n0, n1⟩, fun k _ hz hk => ?_⟩
  have hT := image_in_domain.1
  generalize p + corner_pair g S = T at n0 n1 hk hT ⊢
  have sub : compatible_data k (scaling_factor_existence (theta_series_lie_algebra.co M T)) ⊆ (fun ω : optional_ordered_pair r → ℂ => scaling_factor_existence fun i : coefficient_sum_type g r M => theta_series_lie_algebra.co M T i * ω i.1) '' Ω := by
    rintro _ ⟨σ, hσ, rfl⟩
    obtain ⟨T', -, -, matrix_conjugate⟩ := b.galois_equivariance g r M hg.compatible_structure_canonical_family.1 hg.p_adic_main_theorem σ (hσ _ (by rw [matrix_quadratic_form_bounds.epsilon_M, ex_power_identity hg.compatible_structure_canonical_family.1]; exact zpow_mem hz _)) T hT
    obtain ⟨γ, hγ, T₁, h1, e1⟩ := (D.sep T hT T' matrix_conjugate.2.1).1 (same_norm_implies_conj (D.spectrum_ncard hT)
      ((frobenius_twist_norm (frobenius_extension_to_submodule D matrix_conjugate)).trans (funext fun i => hσ _ (hk i))))
    have e2 := frobenius_twist_norm matrix_conjugate
    rw [e1, conj_implies_same_norm (((graded_alg_hom_iterated.mem γ).1 hγ).2 T₁ h1.1)] at e2
    obtain ⟨S', hS', rfl⟩ := W T hT ▸ h1
    rw [funext (co_add_symmetric_offset l b.hB1 M hu hT hS')] at e2
    refine ⟨fun o => ex (evaluate_symmetric_form S' o / 2), Finset.mem_coe.2 (Fintype.mem_piFinset.2 fun o => ?_), e2⟩
    rw [Polynomial.mem_nthRootsFinset q0]
    rcases o with _ | m'
    · rw [evaluate_symmetric_form_none_zero, x0, one_pow]
    have : ∀ m : s, ∃ z : ℤ, q * (evaluate_symmetric_form S' (some m.1) * mod_p_map (e m).1 m') = 2 * z := fun m => by
      have h := congrFun e2 ((some m.1, cc (some m.1)), (none, cc none))
      simp only [scaling_factor_existence, n1 _ m.2, evaluate_symmetric_form_none_zero, x0, mul_one, div_self n0, map_one, mul_div_cancel_left₀ _ n0] at h
      obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h
      obtain ⟨w, hw⟩ : (mod_p_map (e m).1 m').den ∣ q := Finset.dvd_prod_of_mem (fun x : s × algebraic_structure_data_centralizer_adjoin_approximation r => (mod_p_map (e x.1).1 x.2).den)
        (Finset.mem_univ (m, m'))
      have a : evaluate_symmetric_form S' (some m.1) = 2 * n := mul_left_cancel₀ projection_existence (by linear_combination hn)
      have d : ((mod_p_map (e m).1 m' : ℚ) : ℂ) * (mod_p_map (e m).1 m').den = (mod_p_map (e m).1 m').num := by
        exact_mod_cast Rat.mul_den_eq_num (mod_p_map (e m).1 m')
      exact ⟨n * w * (mod_p_map (e m).1 m').num, by rw [a, hw]; push_cast; linear_combination 2 * n * w * d⟩
    choose z hz using this
    rw [ex, ← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
    refine ⟨∑ m, z m, ?_⟩
    have : q * evaluate_symmetric_form S' (some m') = 2 * ∑ m, (z m : ℂ) := by
      rw [exp S' hS', Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ => hz m
    push_cast
    linear_combination Real.pi * I * this
  have fin := (Ω.finite_toSet.image _).subset sub
  refine ⟨fun i => ?_, (Set.ncard_le_ncard sub (Ω.finite_toSet.image _)).trans
    ((Set.ncard_image_le Ω.finite_toSet).trans_eq (Set.ncard_coe_finset _))⟩
  have : IsAlgebraic k (scaling_factor_existence (theta_series_lie_algebra.co M T) i) := (G.f.galois_irred_dim k.toSubfield (matrix_quadratic_form_bounds.valuation_gauss_sum_transcendence.countable_subfield_of_algebraic_elements _ fun a h => matrix_quadratic_form_bounds.valuation_gauss_sum_transcendence.elements_of_k_are_algebraic k h)).2.1 _
    ((fin.image fun x => x i).countable.mono (by rintro _ ⟨σ, h, rfl⟩; exact ⟨_, ⟨σ, h, rfl⟩, rfl⟩))
  exact this.restrictScalars ℚ
end theta_series_lie_algebra.height_bounds_and_theta_series_approximation
