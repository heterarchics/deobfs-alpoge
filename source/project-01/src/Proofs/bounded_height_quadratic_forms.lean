import Proofs.hermitian_form_bounds
import Proofs.hilbert_schmidt_irreducibility
import Proofs.height_bound_quadratic_forms_4

namespace matrix_quadratic_forms_2

open MvPolynomial Height homogeneous_vanishing_height schmidt_evertse_ferretti_toolkit

section
variable {A M ι σ : Type} [Fintype ι] [Fintype σ] [DecidableEq σ] {p : A → ι → ℂ} {t : M → A} {x : M → ι → ℚ}
  {f : σ → ι} {D k : ℕ}

omit [Fintype ι] in
private theorem precompose_matrix_quadratic_forms (common : noetherian_property_homogeneous_vanishing_height p) {κ : Type} (φ : κ → ι) :
    noetherian_property_homogeneous_vanishing_height fun a => p a ∘ φ := fun τ _ H hH => by
  simpa only [eval_rename] using common τ (fun s => rename φ (H s)) fun s =>
    ⟨(hH s).1.imp fun _ h => h.rename_isHomogeneous, by simpa only [eval_rename] using (hH s).2⟩

omit [Fintype ι] in
private theorem bounded_height_solution_existence_matrix_quadratic_forms [Finite ι] [Nonempty σ] (common : noetherian_property_homogeneous_vanishing_height p)
    (free : ∀ (Q : MvPolynomial σ ℂ) n, Q.IsHomogeneous n → (∀ a, eval (p a ∘ f) Q = 0) → Q = 0)
    (dependent : ∀ φ : Option σ → ι, ∃ Q : MvPolynomial _ ℂ, Q ≠ 0 ∧ Q.IsHomogeneous D ∧ ∀ a, eval (p a ∘ φ) Q = 0)
    (polarization_condition_dual_rational_subgroup : ∀ m, residue_pair_def (algebraMap ℚ ℂ) (x m) (p (t m)))
    (dense : ∀ Q : MvPolynomial ι ℂ, Q.IsHomogeneous D → (∀ m, eval (p (t m)) Q = 0) → ∀ a, eval (p a) Q = 0)
    {μ : ℝ} (μ₀ : 0 ≤ μ) (low : ∀ m, logHeight (x m) ≤ μ) (b : ι) :
    ∃ v : (Fin D → Option σ) → ℚ, (∀ a, eval (p a) (map (algebraMap ℚ ℂ) (expand_via_dual f b v)) = 0) ∧
      (b ∉ Set.range f → ∃ a, eval (p a) (map (algebraMap ℚ ℂ) (pderiv b (expand_via_dual f b v))) ≠ 0) ∧ (∃ m, v m = 1) ∧
      logHeight v ≤ (Fintype.card σ + 1) ^ D * ((Fintype.card σ + 1) ^ D + D * μ) := by
  have := Fintype.ofFinite ι
  let φ : Option σ → ι := fun o => o.elim b f
  obtain ⟨Q, elliptic_curve_axioms, hQ, ratio_le_sum_cross⟩ := dependent φ
  obtain ⟨R, hR, hw, hs⟩ := homogeneous_vanishing_with_nonzero_derivative (precompose_matrix_quadratic_forms common φ) (Classical.arbitrary σ) free _ Q elliptic_curve_axioms
    hQ ratio_le_sum_cross
  obtain ⟨v, v1, v2, v3, bound_g_by_beta_J⟩ := auxiliary_height_bound_with_nonvanishing_derivative (algebraMap ℚ ℂ) (q := fun a => p a ∘ φ) (t := t)
    (x := fun m => x m ∘ φ) μ₀ (fun m => (polarization_condition_dual_rational_subgroup m).imp fun c hc => ⟨hc.1, congrArg (· ∘ φ) hc.2⟩)
    (fun m => (logHeight_comp_le _ _).trans (low m))
    (fun ρ hρ a => by
      simpa [expand_via_dual, φ] using dense (expand_via_dual f b ρ) (is_homogeneous_of_construction b ρ)
        (fun m => by simpa [expand_via_dual, φ] using hρ m) a) hR hw hs
  have e : map (algebraMap ℚ ℂ) (expand_via_dual f b v) = rename φ (∑ m, C (algebraMap ℚ ℂ (v m)) * ∏ j, X (m j)) := by
    simp only [expand_via_dual, φ, map_sum, map_mul, map_prod, map_C, map_X, rename_C, rename_X]
  refine ⟨v, fun a => ?_, fun hb => ?_, v3, by simpa using bound_g_by_beta_J⟩
  · rw [e, eval_rename]
    exact v1 a
  · simp only [← pderiv_map, e, φ, pderiv_rename_commute_homogeneous_vanishing_height_2 hb]
    exact v2

private theorem density_rank_lower_bound (common : noetherian_property_homogeneous_vanishing_height p)
    (free : ∀ (Q : MvPolynomial σ ℂ) n, Q.IsHomogeneous n → (∀ a, eval (p a ∘ f) Q = 0) → Q = 0)
    (polarization_condition_dual_rational_subgroup : ∀ m, residue_pair_def (algebraMap ℚ ℂ) (x m) (p (t m)))
    (dense : ∀ j ≤ k + Fintype.card ι * D, ∀ Q : MvPolynomial ι ℂ, Q.IsHomogeneous j →
      (∀ m, eval (p (t m)) Q = 0) → ∀ a, eval (p a) Q = 0)
    {E : ι → MvPolynomial ι ℚ} (hE : ∀ b, (E b).IsHomogeneous D)
    (h0 : ∀ b ∉ Set.range f, ∃ a, eval (p a) (map (algebraMap ℚ ℂ) (E b)) ≠ 0) (r : ℕ) :
    schmidt_evertse_ferretti_toolkit.strong_nondegeneracy r k f {y | ∃ m, y = x m ∧ ∀ b ∉ Set.range f, eval y (E b) ≠ 0} := by
  classical
  intro S hS h
  have key : ∀ (Q : MvPolynomial σ ℚ) (j : ℕ), j ≤ k → Q.IsHomogeneous j →
      (∀ u ∈ (· ∘ f) '' {y | ∃ m, y = x m ∧ ∀ b ∉ Set.range f, eval y (E b) ≠ 0}, eval u Q = 0) → Q = 0 := by
    intro Q j hj hQ hz
    by_contra elliptic_curve_axioms
    let s : Finset ι := Finset.univ.filter (· ∉ Set.range f)
    have hG : (rename f Q * ∏ b ∈ s, E b).IsHomogeneous (j + ∑ _b ∈ s, D) :=
      hQ.rename_isHomogeneous.mul (IsHomogeneous.prod _ _ _ fun b _ => hE b)
    have hle : j + ∑ _b ∈ s, D ≤ k + Fintype.card ι * D := by
      rw [Finset.sum_const, smul_eq_mul]
      exact add_le_add hj (Nat.mul_le_mul_right D (Finset.card_le_univ s))
    have h1 := dense _ hle _ (hG.map (algebraMap ℚ ℂ)) fun m => ((polarization_condition_dual_rational_subgroup m).eval_zero_iff_homogeneous hG).2 (by
      rw [map_mul, map_prod, mul_eq_zero, eval_rename]
      refine or_iff_not_imp_right.2 fun hp => hz _ ⟨x m, ⟨m, rfl, fun b hb => ?_⟩, rfl⟩
      exact Finset.prod_ne_zero_iff.1 hp b (Finset.mem_filter.2 ⟨Finset.mem_univ b, hb⟩))
    obtain ⟨a, ha⟩ := common (Option s)
      (fun o => map (algebraMap ℚ ℂ) (o.elim (rename f Q) fun b => E b)) fun o => by
        rcases o with _ | b
        · refine ⟨⟨j, hQ.rename_isHomogeneous.map _⟩, not_forall.1 fun hq => elliptic_curve_axioms ?_⟩
          refine map_injective _ (algebraMap ℚ ℂ).injective ((free _ j (hQ.map _) fun a => ?_).trans (map_zero _).symm)
          rw [← eval_rename, ← map_rename]
          exact hq a
        · exact ⟨⟨D, (hE b).map _⟩, h0 b (Finset.mem_filter.1 b.2).2⟩
    have h2 := h1 a
    rw [map_mul, map_mul, map_prod, map_prod] at h2
    exact mul_ne_zero (ha none) (Finset.prod_ne_zero_iff.2 fun b hb => ha (some ⟨b, hb⟩)) h2
  by_contra! kernel_nonzero
  choose! w hw using fun H hH => (h H hH).2
  refine Finset.prod_ne_zero_iff.2 (fun H hH => (h H hH).1) (MvPolynomial.funext fun y => ?_)
  rw [map_zero]
  refine weighted_homogeneous_schmidt_evertse_ferretti_toolkit.homogeneous_vanishing_transfer_schmidt_evertse_ferretti_toolkit_2 (T := Set.univ) (fun Q j hj hQ hz u _ => by rw [key Q j hj hQ hz, map_zero])
    ⟨_, IsWeightedHomogeneous.prod S _ w hw⟩ ((totalDegree_finsetProd _ _).trans hS) (fun u hu => ?_)
    (fun j l => y (j, l)) fun _ => trivial
  choose y' hy' hu using hu
  obtain ⟨H, hH, hz⟩ := kernel_nonzero y' hy'
  rw [map_prod]
  refine Finset.prod_eq_zero hH ?_
  simpa only [← hu, Function.comp_apply] using hz

end

theorem schmidt_bundled_subspace_theorem {e : ℕ → ℕ} {C : ℕ → ℕ → ℕ} (h : elimination_height_bounds.determinant_height_bound_statement e C) {A M ι : Type} [Fintype ι] {g n r D : ℕ}
    {p : A → ι → ℂ} (T : A → Matrix ι (Option (Fin g)) ℂ) (common : noetherian_property_homogeneous_vanishing_height p)
    (kernel : ∀ j (Q : MvPolynomial ι ℂ), Q.IsHomogeneous j → (∀ a, eval (p a) Q = 0) →
      ∀ a j, ∑ b, eval (p a) (pderiv b Q) * T a b j = 0) (rank : ∀ a, submatrix_det (T a) ≠ 0)
    (dependent : ∀ f : Option (Option (Fin g)) → ι, ∃ Q : MvPolynomial _ ℂ, Q ≠ 0 ∧ Q.IsHomogeneous D ∧
      ∀ a, eval (p a ∘ f) Q = 0) (hι : Fintype.card ι ≤ n) (hD : D ≤ n) (hg : g ≤ n) {t : M → A} {x : M → ι → ℚ}
    (polarization_condition_dual_rational_subgroup : ∀ m, residue_pair_def (algebraMap ℚ ℂ) (x m) (p (t m)))
    (dense : ∀ j ≤ effective_bound_composition e n r + n * n, ∀ Q : MvPolynomial ι ℂ, Q.IsHomogeneous j →
      (∀ m, eval (p (t m)) Q = 0) → ∀ a, eval (p a) Q = 0) {η μ : ℝ} (μ₀ : 0 ≤ μ) (low : ∀ m, logHeight (x m) ≤ μ)
    (distance_p1X_2L : ∀ m π, residue_pair_def (algebraMap ℚ ℂ) π (submatrix_det (T (t m))) → η + (g + 1) * logHeight (x m) ≤ logHeight π) :
    r * η ≤ polynomial_n_r_bound n * (μ + 1) + (∑ m ∈ Finset.range (effective_bound_composition e n r), C m 1 : ℕ) := by
  classical
  obtain ⟨f, free⟩ := free_extension_exists T common kernel fun a => Function.ne_iff.1 (rank a)
  choose ρ product_triple_le rho_eq_s_on_G2 h_rho_properties h_rho_property using bounded_height_solution_existence_matrix_quadratic_forms common free dependent polarization_condition_dual_rational_subgroup
    (dense D (hD.trans ((Nat.le_mul_self n).trans (Nat.le_add_left _ _)))) μ₀ low
  have inj : Function.Injective f := fun i j o => X_injective (R := ℂ) (sub_eq_zero.1 (free _ 1
    ((isHomogeneous_X ℂ i).sub (isHomogeneous_X ℂ j)) fun a => by simp [o]))
  have house_pow_le_pow_house : (g + 2) ^ D ≤ (n + 2) ^ n :=
    (Nat.pow_le_pow_left (by omega) D).trans (Nat.pow_le_pow_right (by omega) hD)
  have morphism_evaluation_at_points : Fintype.card (ι × (Fin D → Option (Option (Fin g)))) ≤ n * (n + 2) ^ n := by
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_option, Fintype.card_option, Fintype.card_fin,
      Fintype.card_fin]
    exact Nat.mul_le_mul hι house_pow_le_pow_house
  have h_mul_le_left_3 := Nat.mul_le_mul_left r hι
  have key := schmidt_bound_corollary (n := n * (n + 2) ^ n + r * n + r + n + 1) (r := r) (R := computable_pred_degree_bounded D f)
    (z := fun s : _ × _ => ρ s.1 s.2) (η := η) h inj (by omega) (by omega) (fun b _ => is_left_of_degree_bound (by omega) b) μ₀
    (fun y hy => ?_) (density_rank_lower_bound (D := D - 1) common free polarization_condition_dual_rational_subgroup
      (fun j hj => dense j (hj.trans (Nat.add_le_add_left (Nat.mul_le_mul hι (by omega)) _)))
      (fun b => (is_homogeneous_of_construction b (ρ b)).pderiv) rho_eq_s_on_G2 r)
  · have hz : logHeight (fun s : _ × _ => ρ s.1 s.2) ≤
        (n * ((n + 2) ^ n * ((n + 2) ^ n + n)) : ℕ) * (μ + 1) := by
      refine ((log_height_flattened_product_bound ρ h_rho_properties).trans (Finset.sum_le_sum fun b _ => h_rho_property b)).trans ?_
      have h1 : ((Fintype.card (Option (Fin g)) : ℝ) + 1) ^ D ≤ (n + 2) ^ n := by
        rw [Fintype.card_option, Fintype.card_fin]
        exact_mod_cast house_pow_le_pow_house
      have h2 : (D : ℝ) ≤ n := Nat.cast_le.2 hD
      have h3 : (Fintype.card ι : ℝ) ≤ n := Nat.cast_le.2 hι
      have h4 : (0 : ℝ) ≤ (n + 2) ^ n := by positivity
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      push_cast
      rw [mul_assoc, mul_assoc]
      gcongr
      nlinarith [mul_nonneg h4 μ₀, mul_le_mul_of_nonneg_right h2 μ₀, n.cast_nonneg (α := ℝ)]
    have h5 := mul_le_mul (add_le_add_left (Nat.cast_le (α := ℝ).2 morphism_evaluation_at_points) 1) hz (logHeight_nonneg _) (by positivity)
    rw [Rat.numberField_discr, Module.finrank_self, Int.cast_one, abs_one, Real.log_one, add_zero, mul_one] at key
    rw [effective_bound_composition, polynomial_n_r_bound]
    push_cast at key h5 ⊢
    linarith
  · obtain ⟨m, rfl, hs⟩ := hy
    simp only [eval_map_eq_apply]
    have h1 (b) (hb : b ∉ Set.range f) :
        eval (x m) (expand_via_dual f b (ρ b)) = 0 ∧ eval (x m) (pderiv b (expand_via_dual f b (ρ b))) ≠ 0 :=
      ⟨((polarization_condition_dual_rational_subgroup m).eval_zero_iff_homogeneous (is_homogeneous_of_construction b (ρ b))).1 (product_triple_le b _), hs b hb⟩
    refine ⟨vandermonde_nonvanishing h1, low m, fun v ratio_le_sum_cross => ?_⟩
    rw [Fintype.card_option, Fintype.card_fin, Nat.cast_add_one]
    refine distance_p1X_2L m _ ?_
    obtain ⟨κ, hκ, hp⟩ := polarization_condition_dual_rational_subgroup m
    have h2 := determinant_scaling_identity_schmidt_evertse_ferretti_toolkit (algebraMap ℚ ℂ) hκ h1 ratio_le_sum_cross (T (t m)) fun b _ j => by
      rw [← hp, ← ring_hom_map_construction]
      exact kernel D _ ((is_homogeneous_of_construction b (ρ b)).map _) (product_triple_le b) _ j
    exact ⟨_, fun o => rank (t m) (h2.trans (by rw [o, zero_smul])), h2⟩

end matrix_quadratic_forms_2
