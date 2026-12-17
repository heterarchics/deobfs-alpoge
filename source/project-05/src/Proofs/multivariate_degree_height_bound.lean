module
public import Proofs.jacobian_height_bounds
public import Proofs.derivation_restrict_scalars
public import Proofs.finite_place_height_bounds_2
public import Proofs.height_bound_nonvanishing

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main
open NumberField Height Module MvPolynomial IsDedekindDomain bounded_height_framework.V height_and_valuation_bounds valuation_height_bounds_5

private theorem multivariate_poly_degree_bound {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}
    (ω : gluing_data_structure_derivation_height_main ρ) (R : ℕ) : 1 ≤ bounding_constant_embedding_height_iteration ω R := by
  unfold bounding_constant_embedding_height_iteration
  have : (0 : ℝ) ≤ 2 * ω.g * (∑ p : Fin ω.g × Fin (r + 1) × Fin (r + 1),
      (ω.c p.1 p.2.1 p.2.2).support.card) * (R : ℝ) ^ 2 := by positivity
  linarith

private theorem cauchy_schwarz_weighted_bound {w_cmp w_upper_bound X Y Z span_2 hP hξ C₁ C₀ ε L : ℝ} (hcmp : w_cmp ≤ w_upper_bound + X + Y + Z)
    (h_height_bound_23 : w_upper_bound ≤ ε * hP + C₁ * (1 + L)) (homogeneous_poly_eval_bound_galois_valuation_analytic_structure : Z ≤ span_2) (hH : hP ≤ hξ + C₀) (hε : 0 < ε) (hL : 1 ≤ 1 + L) :
    w_cmp ≤ ε * hξ + 1 * span_2 + (|C₁| + ε * |C₀| + |X| + |Y|) * (1 + L) := by
  have gen : ∀ x : ℝ, x ≤ |x| * (1 + L) := fun x =>
    (le_abs_self x).trans (le_mul_of_one_le_right (abs_nonneg x) hL)
  have e1 : C₁ * (1 + L) ≤ |C₁| * (1 + L) := mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)
  have e2 : ε * C₀ ≤ ε * |C₀| * (1 + L) := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (gen _) hε.le
  have eval_rename_sum_inr_eq_aeval_map := gen X
  have bounded_rational_projection_from_linear_map := gen Y
  have log_height_nonneg := mul_le_mul_of_nonneg_left hH hε.le
  rw [mul_add] at log_height_nonneg
  rw [add_mul, add_mul, add_mul]
  linarith

set_option maxHeartbeats 1000000 in
theorem main_implication_chain_2_holds_derivation_height_main : height_and_valuation_bounds := by
  intro h_le_hi k _ _ r ι ρ hρ ω K _ _ o ξ Φ B _ u i hu
  classical
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have := Fintype.ofFinite B
  obtain ⟨lam, is_homogeneous_2⟩ := exists_map_global Φ.e Φ.independent
  have h_inr_eq_one : ξ o = 1 := Φ.rename_to_expanded_vars_extension_existence_and_growth_bounds.2.1
  have h_nonvanishing_2 : ω.Λ o = ∅ := Φ.rename_to_expanded_vars_extension_existence_and_growth_bounds.1
  set P := pair_from_basis_and_derivations ξ o h_inr_eq_one Φ.adjoin Φ.D with hP
  have hPJ : ∀ y : Fin Φ.n → K, P.determinant_ratio y = jacobian_determinant_height_and_valuation_bounds Φ y := fun y =>
    wronskian_equals_det ξ o h_inr_eq_one Φ.adjoin Φ.D y
  have hu0 : ∀ β, u β ≠ 0 := fun β h => hu β (by rw [h, map_zero])
  set U : Finset K := Finset.univ.image (fun p : Fin (r + 1) × (Fin (r + 1) → Bool) × Fin (r + 1) =>
    perturbed_ratio ξ p.1 p.2.1 p.2.2) ∪ Finset.univ.image u with hU
  have h_measure_bound_4 : ∀ b β l, perturbed_ratio ξ b β l ∈ U := fun b β l => by
    rw [hU]; exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨(b, β, l), Finset.mem_univ _, rfl⟩)
  have map_cast_mul : ∀ β, u β ∈ U := fun β => by
    rw [hU]; exact Finset.mem_union_right _ (Finset.mem_image_of_mem u (Finset.mem_univ β))
  have h_tuple_in_u : ∀ b β (x : K), x ∈ U → ∀ t : Fin (r + 2), ratio_map ξ b β x t ∈ U := by
    intro b β x hx t
    refine Fin.cases ?_ (fun l => ?_) t
    · simpa [ratio_map] using hx
    · simpa [ratio_map] using h_measure_bound_4 b β l
  haveI : Fintype (pair_nonvanishing_indexed_family P U) := valuation_height_bounds_5.instFintypePair_nonvanishing_indexed_family P U
  set block_determinant_construction : pair_nonvanishing_indexed_family P U → Fin P.n → P.K := fun f m => ((f.1 m).1 : K) with huF
  have jacobian_det_ne_zero : ∀ y : Fin Φ.n → K, (∀ m, y m ∈ U) → jacobian_determinant_height_and_valuation_bounds Φ y ≠ 0 →
      ∃ f : pair_nonvanishing_indexed_family P U, ∀ m, ((f.1 m).1 : K) = y m := fun y hy left_kernel_of_one_minus_eps => by
    have hJ' : P.determinant_ratio y ≠ 0 := by rw [hPJ]; exact left_kernel_of_one_minus_eps
    exact ⟨⟨fun m => ⟨y m, hy m⟩, pair_nonzero_component P hJ', hJ'⟩, fun _ => rfl⟩
  set h_indep_pair_7 : Fin (r + 1) → (Fin (r + 1) → Bool) → K := fun b β => perturbed_ratio ξ b β o with h_is_unit_5
  set is_symm_matrix : B → Fin Φ.n → Fin (Φ.n + 1) := fun β m => if m = i β then 0 else m.succ with h_smooth_perturbation
  have is_span_omega_succ : main_identity_prop Φ lam 1 h_indep_pair_7 Fin.succ := fun b β hb hβ =>
    determinant_expansion_one hρ Φ lam is_homogeneous_2 hb β hβ (perturbed_ratio ξ b β o)
  have omega_span : ∀ β, main_identity_prop Φ lam (Φ.D (i β) (u β) / u β) (fun _ _ => u β) (is_symm_matrix β) :=
    fun β b β' hb hβ' => derivation_determinant_formula_height_and_valuation_bounds hρ Φ lam is_homogeneous_2 hb β' hβ' (u β) (i β)
  set finset_image_x : Finset K := Finset.univ.image (fun p : Fin (r + 1) × (Fin (r + 1) → Bool) × (Fin Φ.n → Fin (r + 2)) =>
      jacobian_determinant_height_and_valuation_bounds Φ fun m => ratio_map ξ p.1 p.2.1 (h_indep_pair_7 p.1 p.2.1) (p.2.2 m)) ∪
    Finset.univ.image (fun p : B × Fin (r + 1) × (Fin (r + 1) → Bool) × (Fin Φ.n → Fin (r + 2)) =>
      jacobian_determinant_height_and_valuation_bounds Φ fun m => ratio_map ξ p.2.1 p.2.2.1 (u p.1) (p.2.2.2 m)) with h_jacobian_bounds
  set G₂ : Finset K := extended_finite_set ω lam ξ ∪ U ∪ U.image (·⁻¹) ∪ finset_image_x ∪
    Finset.univ.image (fun β => Φ.D (i β) (u β) / u β) with hG₂
  obtain ⟨R, hR, h_transform_set⟩ := exists_uniform_denominator_bound (coefficient_finite_set ω lam)
  obtain ⟨G₀, C₀, hC₀⟩ := log_height_bound_by_degree_height_and_valuation_bounds ξ o h_inr_eq_one Φ.adjoin Φ.D
  set roots_of_unity_adjoin : ℝ := (((r : ℝ) + 2) * bounding_constant_embedding_height_iteration ω R) ^ Φ.n with h_roots_def
  have one_le_roots : 1 ≤ roots_of_unity_adjoin := by
    have h1 : 1 ≤ bounding_constant_embedding_height_iteration ω R := multivariate_poly_degree_bound ω R
    exact one_le_pow₀ (one_le_mul_of_one_le_of_one_le (by have := (r.cast_nonneg : (0 : ℝ) ≤ r); linarith) h1)
  refine ⟨1, fun ε hε => ?_⟩
  obtain ⟨G₁, hG₁⟩ := h_le_hi P (pair_nonvanishing_indexed_family P U) block_determinant_construction (fun f m => f.2.1 m) (fun f => f.2.2) ε hε
  refine ⟨G₁ ∪ G₀ ∪ G₂, fun d => ?_⟩
  obtain ⟨C₁, hC₁⟩ := hG₁ d trivial
  refine ⟨|C₁| + ε * |C₀ d| + |d * Real.log roots_of_unity_adjoin| + |2 * Φ.n * (d * Real.log R)|, ?_⟩
  intro F _ _ hd z witness_exists_5 null_space_span_bound_bounded_integral_element t ⟨a, b, ht⟩
  subst ht hd
  have hA₁ : ∀ g ∈ G₁, g ∈ z.A := fun g hg => witness_exists_5 g (Finset.mem_union.2 (Or.inl (Finset.mem_union.2 (Or.inl hg))))
  have hA₀ : ∀ g ∈ G₀, g ∈ z.A := fun g hg => witness_exists_5 g (Finset.mem_union.2 (Or.inl (Finset.mem_union.2 (Or.inr hg))))
  have hA₂ : ∀ g ∈ G₂, g ∈ z.A := fun g hg => witness_exists_5 g (Finset.mem_union.2 (Or.inr hg))
  have h_continuous_on_2 : ∀ g ∈ extended_finite_set ω lam ξ, g ∈ z.A := fun g hg => hA₂ g (by
    rw [hG₂]; exact Finset.mem_union.2 (Or.inl (Finset.mem_union.2 (Or.inl (Finset.mem_union.2 (Or.inl
      (Finset.mem_union.2 (Or.inl hg))))))))
  have h_val_bound_12 : ∀ x ∈ U, x ∈ z.A := fun x hx => hA₂ x (by
    rw [hG₂]; exact Finset.mem_union.2 (Or.inl (Finset.mem_union.2 (Or.inl (Finset.mem_union.2 (Or.inl
      (Finset.mem_union.2 (Or.inr hx))))))))
  have h_inverse_in_a : ∀ x ∈ U, x⁻¹ ∈ z.A := fun x hx => hA₂ _ (by
    rw [hG₂]; exact Finset.mem_union.2 (Or.inl (Finset.mem_union.2 (Or.inl (Finset.mem_union.2 (Or.inr
      (Finset.mem_image_of_mem _ hx)))))))
  have forall_fin_bool_tau : ∀ (b : Fin (r + 1)) (β : Fin (r + 1) → Bool) (τ : Fin Φ.n → Fin (r + 2)),
      jacobian_determinant_height_and_valuation_bounds Φ (fun m => ratio_map ξ b β (h_indep_pair_7 b β) (τ m)) ∈ z.A := fun b β τ => hA₂ _ (by
    rw [hG₂]; refine Finset.mem_union.2 (Or.inl (Finset.mem_union.2 (Or.inr ?_)))
    rw [h_jacobian_bounds]; exact Finset.mem_union.2 (Or.inl (Finset.mem_image_of_mem _ (Finset.mem_univ (b, β, τ)))))
  have h_universal_bound : ∀ β (b : Fin (r + 1)) (β' : Fin (r + 1) → Bool) (τ : Fin Φ.n → Fin (r + 2)),
      jacobian_determinant_height_and_valuation_bounds Φ (fun m => ratio_map ξ b β' ((fun _ _ => u β) b β') (τ m)) ∈ z.A := fun β b β' τ => hA₂ _ (by
    rw [hG₂]; refine Finset.mem_union.2 (Or.inl (Finset.mem_union.2 (Or.inr ?_)))
    rw [h_jacobian_bounds]; exact Finset.mem_union.2 (Or.inr (Finset.mem_image_of_mem _ (Finset.mem_univ (β, b, β', τ)))))
  have h_coeff_bounded : ∀ β, Φ.D (i β) (u β) / u β ∈ z.A := fun β => hA₂ _ (by
    rw [hG₂]; exact Finset.mem_union.2 (Or.inr (Finset.mem_image_of_mem _ (Finset.mem_univ β))))
  have hUne : ∀ x ∈ U, x ≠ 0 → z.val x ≠ 0 := fun x hx h0 => valuation_nonzero_on_invertible_pair z (h_val_bound_12 x hx) (h_inverse_in_a x hx) h0
  have hQ : ∀ q : ℚ, ((q : ℚ) : K) ∈ z.A := fun q => by simpa using null_space_span_bound_bounded_integral_element (q : k)
  have h_top_val_bound : ∀ c ∈ coefficient_finite_set ω lam, ∀ w : FinitePlace F, w ((R : F) * ring_hom_of_val z null_space_span_bound_bounded_integral_element c) ≤ 1 :=
    fun c hc => (h_transform_set F (ring_hom_of_val z null_space_span_bound_bounded_integral_element) c hc).1
  have coeff_bound : ∀ c ∈ coefficient_finite_set ω lam, ∀ v : InfinitePlace F, v (ring_hom_of_val z null_space_span_bound_bounded_integral_element c) ≤ R :=
    fun c hc => (h_transform_set F (ring_hom_of_val z null_space_span_bound_bounded_integral_element) c hc).2
  have h_cross_block : z.val (ξ o) = 1 := by rw [h_inr_eq_one, valuation_preserves_one_algebraic_independence_derivations_2]
  set pair_element : Option B → F := fun β => β.elim 1 fun β => z.val (Φ.D (i β) (u β) / u β) with j_eq_j_prime
  set psi_alpha : Option B → Unit → F := fun β _ => β.elim 1 fun β => z.val (u β) with h_u_le_pow13
  have nonvanishing_exists : ∀ v : InfinitePlace F, ∃ f : pair_nonvanishing_indexed_family P U,
      Real.log (v (pair_element (a v))) ≤ Real.log roots_of_unity_adjoin + Real.log (v (z.val (P.determinant_ratio (block_determinant_construction f)))) := by
    intro v
    have key : ∀ (q : K) (u₀ : Fin (r + 1) → (Fin (r + 1) → Bool) → K) (J : Fin Φ.n → Fin (Φ.n + 1)),
        main_identity_prop Φ lam q u₀ J → q ∈ z.A → (∀ b β, u₀ b β ∈ U) →
        (∀ (b : Fin (r + 1)) (β : Fin (r + 1) → Bool) (τ : Fin Φ.n → Fin (r + 2)),
          jacobian_determinant_height_and_valuation_bounds Φ (fun m => ratio_map ξ b β (u₀ b β) (τ m)) ∈ z.A) →
        z.val q ≠ 0 → ∃ f : pair_nonvanishing_indexed_family P U, v (z.val q) ≤ roots_of_unity_adjoin * v (z.val (P.determinant_ratio (block_determinant_construction f))) := by
      intro q u₀ J hq h_bound_44 h_u0_le_u comap_eq_p zero_character_bounded_denominator
      obtain ⟨b', β', τ, hle⟩ := infinite_place_height_bound_place_height_bound hρ Φ lam z null_space_span_bound_bounded_integral_element h_continuous_on_2 R coeff_bound q u₀ J hq h_bound_44 comap_eq_p v
      have left_kernel_of_one_minus_eps : jacobian_determinant_height_and_valuation_bounds Φ (fun m => ratio_map ξ b' β' (u₀ b' β') (τ m)) ≠ 0 := by
        intro h
        rw [h, valuation_zero_maps_zero, map_zero, mul_zero] at hle
        exact (not_le.2 (InfinitePlace.pos_iff.2 zero_character_bounded_denominator)) hle
      obtain ⟨f, hf⟩ := jacobian_det_ne_zero _ (fun m => h_tuple_in_u b' β' _ (h_u0_le_u b' β') (τ m)) left_kernel_of_one_minus_eps
      refine ⟨f, ?_⟩
      have hfe : block_determinant_construction f = fun m => ratio_map ξ b' β' (u₀ b' β') (τ m) := funext hf
      rw [hfe, hPJ]
      exact hle
    have log_k_nonneg : ∀ x y : ℝ, 0 < x → 0 ≤ y → x ≤ roots_of_unity_adjoin * y → Real.log x ≤ Real.log roots_of_unity_adjoin + Real.log y := by
      intro x y hx hy h
      have hy' : 0 < y := by
        rcases hy.lt_or_eq with hy' | hy'
        · exact hy'
        · rw [← hy', mul_zero] at h; linarith
      rw [← Real.log_mul (by linarith) hy'.ne']
      exact Real.log_le_log hx h
    by_cases hc : ∃ β, a v = some β ∧ z.val (Φ.D (i β) (u β) / u β) ≠ 0
    · obtain ⟨β, hβ, kernel_nonzero⟩ := hc
      obtain ⟨f, hf⟩ := key _ _ _ (omega_span β) (h_coeff_bounded β) (fun _ _ => map_cast_mul β) (h_universal_bound β) kernel_nonzero
      refine ⟨f, ?_⟩
      rw [j_eq_j_prime, hβ]
      exact log_k_nonneg _ _ (InfinitePlace.pos_iff.2 kernel_nonzero) (apply_nonneg v _) hf
    · have h_log_nonneg_16 : Real.log (v (pair_element (a v))) = 0 := by
        rcases hav : a v with _ | β
        · simp [j_eq_j_prime]
        · have h0 : z.val (Φ.D (i β) (u β) / u β) = 0 := by
            by_contra h
            exact hc ⟨β, hav, h⟩
          simp [j_eq_j_prime, h0]
      obtain ⟨f, hf⟩ := key 1 h_indep_pair_7 Fin.succ is_span_omega_succ (one_mem _) (fun b β => h_measure_bound_4 b β o) forall_fin_bool_tau
        (by rw [valuation_preserves_one_algebraic_independence_derivations_2]; exact one_ne_zero)
      refine ⟨f, ?_⟩
      rw [h_log_nonneg_16]
      rw [valuation_preserves_one_algebraic_independence_derivations_2, map_one] at hf
      have := log_k_nonneg 1 _ one_pos (apply_nonneg v _) hf
      rwa [Real.log_one] at this
  have valuation_bound_submodule_2 : ∀ w : FinitePlace F, 0 ≤ Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) := fun w =>
    Real.log_nonneg (by exact_mod_cast (HeightOneSpectrum.one_lt_absNorm w.maximalIdeal).le)
  have h_place_forall : ∀ (w : FinitePlace F) (p p' q' : Prop) [Decidable p] [Decidable p'] [Decidable q'],
      (p → p' ∨ q') → (if p then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) ≤
        (if p' then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) +
          (if q' then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) := by
    intro w p p' q' _ _ _ h
    have := valuation_bound_submodule_2 w
    by_cases hp : p
    · rw [if_pos hp]
      rcases h hp with h' | h'
      · rw [if_pos h']; split_ifs <;> linarith
      · rw [if_pos h' (c := q')]; split_ifs <;> linarith
    · rw [if_neg hp]; split_ifs <;> linarith
  have h_partial_choice : ∀ w : FinitePlace F, 0 < w (R : F) := fun w => FinitePlace.pos_iff.2 (Nat.cast_ne_zero.2 hR.ne')
  have h_log_inverse_eq : ∀ (w : FinitePlace F) (x y : F), x ≠ 0 → w ((R : F) ^ (2 * Φ.n) * x) ≤ w y →
      Real.log (w x) ≤ 2 * Φ.n * Real.log (w (R : F))⁻¹ + Real.log (w y) := by
    intro w x y hx h
    have hx' : 0 < w x := FinitePlace.pos_iff.2 hx
    have hpos : 0 < w ((R : F) ^ (2 * Φ.n) * x) := by
      rw [map_mul, map_pow]; exact mul_pos (pow_pos (h_partial_choice w) _) hx'
    have h2 := Real.log_le_log hpos h
    rw [map_mul, map_pow, Real.log_mul (pow_ne_zero _ (h_partial_choice w).ne') hx'.ne', Real.log_pow] at h2
    rw [Real.log_inv]
    push_cast at h2 ⊢
    linarith
  set polynomial_growth_closure : FinitePlace F → Prop := fun w => ∀ o', ω.Λ o' = ∅ → ∃ j, w (z.val (ξ o')) < w (z.val (ξ j)) with hPb
  have h_nonzero_finite : ∀ w : FinitePlace F, ∃ f : pair_nonvanishing_indexed_family P U,
      Real.log (w (pair_element (b w))) -
          (if ∃ t, w (psi_alpha (b w) t) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) ≤
        2 * Φ.n * Real.log (w (R : F))⁻¹ + (Real.log (w (z.val (P.determinant_ratio (block_determinant_construction f)))) -
          (if ∃ t, w (z.val (block_determinant_construction f t)) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0)) +
          (if polynomial_growth_closure w then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) := by
    intro w
    have key : ∀ (q : K) (u₀ : Fin (r + 1) → (Fin (r + 1) → Bool) → K) (J : Fin Φ.n → Fin (Φ.n + 1)),
        main_identity_prop Φ lam q u₀ J → q ∈ z.A → (∀ b β, u₀ b β ∈ U) →
        (∀ (b : Fin (r + 1)) (β : Fin (r + 1) → Bool) (τ : Fin Φ.n → Fin (r + 2)),
          jacobian_determinant_height_and_valuation_bounds Φ (fun m => ratio_map ξ b β (u₀ b β) (τ m)) ∈ z.A) →
        z.val q ≠ 0 → ∃ (f : pair_nonvanishing_indexed_family P U) (b' : Fin (r + 1)) (β' : Fin (r + 1) → Bool),
          (∀ m, w (z.val (block_determinant_construction f m)) ≠ 1 → w (z.val (u₀ b' β')) ≠ 1 ∨ polynomial_growth_closure w) ∧
          (∀ l, w (z.val (perturbed_ratio ξ b' β' l)) ≠ 1 → polynomial_growth_closure w) ∧
          Real.log (w (z.val q)) ≤ 2 * Φ.n * Real.log (w (R : F))⁻¹ +
            Real.log (w (z.val (P.determinant_ratio (block_determinant_construction f)))) := by
      intro q u₀ J hq h_bound_44 h_u0_le_u comap_eq_p zero_character_bounded_denominator
      obtain ⟨b', β', τ, hle, hunit⟩ := finite_place_height_bound_place_height_bound hρ Φ lam z null_space_span_bound_bounded_integral_element h_continuous_on_2 R h_top_val_bound q u₀ J hq h_bound_44 comap_eq_p w
      have left_kernel_of_one_minus_eps : jacobian_determinant_height_and_valuation_bounds Φ (fun m => ratio_map ξ b' β' (u₀ b' β') (τ m)) ≠ 0 := by
        intro h
        rw [h, valuation_zero_maps_zero, map_zero] at hle
        have hpos : 0 < w ((R : F) ^ (2 * Φ.n) * z.val q) :=
          FinitePlace.pos_iff.2 (mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 hR.ne')) zero_character_bounded_denominator)
        linarith
      obtain ⟨f, hf⟩ := jacobian_det_ne_zero _ (fun m => h_tuple_in_u b' β' _ (h_u0_le_u b' β') (τ m)) left_kernel_of_one_minus_eps
      have hfe : block_determinant_construction f = fun m => ratio_map ξ b' β' (u₀ b' β') (τ m) := funext hf
      refine ⟨f, b', β', fun m hm => ?_, hunit, ?_⟩
      · rw [hfe] at hm
        beta_reduce at hm
        rcases Fin.eq_zero_or_eq_succ (τ m) with h | ⟨l, h⟩
        · rw [h] at hm
          exact Or.inl (by simpa [ratio_map] using hm)
        · rw [h] at hm
          exact Or.inr (hunit l (by simpa [ratio_map] using hm))
      · rw [hfe, hPJ]
        exact h_log_inverse_eq w _ _ zero_character_bounded_denominator hle
    by_cases hc : ∃ β, b w = some β ∧ z.val (Φ.D (i β) (u β) / u β) ≠ 0
    · obtain ⟨β, hβ, kernel_nonzero⟩ := hc
      obtain ⟨f, b', β', no_w_ne_one, -, nonvanishing_log_representation⟩ := key _ _ _ (omega_span β) (h_coeff_bounded β) (fun _ _ => map_cast_mul β) (h_universal_bound β) kernel_nonzero
      refine ⟨f, ?_⟩
      have hp := h_place_forall w (∃ t, w (z.val (block_determinant_construction f t)) ≠ 1) (∃ t : Unit, w (z.val (u β)) ≠ 1) (polynomial_growth_closure w)
        (fun ⟨m, hm⟩ => (no_w_ne_one m hm).imp (fun h => ⟨(), h⟩) id)
      have hj : pair_element (b w) = z.val (Φ.D (i β) (u β) / u β) := by simp only [j_eq_j_prime, hβ, Option.elim]
      have hpo : (if ∃ t, w (psi_alpha (b w) t) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) =
          (if ∃ t : Unit, w (z.val (u β)) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) := by
        simp only [h_u_le_pow13, hβ, Option.elim]
      rw [hj, hpo]
      linarith
    · have h_log_nonneg_16 : Real.log (w (pair_element (b w))) = 0 := by
        rcases hbw : b w with _ | β
        · simp [j_eq_j_prime]
        · have h0 : z.val (Φ.D (i β) (u β) / u β) = 0 := by
            by_contra h
            exact hc ⟨β, hbw, h⟩
          simp [j_eq_j_prime, h0]
      obtain ⟨f, b', β', no_w_ne_one, h_bound_55, nonvanishing_log_representation⟩ := key 1 h_indep_pair_7 Fin.succ is_span_omega_succ (one_mem _) (fun b β => h_measure_bound_4 b β o) forall_fin_bool_tau
        (by rw [valuation_preserves_one_algebraic_independence_derivations_2]; exact one_ne_zero)
      refine ⟨f, ?_⟩
      rw [valuation_preserves_one_algebraic_independence_derivations_2, map_one, Real.log_one] at nonvanishing_log_representation
      have hp := h_place_forall w (∃ t, w (z.val (block_determinant_construction f t)) ≠ 1) False (polynomial_growth_closure w) (fun ⟨m, hm⟩ => by
        rcases no_w_ne_one m hm with h | h
        · exact Or.inr (h_bound_55 o h)
        · exact Or.inr h)
      have hours : 0 ≤ (if ∃ t, w (psi_alpha (b w) t) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) := by
        split_ifs
        · exact valuation_bound_submodule_2 w
        · exact le_rfl
      rw [if_neg not_false] at hp
      rw [h_log_nonneg_16]
      linarith
  choose a' ha' using nonvanishing_exists
  choose b' hb' using h_nonzero_finite
  have h_nonzero_8 : ∀ (β : Option B) (t : Unit), psi_alpha β t ≠ 0 := by
    rintro (_ | β) t
    · simp [h_u_le_pow13]
    · simpa [h_u_le_pow13] using hUne (u β) (map_cast_mul β) (hu0 β)
  have h_block_det_nonzero : ∀ (f : pair_nonvanishing_indexed_family P U) m, z.val (block_determinant_construction f m) ≠ 0 := fun f m =>
    hUne _ (f.1 m).2 (f.2.1 m)
  have hsupp : (Function.support fun w : FinitePlace F => Real.log (w (R : F))⁻¹).Finite :=
    (FinitePlace.hasFiniteMulSupport (Nat.cast_ne_zero.2 hR.ne')).subset fun w hw h1 => hw (by
      simp only [Function.mem_mulSupport, not_not] at h1
      simp [h1])
  have h_mul_support : (Function.support fun w : FinitePlace F => 2 * (Φ.n : ℝ) * Real.log (w (R : F))⁻¹).Finite :=
    hsupp.subset fun w hw h1 => hw (by simp [h1])
  have rho_set_finite : {w | polynomial_growth_closure w}.Finite := by
    have hfin : (⋃ l, {w : FinitePlace F | 1 < w (z.val (ξ l))}).Finite := by
      refine Set.finite_iUnion fun l => ?_
      by_cases hl : z.val (ξ l) = 0
      · refine Set.finite_empty.subset fun w hw => ?_
        have hlt : (1 : ℝ) < w (z.val (ξ l)) := hw
        rw [hl, map_zero] at hlt
        exact absurd hlt (by norm_num)
      · exact (FinitePlace.hasFiniteMulSupport hl).subset fun w hw => ne_of_gt hw
    refine hfin.subset fun w hw => ?_
    obtain ⟨l, hl⟩ := hw o h_nonvanishing_2
    rw [h_cross_block, map_one] at hl
    exact Set.mem_iUnion.2 ⟨l, hl⟩
  have hcmp := height_comparison_inequality_height_and_valuation_bounds pair_element psi_alpha a b (fun f => z.val (P.determinant_ratio (block_determinant_construction f)))
    (fun f m => z.val (block_determinant_construction f m)) a' b' h_nonzero_8 h_block_det_nonzero (fun _ => Real.log roots_of_unity_adjoin)
    (fun w => 2 * (Φ.n : ℝ) * Real.log (w (R : F))⁻¹) h_mul_support polynomial_growth_closure rho_set_finite ha' (fun w => by convert hb' w)
  have h_height_bound_23 := hC₁ F rfl z hA₁ hQ a' b'
  have hH := hC₀ F z hA₀ null_space_span_bound_bounded_integral_element
  try rw [← hP] at hH
  have homogeneous_poly_eval_bound_galois_valuation_analytic_structure := schmidt_bunnell_jacobian.restricted_sum_le_omega ω (fun l => z.val (ξ l)) o h_cross_block h_nonvanishing_2 polynomial_growth_closure fun w h => h
  rw [sum_mult_equals_degree] at hcmp
  rw [← mul_finsum (fun w : FinitePlace F => Real.log (w (R : F))⁻¹) (2 * (Φ.n : ℝ))] at hcmp
  rw [sum_log_finite_place_val hR] at hcmp
  exact cauchy_schwarz_weighted_bound hcmp h_height_bound_23 homogeneous_poly_eval_bound_galois_valuation_analytic_structure hH hε (log_discriminant_bound_good_points_derivations F)

end valuation_height_bounds_4.derivation_height_main
