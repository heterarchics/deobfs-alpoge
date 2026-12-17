import Proofs.irreducibility_framework
import Proofs.integral_valuation_bounds_2
import Proofs.gram_matrix_determinant

set_option autoImplicit false
open MvPolynomial derivation_frame_existence
namespace ideal_saturation_main_theorems

theorem scale_step.loc_scale {σ : monomial_kind} {k A J' : Type} [Field k] [Algebra k ℂ] [CommRing A] [Algebra k A] {p j : ℕ} (ϑ : multilinear_map_type σ J')
    (δ : Fin p → Derivation k A A) (G' : J' → exponential_map_posdef σ.N' A) (P : algebraic_patch_data σ A) (φ : A →ₐ[k] ℂ) (v : Fin j → Fin p → ℂ) (c : ℂ) :
    ‖iterate_bounded_function_transfer ϑ δ G' P φ fun i => c • v i‖ = ‖c‖ ^ j * ‖iterate_bounded_function_transfer ϑ δ G' P φ v‖ := by
  have e : ∀ w, one_point_from_gamma δ G' φ (c • w) = c • one_point_from_gamma δ G' φ w := fun w => by
    simp only [one_point_from_gamma, Finset.smul_sum, Pi.smul_apply, smul_assoc]
  simp only [iterate_bounded_function_transfer, e]
  rw [MultilinearMap.map_smul_univ _ fun _ => c, Finset.prod_const, Finset.card_fin, norm_smul, norm_pow]

theorem opaque_five_prop_implication_chain : auxiliary_data_spectral_sl2_analytic → field_generation_and_discriminant_condition → derivation_extension_property_ideal_saturation_main_theorems → triviality_implies_triviality → inductive_norm_estimate := by
  intro o pointwise_eq_of_set_family sl co s N n d u u' e
  obtain ⟨B₂, e₂, index_three, ha⟩ := e.arch
  obtain ⟨ε, -, hε⟩ := (o.logHeight_sum_bound s N d).1
  refine ⟨u + e₂ * u', ?_⟩
  intro k E _ _ _ _ p m A τ δ₀ δ y hb hr hδ N' d' r q e' l S J' _ θ ϑ ν F G' P g st mu fg_implies_finite_span
  obtain ⟨B₁, hl⟩ := st.iter.link
  obtain ⟨B₀, c₀, symmetry_condition, hs⟩ := pointwise_eq_of_set_family k E p m A τ δ₀ δ y hb hr hδ
  refine ⟨B₁ * B₂ ^ u', fun φ t j v R ρ good_pair_condition_algebraic_independence_heights_3 product_triple_homomorphism hc => ?_⟩
  have cross_ratio_field : 1 ≤ 1 + ∑ i, ‖φ (y i)‖ := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  obtain ⟨Φ, sh, e0, -⟩ := hs φ _ cross_ratio_field fun i => (Finset.single_le_sum (f := fun i => ‖φ (y i)‖) (fun _ _ => norm_nonneg _)
    (Finset.mem_univ i)).trans (le_add_of_nonneg_left zero_le_one)
  have mem : (fun i => φ (τ i)) ∈ Metric.ball (fun i => φ (τ i)) (B₀ * (1 + ∑ i, ‖φ (y i)‖) ^ c₀)⁻¹ :=
    Metric.mem_ball_self (by positivity)
  generalize Metric.ball (fun i => φ (τ i)) (B₀ * (1 + ∑ i, ‖φ (y i)‖) ^ c₀)⁻¹ = U at sh mem
  clear cross_ratio_field
  generalize (fun i => φ (τ i)) = w at e0 mem
  subst e0
  have shift_deriv := (sl k E p m A τ δ₀ δ y hb hr hδ U Φ sh).1 w mem
  obtain ⟨c1, c2⟩ := co p k A (index_data_structure s N d) J' U Φ sh.1 sh.2.1
  obtain ⟨-, f1, f2⟩ := c1 N n d 0 0 _ fg_implies_finite_span
  have pair_three_eq_not := ((co p k A J' J' U Φ sh.1 sh.2.1).1 N' (r * n) d' 0 0 G' st.top).2.2
  have block_index_injection : ∀ (j : ℕ) (v : Fin j → Fin p → ℂ), iterate_system ϑ (fun w => span_2 (Φ w : A →+* ℂ) G') (fun w => P.span_2 (Φ w : A →+* ℂ)) w v =
      iterate_bounded_function_transfer ϑ δ G' P (Φ w) v := fun j v => congrArg _ (_root_.funext fun i => pair_three_eq_not p δ (v i) w (v i) fun x => shift_deriv x _)
  have mu' := ((o.matrix_substitution_polynomial s N A F).2.2.2.1 d mu).1 g.val
  have cn := fun y => gram_matrix_determinant.count_ones (Φ y : A →+* ℂ) g (((o.logHeight_sum_bound s N d).2 A F mu).2.1 g)
  generalize matrix_substitution_polynomial g.val F = F' at *
  have galois_analytic_div := (o.matrix_substitution_polynomial s N A F').2.2.2.2.2.1 ℂ (Φ w : A →+* ℂ)
  have eg : span_2 (Φ w : A →+* ℂ) (logHeight_sum_bound d F') = logHeight_sum_bound d (map (Φ w : A →+* ℂ) F') :=
    _root_.funext fun j => MvPolynomial.ext _ _ fun α => by simp [span_2, coeff_map, hε]
  have cf : ∀ (v : Fin p → ℂ) j α, (one_point_from_gamma δ (logHeight_sum_bound d F') (Φ w) v j).coeff α = ∑ i, v i * Φ w (δ i (F'.coeff (ε j α))) :=
    fun v j α => by simp [one_point_from_gamma, span_2, coeff_sum, coeff_map, hε, fun i G => ((o.subst N A G).2.2.2.2.2.2.2.2.2 k (δ i)).1]
  have p0 : 0 < B₂ * R ^ e₂ := by positivity
  have h_norm_inv : ‖((ρ⁻¹ : ℝ) : ℂ)‖ = ρ⁻¹ := Complex.norm_of_nonneg (inv_pos.2 product_triple_homomorphism).le
  have h := hl p U _ _ _ (c2 _ _ G' P st.base st.top st.patch) _ (fun y => g.val.map (Φ y : A →+* ℂ)) f1
    (fun i j => sh.2.1 (g.val i j)) (fun y _ => ⟨gram_matrix_determinant.pullback_section _ g, cn y⟩) w mem j (fun i => ((ρ⁻¹ : ℝ) : ℂ) • v i) R
    (‖Φ w (coefficient_extraction_ring_hom F' (e.φ t))‖ / (B₂ * R ^ e₂)) good_pair_condition_algebraic_independence_heights_3 (by positivity) (fun b α => ⟨by
      rw [span_2, coeff_map, hε]
      exact (hc _).1, fun i => by
      refine (congrArg (fun G : index_data_structure s N d → hermitian_complex_structure N => ‖(G b).coeff α‖) (f2 p δ _ w _ fun x => shift_deriv x _)).trans_le ?_
      simp only [cf, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, norm_mul, h_norm_inv]
      exact (inv_mul_le_one₀ product_triple_homomorphism).2 ((hc _).2 i)⟩) fun x hx x1 => by
      simp only [eg] at hx ⊢
      obtain ⟨ι, κ, h⟩ := ha t _ R (galois_analytic_div.2.2.2.2 d mu') good_pair_condition_algebraic_independence_heights_3 (fun α => by rw [coeff_map]; exact (hc α).1) x hx x1
      rw [galois_analytic_div.2.2.2.1] at h
      exact ⟨ι, κ, (div_le_iff₀' p0).2 h⟩
  rw [block_index_injection, block_index_injection, scale_step.loc_scale, h_norm_inv] at h
  refine (integral_valuation_bounds.growth_estimate p0 product_triple_homomorphism h).trans (le_of_eq ?_)
  congr 2
  ring

end ideal_saturation_main_theorems
