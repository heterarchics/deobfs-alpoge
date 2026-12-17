import Proofs.algebraic_independence_height
import Proofs.derivation_transcendence_4
import Proofs.finite_place_height_bounds_2
import Proofs.algebraic_dependence

noncomputable section

open MvPolynomial bounded_height_framework.V bounded_height_framework.V.extended_scheme_height_properties NumberField Module Height

namespace bounded_height_framework.schneider_transcendence_height.finite_place_height_valuation

open valuation_height_transcendence

theorem val_preserves_finite_product {K F : Type} [Field K] [Field F] (z : pointed_stalk_hom K F) {ι : Type} (s : Finset ι)
    (x : ι → K) (hx : ∀ i, x i ∈ z.A) :
    (∏ i ∈ s, x i) ∈ z.A ∧ z.val (∏ i ∈ s, x i) = ∏ i ∈ s, z.val (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨by simp [z.A.one_mem], by simp [ring_hom_preserves_one_discriminant_height_main z]⟩
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact ⟨z.A.mul_mem (hx i) ih.1, by rw [valuation_val_mul z (hx i) ih.1, ih.2]⟩

theorem aeval_fin_bot_in_adjoin {k K ι : Type} [Field k] [Field K] [Algebra k K] (E : IntermediateField k K)
    (g : ι → K) (hg : ∀ i, g i ∈ E) (h : MvPolynomial ι ℤ) : aeval g h ∈ E := by
  induction h using MvPolynomial.induction_on with
  | C a => rw [aeval_C, eq_intCast]; exact E.intCast_mem a
  | add p q hp hq => rw [map_add]; exact E.add_mem hp hq
  | mul_X p i hp => rw [map_mul, aeval_X]; exact E.mul_mem hp (hg i)

theorem bound_x_minus_y {H FS h_fourteen_bound X Sc linear_combination_map_modular_lift_approximations theta_shifted_by_characteristic L ε m M₁ tau_to_symplectic C₁ C₂ cs s p d : ℝ} (hH : 0 ≤ H) (hSc : 0 ≤ Sc)
    (h_tendsto_2 : 0 ≤ linear_combination_map_modular_lift_approximations) (h_continuous_4 : 0 ≤ theta_shifted_by_characteristic) (hL : 0 ≤ L) (hε : 0 ≤ ε) (hm : 0 ≤ m) (hM : 0 ≤ M₁)
    (hcx : 0 ≤ tau_to_symplectic) (hcs : 0 ≤ cs) (hs : 0 ≤ s) (hd : 0 ≤ d)
    (h1 : H ≤ m * FS + C₁ * (d + Sc + theta_shifted_by_characteristic)) (h2 : FS ≤ h_fourteen_bound + 2 * linear_combination_map_modular_lift_approximations)
    (h3 : h_fourteen_bound ≤ ε * X + C₂ * (1 + L)) (h4 : X ≤ M₁ * tau_to_symplectic * (d + p * H + linear_combination_map_modular_lift_approximations))
    (h5 : Sc ≤ s * cs * (d + linear_combination_map_modular_lift_approximations)) (hκ : m * ε * M₁ * tau_to_symplectic * p ≤ 1 / 2) :
    H ≤ 2 * (m * ε * M₁ * tau_to_symplectic * (d + 1) + m * |C₂| + 2 * m + |C₁| * (d + s * cs * (d + 1) + 1)) *
      (1 + L + linear_combination_map_modular_lift_approximations + theta_shifted_by_characteristic) := by
  have e1 : C₁ * (d + Sc + theta_shifted_by_characteristic) ≤ |C₁| * (d + Sc + theta_shifted_by_characteristic) :=
    mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)
  have e2 : C₂ * (1 + L) ≤ |C₂| * (1 + L) :=
    mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)
  have eval_one_neg_three_sum_twelve : ε * X ≤ ε * (M₁ * tau_to_symplectic * (d + p * H + linear_combination_map_modular_lift_approximations)) := mul_le_mul_of_nonneg_left h4 hε
  have eval_one_plus_three_sum_twelve : m * FS ≤ m * (ε * (M₁ * tau_to_symplectic * (d + p * H + linear_combination_map_modular_lift_approximations)) + |C₂| * (1 + L) + 2 * linear_combination_map_modular_lift_approximations) :=
    mul_le_mul_of_nonneg_left (by linarith) hm
  have eval_zero_neg_poly_eq_t_minus_three_sq : |C₁| * Sc ≤ |C₁| * (s * cs * (d + linear_combination_map_modular_lift_approximations)) := mul_le_mul_of_nonneg_left h5 (abs_nonneg _)
  have eval_zero_neg_poly_eq_three_t_minus_one_sq : m * ε * M₁ * tau_to_symplectic * p * H ≤ 1 / 2 * H := mul_le_mul_of_nonneg_right hκ hH
  have h_weight_4 : H ≤ 2 * (m * ε * M₁ * tau_to_symplectic * (d + linear_combination_map_modular_lift_approximations) + m * |C₂| * (1 + L) + 2 * m * linear_combination_map_modular_lift_approximations +
      |C₁| * (d + s * cs * (d + linear_combination_map_modular_lift_approximations) + theta_shifted_by_characteristic)) := by linarith
  have hQ : 1 ≤ 1 + L + linear_combination_map_modular_lift_approximations + theta_shifted_by_characteristic := by linarith
  have q_bracket_bound : d ≤ d * (1 + L + linear_combination_map_modular_lift_approximations + theta_shifted_by_characteristic) := le_mul_of_one_le_right hd hQ
  have pm_identity : d + linear_combination_map_modular_lift_approximations ≤ (d + 1) * (1 + L + linear_combination_map_modular_lift_approximations + theta_shifted_by_characteristic) := by linarith
  have f1 : m * ε * M₁ * tau_to_symplectic * (d + linear_combination_map_modular_lift_approximations) ≤ m * ε * M₁ * tau_to_symplectic * ((d + 1) * (1 + L + linear_combination_map_modular_lift_approximations + theta_shifted_by_characteristic)) :=
    mul_le_mul_of_nonneg_left pm_identity (by positivity)
  have f2 : m * |C₂| * (1 + L) ≤ m * |C₂| * (1 + L + linear_combination_map_modular_lift_approximations + theta_shifted_by_characteristic) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have parametric_hypotheses_imply_cardinality_bound : 2 * m * linear_combination_map_modular_lift_approximations ≤ 2 * m * (1 + L + linear_combination_map_modular_lift_approximations + theta_shifted_by_characteristic) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have pair_four_eq_and : s * cs * (d + linear_combination_map_modular_lift_approximations) ≤ s * cs * ((d + 1) * (1 + L + linear_combination_map_modular_lift_approximations + theta_shifted_by_characteristic)) :=
    mul_le_mul_of_nonneg_left pm_identity (by positivity)
  have pair_five_eq_ex : |C₁| * (d + s * cs * (d + linear_combination_map_modular_lift_approximations) + theta_shifted_by_characteristic) ≤
      |C₁| * ((d + s * cs * (d + 1) + 1) * (1 + L + linear_combination_map_modular_lift_approximations + theta_shifted_by_characteristic)) :=
    mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
  linarith

theorem exp_sum_inequality {h H Y linear_combination_map_modular_lift_approximations theta_shifted_by_characteristic L A C₃ p d : ℝ} (hY : Y ≤ p * H + linear_combination_map_modular_lift_approximations)
    (hH : H ≤ 2 * A * (1 + L + linear_combination_map_modular_lift_approximations + theta_shifted_by_characteristic)) (hh : h ≤ C₃ * (d + Y)) (log_height_nonneg_4 : 0 ≤ Y) (hp : 0 ≤ p)
    (hd : 0 ≤ d) (h_tendsto_2 : 0 ≤ linear_combination_map_modular_lift_approximations) (h_continuous_4 : 0 ≤ theta_shifted_by_characteristic) (hL : 0 ≤ L) :
    h ≤ |C₃| * (d + 2 * p * A + 1) * (1 + L + linear_combination_map_modular_lift_approximations + theta_shifted_by_characteristic) := by
  have hQ : 1 ≤ 1 + L + linear_combination_map_modular_lift_approximations + theta_shifted_by_characteristic := by linarith
  have e1 : C₃ * (d + Y) ≤ |C₃| * (d + Y) :=
    mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)
  have e2 : p * H ≤ p * (2 * A * (1 + L + linear_combination_map_modular_lift_approximations + theta_shifted_by_characteristic)) := mul_le_mul_of_nonneg_left hH hp
  have eval_one_neg_three_sum_twelve : d ≤ d * (1 + L + linear_combination_map_modular_lift_approximations + theta_shifted_by_characteristic) := le_mul_of_one_le_right hd hQ
  have eval_one_plus_three_sum_twelve : d + Y ≤ (d + 2 * p * A + 1) * (1 + L + linear_combination_map_modular_lift_approximations + theta_shifted_by_characteristic) := by linarith
  have eval_zero_neg_poly_eq_t_minus_three_sq : |C₃| * (d + Y) ≤ |C₃| * ((d + 2 * p * A + 1) * (1 + L + linear_combination_map_modular_lift_approximations + theta_shifted_by_characteristic)) :=
    mul_le_mul_of_nonneg_left eval_one_plus_three_sum_twelve (abs_nonneg _)
  linarith

end bounded_height_framework.schneider_transcendence_height.finite_place_height_valuation

namespace bounded_height_framework.schneider_transcendence_height

open finite_place_height_valuation valuation_height_transcendence

theorem implication_chain_3_instance : derivation_interpolation_setup := by
  classical
  intro frames upper_bound_expression h_upper_bound_3 algebraic_height_simple k K _ _ _ _ Y Δ p m r τ f t hk ht hΔ
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  obtain ⟨rational_in_zmultiples_implies_zero, hg⟩ := delta_implies_algebraic_independence Δ hΔ
  obtain ⟨hτ, bilinear_form_add_left_pointwise_product_bilinear_shift, -⟩ := upper_bound_expression k K Y Δ p m τ f hΔ
  obtain ⟨D, r', u, G₁, h_decomposition_6, S, C₁, hD, hu, term_tothxk, h_intro_121⟩ := h_upper_bound_3 k K Y Δ p m τ f hΔ
  set E := IntermediateField.adjoin k (Set.range τ ∪ Set.range f)
  set gamma_def : Fin r → K := fun l => algebraMap k K (t l) with weighted_sum_bound_sieve_approximation_implications
  set gt : Fin p ⊕ Fin r → K :=
    Sum.elim (fun l : Fin p => f l.succ / f 0) fun l : Fin r => algebraMap k K (t l)
  have hfE : ∀ i, f i ∈ E := fun i => IntermediateField.subset_adjoin k _ (Or.inr ⟨i, rfl⟩)
  have h_k_le_card : ∀ a : k, algebraMap k K a ∈ E := fun a => E.algebraMap_mem a
  have height_of_finite_family_nonneg : ∀ l, gamma_def l ≠ 0 := fun l => (map_ne_zero _).mpr (ht.1.ne_zero l)
  have hfne : ∀ i, f i ≠ 0 := by
    intro i
    refine Fin.cases rational_in_zmultiples_implies_zero (fun l hl => ?_) i
    exact hg.ne_zero l (by simp [hl])
  obtain ⟨P, ι, t₀, ext, h_geodesic_bound_2, h_geodesic_bound, ht₀, group_morphism_eq_of_hom_eq⟩ := geodesic_point_bound hk t ht τ f hτ bilinear_form_add_left_pointwise_product_bilinear_shift hfne D hD
  have hu0 : ∀ β i, u β i ≠ 0 := fun β i h0 => (hu β).1 (by
    unfold wit_jacobian_determinant
    exact Matrix.det_eq_zero_of_column_eq_zero i fun a => by simp [h0])
  have hmem : ∀ β i, ∃ y, ι y = u β i :=
    fun β i => RingHom.mem_range.mp (h_geodesic_bound_2 _ (term_tothxk _ ((hu β).2 i)))
  choose sub_zero_one u_exists_x using hmem
  have left_kernel_of_one_minus_eps : ∀ β, ι (P.determinant_ratio (ext (sub_zero_one β))) * ∏ l, gamma_def l = wit_jacobian_determinant D (u β) := fun β => by
    have e : (fun i => ι (sub_zero_one β i)) = u β := funext (u_exists_x β)
    have := (group_morphism_eq_of_hom_eq (sub_zero_one β)).2.2
    rwa [e] at this
  have h_ext_nonzero : ∀ β j, ext (sub_zero_one β) j ≠ 0 := by
    intro β j h
    rcases (group_morphism_eq_of_hom_eq (sub_zero_one β)).2.1 j with ⟨i, hi⟩ | ⟨l, hl⟩
    · exact hu0 β i (by rw [← u_exists_x, hi, h, map_zero])
    · exact height_of_finite_family_nonneg l (by rw [weighted_sum_bound_sieve_approximation_implications]; dsimp only; rw [← ht₀, hl, h, map_zero])
  have length_le_diam : ∀ β, P.determinant_ratio (ext (sub_zero_one β)) ≠ 0 :=
    fun β h => (hu β).1 (by rw [← left_kernel_of_one_minus_eps β, h, map_zero, zero_mul])
  obtain ⟨h₁, log_sum_cauchy_schwarz_bound_rational_projection_lattice_bounds, -, hS⟩ := algebraic_height_simple K (Fin r) gamma_def (S.image (algebraMap k K)) (by
    intro a ha
    obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp ha
    exact transcendence_basis_algebraic_image t ht c)
  have halg : ∀ y ∈ E, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range gt)) y :=
    fun y hy => algebraic_element_preserved_by_adjoin t ht τ f hτ bilinear_form_add_left_pointwise_product_bilinear_shift hg hy
  obtain ⟨h₂, lie_bound_for_torus, -, hX⟩ :=
    algebraic_height_simple K (Fin p ⊕ Fin r) gt (Finset.univ.image fun i => ι (P.x i)) (by
      intro a ha
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp ha
      exact halg _ (h_geodesic_bound _))
  set ε : ℝ := 1 / (2 * (m * (P.M + 1) * |lie_bound_for_torus| * p + 1)) with set_eps
  have hε : 0 < ε := by positivity
  have hκ : m * ε * (P.M + 1) * |lie_bound_for_torus| * p ≤ 1 / 2 := by
    have e : m * ε * (P.M + 1) * |lie_bound_for_torus| * p =
        (m * (P.M + 1) * |lie_bound_for_torus| * p) / (2 * (m * (P.M + 1) * |lie_bound_for_torus| * p + 1)) := by
      rw [set_eps]
      ring
    rw [e, div_le_iff₀ (by positivity)]
    linarith
  obtain ⟨G₂, hG₂⟩ := frames P (Fin r') (fun β => ext (sub_zero_one β)) h_ext_nonzero length_le_diam ε hε
  have h_gt_in_e : ∀ i, gt i ∈ E := by
    rintro (l | l)
    · exact E.div_mem (hfE _) (hfE _)
    · exact h_k_le_card _
  obtain ⟨h_witness_135, hGE, m₁, m₂, m₃, m₄, h_closure_6, h_rank_mono, h_extra_bound_8, term_ocdbaz, h_2, integer_clearing_witness, h_last_component_18, m₁₂, h_le_max, last_witness_2⟩ :
      ∃ G : Finset K, (∀ a ∈ G, a ∈ E) ∧ (∀ i, f i / f 0 ∈ G) ∧ (∀ i, f i ∈ G) ∧ (f 0)⁻¹ ∈ G ∧
        h_decomposition_6 ⊆ G ∧ (∀ β i, (u β i)⁻¹ ∈ G) ∧ (∀ β, wit_jacobian_determinant D (u β) ∈ G) ∧
        (∀ β, (wit_jacobian_determinant D (u β))⁻¹ ∈ G) ∧ (∀ β, ι (P.determinant_ratio (ext (sub_zero_one β))) ∈ G) ∧
        (∀ l, gamma_def l ∈ G) ∧ (∀ l, (gamma_def l)⁻¹ ∈ G) ∧ (∀ c ∈ S, algebraMap k K c ∈ G) ∧
        ((aeval gamma_def h₁)⁻¹ ∈ G ∧ (aeval gt h₂)⁻¹ ∈ G) ∧ (∀ i, ι (P.x i) ∈ G) ∧
        ∀ g ∈ G₂, ι g ∈ G := by
    let U : Finset K := Finset.univ.image (fun i => f i / f 0) ∪ Finset.univ.image f ∪
      {(f 0)⁻¹} ∪ h_decomposition_6 ∪ (Finset.univ.image fun βi : Fin r' × Fin p => (u βi.1 βi.2)⁻¹) ∪
      (Finset.univ.image fun β => wit_jacobian_determinant D (u β)) ∪
      (Finset.univ.image fun β => (wit_jacobian_determinant D (u β))⁻¹) ∪
      (Finset.univ.image fun β => ι (P.determinant_ratio (ext (sub_zero_one β)))) ∪ Finset.univ.image gamma_def ∪
      (Finset.univ.image fun l => (gamma_def l)⁻¹) ∪ S.image (algebraMap k K) ∪
      {(aeval gamma_def h₁)⁻¹, (aeval gt h₂)⁻¹} ∪ (Finset.univ.image fun i => ι (P.x i)) ∪ G₂.image ι
    refine ⟨U, ?_⟩
    simp only [U, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    refine ⟨?_, fun i => by simp, fun i => by simp, by simp, fun x hx => by simp [hx],
      fun β i => ?_, fun β => by simp, fun β => by simp, fun β => by simp, fun l => by simp,
      fun l => by simp, fun c hc => ?_, by simp, fun i => by simp, fun g hg => ?_⟩
    rotate_left
    · exact Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl <|
        Or.inl <| Or.inr ⟨(β, i), rfl⟩
    · exact Or.inl <| Or.inl <| Or.inl <| Or.inr ⟨c, hc, rfl⟩
    · exact Or.inr ⟨g, hg, rfl⟩
    intro a ha
    simp only [or_assoc] at ha
    rcases ha with ⟨i, rfl⟩ | ⟨i, rfl⟩ | rfl | ha | ⟨βi, rfl⟩ | ⟨β, rfl⟩ | ⟨β, rfl⟩ | ⟨β, rfl⟩ |
      ⟨l, rfl⟩ | ⟨l, rfl⟩ | ⟨c, -, rfl⟩ | rfl | rfl | ⟨i, rfl⟩ | ⟨y, -, rfl⟩
    · exact E.div_mem (hfE _) (hfE _)
    · exact hfE _
    · exact E.inv_mem (hfE _)
    · exact term_tothxk _ ha
    · exact E.inv_mem (term_tothxk _ ((hu _).2 _))
    · rw [← left_kernel_of_one_minus_eps]; exact E.mul_mem (h_geodesic_bound _) (E.prod_mem fun l _ => h_k_le_card _)
    · rw [← left_kernel_of_one_minus_eps]; exact E.inv_mem (E.mul_mem (h_geodesic_bound _) (E.prod_mem fun l _ => h_k_le_card _))
    · exact h_geodesic_bound _
    · exact h_k_le_card _
    · exact E.inv_mem (h_k_le_card _)
    · exact h_k_le_card _
    · exact E.inv_mem (aeval_fin_bot_in_adjoin E gamma_def (fun l => h_k_le_card _) h₁)
    · exact E.inv_mem (aeval_fin_bot_in_adjoin E gt h_gt_in_e h₂)
    · exact h_geodesic_bound _
    · exact h_geodesic_bound _
  obtain ⟨h₃, C₃, -, hfin⟩ := algebraic_height_simple K (Fin p ⊕ Fin r) gt h_witness_135 fun a ha => halg a (hGE a ha)
  refine ⟨G₁, insert (aeval gt h₃)⁻¹ h_witness_135, fun i => Finset.mem_insert_of_mem (m₁ i), fun d => ?_⟩
  obtain ⟨C₂, hC₂⟩ := hG₂ d (Set.mem_univ d)
  refine ⟨|C₃| * (d + 2 * p * (m * ε * (P.M + 1) * |lie_bound_for_torus| * (d + 1) + m * |C₂| + 2 * m +
    |C₁| * (d + S.card * |log_sum_cauchy_schwarz_bound_rational_projection_lattice_bounds| * (d + 1) + 1)) + 1), fun F _ _ z T hd h_frobenius_defect_eq hG₀ hq cone_satisfaction a ha => ?_⟩
  have hA : ∀ a ∈ h_witness_135, a ∈ z.A := fun a h => hG₀ a (Finset.mem_insert_of_mem h)
  have divisor_property : (aeval gt h₃)⁻¹ ∈ z.A := hG₀ _ (Finset.mem_insert_self _ _)
  have hfA : ∀ i, f i ∈ z.A := fun i => hA _ (m₂ i)
  have f_inv_in_a : (f 0)⁻¹ ∈ z.A := hA _ m₃
  have htA : ∀ l, gamma_def l ∈ z.A := fun l => hA _ (h_2 l)
  have gamma_inv_in_a : ∀ l, (gamma_def l)⁻¹ ∈ z.A := fun l => hA _ (integer_clearing_witness l)
  have gt_in_z : ∀ i, gt i ∈ z.A := by
    rintro (l | l)
    · exact hA _ (m₁ l.succ)
    · exact htA l
  have hdR : (finrank ℚ F : ℝ) = d := by rw [hd]
  obtain ⟨a', b', hH⟩ := h_intro_121 F z T h_frobenius_defect_eq (fun a h => hA a (m₄ h)) cone_satisfaction
  have det_ratio_in_z_2 : ∀ β, ι (P.determinant_ratio (ext (sub_zero_one β))) ∈ z.A := fun β => hA _ (term_ocdbaz β)
  have bilinear_form_sub_left := height_inequality_under_product (fun β => z.val (wit_jacobian_determinant D (u β)))
    (fun β => z.val (ι (P.determinant_ratio (ext (sub_zero_one β))))) (fun β i => z.val (u β i))
    (fun β j => z.val (ι (ext (sub_zero_one β) j))) (fun l => z.val (gamma_def l))
    (fun l => ring_hom_invertible_nonzero z (height_of_finite_family_nonneg l) (htA l) (gamma_inv_in_a l))
    (fun β => ring_hom_invertible_nonzero z (hu β).1 (hA _ (h_rank_mono β)) (hA _ (h_extra_bound_8 β)))
    (fun β i => ring_hom_invertible_nonzero z (hu0 β i) (hA _ (m₄ ((hu β).2 i))) (hA _ (h_closure_6 β i)))
    (fun β => by
      rw [← left_kernel_of_one_minus_eps β, valuation_val_mul z (det_ratio_in_z_2 β) (val_preserves_finite_product z Finset.univ gamma_def htA).1,
        (val_preserves_finite_product z Finset.univ gamma_def htA).2])
    (fun β j => by
      rcases (group_morphism_eq_of_hom_eq (sub_zero_one β)).2.1 j with ⟨i, hi⟩ | ⟨l, hl⟩
      · exact Or.inl ⟨i, by rw [← u_exists_x, hi]⟩
      · exact Or.inr ⟨l, by rw [← hl, ht₀]⟩) a' b'
  have h_height_bound_33 := hC₂ F hd (pull ι z) (fun g hg => show ι g ∈ z.A from hA _ (last_witness_2 g hg))
    (fun q => by change ι (q : P.K) ∈ z.A; rw [map_ratCast]; exact hq q) a' b'
  simp only [valuation_pullback_eval] at h_height_bound_33
  have cons_le_sum_pairs : z.val (f 0) * z.val (f 0)⁻¹ = 1 := by
    rw [← valuation_val_mul z (hfA 0) f_inv_in_a, mul_inv_cancel₀ rational_in_zmultiples_implies_zero, ring_hom_preserves_one_discriminant_height_main]
  set H := logHeight fun i => z.val (f i)
  have hgh : ∀ l : Fin p, logHeight₁ (z.val (f l.succ / f 0)) ≤ H := fun l => by
    have coeff_eval_eq : z.val (f l.succ / f 0) = z.val (f l.succ) / z.val (f 0) := by
      rw [div_eq_mul_inv, valuation_val_mul z (hfA _) f_inv_in_a, eq_div_iff (left_ne_zero_of_mul_eq_one cons_le_sum_pairs),
        mul_assoc, mul_comm (z.val (f 0)⁻¹), cons_le_sum_pairs, mul_one]
    rw [coeff_eval_eq, logHeight₁_div_eq_logHeight]
    have : ![z.val (f l.succ), z.val (f 0)] = (fun i => z.val (f i)) ∘ ![l.succ, 0] := by
      ext i
      fin_cases i <;> rfl
    rw [this]
    exact logHeight_comp_le _ _
  set linear_combination_map_modular_lift_approximations := ∑ l, logHeight₁ (z.val (gamma_def l))
  have hY : ∑ i, logHeight₁ (z.val (gt i)) ≤ p * H + linear_combination_map_modular_lift_approximations := by
    rw [Fintype.sum_sum_type]
    have h1 : ∑ l : Fin p, logHeight₁ (z.val (f l.succ / f 0)) ≤ ∑ _l : Fin p, H :=
      Finset.sum_le_sum fun l _ => hgh l
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    exact add_le_add h1 le_rfl
  have log_height_nonneg_4 : 0 ≤ ∑ i, logHeight₁ (z.val (gt i)) :=
    Finset.sum_nonneg fun i _ => zero_le_logHeight₁ _
  have h_tendsto_2 : 0 ≤ linear_combination_map_modular_lift_approximations := Finset.sum_nonneg fun i _ => zero_le_logHeight₁ _
  have h_witness_114 : logHeight (fun i => z.val (ι (P.x i))) ≤ (P.M + 1) * |lie_bound_for_torus| * (d + p * H + linear_combination_map_modular_lift_approximations) := by
    refine (log_height_le_sum_log_height_one_height_bounds_valuations _).trans ?_
    have hi : ∀ i, logHeight₁ (z.val (ι (P.x i))) ≤ |lie_bound_for_torus| * (d + p * H + linear_combination_map_modular_lift_approximations) := fun i => by
      have := hX F z gt_in_z (hA _ m₁₂.2) (ι (P.x i))
        (Set.mem_insert_of_mem _ (Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
        (hA _ (h_le_max i))
      rw [hdR] at this
      refine this.trans ((mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)).trans ?_)
      exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
    refine (Finset.sum_le_sum fun i _ => hi i).trans (le_of_eq ?_)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  have h_exists_bound : ∑ c ∈ S, logHeight₁ (z.val (algebraMap k K c)) ≤ S.card * |log_sum_cauchy_schwarz_bound_rational_projection_lattice_bounds| * (d + linear_combination_map_modular_lift_approximations) := by
    have hi : ∀ c ∈ S, logHeight₁ (z.val (algebraMap k K c)) ≤ |log_sum_cauchy_schwarz_bound_rational_projection_lattice_bounds| * (d + linear_combination_map_modular_lift_approximations) := fun c hc => by
      have := hS F z htA (hA _ m₁₂.1) (algebraMap k K c)
        (Set.mem_insert_of_mem _ (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hc)))
        (hA _ (h_last_component_18 c hc))
      rw [hdR] at this
      exact this.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
    refine (Finset.sum_le_sum hi).trans (le_of_eq ?_)
    rw [Finset.sum_const, nsmul_eq_mul]
    ring
  have l_pos : 0 ≤ Real.log |(discr F : ℝ)| := Real.log_nonneg (by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero F))
  rw [hdR] at hH
  have habs := bound_x_minus_y (logHeight_nonneg _) (Finset.sum_nonneg fun c _ => zero_le_logHeight₁ _) h_tendsto_2
    (Finset.sum_nonneg fun c _ => zero_le_logHeight₁ _) l_pos hε.le (Nat.cast_nonneg m)
    (by positivity) (abs_nonneg lie_bound_for_torus) (abs_nonneg log_sum_cauchy_schwarz_bound_rational_projection_lattice_bounds) (Nat.cast_nonneg _) (Nat.cast_nonneg d) hH bilinear_form_sub_left
    h_height_bound_33 h_witness_114 h_exists_bound hκ
  have bilinear_form_add_left_pointwise_product_bilinear_shift := hfin F z gt_in_z divisor_property a (Finset.mem_insert.mp ha) (hG₀ a ha)
  rw [hdR] at bilinear_form_add_left_pointwise_product_bilinear_shift
  have := exp_sum_inequality hY habs bilinear_form_add_left_pointwise_product_bilinear_shift log_height_nonneg_4 (Nat.cast_nonneg p) (Nat.cast_nonneg d) h_tendsto_2
    (Finset.sum_nonneg fun c _ => zero_le_logHeight₁ _) l_pos
  convert this using 1

end bounded_height_framework.schneider_transcendence_height
