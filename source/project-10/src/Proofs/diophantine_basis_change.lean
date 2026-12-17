module
public import Proofs.ultrafilter_discriminant_bounds
public import Proofs.height_degree_formula

@[expose] public section

noncomputable section

namespace bounded_height_framework.V.adelic_transcendence_setup.weighted_family.basis_change_and_kernel_tools
open NumberField Module diophantine_approximation_height_bounds Filter Matrix Height

theorem height_rat_le_bound {F : Type} [Field F] [NumberField F] (q : ℚ) : ht (q : F) = ht q := by
  have discrete_gaussian_lattice : (fun k => algebraMap ℚ F (![q, 1] k)) = ![(q : F), 1] := by
    funext k
    fin_cases k <;> simp
  have hmul : mulHeight₁ (q : F) = mulHeight₁ q ^ finrank ℚ F := by
    rw [mulHeight₁_eq_mulHeight, mulHeight₁_eq_mulHeight, ← discrete_gaussian_lattice, bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions.mul_height_degree]
  have hd : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.mpr finrank_pos
  simp only [ht, logHeight₁_eq_log_mulHeight₁, hmul, Real.log_pow, finrank_self, Nat.cast_one, div_one]
  field_simp

theorem linear_form_change_of_basis {F Φ σ τ : Type} [Field F] [Fintype Φ] [Fintype σ] {ℓ : σ → F} {m : Φ → σ → F}
    {Q : Φ → F → Prop} (h : constrained_linear_decomposition ℓ m Q) (E : τ → σ → F) {mirror_pair_fn : τ → F} {m' : Φ → τ → F}
    (hℓ : ∀ a, mirror_pair_fn a = ∑ b, E a b * ℓ b) (hm : ∀ φ a, m' φ a = ∑ b, E a b * m φ b) : constrained_linear_decomposition mirror_pair_fn m' Q := by
  obtain ⟨γ, hγ, hQ⟩ := h
  refine ⟨γ, fun a => ?_, hQ⟩
  simp only [hℓ, hγ, hm, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem diophantine_approximation_change_of_basis {F Φ σ τ : Type} [Field F] [NumberField F] [Fintype Φ] [Fintype σ] {N : ℕ} {x : F}
    {ℓ : σ → F} {f : Φ → F} {m : Φ → σ → F} (h : place_bounded_decomposition N x ℓ f m) (E : τ → σ → F) {mirror_pair_fn : τ → F}
    {m' : Φ → τ → F} (hℓ : ∀ a, mirror_pair_fn a = ∑ b, E a b * ℓ b) (hm : ∀ φ a, m' φ a = ∑ b, E a b * m φ b) :
    place_bounded_decomposition N x mirror_pair_fn f m' :=
  ⟨fun v => linear_form_change_of_basis (h.1 v) E hℓ hm, fun w => linear_form_change_of_basis (h.2 w) E hℓ hm⟩

theorem prime_bound_invariance_under_index_map {Φ σ τ : Type} {E : Finset Nat.Primes} {Λ : ℝ} {f : Φ → ℚ} {m : Φ → σ → ℚ}
    (h : controlled_padic_approximation E Λ f m) (I : τ → σ) : controlled_padic_approximation E Λ f fun φ a => m φ (I a) := by
  refine ⟨fun φ a => h.1 φ (I a), fun q => ?_⟩
  obtain ⟨ρ, hρ, h_rho_le_q, hm⟩ := h.2 q
  exact ⟨ρ ∘ I, fun hq => by rw [hρ hq]; rfl, fun a => h_rho_le_q (I a), fun φ a => hm φ (I a)⟩

theorem injective_matrix_has_nonsingular_submatrix_matrix_derivation_combination {L : Type} [Field L] {s n : ℕ} (M : Matrix (Fin s) (Fin n) L)
    (hM : ∀ g, M *ᵥ g = 0 → g = 0) : ∃ I : Fin n → Fin s, (M.submatrix I id).det ≠ 0 := by
  classical
  have hcols : LinearIndependent L M.col := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have house_zero_eq_zero_house_function_and_theta_polynomials : M *ᵥ g = 0 := by
      rw [← hg]
      ext b
      simp [Matrix.mulVec, dotProduct, Finset.sum_apply, Matrix.col, mul_comm]
    exact congrFun (hM g house_zero_eq_zero_house_function_and_theta_polynomials)
  have hrank : M.rank = n := by
    rw [Matrix.rank_eq_finrank_span_cols, finrank_span_eq_card hcols, Fintype.card_fin]
  obtain ⟨κ, a, ha, h_deformation, hind⟩ := exists_linearIndependent' L M.row
  have : Finite κ := Finite.of_injective a ha
  let := Fintype.ofFinite κ
  have hcard : Fintype.card κ = n := by
    rw [← finrank_span_eq_card hind, h_deformation, ← Matrix.rank_eq_finrank_span_row, hrank]
  let σ : Fin n ≃ κ := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨a ∘ σ, ?_⟩
  have hli : LinearIndependent L (M.submatrix (a ∘ σ) id).row := hind.comp σ σ.injective
  rw [Matrix.linearIndependent_rows_iff_isUnit, Matrix.isUnit_iff_isUnit_det] at hli
  exact hli.ne_zero

theorem nonsingular_submatrix_implies_trivial_kernel_basis_change_and_kernel_tools {L : Type} [Field L] {s n : ℕ} {M : Matrix (Fin s) (Fin n) L}
    {I : Fin n → Fin s} (hI : (M.submatrix I id).det ≠ 0) (g : Fin n → L) (hg : M *ᵥ g = 0) : g = 0 := by
  refine Matrix.eq_zero_of_mulVec_eq_zero hI ?_
  ext a
  have := congrFun hg (I a)
  simpa [Matrix.mulVec, dotProduct] using this

theorem linear_independent_columns_trivial_kernel {L : Type} [Field L] {s n : ℕ} {M : Matrix (Fin s) (Fin n) L}
    (h : LinearIndependent L fun l b => M b l) (g : Fin n → L) (hg : M *ᵥ g = 0) : g = 0 := by
  rw [Fintype.linearIndependent_iff] at h
  funext l
  refine h g ?_ l
  rw [← hg]
  ext b
  simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]

theorem ultraproduct_ring_hom_preserves_sum_product (values : finite_places_bijection.ultrafilter_limit_field_axioms) {U : Ultrafilter ℕ} {J : ℕ → ℝ} {F : ℕ → Type}
    [∀ i, Field (F i)] [∀ i, NumberField (F i)] (𝔸 : ultrafilter_limit_field_structure U J F) {σ : Type} [Fintype σ] (x y : σ → 𝔸.L) :
    ∀ᶠ i in U, 𝔸.val i (∑ b, x b * y b) = ∑ b, 𝔸.val i (x b) * 𝔸.val i (y b) := by
  have hs := ((values U J F 𝔸).2.2.2.2.2.1 σ Finset.univ fun b => x b * y b)
  have hm : ∀ᶠ i in U, ∀ b, 𝔸.val i (x b * y b) = 𝔸.val i (x b) * 𝔸.val i (y b) :=
    eventually_all.2 fun b => 𝔸.val_mul (x b) (y b)
  filter_upwards [hs, hm] with i hi hmi
  rw [hi.1]
  exact Finset.sum_congr rfl fun b _ => hmi b

end bounded_height_framework.V.adelic_transcendence_setup.weighted_family.basis_change_and_kernel_tools

namespace bounded_height_framework.V.adelic_transcendence_setup.weighted_family
open NumberField Module diophantine_approximation_height_bounds Filter Matrix basis_change_and_kernel_tools

set_option maxHeartbeats 1000000 in
theorem main_implication_to_no_bounded_discriminant : basis_change_and_kernel_tools := by
  classical
  intro ambient_affine_space values points instance_construction_discriminant_height_main sub_fin_succ valuation_tools expansion free sum P 𝒰 d ε hε
  refine ⟨fun V => ?_⟩
  obtain ⟨h_limit_field⟩ := ambient_affine_space V.U V.J (fun _ => ℚ) V.tendsto
  let 𝒮 : setup_data := ⟨V.U, V.J, V.tendsto, h_limit_field, fun _ => ∅, 0, by simp⟩
  obtain ⟨j, hj, halg⟩ := instance_construction_discriminant_height_main V.U V.J V.F d h_limit_field V.𝔸 V.tendsto V.degree
  have hfg : (⊤ : IntermediateField ℚ P.K).FG :=
    ⟨Finset.univ.image P.x, by rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]; exact P.adjoin_eq_top⟩
  obtain ⟨X, K₁, _, _, _, 𝒯, ι₀, ι₁, hκ, hι, hj₁, hD⟩ := sub_fin_succ 𝒮 V.𝔸.L j P.K V.ι hfg halg
  obtain ⟨n, B, _, t, u, A, S, G₁, N₁, hli, hA, hS, hbound⟩ := valuation_tools P 𝒰 X.K K₁ X.s 𝒯 ι₀
  obtain ⟨Φ, G₂, N₂, hN₂, hΦ, exp_nilpotent_intertiner⟩ :=
    expansion X.K K₁ X.s 𝒯 (Finset.univ.image fun p : B × Fin n => u p.1 p.2)
  obtain ⟨C, hC⟩ := sum n N₂ Φ.card hN₂
  set η : ℝ := ε / (8 * ((d : ℝ) + 1) * ((n : ℝ) + 1)) with eta_def
  have hη : 0 < η := by positivity
  have h_divisor_bound : η * (8 * ((d : ℝ) + 1) * ((n : ℝ) + 1)) = ε := by rw [eta_def]; field_simp
  set ε' : ℝ := ε / (4 * ((d : ℝ) + 1) * ((S.card : ℝ) + 1)) with h_def_epsilon_prime
  have hε' : 0 < ε' := by positivity
  have h_eps_eq : ε' * (4 * ((d : ℝ) + 1) * ((S.card : ℝ) + 1)) = ε := by rw [h_def_epsilon_prime]; field_simp
  set M₀ : ℝ := 2 * ((d : ℝ) * |C| + d * N₁) / ε + 1 with m_zero_def
  have h_m0_nonneg : 0 ≤ M₀ := by positivity
  let E : Finset Nat.Primes := N₂.primeFactors.subtype Nat.Prime
  have hE : ∀ q : Nat.Primes, (q : ℕ) ∣ N₂ → q ∈ E := fun q hq =>
    Finset.mem_subtype.2 (Nat.mem_primeFactors.2 ⟨q.2, hq, hN₂.ne'⟩)
  have top_val_eq : ∀ᶠ i in 𝒮.U, ∑ q ∈ E, Real.log (q : ℕ) ≤ η * 𝒮.J i := by
    show ∀ᶠ i in (V.U : Filter ℕ), ∑ q ∈ E, Real.log (q : ℕ) ≤ η * V.J i
    filter_upwards [V.tendsto.eventually_ge_atTop ((∑ q ∈ E, Real.log (q : ℕ)) / η)] with i hi
    rw [div_le_iff₀ hη] at hi
    linarith
  obtain ⟨e, he, degree_bound_eq_2⟩ := free 𝒮 X Φ (fun _ => E) η hΦ hη top_val_eq
  let mat_t_cols : Matrix (Fin X.s) (Fin n) K₁ := fun b l => 𝒯.D b (t l)
  obtain ⟨I₀, hI₀⟩ := injective_matrix_has_nonsingular_submatrix_matrix_derivation_combination mat_t_cols (linear_independent_columns_trivial_kernel hli)
  let M : Matrix (Fin X.s) (Fin n) V.𝔸.L := e.map j * mat_t_cols.map ι₁
  have hM : ∀ g, M *ᵥ g = 0 → g = 0 := by
    intro g hg
    have coroot_commutes_with_other_e : (e.map j).det ≠ 0 := by
      rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
      exact (map_ne_zero j).2 he
    have h1 : mat_t_cols.map ι₁ *ᵥ g = 0 :=
      Matrix.eq_zero_of_mulVec_eq_zero coroot_commutes_with_other_e (by rw [Matrix.mulVec_mulVec]; exact hg)
    refine nonsingular_submatrix_implies_trivial_kernel_basis_change_and_kernel_tools (I := I₀) ?_ g h1
    rw [Matrix.submatrix_map, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact (map_ne_zero ι₁).2 hI₀
  obtain ⟨I, hI⟩ := injective_matrix_has_nonsingular_submatrix_matrix_derivation_combination M hM
  set c : V.𝔸.L := (M.submatrix I id).det with h_c_def
  let submatrix_map_2 : B → Matrix (Fin n) (Fin n) V.𝔸.L := fun β => M.submatrix I id * (A β).map ι₁
  have ell_le_l : ∀ β a k, submatrix_map_2 β a k = ∑ b, j (e (I a) b) * ι₁ (𝒯.D b (u β k) / u β k) := by
    intro β a k
    simp only [submatrix_map_2, M, mat_t_cols, Matrix.mul_apply, Matrix.submatrix_apply, Matrix.map_apply, id, ((hA β).2 k).2,
      map_sum, map_mul, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm
  have det_bound_divisibility : ∀ β, (submatrix_map_2 β).det = c * ι₁ (A β).det := fun β => by
    rw [RingHom.map_det, RingHom.mapMatrix_apply]
    exact Matrix.det_mul _ _
  have h_ring_hom_congr : ∀ y : X.K, j (X.ι y) = ι₁ (algebraMap X.K K₁ y) := fun y => (RingHom.congr_fun hj₁ y).symm
  have h_support_finite_3 : ∀ (φ : X.K) (b' : Fin X.s), j ((e *ᵥ X.log_derivatives X.D φ) b') =
      ∑ b, j (e b' b) * ι₁ (𝒯.D b (algebraMap X.K K₁ φ) / algebraMap X.K K₁ φ) := by
    intro φ b'
    simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, structure_submodule_embedding_data.log_derivatives, h_ring_hom_congr, map_div₀, hD]
  let h_list_exists : Finset K₁ := G₁ ∪ G₂ ∪ (Finset.univ.image fun β => ι₀ (P.determinant_ratio (𝒰.u β))) ∪
    (Finset.univ.image fun p : 𝒰.B × Fin P.n => ι₀ (𝒰.u p.1 p.2)) ∪ (Finset.univ.image fun β => (A β).det) ∪
    (Finset.univ.image fun p : B × Fin n => u p.1 p.2) ∪
    (Finset.univ.image fun p : B × Fin n × Fin X.s => 𝒯.D p.2.2 (u p.1 p.2.1) / u p.1 p.2.1) ∪
    (Φ.image (algebraMap X.K K₁)) ∪
    (Finset.univ.image fun p : Φ × Fin X.s => 𝒯.D p.2 (algebraMap X.K K₁ p.1) / algebraMap X.K K₁ p.1) ∪
    S.image (algebraMap X.K K₁)
  have opaque_X_property_from_group_data : ∀ g, (g ∈ G₁ ∨ g ∈ G₂ ∨ g ∈ (Finset.univ.image fun β => ι₀ (P.determinant_ratio (𝒰.u β))) ∨
      g ∈ (Finset.univ.image fun p : 𝒰.B × Fin P.n => ι₀ (𝒰.u p.1 p.2)) ∨
      g ∈ (Finset.univ.image fun β => (A β).det) ∨ g ∈ (Finset.univ.image fun p : B × Fin n => u p.1 p.2) ∨
      g ∈ (Finset.univ.image fun p : B × Fin n × Fin X.s => 𝒯.D p.2.2 (u p.1 p.2.1) / u p.1 p.2.1) ∨
      g ∈ (Φ.image (algebraMap X.K K₁)) ∨
      g ∈ (Finset.univ.image fun p : Φ × Fin X.s => 𝒯.D p.2 (algebraMap X.K K₁ p.1) / algebraMap X.K K₁ p.1) ∨
      g ∈ S.image (algebraMap X.K K₁)) → g ∈ h_list_exists := by
    intro g hg
    simp only [h_list_exists, Finset.mem_union, or_assoc]
    exact hg
  have twisted_sum_map := values V.U V.J V.F V.𝔸
  have values_result_2 := values V.U V.J (fun _ => ℚ) h_limit_field
  have e0 := points V.U V.J V.F V.𝔸 K₁ ι₁ h_list_exists
  have e2 : ∀ᶠ i in V.U, V.𝔸.val i c ≠ 0 := twisted_sum_map.2.2.2.1 c hI
  have eval_rename_sum_inr_eq_aeval_map : ∀ᶠ i in V.U, ∀ β, V.𝔸.val i (ι₁ (A β).det) ≠ 0 ∧ ∀ k, V.𝔸.val i (ι₁ (u β k)) ≠ 0 :=
    eventually_all.2 fun β => (twisted_sum_map.2.2.2.1 _ ((map_ne_zero ι₁).2 (hA β).1)).and
      (eventually_all.2 fun k => twisted_sum_map.2.2.2.1 _ ((map_ne_zero ι₁).2 ((hA β).2 k).1))
  have bounded_rational_projection_from_linear_map : ∀ᶠ i in V.U, ∀ β, V.𝔸.val i (submatrix_map_2 β).det = ((submatrix_map_2 β).map (V.𝔸.val i)).det ∧
      V.𝔸.val i (c * ι₁ (A β).det) = V.𝔸.val i c * V.𝔸.val i (ι₁ (A β).det) :=
    eventually_all.2 fun β => (twisted_sum_map.2.2.2.2.2.2.2 (Fin n) (submatrix_map_2 β)).and (V.𝔸.val_mul _ _)
  have bounded_height_and_index_main_implication : ∀ᶠ i in V.U, ∀ φ : Φ, h_limit_field.val i (X.ι φ) ≠ 0 ∧
      ((h_limit_field.val i (X.ι φ) : ℚ) : V.F i) = V.𝔸.val i (ι₁ (algebraMap X.K K₁ φ)) :=
    eventually_all.2 fun φ => (values_result_2.2.2.2.1 _ ((map_ne_zero X.ι).2 (hΦ φ φ.2))).and
      ((hj (X.ι φ)).mono fun i hi => by rw [← hi, h_ring_hom_congr])
  have h_weight_2 : ∀ᶠ i in V.U, ∀ β a k, V.𝔸.val i (submatrix_map_2 β a k) =
      ∑ b, V.𝔸.val i (j (e (I a) b)) * V.𝔸.val i (ι₁ (𝒯.D b (u β k) / u β k)) :=
    eventually_all.2 fun β => eventually_all.2 fun a => eventually_all.2 fun k => by
      rw [ell_le_l]
      exact ultraproduct_ring_hom_preserves_sum_product values V.𝔸 (fun b => j (e (I a) b)) fun b => ι₁ (𝒯.D b (u β k) / u β k)
  have opaque_ten_hypothesis_implication_chain : ∀ᶠ i in V.U, ∀ (φ : Φ) a, ((h_limit_field.val i ((e *ᵥ X.log_derivatives X.D (φ : X.K)) (I a)) : ℚ) : V.F i) =
      ∑ b, V.𝔸.val i (j (e (I a) b)) *
        V.𝔸.val i (ι₁ (𝒯.D b (algebraMap X.K K₁ φ) / algebraMap X.K K₁ φ)) :=
    eventually_all.2 fun φ => eventually_all.2 fun a => by
      filter_upwards [hj ((e *ᵥ X.log_derivatives X.D (φ : X.K)) (I a)), ultraproduct_ring_hom_preserves_sum_product values V.𝔸
        (fun b => j (e (I a) b)) fun b => ι₁ (𝒯.D b (algebraMap X.K K₁ φ) / algebraMap X.K K₁ φ)] with i h1 h2
      rw [← h1, h_support_finite_3, h2]
  have bilinear_vanishing_main_implication : ∀ᶠ i in V.U, ∀ c ∈ S, ht (h_limit_field.val i (X.ι c)) ≤ ε' * V.J i ∧
      ((h_limit_field.val i (X.ι c) : ℚ) : V.F i) = V.𝔸.val i (ι₁ (algebraMap X.K K₁ c)) :=
    (eventually_all_finset S).2 fun c hc =>
      (((X.mem_iff c).1 (by rw [← hκ]; exact hS c hc)) ε' hε').and
        ((hj (X.ι c)).mono fun i hi => by rw [← hi, h_ring_hom_congr])
  have frame_e1_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant : ∀ᶠ i in V.U, M₀ ≤ V.J i := V.tendsto.eventually_ge_atTop M₀
  obtain ⟨i, ⟨z, hz⟩, ⟨a, b, h_vanishing_graded⟩, h2, h3, h4, h5, reduction_coordinate_height_dichotomy, h7, z_sub_x_ne_zero, h_sub_ne_zero, eval_sum_result⟩ :=
    (e0.and (V.cubic_growth_dominance.and (e2.and (eval_rename_sum_inr_eq_aeval_map.and (bounded_rational_projection_from_linear_map.and (bounded_height_and_index_main_implication.and (degree_bound_eq_2.and (h_weight_2.and (opaque_ten_hypothesis_implication_chain.and (bilinear_vanishing_main_implication.and frame_e1_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant)))))))))).exists
  have hG : ∀ g ∈ h_list_exists, z.val g = V.𝔸.val i (ι₁ g) := fun g hg => (hz g hg).2
  have h_f_property : height_sum_diophantine_approximation_framework_2_2 (fun β => V.𝔸.val i (V.ι (P.determinant_ratio (𝒰.u β))))
      (fun β k => V.𝔸.val i (V.ι (𝒰.u β k))) a b =
      height_sum_diophantine_approximation_framework_2_2 (fun β => z.val (ι₀ (P.determinant_ratio (𝒰.u β)))) (fun β k => z.val (ι₀ (𝒰.u β k))) a b := by
    congr 1
    · funext β
      rw [hG _ (opaque_X_property_from_group_data _ (.inr <| .inr <| .inl <|
        Finset.mem_image_of_mem (fun β => ι₀ (P.determinant_ratio (𝒰.u β))) (Finset.mem_univ β))), ← hι,
        RingHom.comp_apply]
    · funext β k
      rw [hG _ (opaque_X_property_from_group_data _ (.inr <| .inr <| .inr <| .inl <|
        Finset.mem_image_of_mem (fun p : 𝒰.B × Fin P.n => ι₀ (𝒰.u p.1 p.2)) (Finset.mem_univ (β, k)))), ← hι,
        RingHom.comp_apply]
  obtain ⟨a', b', bilinear_form_sub_left⟩ := hbound (V.F i) z
    (fun g hg => (hz g (opaque_X_property_from_group_data g (.inl hg))).1) a b
  have hu : ∀ β k, u β k ∈ h_list_exists := fun β k => opaque_X_property_from_group_data _ (.inr <| .inr <| .inr <| .inr <| .inr <| .inl <|
    Finset.mem_image_of_mem (fun p : B × Fin n => u p.1 p.2) (Finset.mem_univ (β, k)))
  have hβ : ∀ β, z.val (A β).det ≠ 0 ∧ (∀ k, z.val (u β k) ≠ 0) ∧
      V.𝔸.val i c * z.val (A β).det = ((submatrix_map_2 β).map (V.𝔸.val i)).det := fun β => by
    have h_val_nonneg : z.val (A β).det = V.𝔸.val i (ι₁ (A β).det) := hG _ (opaque_X_property_from_group_data _ (.inr <| .inr <| .inr <| .inr <| .inl <|
      Finset.mem_image_of_mem (fun β => (A β).det) (Finset.mem_univ β)))
    refine ⟨by rw [h_val_nonneg]; exact (h3 β).1, fun k => by rw [hG _ (hu β k)]; exact (h3 β).2 k, ?_⟩
    rw [h_val_nonneg, ← (h4 β).2, ← det_bound_divisibility, (h4 β).1]
  have h_psi_bound : ∀ β k, place_bounded_decomposition N₂ (z.val (u β k)) (fun a => (submatrix_map_2 β).map (V.𝔸.val i) a k)
      (fun φ : Φ => ((h_limit_field.val i (X.ι φ) : ℚ) : V.F i))
      (fun φ a => ((h_limit_field.val i ((e *ᵥ X.log_derivatives X.D (φ : X.K)) (I a)) : ℚ) : V.F i)) := by
    intro β k
    have hx := exp_nilpotent_intertiner (V.F i) z (fun g hg => (hz g (opaque_X_property_from_group_data g (.inr <| .inl hg))).1) (u β k)
      (Finset.mem_image_of_mem (fun p : B × Fin n => u p.1 p.2) (Finset.mem_univ (β, k)))
    have hf : (fun φ : Φ => z.val (algebraMap X.K K₁ φ)) = fun φ : Φ => ((h_limit_field.val i (X.ι φ) : ℚ) : V.F i) := by
      funext φ
      rw [(h5 φ).2, hG _ (opaque_X_property_from_group_data _ (.inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inl <|
        Finset.mem_image_of_mem (algebraMap X.K K₁) φ.2))]
    rw [hf] at hx
    refine diophantine_approximation_change_of_basis hx (fun a b => V.𝔸.val i (j (e (I a) b))) (fun a => ?_) (fun φ a => ?_)
    · rw [Matrix.map_apply, h7 β a k]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [hG _ (opaque_X_property_from_group_data _ (.inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inl <|
        Finset.mem_image_of_mem (fun p : B × Fin n × Fin X.s => 𝒯.D p.2.2 (u p.1 p.2.1) / u p.1 p.2.1)
          (Finset.mem_univ (β, k, b))))]
    · rw [z_sub_x_ne_zero φ a]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [hG _ (opaque_X_property_from_group_data _ (.inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inl <|
        Finset.mem_image_of_mem (fun p : Φ × Fin X.s => 𝒯.D p.2 (algebraMap X.K K₁ p.1) / algebraMap X.K K₁ p.1)
          (Finset.mem_univ (φ, b))))]
  have hsum := hC (V.F i) B Φ (fun β => z.val (A β).det) (fun β k => z.val (u β k))
    (fun β => (submatrix_map_2 β).map (V.𝔸.val i)) (V.𝔸.val i c) (fun φ => h_limit_field.val i (X.ι φ))
    (fun φ a => h_limit_field.val i ((e *ᵥ X.log_derivatives X.D (φ : X.K)) (I a))) E (2 * η * V.J i) (by simp) h2 hβ
    (fun φ => (h5 φ).1) hE (prime_bound_invariance_under_index_map reduction_coordinate_height_dichotomy I) h_psi_bound a' b'
  have h_approx_bound_9 : ∑ c ∈ S, ht (z.val (algebraMap X.K K₁ c)) ≤ S.card * (ε' * V.J i) := by
    calc ∑ c ∈ S, ht (z.val (algebraMap X.K K₁ c)) ≤ ∑ _c ∈ S, ε' * V.J i := by
          refine Finset.sum_le_sum fun c hc => ?_
          rw [hG _ (opaque_X_property_from_group_data _ (.inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <|
            Finset.mem_image_of_mem (algebraMap X.K K₁) hc)), ← (h_sub_ne_zero c hc).2, height_rat_le_bound]
          exact (h_sub_ne_zero c hc).1
      _ = S.card * (ε' * V.J i) := by rw [Finset.sum_const, nsmul_eq_mul]
  rw [h_f_property] at h_vanishing_graded
  rw [V.degree i] at bilinear_form_sub_left hsum
  have j_squared_eq_neg_one : 0 ≤ V.J i := h_m0_nonneg.trans eval_sum_result
  have ceiling_quotient_formula : (d : ℝ) * (n * (2 * η * V.J i)) ≤ ε / 4 * V.J i := by
    have h := mul_nonneg (mul_nonneg hη.le (by positivity : (0 : ℝ) ≤ d + n + 1)) j_squared_eq_neg_one
    have h' : η * (8 * ((d : ℝ) + 1) * ((n : ℝ) + 1)) * V.J i = ε * V.J i := by rw [h_divisor_bound]
    linarith
  have degree_formula_local_embedding_approximation : (d : ℝ) * (S.card * (ε' * V.J i)) ≤ ε / 4 * V.J i := by
    have h := mul_nonneg (mul_nonneg hε'.le (by positivity : (0 : ℝ) ≤ d + S.card + 1)) j_squared_eq_neg_one
    have h' : ε' * (4 * ((d : ℝ) + 1) * ((S.card : ℝ) + 1)) * V.J i = ε * V.J i := by rw [h_eps_eq]
    linarith
  have h_continuous_bound : ε / 2 * M₀ = d * |C| + d * N₁ + ε / 2 := by
    rw [m_zero_def]
    field_simp
  have unit_shift_lemma : ε / 2 * M₀ ≤ ε / 2 * V.J i := mul_le_mul_of_nonneg_left eval_sum_result (by positivity)
  have h_bound_23 : (d : ℝ) * C ≤ d * |C| := mul_le_mul_of_nonneg_left (le_abs_self C) (Nat.cast_nonneg d)
  have h_sum_in_span := mul_le_mul_of_nonneg_left h_approx_bound_9 (Nat.cast_nonneg (α := ℝ) d)
  linarith [h_vanishing_graded, bilinear_form_sub_left, hsum, ceiling_quotient_formula, degree_formula_local_embedding_approximation, h_continuous_bound, unit_shift_lemma, h_bound_23, h_sum_in_span]

end bounded_height_framework.V.adelic_transcendence_setup.weighted_family
