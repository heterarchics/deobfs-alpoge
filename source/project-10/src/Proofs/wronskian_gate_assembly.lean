module
public import Proofs.ultrafilter_height_axioms

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.adelic_transcendence_setup.finite_places_bijection
open NumberField Module diophantine_approximation_height_bounds Filter MvPolynomial

private theorem derivation_nonzero_implies_nonzero {K ι : Type} [Field K] [CharZero K] [Fintype ι] [DecidableEq ι]
    {d : ι → Derivation ℚ K K} {u : ι → K} (h : wronskian_determinant_diophantine_approximation_framework_2_2 d u ≠ 0) (k : ι) : u k ≠ 0 := by
  intro hk
  apply h
  exact Matrix.det_eq_zero_of_column_eq_zero k fun a => by simp [hk]

private theorem wronskian_commutes_with_ring_hom {K₀ K ι : Type} [Field K₀] [CharZero K₀] [Field K] [CharZero K] [Fintype ι]
    [DecidableEq ι] (j : K₀ →+* K) (d₀ : ι → Derivation ℚ K₀ K₀) (d : ι → Derivation ℚ K K)
    (h : ∀ a x, j (d₀ a x) = d a (j x)) (u : ι → K₀) : j (wronskian_determinant_diophantine_approximation_framework_2_2 d₀ u) = wronskian_determinant_diophantine_approximation_framework_2_2 d (j ∘ u) := by
  unfold wronskian_determinant_diophantine_approximation_framework_2_2
  rw [RingHom.map_det]
  congr 1
  ext a k
  simp [RingHom.mapMatrix_apply, map_div₀, h]

theorem gate_assembly_holds : gate_assembly := by
  intro value points relation constants deriv_compat frames dual_exists_theorem gate 𝒮 X B _ ξ hξ ε hε
  have j_squared_eq_neg_one : ∀ᶠ i in 𝒮.U, 0 ≤ 𝒮.J i := 𝒮.tendsto.eventually_ge_atTop 0
  rcases Nat.eq_zero_or_pos X.s with hs | hs
  · have : IsEmpty (Fin X.s) := by rw [hs]; infer_instance
    filter_upwards [𝒮.𝔸.val_one, j_squared_eq_neg_one] with i h1 left_kernel_of_one_minus_eps b
    have det_ratio_eq : ∀ β, wronskian_determinant_diophantine_approximation_framework_2_2 X.D (ξ β) = 1 := fun β => Matrix.det_isEmpty
    calc _ = ∑ᶠ _ : Option Nat.Primes, (0 : ℝ) := finsum_congr fun w => by
            cases w <;> simp [det_ratio_eq, h1, weighted_norm_adelic_transcendence_setup]
      _ = 0 := finsum_zero
      _ ≤ ε * 𝒮.J i := mul_nonneg hε.le left_kernel_of_one_minus_eps
  classical
  have kernel_nonzero : ∀ β k, ξ β k ≠ 0 := fun β k => derivation_nonzero_implies_nonzero (hξ β) k
  obtain ⟨K₀, h_k0_prop, h_fourth_component_5, j, infinite_place_coefficient_data, T₀, y₀, subalgebra_fg, hfg, hbasis, hT, hy, hκ⟩ :=
    constants X.K X.κ X.s X.T (B × Fin X.s) (fun p => ξ p.1 p.2) X.basis
  obtain ⟨poly_family, h_im_le_flatness⟩ : ∃ poly_family : B → Fin X.s → K₀, ∀ β k, j (poly_family β k) = ξ β k :=
    ⟨fun β k => y₀ (β, k), fun β k => congrFun hy (β, k)⟩
  obtain ⟨D₀, h_div_bound, h_dual_exists⟩ := dual_exists_theorem K₀ infinite_place_coefficient_data X.s T₀ hbasis
  have hres : ∀ a x, j (D₀ a x) = X.D a (j x) :=
    deriv_compat K₀ X.K j infinite_place_coefficient_data X.κ X.s T₀ D₀ X.D hbasis hκ ⟨h_div_bound, h_dual_exists⟩ (by rw [hT]; exact ⟨X.vertical, X.dual⟩)
  have det_ratio_eq : ∀ β, j (wronskian_determinant_diophantine_approximation_framework_2_2 D₀ (poly_family β)) = wronskian_determinant_diophantine_approximation_framework_2_2 X.D (ξ β) := fun β => by
    rw [wronskian_commutes_with_ring_hom j D₀ X.D hres]
    congr 1
    funext k
    exact h_im_le_flatness β k
  have h_aeval_eq_2 : ∀ β k, poly_family β k ≠ 0 := fun β k h => kernel_nonzero β k (by rw [← h_im_le_flatness β k, h, map_zero])
  have wronskian_nonzero : ∀ β, wronskian_determinant_diophantine_approximation_framework_2_2 D₀ (poly_family β) ≠ 0 := fun β h => hξ β (by rw [← det_ratio_eq β, h, map_zero])
  let X₀ : transcendence_data_diophantine_approximation_framework_2 :=
    { K := K₀, κ := infinite_place_coefficient_data, fg_condition := subalgebra_fg, fg := hfg, s := X.s, T := T₀, basis := hbasis, D := D₀,
      vertical := h_div_bound, dual := h_dual_exists }
  obtain ⟨S, G, h_subset, h_s_upper_bound, h_ideal_gen_prop, hgate⟩ := gate X₀ hs B poly_family h_aeval_eq_2 wronskian_nonzero
  choose analytic_group_data strong_kernel_prop using fun g : K₀ => 𝒮.𝔸.bounded (X.ι (j g))
  obtain ⟨e, he⟩ := hgate ε hε (∑ g ∈ G, |analytic_group_data g|)
  obtain ⟨c, hc, hrel⟩ := relation 𝒮.U 𝒮.J (fun _ => ℚ) 𝒮.𝔸 X.K X.ι X.κ X.s X.T 𝒮.tendsto
    (fun y hy => by obtain ⟨x, rfl⟩ := X.surjective_cover y hy; exact ⟨x, (X.mem_iff x).2 hy, rfl⟩) X.basis.1 e
  obtain ⟨ρ, hρ, hgate'⟩ := he 1 (Set.mem_singleton 1) c hc
  let G' : Finset K₀ := G ∪ Finset.univ.image (fun p : B × Fin X.s => poly_family p.1 p.2) ∪
    Finset.univ.image (fun β => wronskian_determinant_diophantine_approximation_framework_2_2 D₀ (poly_family β))
  have field_structure_def : ∀ g ∈ G, g ∈ G' := fun g hg => Finset.mem_union_left _ (Finset.mem_union_left _ hg)
  have geodesic_deriv_witness : ∀ β k, poly_family β k ∈ G' := fun β k =>
    Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ (β, k))))
  have mem_power_series_ideal_iff_coeff : ∀ β, wronskian_determinant_diophantine_approximation_framework_2_2 D₀ (poly_family β) ∈ G' := fun β =>
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ β))
  have h_prod_le_j : ∀ᶠ i in 𝒮.U, 1 ≤ ρ * 𝒮.J i := by
    filter_upwards [𝒮.tendsto.eventually_ge_atTop ρ⁻¹] with i hi
    calc (1 : ℝ) = ρ * ρ⁻¹ := (mul_inv_cancel₀ hρ.ne').symm
      _ ≤ ρ * 𝒮.J i := mul_le_mul_of_nonneg_left hi hρ.le
  have eventually_height_bound : ∀ᶠ i in 𝒮.U, ∀ y ∈ S, ht (𝒮.𝔸.val i (X.ι (j y))) ≤ ρ * 𝒮.J i :=
    (eventually_all_finset S).2 fun y hy => (X.mem_iff _).1 (hκ y (h_subset y hy)) ρ hρ
  have h_map_eq_taylor : ∀ᶠ i in 𝒮.U, ∀ g ∈ G, ht (𝒮.𝔸.val i (X.ι (j g))) ≤ analytic_group_data g * 𝒮.J i :=
    (eventually_all_finset G).2 fun g _ => strong_kernel_prop g
  have h_eventually_nonzero_2 : ∀ᶠ i in 𝒮.U, ∀ β k, 𝒮.𝔸.val i (X.ι (ξ β k)) ≠ 0 :=
    eventually_all.2 fun β => eventually_all.2 fun k =>
      (value 𝒮.U 𝒮.J (fun _ => ℚ) 𝒮.𝔸).2.2.2.1 _ ((map_ne_zero X.ι).2 (kernel_nonzero β k))
  filter_upwards [points 𝒮.U 𝒮.J (fun _ => ℚ) 𝒮.𝔸 K₀ (X.ι.comp j) G', j_squared_eq_neg_one, h_prod_le_j, eventually_height_bound, h_map_eq_taylor, h_eventually_nonzero_2, hrel]
    with i norm_nonneg_z left_kernel_of_one_minus_eps h_left_kernel_2 term_ccqlzs coeff_zero_ne hui h_pi_decomposition b
  obtain ⟨z, hz⟩ := norm_nonneg_z
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨a, b', bilinear_form_sub_left⟩ := frames B (Fin X.s) (fun β => 𝒮.𝔸.val i (X.ι (wronskian_determinant_diophantine_approximation_framework_2_2 X.D (ξ β))))
    (fun β k => 𝒮.𝔸.val i (X.ι (ξ β k))) hui b
  have hfz : ε * ((1 : ℕ) : ℝ) * 𝒮.J i ≤
      height_sum_diophantine_approximation_framework_2_2 (fun β => z.val (wronskian_determinant_diophantine_approximation_framework_2_2 D₀ (poly_family β))) (fun β k => z.val (poly_family β k)) a b' := by
    have e1 : (fun β => z.val (wronskian_determinant_diophantine_approximation_framework_2_2 D₀ (poly_family β))) = fun β => 𝒮.𝔸.val i (X.ι (wronskian_determinant_diophantine_approximation_framework_2_2 X.D (ξ β))) :=
      funext fun β => by rw [(hz _ (mem_power_series_ideal_iff_coeff β)).2, RingHom.comp_apply, det_ratio_eq]
    have e2 : (fun β k => z.val (poly_family β k)) = fun β k => 𝒮.𝔸.val i (X.ι (ξ β k)) :=
      funext fun β => funext fun k => by rw [(hz _ (geodesic_deriv_witness β k)).2, RingHom.comp_apply, h_im_le_flatness]
    rw [e1, e2, bilinear_form_sub_left, Nat.cast_one, mul_one]
    convert hlt.le
  have hdisc : 1 + Real.log |((discr ℚ : ℤ) : ℝ)| ≤ ρ * 𝒮.J i := by
    rw [NumberField.discr_rat]
    simpa using h_left_kernel_2
  have h_intro_42 : ∀ y ∈ S, ht (z.val y) ≤ ρ * 𝒮.J i := fun y hy => by
    rw [(hz y (field_structure_def y (h_s_upper_bound hy))).2]
    exact term_ccqlzs y hy
  have h_last_component : ∀ g ∈ G, ht (z.val g) ≤ (∑ g ∈ G, |analytic_group_data g|) * 𝒮.J i := fun g hg => by
    rw [(hz g (field_structure_def g hg)).2]
    refine (coeff_zero_ne g hg).trans (mul_le_mul_of_nonneg_right ?_ left_kernel_of_one_minus_eps)
    exact (le_abs_self _).trans (Finset.single_le_sum (f := fun g => |analytic_group_data g|) (fun g _ => abs_nonneg _) hg)
  obtain ⟨H, h_alg_indep_apply, h_property, h_continuous_on, h_witness_16⟩ := hgate' ℚ (Module.finrank_self ℚ) z (𝒮.J i)
    (fun g hg => (hz g (field_structure_def g hg)).1) hdisc h_intro_42 h_last_component a b' hfz
  have hypothesis_z : (fun k => z.val (T₀ k)) = fun k => 𝒮.𝔸.val i (X.ι (X.T k)) := funext fun k => by
    rw [(hz _ (field_structure_def _ (h_ideal_gen_prop k))).2, RingHom.comp_apply, ← hT]
    rfl
  have homogeneous_form_eval_diophantine_approximation_main_2 : eval (fun k => 𝒮.𝔸.val i (X.ι (X.T k))) H = 0 := by
    rw [← hypothesis_z]
    exact h_witness_16
  exact h_alg_indep_apply (h_pi_decomposition H h_property h_continuous_on homogeneous_form_eval_diophantine_approximation_main_2)

end bounded_height_framework.V.adelic_transcendence_setup.finite_places_bijection
